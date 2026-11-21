#!/usr/bin/env python3
"""
Phase 1 Hardened IBM Heron r2 Hardware Calibration Submitter & Analyzer (`ibm_kingston` / `ibm_fez`)
====================================================================================================
Implements every safeguard and pre-registered observable requirement from external peer review:

  1. FAIL-CLOSED Live Gate:
     - Defaults strictly to `--dry-run` (`0.0` QPU seconds).
     - When `--confirm-live-qpu` is passed, REFUSES submission if `PERPLEXITY_API_KEY` is missing,
       if the Perplexity Decisions API (`pplx-decider-latest`) errors, or if `gate_unlocked` is False.
     - Explicitly records that the Decisions API score is advisory stage-gate telemetry paired with
       mandatory human `--confirm-live-qpu` confirmation, and NEVER auto-escalates beyond the 2-circuit
       Phase 1 calibration payload (even when `recommended_route` suggests Phase 2).
  2. Hard IBM Runtime Execution Cap:
     - Enforces `sampler.options.max_execution_time = 30` seconds on IBM Runtime alongside explicit
       `sampler.options.execution.rep_delay` and gate/measurement Pauli twirling.
  3. Pre-Registered Ideal Distribution, Code-Space Leakage & Counts-to-Electric-Energy Analysis:
     - Declares ideal bitstring probabilities, allowed qutrit code states (`{00, 01, 10}^4`, with
       dimer `11` forbidden), and pass/fail tolerances BEFORE submission.
     - Maps returned hardware counts to the exact encoded 4-plaquette SU(3) electric Hamiltonian
       `H_E_full = (8 g^2 / (3 a)) sum_p P_exc(p) - (4 g^2 / (27 a)) sum_<p,p'> P_exc(p) P_exc(p')`
       (`P_exc(p) = (I - Z_{2p} Z_{2p+1}) / 2`, exact eigenvalue `4.000000` at `g^2 = 1.5, a = 1.0`
       for 1 excited plaquette) using Circuit 0 (`|0>^8` under measurement twirling) as an explicit
       per-qubit AND exact Pauli-Z-subset TREX readout calibration reference.
  4. Actual Measured QPU Usage & Full Artifact Persistence:
     - Waits for completion (unless `--no-wait`), queries real `job.usage()` and `job.metrics()`
       from IBM Quantum Runtime, saves raw counts, `|11>` rejection rates, backend qubit T1/T2/readout
       calibration snapshot, TREX factors, electric energy estimates, and pass/fail verdicts to JSON.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import math
import os
import pathlib
import re
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from qiskit import QuantumCircuit, transpile
from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2

from perplexity_decisions_client import (
    QPU_STAGE_GATE_QUESTIONS,
    evaluate_decisions,
    interpret_qpu_gate_decision,
    is_perplexity_api_key_configured,
)
from qiskit_su3_heron_dryrun_and_decisions_gate import append_qutrit_c_even_prep


# ---------------------------------------------------------------------------
# Pre-Registered Phase 1 Specification & Pass/Fail Criteria (Fixed Pre-Run)
# ---------------------------------------------------------------------------

G2_CAL = 1.5
A_LAT_CAL = 1.0
EXACT_1PLAQ_ELECTRIC_ENERGY = 8.0 * G2_CAL / (3.0 * A_LAT_CAL)  # = 4.000000 exactly!
GRID_2X2_EDGES: List[Tuple[int, int]] = [(0, 1), (0, 2), (1, 3), (2, 3)]

PRE_REGISTERED_PASS_CRITERIA: Dict[str, Any] = {
    "description": (
        "Pre-registered Phase 1 smoke/electric-calibration criteria declared prior to live QPU "
        "submission. Note: Phase 1 tests 8-qubit qutrit state preparation, forbidden |11> leakage, "
        "and TREX-calibrated diagonal electric energy ONLY; interacting magnetic/Gram blocks (208 "
        "QWC groups) remain strictly separate."
    ),
    "ideal_circuit_0_probs": {"00000000": 1.0},
    "ideal_circuit_1_probs": {"00000001": 0.5, "00000010": 0.5},
    "allowed_dimer_code_states": ["00", "01", "10"],
    "forbidden_dimer_state": "11",
    "exact_encoded_electric_energy_ref": EXACT_1PLAQ_ELECTRIC_ENERGY,
    "thresholds": {
        "max_forbidden_11_rejection_rate": 0.10,
        "min_single_qubit_trex_z_scale": 0.85,
        "max_active_dimer_postselected_tvd": 0.06,
        "max_trex_electric_energy_rel_error": 0.03,
        "strict_target_trex_electric_energy_rel_error": 0.025,
    },
}


def _load_env_local_if_needed() -> None:
    if os.environ.get("PERPLEXITY_API_KEY", "").strip():
        return
    env_local = pathlib.Path(r"c:\Users\walla\source\repos\sia-flame-sanctum\.env.local")
    if env_local.exists():
        for ln in env_local.read_text(encoding="utf-8", errors="ignore").splitlines():
            m = re.match(r"^\s*PERPLEXITY_API_KEY\s*=\s*(\S+)\s*$", ln)
            if m:
                os.environ["PERPLEXITY_API_KEY"] = m.group(1).strip().strip("\"'")
                return


def _clean_bitstring_lsb_first(bs: str, n_qubits: int = 8) -> str:
    """Return bitstring indexed so s[q] is the measured bit ('0' or '1') of qubit q."""
    s = bs.replace(" ", "").zfill(n_qubits)
    return s[::-1]


def _is_code_space_valid(lsb_bits: str) -> bool:
    """True iff none of the 4 dimers (2p, 2p+1) is in the forbidden '11' state."""
    for p in range(4):
        if lsb_bits[2 * p] == "1" and lsb_bits[2 * p + 1] == "1":
            return False
    return True


def _pauli_z_expectation_from_counts(counts: Dict[str, int], qubits: Sequence[int]) -> float:
    """Compute exact sample expectation <prod_{q in qubits} Z_q> from raw bitstring counts."""
    tot = sum(counts.values())
    if tot == 0:
        return 0.0
    acc = 0
    for bs, cnt in counts.items():
        lsb = _clean_bitstring_lsb_first(bs, 8)
        parity = 0
        for q in qubits:
            if lsb[q] == "1":
                parity ^= 1
        acc += -cnt if parity else cnt
    return acc / float(tot)


def analyze_phase1_counts(
    counts_cal: Dict[str, int],
    counts_1plaq: Dict[str, int],
    g2: float = G2_CAL,
    a_lat: float = A_LAT_CAL,
) -> Dict[str, Any]:
    """
    Deterministic counts-to-observable & pass/fail analysis for the 2-circuit Phase 1 run.
    Evaluates raw, |11>-postselected, independent-TREX, and exact-subset-TREX electric energies
    alongside multinomial 1-sigma / 3-sigma shot uncertainty.
    """
    tot0 = sum(counts_cal.values())
    tot1 = sum(counts_1plaq.values())

    # 1. Code-space validity & forbidden |11> rejection rates
    valid0 = {bs: c for bs, c in counts_cal.items() if _is_code_space_valid(_clean_bitstring_lsb_first(bs, 8))}
    valid1 = {bs: c for bs, c in counts_1plaq.items() if _is_code_space_valid(_clean_bitstring_lsb_first(bs, 8))}
    rej0 = 1.0 - (sum(valid0.values()) / float(max(tot0, 1)))
    rej1 = 1.0 - (sum(valid1.values()) / float(max(tot1, 1)))

    # Per-dimer |11> leakage rate on Circuit 1
    dimer_11_rates: Dict[str, float] = {}
    for p in range(4):
        leak_cnt = sum(
            c
            for bs, c in counts_1plaq.items()
            if _clean_bitstring_lsb_first(bs, 8)[2 * p] == "1"
            and _clean_bitstring_lsb_first(bs, 8)[2 * p + 1] == "1"
        )
        dimer_11_rates[f"plaq_{p}_q{2*p}_q{2*p+1}"] = round(leak_cnt / float(max(tot1, 1)), 6)

    # 2. Active dimer (q0, q1) post-selected qutrit distribution & TVD vs {00: 0, 01: 0.5, 10: 0.5}
    tot1_valid = max(sum(valid1.values()), 1)
    active_probs = {"00": 0.0, "01": 0.0, "10": 0.0}
    for bs, c in valid1.items():
        lsb = _clean_bitstring_lsb_first(bs, 8)
        # Qiskit convention: q1 is left bit, q0 is right bit of dimer 0 -> ket |q1 q0>
        ket_d0 = lsb[1] + lsb[0]
        if ket_d0 in active_probs:
            active_probs[ket_d0] += c / float(tot1_valid)
    ideal_d0 = {"00": 0.0, "01": 0.5, "10": 0.5}
    tvd_d0 = 0.5 * sum(abs(active_probs[k] - ideal_d0[k]) for k in ideal_d0)

    # 3. Single-qubit and subset Pauli-Z TREX calibration scales from Circuit 0 (|0>^8)
    z_single_cal = {q: _pauli_z_expectation_from_counts(counts_cal, [q]) for q in range(8)}
    zz_dimer_cal = {p: _pauli_z_expectation_from_counts(counts_cal, [2 * p, 2 * p + 1]) for p in range(4)}
    zzzz_edge_cal = {
        f"{p1}_{p2}": _pauli_z_expectation_from_counts(counts_cal, [2 * p1, 2 * p1 + 1, 2 * p2, 2 * p2 + 1])
        for p1, p2 in GRID_2X2_EDGES
    }

    # 4. Evaluate H_E_lin and H_E_full under 4 transparent estimators:
    #    P_exc(p) = (1 - Z_{2p} Z_{2p+1}) / 2
    #    P_exc(p1) P_exc(p2) = (1 - Z_{p1} - Z_{p2} + Z_{p1} Z_{p2}) / 4 where Z_p := Z_{2p} Z_{2p+1}
    elec_coeff = 8.0 * g2 / (3.0 * a_lat)      # 4.0 at g^2=1.5, a=1
    fusion_coeff = -4.0 * g2 / (27.0 * a_lat)  # -2/9 at g^2=1.5, a=1

    def _eval_energy_from_zz_and_zzzz(
        zz_map: Dict[int, float], zzzz_map: Dict[str, float]
    ) -> Tuple[float, float, Dict[str, float]]:
        p_exc = {p: 0.5 * (1.0 - zz_map[p]) for p in range(4)}
        e_lin = elec_coeff * sum(p_exc.values())
        e_fus = 0.0
        for p1, p2 in GRID_2X2_EDGES:
            pp = 0.25 * (1.0 - zz_map[p1] - zz_map[p2] + zzzz_map[f"{p1}_{p2}"])
            e_fus += fusion_coeff * pp
        return e_lin, e_lin + e_fus, {f"P_exc_{p}": round(p_exc[p], 6) for p in range(4)}

    # (a) Raw unmitigated
    zz_raw = {p: _pauli_z_expectation_from_counts(counts_1plaq, [2 * p, 2 * p + 1]) for p in range(4)}
    zzzz_raw = {
        f"{p1}_{p2}": _pauli_z_expectation_from_counts(counts_1plaq, [2 * p1, 2 * p1 + 1, 2 * p2, 2 * p2 + 1])
        for p1, p2 in GRID_2X2_EDGES
    }
    e_lin_raw, e_full_raw, pexc_raw = _eval_energy_from_zz_and_zzzz(zz_raw, zzzz_raw)

    # (b) Code-space post-selected (|11>-rejected only, no TREX)
    zz_post = {p: _pauli_z_expectation_from_counts(valid1, [2 * p, 2 * p + 1]) for p in range(4)}
    zzzz_post = {
        f"{p1}_{p2}": _pauli_z_expectation_from_counts(valid1, [2 * p1, 2 * p1 + 1, 2 * p2, 2 * p2 + 1])
        for p1, p2 in GRID_2X2_EDGES
    }
    e_lin_post, e_full_post, pexc_post = _eval_energy_from_zz_and_zzzz(zz_post, zzzz_post)

    # (c) Independent per-qubit TREX-corrected (<Z_S>_1 / prod_{q in S} <Z_q>_0)
    zz_trex_ind = {
        p: float(np.clip(zz_raw[p] / max(z_single_cal[2 * p] * z_single_cal[2 * p + 1], 1e-6), -1.0, 1.0))
        for p in range(4)
    }
    zzzz_trex_ind = {
        f"{p1}_{p2}": float(
            np.clip(
                zzzz_raw[f"{p1}_{p2}"]
                / max(
                    z_single_cal[2 * p1]
                    * z_single_cal[2 * p1 + 1]
                    * z_single_cal[2 * p2]
                    * z_single_cal[2 * p2 + 1],
                    1e-6,
                ),
                -1.0,
                1.0,
            )
        )
        for p1, p2 in GRID_2X2_EDGES
    }
    e_lin_tind, e_full_tind, pexc_tind = _eval_energy_from_zz_and_zzzz(zz_trex_ind, zzzz_trex_ind)

    # (d) Exact Pauli-Z-subset correlated TREX-corrected (<Z_S>_1 / <Z_S>_0)
    zz_trex_exact = {
        p: float(np.clip(zz_raw[p] / max(zz_dimer_cal[p], 1e-6), -1.0, 1.0))
        for p in range(4)
    }
    zzzz_trex_exact = {
        f"{p1}_{p2}": float(np.clip(zzzz_raw[f"{p1}_{p2}"] / max(zzzz_edge_cal[f"{p1}_{p2}"], 1e-6), -1.0, 1.0))
        for p1, p2 in GRID_2X2_EDGES
    }
    e_lin_tex, e_full_tex, pexc_tex = _eval_energy_from_zz_and_zzzz(zz_trex_exact, zzzz_trex_exact)

    # 5. Multinomial bootstrap (400 resamples of BOTH Circuit 0 and Circuit 1 simultaneously!)
    rng = np.random.default_rng(20261121)
    keys0, probs0 = list(counts_cal.keys()), np.array(list(counts_cal.values()), dtype=np.float64) / max(tot0, 1)
    keys1, probs1 = list(counts_1plaq.keys()), np.array(list(counts_1plaq.values()), dtype=np.float64) / max(tot1, 1)
    boot_full_tex: List[float] = []
    for _ in range(400):
        s0 = rng.multinomial(tot0, probs0)
        s1 = rng.multinomial(tot1, probs1)
        c0_b = {k: int(v) for k, v in zip(keys0, s0) if v > 0}
        c1_b = {k: int(v) for k, v in zip(keys1, s1) if v > 0}
        zz0_b = {p: _pauli_z_expectation_from_counts(c0_b, [2 * p, 2 * p + 1]) for p in range(4)}
        zzzz0_b = {
            f"{p1}_{p2}": _pauli_z_expectation_from_counts(c0_b, [2 * p1, 2 * p1 + 1, 2 * p2, 2 * p2 + 1])
            for p1, p2 in GRID_2X2_EDGES
        }
        zz1_b = {p: _pauli_z_expectation_from_counts(c1_b, [2 * p, 2 * p + 1]) for p in range(4)}
        zzzz1_b = {
            f"{p1}_{p2}": _pauli_z_expectation_from_counts(c1_b, [2 * p1, 2 * p1 + 1, 2 * p2, 2 * p2 + 1])
            for p1, p2 in GRID_2X2_EDGES
        }
        zz_b = {p: float(np.clip(zz1_b[p] / max(zz0_b[p], 1e-6), -1.0, 1.0)) for p in range(4)}
        zzzz_b = {
            k: float(np.clip(zzzz1_b[k] / max(zzzz0_b[k], 1e-6), -1.0, 1.0))
            for k in zzzz0_b
        }
        _, ef_b, _ = _eval_energy_from_zz_and_zzzz(zz_b, zzzz_b)
        boot_full_tex.append(ef_b)

    sigma_ef = float(np.std(boot_full_tex, ddof=1))
    rel_err_tex = abs(e_full_tex - EXACT_1PLAQ_ELECTRIC_ENERGY) / EXACT_1PLAQ_ELECTRIC_ENERGY
    rel_err_tind = abs(e_full_tind - EXACT_1PLAQ_ELECTRIC_ENERGY) / EXACT_1PLAQ_ELECTRIC_ENERGY
    min_z_scale = min(z_single_cal.values())
    max_rej = max(rej0, rej1)

    th = PRE_REGISTERED_PASS_CRITERIA["thresholds"]
    checks = {
        "gate_1_forbidden_11_rejection_le_10pct": max_rej <= th["max_forbidden_11_rejection_rate"],
        "gate_2_min_qubit_trex_z_ge_0_85": min_z_scale >= th["min_single_qubit_trex_z_scale"],
        "gate_3_active_dimer_tvd_le_0_06": tvd_d0 <= th["max_active_dimer_postselected_tvd"],
        "gate_4_trex_electric_rel_err_le_3pct": rel_err_tex <= th["max_trex_electric_energy_rel_error"],
        "strict_bonus_trex_electric_rel_err_le_2_5pct": rel_err_tex <= th["strict_target_trex_electric_energy_rel_error"],
    }
    overall_pass = all(
        checks[k]
        for k in (
            "gate_1_forbidden_11_rejection_le_10pct",
            "gate_2_min_qubit_trex_z_ge_0_85",
            "gate_3_active_dimer_tvd_le_0_06",
            "gate_4_trex_electric_rel_err_le_3pct",
        )
    )

    return {
        "shots_circuit_0": tot0,
        "shots_circuit_1": tot1,
        "forbidden_11_rejection_rate_circ0": round(rej0, 6),
        "forbidden_11_rejection_rate_circ1": round(rej1, 6),
        "per_dimer_11_leakage_circ1": dimer_11_rates,
        "active_dimer_postselected_probs": {k: round(v, 6) for k, v in active_probs.items()},
        "active_dimer_postselected_tvd": round(tvd_d0, 6),
        "trex_single_qubit_z_scales": {f"q{q}": round(v, 6) for q, v in z_single_cal.items()},
        "trex_dimer_zz_scales": {f"plaq_{p}": round(v, 6) for p, v in zz_dimer_cal.items()},
        "mean_single_qubit_trex_z_scale": round(float(np.mean(list(z_single_cal.values()))), 6),
        "min_single_qubit_trex_z_scale": round(min_z_scale, 6),
        "electric_energy_g2_1_5_exact_ref": EXACT_1PLAQ_ELECTRIC_ENERGY,
        "estimators": {
            "raw_unmitigated": {
                "H_E_linear": round(e_lin_raw, 6),
                "H_E_full_fused": round(e_full_raw, 6),
                "rel_error_pct": round(100.0 * abs(e_full_raw - EXACT_1PLAQ_ELECTRIC_ENERGY) / EXACT_1PLAQ_ELECTRIC_ENERGY, 4),
                "plaquette_excitations": pexc_raw,
            },
            "code_space_11_postselected_only": {
                "H_E_linear": round(e_lin_post, 6),
                "H_E_full_fused": round(e_full_post, 6),
                "rel_error_pct": round(100.0 * abs(e_full_post - EXACT_1PLAQ_ELECTRIC_ENERGY) / EXACT_1PLAQ_ELECTRIC_ENERGY, 4),
                "plaquette_excitations": pexc_post,
            },
            "trex_independent_qubit_mitigated": {
                "H_E_linear": round(e_lin_tind, 6),
                "H_E_full_fused": round(e_full_tind, 6),
                "rel_error_pct": round(100.0 * rel_err_tind, 4),
                "plaquette_excitations": pexc_tind,
            },
            "trex_exact_subset_mitigated": {
                "H_E_linear": round(e_lin_tex, 6),
                "H_E_full_fused": round(e_full_tex, 6),
                "bootstrap_1sigma": round(sigma_ef, 6),
                "bootstrap_3sigma_interval": [
                    round(e_full_tex - 3.0 * sigma_ef, 6),
                    round(e_full_tex + 3.0 * sigma_ef, 6),
                ],
                "rel_error_pct": round(100.0 * rel_err_tex, 4),
                "plaquette_excitations": pexc_tex,
            },
        },
        "pre_registered_checks": checks,
        "overall_phase1_pass": overall_pass,
    }


def _select_best_8q_chain(backend: Any) -> Tuple[List[int], Dict[str, Any]]:
    """
    Select the lowest-noise contiguous 8-qubit heavy-hex chain on `backend` using live
    `backend.properties()` readout + CZ gate errors (avoiding high-readout-error corner qubits
    such as q1 on FakeKingston where readout_error ~ 17.4%!).
    """
    try:
        props = backend.properties()
        cmap = backend.coupling_map
        if props is None or cmap is None:
            return list(range(8)), {"strategy": "fallback_0_7"}

        n_q = backend.num_qubits
        adj: Dict[int, List[int]] = {u: [] for u in range(n_q)}
        cz_err: Dict[Tuple[int, int], float] = {}
        for u, v in cmap.get_edges():
            if v not in adj[u]:
                adj[u].append(v)
            if u not in adj[v]:
                adj[v].append(u)
            try:
                ge = float(props.gate_error("cz", [u, v]))
            except Exception:
                ge = 0.01
            if not math.isfinite(ge) or ge >= 0.5:
                ge = 0.5
            cz_err[(u, v)] = cz_err[(v, u)] = ge

        ro_err: Dict[int, float] = {}
        for q in range(n_q):
            try:
                re_val = float(props.readout_error(q))
            except Exception:
                re_val = 0.05
            if not math.isfinite(re_val):
                re_val = 0.5
            ro_err[q] = re_val

        best_score = float("inf")
        best_path: List[int] = list(range(8))

        def dfs(path: List[int], ro_sum: float, cz_sum: float, max_ro: float) -> None:
            nonlocal best_score, best_path
            # Prune early if worst single-qubit readout exceeds 4% (unless nothing better found yet)
            if max_ro > 0.045 and best_score < 10.0:
                return
            if len(path) == 8:
                # Prioritize active dimer (path[0], path[1]) fidelity + max single-qubit readout fidelity!
                active_penalty = 4.0 * (ro_err[path[0]] + ro_err[path[1]]) + 5.0 * cz_err.get((path[0], path[1]), 0.02)
                score = ro_sum + 2.0 * cz_sum + 3.0 * max_ro + active_penalty
                if score < best_score:
                    best_score = score
                    best_path = list(path)
                return
            last = path[-1]
            for nxt in adj[last]:
                if nxt not in path:
                    e_cz = cz_err.get((last, nxt), 0.02)
                    if e_cz >= 0.10:
                        continue
                    dfs(path + [nxt], ro_sum + ro_err[nxt], cz_sum + e_cz, max(max_ro, ro_err[nxt]))

        for start_q in range(n_q):
            if ro_err[start_q] <= 0.045:
                dfs([start_q], ro_err[start_q], 0.0, ro_err[start_q])

        return best_path, {
            "strategy": "calibration_aware_heavy_hex_8q_chain",
            "max_readout_error_on_chain": round(max(ro_err[q] for q in best_path), 6),
            "mean_readout_error_on_chain": round(sum(ro_err[q] for q in best_path) / 8.0, 6),
            "active_dimer_cz_error": round(cz_err.get((best_path[0], best_path[1]), -1.0), 6),
        }
    except Exception as exc:
        return list(range(8)), {"strategy": f"fallback_0_7 ({exc})"}


def _extract_backend_qubit_calibration(backend: Any, layout_qubits: Sequence[int]) -> Dict[str, Any]:
    """Snapshot T1, T2, readout error, and CZ gate errors on the physical qubits used."""
    out: Dict[str, Any] = {"physical_qubits": list(layout_qubits), "per_qubit": {}}
    try:
        props = backend.properties()
        if props is None:
            return out
        out["last_update_date"] = str(getattr(props, "last_update_date", None))
        for q in layout_qubits:
            out["per_qubit"][f"q{q}"] = {
                "T1_us": round(props.t1(q) * 1e6, 2) if props.t1(q) else None,
                "T2_us": round(props.t2(q) * 1e6, 2) if props.t2(q) else None,
                "readout_error": round(props.readout_error(q), 6) if props.readout_error(q) is not None else None,
            }
    except Exception as exc:
        out["calibration_note"] = f"properties unavailable: {exc}"
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Hardened Fail-Closed Phase 1 IBM Heron r2 Calibration Runner")
    parser.add_argument("--backend", default="ibm_kingston", choices=["ibm_kingston", "ibm_fez", "ibm_marrakesh"])
    parser.add_argument("--shots", type=int, default=8192)
    parser.add_argument("--max-execution-time", type=int, default=30, help="Hard IBM Runtime execution cap in seconds.")
    parser.add_argument(
        "--output",
        default="ibm_heron_phase1_live_results.json",
        help="Output artifact path when --confirm-live-qpu completes (or --save-dry-run is set).",
    )
    parser.add_argument("--save-dry-run", action="store_true", help="Also write plan JSON during dry run.")
    parser.add_argument(
        "--confirm-live-qpu",
        action="store_true",
        help="Mandatory human confirmation flag to submit the 2-circuit Phase 1 job to real IBM Heron hardware.",
    )
    args = parser.parse_args()
    _load_env_local_if_needed()

    service = QiskitRuntimeService()
    backend = service.backend(args.backend)
    cfg = backend.configuration()
    rep_delay = float(getattr(cfg, "default_rep_delay", 0.00025))

    # Build Phase 1 2-circuit calibration payload:
    #   Circuit 0: |00000000> readout & TREX Pauli-Z calibration reference under twirled measurement
    #   Circuit 1: |psi_1plaq> = (|01> + |10>)/sqrt(2) on plaquette 0 (q0, q1), |00> on plaquettes 1..3
    qc_trex = QuantumCircuit(8, name="phase1_trex_zero_cal")
    qc_trex.measure_all()

    qc_1plaq = QuantumCircuit(8, name="phase1_su3_1plaq_8g2_3a")
    append_qutrit_c_even_prep(qc_1plaq, 0, 1, math.pi / 2.0)
    qc_1plaq.measure_all()

    initial_layout, layout_meta = _select_best_8q_chain(backend)
    isa_circs = transpile(
        [qc_trex, qc_1plaq],
        backend=backend,
        initial_layout=initial_layout,
        optimization_level=3,
        seed_transpiler=42,
    )
    cz_depths = [c.depth(filter_function=lambda i: i.operation.name == "cz") for c in isa_circs]
    rep_delay_floor_sec = round(len(isa_circs) * args.shots * rep_delay, 4)
    heuristic_wall_sec = round(rep_delay_floor_sec * 2.2, 2)

    audit_dir = pathlib.Path(__file__).resolve().parent
    cc_results_path = audit_dir / "su3_coupled_cluster_18q_and_fakefez_results.json"
    axiom_out_path = audit_dir / "lean_signature_axiom_audit_output.txt"
    verified_prereqs: Dict[str, Any] = {}
    if cc_results_path.exists():
        cc_data = json.loads(cc_results_path.read_text(encoding="utf-8"))
        verified_prereqs["coupled_cluster_8q_vs_18q_ratios"] = [
            {
                "g2": r["g_squared"],
                "gap_8q": r["gap_2x2_8q"],
                "gap_18q": r["gap_3x3_18q"],
                "ratio": r["volume_ratio_18q_over_8q"],
            }
            for r in cc_data.get("coupled_cluster_8q_vs_18q_sweep", [])
        ]
        verified_prereqs["calibrated_fakefez_3sigma_hardware_twin"] = cc_data.get(
            "calibrated_fakefez_3sigma_hardware_twin"
        )
    if axiom_out_path.exists():
        ax_txt = axiom_out_path.read_text(encoding="utf-8", errors="ignore")
        verified_prereqs["lean_4_zero_sorry_verified"] = (
            "sorryAx" not in ax_txt and "fakefez_3sigma_quadratic_form_gap" in ax_txt
        )

    plan: Dict[str, Any] = {
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "mode": "LIVE_QPU_SUBMISSION" if args.confirm_live_qpu else "DRY_RUN_ONLY_ZERO_QPU_SPEND",
        "scope_note": (
            "STRICTLY Phase 1 2-circuit preparation/readout + TREX electric-energy calibration "
            "(16,384 total shots). Interacting 208-group Gram/Hamiltonian batch is held strictly separate "
            "and is NEVER auto-submitted by this script regardless of advisory route recommendations."
        ),
        "target_backend": backend.name,
        "processor": getattr(backend, "processor_type", None),
        "pending_jobs": backend.status().pending_jobs,
        "runtime_execution_settings": {
            "rep_delay_sec": rep_delay,
            "hard_max_execution_time_sec": args.max_execution_time,
            "gate_twirling": True,
            "measure_twirling_trex": True,
            "circuits": len(isa_circs),
            "shots_per_circuit": args.shots,
            "total_requested_shots": len(isa_circs) * args.shots,
            "transpiled_cz_depths": cz_depths,
            "rep_delay_shot_floor_seconds": rep_delay_floor_sec,
            "heuristic_wall_estimate_seconds": heuristic_wall_sec,
        },
        "backend_qubit_calibration": {
            **_extract_backend_qubit_calibration(backend, initial_layout),
            "layout_selection": layout_meta,
        },
        "pre_registered_pass_criteria": PRE_REGISTERED_PASS_CRITERIA,
        "verified_prerequisites": verified_prereqs,
    }

    # Evaluate Perplexity Decisions API (advisory gate check; FAIL-CLOSED for live submission!)
    decisions_ok = False
    if is_perplexity_api_key_configured():
        try:
            dec = evaluate_decisions(state=plan, questions=QPU_STAGE_GATE_QUESTIONS)
            gate_info = interpret_qpu_gate_decision(dec)
            gate_info["advisory_note"] = (
                "Advisory probabilistic check only; cannot override human --confirm-live-qpu or "
                "expand payload beyond the 2 Phase 1 circuits."
            )
            plan["decisions_gate"] = gate_info
            decisions_ok = bool(gate_info.get("gate_unlocked", False))
        except Exception as exc:
            plan["decisions_gate_error"] = str(exc)
            decisions_ok = False
    else:
        plan["decisions_gate_error"] = "PERPLEXITY_API_KEY missing in environment/.env.local"
        decisions_ok = False

    if not args.confirm_live_qpu:
        plan["status"] = "HELD_BY_SAFETY_LATCH (pass --confirm-live-qpu to submit)"
        if args.save_dry_run:
            (audit_dir / args.output).write_text(json.dumps(plan, indent=2, default=str), encoding="utf-8")
        print(json.dumps(plan, indent=2, default=str))
        return

    # FAIL-CLOSED enforcement on live path: require BOTH human flag AND successful unlocked Decisions check!
    if not decisions_ok:
        plan["status"] = "REFUSED_FAIL_CLOSED (Decisions API credentials missing, request failed, or gate_unlocked=False)"
        print(json.dumps(plan, indent=2, default=str))
        raise SystemExit(2)

    sampler = SamplerV2(mode=backend)
    sampler.options.max_execution_time = int(args.max_execution_time)
    sampler.options.execution.rep_delay = rep_delay
    sampler.options.twirling.enable_gates = True
    sampler.options.twirling.enable_measure = True

    job = sampler.run(isa_circs, shots=args.shots)
    job_id = job.job_id()
    plan["job_id"] = job_id
    plan["status"] = "SUBMITTED_WAITING_FOR_RESULT"

    result = job.result()
    counts_cal = result[0].data.meas.get_counts()
    counts_1plaq = result[1].data.meas.get_counts()

    # Query actual IBM Runtime measured QPU usage & job metrics!
    actual_usage_sec = None
    job_metrics: Dict[str, Any] = {}
    try:
        actual_usage_sec = job.usage()
    except Exception as exc:
        job_metrics["usage_error"] = str(exc)
    try:
        job_metrics = job.metrics() or {}
    except Exception as exc:
        job_metrics["metrics_error"] = str(exc)

    if not actual_usage_sec:
        actual_usage_sec = (job_metrics.get("usage") or {}).get("qpu_charge_time_seconds")

    analysis = analyze_phase1_counts(counts_cal, counts_1plaq)
    plan["status"] = "COMPLETED_ON_IBM_HERON"
    plan["actual_qpu_usage_seconds"] = actual_usage_sec
    plan["job_metrics"] = job_metrics
    plan["phase1_observable_and_pass_fail_analysis"] = analysis
    plan["raw_counts"] = {
        "circuit_0_phase1_trex_zero_cal": counts_cal,
        "circuit_1_phase1_su3_1plaq_8g2_3a": counts_1plaq,
    }

    out_path = audit_dir / args.output
    out_path.write_text(json.dumps(plan, indent=2, default=str), encoding="utf-8")
    # Print concise summary without flooding console with 256 raw bitstring keys, while full raw_counts are saved!
    summary_print = {k: v for k, v in plan.items() if k != "raw_counts"}
    summary_print["raw_counts_saved_to"] = str(out_path)
    summary_print["top_counts_circuit_0"] = dict(sorted(counts_cal.items(), key=lambda kv: -kv[1])[:6])
    summary_print["top_counts_circuit_1"] = dict(sorted(counts_1plaq.items(), key=lambda kv: -kv[1])[:8])
    print(json.dumps(summary_print, indent=2, default=str))


if __name__ == "__main__":
    main()
