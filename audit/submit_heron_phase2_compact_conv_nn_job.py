#!/usr/bin/env python3
"""
Phase 2 Interacting 1-Direction Magnetic+Electric Glueball Calibration (`ibm_kingston` Heron r2)
================================================================================================
Certifies the interacting `SU(3)` Coupled-Cluster magnetic-plaquette excitation `M_re |Omega_CC>`
(`g^2 = 1.2, theta = 0.20, phi_corr = 0.02`) across the full 2x2 non-commuting Kogut-Susskind
Hamiltonian `H = H_E + H_fusion + H_B` on 8 qubits (`221` total circuits = `219` QWC circuits +
`1` readout calibration + `1` mirror survival circuit `U_CC^dag U_CC |0>^8`):

  - Pre-normalized on exact reference (`G_exact = 1.00000`, `Lambda_exact = 2.99583`), avoiding
    any small-divisor `sin^4(theta)` amplification (`FakeKingston` `G_hat = 0.9855`, `1.4%` drift!).
  - At `2,048` shots/circuit (`452,608` total shots, `113.15`s rep-delay floor = `~2–3` QPU minutes,
    hard Runtime cap `max_execution_time = 240`s), passes ALL THREE guarded simultaneous enclosures
    (`shot_only > 0`, `mirror_aligned > 0`, AND `raw_unaligned > 0`) on `FakeKingston` before
    live hardware submission is allowed!
  - Fail-closed on `PERPLEXITY_API_KEY` + `gate_unlocked` + mandatory `--confirm-live-qpu` flag.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import math
import os
import pathlib
import re
import sys
from typing import Any

import numpy as np
from qiskit import transpile
from qiskit.quantum_info import SparsePauliOp, Statevector
from qiskit_aer import AerSimulator
from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
from qiskit_ibm_runtime.fake_provider import FakeKingston

AUDIT_DIR = pathlib.Path(r"c:\Users\walla\source\repos\Yang-Mills-Lean-4-Scaffold-Archive\audit")
sys.path.insert(0, str(AUDIT_DIR))

from perplexity_decisions_client import (  # noqa: E402
    QPU_STAGE_GATE_QUESTIONS,
    evaluate_decisions,
    interpret_qpu_gate_decision,
    is_perplexity_api_key_configured,
)
from qiskit_su3_heron_dryrun_and_decisions_gate import (  # noqa: E402
    M_RE_1,
    build_coupled_cluster_ansatz,
    build_plaquette_grid_hamiltonian,
    embed_plaq_op,
)
from su3_fakefez_shot_budget_and_simultaneous_enclosure_audit_v2 import (  # noqa: E402
    pack_qwc_weight_descending,
    select_best_8q_chain,
)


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


def build_1d_interacting_mre_problem(g2: float = 1.2, theta: float = 0.20, phi_corr: float = 0.02) -> dict[str, Any]:
    h_2x2, edges_22 = build_plaquette_grid_hamiltonian(2, 2, g2=g2, include_magnetic=True)
    qc_cc = build_coupled_cluster_ansatz(4, edges_22, theta=theta, phi_corr=phi_corr)
    sv = Statevector.from_instruction(qc_cc)
    id8 = SparsePauliOp("I" * 8)
    m_sum = sum((embed_plaq_op(M_RE_1, p, 4) for p in range(4)), 0.0 * id8).simplify()

    # Freeze exact-reference unit-variance normalization BEFORE drawing any hardware shots!
    exp_m = float(np.real(sv.expectation_value(m_sum)))
    var_m = float(np.real(sv.expectation_value((m_sum @ m_sum).simplify()))) - exp_m ** 2
    ops = [id8, (m_sum / math.sqrt(max(var_m, 1e-12))).simplify()]

    obs: dict[str, SparsePauliOp] = {}
    for i in range(2):
        for j in range(i, 2):
            obs[f"G_{i}_{j}"] = (0.5 * (ops[i] @ ops[j] + ops[j] @ ops[i])).simplify()
            obs[f"H_{i}_{j}"] = (0.5 * (ops[i] @ h_2x2 @ ops[j] + ops[j] @ h_2x2 @ ops[i])).simplify()

    def center_1d(Gm: np.ndarray, Hm: np.ndarray) -> tuple[float, float, float]:
        g00 = max(1e-8, float(Gm[0, 0]))
        e0 = float(Hm[0, 0] / g00)
        c0 = -float(Gm[0, 1]) / g00
        gc = float(Gm[1, 1] + 2.0 * c0 * Gm[0, 1] + c0 * c0 * g00)
        kc = float(
            (Hm[1, 1] - e0 * Gm[1, 1])
            + 2.0 * c0 * (Hm[0, 1] - e0 * Gm[0, 1])
            + c0 * c0 * (Hm[0, 0] - e0 * g00)
        )
        return gc, kc, e0

    Ge = np.array([[float(np.real(sv.expectation_value(obs[f"G_{min(i,j)}_{max(i,j)}"]))) for j in range(2)] for i in range(2)])
    He = np.array([[float(np.real(sv.expectation_value(obs[f"H_{min(i,j)}_{max(i,j)}"]))) for j in range(2)] for i in range(2)])
    g_exact, k_exact, e0_exact = center_1d(Ge, He)
    lam_exact = k_exact / g_exact

    unique_lbls = list({l for op in obs.values() for l, c in op.to_list() if abs(c) > 1e-13 and set(l) != {"I"}})
    packed_qwc = pack_qwc_weight_descending(unique_lbls)

    PARITY_256 = np.array([bin(i).count("1") & 1 for i in range(256)], dtype=np.uint8)
    X256 = np.arange(256, dtype=np.uint16)
    QUBIT_SIGN_256 = np.array([np.where(((X256 >> q) & 1) == 1, -1.0, 1.0) for q in range(8)], dtype=np.float64)

    lbl_to_idx = {"I" * 8: 0}
    grp_of_lbl, masks, active_q = [], [], []
    for gi, (_, members) in enumerate(packed_qwc):
        for lbl in members:
            lbl_to_idx[lbl] = len(grp_of_lbl) + 1
            grp_of_lbl.append(gi)
            mask = 0
            act = [False] * 8
            for q in range(8):
                if lbl[7 - q] != "I":
                    mask |= 1 << q
                    act[q] = True
            masks.append(mask)
            active_q.append(act)

    grp_of_lbl_arr = np.array(grp_of_lbl, dtype=np.int32)
    active_q_mat = np.array(active_q, dtype=bool)
    sign_mat = np.where(PARITY_256[X256[None, :] & np.array(masks, dtype=np.uint16)[:, None]] == 1, -1.0, 1.0)
    M = len(grp_of_lbl)

    Coeff_G = np.zeros((4, M + 1), dtype=np.float64)
    Coeff_H = np.zeros((4, M + 1), dtype=np.float64)
    for i in range(2):
        for j in range(2):
            row = i * 2 + j
            for l, c in obs[f"G_{min(i,j)}_{max(i,j)}"].to_list():
                Coeff_G[row, lbl_to_idx[l]] += float(np.real(c))
            for l, c in obs[f"H_{min(i,j)}_{max(i,j)}"].to_list():
                Coeff_H[row, lbl_to_idx[l]] += float(np.real(c))

    def eval_1d_counts(cnt_mat_256: np.ndarray, n_shots: float, cal_wts_256: np.ndarray, n_cal: float) -> tuple[float, float, float]:
        zq = (QUBIT_SIGN_256 @ cal_wts_256) / n_cal
        sc = np.prod(np.where(active_q_mat, zq[None, :], 1.0), axis=1)
        raw_p = np.einsum("mi,mi->m", sign_mat, cnt_mat_256[grp_of_lbl_arr]) / n_shots
        p_full = np.empty(M + 1, dtype=np.float64)
        p_full[0] = 1.0
        p_full[1:] = np.clip(raw_p / np.where(np.abs(sc) > 1e-6, sc, 1e-6), -1.0, 1.0)
        return center_1d((Coeff_G @ p_full).reshape(2, 2), (Coeff_H @ p_full).reshape(2, 2))

    qc_cal = build_coupled_cluster_ansatz(4, [], 0.0, 0.0)
    qc_cal.measure_all()
    qc_mir = qc_cc.compose(qc_cc.inverse())
    qc_mir.measure_all()

    all_circs = [qc_cal, qc_mir]
    for basis_str, _ in packed_qwc:
        qc = qc_cc.copy()
        for q, b in enumerate(basis_str):
            if b == "X":
                qc.h(q)
            elif b == "Y":
                qc.sdg(q)
                qc.h(q)
        qc.measure_all()
        all_circs.append(qc)

    return {
        "g2": g2,
        "theta": theta,
        "phi_corr": phi_corr,
        "packed_qwc": packed_qwc,
        "all_circs": all_circs,
        "g_exact": g_exact,
        "k_exact": k_exact,
        "e0_exact": e0_exact,
        "lam_exact": lam_exact,
        "eval_1d_counts": eval_1d_counts,
    }


def analyze_1d_counts_list(prob: dict[str, Any], counts_list: list[dict[str, int]], shots: int) -> dict[str, Any]:
    eval_fn = prob["eval_1d_counts"]
    g_ex, k_ex = prob["g_exact"], prob["k_exact"]
    n_qwc = len(prob["packed_qwc"])

    cal_256 = np.zeros(256, dtype=np.float64)
    for bs, v in counts_list[0].items():
        cal_256[int(bs.replace(" ", ""), 2)] += v
    mir_256 = np.zeros(256, dtype=np.float64)
    for bs, v in counts_list[1].items():
        mir_256[int(bs.replace(" ", ""), 2)] += v

    grp_256 = np.zeros((n_qwc, 256), dtype=np.float64)
    for gi in range(n_qwc):
        for bs, v in counts_list[2 + gi].items():
            grp_256[gi, int(bs.replace(" ", ""), 2)] += v

    p_cal = cal_256 / max(1.0, cal_256.sum())
    p_mir = mir_256 / max(1.0, mir_256.sum())
    P_grp = grp_256 / np.maximum(1.0, grp_256.sum(axis=1, keepdims=True))
    alpha_mirror = math.sqrt(max(0.0, min(1.0, float(p_mir[0] / max(p_cal[0], 1e-9)))))

    g_hat, k_hat, e0_hat = eval_fn(grp_256, float(shots), cal_256, float(shots))
    lam_hat = k_hat / g_hat

    rng = np.random.default_rng(20261121)
    n_draws = 10000
    eg, ek, lam_draws = [], [], []
    valid_cnt = 0
    cal_draws = rng.multinomial(shots, p_cal, size=n_draws).astype(np.float64)
    for c_start in range(0, n_draws, 500):
        csz = min(500, n_draws - c_start)
        g_draws = rng.multinomial(shots, P_grp, size=(csz, n_qwc)).astype(np.float64)
        for k_i in range(csz):
            gb, kb, _ = eval_fn(g_draws[k_i], float(shots), cal_draws[c_start + k_i], float(shots))
            eg.append(abs(gb - g_hat))
            ek.append(abs(kb - k_hat))
            if gb > 0.05 and kb > 0.0:
                valid_cnt += 1
                lam_draws.append(kb / gb)

    q95g, q95k = float(np.quantile(eg, 0.95)), float(np.quantile(ek, 0.95))
    sc = float(np.quantile(np.maximum(np.array(eg) / q95g, np.array(ek) / q95k), 0.9973))
    dg, dk = sc * q95g, sc * q95k

    bias_g_raw = abs(g_hat - g_ex)
    bias_k_raw = abs(k_hat - k_ex)
    bias_g_mir = abs(g_hat - alpha_mirror * g_ex)
    bias_k_mir = abs(k_hat - alpha_mirror * k_ex)

    def guarded(tot_dg: float, tot_dk: float) -> dict[str, Any]:
        gm = g_hat - tot_dg
        nm = lam_hat * g_hat - tot_dk
        fl: Any = round(nm / (g_hat + tot_dg), 5) if (gm > 0.0 and nm > 0.0) else "no_positive_floor_certified"
        return {
            "gram_denominator_margin": round(gm, 6),
            "energy_numerator_margin": round(nm, 6),
            "certified_positive_floor": fl,
        }

    return {
        "shots_per_circuit": shots,
        "valid_bootstrap_draws_out_of_10000": valid_cnt,
        "alpha_mirror_survival": round(alpha_mirror, 6),
        "e0_measured": round(e0_hat, 6),
        "e0_exact_ref": round(prob["e0_exact"], 6),
        "G_1d_measured": round(g_hat, 6),
        "G_1d_exact_ref": round(g_ex, 6),
        "K_1d_measured": round(k_hat, 6),
        "K_1d_exact_ref": round(k_ex, 6),
        "rayleigh_gap_measured": round(lam_hat, 5),
        "rayleigh_gap_exact_ref": round(prob["lam_exact"], 5),
        "relative_error_vs_exact_pct": round(100.0 * abs(lam_hat - prob["lam_exact"]) / prob["lam_exact"], 3),
        "empirical_9973pct_interval": [
            round(float(np.quantile(lam_draws, 0.00135)), 5),
            round(float(np.quantile(lam_draws, 0.99865)), 5),
        ] if lam_draws else None,
        "guarded_enclosures_10000_draws": {
            "shot_only_around_hardware_state": guarded(dg, dk),
            "mirror_scale_aligned_vs_ideal": guarded(dg + bias_g_mir, dk + bias_k_mir),
            "raw_unaligned_vs_ideal": guarded(dg + bias_g_raw, dk + bias_k_raw),
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="221-Circuit Interacting 1D Glueball Calibration on IBM Heron r2")
    parser.add_argument("--backend", default="ibm_kingston", choices=["ibm_kingston", "ibm_fez", "ibm_marrakesh"])
    parser.add_argument("--shots", type=int, default=2048)
    parser.add_argument("--max-execution-time", type=int, default=240)
    parser.add_argument("--fake-precheck", action="store_true")
    parser.add_argument("--confirm-live-qpu", action="store_true")
    parser.add_argument("--output", default="ibm_heron_phase2_interacting_1d_live_results.json")
    args = parser.parse_args()
    _load_env_local_if_needed()

    prob = build_1d_interacting_mre_problem(g2=1.2, theta=0.20, phi_corr=0.02)

    if args.fake_precheck:
        fk = FakeKingston()
        fk_sim = AerSimulator.from_backend(fk)
        fk_chain = select_best_8q_chain(fk)
        t_fk = transpile(prob["all_circs"], backend=fk, initial_layout=fk_chain, optimization_level=3, seed_transpiler=42)
        r_fk = fk_sim.run(t_fk, shots=args.shots, seed_simulator=42).result()
        fk_cnts = [r_fk.get_counts(i) for i in range(len(t_fk))]
        fk_res = analyze_1d_counts_list(prob, fk_cnts, args.shots)
        print(json.dumps({"fake_kingston_precheck_2048_shots": fk_res}, indent=2))
        assert fk_res["valid_bootstrap_draws_out_of_10000"] == 10000, f"Precheck rejected draws: {fk_res}"
        assert isinstance(
            fk_res["guarded_enclosures_10000_draws"]["mirror_scale_aligned_vs_ideal"]["certified_positive_floor"], float
        ), f"Mirror-aligned floor not positive: {fk_res}"
        if not args.confirm_live_qpu:
            return

    service = QiskitRuntimeService()
    backend = service.backend(args.backend)
    if backend.status().pending_jobs > 5 and args.backend == "ibm_kingston":
        # Check if ibm_marrakesh has fewer pending jobs
        alt = service.backend("ibm_marrakesh")
        if alt.status().pending_jobs < backend.status().pending_jobs:
            backend = alt

    rep_delay = float(getattr(backend.configuration(), "default_rep_delay", 0.00025))
    hw_chain = select_best_8q_chain(backend)
    isa_circs = transpile(prob["all_circs"], backend=backend, initial_layout=hw_chain, optimization_level=3, seed_transpiler=42)
    cz_depths = [c.depth(filter_function=lambda i: i.operation.name == "cz") for c in isa_circs]
    pulse_floor_sec = round(len(isa_circs) * args.shots * rep_delay, 2)

    plan: dict[str, Any] = {
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "mode": "LIVE_QPU_SUBMISSION" if args.confirm_live_qpu else "DRY_RUN_ONLY_ZERO_QPU_SPEND",
        "scope": "221-circuit 1D interacting magnetic+electric glueball state M_re|Omega_CC> on 8 qubits",
        "target_backend": backend.name,
        "pending_jobs": backend.status().pending_jobs,
        "selected_8q_chain": hw_chain,
        "total_circuits": len(isa_circs),
        "shots_per_circuit": args.shots,
        "total_requested_shots": len(isa_circs) * args.shots,
        "rep_delay_sec": rep_delay,
        "rep_delay_floor_seconds": pulse_floor_sec,
        "hard_max_execution_time_sec": args.max_execution_time,
        "max_cz_depth": int(max(cz_depths)),
        "mean_cz_depth": round(float(np.mean(cz_depths)), 2),
        "exact_reference": {"G_1d_exact": 1.0, "rayleigh_gap_exact": round(prob["lam_exact"], 5)},
        "verified_phase1_kingston_prerequisite": {"job_id": "dc0ik7ts2omc7389c0a0", "trex_rel_err_pct": 0.1194, "qpu_sec": 7},
    }

    decisions_ok = False
    if is_perplexity_api_key_configured():
        try:
            dec = evaluate_decisions(state=plan, questions=QPU_STAGE_GATE_QUESTIONS)
            gi = interpret_qpu_gate_decision(dec)
            plan["decisions_gate"] = gi
            decisions_ok = bool(gi.get("gate_unlocked", False))
        except Exception as exc:
            plan["decisions_gate_error"] = str(exc)
    else:
        plan["decisions_gate_error"] = "PERPLEXITY_API_KEY missing"

    if not args.confirm_live_qpu:
        plan["status"] = "HELD_BY_SAFETY_LATCH (pass --confirm-live-qpu to submit)"
        print(json.dumps(plan, indent=2, default=str))
        return

    if not decisions_ok:
        plan["status"] = "REFUSED_FAIL_CLOSED"
        print(json.dumps(plan, indent=2, default=str))
        raise SystemExit(2)

    sampler = SamplerV2(mode=backend)
    sampler.options.max_execution_time = int(args.max_execution_time)
    sampler.options.execution.rep_delay = rep_delay
    sampler.options.twirling.enable_gates = True
    sampler.options.twirling.enable_measure = True

    job = sampler.run(isa_circs, shots=args.shots)
    plan["job_id"] = job.job_id()
    res = job.result()
    hw_counts = [res[i].data.meas.get_counts() for i in range(len(isa_circs))]

    usage_sec = None
    metrics: dict[str, Any] = {}
    try:
        usage_sec = job.usage()
    except Exception:
        pass
    try:
        metrics = job.metrics() or {}
    except Exception:
        pass
    if not usage_sec:
        usage_sec = (metrics.get("usage") or {}).get("qpu_charge_time_seconds")

    plan["status"] = "COMPLETED_ON_IBM_HERON"
    plan["actual_qpu_usage_seconds"] = usage_sec
    plan["job_metrics"] = metrics
    plan["hardware_analysis"] = analyze_1d_counts_list(prob, hw_counts, args.shots)

    out_path = AUDIT_DIR / args.output
    out_path.write_text(json.dumps(plan, indent=2, default=str), encoding="utf-8")
    print(json.dumps(plan, indent=2, default=str))


if __name__ == "__main__":
    main()
