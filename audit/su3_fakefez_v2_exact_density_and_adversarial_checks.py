#!/usr/bin/env python3
"""
Companion Exact Infinite-Shot Density-Matrix & Adversarial Protocol Audit for v2
================================================================================
Runs in ~5 seconds locally (`0.0` QPU minutes — Kingston remains strictly CLOSED) without
disturbing the running `v2` Monte-Carlo job, answering every adversarial review check:

  1. Payload Comparison (`pack_qwc_weight_descending` vs. Qiskit alphabetical QWC):
     - Exact circuit counts (including calibration + mirror circuits) vs. the 472-circuit
       5-minute ceiling at 2,048 shots & 310 us/shot.
     - Transpiled `CZ` gate count (mean/max) and `CZ` depth (mean/max) on `FakeFez` `layout_8q`.
  2. Exact Reference Support Diagnostics:
     - Full 3-eigenvalue spectrum of `G_exact` after unit-variance normalization on `sv_exact`.
     - Exact principal (canonical) angles in `G_exact` inner product between Rank-2
       `Conv_MultiPlaq_NN` (`span{O1, O2}`) and Rank-2 `Flavor15_BesselShell` (`span{O1, w1 O2 + w2 O3}`).
  3. Exact Infinite-Shot Noisy Density-Matrix Expectation (`E_FakeFez_inf[G_hat], E_FakeFez_inf[K_hat]`):
     - Extracts the exact 8-qubit `NoiseModel.from_backend(FakeFez(), warnings=False)` restricted to
       `layout_8q` and computes the EXACT infinite-shot probability vector `P_inf[gi, 0..255]` via
       `save_probabilities()` (zero finite-shot sampling variance!).
     - Separates true noise-model discrepancy (`G_noisy_inf - G_exact`) from finite-shot sampling
       variance along ALL directions and specifically along `v_weak`.
  4. Common-Scale Contraction Test (`alpha_G` vs. `alpha_K` vs. `alpha_mirror_inf`):
     - Tests whether noisy damping is actually scalar (`alpha_G == alpha_K`) or non-scalar, reporting
       both raw and aligned residuals for `G` and `K`.
  5. Numerator & Denominator Guarded Empirical Joint Bootstrap (`10,000` LUT draws from `P_inf`):
     - Reports `gram_denominator_margin = gamma_0 - delta_G` AND `energy_numerator_margin = Lambda_0 * gamma_0 - delta_K`
       separately, returning `"no_positive_floor_certified"` (`null`) whenever EITHER margin <= 0
       (matching Lean 4's `hδG1 : δ_G < γ₀` AND `hδK1 : δ_K ≤ Λ₀ * γ₀`).
     - Reports paired `[0.5%, 99.5%]` and `[0.135%, 99.865%]` intervals for `B_NN - B_Flavor` and
       explicit rejection reason counts across all 10,000 draws.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
from typing import Any

import numpy as np
from qiskit import QuantumCircuit, transpile
from qiskit.quantum_info import SparsePauliOp, Statevector
from qiskit_aer import AerSimulator
from qiskit_aer.noise import NoiseModel
from qiskit_ibm_runtime import fake_provider

AUDIT_DIR = pathlib.Path(r"c:\Users\walla\source\repos\Yang-Mills-Lean-4-Scaffold-Archive\audit")
sys.path.insert(0, str(AUDIT_DIR))

from qiskit_su3_heron_dryrun_and_decisions_gate import (  # noqa: E402
    M_RE_1,
    build_coupled_cluster_ansatz,
    build_plaquette_grid_hamiltonian,
    embed_plaq_op,
)
from su3_coupled_cluster_18q_and_fakefez_audit import schur_subspace_split_audit  # noqa: E402
from su3_fakefez_shot_budget_and_simultaneous_enclosure_audit_v2 import (  # noqa: E402
    bessel_j1,
    pack_qwc_weight_descending,
    select_best_8q_chain,
)


def extract_8q_sub_noisemodel(fez_backend: Any, layout_8q: list[int]) -> NoiseModel:
    """Build an exact 8-qubit NoiseModel (virtual qubits 0..7 <-> physical layout_8q) from FakeFez."""
    full_nm = NoiseModel.from_backend(fez_backend)
    phys_to_virt = {p: v for v, p in enumerate(layout_8q)}
    sub_nm = NoiseModel(basis_gates=full_nm.basis_gates)

    # Copy single- and two-qubit quantum errors on layout_8q
    for inst_name, qdict in full_nm._local_quantum_errors.items():
        for phys_tup, qerr in qdict.items():
            if all(p in phys_to_virt for p in phys_tup):
                virt_tup = tuple(phys_to_virt[p] for p in phys_tup)
                sub_nm.add_quantum_error(qerr, inst_name, virt_tup)

    # Copy local readout errors on layout_8q
    for phys_tup, rerr in full_nm._local_readout_errors.items():
        if all(p in phys_to_virt for p in phys_tup):
            virt_tup = tuple(phys_to_virt[p] for p in phys_tup)
            sub_nm.add_readout_error(rerr, virt_tup)

    return sub_nm


def remap_transpiled_to_8q(
    t_circ: QuantumCircuit, layout_8q: list[int]
) -> tuple[QuantumCircuit, list[int], list[int]]:
    """
    Project a 156-qubit transpiled ISA circuit (acting only on `layout_8q`) onto an 8-qubit
    circuit AND return `(qc8, clbit_to_virt_qubit, clbit_to_phys_qubit)` from its `measure`
    instructions so `optimization_level=3` final SWAP routing permutations are preserved 100%!
    """
    phys_to_virt = {p: v for v, p in enumerate(layout_8q)}
    qc8 = QuantumCircuit(8)
    clbit_to_virt = list(range(8))
    clbit_to_phys = list(layout_8q)
    for inst in t_circ.data:
        op_name = inst.operation.name
        if op_name == "barrier":
            continue
        if op_name == "measure":
            p_idx = t_circ.find_bit(inst.qubits[0]).index
            c_idx = t_circ.find_bit(inst.clbits[0]).index
            clbit_to_virt[c_idx] = phys_to_virt[p_idx]
            clbit_to_phys[c_idx] = p_idx
            continue
        p_indices = [t_circ.find_bit(q).index for q in inst.qubits]
        v_indices = [phys_to_virt[p] for p in p_indices]
        qc8.append(inst.operation, v_indices)
    qc8.save_probabilities()
    return qc8, clbit_to_virt, clbit_to_phys


def permute_and_apply_readout_256(
    probs_virt_256: np.ndarray,
    clbit_to_virt: list[int],
    clbit_to_phys: list[int],
    ro_1q_by_phys: dict[int, np.ndarray],
) -> np.ndarray:
    """
    Permute 8-qubit state probabilities from virtual-qubit order into classical-register (`meas[0..7]`)
    order (respecting `optimization_level=3` routing SWAPs!), then apply each measured physical qubit's
    exact 2x2 readout confusion matrix!
    """
    idx = np.arange(256, dtype=np.uint16)
    # Build source virtual index for each classical bitstring `c_int` in 0..255:
    # Bit `c` of `c_int` came from virtual qubit `v = clbit_to_virt[c]`!
    src_virt_idx = np.zeros(256, dtype=np.uint16)
    for c in range(8):
        v = clbit_to_virt[c]
        src_virt_idx |= ((idx >> c) & 1) << v
    p_cl = probs_virt_256[src_virt_idx]

    # Apply Kronecker product of 1-qubit readout confusion matrices in classical bit order (c=7 MSB .. c=0 LSB)
    R = ro_1q_by_phys[clbit_to_phys[7]]
    for c in range(6, -1, -1):
        R = np.kron(R, ro_1q_by_phys[clbit_to_phys[c]])
    out = R @ p_cl
    out = np.clip(out, 0.0, 1.0)
    return out / out.sum()


def compute_subspace_principal_angles_deg(G: np.ndarray, C1: np.ndarray, C2: np.ndarray) -> list[float]:
    """Principal angles (degrees) in the G-inner product between col(C1) and col(C2)."""
    L = np.linalg.cholesky(G)
    U1, _ = np.linalg.qr(L.T @ C1)
    U2, _ = np.linalg.qr(L.T @ C2)
    svals = np.clip(np.linalg.svd(U1.T @ U2, compute_uv=False), -1.0, 1.0)
    return [round(float( math.degrees(math.acos(s)) ), 4) for s in svals]


def main() -> None:
    fez = fake_provider.FakeFez()
    layout_8q = select_best_8q_chain(fez)

    h_2x2, edges_22 = build_plaquette_grid_hamiltonian(2, 2, g2=1.2, include_magnetic=True)
    qc_cc = build_coupled_cluster_ansatz(4, edges_22, theta=0.20, phi_corr=0.02)
    id8 = SparsePauliOp("I" * 8)
    m_l = [embed_plaq_op(M_RE_1, p, 4) for p in range(4)]

    nn_pairs = sorted({(min(u, v), max(u, v)) for u, v in edges_22 if u != v})
    diag_pairs = [(i, j) for i in range(4) for j in range(i + 1, 4) if (i, j) not in set(nn_pairs)]

    raw_ops = [
        id8,
        sum(m_l, 0.0 * id8).simplify(),
        sum((m_l[u] @ m_l[v] for u, v in nn_pairs), 0.0 * id8).simplify(),
        sum((m_l[u] @ m_l[v] for u, v in diag_pairs), 0.0 * id8).simplify(),
    ]

    sv = Statevector.from_instruction(qc_cc)
    exp_0 = [float(np.real(sv.expectation_value(op))) for op in raw_ops]
    norm_scales = [1.0]
    for a in range(1, 4):
        op_sq = (raw_ops[a] @ raw_ops[a]).simplify()
        var_a = float(np.real(sv.expectation_value(op_sq))) - exp_0[a] ** 2
        norm_scales.append(1.0 / math.sqrt(max(var_a, 1e-12)))

    ops = [id8] + [(norm_scales[a] * raw_ops[a]).simplify() for a in range(1, 4)]
    nb, nc = len(ops), len(ops) - 1

    C_nn = np.array([[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]], dtype=np.float64)
    k_fl15, r1 = 5.4114, 0.354
    w1 = abs(bessel_j1(k_fl15 * r1)) * math.exp(-0.12 * r1)
    w2 = abs(bessel_j1(k_fl15 * r1 * math.sqrt(2.0))) * math.exp(-0.12 * r1 * math.sqrt(2.0))
    wn = math.hypot(w1, w2)
    C_fl15 = np.array([[1.0, 0.0], [0.0, w1 / wn], [0.0, w2 / wn]], dtype=np.float64)

    obs: dict[str, SparsePauliOp] = {}
    for i in range(nb):
        for j in range(i, nb):
            obs[f"G_{i}_{j}"] = (0.5 * (ops[i] @ ops[j] + ops[j] @ ops[i])).simplify()
            obs[f"H_{i}_{j}"] = (0.5 * (ops[i] @ h_2x2 @ ops[j] + ops[j] @ h_2x2 @ ops[i])).simplify()

    def center_mats(Gm: np.ndarray, Hm: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        g00 = max(1e-8, float(Gm[0, 0]))
        e0 = float(Hm[0, 0] / g00)
        C = np.zeros((nb, nc), dtype=np.float64)
        for col, a in enumerate(range(1, nb)):
            C[a, col] = 1.0
            C[0, col] = -Gm[0, a] / g00
        Gc = 0.5 * (C.T @ Gm @ C + (C.T @ Gm @ C).T)
        Kc = 0.5 * (C.T @ (Hm - e0 * Gm) @ C + (C.T @ (Hm - e0 * Gm) @ C).T)
        return Gc, Kc

    Ge = np.array(
        [[float(np.real(sv.expectation_value(obs[f"G_{min(i,j)}_{max(i,j)}"]))) for j in range(nb)] for i in range(nb)]
    )
    He = np.array(
        [[float(np.real(sv.expectation_value(obs[f"H_{min(i,j)}_{max(i,j)}"]))) for j in range(nb)] for i in range(nb)]
    )
    Gce, Kce = center_mats(Ge, He)
    exact_evals, exact_evecs = np.linalg.eigh(Gce)
    principal_angles = compute_subspace_principal_angles_deg(Gce, C_nn, C_fl15)
    wie = np.linalg.inv(np.linalg.cholesky(Gce))
    lam0_exact = float(np.min(np.linalg.eigvalsh(0.5 * (wie @ Kce @ wie.T + (wie @ Kce @ wie.T).T))))

    # 1. Compare Weight-Descending QWC Packer vs. Qiskit Alphabetical QWC Packer on Transpiled Payloads
    unique_lbls = list({l for op in obs.values() for l, c in op.to_list() if abs(c) > 1e-13 and set(l) != {"I"}})
    packed_qwc = pack_qwc_weight_descending(unique_lbls)
    qiskit_grps = SparsePauliOp.from_list([(l, 1.0) for l in sorted(unique_lbls)]).group_commuting(qubit_wise=True)

    def build_meas_circs_from_bases(bases: list[str]) -> list[QuantumCircuit]:
        out = []
        for bstr in bases:
            qc = qc_cc.copy()
            for q, b in enumerate(bstr):
                if b == "X":
                    qc.h(q)
                elif b == "Y":
                    qc.sdg(q)
                    qc.h(q)
            qc.measure_all()
            out.append(qc)
        return out

    qiskit_bases = []
    for grp in qiskit_grps:
        b = ["Z"] * 8
        for lbl, _ in grp.to_list():
            for q in range(8):
                if lbl[7 - q] in ("X", "Y"):
                    b[q] = lbl[7 - q]
        qiskit_bases.append("".join(b))

    tc_weight = transpile(
        build_meas_circs_from_bases([b for b, _ in packed_qwc]),
        backend=fez,
        initial_layout=layout_8q,
        optimization_level=3,
        seed_transpiler=42,
    )
    tc_alpha = transpile(
        build_meas_circs_from_bases(qiskit_bases),
        backend=fez,
        initial_layout=layout_8q,
        optimization_level=3,
        seed_transpiler=42,
    )

    def summarize_isa_payload(t_list: list[QuantumCircuit]) -> dict[str, Any]:
        cz_depths = [c.depth(filter_function=lambda i: i.operation.name == "cz") for c in t_list]
        cz_counts = [c.count_ops().get("cz", 0) for c in t_list]
        n_tot_with_cal_mirror = len(t_list) + 2
        return {
            "qwc_measurement_circuits": len(t_list),
            "total_circuits_incl_cal_and_mirror": n_tot_with_cal_mirror,
            "margin_below_472_five_min_2048shot_ceiling": 472 - n_tot_with_cal_mirror,
            "est_minutes_at_2048_shots_310us": round(n_tot_with_cal_mirror * 2048 * 310e-6 / 60.0, 2),
            "est_minutes_at_4096_shots_310us": round(n_tot_with_cal_mirror * 4096 * 310e-6 / 60.0, 2),
            "cz_depth_max": int(max(cz_depths)),
            "cz_depth_mean": round(float(np.mean(cz_depths)), 2),
            "cz_count_max": int(max(cz_counts)),
            "cz_count_mean": round(float(np.mean(cz_counts)), 2),
        }

    payload_comparison = {
        "weight_descending_packer": summarize_isa_payload(tc_weight),
        "qiskit_alphabetical_default": summarize_isa_payload(tc_alpha),
    }

    # 2. Exact Infinite-Shot Density-Matrix Noisy Expectation on 8-Qubit Sub-NoiseModel!
    sub_nm = extract_8q_sub_noisemodel(fez, layout_8q)
    full_nm_ro = NoiseModel.from_backend(fez)
    ro_1q_by_phys: dict[int, np.ndarray] = {}
    for p in layout_8q:
        rerr = full_nm_ro._local_readout_errors.get((p,))
        ro_1q_by_phys[p] = (
            np.asarray(rerr.probabilities, dtype=np.float64).T if rerr is not None else np.eye(2, dtype=np.float64)
        )
    dm_sim = AerSimulator(method="density_matrix", noise_model=sub_nm)

    qc0 = build_coupled_cluster_ansatz(4, [], 0.0, 0.0)
    qc0.measure_all()
    qc_mir = qc_cc.compose(qc_cc.inverse())
    qc_mir.measure_all()
    t_aux = transpile([qc0, qc_mir], backend=fez, initial_layout=layout_8q, optimization_level=1, seed_transpiler=42)

    aux_mapped = [remap_transpiled_to_8q(c, layout_8q) for c in t_aux]
    grp_mapped = [remap_transpiled_to_8q(c, layout_8q) for c in tc_weight]

    res_dm_aux = dm_sim.run([m[0] for m in aux_mapped]).result()
    p_cal_inf = permute_and_apply_readout_256(
        np.asarray(res_dm_aux.data(0)["probabilities"], dtype=np.float64),
        aux_mapped[0][1],
        aux_mapped[0][2],
        ro_1q_by_phys,
    )
    p_mir_inf = permute_and_apply_readout_256(
        np.asarray(res_dm_aux.data(1)["probabilities"], dtype=np.float64),
        aux_mapped[1][1],
        aux_mapped[1][2],
        ro_1q_by_phys,
    )
    alpha_mir_inf = math.sqrt(max(0.0, min(1.0, float(p_mir_inf[0] / max(p_cal_inf[0], 1e-9)))))

    res_dm_grps = dm_sim.run([m[0] for m in grp_mapped]).result()
    P_grp_inf = np.array(
        [
            permute_and_apply_readout_256(
                np.asarray(res_dm_grps.data(gi)["probabilities"], dtype=np.float64),
                grp_mapped[gi][1],
                grp_mapped[gi][2],
                ro_1q_by_phys,
            )
            for gi in range(len(packed_qwc))
        ],
        dtype=np.float64,
    )

    # 256-state BLAS LUT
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

    Coeff_G = np.zeros((nb * nb, M + 1), dtype=np.float64)
    Coeff_H = np.zeros((nb * nb, M + 1), dtype=np.float64)
    for i in range(nb):
        for j in range(nb):
            row = i * nb + j
            for l, c in obs[f"G_{min(i,j)}_{max(i,j)}"].to_list():
                Coeff_G[row, lbl_to_idx[l]] += float(np.real(c))
            for l, c in obs[f"H_{min(i,j)}_{max(i,j)}"].to_list():
                Coeff_H[row, lbl_to_idx[l]] += float(np.real(c))

    def eval_fast(
        cnt_mat_256: np.ndarray, n_shots: float, cal_wts_256: np.ndarray, n_cal: float
    ) -> tuple[np.ndarray, np.ndarray]:
        zq = (QUBIT_SIGN_256 @ cal_wts_256) / n_cal
        scales = np.prod(np.where(active_q_mat, zq[None, :], 1.0), axis=1)
        raw_p = np.einsum("mi,mi->m", sign_mat, cnt_mat_256[grp_of_lbl_arr]) / n_shots
        p_full = np.empty(M + 1, dtype=np.float64)
        p_full[0] = 1.0
        p_full[1:] = np.clip(raw_p / np.where(np.abs(scales) > 1e-6, scales, 1e-6), -1.0, 1.0)
        return center_mats((Coeff_G @ p_full).reshape(nb, nb), (Coeff_H @ p_full).reshape(nb, nb))

    # Exact infinite-shot noisy expectation (zero shot variance!)
    Gc_inf, Kc_inf = eval_fast(P_grp_inf, 1.0, p_cal_inf, 1.0)
    inf_evals = np.linalg.eigvalsh(Gc_inf)
    gam0_inf = float(inf_evals[0])
    wi_inf = np.linalg.inv(np.linalg.cholesky(Gc_inf))
    lam0_inf = float(np.min(np.linalg.eigvalsh(0.5 * (wi_inf @ Kc_inf @ wi_inf.T + (wi_inf @ Kc_inf @ wi_inf.T).T))))
    inf_nn = schur_subspace_split_audit(Gc_inf, Kc_inf, C_nn, [0, 1, 2], tol=0.05)
    inf_fl = schur_subspace_split_audit(Gc_inf, Kc_inf, C_fl15, [0, 1, 2], tol=0.05)

    # 3. Test Common-Scale Contraction Hypothesis (alpha_G vs. alpha_K vs. alpha_mirror_inf) + Weak-Direction Residuals
    alpha_G = float(np.sum(Gc_inf * Gce) / np.sum(Gce * Gce))
    alpha_K = float(np.sum(Kc_inf * Kce) / np.sum(Kce * Kce))
    v_weak = exact_evecs[:, 0]

    common_scale_test = {
        "alpha_G_frobenius_on_inf_mean": round(alpha_G, 6),
        "alpha_K_frobenius_on_inf_mean": round(alpha_K, 6),
        "alpha_G_minus_alpha_K_mismatch": round(alpha_G - alpha_K, 6),
        "alpha_mirror_circuit_inf": round(alpha_mir_inf, 6),
        "raw_true_bias_G_op_inf": round(float(np.linalg.norm(Gc_inf - Gce, 2)), 6),
        "raw_true_bias_K_op_inf": round(float(np.linalg.norm(Kc_inf - Kce, 2)), 6),
        "aligned_alpha_G_true_bias_G_op_inf": round(float(np.linalg.norm(Gc_inf - alpha_G * Gce, 2)), 6),
        "aligned_alpha_G_true_bias_K_op_inf": round(float(np.linalg.norm(Kc_inf - alpha_G * Kce, 2)), 6),
        "weak_direction_v_weak": {
            "v_weak_G_exact": round(float(v_weak @ Gce @ v_weak), 6),
            "v_weak_G_noisy_inf": round(float(v_weak @ Gc_inf @ v_weak), 6),
            "v_weak_G_raw_residual": round(float(v_weak @ (Gc_inf - Gce) @ v_weak), 6),
            "v_weak_G_alpha_G_aligned_residual": round(float(v_weak @ (Gc_inf - alpha_G * Gce) @ v_weak), 6),
            "v_weak_K_exact": round(float(v_weak @ Kce @ v_weak), 6),
            "v_weak_K_noisy_inf": round(float(v_weak @ Kc_inf @ v_weak), 6),
            "v_weak_K_raw_residual": round(float(v_weak @ (Kc_inf - Kce) @ v_weak), 6),
            "v_weak_K_alpha_G_aligned_residual": round(float(v_weak @ (Kc_inf - alpha_G * Kce) @ v_weak), 6),
        },
    }

    # 4. 10,000-Draw Empirical Joint Bootstrap from Exact `P_grp_inf` with Strict Numerator & Denominator Guards!
    rng = np.random.default_rng(20261121)
    n_draws = 10000
    b_raw_G = float(np.linalg.norm(Gc_inf - Gce, 2))
    b_raw_K = float(np.linalg.norm(Kc_inf - Kce, 2))
    b_al_G = float(np.linalg.norm(Gc_inf - alpha_G * Gce, 2))
    b_al_K = float(np.linalg.norm(Kc_inf - alpha_G * Kce, 2))

    budget_rows = []
    for n_shots in (1024, 2048, 4096, 8192):
        eg, ek = [], []
        d_eta, d_bnd = [], []
        rej_reasons = {
            "non_psd_or_below_tol_0_05": 0,
            "rank_drop_in_bank": 0,
            "non_positive_energy_block_A_or_D": 0,
        }
        # Vectorized C-level multinomial draws in chunks of 500 -> ~10x faster!
        all_cal_draws = rng.multinomial(n_shots, p_cal_inf, size=n_draws).astype(np.float64)
        for chunk_start in range(0, n_draws, 500):
            c_sz = min(500, n_draws - chunk_start)
            chunk_cnts = rng.multinomial(n_shots, P_grp_inf, size=(c_sz, len(packed_qwc))).astype(np.float64)
            for idx_in_chunk in range(c_sz):
                cal_b = all_cal_draws[chunk_start + idx_in_chunk]
                cnt_b = chunk_cnts[idx_in_chunk]
                Gb, Kb = eval_fast(cnt_b, float(n_shots), cal_b, float(n_shots))
                eg.append(np.linalg.norm(Gb - Gc_inf, 2))
                ek.append(np.linalg.norm(Kb - Kc_inf, 2))
                if float(np.min(np.linalg.eigvalsh(Gb))) <= 0.05:
                    rej_reasons["non_psd_or_below_tol_0_05"] += 1
                    continue
                try:
                    a_nn = schur_subspace_split_audit(Gb, Kb, C_nn, [0, 1, 2], tol=0.05)
                    a_fl = schur_subspace_split_audit(Gb, Kb, C_fl15, [0, 1, 2], tol=0.05)
                except ValueError:
                    rej_reasons["non_positive_energy_block_A_or_D"] += 1
                    continue
                if a_nn["retained_rank"] < 2 or a_fl["retained_rank"] < 2:
                    rej_reasons["rank_drop_in_bank"] += 1
                    continue
                d_eta.append(a_fl["eta_sampled"] - a_nn["eta_sampled"])
                d_bnd.append(a_nn["sampled_form_lower_bound"] - a_fl["sampled_form_lower_bound"])

        q95g, q95k = float(np.quantile(eg, 0.95)), float(np.quantile(ek, 0.95))
        sc = float(np.quantile(np.maximum(np.array(eg) / q95g, np.array(ek) / q95k), 0.9973))
        dg, dk = sc * q95g, sc * q95k

        def guarded_floor(tot_dg: float, tot_dk: float) -> dict[str, Any]:
            gram_margin = gam0_inf - tot_dg
            num_margin = lam0_inf * gam0_inf - tot_dk
            certified = (
                round(num_margin / (gam0_inf + tot_dg), 5)
                if (gram_margin > 0.0 and num_margin > 0.0)
                else "no_positive_floor_certified"
            )
            return {
                "gram_denominator_margin": round(gram_margin, 6),
                "energy_numerator_margin": round(num_margin, 6),
                "certified_positive_floor": certified,
            }

        eta_arr = np.array(d_eta, dtype=np.float64)
        bnd_arr = np.array(d_bnd, dtype=np.float64)
        bnd_ci_99 = [round(float(np.quantile(bnd_arr, 0.005)), 5), round(float(np.quantile(bnd_arr, 0.995)), 5)]
        bnd_ci_9973 = [round(float(np.quantile(bnd_arr, 0.00135)), 5), round(float(np.quantile(bnd_arr, 0.99865)), 5)]
        eta_ci_9973 = [round(float(np.quantile(eta_arr, 0.00135)), 5), round(float(np.quantile(eta_arr, 0.99865)), 5)]

        budget_rows.append({
            "shots_per_group": n_shots,
            "total_circuits_incl_cal_mirror": len(packed_qwc) + 2,
            "est_minutes_at_310us": round((len(packed_qwc) + 2) * n_shots * 310e-6 / 60.0, 2),
            "valid_trials_out_of_10000": len(d_bnd),
            "rejection_reasons": rej_reasons,
            "paired_B_NN_minus_B_Flavor": {
                "mean": round(float(np.mean(bnd_arr)), 5),
                "std": round(float(np.std(bnd_arr, ddof=1)), 5),
                "snr": round(float(np.mean(bnd_arr) / max(1e-12, np.std(bnd_arr, ddof=1))), 2),
                "empirical_99pct_interval": bnd_ci_99,
                "empirical_9973pct_interval": bnd_ci_9973,
                "interval_9973_excludes_zero": bool(bnd_ci_9973[0] > 0.0 or bnd_ci_9973[1] < 0.0),
            },
            "paired_eta_Flavor_minus_eta_NN": {
                "mean": round(float(np.mean(eta_arr)), 5),
                "snr": round(float(np.mean(eta_arr) / max(1e-12, np.std(eta_arr, ddof=1))), 2),
                "empirical_9973pct_interval": eta_ci_9973,
                "interval_9973_excludes_zero": bool(eta_ci_9973[0] > 0.0 or eta_ci_9973[1] < 0.0),
            },
            "enclosures_empirical_joint_bootstrap_10000_draws": {
                "shot_only_around_noisy_inf_mean": guarded_floor(dg, dk),
                "raw_unaligned_vs_ideal": guarded_floor(dg + b_raw_G, dk + b_raw_K),
                "alpha_G_scale_aligned_vs_ideal": guarded_floor(dg + b_al_G, dk + b_al_K),
            },
        })

    out = {
        "qpu_minutes_spent": 0.0,
        "kingston_gate": "CLOSED",
        "selected_8q_chain": layout_8q,
        "payload_comparison": payload_comparison,
        "exact_reference_support": {
            "G_exact_full_spectrum": [round(float(x), 6) for x in exact_evals],
            "G_noisy_inf_full_spectrum": [round(float(x), 6) for x in inf_evals],
            "principal_angles_deg_NN_vs_Flavor15": principal_angles,
            "lam0_exact_common_3d": round(lam0_exact, 5),
            "lam0_noisy_inf_common_3d": round(lam0_inf, 5),
            "noisy_inf_Conv_MultiPlaq_NN_Rank2": {
                "retained_rank": inf_nn["retained_rank"],
                "eta": round(inf_nn["eta_sampled"], 5),
                "form_bound": round(inf_nn["sampled_form_lower_bound"], 5),
                "remainder_D": round(inf_nn["remainder_ritz"], 5),
            },
            "noisy_inf_Flavor15_BesselShell_Rank2": {
                "retained_rank": inf_fl["retained_rank"],
                "eta": round(inf_fl["eta_sampled"], 5),
                "form_bound": round(inf_fl["sampled_form_lower_bound"], 5),
                "remainder_D": round(inf_fl["remainder_ritz"], 5),
            },
        },
        "common_scale_contraction_test": common_scale_test,
        "empirical_joint_bootstrap_10000_draws": budget_rows,
    }

    out_path = AUDIT_DIR / "su3_fakefez_v2_exact_density_and_adversarial_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
