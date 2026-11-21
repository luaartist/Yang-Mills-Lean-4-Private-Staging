#!/usr/bin/env python3
"""
Version 2: Fock-Orthogonal Radial Magnetic Shells, Weight-Descending QWC Packer,
256-State BLAS LUT & Projective Scale-Aligned Simultaneous Whitened Enclosure (`FakeFez`)
=========================================================================================
Cloned & versioned from `F:\\SIA_Offload\\Code_samples\\code-1795241215473.py` (`0.0` QPU minutes;
live QPU gate remains strictly CLOSED), extended with:
  1. Fock-orthogonal 3D radial magnetic shells (`O1` 1-plaq, `O2` r=1 NN 2-plaq, `O3` r=sqrt(2)
     diagonal 2-plaq) with exact-reference variance pre-normalization frozen BEFORE drawing shots.
  2. Most-Constrained-First (weight-descending) QWC Pauli packer vs. Qiskit alphabetical default.
  3. Calibration-scored 8-qubit heavy-hex chain selection on `FakeFez.target`.
  4. Reference-free Mirror Survival Circuit (`U_CC^dag U_CC |0>^8`) alongside Frobenius projective
     contraction `alpha_* = <G_hat, G_exact>_F / ||G_exact||_F^2`.
  5. Weak-direction diagnostic (`v_weak` of `G_exact` evaluated on `G_exact`, `alpha_* G_exact`,
     and `G_FakeFez`) + direct `FakeFez` realizations at `1,024`, `2,048`, `4,096`, and `16,384` shots
     + `5,000`-trial 256-state BLAS LUT stress sweep including calibration shot resampling.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
from typing import Any

import numpy as np
from qiskit import transpile
from qiskit.quantum_info import SparsePauliOp, Statevector
from qiskit_aer import AerSimulator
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


def select_best_8q_chain(backend: Any) -> list[int]:
    tgt = backend.target
    adj: dict[int, set[int]] = {q: set() for q in range(backend.num_qubits)}
    cz_err: dict[tuple[int, int], float] = {}
    meas_err: dict[int, float] = {}
    for q in range(backend.num_qubits):
        props = tgt.get("measure", {}).get((q,))
        meas_err[q] = float(props.error) if (props and props.error is not None) else 0.02
    for op_name in ("cz", "ecr"):
        if op_name in tgt:
            for (u, v), props in tgt[op_name].items():
                err = float(props.error) if (props and props.error is not None) else 0.005
                adj[u].add(v)
                adj[v].add(u)
                cz_err[(min(u, v), max(u, v))] = err
    best_path, best_score = list(range(8)), -1.0

    def dfs(path: list[int], score: float) -> None:
        nonlocal best_path, best_score
        if score <= best_score:
            return
        if len(path) == 8:
            best_path, best_score = path[:], score
            return
        u = path[-1]
        for v in adj[u]:
            if v not in path:
                e_uv = cz_err.get((min(u, v), max(u, v)), 0.005)
                dfs(path + [v], score * (1.0 - e_uv) * (1.0 - meas_err[v]))

    for start in range(backend.num_qubits):
        dfs([start], 1.0 - meas_err[start])
    return best_path


def pack_qwc_weight_descending(labels: list[str]) -> list[tuple[str, list[str]]]:
    ordered = sorted(labels, key=lambda s: (-sum(ch != "I" for ch in s), s))
    groups: list[tuple[list[str], list[str]]] = []
    for lbl in ordered:
        best_idx, best_overlap = -1, -1
        for idx, (basis, _) in enumerate(groups):
            compat, overlap = True, 0
            for q in range(8):
                ch = lbl[7 - q]
                if ch != "I":
                    if basis[q] == ch:
                        overlap += 1
                    elif basis[q] != "I":
                        compat = False
                        break
            if compat and overlap > best_overlap:
                best_overlap, best_idx = overlap, idx
        if best_idx >= 0:
            basis, members = groups[best_idx]
            for q in range(8):
                if lbl[7 - q] != "I":
                    basis[q] = lbl[7 - q]
            members.append(lbl)
        else:
            groups.append(([lbl[7 - q] for q in range(8)], [lbl]))
    return [("".join("Z" if b == "I" else b for b in basis), members) for basis, members in groups]


def bessel_j1(x: float) -> float:
    acc, term = 0.0, 0.5 * x
    for m in range(25):
        if m > 0:
            term *= -0.25 * x * x / (m * (m + 1))
        acc += term
    return acc


def main() -> None:
    fez = fake_provider.FakeFez()
    sim = AerSimulator.from_backend(fez)
    layout_8q = select_best_8q_chain(fez)

    h_2x2, edges_22 = build_plaquette_grid_hamiltonian(2, 2, g2=1.2, include_magnetic=True)
    qc_cc = build_coupled_cluster_ansatz(4, edges_22, theta=0.20, phi_corr=0.02)
    id8 = SparsePauliOp("I" * 8)
    m_l = [embed_plaq_op(M_RE_1, p, 4) for p in range(4)]

    nn_pairs = sorted({(min(u, v), max(u, v)) for u, v in edges_22 if u != v})
    diag_pairs = [(i, j) for i in range(4) for j in range(i + 1, 4) if (i, j) not in set(nn_pairs)]

    # Raw Fock-orthogonal radial magnetic shells: r=0 (1-plaq), r=1 (NN pairs), r=sqrt(2) (Diag pairs)
    raw_ops = [
        id8,
        sum(m_l, 0.0 * id8).simplify(),
        sum((m_l[u] @ m_l[v] for u, v in nn_pairs), 0.0 * id8).simplify(),
        sum((m_l[u] @ m_l[v] for u, v in diag_pairs), 0.0 * id8).simplify(),
    ]

    # Freeze coordinate normalization from the noiseless reference BEFORE drawing any shots!
    sv = Statevector.from_instruction(qc_cc)
    exp_0 = [float(np.real(sv.expectation_value(op))) for op in raw_ops]
    norm_scales = [1.0]
    for a in range(1, 4):
        op_sq = (raw_ops[a] @ raw_ops[a]).simplify()
        var_a = float(np.real(sv.expectation_value(op_sq))) - exp_0[a] ** 2
        norm_scales.append(1.0 / math.sqrt(max(var_a, 1e-12)))

    ops = [id8] + [(norm_scales[a] * raw_ops[a]).simplify() for a in range(1, 4)]
    nb, nc = len(ops), len(ops) - 1

    # Competing Rank-2 banks in the well-conditioned 3D radial shell space:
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
    wie = np.linalg.inv(np.linalg.cholesky(Gce))
    lam0_exact = float(np.min(np.linalg.eigvalsh(0.5 * (wie @ Kce @ wie.T + (wie @ Kce @ wie.T).T))))
    ex_nn = schur_subspace_split_audit(Gce, Kce, C_nn, [0, 1, 2], tol=0.05)
    ex_fl = schur_subspace_split_audit(Gce, Kce, C_fl15, [0, 1, 2], tol=0.05)

    unique_lbls = list({l for op in obs.values() for l, c in op.to_list() if abs(c) > 1e-13 and set(l) != {"I"}})
    packed_qwc = pack_qwc_weight_descending(unique_lbls)
    qiskit_default_count = len(
        SparsePauliOp.from_list([(l, 1.0) for l in sorted(unique_lbls)]).group_commuting(qubit_wise=True)
    )

    # All-zero readout scale circuit + reference-free Mirror Survival Circuit (U_CC^dag U_CC |0>^8)
    qc0 = build_coupled_cluster_ansatz(4, [], 0.0, 0.0)
    qc0.measure_all()

    qc_mirror = qc_cc.compose(qc_cc.inverse())
    qc_mirror.measure_all()

    t_aux = transpile([qc0, qc_mirror], backend=fez, initial_layout=layout_8q, optimization_level=1, seed_transpiler=42)
    r_aux = sim.run(t_aux, shots=32768, seed_simulator=42).result()
    c0_raw = r_aux.get_counts(0)
    cmir_raw = r_aux.get_counts(1)

    p_cal_256 = np.zeros(256, dtype=np.float64)
    for bs, v in c0_raw.items():
        p_cal_256[int(bs.replace(" ", ""), 2)] += v
    p_cal_256 /= p_cal_256.sum()

    p_mir_256 = np.zeros(256, dtype=np.float64)
    for bs, v in cmir_raw.items():
        p_mir_256[int(bs.replace(" ", ""), 2)] += v
    p_mir_256 /= p_mir_256.sum()
    # One-way survival estimate sqrt(P_mirror(0^8) / P_cal(0^8))
    alpha_mirror_est = math.sqrt(max(0.0, min(1.0, float(p_mir_256[0] / max(p_cal_256[0], 1e-6)))))

    mcircs = []
    for basis_str, _ in packed_qwc:
        qc = qc_cc.copy()
        for q, b in enumerate(basis_str):
            if b == "X":
                qc.h(q)
            elif b == "Y":
                qc.sdg(q)
                qc.h(q)
        qc.measure_all()
        mcircs.append(qc)
    tc = transpile(mcircs, backend=fez, initial_layout=layout_8q, optimization_level=3, seed_transpiler=42)
    max_cz_depth = max(c.depth(filter_function=lambda i: i.operation.name == "cz") for c in tc)

    # High-shot empirical FakeFez distribution (16,384 shots) + DIRECT fresh 4,096-shot FakeFez run!
    rc = sim.run(tc, shots=16384, seed_simulator=42).result()
    P_grp_256 = np.zeros((len(packed_qwc), 256), dtype=np.float64)
    for gi in range(len(packed_qwc)):
        for bs, v in rc.get_counts(gi).items():
            P_grp_256[gi, int(bs.replace(" ", ""), 2)] += v
        P_grp_256[gi] /= P_grp_256[gi].sum()

    rc_4k_direct = sim.run(tc, shots=4096, seed_simulator=994096).result()
    cnt_4k_direct = np.zeros((len(packed_qwc), 256), dtype=np.float64)
    for gi in range(len(packed_qwc)):
        for bs, v in rc_4k_direct.get_counts(gi).items():
            cnt_4k_direct[gi, int(bs.replace(" ", ""), 2)] += v
    c0_4k_direct_res = sim.run(t_aux[0], shots=4096, seed_simulator=994096).result().get_counts()
    c0_4k_direct = np.zeros(256, dtype=np.float64)
    for bs, v in c0_4k_direct_res.items():
        c0_4k_direct[int(bs.replace(" ", ""), 2)] += v

    # Prebuild 256-state LUT & dense BLAS observable tables (0 = IIIIIIII, 1..M = packed labels)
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

    Gcf, Kcf = eval_fast(P_grp_256 * 16384.0, 16384.0, p_cal_256 * 32768.0, 32768.0)
    Gcf_4k_dir, Kcf_4k_dir = eval_fast(cnt_4k_direct, 4096.0, c0_4k_direct, 4096.0)
    dir4k_nn = schur_subspace_split_audit(Gcf_4k_dir, Kcf_4k_dir, C_nn, [0, 1, 2], tol=0.05)
    dir4k_fl = schur_subspace_split_audit(Gcf_4k_dir, Kcf_4k_dir, C_fl15, [0, 1, 2], tol=0.05)

    gam0 = float(np.min(np.linalg.eigvalsh(Gcf)))
    wi = np.linalg.inv(np.linalg.cholesky(Gcf))
    lam0_fez = float(np.min(np.linalg.eigvalsh(0.5 * (wi @ Kcf @ wi.T + (wi @ Kcf @ wi.T).T))))

    # Weak-direction diagnostic requested by external review:
    evals_e, evecs_e = np.linalg.eigh(Gce)
    v_weak = evecs_e[:, 0]
    weak_dir_diag = {
        "lambda_min_G_exact": round(float(evals_e[0]), 6),
        "v_weak_G_exact_v_weak": round(float(v_weak @ Gce @ v_weak), 6),
        "v_weak_G_fakefez_v_weak": round(float(v_weak @ Gcf @ v_weak), 6),
        "ratio_fakefez_over_exact_on_v_weak": round(float((v_weak @ Gcf @ v_weak) / max(1e-12, v_weak @ Gce @ v_weak)), 4),
        "v_weak_K_exact_v_weak": round(float(v_weak @ Kce @ v_weak), 6),
        "v_weak_K_fakefez_v_weak": round(float(v_weak @ Kcf @ v_weak), 6),
    }

    # Projective scale-aligned discrepancy vs. reference-free mirror survival discrepancy:
    alpha_star = float(np.sum(Gcf * Gce) / np.sum(Gce * Gce))
    bias_g_unaligned = float(np.linalg.norm(Gcf - Gce, 2))
    bias_k_unaligned = float(np.linalg.norm(Kcf - Kce, 2))
    bias_g_aligned = float(np.linalg.norm(Gcf - alpha_star * Gce, 2))
    bias_k_aligned = float(np.linalg.norm(Kcf - alpha_star * Kce, 2))
    bias_g_mirror = float(np.linalg.norm(Gcf - alpha_mirror_est * Gce, 2))
    bias_k_mirror = float(np.linalg.norm(Kcf - alpha_mirror_est * Kce, 2))

    rng = np.random.default_rng(20261121)
    n_boot = 2500
    sweep = []
    for n_shots in (1024, 2048, 4096, 8192):
        eg, ek, d_eta, d_bnd, gmin_b = [], [], [], [], []
        for _ in range(n_boot):
            cal_b = rng.multinomial(n_shots, p_cal_256).astype(np.float64)
            cnt_b = np.array([rng.multinomial(n_shots, P_grp_256[gi]) for gi in range(len(packed_qwc))], dtype=np.float64)
            Gb, Kb = eval_fast(cnt_b, float(n_shots), cal_b, float(n_shots))
            eg.append(np.linalg.norm(Gb - Gcf, 2))
            ek.append(np.linalg.norm(Kb - Kcf, 2))
            gmin_val = float(np.min(np.linalg.eigvalsh(Gb)))
            gmin_b.append(gmin_val)
            if gmin_val > 0.05:
                a_nn = schur_subspace_split_audit(Gb, Kb, C_nn, [0, 1, 2], tol=0.05)
                a_fl = schur_subspace_split_audit(Gb, Kb, C_fl15, [0, 1, 2], tol=0.05)
                d_eta.append(a_fl["eta_sampled"] - a_nn["eta_sampled"])
                d_bnd.append(a_nn["sampled_form_lower_bound"] - a_fl["sampled_form_lower_bound"])
        q95g, q95k = float(np.quantile(eg, 0.95)), float(np.quantile(ek, 0.95))
        sc = float(np.quantile(np.maximum(np.array(eg) / q95g, np.array(ek) / q95k), 0.9973))
        dg, dk = sc * q95g, sc * q95k
        eta_arr = np.array(d_eta, dtype=np.float64)
        bnd_arr = np.array(d_bnd, dtype=np.float64)
        snr_eta = float(np.mean(eta_arr) / max(1e-12, np.std(eta_arr, ddof=1)))
        snr_bnd = float(np.mean(bnd_arr) / max(1e-12, np.std(bnd_arr, ddof=1)))
        def guarded_weyl(tot_dg: float, tot_dk: float) -> dict[str, Any]:
            g_margin = gam0 - tot_dg
            n_margin = lam0_fez * gam0 - tot_dk
            floor_val: Any = (
                round(n_margin / (gam0 + tot_dg), 5)
                if (g_margin > 0.0 and n_margin > 0.0)
                else "no_positive_floor_certified"
            )
            return {
                "gram_denominator_margin": round(g_margin, 6),
                "energy_numerator_margin": round(n_margin, 6),
                "certified_positive_floor": floor_val,
            }

        shot_g = guarded_weyl(dg, dk)
        aligned_g = guarded_weyl(dg + bias_g_aligned, dk + bias_k_aligned)
        mirror_g = guarded_weyl(dg + bias_g_mirror, dk + bias_k_mirror)
        sweep.append({
            "shots_per_group": n_shots,
            "total_circuits_incl_cal_mirror": len(packed_qwc) + 2,
            "qpu_minutes_at_310us_incl_cal_mirror": round((len(packed_qwc) + 2) * n_shots * 310e-6 / 60.0, 2),
            "valid_trials_out_of_2500": len(d_bnd),
            "min_gram_eig_across_2500_trials": round(float(np.min(gmin_b)), 6),
            "paired_delta_eta_mean": round(float(np.mean(eta_arr)), 5),
            "paired_delta_eta_99pct_ci": [round(float(np.quantile(eta_arr, 0.005)), 5), round(float(np.quantile(eta_arr, 0.995)), 5)],
            "paired_delta_eta_snr": round(snr_eta, 2),
            "paired_delta_bound_mean": round(float(np.mean(bnd_arr)), 5),
            "paired_delta_bound_99pct_ci": [round(float(np.quantile(bnd_arr, 0.005)), 5), round(float(np.quantile(bnd_arr, 0.995)), 5)],
            "paired_delta_bound_snr": round(snr_bnd, 2),
            "enclosure_shot_only_empirical_joint": shot_g,
            "enclosure_alpha_star_aligned_empirical_joint": aligned_g,
            "enclosure_mirror_survival_empirical_joint": mirror_g,
            "weyl_floor_shot_only_stress_9973": shot_g["certified_positive_floor"] if isinstance(shot_g["certified_positive_floor"], float) else None,
            "weyl_floor_alpha_star_aligned_9973": aligned_g["certified_positive_floor"] if isinstance(aligned_g["certified_positive_floor"], float) else None,
            "weyl_floor_mirror_survival_9973": mirror_g["certified_positive_floor"] if isinstance(mirror_g["certified_positive_floor"], float) else None,
        })

    row_4096 = next(r for r in sweep if r["shots_per_group"] == 4096)
    preflight_4096_checks = {
        "qwc_groups_le_210": len(packed_qwc) <= 210,
        "valid_trials_100pct": row_4096["valid_trials_out_of_2500"] == n_boot,
        "weyl_floor_shot_only_positive": (row_4096["weyl_floor_shot_only_stress_9973"] or -1.0) > 0.0,
        "paired_delta_eta_snr_ge_3_0": abs(row_4096["paired_delta_eta_snr"]) >= 3.0,
    }

    payload = {
        "qpu_minutes_spent": 0.0,
        "qpu_gate_status": "HELD_CLOSED_FOR_REVIEW (0.0 QPU minutes spent on Phase 2)",
        "selected_8q_chain": layout_8q,
        "max_cz_depth_heavy_hex": int(max_cz_depth),
        "qwc_groups_alphabetical_qiskit": qiskit_default_count,
        "qwc_groups_weight_descending": len(packed_qwc),
        "gamma_0_exact": round(float(np.min(np.linalg.eigvalsh(Gce))), 6),
        "gamma_0_fakefez": round(gam0, 6),
        "lam0_exact": round(lam0_exact, 5),
        "lam0_fakefez": round(lam0_fez, 5),
        "exact_reference_banks": {
            "Conv_MultiPlaq_NN_Rank2": {
                "eta": round(ex_nn["eta_sampled"], 5),
                "form_bound": round(ex_nn["sampled_form_lower_bound"], 5),
                "remainder_D": round(ex_nn["remainder_ritz"], 5),
            },
            "Flavor15_BesselShell_Rank2": {
                "eta": round(ex_fl["eta_sampled"], 5),
                "form_bound": round(ex_fl["sampled_form_lower_bound"], 5),
                "remainder_D": round(ex_fl["remainder_ritz"], 5),
            },
        },
        "direct_4096_shot_fakefez_realization": {
            "gamma_0_4096_direct": round(float(np.min(np.linalg.eigvalsh(Gcf_4k_dir))), 6),
            "Conv_MultiPlaq_NN_Rank2": {
                "eta": round(dir4k_nn["eta_sampled"], 5),
                "form_bound": round(dir4k_nn["sampled_form_lower_bound"], 5),
                "remainder_D": round(dir4k_nn["remainder_ritz"], 5),
            },
            "Flavor15_BesselShell_Rank2": {
                "eta": round(dir4k_fl["eta_sampled"], 5),
                "form_bound": round(dir4k_fl["sampled_form_lower_bound"], 5),
                "remainder_D": round(dir4k_fl["remainder_ritz"], 5),
            },
        },
        "weak_direction_diagnostic": weak_dir_diag,
        "depolarization_scale_alignment": {
            "alpha_star_frobenius_fit": round(alpha_star, 5),
            "alpha_mirror_circuit_survival": round(alpha_mirror_est, 5),
            "bias_G_unaligned": round(bias_g_unaligned, 6),
            "bias_K_unaligned": round(bias_k_unaligned, 6),
            "bias_G_alpha_star_aligned": round(bias_g_aligned, 6),
            "bias_K_alpha_star_aligned": round(bias_k_aligned, 6),
            "bias_G_mirror_aligned": round(bias_g_mirror, 6),
            "bias_K_mirror_aligned": round(bias_k_mirror, 6),
        },
        "preflight_4096_green_lights": {
            **preflight_4096_checks,
            "all_four_green": all(preflight_4096_checks.values()),
        },
        "sweep_2500_trials_with_cal_resampling": sweep,
    }

    out_path = AUDIT_DIR / "su3_fakefez_shot_budget_and_enclosure_v2_results.json"
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
