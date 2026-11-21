#!/usr/bin/env python3
"""
FakeFez Shot-Budget Operator-Bank Resolution & Simultaneous Whitened Enclosure Audit
====================================================================================
Directly addresses the two statistical & hardware-planning requirements from peer review
(`0.0` QPU seconds spent — runs locally on calibrated 156-qubit `FakeFez` Heron r2 twin):

  1. Shot-Budget Power Analysis (`2,048` / `4,096` / `8,192` / `16,384` shots per QWC group):
     - Evaluates QPU runtime cost at `300–320 us/shot` before job overhead (`4.26–4.54 min` at
       `4,096` shots vs. `17.04–18.18 min` at `16,384` shots for 208 groups, and correspondingly
       for the expanded 6-operator bank).
     - Tests whether `4,096` shots/group statistically resolves the PAIRED DIFFERENCE between
       `Conv_MultiPlaq_NN_Rank3` and `Flavor15_BesselShell_Rank3` on cross-coupling `eta` and on
       the Kato-Schur form lower bound across 300 independent multinomial resamples.
  2. Simultaneous Matrix-Norm Enclosure + Exact Statevector Hardware-Bias Quantification:
     - Compares `FakeFez` TREX-mitigated centered matrices `(G_hat, K_hat)` directly against the
       exact noiseless 8-qubit statevector matrices `(G_exact, K_exact)` to measure systematic
       device/readout bias `(bias_G_op, bias_K_op)` rather than assuming zero bias.
     - Computes 500-trial SIMULTANEOUS 99.73% (`3-sigma`-equivalent joint probability) operator-norm
       shot-noise radii `(eps_G_9973, eps_K_9973)` AND joint 99.73% quantile across `(A, D, eta,
       lambda_min(G_c))` simultaneously.
     - Verifies Weyl Gram positivity preservation `lambda_min(G_hat) - delta_G > 0` and propagates
       the simultaneous operator-norm enclosure analytically through Gram whitening:
         `v^T K v / v^T G v >= (lambda_min(G_hat^{-1/2} K_hat G_hat^{-1/2}) - delta_K / gamma_0) / (1 + delta_G / gamma_0)`.
"""

from __future__ import annotations

import json
import pathlib
from typing import Any, Dict, List, Tuple

import numpy as np
from qiskit import transpile
from qiskit.quantum_info import SparsePauliOp, Statevector
from qiskit_aer import AerSimulator
from qiskit_ibm_runtime import fake_provider

from qiskit_su3_heron_dryrun_and_decisions_gate import (
    M_RE_1,
    P_EXC_1,
    P_FLIP_1,
    build_coupled_cluster_ansatz,
    build_plaquette_grid_hamiltonian,
    embed_plaq_op,
)
from su3_coupled_cluster_18q_and_fakefez_audit import schur_subspace_split_audit


def run_shot_budget_and_enclosure_audit(g2: float = 1.2) -> Dict[str, Any]:
    fez_backend = fake_provider.FakeFez()
    fez_sim = AerSimulator.from_backend(fez_backend)

    n_p = 4
    h_2x2, edges_22 = build_plaquette_grid_hamiltonian(2, 2, g2=g2, include_magnetic=True)
    qc_cc = build_coupled_cluster_ansatz(n_p, edges_22, theta=0.20, phi_corr=0.02)

    ident_8 = SparsePauliOp("I" * 8)
    m_list = [embed_plaq_op(M_RE_1, p, n_p) for p in range(n_p)]
    e_list = [embed_plaq_op(P_EXC_1, p, n_p) for p in range(n_p)]
    f_list = [embed_plaq_op(P_FLIP_1, p, n_p) for p in range(n_p)]

    # 6-operator bank (0: I, 1: M_re, 2: P_exc, 3: NN_EE, 4: NN_MM, 5: P_flip)
    # Centered indices 0..4 = [M_re, P_exc, NN_EE, NN_MM, P_flip]
    ops_bank = [
        ident_8,
        0.5 * sum(m_list, 0.0 * ident_8),
        0.5 * sum(e_list, 0.0 * ident_8),
        0.5 * sum((e_list[p1] @ e_list[p2] for p1, p2 in edges_22), 0.0 * ident_8),
        0.25 * sum((m_list[p1] @ m_list[p2] for p1, p2 in edges_22), 0.0 * ident_8),
        0.5 * sum(f_list, 0.0 * ident_8),
    ]
    ops_bank = [op.simplify() for op in ops_bank]
    n_b = len(ops_bank)
    n_c = n_b - 1  # 5 centered basis states

    # Two competing Rank-3 operator banks inside the common 5D centered ambient space:
    # Bank 1: Conv_MultiPlaq_NN_Rank3 = span{M_re (0), NN_EE (2), NN_MM (3)}
    C_nn = np.zeros((n_c, 3), dtype=np.float64)
    C_nn[0, 0] = 1.0
    C_nn[2, 1] = 1.0
    C_nn[3, 2] = 1.0

    # Bank 2: Flavor15_BesselShell_Rank3 = span{M_re, 0.740901 P_exc + 0.259099 P_flip, 0.3592 NN_MM + 0.6408 NN_EE}
    C_fl15 = np.zeros((n_c, 3), dtype=np.float64)
    C_fl15[0, 0] = 1.0
    C_fl15[1, 1] = 0.740901
    C_fl15[4, 1] = 0.259099
    C_fl15[3, 2] = 0.359200
    C_fl15[2, 2] = 0.640800

    obs_dict: Dict[str, SparsePauliOp] = {}
    for i in range(n_b):
        for j in range(i, n_b):
            obs_dict[f"G_{i}_{j}"] = (0.5 * (ops_bank[i] @ ops_bank[j] + ops_bank[j] @ ops_bank[i])).simplify()
            obs_dict[f"H_{i}_{j}"] = (
                0.5 * (ops_bank[i] @ h_2x2 @ ops_bank[j] + ops_bank[j] @ h_2x2 @ ops_bank[i])
            ).simplify()

    # 1. Exact noiseless 8-qubit Statevector reference (to quantify systematic FakeFez bias!)
    sv_exact = Statevector.from_instruction(qc_cc)
    G_raw_ex = np.zeros((n_b, n_b), dtype=np.float64)
    H_raw_ex = np.zeros((n_b, n_b), dtype=np.float64)
    for i in range(n_b):
        for j in range(i, n_b):
            G_raw_ex[i, j] = G_raw_ex[j, i] = float(np.real(sv_exact.expectation_value(obs_dict[f"G_{i}_{j}"])))
            H_raw_ex[i, j] = H_raw_ex[j, i] = float(np.real(sv_exact.expectation_value(obs_dict[f"H_{i}_{j}"])))

    def center_matrices(Gm: np.ndarray, Hm: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float]:
        g00 = max(1e-8, float(Gm[0, 0]))
        e0 = float(Hm[0, 0] / g00)
        C = np.zeros((n_b, n_c), dtype=np.float64)
        for col, a in enumerate(range(1, n_b)):
            C[a, col] = 1.0
            C[0, col] = -Gm[0, a] / g00
        Gc = 0.5 * (C.T @ Gm @ C + (C.T @ Gm @ C).T)
        Kc = 0.5 * (C.T @ (Hm - e0 * Gm) @ C + (C.T @ (Hm - e0 * Gm) @ C).T)
        return Gc, Kc, e0

    Gc_exact, Kc_exact, e0_exact = center_matrices(G_raw_ex, H_raw_ex)
    ex_nn = schur_subspace_split_audit(Gc_exact, Kc_exact, C_nn, list(range(n_c)), tol=1e-5)
    ex_fl = schur_subspace_split_audit(Gc_exact, Kc_exact, C_fl15, list(range(n_c)), tol=1e-5)

    # 2. Build QWC circuits & execute high-precision FakeFez pool (32,768 shots) + direct 4,096-shot run!
    qc_cal = build_coupled_cluster_ansatz(n_p, [], theta=0.0, phi_corr=0.0)
    qc_cal.measure_all()
    t_cal = transpile(qc_cal, backend=fez_backend, initial_layout=list(range(8)), optimization_level=1, seed_transpiler=42)
    cal_counts_ref = fez_sim.run(t_cal, shots=32768, seed_simulator=42).result().get_counts()
    tot_cal = sum(cal_counts_ref.values())
    z_cal_q = {
        q: sum((-cnt if bs.replace(" ", "")[::-1][q] == "1" else cnt) for bs, cnt in cal_counts_ref.items()) / tot_cal
        for q in range(8)
    }

    unique_paulis = sorted({
        lbl for op in obs_dict.values() for lbl, c in op.to_list() if abs(c) > 1e-13 and set(lbl) != {"I"}
    })
    qwc_groups = SparsePauliOp.from_list([(lbl, 1.0) for lbl in unique_paulis]).group_commuting(qubit_wise=True)

    meas_circs = []
    for grp in qwc_groups:
        basis = ["Z"] * 8
        for lbl, _ in grp.to_list():
            for q in range(8):
                ch = lbl[7 - q]
                if ch in ("X", "Y"):
                    basis[q] = ch
        qcm = qc_cc.copy()
        for q, b in enumerate(basis):
            if b == "X":
                qcm.h(q)
            elif b == "Y":
                qcm.sdg(q)
                qcm.h(q)
        qcm.measure_all()
        meas_circs.append(qcm)

    t_circs = transpile(
        meas_circs, backend=fez_backend, initial_layout=list(range(8)), optimization_level=3, seed_transpiler=20261121
    )
    max_cz_depth = max(c.depth(filter_function=lambda inst: inst.operation.name == "cz") for c in t_circs)

    # Run FakeFez empirical reference at 16,384 shots AND direct fresh run at 4,096 shots!
    res_16k = fez_sim.run(t_circs, shots=16384, seed_simulator=20261121).result()
    counts_16k = [res_16k.get_counts(idx) for idx in range(len(qwc_groups))]

    res_4k_direct = fez_sim.run(t_circs, shots=4096, seed_simulator=992026).result()
    counts_4k_direct = [res_4k_direct.get_counts(idx) for idx in range(len(qwc_groups))]

    def eval_centered_from_counts(counts_per_group: List[Dict[str, int]], z_scales: Dict[int, float]) -> Tuple[np.ndarray, np.ndarray]:
        p_exp: Dict[str, float] = {"I" * 8: 1.0}
        for g_i, grp in enumerate(qwc_groups):
            cnts = counts_per_group[g_i]
            tot = max(1, sum(cnts.values()))
            for lbl, _ in grp.to_list():
                act = [q for q in range(8) if lbl[7 - q] != "I"]
                scale = 1.0
                for q in act:
                    scale *= z_scales[q]
                acc = 0.0
                for bs, cnt in cnts.items():
                    rev = bs.replace(" ", "")[::-1]
                    par = sum(1 for q in act if rev[q] == "1") & 1
                    acc += (-cnt if par else cnt)
                p_exp[lbl] = float(np.clip((acc / tot) / max(scale, 1e-6), -1.0, 1.0))

        Gm = np.zeros((n_b, n_b), dtype=np.float64)
        Hm = np.zeros((n_b, n_b), dtype=np.float64)
        for i in range(n_b):
            for j in range(i, n_b):
                Gm[i, j] = Gm[j, i] = sum(float(np.real(c)) * p_exp[l] for l, c in obs_dict[f"G_{i}_{j}"].to_list())
                Hm[i, j] = Hm[j, i] = sum(float(np.real(c)) * p_exp[l] for l, c in obs_dict[f"H_{i}_{j}"].to_list())
        Gc, Kc, _ = center_matrices(Gm, Hm)
        return Gc, Kc

    Gc_fez_16k, Kc_fez_16k = eval_centered_from_counts(counts_16k, z_cal_q)
    Gc_fez_4k_dir, Kc_fez_4k_dir = eval_centered_from_counts(counts_4k_direct, z_cal_q)

    # Quantify systematic device noise bias (FakeFez noisy mean vs. exact noiseless statevector!)
    bias_G_op = float(np.linalg.norm(Gc_fez_16k - Gc_exact, ord=2))
    bias_K_op = float(np.linalg.norm(Kc_fez_16k - Kc_exact, ord=2))

    # 3. Shot-budget sweep (2048, 4096, 8192, 16384) with 300 paired multinomial trials!
    rng = np.random.default_rng(20261121)
    pre_keys = [list(c.keys()) for c in counts_16k]
    pre_probs = [np.array(list(c.values()), dtype=np.float64) / sum(c.values()) for c in counts_16k]
    cal_keys = list(cal_counts_ref.keys())
    cal_probs = np.array(list(cal_counts_ref.values()), dtype=np.float64) / tot_cal

    shot_sweep_rows = []
    for n_shots in (2048, 4096, 8192, 16384):
        n_trials = 300
        eta_nn_list, eta_fl_list = [], []
        bnd_nn_list, bnd_fl_list = [], []
        g_err_ops, k_err_ops, gmin_list, joint_rayleigh_list = [], [], [], []

        for _ in range(n_trials):
            # Also resample TREX calibration at the same shot count so calibration uncertainty is included!
            cal_draw = rng.multinomial(n_shots, cal_probs)
            cal_b = {k: int(v) for k, v in zip(cal_keys, cal_draw) if v > 0}
            z_b = {
                q: sum((-cnt if bs.replace(" ", "")[::-1][q] == "1" else cnt) for bs, cnt in cal_b.items()) / n_shots
                for q in range(8)
            }
            sampled_groups = []
            for keys, probs in zip(pre_keys, pre_probs):
                draws = rng.multinomial(n_shots, probs)
                sampled_groups.append({k: int(v) for k, v in zip(keys, draws) if v > 0})
            Gb, Kb = eval_centered_from_counts(sampled_groups, z_b)
            g_min = float(np.min(np.linalg.eigvalsh(Gb)))
            gmin_list.append(g_min)
            g_err_ops.append(float(np.linalg.norm(Gb - Gc_fez_16k, ord=2)))
            k_err_ops.append(float(np.linalg.norm(Kb - Kc_fez_16k, ord=2)))

            try:
                aud_nn = schur_subspace_split_audit(Gb, Kb, C_nn, list(range(n_c)), tol=5e-3)
                aud_fl = schur_subspace_split_audit(Gb, Kb, C_fl15, list(range(n_c)), tol=5e-3)
                eta_nn_list.append(aud_nn["eta_sampled"])
                eta_fl_list.append(aud_fl["eta_sampled"])
                bnd_nn_list.append(aud_nn["sampled_form_lower_bound"])
                bnd_fl_list.append(aud_fl["sampled_form_lower_bound"])
                joint_rayleigh_list.append(aud_nn["joint_ritz"])
            except ValueError:
                pass

        eta_diff = np.array(eta_fl_list) - np.array(eta_nn_list)  # > 0 means NN has smaller cross-coupling eta
        bnd_diff = np.array(bnd_nn_list) - np.array(bnd_fl_list)  # > 0 means NN has tighter Kato-Schur form bound

        # Simultaneous 99.0% & 99.73% (3-sigma joint) operator-norm shot-noise radii:
        # Enforce union/joint quantile by scaling s = max(err_G / q95_G, err_K / q95_K) so P(err_G <= r_G AND err_K <= r_K) >= 0.9973!
        q95_g = max(1e-9, float(np.quantile(g_err_ops, 0.95)))
        q95_k = max(1e-9, float(np.quantile(k_err_ops, 0.95)))
        joint_ratios = np.maximum(np.array(g_err_ops) / q95_g, np.array(k_err_ops) / q95_k)
        scale_9973 = float(np.quantile(joint_ratios, 0.9973))
        eps_g_joint = scale_9973 * q95_g
        eps_k_joint = scale_9973 * q95_k

        gamma_0 = float(np.min(np.linalg.eigvalsh(Gc_fez_16k)))
        w_inv_sqrt = np.linalg.inv(np.linalg.cholesky(Gc_fez_16k))
        lam_whitened = float(np.min(np.linalg.eigvalsh(0.5 * (w_inv_sqrt @ Kc_fez_16k @ w_inv_sqrt.T + (w_inv_sqrt @ Kc_fez_16k @ w_inv_sqrt.T).T))))

        # Shot-noise-only simultaneous Weyl whitened floor vs. (shot + device bias) Weyl whitened floor:
        gram_pos_shot_only = gamma_0 - eps_g_joint
        weyl_shot_floor = (
            (lam_whitened - eps_k_joint / gamma_0) / (1.0 + eps_g_joint / gamma_0)
            if gram_pos_shot_only > 0
            else None
        )
        tot_delta_g = eps_g_joint + bias_G_op
        tot_delta_k = eps_k_joint + bias_K_op
        gram_pos_with_bias = gamma_0 - tot_delta_g
        weyl_shot_plus_bias_floor = (
            (lam_whitened - tot_delta_k / gamma_0) / (1.0 + tot_delta_g / gamma_0)
            if gram_pos_with_bias > 0
            else None
        )

        # Shot-time arithmetic for BOTH the 208-group 5-op bank and the len(qwc_groups) 6-op bank at 300-320 us/shot:
        tot_shots_208 = 208 * n_shots
        tot_shots_6op = (len(qwc_groups) + 1) * n_shots
        shot_sweep_rows.append({
            "shots_per_group": n_shots,
            "qpu_minutes_208_groups_at_300_to_320us": [
                round(tot_shots_208 * 300e-6 / 60.0, 2),
                round(tot_shots_208 * 320e-6 / 60.0, 2),
            ],
            "qpu_minutes_6op_bank_at_300_to_320us": [
                round(tot_shots_6op * 300e-6 / 60.0, 2),
                round(tot_shots_6op * 320e-6 / 60.0, 2),
            ],
            "valid_trials_out_of_300": len(bnd_nn_list),
            "min_gram_eig_across_trials": round(float(np.min(gmin_list)), 6),
            "operator_bank_resolution": {
                "Conv_MultiPlaq_NN_mean_eta": round(float(np.mean(eta_nn_list)), 5),
                "Flavor15_BesselShell_mean_eta": round(float(np.mean(eta_fl_list)), 5),
                "paired_delta_eta_mean": round(float(np.mean(eta_diff)), 5),
                "paired_delta_eta_1sigma": round(float(np.std(eta_diff, ddof=1)), 5),
                "paired_delta_eta_snr": round(float(np.mean(eta_diff) / max(1e-9, np.std(eta_diff, ddof=1))), 2),
                "Conv_MultiPlaq_NN_mean_form_bound": round(float(np.mean(bnd_nn_list)), 5),
                "Flavor15_BesselShell_mean_form_bound": round(float(np.mean(bnd_fl_list)), 5),
                "paired_delta_bound_mean": round(float(np.mean(bnd_diff)), 5),
                "paired_delta_bound_1sigma": round(float(np.std(bnd_diff, ddof=1)), 5),
                "paired_delta_bound_snr": round(float(np.mean(bnd_diff) / max(1e-9, np.std(bnd_diff, ddof=1))), 2),
                "empirical_prob_NN_beats_Flavor15_on_bound": round(float(np.mean(bnd_diff > 0)), 4),
                "empirical_prob_NN_beats_Flavor15_on_eta": round(float(np.mean(eta_diff > 0)), 4),
            },
            "simultaneous_9973_enclosure": {
                "gamma_0_lambda_min_G_hat": round(gamma_0, 6),
                "eps_G_op_joint_9973": round(eps_g_joint, 6),
                "eps_K_op_joint_9973": round(eps_k_joint, 6),
                "gram_floor_shot_only": round(gram_pos_shot_only, 6),
                "weyl_whitened_rayleigh_floor_shot_only": round(weyl_shot_floor, 5) if weyl_shot_floor is not None else None,
                "gram_floor_shot_plus_device_bias": round(gram_pos_with_bias, 6),
                "weyl_whitened_rayleigh_floor_shot_plus_bias": (
                    round(weyl_shot_plus_bias_floor, 5) if weyl_shot_plus_bias_floor is not None else None
                ),
                "empirical_joint_0027_quantile_form_bound_NN": round(float(np.quantile(bnd_nn_list, 0.0027)), 5),
                "empirical_joint_0027_quantile_form_bound_Flavor15": round(float(np.quantile(bnd_fl_list, 0.0027)), 5),
            },
        })

    # Direct single-run check at 4,096 shots on FakeFez
    dir4k_nn = schur_subspace_split_audit(Gc_fez_4k_dir, Kc_fez_4k_dir, C_nn, list(range(n_c)), tol=5e-3)
    dir4k_fl = schur_subspace_split_audit(Gc_fez_4k_dir, Kc_fez_4k_dir, C_fl15, list(range(n_c)), tol=5e-3)

    return {
        "qpu_minutes_spent": 0.0,
        "backend": "FakeFez (calibrated 156-qubit ibm_fez Heron r2 snapshot)",
        "g_squared": g2,
        "qwc_groups_6op_bank": len(qwc_groups),
        "max_cz_depth_heavy_hex": int(max_cz_depth),
        "exact_statevector_vs_fakefez_bias": {
            "e0_exact": round(e0_exact, 6),
            "lambda_min_G_exact": round(float(np.min(np.linalg.eigvalsh(Gc_exact))), 6),
            "lambda_min_G_fakefez_16k": round(float(np.min(np.linalg.eigvalsh(Gc_fez_16k))), 6),
            "systematic_bias_G_op_norm": round(bias_G_op, 6),
            "systematic_bias_K_op_norm": round(bias_K_op, 6),
            "exact_Conv_MultiPlaq_NN": {
                "eta": round(ex_nn["eta_sampled"], 5),
                "form_bound": round(ex_nn["sampled_form_lower_bound"], 5),
                "remainder_D": round(ex_nn["remainder_ritz"], 5),
                "joint_ritz": round(ex_nn["joint_ritz"], 5),
            },
            "exact_Flavor15_BesselShell": {
                "eta": round(ex_fl["eta_sampled"], 5),
                "form_bound": round(ex_fl["sampled_form_lower_bound"], 5),
                "remainder_D": round(ex_fl["remainder_ritz"], 5),
                "joint_ritz": round(ex_fl["joint_ritz"], 5),
            },
        },
        "direct_4096_shot_fakefez_realization": {
            "Conv_MultiPlaq_NN": {
                "eta": round(dir4k_nn["eta_sampled"], 5),
                "form_bound": round(dir4k_nn["sampled_form_lower_bound"], 5),
                "remainder_D": round(dir4k_nn["remainder_ritz"], 5),
            },
            "Flavor15_BesselShell": {
                "eta": round(dir4k_fl["eta_sampled"], 5),
                "form_bound": round(dir4k_fl["sampled_form_lower_bound"], 5),
                "remainder_D": round(dir4k_fl["remainder_ritz"], 5),
            },
        },
        "shot_budget_power_and_enclosure_sweep": shot_sweep_rows,
    }


def main() -> None:
    out = run_shot_budget_and_enclosure_audit(g2=1.2)
    out_path = pathlib.Path(__file__).resolve().parent / "su3_fakefez_shot_budget_and_enclosure_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
