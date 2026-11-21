#!/usr/bin/env python3
"""
Full 729-Flavor Catalog Sweep with Held-Out Coupling Transfer & Search-Matched 729 Controls
===========================================================================================
Tests all 729 recipes from `729_FLAVOR_MATHEMATICAL_PROFILES` inside the 8-operator space of
the `3x3` (`18q`, `3^9 = 19,683` product-qutrit states) Coupled-Cluster encoded model (`0.0` QPU
minutes; strictly separate from Track A's untruncated Wilson-lattice Hilbert space):

  1. Exact G-Support Projection (Zero `1e-10 * I` Regularizer) & Full-Precision Ranking:
     - Projects `(G_cent, K_cent)` onto the strict numerical support `eig(G_cent) > 1e-5` before
       any SVD or Schur split, so regularizers never invent artificial directions.
     - Verifies `retained_rank == 3` (`complement_rank >= 1`) for every candidate, counting and
       excluding rank-deficient banks from all Rank-3 leaderboards and win counts.
     - Ranks at full `float64` precision before rounding for JSON output.
  2. Equal-Budget 729-Try Non-Catalog Controls:
     - Control A (`Isotropic_Haar_729`): 729 random unit rays under the exact same `M_re` anchor
       and nearest-neighbor + full-ray 3-column template.
     - Control B (`Marginal_Shuffled_Shell_729`): 729 non-catalog Bessel-shell rays drawn from
       independently shuffled marginal profile columns (preserving parameter ranges while
       destroying the catalog's joint `(x,y,z)` / profile structure).
  3. Held-Out Cross-Coupling Transfer (`Select at g^2 = 1.2 -> Freeze C -> Test at g^2 = 0.8 & 2.0`,
     and `Select at g^2 = 2.0 -> Freeze C -> Test at g^2 = 1.2 & 0.8`):
     - Evaluates frozen winners without re-selection at held-out couplings.
  4. Weighted vs. Unweighted Collective 729-Dictionary SVD Control:
     - Compares `gluon * stability * strong`-weighted SVD against unweighted (`w_f = 1`) SVD on
       the fixed `G`-support, reporting principal angles and `dictionary_gram_variance_share_pct`.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
from typing import Any

import numpy as np
import scipy.sparse as sp

AUDIT_DIR = pathlib.Path(r"c:\Users\walla\source\repos\Yang-Mills-Lean-4-Scaffold-Archive\audit")
PROFILES_DIR = pathlib.Path(r"C:\Users\walla\source\repos\729_FLAVOR_MATHEMATICAL_PROFILES")
sys.path.insert(0, str(AUDIT_DIR))

from su3_coupled_cluster_18q_and_fakefez_audit import (  # noqa: E402
    build_qutrit_torus_operators,
    coupled_cluster_qutrit_state,
    schur_subspace_split_audit,
)


def bessel_j1(x: float) -> float:
    acc, term = 0.0, 0.5 * x
    for m in range(28):
        if m > 0:
            term *= -0.25 * x * x / (m * (m + 1))
        acc += term
    return acc


def load_all_729_profiles() -> list[dict[str, Any]]:
    out = []
    for fid in range(1, 730):
        p = PROFILES_DIR / f"FLAVOR_{fid:03d}_PROFILES" / "mathematical_properties.json"
        d = json.loads(p.read_text(encoding="utf-8"))
        idx0 = fid - 1
        x_c, rem = idx0 // 81, idx0 % 81
        y_c, z_c = rem // 9, rem % 9
        out.append({
            "flavor_id": fid,
            "fin9_xyz": [x_c, y_c, z_c],
            "a2_weight_k_ell": [x_c - y_c, y_c - z_c],
            "freq": float(d["resonance_data"]["fundamental_frequency"]),
            "stability": float(d["resonance_data"]["stability_factor"]),
            "strong": float(d["interaction_coefficients"]["strong_dimensional"]),
            "gluon_sim": float(d["boson_equivalents"]["gluon"]),
            "color_dim": int(d["quantum_numbers"]["color_dimension"]),
            "coherence": float(d["mathematical_properties"]["quantum_coherence"]),
            "coords_5d": [float(v) for v in d["dimensional_coordinates"]],
        })
    assert len(out) == 729
    return out


def flavor_to_8d_shell_vector(f: dict[str, Any]) -> np.ndarray:
    """
    Deterministic recipe mapping one profile `f` to a unit direction in the 8-operator space:
      0:O1_Plaq_Mre, 1:O2_Plaq_Pexc, 2:O3_Local_Msq, 3:O4_NN_2Plaq_MM,
      4:O5_NN_2Plaq_EE, 5:O6_Diag_2Plaq_MM, 6:O7_Diag_2Plaq_EE, 7:O8_Corner_3Plaq_MMM.
    """
    c0, c1, c2, c3, c4 = f["coords_5d"]
    kw, lw = f["a2_weight_k_ell"]
    a2_casimir = math.sqrt(float(kw * kw + kw * lw + lw * lw)) / 8.0
    k = f["freq"] * (0.45 + 0.85 * a2_casimir + 0.15 * c0)
    gam = max(0.02, (1.0 - f["stability"]) * (0.5 + 0.2 * c3))
    r0 = 0.35

    j_0 = bessel_j1(k * 0.5 * r0) * math.exp(-gam * 0.5 * r0)
    j_1 = bessel_j1(k * 1.0 * r0) * math.exp(-gam * 1.0 * r0)
    j_2 = bessel_j1(k * math.sqrt(2.0) * r0) * math.exp(-gam * math.sqrt(2.0) * r0)
    j_3 = bessel_j1(k * math.sqrt(3.0) * r0) * math.exp(-gam * math.sqrt(3.0) * r0)

    th_em = math.atan2(c1, c2 + 1e-9)
    m_mix = math.cos(th_em)
    e_mix = math.sin(th_em) * (0.3 + f["strong"] * 5.0)
    quad_mix = math.tanh(0.35 * (c4 - 1.5)) * (1.0 if kw >= lw else -1.0)

    vec = np.array([
        m_mix * j_0,
        e_mix * j_0,
        quad_mix * j_0,
        m_mix * math.cos(0.3 * c0) * j_1,
        e_mix * math.sin(0.3 * c1 + 0.4) * j_1,
        m_mix * math.cos(0.3 * c2) * j_2,
        e_mix * math.sin(0.3 * c3 + 0.2) * j_2,
        quad_mix * j_3,
    ], dtype=np.float64)
    return vec / max(float(np.linalg.norm(vec)), 1e-12)


def ray_to_3col_bank(v8: np.ndarray) -> np.ndarray:
    """
    Construct the 3-column candidate matrix `C_cand` (8 x 3) under identical structural rules:
      - Column 0: fixed 1-plaquette magnetic anchor `O1_Plaq_Mre` (index 0)
      - Column 1: candidate's nearest-neighbor (`r = 1`) projection onto `[O4_NN_MM (3), O5_NN_EE (4)]`
      - Column 2: candidate's full 8-operator ray `v8`
    """
    C = np.zeros((8, 3), dtype=np.float64)
    C[0, 0] = 1.0
    C[3, 1] = v8[3]
    C[4, 1] = v8[4]
    if np.linalg.norm(C[:, 1]) < 1e-8:
        C[3, 1] = 1.0
    C[:, 2] = v8
    return C


def svd_on_exact_g_support(G_cent: np.ndarray, Phi: np.ndarray, rank_k: int, g_tol: float = 1e-5) -> tuple[np.ndarray, float, np.ndarray]:
    """
    Compute Rank-`rank_k` collective dictionary projector strictly on the numerical support
    `eig(G_cent) > g_tol` (ZERO `1e-10 * I` regularizer!).
    Returns `(C_coords_8xk, dictionary_gram_variance_share_pct, U_whitened_supp_xk)`.
    """
    evals, evecs = np.linalg.eigh(G_cent)
    keep = evals > g_tol
    V_supp = evecs[:, keep]
    s_half = np.sqrt(evals[keep])
    s_inv_half = 1.0 / s_half
    # Map dictionary columns into the exact whitened G-support:
    Phi_whitened = (s_half[:, None] * (V_supp.T @ Phi))
    U_svd, s_svd, _ = np.linalg.svd(Phi_whitened, full_matrices=False)
    k_eff = min(rank_k, U_svd.shape[1])
    var_share_pct = 100.0 * float(np.sum(s_svd[:k_eff] ** 2) / max(1e-30, float(np.sum(s_svd ** 2))))
    C_coords = V_supp @ (s_inv_half[:, None] * U_svd[:, :k_eff])
    return C_coords, var_share_pct, U_svd[:, :k_eff]


def principal_angles_deg_between_whitened(U1: np.ndarray, U2: np.ndarray) -> list[float]:
    Q1, _ = np.linalg.qr(U1)
    Q2, _ = np.linalg.qr(U2)
    svs = np.clip(np.linalg.svd(Q1.T @ Q2, compute_uv=False), -1.0, 1.0)
    return [round(float(math.degrees(math.acos(s))), 4) for s in svs]


def build_cc_matrices_by_g2(torus_3x3: dict[str, Any]) -> dict[float, dict[str, Any]]:
    dim = torus_3x3["dim_qutrit"]
    n_p = torus_3x3["n_plaq"]
    nn_diag_3 = torus_3x3["sum_nn_ee"].diagonal()
    b_ops = torus_3x3["basis_ops"]
    n_c = len(b_ops) - 1

    configs = [
        (2.0, 0.06875, -0.04),
        (1.2, 0.20125, 0.03),
        (0.8, 0.43375, 0.04),
    ]
    out: dict[float, dict[str, Any]] = {}
    for g2, th_star, al_star in configs:
        h_op = (
            (8.0 * g2 / 3.0) * torus_3x3["sum_p_exc"]
            - (4.0 * g2 / 27.0) * torus_3x3["sum_nn_ee"]
            + (1.0 / (2.0 * g2)) * (6.0 * n_p * sp.eye(dim, format="csr") - torus_3x3["sum_m_re"])
        ).tocsr()
        psi_cc = coupled_cluster_qutrit_state(n_p, nn_diag_3, torus_3x3["sum_nn_mm"], th_star, al_star)
        e0_cc = float(psi_cc @ (h_op @ psi_cc))
        raw_vecs = [op @ psi_cc for op in b_ops]
        cent_vecs = [raw_vecs[a] - float(psi_cc @ raw_vecs[a]) * psi_cc for a in range(1, len(b_ops))]
        h_cent_vecs = [h_op @ v for v in cent_vecs]

        G_cent = np.zeros((n_c, n_c), dtype=np.float64)
        K_cent = np.zeros((n_c, n_c), dtype=np.float64)
        for i in range(n_c):
            for j in range(i, n_c):
                gij = float(cent_vecs[i] @ cent_vecs[j])
                hij = float(cent_vecs[i] @ h_cent_vecs[j])
                G_cent[i, j] = G_cent[j, i] = gij
                K_cent[i, j] = K_cent[j, i] = hij - e0_cc * gij

        evals_g = np.linalg.eigvalsh(G_cent)
        supp_rank = int(np.sum(evals_g > 1e-5))
        out[g2] = {
            "G_cent": G_cent,
            "K_cent": K_cent,
            "e0_cc_ref_expectation": e0_cc,
            "G_support_rank_gt_1e5": supp_rank,
        }
    return out


def eval_729_family_at_g2(
    cand_banks: list[np.ndarray],
    G_cent: np.ndarray,
    K_cent: np.ndarray,
    tol: float = 1e-4,
) -> dict[str, Any]:
    """Evaluate a 729-candidate bank family at full float64 precision, tracking rank-3 failures explicitly."""
    records = []
    rank_failures = 0
    for idx, C_mat in enumerate(cand_banks):
        try:
            aud = schur_subspace_split_audit(G_cent, K_cent, C_mat, list(range(8)), tol=tol)
            is_rank3_valid = (aud["retained_rank"] == 3 and aud["complement_rank"] >= 1)
        except (AssertionError, ValueError):
            aud = {"retained_rank": 0, "complement_rank": 0, "eta_sampled": 1.0, "sampled_form_lower_bound": -1.0, "remainder_ritz": 0.0}
            is_rank3_valid = False
        if not is_rank3_valid:
            rank_failures += 1
        records.append({
            "idx": idx,
            "retained_rank": aud["retained_rank"],
            "complement_rank": aud["complement_rank"],
            "valid_rank3": is_rank3_valid,
            "eta_full": float(aud["eta_sampled"]),
            "bound_full": float(aud["sampled_form_lower_bound"]),
            "rem_D_full": float(aud["remainder_ritz"]),
        })
    valid_recs = [r for r in records if r["valid_rank3"]]
    valid_sorted = sorted(valid_recs, key=lambda r: r["bound_full"], reverse=True)
    return {
        "all_records": records,
        "valid_rank3_count": len(valid_recs),
        "rank_deficient_excluded_count": rank_failures,
        "valid_sorted_by_bound": valid_sorted,
    }


def main() -> None:
    profiles = load_all_729_profiles()
    torus_3x3 = build_qutrit_torus_operators(3)
    mats = build_cc_matrices_by_g2(torus_3x3)

    # 1. Build the 3 competing 729-candidate families under IDENTICAL 3-column structural rules:
    #    (a) Catalog_729: true 729 profiles
    catalog_rays = [flavor_to_8d_shell_vector(p) for p in profiles]
    catalog_banks = [ray_to_3col_bank(v) for v in catalog_rays]

    #    (b) Control A (Isotropic_Haar_729): 729 isotropic unit rays in R^8
    rng = np.random.default_rng(20261121)
    haar_raw = rng.standard_normal((729, 8))
    haar_rays = [v / max(float(np.linalg.norm(v)), 1e-12) for v in haar_raw]
    haar_banks = [ray_to_3col_bank(v) for v in haar_rays]

    #    (c) Control B (Marginal_Shuffled_Shell_729): 729 Bessel-shell rays with independently
    #        permuted profile attributes (same marginal distributions & shell formula, scrambled pairings)
    freqs_perm = rng.permutation([p["freq"] for p in profiles])
    stabs_perm = rng.permutation([p["stability"] for p in profiles])
    strong_perm = rng.permutation([p["strong"] for p in profiles])
    a2_perm = rng.permutation([p["a2_weight_k_ell"] for p in profiles])
    coords_perm = [
        [float(x) for x in col]
        for col in zip(*(rng.permutation([p["coords_5d"][d] for p in profiles]) for d in range(5)))
    ]
    shuffled_profiles = [
        {
            "freq": float(freqs_perm[i]),
            "stability": float(stabs_perm[i]),
            "strong": float(strong_perm[i]),
            "a2_weight_k_ell": [int(a2_perm[i][0]), int(a2_perm[i][1])],
            "coords_5d": coords_perm[i],
        }
        for i in range(729)
    ]
    shuffled_rays = [flavor_to_8d_shell_vector(sp_f) for sp_f in shuffled_profiles]
    shuffled_banks = [ray_to_3col_bank(v) for v in shuffled_rays]

    # Conventional fixed NN Rank-3 baseline: [O1_Plaq_Mre (0), O4_NN_MM (3), O5_NN_EE (4)]
    C_conv_nn = np.zeros((8, 3), dtype=np.float64)
    for col, idx in enumerate([0, 3, 4]):
        C_conv_nn[idx, col] = 1.0

    # Evaluate at all 3 couplings with full float64 precision!
    evals_cat = {g2: eval_729_family_at_g2(catalog_banks, mats[g2]["G_cent"], mats[g2]["K_cent"]) for g2 in (2.0, 1.2, 0.8)}
    evals_haar = {g2: eval_729_family_at_g2(haar_banks, mats[g2]["G_cent"], mats[g2]["K_cent"]) for g2 in (2.0, 1.2, 0.8)}
    evals_shuf = {g2: eval_729_family_at_g2(shuffled_banks, mats[g2]["G_cent"], mats[g2]["K_cent"]) for g2 in (2.0, 1.2, 0.8)}
    evals_nn = {
        g2: schur_subspace_split_audit(mats[g2]["G_cent"], mats[g2]["K_cent"], C_conv_nn, list(range(8)), tol=1e-5)
        for g2 in (2.0, 1.2, 0.8)
    }

    # 2. HELD-OUT TRANSFER PROTOCOL (Select at g^2_train -> FREEZE C -> Evaluate at g^2_test without reselection!)
    def held_out_transfer_report(g2_train: float, g2_tests: list[float]) -> dict[str, Any]:
        best_cat_train = evals_cat[g2_train]["valid_sorted_by_bound"][0]
        best_haar_train = evals_haar[g2_train]["valid_sorted_by_bound"][0]
        best_shuf_train = evals_shuf[g2_train]["valid_sorted_by_bound"][0]

        i_cat = best_cat_train["idx"]
        i_haar = best_haar_train["idx"]
        i_shuf = best_shuf_train["idx"]

        held_out: dict[str, Any] = {}
        for gt in g2_tests:
            r_cat = evals_cat[gt]["all_records"][i_cat]
            r_haar = evals_haar[gt]["all_records"][i_haar]
            r_shuf = evals_shuf[gt]["all_records"][i_shuf]
            r_nn = evals_nn[gt]
            held_out[f"held_out_g2_{gt}"] = {
                "Frozen_Catalog_Winner": {
                    "selected_flavor_id": profiles[i_cat]["flavor_id"],
                    "valid_rank3": r_cat["valid_rank3"],
                    "eta": round(r_cat["eta_full"], 6),
                    "sampled_form_bound_rel_e0_cc": round(r_cat["bound_full"], 6),
                    "remainder_D": round(r_cat["rem_D_full"], 6),
                },
                "Frozen_ControlA_IsotropicHaar729_Winner": {
                    "candidate_idx": i_haar,
                    "valid_rank3": r_haar["valid_rank3"],
                    "eta": round(r_haar["eta_full"], 6),
                    "sampled_form_bound_rel_e0_cc": round(r_haar["bound_full"], 6),
                    "remainder_D": round(r_haar["rem_D_full"], 6),
                },
                "Frozen_ControlB_MarginalShuffled729_Winner": {
                    "candidate_idx": i_shuf,
                    "valid_rank3": r_shuf["valid_rank3"],
                    "eta": round(r_shuf["eta_full"], 6),
                    "sampled_form_bound_rel_e0_cc": round(r_shuf["bound_full"], 6),
                    "remainder_D": round(r_shuf["rem_D_full"], 6),
                },
                "Fixed_Conv_MultiPlaq_NN_Baseline": {
                    "eta": round(float(r_nn["eta_sampled"]), 6),
                    "sampled_form_bound_rel_e0_cc": round(float(r_nn["sampled_form_lower_bound"]), 6),
                    "remainder_D": round(float(r_nn["remainder_ritz"]), 6),
                },
                "catalog_minus_haar_control_bound": round(r_cat["bound_full"] - r_haar["bound_full"], 6),
                "catalog_minus_shuffled_control_bound": round(r_cat["bound_full"] - r_shuf["bound_full"], 6),
                "catalog_minus_fixed_NN_bound": round(r_cat["bound_full"] - float(r_nn["sampled_form_lower_bound"]), 6),
            }

        return {
            "train_g2": g2_train,
            "selected_at_train": {
                "Catalog_729_winner_flavor_id": profiles[i_cat]["flavor_id"],
                "Catalog_729_train_bound": round(best_cat_train["bound_full"], 6),
                "ControlA_Haar729_train_bound": round(best_haar_train["bound_full"], 6),
                "ControlB_Shuffled729_train_bound": round(best_shuf_train["bound_full"], 6),
                "Fixed_Conv_NN_train_bound": round(float(evals_nn[g2_train]["sampled_form_lower_bound"]), 6),
            },
            "held_out_evaluations": held_out,
        }

    # 3. Weighted vs. Unweighted Collective 729-Dictionary SVD Control on Strict G-Support!
    Phi_unweighted = np.column_stack(catalog_rays)
    weights = np.array(
        [p["gluon_sim"] * (0.2 + p["stability"]) * (0.1 + p["strong"]) for p in profiles],
        dtype=np.float64,
    )
    Phi_weighted = Phi_unweighted * weights[None, :]

    svd_controls: dict[str, Any] = {}
    for g2 in (1.2, 0.8):
        Gc, Kc = mats[g2]["G_cent"], mats[g2]["K_cent"]
        Cw_3, var_w3, Uw_3 = svd_on_exact_g_support(Gc, Phi_weighted, rank_k=3)
        Cu_3, var_u3, Uu_3 = svd_on_exact_g_support(Gc, Phi_unweighted, rank_k=3)
        aud_w3 = schur_subspace_split_audit(Gc, Kc, Cw_3, list(range(8)), tol=1e-5)
        aud_u3 = schur_subspace_split_audit(Gc, Kc, Cu_3, list(range(8)), tol=1e-5)
        angles_wu = principal_angles_deg_between_whitened(Uw_3, Uu_3)
        svd_controls[f"g2_{g2}"] = {
            "G_numerical_support_rank": mats[g2]["G_support_rank_gt_1e5"],
            "principal_angles_deg_weighted_vs_unweighted_rank3": angles_wu,
            "Weighted_SVD_Rank3": {
                "retained_rank": aud_w3["retained_rank"],
                "dictionary_gram_variance_share_pct": round(var_w3, 3),
                "eta": round(float(aud_w3["eta_sampled"]), 6),
                "sampled_form_bound_rel_e0_cc": round(float(aud_w3["sampled_form_lower_bound"]), 6),
                "remainder_D": round(float(aud_w3["remainder_ritz"]), 6),
            },
            "Unweighted_SVD_Rank3": {
                "retained_rank": aud_u3["retained_rank"],
                "dictionary_gram_variance_share_pct": round(var_u3, 3),
                "eta": round(float(aud_u3["eta_sampled"]), 6),
                "sampled_form_bound_rel_e0_cc": round(float(aud_u3["sampled_form_lower_bound"]), 6),
                "remainder_D": round(float(aud_u3["remainder_ritz"]), 6),
            },
        }

    # Per-coupling rank-verified summary including Flavor 15 & win counts strictly among valid Rank-3 banks
    per_coupling_summary: dict[str, Any] = {}
    for g2 in (2.0, 1.2, 0.8):
        nn_bnd = float(evals_nn[g2]["sampled_form_lower_bound"])
        cat_valid = evals_cat[g2]["valid_sorted_by_bound"]
        haar_valid = evals_haar[g2]["valid_sorted_by_bound"]
        shuf_valid = evals_shuf[g2]["valid_sorted_by_bound"]
        f15_rec = evals_cat[g2]["all_records"][14]
        f15_rank = (
            next(i + 1 for i, r in enumerate(cat_valid) if r["idx"] == 14)
            if f15_rec["valid_rank3"]
            else None
        )
        per_coupling_summary[f"g2_{g2}"] = {
            "e0_cc_ref_expectation": round(mats[g2]["e0_cc_ref_expectation"], 6),
            "G_numerical_support_rank": mats[g2]["G_support_rank_gt_1e5"],
            "Catalog_729_valid_rank3_count": evals_cat[g2]["valid_rank3_count"],
            "Catalog_729_rank_deficient_excluded": evals_cat[g2]["rank_deficient_excluded_count"],
            "Catalog_729_valid_beating_fixed_NN": sum(1 for r in cat_valid if r["bound_full"] > nn_bnd),
            "ControlA_Haar729_valid_beating_fixed_NN": sum(1 for r in haar_valid if r["bound_full"] > nn_bnd),
            "ControlB_Shuffled729_valid_beating_fixed_NN": sum(1 for r in shuf_valid if r["bound_full"] > nn_bnd),
            "Screenshot_Sample_Flavor_015": {
                "valid_rank3": f15_rec["valid_rank3"],
                "rank_among_valid_catalog_banks": f15_rank,
                "eta": round(f15_rec["eta_full"], 6),
                "sampled_form_bound_rel_e0_cc": round(f15_rec["bound_full"], 6),
                "remainder_D": round(f15_rec["rem_D_full"], 6),
            },
            "Fixed_Conv_MultiPlaq_NN": {
                "eta": round(float(evals_nn[g2]["eta_sampled"]), 6),
                "sampled_form_bound_rel_e0_cc": round(nn_bnd, 6),
                "remainder_D": round(float(evals_nn[g2]["remainder_ritz"]), 6),
            },
        }

    out = {
        "qpu_minutes_spent": 0.0,
        "epistemic_scope_note": (
            "Evaluates 729 basis-selection recipes inside an 8-operator subspace of the 3^9 = 19,683 "
            "encoded qutrit product space relative to Coupled-Cluster expectation e0_cc. Separate from "
            "Track A's untruncated Wilson-lattice Hilbert space."
        ),
        "held_out_transfer_train_1_2_to_0_8_and_2_0": held_out_transfer_report(1.2, [0.8, 2.0]),
        "held_out_transfer_train_2_0_to_1_2_and_0_8": held_out_transfer_report(2.0, [1.2, 0.8]),
        "weighted_vs_unweighted_collective_svd_on_exact_G_support": svd_controls,
        "per_coupling_rank_verified_summary": per_coupling_summary,
    }

    out_path = AUDIT_DIR / "su3_all_729_flavors_catalog_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
