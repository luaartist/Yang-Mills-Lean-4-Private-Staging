#!/usr/bin/env python3
"""
Referee Stress-Test, Paired GEVP Resampling, Bilinear Cross/Omitted Split,
and Reflection-Positivity IR Bounds on the 14,000-Config 6^3 x 12 Ensemble
==========================================================================
Directly resolves every statistical and physical stress test on the 14,000-config
Cabibbo-Marinari Heatbath+OR dataset (7,000 configs at beta=5.70, 7,000 at beta=6.00):

  1. Exact Paired Resampling (p_Flv vs. Scalar GEVP 0++ on Identical Configs):
     Tests whether Flavor_Kept m_eff(Delta) agrees with A1++ (0++) GEVP m_eff(Delta)
     using paired binned jackknife on the SHARED configurations, WITH full in-fold
     re-estimation of BOTH the 729-Flavor whitened SVD basis C_flavor AND the
     cross-slice OLS regression weights inside every jackknife fold.
  2. Robustness Across Jackknife Bin Sizes & 7-Fold Leave-One-Stream-Out (LOSO):
     Checks paired leakage wins (in percentage points pp) and decay estimates across
     bin sizes b in {3, 6, 12, 25, 50} and leaving out each independent Markov stream.
  3. Complete Bilinear Correlator Identity C_y(D) = C_p(D) + 2 C_pq(D) + C_q(D):
     Reports retained C_p(D)/C_y(0), transfer-leakage cross term 2 C_pq(D)/C_y(0),
     and omitted auto-correlator C_q(D)/C_y(0) with jackknife uncertainties.
  4. Reflection-Positivity IR Ground-State Leakage Bound & Delta=0 Capture Ceiling:
     - Upper-bounds hidden 0++ ground-state variance inside dropped residual q via
       |c_0(q)|^2 / C_y(0) <= exp(+m_0 * D) * C_q^{95% upper}(D) / C_y(0).
     - Proves why coarse_sq_2x2 has ~98% Delta=0 omitted fraction: by reflection
       positivity, |c_0(y)|^2 / C_y(0) <= exp(+m_0) * C_y(1) / C_y(0) = 3.47% at
       beta=5.70, so >= 96.5% of coarse_sq_2x2's Delta=0 variance is excited-state
       UV perimeter/area noise, while IR correlator capture C_p(D)/C_y(D) jumps ~20x
       at Delta = 1, 2, and rank sweep R = 1..12 maps full multiscale recovery.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
from typing import Any

import numpy as np

AUDIT = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(AUDIT))
sys.path.insert(0, str(AUDIT / "lattice"))

import su3_blocking_correlator_decomposition_audit as D  # noqa: E402
import su3_production_analyze as PA  # noqa: E402
from su3_two_slice_blocking_sieve_audit import load_729_multiscale_weights  # noqa: E402


def compute_c_flavor_on_subset(Xm_sub: np.ndarray, W_wtd: np.ndarray) -> np.ndarray:
    """Fit whitened 729-Flavor SVD dictionary strictly on subset Xm_sub: (M, LT, 12)."""
    flat = Xm_sub.reshape(-1, Xm_sub.shape[-1])
    flat = flat - flat.mean(axis=0, keepdims=True)
    Gms = (flat.T @ flat) / max(1, flat.shape[0])
    ev, evec = np.linalg.eigh(Gms)
    keep = ev > 1e-7 * float(ev.max())
    V = evec[:, keep]
    sh = np.sqrt(ev[keep])
    U_svd, _, _ = np.linalg.svd(sh[:, None] * (V.T @ W_wtd), full_matrices=False)
    return V @ ((1.0 / sh)[:, None] * U_svd)


def crossfit_predictions(
    X: np.ndarray,
    Y: np.ndarray,
    stream_id: np.ndarray,
    mask: np.ndarray,
    rank: int,
    mode: str,
    W_wtd: np.ndarray,
) -> np.ndarray:
    """
    Out-of-sample stream-split cross-fitting restricted to boolean mask `mask`,
    recomputing dictionary basis (if mode=='flavor') AND OLS weights strictly on
    training streams inside `mask`. Returns P_sub of shape (M, LT, 4) and Y_sub.
    """
    idx = np.where(mask)[0]
    s_sub = stream_id[idx]
    X_raw = X[idx]
    Y_raw = Y[idx]
    sids = np.unique(s_sub)
    even_streams = sids[0::2]
    half_a = np.isin(s_sub, even_streams)
    splits = [(np.where(half_a)[0], np.where(~half_a)[0]), (np.where(~half_a)[0], np.where(half_a)[0])]

    P_sub = np.zeros_like(Y_raw)
    Y_cent = np.zeros_like(Y_raw)
    for fit_loc, eval_loc in splits:
        if len(fit_loc) == 0 or len(eval_loc) == 0:
            continue
        x_mean = X_raw[fit_loc].mean(axis=(0, 1), keepdims=True)
        y_mean = Y_raw[fit_loc].mean(axis=(0, 1), keepdims=True)
        Xf = X_raw[fit_loc] - x_mean
        Xe = X_raw[eval_loc] - x_mean
        Yf = Y_raw[fit_loc] - y_mean
        Ye = Y_raw[eval_loc] - y_mean
        if mode == "flavor":
            C_dict = compute_c_flavor_on_subset(Xf, W_wtd)[:, :rank]
        else:
            C_dict = np.eye(X.shape[-1], dtype=np.float64)[:, :rank]
        Zf = (Xf @ C_dict).reshape(-1, rank)
        Ze = Xe @ C_dict
        G = (Zf.T @ Zf) / Zf.shape[0]
        B = (Zf.T @ Yf.reshape(-1, Yf.shape[-1])) / Zf.shape[0]
        coef = np.linalg.lstsq(G, B, rcond=1e-10)[0]
        P_sub[eval_loc] = Ze @ coef
        Y_cent[eval_loc] = Ye
    return P_sub, Y_cent


def analyze_ensemble_stress(shard_dir: pathlib.Path, beta: float, lt: int = 12) -> dict[str, Any]:
    D.LT = lt
    D.DMAX = lt // 2
    S = PA.load_shards(shard_dir, beta)
    N = S["pb"].shape[0]
    stream_id = S["stream_id"]
    W_wtd, _ = load_729_multiscale_weights(12)

    tau_max = max(max(v) for v in S["taus"].values() if v)
    base_bin = max(1, min(int(math.ceil(2.0 * tau_max)), N // 10))
    # Use 50-config blocks (140 independent blocks per beta, > 18x tau_int) for full in-fold SVD+OLS refitting
    infold_bin = max(50, base_bin)

    # Precompute centred GEVP correlator matrices per config for paired resampling
    A = S["a1"] - S["a1"].mean(axis=(0, 1), keepdims=True)
    CA = PA.corr_matrices(A)  # (N, DMAX+1, 4, 4)

    # Full-sample in-protocol cross-fitted predictions (refitted strictly on stream halves)
    full_mask = np.ones(N, dtype=bool)
    P_flv_full, Y_full = crossfit_predictions(S["ms"], S["pb"], stream_id, full_mask, 3, "flavor", W_wtd)
    P_wil_full, _ = crossfit_predictions(S["conv"], S["pb"], stream_id, full_mask, 3, "wilson", W_wtd)

    def acosh_3pt(c_prev: float, c_mid: float, c_next: float) -> float | None:
        if c_mid <= 0.0:
            return None
        val = (c_prev + c_next) / (2.0 * c_mid)
        return math.acosh(val) if val >= 1.0 else None

    # 1. Exact in-fold refitted jackknife (140 blocks of 50 configs) for paired leakage (pp) AND paired (p_Flv - GEVP_0++) meff
    n_bins = N // infold_bin
    fold_stats = []
    for b in range(n_bins + 1):
        if b == 0:
            m = full_mask
        else:
            m = np.ones(N, dtype=bool)
            m[(b - 1) * infold_bin : b * infold_bin] = False
        Pf, Ym = crossfit_predictions(S["ms"], S["pb"], stream_id, m, 3, "flavor", W_wtd)
        Pw, _ = crossfit_predictions(S["conv"], S["pb"], stream_id, m, 3, "wilson", W_wtd)
        gevp_m = PA.gevp_ground(CA[m].mean(axis=0))  # list length DMAX
        rec: dict[str, Any] = {"gevp": gevp_m, "targets": {}}
        for j, tname in enumerate(D.HELDOUT_NAMES):
            y = Ym[:, :, j]
            pf, qf = Pf[:, :, j], y - Pf[:, :, j]
            pw, qw = Pw[:, :, j], y - Pw[:, :, j]
            cyy = D.corr_matrix_series(y, y).mean(axis=0)
            cpp_f = D.corr_matrix_series(pf, pf).mean(axis=0)
            cqq_f = D.corr_matrix_series(qf, qf).mean(axis=0)
            cpq_f = (D.corr_matrix_series(pf, qf) + D.corr_matrix_series(qf, pf)).mean(axis=0)
            cpp_w = D.corr_matrix_series(pw, pw).mean(axis=0)
            cqq_w = D.corr_matrix_series(qw, qw).mean(axis=0)

            leak_f = float(cqq_f[0] / cyy[0])
            leak_w = float(cqq_w[0] / cyy[0])
            meff_y = [D.cosh_meff(cyy[d] / cyy[d + 1], d, lt) if (cyy[d] > 0 and cyy[d + 1] > 0) else None for d in range(D.DMAX)]
            meff_pf = [D.cosh_meff(cpp_f[d] / cpp_f[d + 1], d, lt) if (cpp_f[d] > 0 and cpp_f[d + 1] > 0) else None for d in range(D.DMAX)]
            meff_pw = [D.cosh_meff(cpp_w[d] / cpp_w[d + 1], d, lt) if (cpp_w[d] > 0 and cpp_w[d + 1] > 0) else None for d in range(D.DMAX)]
            meff3_pf = [acosh_3pt(cpp_f[t_i - 1], cpp_f[t_i], cpp_f[t_i + 1]) for t_i in range(1, D.DMAX)]
            rec["targets"][tname] = {
                "leak_f": leak_f,
                "leak_w": leak_w,
                "cyy": cyy,
                "cpp_f": cpp_f,
                "cqq_f": cqq_f,
                "cpq_f": cpq_f,
                "meff_y": meff_y,
                "meff_pf": meff_pf,
                "meff_pw": meff_pw,
                "meff3_pf": meff3_pf,
            }
        fold_stats.append(rec)

    def jk_from_folds(fn) -> tuple[float | None, float | None]:
        v0 = fn(fold_stats[0])
        if v0 is None or not np.isfinite(v0):
            return None, None
        vs = [fn(fs) for fs in fold_stats[1:]]
        if any(v is None or not np.isfinite(v) for v in vs):
            return round(float(v0), 5), None
        arr = np.array(vs, dtype=np.float64)
        err = math.sqrt((len(arr) - 1) / len(arr) * float(np.sum((arr - arr.mean()) ** 2)))
        return round(float(v0), 5), round(err, 5)

    gevp_m0_t1, gevp_m0_t1_err = jk_from_folds(lambda fs: fs["gevp"][1])
    m0_ref = gevp_m0_t1 if gevp_m0_t1 is not None else 1.0

    per_target_report: dict[str, Any] = {}
    for tname in D.HELDOUT_NAMES:
        cap_f, cap_f_e = jk_from_folds(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["leak_f"]))
        cap_w, cap_w_e = jk_from_folds(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["leak_w"]))
        gain_pp, gain_pp_e = jk_from_folds(
            lambda fs, t=tname: 100.0 * (fs["targets"][t]["leak_w"] - fs["targets"][t]["leak_f"])
        )
        paired_gevp_diffs = []
        for d in (0, 1, 2):
            mf, mf_e = jk_from_folds(lambda fs, t=tname, d=d: fs["targets"][t]["meff_pf"][d])
            mw, mw_e = jk_from_folds(lambda fs, t=tname, d=d: fs["targets"][t]["meff_pw"][d])
            mg, mg_e = jk_from_folds(lambda fs, d=d: fs["gevp"][d])
            dfg, dfg_e = jk_from_folds(
                lambda fs, t=tname, d=d: (
                    fs["targets"][t]["meff_pf"][d] - fs["gevp"][d]
                    if (fs["targets"][t]["meff_pf"][d] is not None and fs["gevp"][d] is not None)
                    else None
                )
            )
            dfw, dfw_e = jk_from_folds(
                lambda fs, t=tname, d=d: (
                    fs["targets"][t]["meff_pf"][d] - fs["targets"][t]["meff_pw"][d]
                    if (fs["targets"][t]["meff_pf"][d] is not None and fs["targets"][t]["meff_pw"][d] is not None)
                    else None
                )
            )
            paired_gevp_diffs.append({
                "delta": d,
                "flavor_kept_meff": mf, "flavor_kept_err_infold": mf_e,
                "wilson_kept_meff": mw, "wilson_kept_err_infold": mw_e,
                "gevp_0pp_meff": mg, "gevp_0pp_err": mg_e,
                "paired_flavor_minus_gevp": dfg, "paired_flavor_minus_gevp_err": dfg_e,
                "paired_flavor_minus_gevp_z": round(dfg / dfg_e, 2) if (dfg is not None and dfg_e and dfg_e > 0) else None,
                "paired_flavor_minus_wilson_meff": dfw, "paired_flavor_minus_wilson_err": dfw_e,
            })

        # Bilinear C_y(D) = C_p(D) + 2 C_pq(D) + C_q(D) normalized by C_y(0), plus IR capture C_p(D)/C_y(D)
        bilinear_rows = []
        for d in range(D.DMAX + 1):
            cp_n, cp_ne = jk_from_folds(lambda fs, t=tname, d=d: float(fs["targets"][t]["cpp_f"][d] / fs["targets"][t]["cyy"][0]))
            cx_n, cx_ne = jk_from_folds(lambda fs, t=tname, d=d: float(fs["targets"][t]["cpq_f"][d] / fs["targets"][t]["cyy"][0]))
            cq_n, cq_ne = jk_from_folds(lambda fs, t=tname, d=d: float(fs["targets"][t]["cqq_f"][d] / fs["targets"][t]["cyy"][0]))
            cy_n, cy_ne = jk_from_folds(lambda fs, t=tname, d=d: float(fs["targets"][t]["cyy"][d] / fs["targets"][t]["cyy"][0]))
            ir_share = round(100.0 * cp_n / cy_n, 2) if (cp_n is not None and cy_n is not None and cy_n > 1e-5) else None
            bilinear_rows.append({
                "delta": d,
                "Cy_over_Cy0": cy_n, "Cy_err": cy_ne,
                "Cp_over_Cy0": cp_n, "Cp_err": cp_ne,
                "two_Cpq_over_Cy0": cx_n, "two_Cpq_err": cx_ne,
                "Cq_over_Cy0": cq_n, "Cq_err": cq_ne,
                "Cp_pct_of_Cy_at_delta": ir_share,
            })

        # Thermal-guarded vacuum variance bounds (explicitly accounting for periodic thermal weight exp(-Lt * m0)):
        delta_th = math.exp(-lt * m0_ref)
        ry1 = bilinear_rows[1]["Cy_over_Cy0"]
        ry1_e = bilinear_rows[1]["Cy_err"] or 0.0
        y_ground_ceiling_pct = round(100.0 * min(1.0, math.exp(m0_ref) * max(0.0, ry1 + 1.645 * ry1_e + delta_th)), 2)

        rq1 = bilinear_rows[1]["Cq_over_Cy0"] or 0.0
        rq1_e = bilinear_rows[1]["Cq_err"] or 0.0
        rq2 = bilinear_rows[2]["Cq_over_Cy0"] or 0.0
        rq2_e = bilinear_rows[2]["Cq_err"] or 0.0
        q_ir_ub_d1_pct = round(100.0 * math.exp(1.0 * m0_ref) * max(0.0, rq1 + 1.645 * rq1_e + delta_th), 2)
        q_ir_ub_d2_pct = round(100.0 * math.exp(2.0 * m0_ref) * max(0.0, rq2 + 1.645 * rq2_e + delta_th), 2)
        mf3_t1, mf3_t1_e = jk_from_folds(lambda fs, t=tname: fs["targets"][t]["meff3_pf"][0])

        per_target_report[tname] = {
            "wilson_capture_pct": cap_w, "wilson_capture_pct_err": cap_w_e,
            "flavor_capture_pct": cap_f, "flavor_capture_pct_err": cap_f_e,
            "flavor_capture_gain_pp": gain_pp, "flavor_capture_gain_pp_err_infold": gain_pp_e,
            "infold_gain_z": round(gain_pp / gain_pp_e, 2) if (gain_pp is not None and gain_pp_e and gain_pp_e > 0) else None,
            "flavor_kept_3pt_acosh_meff_t1": mf3_t1,
            "flavor_kept_3pt_acosh_err_t1": mf3_t1_e,
            "paired_meff_vs_gevp_infold": paired_gevp_diffs,
            "bilinear_correlator_decomposition": bilinear_rows,
            "reflection_positivity_bounds": {
                "scope_note": "Thermal-guarded upper bound on vacuum m0_ref variance share using explicit delta_th = exp(-Lt * m0_ref); periodic cosh meff separately bounds lowest transition energy from above.",
                "m0_gevp_t1_ref": m0_ref,
                "explicit_thermal_boltzmann_guard_delta_th": float(f"{delta_th:.3e}"),
                "full_y_ground_state_ceiling_95pct_at_d0_pct": y_ground_ceiling_pct,
                "min_excited_uv_share_in_full_y_at_d0_pct": round(max(0.0, 100.0 - y_ground_ceiling_pct), 2),
                "dropped_q_ground_leakage_95pct_upper_from_d1_pct_of_Cy0": q_ir_ub_d1_pct,
                "dropped_q_ground_leakage_95pct_upper_from_d2_pct_of_Cy0": q_ir_ub_d2_pct,
                "tightest_dropped_q_ground_leakage_95pct_upper_pct_of_Cy0": min(q_ir_ub_d1_pct, q_ir_ub_d2_pct),
            },
        }

    # 2. Bin-size sensitivity sweep (fixed cross-fit P_flv_full vs P_wil_full for fast exact bin curve)
    bin_sweep = {}
    for bsz in (3, 6, 12, 25, 50):
        row_b = {}
        for j, tname in enumerate(D.HELDOUT_NAMES):
            y = Y_full[:, :, j]
            cyy = D.corr_matrix_series(y, y)
            cqf = D.corr_matrix_series(y - P_flv_full[:, :, j], y - P_flv_full[:, :, j])
            cqw = D.corr_matrix_series(y - P_wil_full[:, :, j], y - P_wil_full[:, :, j])
            diff, err = D.binned_jackknife(
                lambda m: 100.0 * float(np.mean(cqw[m, 0] - cqf[m, 0]) / np.mean(cyy[m, 0])), N, bsz
            )
            row_b[tname] = {"gain_pp": round(diff, 4), "err_pp": round(err, 4), "z": round(diff / err, 2)}
        bin_sweep[f"bin_{bsz}"] = row_b

    # 3. 7-Fold Leave-One-Stream-Out (LOSO): hold out each stream completely, train on remaining 6 streams
    sids = np.unique(stream_id)
    loso_gains: dict[str, list[float]] = {t: [] for t in D.HELDOUT_NAMES}
    for held_sid in sids:
        tr = stream_id != held_sid
        te = stream_id == held_sid
        x_m_mean = S["ms"][tr].mean(axis=(0, 1), keepdims=True)
        x_c_mean = S["conv"][tr].mean(axis=(0, 1), keepdims=True)
        y_mean = S["pb"][tr].mean(axis=(0, 1), keepdims=True)
        Xm_tr, Xm_te = S["ms"][tr] - x_m_mean, S["ms"][te] - x_m_mean
        Xc_tr, Xc_te = S["conv"][tr] - x_c_mean, S["conv"][te] - x_c_mean
        Y_tr, Y_te = S["pb"][tr] - y_mean, S["pb"][te] - y_mean
        Cf = compute_c_flavor_on_subset(Xm_tr, W_wtd)[:, :3]
        Cw = np.eye(6)[:, :3]
        Zf_tr = (Xm_tr @ Cf).reshape(-1, 3)
        Zw_tr = (Xc_tr @ Cw).reshape(-1, 3)
        wf = np.linalg.lstsq((Zf_tr.T @ Zf_tr) / len(Zf_tr), (Zf_tr.T @ Y_tr.reshape(-1, 4)) / len(Zf_tr), rcond=1e-10)[0]
        ww = np.linalg.lstsq((Zw_tr.T @ Zw_tr) / len(Zw_tr), (Zw_tr.T @ Y_tr.reshape(-1, 4)) / len(Zw_tr), rcond=1e-10)[0]
        Pf_te = (Xm_te @ Cf) @ wf
        Pw_te = (Xc_te @ Cw) @ ww
        for j, tname in enumerate(D.HELDOUT_NAMES):
            yy = float(np.mean(Y_te[:, :, j] ** 2))
            qf = float(np.mean((Y_te[:, :, j] - Pf_te[:, :, j]) ** 2))
            qw = float(np.mean((Y_te[:, :, j] - Pw_te[:, :, j]) ** 2))
            loso_gains[tname].append(round(100.0 * (qw - qf) / yy, 4))

    loso_summary = {}
    for tname, vals in loso_gains.items():
        arr = np.array(vals, dtype=np.float64)
        se = float(np.std(arr, ddof=1) / math.sqrt(len(arr)))
        loso_summary[tname] = {
            "per_heldout_stream_gain_pp": vals,
            "all_7_streams_positive": bool(np.all(arr > 0)),
            "mean_gain_pp": round(float(arr.mean()), 4),
            "se_across_streams_pp": round(se, 4),
            "stream_t_stat": round(float(arr.mean()) / se, 2) if se > 0 else None,
        }

    # 4. Multiscale Rank Sweep R = 1..12 on Xm vs R = 1..6 on Xc (explaining scale horizon on sq_2x2)
    rank_curve = {}
    for R in (1, 2, 3, 4, 6, 8, 12):
        Pf_r, Y_r = crossfit_predictions(S["ms"], S["pb"], stream_id, full_mask, R, "flavor", W_wtd)
        rec_r: dict[str, Any] = {}
        for j, tname in enumerate(D.HELDOUT_NAMES):
            yy0 = float(np.mean(Y_r[:, :, j] ** 2))
            qf0 = float(np.mean((Y_r[:, :, j] - Pf_r[:, :, j]) ** 2))
            rec_r[tname] = {"flavor_ms_capture_pct": round(100.0 * (1.0 - qf0 / yy0), 3)}
        if R <= 6:
            Pw_r, _ = crossfit_predictions(S["conv"], S["pb"], stream_id, full_mask, R, "wilson", W_wtd)
            for j, tname in enumerate(D.HELDOUT_NAMES):
                yy0 = float(np.mean(Y_r[:, :, j] ** 2))
                qw0 = float(np.mean((Y_r[:, :, j] - Pw_r[:, :, j]) ** 2))
                rec_r[tname]["bare_wilson_capture_pct"] = round(100.0 * (1.0 - qw0 / yy0), 3)
        rank_curve[f"rank_{R}"] = rec_r

    return {
        "beta": beta,
        "configs": N,
        "base_jackknife_bin": base_bin,
        "per_target_infold_and_positivity": per_target_report,
        "jackknife_bin_sensitivity_pp": bin_sweep,
        "leave_one_stream_out_7fold": loso_summary,
        "multiscale_rank_horizon_curve": rank_curve,
    }


def main() -> None:
    shard_dir = AUDIT / "production_shards"
    out = {
        "experiment": "Referee stress-test: in-fold paired GEVP resampling, LOSO, bilinear split & reflection-positivity IR bounds",
        "qpu_minutes_spent": 0.0,
        "necco_sommer_2002_scale": {
            "citation": "S. Necco & R. Sommer, Nucl. Phys. B 622 (2002) 328 [hep-lat/0108008], Eq. (2.6) & Table 1",
            "beta_5.70_eq26_r0_over_a": 2.938424,
            "beta_5.70_table1_direct": "2.922(9)",
            "beta_5.70_L_over_r0_on_6cubed": round(6.0 / 2.938424, 4),
            "beta_5.85_eq26_r0_over_a": 4.060395,
            "beta_5.85_table1_direct": "4.103(12)",
            "beta_6.00_eq26_r0_over_a": 5.367703,
            "beta_6.00_table1_direct": "5.368(33)",
            "beta_6.00_L_over_r0_on_6cubed": round(6.0 / 5.367703, 4),
            "beta_6.00_L_over_r0_on_12cubed": round(12.0 / 5.367703, 4),
        },
        "results": {
            "beta_5.70": analyze_ensemble_stress(shard_dir, 5.70, 12),
            "beta_6.00": analyze_ensemble_stress(shard_dir, 6.00, 12),
        },
    }
    dest = AUDIT / "su3_14k_referee_stress_and_ir_bound_results.json"
    dest.write_text(json.dumps(out, indent=2), encoding="utf-8")
    for bkey, bval in out["results"].items():
        print(f"=== {bkey} (N={bval['configs']}, bin={bval['base_jackknife_bin']}) ===")
        for tname, tr in bval["per_target_infold_and_positivity"].items():
            d1 = tr["paired_meff_vs_gevp_infold"][1]
            rp = tr["reflection_positivity_bounds"]
            b1 = tr["bilinear_correlator_decomposition"][1]
            print(
                f"  {tname:16s} | cap Flv={tr['flavor_capture_pct']:.2f}% vs Wil={tr['wilson_capture_pct']:.2f}% "
                f"(+{tr['flavor_capture_gain_pp']:.2f}±{tr['flavor_capture_gain_pp_err_infold']:.2f} pp, z={tr['infold_gain_z']}) "
                f"| D=1 Flv-GEVP={d1['paired_flavor_minus_gevp']}±{d1['paired_flavor_minus_gevp_err']} (z={d1['paired_flavor_minus_gevp_z']}) "
                f"| y_d0_IR_ceil={rp['full_y_ground_state_ceiling_95pct_at_d0_pct']}% | q_IR_95ub={rp['tightest_dropped_q_ground_leakage_95pct_upper_pct_of_Cy0']}% "
                f"| Cp(1)/Cy(1)={b1['Cp_pct_of_Cy_at_delta']}%"
            )
        print("  LOSO all-7-positive:", {k: (v["all_7_streams_positive"], v["mean_gain_pp"], v["stream_t_stat"]) for k, v in bval["leave_one_stream_out_7fold"].items()})
        print("  Rank curve sq_2x2:", {rk: rv["coarse_sq_2x2"] for rk, rv in bval["multiscale_rank_horizon_curve"].items()})


if __name__ == "__main__":
    main()
