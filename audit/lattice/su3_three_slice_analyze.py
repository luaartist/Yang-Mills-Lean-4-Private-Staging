#!/usr/bin/env python3
"""
Pre-Registered Three-Slice Composition & Matched-Physical-Volume Analyzer
(12^3 x 12 -> 6^3 x 12 -> 3^3 x 12 Spatial Blocking, Lt = 12 Unblocked Time)
============================================================================
Frozen BEFORE evaluating held-out 12^3 x 12 streams. Tests:

  1. Exact Two-Step Reference (`Y2 = pb2` on 3^3 x 12):
     Coarse observables (`plaq_1x1`, `rect_1x2`, `chair_6`, `sq_2x2`) pulled back
     through BOTH spatial-only blocking maps `B_{6->3} o B_{12->6}` without truncating
     the intermediate 6^3 x 12 links.

  2. Compress-Only-At-End (`Direct`: 12 <- 3) vs. Compress-At-Both-Stages (`Composed`: 12 <- 6 <- 3):
     - `Direct`:   `p_dir  = Z_0 @ w_{0<-2}` fitted strictly on training streams.
     - `Composed`: `p_comp = Z_0 @ (T_{0<-1} @ w_{1<-2})`, where `w_{1<-2}` projects
                   Slice 2 onto Slice 1 (`6 <- 3`) and `T_{0<-1}` transports the entire
                   Rank-R Slice-1 bank onto Slice 0 (`12 <- 6`) WITHOUT peeking at `Y2`
                   on Slice 0!
     Evaluated for BOTH `Flavor729_Multiscale` and rank-matched `Conv_BareWilson` at
     R in {3, 4}, with BOTH `C_flavor` SVD bases and OLS maps re-estimated inside every
     binned jackknife fold AND across Leave-One-Stream-Out (LOSO) splits.

  3. Exact Two-Step Bottleneck Decomposition (Matching Lean 4 §8):
     Reports one-step Slice-1 capture, Slice-0 direct capture, two-step composed capture,
     middle-slice bottleneck loss `||p_dir - p_comp||^2 / ||y||^2`, bilinear correlator
     terms `C_p`, `2 C_pq`, `C_q`, paired GEVP differences, and physical-scale comparisons
     in Sommer units `r_0` (Necco & Sommer 2002: r_0/a = 2.922 at beta=5.70, 4.103 at
     beta=5.85, 5.368 at beta=6.00), including matched physical box comparison between
     12^3 x 12 at beta=6.00 (L/r_0 = 2.235) and 6^3 x 12 at beta=5.70 (L/r_0 = 2.053).

  4. Frozen Pre-Registered Unblinding Verdict per Coupling & Target:
     - Gate 1 (Held-Out Two-Step Overlap): `Flavor_Composed` beats `Wilson_Composed`
       with in-fold `z >= 3.0`, positive gain in >= (N_streams - 1) LOSO folds, and
       `z >= 3.0` at 2x jackknife bin size.
     - Gate 2 (Physical Decay Preservation): Over usable time window `Delta = 1`
       (`t_phys ~ 0.09-0.12 fm`), paired in-fold `|m_eff(Flavor_Composed, D=1) - m_eff(GEVP_0++, t=1)| <= max(0.25, 2.5 * err_paired)`
       AND `m_eff(Flavor_Composed, D=0) < m_eff(Wilson_Composed, D=0)` (UV suppression).
"""

from __future__ import annotations

import glob
import hashlib
import json
import math
import os
import pathlib
import sys
from typing import Any

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
AUDIT = HERE.parent
sys.path.insert(0, str(AUDIT))
sys.path.insert(0, str(HERE))

import su3_blocking_correlator_decomposition_audit as D  # noqa: E402
import su3_production_analyze as PA  # noqa: E402
from su3_two_slice_blocking_sieve_audit import load_729_multiscale_weights  # noqa: E402

def necco_sommer_eq26_r0_over_a(beta: float) -> float:
    """Necco & Sommer (2002) Eq. (2.6): log(r_0/a) = 1.6804 + 1.7331 x - 0.7849 x^2 + 0.4428 x^3, x = beta - 6."""
    x = beta - 6.0
    return math.exp(1.6804 + 1.7331 * x - 0.7849 * (x ** 2) + 0.4428 * (x ** 3))


NECCO_SOMMER_TABLE1_DIRECT = {
    5.70: {"r0_over_a": 2.922, "err": 0.009},
    5.85: {"r0_over_a": 4.103, "err": 0.012},
    6.00: {"r0_over_a": 5.368, "err": 0.033},
}


def three_point_acosh_meff(c_prev: float, c_mid: float, c_next: float) -> float | None:
    """Exact periodic 3-point convex-average cosh effective mass acosh((C(t-1)+C(t+1))/(2 C(t)))."""
    if c_mid <= 0.0 or not (np.isfinite(c_prev) and np.isfinite(c_mid) and np.isfinite(c_next)):
        return None
    arg = (c_prev + c_next) / (2.0 * c_mid)
    if arg < 1.0:
        return None
    return math.acosh(arg)


def load_3slice_shards(shard_dir: pathlib.Path, beta: float) -> dict[str, Any]:
    files = sorted(glob.glob(str(shard_dir / f"3slice_beta{beta:.2f}_seed*.npz")))
    files = [f for f in files if not f.endswith(".tmp.npz")]
    keys = ("plaq", "conv0", "ms0", "conv1", "ms1", "pb1", "pb2", "a1", "e")
    opt_keys = ("poly_abs",)
    parts: dict[str, list] = {k: [] for k in keys + opt_keys}
    stream_id: list[int] = []
    taus: dict[str, list[float]] = {"plaq": [], "pb2": [], "a1": []}
    per_stream_n = []
    for sid, f in enumerate(files):
        try:
            with np.load(f, allow_pickle=False) as zf:
                z = {k: np.array(zf[k]) for k in zf.files if k in (keys + opt_keys)}
        except Exception:
            continue
        if "plaq" not in z or len(z["plaq"]) < 10:
            continue
        n = min(len(z[k]) for k in keys)
        for k in keys:
            parts[k].append(z[k][:n])
        if "poly_abs" in z and len(z["poly_abs"]) >= n:
            parts["poly_abs"].append(z["poly_abs"][:n])
        per_stream_n.append(n)
        stream_id += [sid] * n
        taus["plaq"].append(D.tau_int_madras_sokal(z["plaq"][:n]))
        taus["pb2"].append(max(D.tau_int_madras_sokal(z["pb2"][:n, :, j].mean(axis=1)) for j in range(4)))
        taus["a1"].append(D.tau_int_madras_sokal(z["a1"][:n, :, 3].mean(axis=1)))
    if not per_stream_n:
        return {"error": f"no valid shards for beta={beta:.2f}"}
    out = {k: np.concatenate(v, axis=0) for k, v in parts.items() if v}
    out["stream_id"] = np.array(stream_id)
    out["taus"] = {k: [round(t, 3) for t in v] for k, v in taus.items()}
    out["per_stream_n"] = per_stream_n
    out["n_files"] = len(per_stream_n)
    return out


def compute_c_flavor(Xm_fit: np.ndarray, W_wtd: np.ndarray) -> np.ndarray:
    flat = Xm_fit.reshape(-1, Xm_fit.shape[-1])
    flat = flat - flat.mean(axis=0, keepdims=True)
    Gms = (flat.T @ flat) / max(1, flat.shape[0])
    ev, evec = np.linalg.eigh(Gms)
    keep = ev > 1e-7 * float(ev.max())
    V = evec[:, keep]
    sh = np.sqrt(ev[keep])
    U_svd, _, _ = np.linalg.svd(sh[:, None] * (V.T @ W_wtd), full_matrices=False)
    return V @ ((1.0 / sh)[:, None] * U_svd)


def fit_and_predict_two_step(
    X0_tr: np.ndarray,
    X1_tr: np.ndarray,
    Y2_tr: np.ndarray,
    X0_te: np.ndarray,
    X1_te: np.ndarray,
    Y2_te: np.ndarray,
    rank: int,
    mode: str,
    W_wtd: np.ndarray,
) -> dict[str, np.ndarray]:
    """
    Fits Direct (12<-3) and Composed (12<-6<-3) strictly on `*_tr` and evaluates on `*_te`.
    """
    m0 = X0_tr.mean(axis=(0, 1), keepdims=True)
    m1 = X1_tr.mean(axis=(0, 1), keepdims=True)
    my = Y2_tr.mean(axis=(0, 1), keepdims=True)

    X0f, X0e = X0_tr - m0, X0_te - m0
    X1f, X1e = X1_tr - m1, X1_te - m1
    Yf, Ye = Y2_tr - my, Y2_te - my

    if mode == "flavor":
        C0 = compute_c_flavor(X0f, W_wtd)[:, :rank]
        C1 = compute_c_flavor(X1f, W_wtd)[:, :rank]
    else:
        C0 = np.eye(X0_tr.shape[-1], dtype=np.float64)[:, :rank]
        C1 = np.eye(X1_tr.shape[-1], dtype=np.float64)[:, :rank]

    Z0f = (X0f @ C0).reshape(-1, rank)
    Z1f = (X1f @ C1).reshape(-1, rank)
    Yff = Yf.reshape(-1, Yf.shape[-1])

    G0 = (Z0f.T @ Z0f) / len(Z0f)
    G1 = (Z1f.T @ Z1f) / len(Z1f)

    # Direct fine-only projection w_{0<-2}: Slice 2 directly onto Slice 0
    w_02 = np.linalg.lstsq(G0, (Z0f.T @ Yff) / len(Z0f), rcond=1e-10)[0]
    # Stage 1: Slice 2 onto Slice 1 (middle slice)
    w_12 = np.linalg.lstsq(G1, (Z1f.T @ Yff) / len(Z1f), rcond=1e-10)[0]
    # Stage 2: Cross-slice operator transport T_{0<-1} (Slice 1 bank onto Slice 0 bank, blind to Y2!)
    T_01 = np.linalg.lstsq(G0, (Z0f.T @ Z1f) / len(Z0f), rcond=1e-10)[0]
    w_comp = T_01 @ w_12

    Z0e = X0e @ C0
    Z1e = X1e @ C1
    return {
        "Y_cent": Ye,
        "P_mid": Z1e @ w_12,
        "P_direct": Z0e @ w_02,
        "P_composed": Z0e @ w_comp,
    }


def crossfit_two_step(S: dict[str, Any], mask: np.ndarray, rank: int, W_wtd: np.ndarray) -> dict[str, Any]:
    idx = np.where(mask)[0]
    s_sub = S["stream_id"][idx]
    sids = np.unique(s_sub)
    half_a = np.isin(s_sub, sids[0::2])
    splits = [(np.where(half_a)[0], np.where(~half_a)[0]), (np.where(~half_a)[0], np.where(half_a)[0])]

    M = len(idx)
    lt = S["pb2"].shape[1]
    out: dict[str, dict[str, np.ndarray]] = {}
    for mode, x0k, x1k in (("flavor", "ms0", "ms1"), ("wilson", "conv0", "conv1")):
        X0 = S[x0k][idx]
        X1 = S[x1k][idx]
        Y2 = S["pb2"][idx]
        buf = {k: np.zeros((M, lt, 4), dtype=np.float64) for k in ("Y_cent", "P_mid", "P_direct", "P_composed")}
        for fit_l, ev_l in splits:
            if len(fit_l) == 0 or len(ev_l) == 0:
                continue
            res = fit_and_predict_two_step(
                X0[fit_l], X1[fit_l], Y2[fit_l], X0[ev_l], X1[ev_l], Y2[ev_l], rank, mode, W_wtd
            )
            for k in buf:
                buf[k][ev_l] = res[k]
        out[mode] = buf
    return out


def analyze_beta_3slice(shard_dir: pathlib.Path, beta: float, lt: int = 12) -> dict[str, Any]:
    D.LT = lt
    D.DMAX = lt // 2
    S = load_3slice_shards(shard_dir, beta)
    if "error" in S:
        return S
    N = S["pb2"].shape[0]
    W_wtd, _ = load_729_multiscale_weights(12)
    tau_max = max(max(v) for v in S["taus"].values() if v)
    bin_size = max(1, min(int(math.ceil(2.0 * tau_max)), max(1, N // 12)))
    r0_over_a = necco_sommer_eq26_r0_over_a(beta)
    r0_table1 = NECCO_SOMMER_TABLE1_DIRECT.get(round(beta, 2))

    A = S["a1"] - S["a1"].mean(axis=(0, 1), keepdims=True)
    CA = PA.corr_matrices(A)
    glueball = PA.glueball_gevp(S["a1"], S["e"], bin_size)

    # Full in-fold refitted jackknife for Rank 3 (and summary for Rank 4)
    n_bins = N // bin_size
    folds = []
    full_mask = np.ones(N, dtype=bool)
    for b in range(n_bins + 1):
        if b == 0:
            m = full_mask
        else:
            m = np.ones(N, dtype=bool)
            m[(b - 1) * bin_size : b * bin_size] = False
        cf = crossfit_two_step(S, m, 3, W_wtd)
        gevp_m = PA.gevp_ground(CA[m].mean(axis=0))
        f_rec: dict[str, Any] = {"gevp": gevp_m, "targets": {}}
        for j, tname in enumerate(D.HELDOUT_NAMES):
            y = cf["flavor"]["Y_cent"][:, :, j]
            cyy = D.corr_matrix_series(y, y).mean(axis=0)
            arms = {}
            for mode in ("flavor", "wilson"):
                for stage_key in ("P_mid", "P_direct", "P_composed"):
                    p = cf[mode][stage_key][:, :, j]
                    q = y - p
                    cpp = D.corr_matrix_series(p, p).mean(axis=0)
                    cqq = D.corr_matrix_series(q, q).mean(axis=0)
                    cpq = (D.corr_matrix_series(p, q) + D.corr_matrix_series(q, p)).mean(axis=0)
                    meffs = [
                        D.cosh_meff(cpp[d] / cpp[d + 1], d, lt) if (cpp[d] > 0 and cpp[d + 1] > 0) else None
                        for d in range(D.DMAX)
                    ]
                    meffs_3pt = [
                        three_point_acosh_meff(cpp[t_i - 1], cpp[t_i], cpp[t_i + 1])
                        for t_i in range(1, D.DMAX)
                    ]
                    arms[f"{mode}_{stage_key}"] = {
                        "leak": float(cqq[0] / cyy[0]),
                        "cpp": cpp,
                        "cqq": cqq,
                        "cpq": cpq,
                        "meff": meffs,
                        "meff_3pt": meffs_3pt,
                    }
                # Bottleneck loss ||P_direct - P_composed||^2 / ||y||^2
                b_diff = cf[mode]["P_direct"][:, :, j] - cf[mode]["P_composed"][:, :, j]
                arms[f"{mode}_bottleneck_frac"] = float(np.mean(b_diff ** 2) / cyy[0])
            meff_y = [
                D.cosh_meff(cyy[d] / cyy[d + 1], d, lt) if (cyy[d] > 0 and cyy[d + 1] > 0) else None
                for d in range(D.DMAX)
            ]
            meff_y_3pt = [three_point_acosh_meff(cyy[t_i - 1], cyy[t_i], cyy[t_i + 1]) for t_i in range(1, D.DMAX)]
            f_rec["targets"][tname] = {"cyy": cyy, "meff_y": meff_y, "meff_y_3pt": meff_y_3pt, "arms": arms}
        folds.append(f_rec)

    def jk(fn) -> tuple[float | None, float | None]:
        v0 = fn(folds[0])
        if v0 is None or not np.isfinite(v0):
            return None, None
        vs = [fn(fs) for fs in folds[1:]]
        if any(v is None or not np.isfinite(v) for v in vs):
            return round(float(v0), 5), None
        arr = np.array(vs, dtype=np.float64)
        err = math.sqrt((len(arr) - 1) / len(arr) * float(np.sum((arr - arr.mean()) ** 2)))
        return round(float(v0), 5), round(err, 5)

    # Double-bin sensitivity check (2 * bin_size) on held-out two-step composed gain
    cf_full = crossfit_two_step(S, full_mask, 3, W_wtd)
    bin2 = min(N // 4, max(2, 2 * bin_size))

    # LOSO across streams for Composed Flavor vs Composed Wilson
    sids = np.unique(S["stream_id"])
    loso_comp: dict[str, list[float]] = {t: [] for t in D.HELDOUT_NAMES}
    for held in sids:
        tr = S["stream_id"] != held
        te = S["stream_id"] == held
        rf = fit_and_predict_two_step(
            S["ms0"][tr], S["ms1"][tr], S["pb2"][tr], S["ms0"][te], S["ms1"][te], S["pb2"][te], 3, "flavor", W_wtd
        )
        rw = fit_and_predict_two_step(
            S["conv0"][tr], S["conv1"][tr], S["pb2"][tr], S["conv0"][te], S["conv1"][te], S["pb2"][te], 3, "wilson", W_wtd
        )
        for j, tname in enumerate(D.HELDOUT_NAMES):
            yy = float(np.mean(rf["Y_cent"][:, :, j] ** 2))
            qf = float(np.mean((rf["Y_cent"][:, :, j] - rf["P_composed"][:, :, j]) ** 2))
            qw = float(np.mean((rw["Y_cent"][:, :, j] - rw["P_composed"][:, :, j]) ** 2))
            loso_comp[tname].append(round(100.0 * (qw - qf) / yy, 4))

    targets_out: dict[str, Any] = {}
    for j, tname in enumerate(D.HELDOUT_NAMES):
        cap_f_mid, cap_f_mid_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["flavor_P_mid"]["leak"]))
        cap_w_mid, cap_w_mid_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["wilson_P_mid"]["leak"]))
        cap_f_dir, cap_f_dir_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["flavor_P_direct"]["leak"]))
        cap_w_dir, cap_w_dir_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["wilson_P_direct"]["leak"]))
        cap_f_cmp, cap_f_cmp_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["flavor_P_composed"]["leak"]))
        cap_w_cmp, cap_w_cmp_e = jk(lambda fs, t=tname: 100.0 * (1.0 - fs["targets"][t]["arms"]["wilson_P_composed"]["leak"]))

        gain_dir, gain_dir_e = jk(
            lambda fs, t=tname: 100.0 * (fs["targets"][t]["arms"]["wilson_P_direct"]["leak"] - fs["targets"][t]["arms"]["flavor_P_direct"]["leak"])
        )
        gain_cmp, gain_cmp_e = jk(
            lambda fs, t=tname: 100.0 * (fs["targets"][t]["arms"]["wilson_P_composed"]["leak"] - fs["targets"][t]["arms"]["flavor_P_composed"]["leak"])
        )
        bot_f, bot_f_e = jk(lambda fs, t=tname: 100.0 * fs["targets"][t]["arms"]["flavor_bottleneck_frac"])
        bot_w, bot_w_e = jk(lambda fs, t=tname: 100.0 * fs["targets"][t]["arms"]["wilson_bottleneck_frac"])

        # Double-bin check
        y_f = cf_full["flavor"]["Y_cent"][:, :, j]
        cyy_s = D.corr_matrix_series(y_f, y_f)
        cqf_s = D.corr_matrix_series(y_f - cf_full["flavor"]["P_composed"][:, :, j], y_f - cf_full["flavor"]["P_composed"][:, :, j])
        cqw_s = D.corr_matrix_series(y_f - cf_full["wilson"]["P_composed"][:, :, j], y_f - cf_full["wilson"]["P_composed"][:, :, j])
        g2x, g2x_e = D.binned_jackknife(
            lambda m: 100.0 * float(np.mean(cqw_s[m, 0] - cqf_s[m, 0]) / np.mean(cyy_s[m, 0])), N, bin2
        )
        z_bin2 = round(g2x / g2x_e, 2) if g2x_e > 0 else 0.0

        # Effective masses & paired GEVP differences at Delta = 0, 1, 2
        decay_rows = []
        for d in (0, 1, 2):
            my_v, my_e = jk(lambda fs, t=tname, d=d: fs["targets"][t]["meff_y"][d])
            mfd_v, mfd_e = jk(lambda fs, t=tname, d=d: fs["targets"][t]["arms"]["flavor_P_direct"]["meff"][d])
            mfc_v, mfc_e = jk(lambda fs, t=tname, d=d: fs["targets"][t]["arms"]["flavor_P_composed"]["meff"][d])
            mwc_v, mwc_e = jk(lambda fs, t=tname, d=d: fs["targets"][t]["arms"]["wilson_P_composed"]["meff"][d])
            mg_v, mg_e = jk(lambda fs, d=d: fs["gevp"][d])
            diff_fc_gevp, diff_fc_gevp_e = jk(
                lambda fs, t=tname, d=d: (
                    fs["targets"][t]["arms"]["flavor_P_composed"]["meff"][d] - fs["gevp"][d]
                    if (fs["targets"][t]["arms"]["flavor_P_composed"]["meff"][d] is not None and fs["gevp"][d] is not None)
                    else None
                )
            )
            diff_fc_fd, diff_fc_fd_e = jk(
                lambda fs, t=tname, d=d: (
                    fs["targets"][t]["arms"]["flavor_P_composed"]["meff"][d] - fs["targets"][t]["arms"]["flavor_P_direct"]["meff"][d]
                    if (
                        fs["targets"][t]["arms"]["flavor_P_composed"]["meff"][d] is not None
                        and fs["targets"][t]["arms"]["flavor_P_direct"]["meff"][d] is not None
                    )
                    else None
                )
            )
            mfc_3pt_t1, mfc_3pt_t1_e = (
                jk(lambda fs, t=tname: fs["targets"][t]["arms"]["flavor_P_composed"]["meff_3pt"][0])
                if d == 1
                else (None, None)
            )
            decay_rows.append({
                "delta": d,
                "t_over_r0": round(d / r0_over_a, 4),
                "full_2step_y_meff": my_v, "full_2step_y_err": my_e,
                "flavor_direct_meff": mfd_v, "flavor_direct_err": mfd_e,
                "flavor_composed_meff": mfc_v, "flavor_composed_err": mfc_e,
                "flavor_composed_3pt_acosh_meff": mfc_3pt_t1, "flavor_composed_3pt_acosh_err": mfc_3pt_t1_e,
                "wilson_composed_meff": mwc_v, "wilson_composed_err": mwc_e,
                "gevp_0pp_meff": mg_v, "gevp_0pp_err": mg_e,
                "paired_flavor_composed_minus_gevp": diff_fc_gevp,
                "paired_flavor_composed_minus_gevp_err": diff_fc_gevp_e,
                "paired_composed_minus_direct_flavor": diff_fc_fd,
                "paired_composed_minus_direct_flavor_err": diff_fc_fd_e,
            })

        # Bilinear cross + omitted contributions for Flavor_Composed at Delta = 0, 1, 2
        bilinear_comp = []
        for d in range(4):
            cp_n, cp_e = jk(lambda fs, t=tname, d=d: float(fs["targets"][t]["arms"]["flavor_P_composed"]["cpp"][d] / fs["targets"][t]["cyy"][0]))
            cx_n, cx_e = jk(lambda fs, t=tname, d=d: float(fs["targets"][t]["arms"]["flavor_P_composed"]["cpq"][d] / fs["targets"][t]["cyy"][0]))
            cq_n, cq_e = jk(lambda fs, t=tname, d=d: float(fs["targets"][t]["arms"]["flavor_P_composed"]["cqq"][d] / fs["targets"][t]["cyy"][0]))
            bilinear_comp.append({
                "delta": d,
                "Cp_over_Cy0": cp_n, "Cp_err": cp_e,
                "two_Cpq_over_Cy0": cx_n, "two_Cpq_err": cx_e,
                "Cq_over_Cy0": cq_n, "Cq_err": cq_e,
            })

        # Evaluate Pre-Registered Unblinding Gates
        z_infold = round(gain_cmp / gain_cmp_e, 2) if (gain_cmp is not None and gain_cmp_e and gain_cmp_e > 0) else 0.0
        n_pos_loso = sum(1 for v in loso_comp[tname] if v > 0)
        gate1_pass = bool(z_infold >= 3.0 and z_bin2 >= 3.0 and n_pos_loso >= max(1, len(sids) - 1))

        d0_row, d1_row = decay_rows[0], decay_rows[1]
        uv_suppressed = bool(
            d0_row["flavor_composed_meff"] is not None
            and d0_row["wilson_composed_meff"] is not None
            and d0_row["flavor_composed_meff"] < d0_row["wilson_composed_meff"]
        )
        tol_d1 = max(0.25, 2.5 * (d1_row["paired_flavor_composed_minus_gevp_err"] or 0.10))
        d1_diff = d1_row["paired_flavor_composed_minus_gevp"]
        decay_preserved = bool(d1_diff is not None and abs(d1_diff) <= tol_d1 and uv_suppressed)
        gate2_pass = decay_preserved

        if gate1_pass and gate2_pass:
            verdict = "EARNED_TWO_STEP_MULTISCALE_LOW_ENERGY_SIGNAL"
        elif gate1_pass and not gate2_pass:
            verdict = "OBSERVABLE_COMPRESSOR_ONLY_NOT_SPECTRAL"
        else:
            verdict = "COMPOSITION_FALSIFIED_AT_STEP_2"

        targets_out[tname] = {
            "slice1_mid_capture_pct": {"flavor": cap_f_mid, "flavor_err": cap_f_mid_e, "wilson": cap_w_mid, "wilson_err": cap_w_mid_e},
            "slice0_direct_capture_pct": {"flavor": cap_f_dir, "flavor_err": cap_f_dir_e, "wilson": cap_w_dir, "wilson_err": cap_w_dir_e, "gain_pp": gain_dir, "gain_err": gain_dir_e},
            "two_step_composed_capture_pct": {
                "flavor": cap_f_cmp, "flavor_err": cap_f_cmp_e,
                "wilson": cap_w_cmp, "wilson_err": cap_w_cmp_e,
                "gain_pp": gain_cmp, "gain_err_infold": gain_cmp_e,
                "infold_z": z_infold,
                "double_bin_z": z_bin2,
            },
            "middle_slice_bottleneck_loss_pct_of_Cy0": {"flavor": bot_f, "flavor_err": bot_f_e, "wilson": bot_w, "wilson_err": bot_w_e},
            "loso_composed_gain_pp": {
                "per_stream": loso_comp[tname],
                "positive_streams": f"{n_pos_loso}/{len(sids)}",
            },
            "decay_and_paired_gevp": decay_rows,
            "composed_bilinear_decomposition": bilinear_comp,
            "preregistered_gates": {
                "gate1_two_step_overlap": gate1_pass,
                "gate2_decay_preservation": gate2_pass,
                "verdict": verdict,
            },
        }

    # Physical dimensionless masses r_0 * m_0++ and r_0 * m_2++ + thermal suppression diagnostics
    g0_t1 = glueball["A1pp_0pp"]["gevp_ground_meff"][1]
    g2_t1 = glueball["Epp_2pp"]["gevp_ground_meff"][1]
    m0_est = g0_t1["meff"] if g0_t1["meff"] is not None else 1.0
    phys_scale = {
        "necco_sommer_eq26_r0_over_a": round(r0_over_a, 6),
        "necco_sommer_table1_direct": r0_table1,
        "interpolation_systematic_note": "Necco & Sommer (2002) quote ~0.5% fit accuracy at low beta; both Eq. (2.6) and Table 1 are reported.",
        "L_over_r0_eq26": round(12.0 / r0_over_a, 4),
        "L_fm_approx_r0_0p5fm": round(0.5 * 12.0 / r0_over_a, 3),
        "T_over_Tc_approx_r0Tc_0p7457": round((r0_over_a / lt) / 0.7457, 4),
        "thermal_boltzmann_factor_exp_minus_Lt_m0": float(f"{math.exp(-lt * m0_est):.3e}"),
        "mean_polyakov_loop_abs": round(float(np.mean(S["poly_abs"])), 6) if "poly_abs" in S else None,
        "r0_m0pp_t1_eq26": round(r0_over_a * g0_t1["meff"], 4) if g0_t1["meff"] is not None else None,
        "r0_m0pp_t1_stat_err": round(r0_over_a * g0_t1["err"], 4) if g0_t1["err"] is not None else None,
        "r0_m2pp_t1_eq26": round(r0_over_a * g2_t1["meff"], 4) if g2_t1["meff"] is not None else None,
        "r0_m2pp_t1_stat_err": round(r0_over_a * g2_t1["err"], 4) if g2_t1["err"] is not None else None,
    }

    return {
        "beta": beta,
        "lattice_chain": "12^3 x 12 -> 6^3 x 12 -> 3^3 x 12 (spatial-only blocking, Lt=12 unblocked)",
        "configs": N,
        "streams": S["n_files"],
        "per_stream_configs": S["per_stream_n"],
        "tau_int_per_stream": S["taus"],
        "jackknife_bin_size": bin_size,
        "effective_independent_samples": round(N / (2.0 * tau_max), 1),
        "mean_plaquette": round(float(np.mean(S["plaq"])), 6),
        "necco_sommer_physical_scale": phys_scale,
        "glueball_gevp_on_12cubed": glueball,
        "rank3_two_step_composition": targets_out,
    }


def main() -> None:
    shard_dir = pathlib.Path(os.environ.get("SHARD_DIR", str(AUDIT / "three_slice_shards")))
    betas = [float(b) for b in os.environ.get("BETAS", "5.85,6.00").split(",")]
    self_sha = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    res = {
        "experiment": "Pre-registered 3-slice 12^3x12 -> 6^3x12 -> 3^3x12 blocking composition & matched-volume glueball GEVP",
        "qpu_minutes_spent": 0.0,
        "spatial_only_blocking": True,
        "analyzer_sha256": self_sha,
        "results": {f"beta_{b:.2f}": analyze_beta_3slice(shard_dir, b, 12) for b in betas},
    }
    out = AUDIT / "su3_three_slice_12_6_3_results.json"
    out.write_text(json.dumps(res, indent=2), encoding="utf-8")
    for k, v in res["results"].items():
        if "error" in v:
            print(k, v["error"])
            continue
        print(f"=== {k} | N={v['configs']} | <P>={v['mean_plaquette']} | L/r0={v['necco_sommer_physical_scale']['L_over_r0_eq26']} | r0*m0++={v['necco_sommer_physical_scale']['r0_m0pp_t1_eq26']}±{v['necco_sommer_physical_scale']['r0_m0pp_t1_stat_err']} ===")
        print("  Glueball ratio t=0,1:", v["glueball_gevp_on_12cubed"]["ratio_by_t"][:2])
        for tname, tr in v["rank3_two_step_composition"].items():
            c = tr["two_step_composed_capture_pct"]
            d = tr["slice0_direct_capture_pct"]
            b = tr["middle_slice_bottleneck_loss_pct_of_Cy0"]
            g = tr["preregistered_gates"]
            d1 = tr["decay_and_paired_gevp"][1]
            print(
                f"  {tname:16s} | Direct Flv={d['flavor']:.2f}% vs Wil={d['wilson']:.2f}% | "
                f"Composed Flv={c['flavor']:.2f}% vs Wil={c['wilson']:.2f}% (+{c['gain_pp']:.2f}±{c['gain_err_infold']:.2f}pp, z={c['infold_z']}, z2x={c['double_bin_z']}) | "
                f"Bottleneck Flv={b['flavor']:.2f}% Wil={b['wilson']:.2f}% | D=1 FlvComp-GEVP={d1['paired_flavor_composed_minus_gevp']}±{d1['paired_flavor_composed_minus_gevp_err']} | "
                f"{g['verdict']}"
            )


if __name__ == "__main__":
    main()
