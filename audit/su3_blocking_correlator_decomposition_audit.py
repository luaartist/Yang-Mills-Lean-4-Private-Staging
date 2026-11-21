#!/usr/bin/env python3
"""
Blocking Correlator-Distortion Decomposition + Glueball Signal-Quality Pilot
=============================================================================
Answers the open question from the two-slice 6^4 -> 3^4 sieve: the 729-Flavor
dictionary captured MORE of the pulled-back coarse observables than same-rank
Wilson loops, yet its projected correlator ratio C(a_c)/C(0) differed MORE from
the full pullback's. What did the sieve keep, what did it drop, and did the drop
matter for the decay?

Protocol (0.0 QPU minutes, CPU only):
  1. Pullbacks at EVERY fine time slice. Spatial-only blocking (OS-safe: coarse
     spatial links at fine slice t_f depend only on slice t_f) applied to
     U_f and to U_f shifted by one fine time step gives y_j(t_f) for all
     t_f = 0..5, so correlators exist at Delta = 0, 1, 2, 3 fine steps.
  2. Two-fold cross-fitted projections. Projector coefficients for each
     held-out coarse target are fitted on one half of the configurations and
     evaluated on the other half (and vice versa), so neither dictionary gets
     in-sample credit.
  3. Exact correlator decomposition y = p + q:
        C_yy(D) = C_pp(D) + [C_pq(D) + C_qp(D)] + C_qq(D)
     with cosh effective masses (periodic L_t = 6) for y, p and q, and a
     paired, binned jackknife over configurations for every Flavor - Wilson
     difference.
  4. Decision test. If the Flavor-kept part p has a LOWER effective mass than
     the full y at short separation and agrees with y's large-separation
     effective mass, the "distortion" is ground-state enhancement (the dropped
     q carries fast-decaying UV content). If q decays SLOWER than p, the sieve
     dropped low-energy content that matters.
  5. Glueball signal-quality pilot at beta = 5.70 and 6.00: integrated
     autocorrelation times (Madras-Sokal window) and jackknife signal-to-noise
     of A1++ and E++ correlators at each Delta, BEFORE budgeting any large run.
  6. Optional Perplexity Decisions API read-out (advisory only) on the measured
     summary if PERPLEXITY_API_KEY is configured.
"""

from __future__ import annotations

import json
import math
import os
import pathlib
import re
import sys
from typing import Any

import numpy as np

AUDIT_DIR = pathlib.Path(r"c:\Users\walla\source\repos\Yang-Mills-Lean-4-Scaffold-Archive\audit")
sys.path.insert(0, str(AUDIT_DIR))

from su3_two_slice_blocking_sieve_audit import (  # noqa: E402
    ape_smear_spatial_3d,
    block_4d_su3_field,
    load_729_multiscale_weights,
    sample_4d_su3_wilson_ensemble,
    spatial_a1pp_observables_per_t,
)
from su3_post_sieve_pdg_and_glueball_forensics import channel_observables_per_t  # noqa: E402

LT = 6
DMAX = 3
HELDOUT_NAMES = ["coarse_plaq_1x1", "coarse_rect_1x2", "coarse_chair_6", "coarse_sq_2x2"]


# ---------------------------------------------------------------------------
# Statistics helpers
# ---------------------------------------------------------------------------

def tau_int_madras_sokal(series: np.ndarray, c_window: float = 5.0) -> float:
    x = np.asarray(series, dtype=np.float64)
    x = x - x.mean()
    n = len(x)
    var = float(x @ x) / n
    if var <= 0.0 or n < 8:
        return 0.5
    tau = 0.5
    for k in range(1, n // 2):
        rho = float(x[:-k] @ x[k:]) / ((n - k) * var)
        tau += rho
        if k >= c_window * tau:
            break
    return max(0.5, tau)


def binned_jackknife(stat_fn, n_cfg: int, bin_size: int) -> tuple[float, float]:
    """Delete-one-bin jackknife over configuration indices; stat_fn(mask) -> float."""
    n_bins = n_cfg // bin_size
    full = stat_fn(np.ones(n_cfg, dtype=bool))
    vals = []
    for b in range(n_bins):
        mask = np.ones(n_cfg, dtype=bool)
        mask[b * bin_size:(b + 1) * bin_size] = False
        vals.append(stat_fn(mask))
    vals_arr = np.array(vals, dtype=np.float64)
    err = math.sqrt((n_bins - 1) / n_bins * float(np.sum((vals_arr - vals_arr.mean()) ** 2)))
    return full, err


def cosh_meff(r: float, d: int, T: int | None = None) -> float | None:
    """Solve r = cosh(m (d - T/2)) / cosh(m (d + 1 - T/2)) for m > 0 (None if r <= 1 or invalid)."""
    if T is None:
        T = LT
    if not np.isfinite(r) or r <= 1.0:
        return None
    f = lambda m: math.cosh(m * (d - T / 2)) / math.cosh(m * (d + 1 - T / 2)) - r
    lo, hi = 1e-9, 20.0
    if f(hi) < 0:
        return None
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def corr_matrix_series(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Per-config correlator <a(t) b(t + D)>_t for D = 0..DMAX; a, b shape (N, LT). Returns (N, DMAX+1)."""
    out = np.zeros((a.shape[0], DMAX + 1), dtype=np.float64)
    for d in range(DMAX + 1):
        out[:, d] = np.mean(a * np.roll(b, shift=-d, axis=1), axis=1)
    return out


# ---------------------------------------------------------------------------
# Measurement
# ---------------------------------------------------------------------------

def measure_fine_and_pullbacks(configs: list[np.ndarray]) -> dict[str, np.ndarray]:
    conv_l, ms_l, pb_l, a1_l, e_l = [], [], [], [], []
    for U_f in configs:
        U0 = U_f[..., :3, :, :]
        U1 = ape_smear_spatial_3d(U0, alpha_ape=0.45)
        U2 = ape_smear_spatial_3d(U1, alpha_ape=0.45)
        o0 = spatial_a1pp_observables_per_t(U0)
        o1 = spatial_a1pp_observables_per_t(U1)
        o2 = spatial_a1pp_observables_per_t(U2)
        conv_l.append(np.column_stack([o0[k] for k in ("plaq_1x1", "rect_1x2", "sq_2x2", "chair_6", "rect_1x3", "twist_3d_8")]))
        ms_l.append(np.column_stack(
            [o[k] for o in (o0, o1, o2) for k in ("plaq_1x1", "rect_1x2", "sq_2x2", "chair_6")]
        ))

        # Pullbacks at every fine slice: shift s = 0 -> t_f = 0,2,4 ; s = 1 -> t_f = 1,3,5
        pb = np.zeros((LT, 4), dtype=np.float64)
        for s in (0, 1):
            U_shift = np.roll(U_f, shift=-s, axis=3)
            Uc = block_4d_su3_field(U_shift, kappa=0.14, spatial_only_for_spatial_links=True)
            oc = spatial_a1pp_observables_per_t(Uc[..., :3, :, :])
            vals = np.column_stack([oc["plaq_1x1"], oc["rect_1x2"], oc["chair_6"], oc["sq_2x2"]])  # (3, 4)
            for tc in range(LT // 2):
                pb[2 * tc + s, :] = vals[tc, :]
        pb_l.append(pb)

        ch = channel_observables_per_t(U2)
        a1_l.append(ch["a1pp_sq"])
        e_l.append(np.stack([ch["epp_1_sq"], ch["epp_2_sq"]], axis=0))
    return {
        "conv": np.array(conv_l),   # (N, 6, 6)
        "ms": np.array(ms_l),       # (N, 6, 12)
        "pb": np.array(pb_l),       # (N, 6, 4)
        "a1": np.array(a1_l),       # (N, 6)
        "e": np.array(e_l),         # (N, 2, 6)
    }


def glueball_snr_pilot(a1: np.ndarray, e: np.ndarray, bin_size: int) -> dict[str, Any]:
    n = a1.shape[0]
    a1c = a1 - a1.mean()
    ec = e - e.mean(axis=(0, 2), keepdims=True)
    c_a1 = corr_matrix_series(a1c, a1c)
    c_e = 0.5 * (corr_matrix_series(ec[:, 0], ec[:, 0]) + corr_matrix_series(ec[:, 1], ec[:, 1]))
    rows = {}
    for name, cser in (("A1pp_0pp", c_a1), ("Epp_2pp", c_e)):
        per_d = []
        for d in range(DMAX + 1):
            val, err = binned_jackknife(lambda m, d=d: float(np.mean(cser[m, d])), n, bin_size)
            per_d.append({"delta": d, "C": val, "err": err, "snr": val / err if err > 0 else None})
        usable = [r["delta"] for r in per_d if r["snr"] is not None and r["snr"] >= 3.0]
        meffs = []
        for d in range(DMAX):
            if per_d[d]["C"] > 0 and per_d[d + 1]["C"] > 0:
                meffs.append(cosh_meff(per_d[d]["C"] / per_d[d + 1]["C"], d))
            else:
                meffs.append(None)
        rows[name] = {
            "per_delta": [{k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()} for r in per_d],
            "usable_deltas_snr_ge_3": usable,
            "cosh_effective_mass_a_units": [round(m, 4) if m is not None else None for m in meffs],
        }
    return rows


def decomposition_for_dictionary(
    X: np.ndarray, Y: np.ndarray, C_dict: np.ndarray, halves: list[np.ndarray], bin_size: int
) -> dict[str, Any]:
    """
    X: (N, LT, n_ops) vacuum-centred fine observables; Y: (N, LT, 4) vacuum-centred pullbacks;
    C_dict: (n_ops, R) dictionary columns. Two-fold cross-fitted projection of each target.
    """
    N = X.shape[0]
    Z = X @ C_dict  # (N, LT, R)
    P = np.zeros_like(Y)
    for fit_idx, eval_idx in ((halves[0], halves[1]), (halves[1], halves[0])):
        Zf = Z[fit_idx].reshape(-1, Z.shape[2])
        Yf = Y[fit_idx].reshape(-1, Y.shape[2])
        G = Zf.T @ Zf / Zf.shape[0]
        B = Zf.T @ Yf / Zf.shape[0]
        coef = np.linalg.lstsq(G, B, rcond=1e-10)[0]  # (R, 4)
        P[eval_idx] = Z[eval_idx] @ coef
    Q = Y - P

    out_targets: dict[str, Any] = {}
    for j, name in enumerate(HELDOUT_NAMES):
        y, p, q = Y[:, :, j], P[:, :, j], Q[:, :, j]
        Cyy = corr_matrix_series(y, y)
        Cpp = corr_matrix_series(p, p)
        Cqq = corr_matrix_series(q, q)
        Cx = corr_matrix_series(p, q) + corr_matrix_series(q, p)

        def ratio(cs, d):
            return lambda m: float(np.mean(cs[m, d]) / np.mean(cs[m, 0]))

        leak, leak_err = binned_jackknife(lambda m: float(np.mean(Cqq[m, 0]) / np.mean(Cyy[m, 0])), N, bin_size)
        per_d = []
        for d in range(1, DMAX + 1):
            ry, ry_e = binned_jackknife(ratio(Cyy, d), N, bin_size)
            rp, rp_e = binned_jackknife(ratio(Cpp, d), N, bin_size)
            dist, dist_e = binned_jackknife(lambda m, d=d: ratio(Cpp, d)(m) - ratio(Cyy, d)(m), N, bin_size)
            share_pp = float(np.mean(Cpp[:, d]) / np.mean(Cyy[:, d])) if abs(np.mean(Cyy[:, d])) > 1e-14 else None
            share_x = float(np.mean(Cx[:, d]) / np.mean(Cyy[:, d])) if abs(np.mean(Cyy[:, d])) > 1e-14 else None
            share_qq = float(np.mean(Cqq[:, d]) / np.mean(Cyy[:, d])) if abs(np.mean(Cyy[:, d])) > 1e-14 else None
            per_d.append({
                "delta": d,
                "ratio_full_y": round(ry, 5), "ratio_full_y_err": round(ry_e, 5),
                "ratio_kept_p": round(rp, 5), "ratio_kept_p_err": round(rp_e, 5),
                "distortion_p_minus_y": round(dist, 5), "distortion_err": round(dist_e, 5),
                "share_of_Cyy_from_pp": round(share_pp, 4) if share_pp is not None else None,
                "share_of_Cyy_from_cross": round(share_x, 4) if share_x is not None else None,
                "share_of_Cyy_from_qq": round(share_qq, 4) if share_qq is not None else None,
            })

        def meff_list(cs):
            vals = []
            for d in range(DMAX):
                c0, c1 = float(np.mean(cs[:, d])), float(np.mean(cs[:, d + 1]))
                vals.append(round(cosh_meff(c0 / c1, d), 4) if (c0 > 0 and c1 > 0 and cosh_meff(c0 / c1, d) is not None) else None)
            return vals

        # Monte-Carlo drift diagnostic: the per-configuration time average of a field
        # contributes a Delta-INDEPENDENT constant to C(Delta). With tau_int ~ 5-12 configs,
        # slow Markov-chain drift can masquerade as a light "mass". Measure that share and
        # recompute effective masses after removing each configuration's time average.
        def drift_share(a):
            tm = a.mean(axis=1, keepdims=True)
            return float(np.mean(tm[:, 0] ** 2) / max(1e-30, np.mean(a * a)))

        def zero_mode_removed(a):
            return a - a.mean(axis=1, keepdims=True)

        def meff_list_zm(a):
            az = zero_mode_removed(a)
            cs = corr_matrix_series(az, az)
            return meff_list(cs), [round(float(np.mean(cs[:, d]) / np.mean(cs[:, 0])), 4) for d in range(DMAX + 1)]

        meff_y_zm, ratio_y_zm = meff_list_zm(y)
        meff_p_zm, ratio_p_zm = meff_list_zm(p)
        meff_q_zm, ratio_q_zm = meff_list_zm(q)

        out_targets[name] = {
            "omitted_fraction_qq0_over_yy0": round(leak, 5),
            "omitted_fraction_err": round(leak_err, 5),
            "per_delta": per_d,
            "cosh_meff_full_y": meff_list(Cyy),
            "cosh_meff_kept_p": meff_list(Cpp),
            "cosh_meff_omitted_q": meff_list(Cqq),
            "mc_drift_share_of_C0": {"y": round(drift_share(y), 4), "p": round(drift_share(p), 4), "q": round(drift_share(q), 4)},
            "zero_mode_removed_ratios": {"y": ratio_y_zm, "p": ratio_p_zm, "q": ratio_q_zm},
            "zero_mode_removed_cosh_meff": {"y": meff_y_zm, "p": meff_p_zm, "q": meff_q_zm},
        }
    return {"targets": out_targets, "_P": P, "_Q": Q}


def paired_dictionary_difference(
    Y: np.ndarray, P_a: np.ndarray, P_b: np.ndarray, bin_size: int
) -> dict[str, Any]:
    """Paired jackknife of (|distortion_a| - |distortion_b|) and (leak_a - leak_b) per target and Delta."""
    N = Y.shape[0]
    res: dict[str, Any] = {}
    for j, name in enumerate(HELDOUT_NAMES):
        y = Y[:, :, j]
        Cyy = corr_matrix_series(y, y)
        Ca = corr_matrix_series(P_a[:, :, j], P_a[:, :, j])
        Cb = corr_matrix_series(P_b[:, :, j], P_b[:, :, j])
        Qa = y - P_a[:, :, j]
        Qb = y - P_b[:, :, j]
        Cqa = corr_matrix_series(Qa, Qa)
        Cqb = corr_matrix_series(Qb, Qb)
        leak_diff, leak_err = binned_jackknife(
            lambda m: float(np.mean(Cqa[m, 0]) / np.mean(Cyy[m, 0]) - np.mean(Cqb[m, 0]) / np.mean(Cyy[m, 0])),
            N, bin_size,
        )
        per_d = []
        for d in range(1, DMAX + 1):
            def absdist(m, Cp, d=d):
                return abs(float(np.mean(Cp[m, d]) / np.mean(Cp[m, 0]) - np.mean(Cyy[m, d]) / np.mean(Cyy[m, 0])))
            diff, err = binned_jackknife(lambda m, d=d: absdist(m, Ca, d) - absdist(m, Cb, d), N, bin_size)
            per_d.append({"delta": d, "absdist_flavor_minus_wilson": round(diff, 5), "err": round(err, 5),
                          "z": round(diff / err, 2) if err > 0 else None})
        res[name] = {
            "leak_flavor_minus_wilson": round(leak_diff, 5),
            "leak_err": round(leak_err, 5),
            "leak_z": round(leak_diff / leak_err, 2) if leak_err > 0 else None,
            "per_delta": per_d,
        }
    return res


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


def main() -> None:
    rng = np.random.default_rng(20261121)

    # ---- beta = 6.00 main ensemble (the blocking pair) ----
    configs_600, acc_600 = sample_4d_su3_wilson_ensemble(L=6, beta=6.00, n_therm=40, n_configs=96, n_skip=4, rng=rng, eps_prop=0.25)
    m600 = measure_fine_and_pullbacks(configs_600)
    N = len(configs_600)

    tau_plaq = tau_int_madras_sokal(m600["conv"][:, :, 0].mean(axis=1))
    tau_pb = max(tau_int_madras_sokal(m600["pb"][:, :, j].mean(axis=1)) for j in range(4))
    tau_a1 = tau_int_madras_sokal(m600["a1"].mean(axis=1))
    bin_600 = max(1, int(math.ceil(2.0 * max(tau_plaq, tau_pb, tau_a1))))
    bin_600 = min(bin_600, N // 8)

    Xc = m600["conv"] - m600["conv"].mean(axis=(0, 1), keepdims=True)
    Xm = m600["ms"] - m600["ms"].mean(axis=(0, 1), keepdims=True)
    Y = m600["pb"] - m600["pb"].mean(axis=(0, 1), keepdims=True)

    # Dictionary bases fixed from the multiscale Gram metric (no access to Y).
    W_wtd, _ = load_729_multiscale_weights(12)
    Gms = Xm.reshape(-1, 12).T @ Xm.reshape(-1, 12) / (N * LT)
    ev, evec = np.linalg.eigh(Gms)
    keep = ev > 1e-7 * ev.max()
    V = evec[:, keep]
    sh = np.sqrt(ev[keep])
    U_svd, _, _ = np.linalg.svd(sh[:, None] * (V.T @ W_wtd), full_matrices=False)
    C_flavor_full = V @ ((1.0 / sh)[:, None] * U_svd)

    halves = [np.arange(0, N, 2), np.arange(1, N, 2)]
    by_rank: dict[str, Any] = {}
    for R in (2, 3, 4):
        dec_w = decomposition_for_dictionary(Xc, Y, np.eye(6)[:, :R], halves, bin_600)
        dec_f = decomposition_for_dictionary(Xm, Y, C_flavor_full[:, :R], halves, bin_600)
        by_rank[f"rank_{R}"] = {
            "Conv_BareWilson": dec_w["targets"],
            "Flavor729_Multiscale": dec_f["targets"],
            "paired_Flavor_minus_Wilson": paired_dictionary_difference(Y, dec_f["_P"], dec_w["_P"], bin_600),
        }

    # Diagnose rank-3 by majority over targets
    r3 = by_rank["rank_3"]
    verdicts = {}
    for name in HELDOUT_NAMES:
        fy = r3["Flavor729_Multiscale"][name]
        my, mp, mq = fy["cosh_meff_full_y"], fy["cosh_meff_kept_p"], fy["cosh_meff_omitted_q"]
        v = "undetermined"
        if mp[0] is not None and mq[0] is not None:
            if mq[0] > mp[0]:
                v = "omitted_q_decays_FASTER_than_kept_p (sieve dropped UV content; distortion = ground-state enhancement)"
            else:
                v = "omitted_q_decays_SLOWER_than_kept_p (sieve dropped low-energy content that matters)"
        large_d_y = next((m for m in reversed(my) if m is not None), None)
        verdicts[name] = {
            "meff_y_short": my[0], "meff_y_largest_available": large_d_y,
            "meff_p_short": mp[0], "meff_q_short": mq[0],
            "kept_p_short_vs_y_large_abs_diff": round(abs(mp[0] - large_d_y), 4) if (mp[0] is not None and large_d_y is not None) else None,
            "verdict": v,
        }

    # ---- beta = 5.70 glueball pilot ensemble ----
    if os.environ.get("SKIP_PILOT_570", "") == "1":
        rank3 = by_rank["rank_3"]
        drift_view = {
            name: {
                "flavor": {
                    "mc_drift_share_of_C0": rank3["Flavor729_Multiscale"][name]["mc_drift_share_of_C0"],
                    "zero_mode_removed_cosh_meff": rank3["Flavor729_Multiscale"][name]["zero_mode_removed_cosh_meff"],
                },
                "wilson": {
                    "mc_drift_share_of_C0": rank3["Conv_BareWilson"][name]["mc_drift_share_of_C0"],
                    "zero_mode_removed_cosh_meff": rank3["Conv_BareWilson"][name]["zero_mode_removed_cosh_meff"],
                },
            }
            for name in HELDOUT_NAMES
        }
        out_drift = {
            "experiment": "Drift check rerun (beta = 6.00 only)",
            "tau_int_configs": {"plaquette": round(tau_plaq, 3), "pullback_max": round(tau_pb, 3), "A1pp_smeared": round(tau_a1, 3)},
            "rank_3_decay_verdicts_flavor_raw": verdicts,
            "rank_3_drift_and_zero_mode_removed": drift_view,
        }
        (AUDIT_DIR / "su3_blocking_correlator_drift_check_results.json").write_text(json.dumps(out_drift, indent=2, default=str), encoding="utf-8")
        np.savez_compressed(AUDIT_DIR / "su3_blocking_correlator_beta600_arrays.npz", conv=m600["conv"], ms=m600["ms"], pb=m600["pb"], a1=m600["a1"], e=m600["e"])
        print(json.dumps(out_drift, indent=2, default=str))
        return

    configs_570, acc_570 = sample_4d_su3_wilson_ensemble(L=6, beta=5.70, n_therm=40, n_configs=96, n_skip=4, rng=rng, eps_prop=0.27)
    a1_570, e_570 = [], []
    for U_f in configs_570:
        U2 = ape_smear_spatial_3d(ape_smear_spatial_3d(U_f[..., :3, :, :], 0.45), 0.45)
        ch = channel_observables_per_t(U2)
        a1_570.append(ch["a1pp_sq"])
        e_570.append(np.stack([ch["epp_1_sq"], ch["epp_2_sq"]], axis=0))
    a1_570 = np.array(a1_570)
    e_570 = np.array(e_570)
    tau_570 = tau_int_madras_sokal(a1_570.mean(axis=1))
    bin_570 = min(max(1, int(math.ceil(2.0 * tau_570))), len(configs_570) // 8)

    pilot = {
        "beta_6.00": {
            "configs": N, "sweeps_between_configs": 4, "metropolis_acc": round(acc_600, 4),
            "tau_int_configs": {"plaquette": round(tau_plaq, 3), "pullback_max": round(tau_pb, 3), "A1pp_smeared": round(tau_a1, 3)},
            "jackknife_bin_size": bin_600,
            "effective_independent_samples": round(N / (2.0 * max(tau_plaq, tau_pb, tau_a1)), 1),
            "channels": glueball_snr_pilot(m600["a1"], m600["e"], bin_600),
        },
        "beta_5.70": {
            "configs": len(configs_570), "sweeps_between_configs": 4, "metropolis_acc": round(acc_570, 4),
            "tau_int_configs": {"A1pp_smeared": round(tau_570, 3)},
            "jackknife_bin_size": bin_570,
            "effective_independent_samples": round(len(configs_570) / (2.0 * tau_570), 1),
            "channels": glueball_snr_pilot(a1_570, e_570, bin_570),
        },
    }

    out: dict[str, Any] = {
        "experiment": "Blocking correlator-distortion decomposition (6^4 -> 3^4, spatial OS-safe blocking) + glueball signal pilot",
        "qpu_minutes_spent": 0.0,
        "method_notes": [
            "Pullbacks evaluated at all 6 fine time slices via time-shifted spatial-only blocking.",
            "Two-fold cross-fitted projections (fit on even configs, evaluate on odd, and vice versa).",
            "Decomposition C_yy = C_pp + (C_pq + C_qp) + C_qq; cosh effective masses for periodic L_t = 6.",
            "Binned jackknife over configurations with bin size >= 2 tau_int; paired Flavor - Wilson differences.",
        ],
        "rank_3_decay_verdicts_flavor": verdicts,
        "decomposition_by_rank": by_rank,
        "glueball_signal_quality_pilot": pilot,
    }

    # ---- Optional advisory Decisions API read-out ----
    _load_env_local_if_needed()
    try:
        from perplexity_decisions_client import evaluate_decisions, is_perplexity_api_key_configured

        if is_perplexity_api_key_configured():
            summary_state = {
                "rank_3_decay_verdicts_flavor": verdicts,
                "rank_3_paired_Flavor_minus_Wilson": by_rank["rank_3"]["paired_Flavor_minus_Wilson"],
                "glueball_pilot_usable_deltas": {
                    b: {c: pilot[b]["channels"][c]["usable_deltas_snr_ge_3"] for c in pilot[b]["channels"]}
                    for b in pilot
                },
                "glueball_pilot_effective_samples": {b: pilot[b]["effective_independent_samples"] for b in pilot},
            }
            questions = {
                "distortion_is_ground_state_enhancement": {
                    "type": "noul",
                    "instructions": "Do these measurements support that the Flavor sieve's correlator distortion comes from dropping fast-decaying (UV) components rather than slow-decaying low-energy components?",
                    "criteria": {
                        "true": "For most targets the omitted part q has a larger short-distance effective mass than the kept part p, with jackknife errors that do not overturn the ordering.",
                        "false": "The omitted part q decays as slowly or more slowly than p for most targets, or the effective masses are undetermined/noise-dominated.",
                    },
                },
                "next_step": {
                    "type": "choice",
                    "instructions": "Which next step is best justified by these measurements?",
                    "criteria": {
                        "refine_blocking_and_dictionary": "Decomposition is informative; iterate the blocking map/dictionary on this pair.",
                        "scale_glueball_statistics": "Pilot shows usable Delta with SNR >= 3 and manageable tau_int; increase configurations.",
                        "improve_sampler_first": "Autocorrelation or SNR too poor; switch to heatbath/overrelaxation before scaling.",
                        "run_pdg_null_side_test": "Lattice track is blocked; run the cheap PDG null test as a side experiment.",
                    },
                },
                "evidence_strength": {
                    "type": "score",
                    "instructions": "Rate the strength of evidence these measurements provide about the sieve's effect on decay.",
                    "criteria": [
                        "Noise-dominated; no conclusion",
                        "Suggestive for some targets only",
                        "Consistent across targets with marginal errors",
                        "Consistent across targets with clear (>3 sigma) paired differences",
                    ],
                },
            }
            dec = evaluate_decisions(state=summary_state, questions=questions)
            out["advisory_decisions_api"] = {
                "note": "Advisory telemetry only; not evidence.",
                "request_id": dec.request_id,
                "answers": dec.answers,
            }
    except Exception as exc:  # advisory path must never break the measurement
        out["advisory_decisions_api_error"] = str(exc)

    out_path = AUDIT_DIR / "su3_blocking_correlator_decomposition_results.json"
    out_path.write_text(json.dumps(out, indent=2, default=str), encoding="utf-8")
    print(json.dumps({k: out[k] for k in ("rank_3_decay_verdicts_flavor",)}, indent=2))
    print(json.dumps({"rank_3_paired": by_rank["rank_3"]["paired_Flavor_minus_Wilson"]}, indent=2))
    print(json.dumps({"glueball_pilot": pilot}, indent=2, default=str))
    print(json.dumps({"advisory": out.get("advisory_decisions_api", out.get("advisory_decisions_api_error"))}, indent=2, default=str))


if __name__ == "__main__":
    main()
