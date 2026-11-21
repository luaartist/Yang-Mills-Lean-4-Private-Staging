#!/usr/bin/env python3
"""
Merge production shards (heatbath+OR, Ls^3 x Lt) and run:
  1. Blocking correlator decomposition (kept vs dropped) with stream-split cross-fitting,
     cosh effective masses with jackknife errors at every separation, paired Flavor - Wilson tests.
  2. Glueball GEVP (A1++ and E++, 4 operators each) with jackknife masses and m(2++)/m(0++).
"""

from __future__ import annotations

import glob
import json
import math
import os
import pathlib
import re
import sys
from typing import Any

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
AUDIT = HERE.parent
sys.path.insert(0, str(AUDIT))

import su3_blocking_correlator_decomposition_audit as D  # noqa: E402
from su3_two_slice_blocking_sieve_audit import load_729_multiscale_weights  # noqa: E402


def load_shards(shard_dir: pathlib.Path, beta: float) -> dict[str, Any]:
    files = sorted(glob.glob(str(shard_dir / f"beta{beta:.2f}_seed*.npz")))
    files = [f for f in files if not f.endswith(".tmp.npz")]
    keys = ("plaq", "conv", "ms", "pb", "a1", "e")
    parts: dict[str, list] = {k: [] for k in keys}
    stream_id: list[int] = []
    taus: dict[str, list[float]] = {"plaq": [], "pb": [], "a1": []}
    per_stream_n = []
    for sid, f in enumerate(files):
        try:
            with np.load(f, allow_pickle=False) as zf:
                z = {k: np.array(zf[k]) for k in zf.files if k in keys}
        except Exception:
            continue
        if "plaq" not in z or len(z["plaq"]) < 20:
            continue
        n = min(len(z[k]) for k in keys)
        z = {k: z[k][:n] for k in keys}
        per_stream_n.append(n)
        for k in keys:
            parts[k].append(z[k])
        stream_id += [sid] * n
        taus["plaq"].append(D.tau_int_madras_sokal(z["plaq"]))
        taus["pb"].append(max(D.tau_int_madras_sokal(z["pb"][:, :, j].mean(axis=1)) for j in range(z["pb"].shape[2])))
        taus["a1"].append(D.tau_int_madras_sokal(z["a1"][:, :, 3].mean(axis=1)))
    out = {k: np.concatenate(v, axis=0) for k, v in parts.items() if v}
    out["stream_id"] = np.array(stream_id)
    out["taus"] = {k: [round(t, 3) for t in v] for k, v in taus.items()}
    out["per_stream_n"] = per_stream_n
    out["n_files"] = len(per_stream_n)
    return out


def meff_with_err(series: np.ndarray, bin_size: int) -> list[dict[str, Any]]:
    """series: (N, DMAX+1) per-config correlator; jackknife cosh effective masses per Delta."""
    N = series.shape[0]
    res = []
    for d in range(D.DMAX):
        def f(m, d=d):
            c0, c1 = float(np.mean(series[m, d])), float(np.mean(series[m, d + 1]))
            if c0 <= 0 or c1 <= 0:
                return float("nan")
            v = D.cosh_meff(c0 / c1, d)
            return float("nan") if v is None else v
        val, err = D.binned_jackknife(f, N, bin_size)
        res.append({"delta": d, "meff": None if not np.isfinite(val) else round(val, 4),
                    "err": None if not np.isfinite(err) else round(err, 4)})
    return res


def corr_matrices(X: np.ndarray) -> np.ndarray:
    """X: (N, LT, nop) centred -> per-config symmetric correlator matrices (N, DMAX+1, nop, nop)."""
    N, LT, nop = X.shape
    C = np.zeros((N, D.DMAX + 1, nop, nop))
    for d in range(D.DMAX + 1):
        Cd = np.einsum("ntj,ntk->njk", X, np.roll(X, -d, axis=1)) / LT
        C[:, d] = 0.5 * (Cd + np.swapaxes(Cd, 1, 2))
    return C


def gevp_ground(Cmean: np.ndarray, t0: int = 0) -> list[float | None]:
    """Ground-state cosh effective mass from GEVP eigenvalues lambda(t) for t = t0+1..DMAX-1."""
    try:
        L = np.linalg.cholesky(Cmean[t0])
    except np.linalg.LinAlgError:
        return [None] * D.DMAX
    Li = np.linalg.inv(L)
    lam = []
    for t in range(D.DMAX + 1):
        M = Li @ Cmean[t] @ Li.T
        lam.append(float(np.max(np.linalg.eigvalsh(0.5 * (M + M.T)))))
    out = []
    for t in range(D.DMAX):
        if lam[t] > 0 and lam[t + 1] > 0:
            out.append(D.cosh_meff(lam[t] / lam[t + 1], t))
        else:
            out.append(None)
    return out


def glueball_gevp(a1: np.ndarray, e: np.ndarray, bin_size: int) -> dict[str, Any]:
    N = a1.shape[0]
    A = a1 - a1.mean(axis=(0, 1), keepdims=True)
    E = e - e.mean(axis=(0, 2), keepdims=True)
    CA = corr_matrices(A)
    CE = 0.5 * (corr_matrices(E[:, 0]) + corr_matrices(E[:, 1]))
    out: dict[str, Any] = {}
    for name, C in (("A1pp_0pp", CA), ("Epp_2pp", CE)):
        rows = []
        for t in range(D.DMAX):
            def f(m, t=t):
                v = gevp_ground(C[m].mean(axis=0))[t]
                return float("nan") if v is None else v
            val, err = D.binned_jackknife(f, N, bin_size)
            rows.append({"t": t, "meff": None if not np.isfinite(val) else round(val, 4),
                         "err": None if not np.isfinite(err) else round(err, 4)})
        snr = []
        best = C[:, :, 3, 3]
        for d in range(D.DMAX + 1):
            v, er = D.binned_jackknife(lambda m, d=d: float(np.mean(best[m, d])), N, bin_size)
            snr.append(round(v / er, 2) if er > 0 else None)
        out[name] = {"gevp_ground_meff": rows, "snr_ape2_2x2_by_delta": snr}
    ratios = []
    for t in range(D.DMAX):
        def fr(m, t=t):
            m0 = gevp_ground(CA[m].mean(axis=0))[t]
            m2 = gevp_ground(CE[m].mean(axis=0))[t]
            return float("nan") if (m0 is None or m2 is None or m0 <= 0) else m2 / m0
        val, err = D.binned_jackknife(fr, N, bin_size)
        ratios.append({"t": t, "ratio_m2pp_over_m0pp": None if not np.isfinite(val) else round(val, 4),
                       "err": None if not np.isfinite(err) else round(err, 4)})
    out["ratio_by_t"] = ratios
    out["published_continuum_ratio"] = 1.387
    return out


def analyze_beta(shard_dir: pathlib.Path, beta: float, lt: int) -> dict[str, Any]:
    D.LT = lt
    D.DMAX = lt // 2
    S = load_shards(shard_dir, beta)
    if "pb" not in S:
        return {"beta": beta, "error": "no shards"}
    N = S["pb"].shape[0]
    tau_max = max(max(v) for v in S["taus"].values() if v)
    bin_size = max(1, min(int(math.ceil(2.0 * tau_max)), N // 10))

    Xc = S["conv"] - S["conv"].mean(axis=(0, 1), keepdims=True)
    Xm = S["ms"] - S["ms"].mean(axis=(0, 1), keepdims=True)
    Y = S["pb"] - S["pb"].mean(axis=(0, 1), keepdims=True)

    W_wtd, _ = load_729_multiscale_weights(12)
    Gms = Xm.reshape(-1, 12).T @ Xm.reshape(-1, 12) / (N * lt)
    ev, evec = np.linalg.eigh(Gms)
    keep = ev > 1e-7 * ev.max()
    V = evec[:, keep]
    sh = np.sqrt(ev[keep])
    U_svd, _, _ = np.linalg.svd(sh[:, None] * (V.T @ W_wtd), full_matrices=False)
    C_flavor = V @ ((1.0 / sh)[:, None] * U_svd)

    sids = np.unique(S["stream_id"])
    if len(sids) >= 2:
        half_a = np.isin(S["stream_id"], sids[0::2])
        halves = [np.where(half_a)[0], np.where(~half_a)[0]]
    else:
        halves = [np.arange(0, N, 2), np.arange(1, N, 2)]

    by_rank: dict[str, Any] = {}
    meff_detail: dict[str, Any] = {}
    for R in (2, 3, 4):
        dw = D.decomposition_for_dictionary(Xc, Y, np.eye(6)[:, :R], halves, bin_size)
        df = D.decomposition_for_dictionary(Xm, Y, C_flavor[:, :R], halves, bin_size)
        by_rank[f"rank_{R}"] = {
            "Conv_BareWilson": dw["targets"],
            "Flavor729_Multiscale": df["targets"],
            "paired_Flavor_minus_Wilson": D.paired_dictionary_difference(Y, df["_P"], dw["_P"], bin_size),
        }
        if R == 3:
            for j, name in enumerate(D.HELDOUT_NAMES):
                y = Y[:, :, j]
                pf, qf = df["_P"][:, :, j], y - df["_P"][:, :, j]
                pw, qw = dw["_P"][:, :, j], y - dw["_P"][:, :, j]
                meff_detail[name] = {
                    "full_y": meff_with_err(D.corr_matrix_series(y, y), bin_size),
                    "flavor_kept_p": meff_with_err(D.corr_matrix_series(pf, pf), bin_size),
                    "flavor_dropped_q": meff_with_err(D.corr_matrix_series(qf, qf), bin_size),
                    "wilson_kept_p": meff_with_err(D.corr_matrix_series(pw, pw), bin_size),
                    "wilson_dropped_q": meff_with_err(D.corr_matrix_series(qw, qw), bin_size),
                }

    return {
        "beta": beta,
        "lattice": f"6^3 x {lt}",
        "configs": N,
        "streams": S["n_files"],
        "per_stream_configs": S["per_stream_n"],
        "tau_int_per_stream": S["taus"],
        "jackknife_bin_size": bin_size,
        "effective_independent_samples": round(N / (2.0 * tau_max), 1),
        "mean_plaquette": round(float(np.mean(S["plaq"])), 6),
        "rank3_effective_masses_with_errors": meff_detail,
        "decomposition_by_rank": by_rank,
        "glueball_gevp": glueball_gevp(S["a1"], S["e"], bin_size),
    }


def main() -> None:
    shard_dir = pathlib.Path(os.environ.get("SHARD_DIR", str(AUDIT / "production_shards")))
    lt = int(os.environ.get("LT", "12"))
    betas = [float(b) for b in os.environ.get("BETAS", "5.70,6.00").split(",")]
    res = {"experiment": "Heatbath+OR production: blocking decomposition + glueball GEVP", "qpu_minutes_spent": 0.0,
           "results": {f"beta_{b:.2f}": analyze_beta(shard_dir, b, lt) for b in betas}}
    out = AUDIT / "su3_production_analysis_results.json"
    out.write_text(json.dumps(res, indent=2, default=str), encoding="utf-8")
    for k, v in res["results"].items():
        if "error" in v:
            print(k, v["error"])
            continue
        print(json.dumps({k: {kk: v[kk] for kk in ("configs", "streams", "tau_int_per_stream", "effective_independent_samples", "mean_plaquette")}}, indent=1))
        print(json.dumps({k + "_rank3_meff": v["rank3_effective_masses_with_errors"]}, indent=1))
        print(json.dumps({k + "_rank3_paired": v["decomposition_by_rank"]["rank_3"]["paired_Flavor_minus_Wilson"]}, indent=1))
        print(json.dumps({k + "_glueball": v["glueball_gevp"]}, indent=1))


if __name__ == "__main__":
    main()
