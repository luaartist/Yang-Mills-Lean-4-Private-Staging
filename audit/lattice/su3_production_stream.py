#!/usr/bin/env python3
"""
One independent production stream: SU(3) Wilson ensemble on Ls^3 x Lt via
heatbath + overrelaxation, with per-configuration measurements for the
blocking correlator decomposition and the glueball channels.

Saved per configuration (all at every fine time slice t = 0..Lt-1):
  plaq        : average plaquette (Monte Carlo history)
  conv[t, 6]  : bare spatial A1++ loops (1x1, 1x2, 2x2, chair6, 1x3, twist8)
  ms[t, 12]   : 4 loops x 3 spatial APE levels (multiscale pool for the 729 dictionary)
  pb[t, 4]    : coarse loops on the 2:1 spatially blocked lattice (held-out pullback targets)
  a1[t, 4]    : A1++ (0++) channel ops: plaquette and 2x2 at APE levels 1 and 2
  e[2, t, 4]  : E++ (2++) doublet components for the same four ops

Checkpoints atomically every --checkpoint-every configurations, so a crash keeps
the completed work. Restarting with the same --out resumes from the checkpoint.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys
import time

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from su3_hb_or import (  # noqa: E402
    average_plaquette,
    cold_start,
    compound_sweep,
    parity_masks,
    spatial_block_keep_time,
)
from su3_two_slice_blocking_sieve_audit import ape_smear_spatial_3d, spatial_a1pp_observables_per_t  # noqa: E402
from su3_post_sieve_pdg_and_glueball_forensics import channel_observables_per_t  # noqa: E402

CONV_KEYS = ("plaq_1x1", "rect_1x2", "sq_2x2", "chair_6", "rect_1x3", "twist_3d_8")
MS_KEYS = ("plaq_1x1", "rect_1x2", "sq_2x2", "chair_6")


def measure(U: np.ndarray) -> dict[str, np.ndarray]:
    U0 = U[..., :3, :, :]
    U1 = ape_smear_spatial_3d(U0, alpha_ape=0.45)
    U2 = ape_smear_spatial_3d(U1, alpha_ape=0.45)
    o0 = spatial_a1pp_observables_per_t(U0)
    o1 = spatial_a1pp_observables_per_t(U1)
    o2 = spatial_a1pp_observables_per_t(U2)
    conv = np.column_stack([o0[k] for k in CONV_KEYS])
    ms = np.column_stack([o[k] for o in (o0, o1, o2) for k in MS_KEYS])
    Uc = spatial_block_keep_time(U, kappa=0.14)
    oc = spatial_a1pp_observables_per_t(Uc)
    pb = np.column_stack([oc["plaq_1x1"], oc["rect_1x2"], oc["chair_6"], oc["sq_2x2"]])
    c1 = channel_observables_per_t(U1)
    c2 = channel_observables_per_t(U2)
    a1 = np.column_stack([c1["a1pp_plaq"], c1["a1pp_sq"], c2["a1pp_plaq"], c2["a1pp_sq"]])
    e = np.stack([
        np.column_stack([c1["epp_1_plaq"], c1["epp_1_sq"], c2["epp_1_plaq"], c2["epp_1_sq"]]),
        np.column_stack([c1["epp_2_plaq"], c1["epp_2_sq"], c2["epp_2_plaq"], c2["epp_2_sq"]]),
    ], axis=0)
    return {"conv": conv, "ms": ms, "pb": pb, "a1": a1, "e": e}


def save_atomic(path: pathlib.Path, U: np.ndarray, rng_state: dict, store: dict, meta: dict) -> None:
    tmp = path.with_suffix(".tmp.npz")
    arrays = {k: np.array(v) for k, v in store.items()}
    np.savez_compressed(tmp, U=U, rng_state=np.array(json.dumps(rng_state)), meta=np.array(json.dumps(meta)), **arrays)
    # Windows: a reader holding the target open makes os.replace fail transiently; retry.
    for attempt in range(60):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            time.sleep(0.5)
    raise PermissionError(f"could not replace {path} after retries")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, required=True)
    ap.add_argument("--ls", type=int, default=6)
    ap.add_argument("--lt", type=int, default=12)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--n-therm", type=int, default=150)
    ap.add_argument("--n-configs", type=int, default=400)
    ap.add_argument("--sweeps-between", type=int, default=2)
    ap.add_argument("--n-or", type=int, default=4)
    ap.add_argument("--checkpoint-every", type=int, default=10)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    out = pathlib.Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(args.seed)
    keys = ("plaq", "conv", "ms", "pb", "a1", "e")
    store: dict[str, list] = {k: [] for k in keys}
    meta = vars(args).copy()
    meta["therm_done"] = False

    if out.exists():
        with np.load(out, allow_pickle=False) as z:
            U = np.array(z["U"])
            rng.bit_generator.state = json.loads(str(z["rng_state"]))
            meta = json.loads(str(z["meta"]))
            for k in keys:
                if k in z.files:
                    store[k] = list(np.array(z[k]))
        print(f"[resume] {out.name}: {len(store['plaq'])} configs done", flush=True)
    else:
        U = cold_start(args.ls, args.lt)

    masks = parity_masks(U)
    t0 = time.time()
    if not meta.get("therm_done"):
        for s in range(args.n_therm):
            compound_sweep(U, args.beta, rng, n_or=args.n_or, masks=masks)
            if (s + 1) % 25 == 0:
                print(f"[therm] beta={args.beta} seed={args.seed} sweep {s + 1}/{args.n_therm} plaq={average_plaquette(U):.5f} t={time.time() - t0:.0f}s", flush=True)
        meta["therm_done"] = True
        save_atomic(out, U, rng.bit_generator.state, store, meta)

    while len(store["plaq"]) < args.n_configs:
        for _ in range(args.sweeps_between):
            compound_sweep(U, args.beta, rng, n_or=args.n_or, masks=masks)
        store["plaq"].append(average_plaquette(U))
        for k, v in measure(U).items():
            store[k].append(v)
        n = len(store["plaq"])
        if n % args.checkpoint_every == 0 or n == args.n_configs:
            meta["configs_done"] = n
            meta["elapsed_s_this_session"] = round(time.time() - t0, 1)
            save_atomic(out, U, rng.bit_generator.state, store, meta)
            print(f"[prod] beta={args.beta} seed={args.seed} {n}/{args.n_configs} plaq={store['plaq'][-1]:.5f} t={time.time() - t0:.0f}s", flush=True)

    print(f"[done] {out.name} configs={len(store['plaq'])} elapsed={time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
