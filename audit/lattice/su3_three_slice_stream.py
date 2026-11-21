#!/usr/bin/env python3
"""
Three-Slice Spatial Blocking Stream (12^3 x 12 -> 6^3 x 12 -> 3^3 x 12)
=======================================================================
Reflection-positivity-safe spatial-only blocking across THREE resolutions while
preserving all Lt = 12 Euclidean time slices (identical physical time unit a(beta)
across all three spatial grids):

  Slice 0 (Fine,   12^3 x 12, spacing a):
    - conv0[t, 6]  : bare spatial A1++ loops (1x1, 1x2, 2x2, chair_6, 1x3, twist_3d_8)
    - ms0[t, 12]   : 3 spatial APE levels x 4 loops (1x1, 1x2, 2x2, chair_6)
    - a1[t, 4]     : A1++ (0++) glueball ops (APE levels 1 & 2, plaq & 2x2)
    - e[2, t, 4]   : E++ (2++) tensor doublet ops (APE levels 1 & 2, plaq & 2x2)

  Slice 1 (Middle,  6^3 x 12, blocked spacing 2a, U1 = B_{12->6}(U0)):
    - conv1[t, 6]  : bare spatial A1++ loops on 6^3 x 12
    - ms1[t, 12]   : 3 spatial APE levels x 4 loops on 6^3 x 12
    - pb1[t, 4]    : 1-step blocked observables on 6^3 x 12 (plaq_1x1, rect_1x2, chair_6, sq_2x2)

  Slice 2 (Coarse,  3^3 x 12, 2-step blocked spacing 4a, U2 = B_{6->3}(B_{12->6}(U0))):
    - pb2[t, 4]    : Exact untruncated 2-step reference pullbacks (plaq_1x1, rect_1x2, chair_6, sq_2x2)
                     pulled back through BOTH blocking maps without truncating Slice 1.

Supports atomic checkpointing & automatic crash recovery.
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
PB_KEYS = ("plaq_1x1", "rect_1x2", "chair_6", "sq_2x2")


def measure_three_slices(U0: np.ndarray) -> dict[str, np.ndarray]:
    # Slice 0: 12^3 x 12 fine grid
    U0_s = U0[..., :3, :, :]
    U0_1 = ape_smear_spatial_3d(U0_s, alpha_ape=0.45)
    U0_2 = ape_smear_spatial_3d(U0_1, alpha_ape=0.45)
    o0_0 = spatial_a1pp_observables_per_t(U0_s)
    o0_1 = spatial_a1pp_observables_per_t(U0_1)
    o0_2 = spatial_a1pp_observables_per_t(U0_2)
    conv0 = np.column_stack([o0_0[k] for k in CONV_KEYS])
    ms0 = np.column_stack([o[k] for o in (o0_0, o0_1, o0_2) for k in MS_KEYS])

    c1 = channel_observables_per_t(U0_1)
    c2 = channel_observables_per_t(U0_2)
    a1 = np.column_stack([c1["a1pp_plaq"], c1["a1pp_sq"], c2["a1pp_plaq"], c2["a1pp_sq"]])
    e = np.stack([
        np.column_stack([c1["epp_1_plaq"], c1["epp_1_sq"], c2["epp_1_plaq"], c2["epp_1_sq"]]),
        np.column_stack([c1["epp_2_plaq"], c1["epp_2_sq"], c2["epp_2_plaq"], c2["epp_2_sq"]]),
    ], axis=0)

    # Slice 1: 6^3 x 12 middle grid via exact spatial blocking B_{12->6}
    U1_s = spatial_block_keep_time(U0, kappa=0.14)
    U1_1 = ape_smear_spatial_3d(U1_s, alpha_ape=0.45)
    U1_2 = ape_smear_spatial_3d(U1_1, alpha_ape=0.45)
    o1_0 = spatial_a1pp_observables_per_t(U1_s)
    o1_1 = spatial_a1pp_observables_per_t(U1_1)
    o1_2 = spatial_a1pp_observables_per_t(U1_2)
    conv1 = np.column_stack([o1_0[k] for k in CONV_KEYS])
    ms1 = np.column_stack([o[k] for o in (o1_0, o1_1, o1_2) for k in MS_KEYS])
    pb1 = np.column_stack([o1_0[k] for k in PB_KEYS])

    # Slice 2: 3^3 x 12 coarse grid via exact untruncated second blocking B_{6->3}(U1_s)
    U2_s = spatial_block_keep_time(U1_s, kappa=0.14)
    o2_0 = spatial_a1pp_observables_per_t(U2_s)
    pb2 = np.column_stack([o2_0[k] for k in PB_KEYS])

    # Temporal Polyakov loop magnitude |< (1/3) Tr prod_{t=0}^{Lt-1} U_3(x, t) >_x| (center-symmetry / T < T_c check)
    P_line = U0[..., 0, 3, :, :].copy()
    for t_idx in range(1, U0.shape[3]):
        P_line = P_line @ U0[..., t_idx, 3, :, :]
    poly_abs = float(np.abs(np.mean(np.trace(P_line, axis1=-2, axis2=-1) / 3.0)))

    return {
        "poly_abs": np.array(poly_abs, dtype=np.float64),
        "conv0": conv0,
        "ms0": ms0,
        "conv1": conv1,
        "ms1": ms1,
        "pb1": pb1,
        "pb2": pb2,
        "a1": a1,
        "e": e,
    }


def save_atomic(path: pathlib.Path, U: np.ndarray, rng_state: dict, store: dict, meta: dict) -> None:
    tmp = path.with_suffix(".tmp.npz")
    arrays = {k: np.array(v) for k, v in store.items()}
    np.savez_compressed(tmp, U=U, rng_state=np.array(json.dumps(rng_state)), meta=np.array(json.dumps(meta)), **arrays)
    for _ in range(60):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            time.sleep(0.5)
    raise PermissionError(f"could not replace {path} after retries")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--beta", type=float, required=True)
    ap.add_argument("--ls", type=int, default=12)
    ap.add_argument("--lt", type=int, default=12)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--n-therm", type=int, default=80)
    ap.add_argument("--n-configs", type=int, default=120)
    ap.add_argument("--sweeps-between", type=int, default=2)
    ap.add_argument("--n-or", type=int, default=4)
    ap.add_argument("--checkpoint-every", type=int, default=10)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    if args.ls % 4 != 0:
        raise ValueError(f"ls={args.ls} must be divisible by 4 for 2-step spatial blocking")

    out = pathlib.Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(args.seed)
    keys = ("plaq", "poly_abs", "conv0", "ms0", "conv1", "ms1", "pb1", "pb2", "a1", "e")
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
            if (s + 1) % 20 == 0 or (s + 1) == args.n_therm:
                print(
                    f"[therm] 12^3x12 beta={args.beta} seed={args.seed} sweep {s + 1}/{args.n_therm} "
                    f"plaq={average_plaquette(U):.5f} t={time.time() - t0:.0f}s",
                    flush=True,
                )
        meta["therm_done"] = True
        save_atomic(out, U, rng.bit_generator.state, store, meta)

    while len(store["plaq"]) < args.n_configs:
        for _ in range(args.sweeps_between):
            compound_sweep(U, args.beta, rng, n_or=args.n_or, masks=masks)
        store["plaq"].append(average_plaquette(U))
        for k, v in measure_three_slices(U).items():
            store[k].append(v)
        n = len(store["plaq"])
        if n % args.checkpoint_every == 0 or n == args.n_configs:
            meta["configs_done"] = n
            meta["elapsed_s_this_session"] = round(time.time() - t0, 1)
            save_atomic(out, U, rng.bit_generator.state, store, meta)
            print(
                f"[prod] 12^3x12 beta={args.beta} seed={args.seed} {n}/{args.n_configs} "
                f"plaq={store['plaq'][-1]:.5f} t={time.time() - t0:.0f}s",
                flush=True,
            )

    print(f"[done] {out.name} configs={len(store['plaq'])} elapsed={time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
