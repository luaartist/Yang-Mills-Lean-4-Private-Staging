#!/usr/bin/env python3
"""
Supervise independent 3-slice 12^3 x 12 -> 6^3 x 12 -> 3^3 x 12 Heatbath+OR streams
across local Python processes and Docker containers (`su3-hbor-3slice:1`), with
automatic checkpoint resume on crash and pre-registered analyzer SHA-256 logging.
"""

from __future__ import annotations

import argparse
import hashlib
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
AUDIT = HERE.parent


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--python", default=sys.executable)
    ap.add_argument("--shard-dir", default=str(AUDIT / "three_slice_shards"))
    ap.add_argument("--n-configs", type=int, default=120)
    ap.add_argument("--n-therm", type=int, default=60)
    ap.add_argument("--local-per-beta", type=int, default=4)
    ap.add_argument("--docker-per-beta", type=int, default=2)
    ap.add_argument("--docker-image", default="su3-hbor-3slice:1")
    ap.add_argument("--betas", default="5.85,6.00")
    ap.add_argument("--max-restarts", type=int, default=3)
    args = ap.parse_args()

    shard_dir = pathlib.Path(args.shard_dir)
    shard_dir.mkdir(parents=True, exist_ok=True)
    log_dir = shard_dir / "logs"
    log_dir.mkdir(exist_ok=True)

    analyzer_path = HERE / "su3_three_slice_analyze.py"
    if analyzer_path.exists():
        sha = hashlib.sha256(analyzer_path.read_bytes()).hexdigest()
        (shard_dir / "preregistered_analyzer_sha256.txt").write_text(
            f"{sha}  su3_three_slice_analyze.py\n", encoding="utf-8"
        )
        print(f"[preregistered] su3_three_slice_analyze.py sha256={sha}", flush=True)

    jobs = []
    for bi, beta in enumerate(float(b) for b in args.betas.split(",")):
        base_seed = 3000 + 1000 * bi
        for k in range(args.local_per_beta + args.docker_per_beta):
            seed = base_seed + k + 1
            name = f"3slice_beta{beta:.2f}_seed{seed}"
            common = [
                "--beta", f"{beta}",
                "--ls", "12",
                "--lt", "12",
                "--seed", f"{seed}",
                "--n-configs", f"{args.n_configs}",
                "--n-therm", f"{args.n_therm}",
            ]
            if k < args.local_per_beta:
                cmd = [
                    args.python,
                    str(HERE / "su3_three_slice_stream.py"),
                    *common,
                    "--out", str(shard_dir / f"{name}.npz"),
                ]
                kind = "local"
            else:
                cmd = [
                    "docker", "run", "--rm",
                    "--name", f"su3_{name.replace('.', 'p')}",
                    "--cpus", "1",
                    "-v", f"{shard_dir}:/out",
                    args.docker_image,
                    *common,
                    "--out", f"/out/{name}.npz",
                ]
                kind = "docker"
            jobs.append({"name": name, "cmd": cmd, "kind": kind, "restarts": 0, "proc": None, "status": "pending"})

    def start(job):
        log = open(log_dir / f"{job['name']}.log", "a", encoding="utf-8")
        job["proc"] = subprocess.Popen(job["cmd"], stdout=log, stderr=subprocess.STDOUT)
        job["status"] = "running"
        print(f"[start] {job['kind']:6s} {job['name']} (restart {job['restarts']})", flush=True)

    for j in jobs:
        start(j)

    t0 = time.time()
    last_report = 0.0
    while any(j["status"] == "running" for j in jobs):
        time.sleep(20)
        for j in jobs:
            if j["status"] != "running":
                continue
            rc = j["proc"].poll()
            if rc is None:
                continue
            if rc == 0:
                j["status"] = "done"
                print(f"[done]  {j['name']} after {time.time() - t0:.0f}s", flush=True)
            elif j["restarts"] < args.max_restarts:
                j["restarts"] += 1
                print(f"[crash] {j['name']} rc={rc}; restarting from checkpoint", flush=True)
                start(j)
            else:
                j["status"] = "failed"
                print(f"[FAILED] {j['name']} rc={rc}", flush=True)
        if time.time() - last_report > 300:
            last_report = time.time()
            counts = {}
            for f in shard_dir.glob("*.npz"):
                if f.name.endswith(".tmp.npz"):
                    continue
                try:
                    import numpy as np
                    with np.load(f, allow_pickle=False) as z:
                        counts[f.stem] = int(len(z["plaq"])) if "plaq" in z.files else 0
                except Exception:
                    counts[f.stem] = -1
            print(f"[status t={time.time() - t0:.0f}s] " + ", ".join(f"{k}:{v}" for k, v in sorted(counts.items())), flush=True)

    failed = [j["name"] for j in jobs if j["status"] == "failed"]
    print(f"[supervisor] finished in {time.time() - t0:.0f}s; failed={failed}", flush=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
