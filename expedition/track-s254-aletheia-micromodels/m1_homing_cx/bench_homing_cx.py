#!/usr/bin/env python3
"""M1-v2 aletheia-homing-cx pure-stdlib latency benchmark (Track S254 / EXP-Q122).

ZERO third-party deps: runs under `python3 -I -S -B`. Loads the INT8 checkpoint
(plus the SHA-pinned C11 kernel via ctypes when present, else the bit-identical
pure-Python forward) and times homing_infer.forward over real test trajectories
in two operational modes: full 20-step (k=20, whole trajectory at once) and
single-step streaming (k=1, one incremental bin). Reports p50/p95/p99 ms for each
as strict JSON. KG-3 gate: p95 < 2.0 ms and p99 <= 2.0 ms. Zero bare asserts, zero
raw home paths emitted. Advisory only.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from homing_core import T_BINS, check  # noqa: E402
import homing_infer as hi  # noqa: E402


def percentiles(lat: list) -> dict:
    s = sorted(lat)
    n = len(s)
    return {"p50_ms": s[n // 2], "p95_ms": s[int(n * 0.95)],
            "p99_ms": s[int(n * 0.99)], "n": n}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="aletheia-homing-cx pure-stdlib latency benchmark")
    ap.add_argument("--features", required=True, help="JSON list of raw 20x19 test trajectories")
    ap.add_argument("--model-dir", default=None)
    ap.add_argument("--n", type=int, default=200)
    ap.add_argument("--repeats", type=int, default=5)
    args = ap.parse_args(argv)
    check(args.n >= 1 and args.repeats >= 1, "n/repeats must be >= 1")
    model, sha = hi.load_model(args.model_dir)
    traj = json.loads(hi.safe_read_bytes(args.features, cap=64_000_000).decode("utf-8"))
    check(isinstance(traj, list) and len(traj) >= args.n, "need >= n trajectories")
    traj = traj[:args.n]
    full, single = [], []
    for _ in range(args.repeats):
        for feats in traj:
            t0 = time.perf_counter()
            hi.forward(model, feats, T_BINS)
            full.append((time.perf_counter() - t0) * 1000.0)
            t0 = time.perf_counter()
            hi.forward(model, feats, 1)
            single.append((time.perf_counter() - t0) * 1000.0)
    out = {"arch": model["arch"], "kernel": model.get("_kernel") is not None,
           "n": args.n, "repeats": args.repeats, "model_sha256": sha,
           "full_20step": percentiles(full), "single_step": percentiles(single)}
    print(json.dumps(out, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
