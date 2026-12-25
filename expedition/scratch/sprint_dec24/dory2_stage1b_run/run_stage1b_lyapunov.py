#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run exact Stage-1A k=1..8 Lyapunov & clamped_k4 extrapolation probe on Stage-1B."""
from __future__ import annotations

import argparse
from pathlib import Path
import signal
import sys

HERE = Path(__file__).resolve().parent
LYAP_DIR = HERE.parent / "dory2_lyap_su2_probe"
if str(LYAP_DIR) not in sys.path:
    sys.path.insert(0, str(LYAP_DIR))

import dory2_lyapunov_k1_to_k8 as lyap


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt-dir", type=Path, default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b")
    ap.add_argument("--out", type=Path, default=HERE / "STAGE1B_LYAP_K1_K8.json")
    ap.add_argument("--quick", action="store_true", help="Use one perplexity window per corpus with a 175-second limit")
    args = ap.parse_args()

    lyap.STAGE1_CKPT_DIR = args.ckpt_dir
    if args.quick:
        signal.alarm(175)
    lyap.run_live_gpu(args.out, windows_per_corpus=1 if args.quick else None)
    signal.alarm(0)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
