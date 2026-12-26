#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run exact Stage-1A long-context 1K-8K NIAH + AR flip + reasoning/code suite on Stage-1B."""
from __future__ import annotations

import argparse
import gc
import json
from pathlib import Path
import signal
import sys
import time

import torch
from transformers import AutoTokenizer

HERE = Path(__file__).resolve().parent
E2E_DIR = HERE.parent / "dory2_e2e_crystalspec"
STAGE1A_DIR = HERE.parent / "dory2_stage1a"
for _p in (str(E2E_DIR), str(STAGE1A_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import dory2_longctx_diag as lc
from dory2_crystalspec_engine import Dory2CrystalSpecEngine
from dory2_mixed_backend import ENERGY_DISCLAIMER, NvmlMonitor, require


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt-dir", type=Path, default=Path.home() / "hf-releases" / "dory2-4b-crystalspec-stage1b")
    ap.add_argument("--out", type=Path, default=HERE / "STAGE1B_LONGCTX_DIAG.json")
    ap.add_argument("--quick", action="store_true", help="Use a bounded two-arm continuation and retrieval probe")
    ap.add_argument("--ar-steps", type=int, default=None)
    args = ap.parse_args()
    if args.ar_steps is not None and args.ar_steps < 1:
        ap.error("--ar-steps must be positive")

    require(torch.cuda.is_available(), "CUDA required")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _t = torch.empty((1,), device=dev)
    del _t
    torch.cuda.reset_peak_memory_stats(dev)

    nvml = NvmlMonitor(0)
    e0, t0 = nvml.total_energy_j(), time.perf_counter()
    tok = AutoTokenizer.from_pretrained(str(args.ckpt_dir), local_files_only=True, trust_remote_code=True)
    corpora = json.loads((STAGE1A_DIR / "cal_eval_corpora.json").read_text(encoding="utf-8"))
    engine = Dory2CrystalSpecEngine(args.ckpt_dir, dev, dtype=torch.bfloat16)

    if args.quick:
        signal.alarm(175)
        res_4a = lc.run_longctx_ppl_and_ar_drift(
            engine, tok, corpora, lengths=(8192,), ar_steps=args.ar_steps or 128,
            compare_gauge=False, wt2_only=True,
        )
        res_4b = lc.run_niah_diagnostic(engine, tok, corpora, lengths=(1024, 8192), depths=(0.5,), quick=True)
        res_4c = None
    else:
        res_4a = lc.run_longctx_ppl_and_ar_drift(engine, tok, corpora, ar_steps=args.ar_steps or 64)
        res_4b = lc.run_niah_diagnostic(engine, tok, corpora)
        res_4c = lc.run_reasoning_and_code_diagnostic(engine, tok)

    peak_alloc = float(torch.cuda.max_memory_allocated(dev)) / (1024.0**2)
    engine.close()
    del engine
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize(dev)
    end_alloc = int(torch.cuda.memory_allocated(dev))
    end_smi = nvml.used_vram_mib()
    e1 = nvml.total_energy_j()
    wall = time.perf_counter() - t0
    nvml.close()
    require(end_alloc == 0, f"GPU leak on teardown: {end_alloc} B")
    signal.alarm(0)

    out = {
        "schema": "dory2.stage1b.longctx_diag.v1",
        "checkpoint": "$HOME/hf-releases/dory2-4b-crystalspec-stage1b",
        "gpu_name": torch.cuda.get_device_name(dev),
        "peak_allocated_mib": round(peak_alloc, 2),
        "end_allocated_bytes": end_alloc,
        "end_nvidia_smi_mib": round(end_smi, 1) if end_smi is not None else None,
        "wall_seconds": round(wall, 2),
        "energy_wh_run": round((e1 - e0) / 3600.0, 5) if (e0 is not None and e1 is not None) else None,
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "diag_4a_longctx_ppl_and_ar": res_4a,
        "diag_4b_niah": res_4b,
        "diag_4c_reasoning_code": res_4c,
    }
    args.out.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[Stage-1B LongCtx] DONE wall={wall:.1f}s peak={peak_alloc:.1f} MiB end_alloc={end_alloc} B smi={end_smi} MiB",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
