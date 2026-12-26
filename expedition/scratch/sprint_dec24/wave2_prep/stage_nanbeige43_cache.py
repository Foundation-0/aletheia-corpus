#!/usr/bin/env python3
"""Pre-stage pinned Nanbeige/Nanbeige4.3-3B files into ~/.cache/huggingface/hub (CPU-only)."""
from pathlib import Path
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_nanbeige43_rtx3080 as harness

args = SimpleNamespace(download=True, snapshot=None)
snap = harness.stage_snapshot(args, harness.CACHE_ROOT / "hub" / "models--Nanbeige--Nanbeige4.3-3B" / "snapshots" / harness.REVISION)
print(f"STAGED_OK snapshot={snap}")
