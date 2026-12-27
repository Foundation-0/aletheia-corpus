"""Separate guarded process, after CUDA worker teardown."""

import os, sys, subprocess, json
from pathlib import Path

if os.getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
    raise RuntimeError("guard missing")
used = int(
    subprocess.check_output(
        ["nvidia-smi", "-i", "0", "--query-gpu=memory.used", "--format=csv,noheader,nounits"], timeout=10
    )
)
with Path(sys.argv[1] + ".post.json").open("x") as f:
    print(json.dumps(dict(POST_EXIT_VRAM_MIB=used, guard_rc=0)), file=f)
print("POST_EXIT_VRAM_MIB", used, flush=True)
if used >= 50:
    raise RuntimeError("VRAM retained")
