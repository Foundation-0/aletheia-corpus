"""Training in a fresh namespace. Only code, no ImageNet models, is imported."""

import json
import os
import sys
import time
import numpy as np
import torch
from datasets import sha, HERE, PINS

START = time.monotonic()
for _file, _h in PINS["author"].items():
    assert sha(HERE / "author" / _file) == _h
sys.path.insert(0, str(HERE / "author"))
torch.set_num_threads(1)
torch.manual_seed(0)
torch.set_grad_enabled(False)
torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
K = sys.argv[1]
assert K in {"fashion", "omni", "camvid", "nyu"}
OUT = HERE / K
OUT.mkdir(exist_ok=True)


def log(*data):
    print(round(time.monotonic() - START, 2), *data, flush=True)


def save(name, **data):
    with (OUT / name).open("xb") as f:
        np.savez(f, **data)
    log(name, "saved")


def record(stage, files=(), **data):
    doc = dict(
        plans={k: sha(HERE / k) for k in ("plan.md", "cnn-plan.md", "sources.json")},
        files={str(n): sha(OUT / n) for n in files},
        seconds=time.monotonic() - START,
        gpu_peak_bytes=torch.cuda.max_memory_allocated(),
        pid=os.getpid(),
        **data,
    )
    with (OUT / (stage + ".json")).open("x") as f:
        json.dump(doc, f, indent=2, allow_nan=False)
