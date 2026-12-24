import os, sys, time, math, json, hashlib, random, itertools, statistics
import numpy as np
import torch as t
from torch import nn
from torch.nn import functional as F
cpu = os.environ.get("CUDA_VISIBLE_DEVICES") == ""
D = "cpu" if cpu else "cuda"
SEEDS = (17,29,43)
def emit(kind, **row):
    print("S3 "+json.dumps(dict(kind=kind,**row),separators=(',',':'),allow_nan=False),flush=True)
def sync():
    if not cpu: t.cuda.synchronize()
def race(funcs):
    records={name:[] for name in funcs}
    names=list(funcs)
    for i in range(30):
        for name in names:
            sync()
            start=time.perf_counter_ns()
            out=funcs[name]()
            sync()
            if i>=5: records[name].append(time.perf_counter_ns()-start)
            del out
        names=names[1:]+names[:1]
    return {k:statistics.median(v)/1e6 for k,v in records.items()}
def params(model):
    return sum(p.numel() for p in model.parameters())
def setup(seed):
    random.seed(seed)
    np.random.seed(seed)
    t.manual_seed(seed)
    t.backends.cuda.matmul.allow_tf32=False
    t.backends.cudnn.allow_tf32=False
