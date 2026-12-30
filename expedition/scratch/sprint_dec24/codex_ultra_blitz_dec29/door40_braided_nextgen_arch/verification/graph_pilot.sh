#!/usr/bin/env bash
# Post-freeze, CPU-only routing diagnostic. No performance windows or device verdict.
set -euo pipefail
cd "$(dirname "$0")/.."
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset TRITON_INTERPRET
sha256sum --quiet -c PREREG_SHA256SUMS
flock /tmp/door40-py.lock "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -W error - <<'PY'
import json
from pathlib import Path
import sys, resource
sys.path.insert(0,str(Path.cwd()))
import torch
from statistics import median
from graph_trial40 import shuffled, assess, GRAPH_L, GRAPH_ARMS, SIGNAL
from routing40 import read_prefixes
from braid40 import ADJ, BASES, RANK, RANKQ, MIX, convert, structured
from runtime40 import Run, now
from training40 import fit
from run_door40_gpu_bench import seal
from door30_data import require

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
run = Run(False,now())
train = shuffled(401001,128,100)
x = torch.tensor([list(c.tokens) for c in train]).view(100,14,128)
y = torch.tensor([c.label for c in train]).view(100,14)
rows, models = {}, {}
for name in (*BASES,RANK):
    init = structured(4011,'cpu') if name==RANK else None
    models[name], rows[name] = fit(run,name,4011,[(x,y)],model=init,terminal=True)
models[MIX], rows[MIX] = convert(models[ADJ],MIX)
models[RANKQ], rows[RANKQ] = convert(models.pop(RANK),RANKQ)
cal = [c.tokens for c in shuffled(402001,256,5)]
test = {n:shuffled(403001,n,5) for n in GRAPH_L}
all_inputs = [c.tokens for c in train]+cal+[c.tokens for batch in test.values() for c in batch]
require(len(all_inputs)==len(set(all_inputs)), 'overlap')
out = {}
for arm,model in models.items():
    key = SIGNAL[arm]
    cutoff = median(v[key] for v in read_prefixes(model,cal))
    cells = out[GRAPH_ARMS[arm]] = {}
    for n,batch in test.items():
        prompts = [c.tokens for c in batch]
        cells[n] = assess(prompts,read_prefixes(model,prompts),key,cutoff,
                          [c.label for c in batch],[c.kind for c in batch])
        run.check()
require(not torch.cuda.is_initialized(), 'CUDA initialized')
print(json.dumps(dict(post_freeze_cpu_only=True, cuda_initialized=False, prereg_sha256=seal(),
                      train=rows, arms=out, peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),
                 indent=2, sort_keys=True, allow_nan=False))
PY
