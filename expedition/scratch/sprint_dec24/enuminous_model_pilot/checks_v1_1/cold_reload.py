"""CPU audit in a fresh interpreter. Reuse only the pinned network definition for inference."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys

if os.environ.get('CUDA_VISIBLE_DEVICES') != '' or os.environ.get('HF_HUB_OFFLINE') != '1':
    raise RuntimeError("Require offline CPU")
import pyarrow.parquet as pq
import torch
from safetensors import safe_open

base = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(base))
from pilot_stage1_v1_1 import ByteModel

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def read(path):
    return json.loads(path.read_bytes())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def select(plan):
    path = Path(plan['path'])
    check(sha(path.read_bytes()) == plan['sha256'], 'source')
    if path.suffix == '.gz':
        with gzip.open(path, 'rt', encoding='utf8') as f:
            return choose((json.loads(line)[plan['field']] for line in f), plan)
    values = pq.read_table(path, columns=[plan['field']])[0].to_pylist()
    return choose(values[::-1] if plan['order']=='reverse' else values, plan)

def choose(values, plan):
    rows = {}
    for text in values:
        data = text.encode('utf8')
        if len(data) < 129:
            continue
        start = {'prefix':0,'suffix':len(data)-129,'center':(len(data)-129)//2}[plan['cut']]
        rows[data[start:start+129]] = True
        if len(rows) == plan['count']:
            return list(rows)
    raise ValueError('short corpus')

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
cfg_path = base/'stage1_v1_1.json'
cfg = read(cfg_path)
out = Path(cfg['output'])
freeze = read(out/'freeze.json')
start = read(out/'start.json')
check(freeze['spec'] == start['config_sha256'] == sha(cfg_path.read_bytes()), 'config')
check(freeze['script'] == start['script_sha256'] == sha((base/'pilot_stage1_v1_1.py').read_bytes()), 'runner')
check(freeze['device_name'] == start['device_name'] == 'NVIDIA GeForce RTX 3080 Laptop GPU', 'device')
check(start['inputs'] == freeze['inputs'], 'input drift')
nets = {}
for arm in cfg['arms']:
    path = out/(arm+'.safetensors')
    check(sha(path.read_bytes()) == freeze['models'][arm], 'checkpoint')
    with safe_open(str(path), framework='pt', device='cpu') as f:
        check(f.metadata()==dict(arm=arm, config=freeze['spec'], script=freeze['script']), 'metadata')
        state = {k:f.get_tensor(k) for k in f.keys()}
    check(all(torch.isfinite(t).all().item() for t in state.values()), 'nonfinite')
    net = ByteModel(arm)
    net.load_state_dict(state, strict=True)
    nets[arm] = net.eval()

seen = set()
errors = {}
num = 0
for name in ['train','gsm','arc','web']:
    if name == 'train':
        plan = cfg['train']
    else:
        path = base/'studies'/(name+'.json')
        check(sha(path.read_bytes()) == cfg['studies'][name], 'lock')
        plan = read(path)
    rows = select(plan)
    check(sha(b''.join(rows)) == freeze['inputs'][name]['selected'], 'selection')
    grams = {row[i:i+64] for row in rows for i in range(66)}
    check(seen.isdisjoint(grams), 'overlap')
    seen.update(grams)
    if name == 'train':
        continue
    data = torch.tensor([list(row) for row in rows], dtype=torch.long)
    rec = read(out/(name+'.json'))
    errors[name] = {}
    with torch.inference_mode():
        for arm, net in nets.items():
            measured = []
            for batch in data.split(16):
                scores = net(batch[:, :128])
                per_byte = torch.nn.functional.cross_entropy(scores.transpose(1,2), batch[:,1:], reduction='none')
                measured.extend(per_byte.mean(dim=1).tolist())
            check(len(measured)==256 and all(map(__import__('math').isfinite, measured)), 'NLL')
            errors[name][arm] = max(abs(x-y) for x,y in zip(measured, rec['rows'][arm], strict=True))
            num += len(measured)
print(json.dumps(dict(rows_compared=num, max_abs_diff=max(max(d.values()) for d in errors.values()),
                      errors=errors, finite_weights=True, shared_64_byte_fragments=0,
                      cpu_only=not torch.cuda.is_initialized()), allow_nan=False, sort_keys=True))
