"""Recompute a saved verdict on CPU and reject deliberate corruptions in memory."""
import hashlib
import json
import os
from pathlib import Path
import sys
from copy import deepcopy
os.environ['CUDA_VISIBLE_DEVICES'] = ''
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import torch
from door30_data import require, HASHES
from run_door40_gpu_bench import seal
from verdict40 import decide, KG, ADJ, MIX, RG, graph_effect, speed
from runtime40 import replay, energy


def reject(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(reason in str(exc), f'unexpected rejection {exc}')
        return reason
    raise ValueError('accepted corruption '+reason)


def audit(d):
    require(d['prereg_sha256']==seal() and d['phase']=='complete', 'wrong seal or phase')
    require(all(d['data'][k]['sha256']==v for k,v in HASHES.items()), 'wrong data')
    new = deepcopy(d)
    decide(new)
    require(new == d, 'non-reproducible verdict')
    tests = []
    def check(modify, why):
        changed = deepcopy(d)
        modify(changed)
        tests.append(reject(lambda: decide(changed),why))
    check(lambda x:x['lm']['2303'].pop(MIX), 'incomplete grid')
    check(lambda x:x['words']['811'][ADJ]['scores']['256'].update(examples=0), '2T count')
    check(lambda x:x['graph']['grid']['4096']['rows'][KG]['online'].update(calls=999), 'route replay')
    check(lambda x:x['graph']['grid']['256']['labels'].__setitem__(0,255), 'changed evaluation labels')
    check(lambda x:x['decode']['1024']['probes'][ADJ].update(cache_bytes=4097), 'unbounded observer')
    if not d['smoke']:
        check(lambda x:x['training']['windows'][ADJ][0].update(power_samples=-1), 'energy replay')
    # Dimensionless toy fixtures for the exact boundaries. No device measurements.
    series = [(i/10, 60., 100) for i in range(6)]
    cell = dict(**energy(series,0.,.5,1), count=1, tok_s=2.)
    replay({'fixture':[cell,cell]},series,1)
    tests.append(reject(lambda:replay({'fixture':[cell,cell]},[(t,w+1,b) for t,w,b in series],1),
                        'energy replay'))
    p = {'ratios':[1.05]*21,'median':1.05,'wins':21}
    row = dict(wall_us={'a':[1.05]*21,'b':[1.]*21}, paired={'b':{'a':p}},
               rates={'a':dict(tok_s=1,tok_j=1), 'b':dict(tok_s=1.05,tok_j=1.05)})
    require(speed(row,'a','b',1.05), 'inclusive ratio')
    row['rates']['b']['tok_j']=1.049
    require(not speed(row,'a','b',1.05), 'energy threshold')
    g = deepcopy(d['graph']['grid']['1024'])
    g['rates'] = {k:dict(tok_s=1.,tok_j=1.) for k in g['windows']}
    require(not any(v['passed'] for v in graph_effect(g).values()), 'tied speed credited')
    return dict(receipt=d['verdict'], replay=True, corruptions_rejected=tests,
                inclusive_ratio_test=True, graph_tie_rejected=True)


if __name__ == '__main__':
    path = ROOT/(sys.argv[1] if len(sys.argv)>1 else 'verification/CPU_SMOKE.json')
    raw = path.read_bytes()
    report = audit(json.loads(raw))
    require(not torch.cuda.is_initialized(), 'CUDA initialized')
    print(json.dumps(dict(**report, sha256=hashlib.sha256(raw).hexdigest()),indent=2,sort_keys=True))
