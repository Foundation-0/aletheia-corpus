"""Deterministic stdlib reconstruction of the complete release."""
import os,sys,json
from collections import defaultdict
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from storage import check
from context40 import Context,validate_inputs
from audit_perf import workers,timing,serving
from audit_grid import grid
from audit_long import reduce_long,replicate
from audit_stress import stress
from dataio import publish,encoded,match

def decisions(ctx,t):
    lookup={(r['T'],r['arm']):r for r in t['LONG'] if r['task']=='all'}
    lengths=(65536,131072)
    primary='MINMARG-32'
    gates=dict(primary=all(lookup[x,primary]['hits']>lookup[x,'FIFO-32']['hits'] for x in lengths),
               strong=all(lookup[x,primary]['accuracy']>=.90 for x in lengths),
               dense_zero=all(not r['hits'] for r in t['LONG'] if r['arm'] in ctx.arms[:2]),
               A_repeat=dict(total=sum(r['n'] for r in t['A_REPLICATION']),hits=sum(r['hits'] for r in t['A_REPLICATION']),
                             changed=sum(r['score_changes'] for r in t['A_REPLICATION']),byte_diffs=sum(r['byte_diffs'] for r in t['A_REPLICATION'])),
               worker_energy_J=sum(r['joules'] for r in t['WORKER_ENERGY']),arms={})
    for k in ctx.readers:
        grids=[r for r in t['GRIDS'] if r['arm']==k]
        p=[r for r in t['PARITY'] if r['arm']==k]
        online=[r for r in t['ONLINE'] if r['arm']==k]
        cells=[r for r in t['SERVING'] if r['arm']==k]
        check(len(grids)==2 and sum(r['bytes'] for r in p)==67104 and len(online)==12 and len(cells)==15,'gate coverage')
        gates['arms'][k]=dict(grids=all(r['G2']==10 and r['G5']==22 and r['changed']==0 for r in grids),
            paired_wins=sum(r['win'] for r in cells),pooled_wins=sum(r['win'] for r in t['POOLED'] if r['arm']==k),
            serving_bytes=sum(r['bytes'] for r in p),serving_diffs=sum(r['greedy']+r['copy']+r['action'] for r in p),
            positions=sum(r['positions'] for r in online),online_diffs=sum(v for r in online for f,v in r.items() if f.endswith('_diffs')))
    tau='TAU-MINMARG-32'
    gates['scalar']=gates['arms'][tau]['grids'] and all(lookup[x,tau]['hits']>lookup[x,primary]['hits'] for x in lengths)
    return gates

def build(write=False):
    check(os.environ.get('CUDA_VISIBLE_DEVICES')=='','CPU-only audit required')
    ctx=Context()
    ctx.preflight()
    validate_inputs(ctx)
    t=defaultdict(list)
    meters=workers(ctx,t)
    timing(ctx,t)
    serving(ctx,t,meters)
    stress(ctx,t)
    grid(ctx,t)
    reduce_long(ctx,t)
    replicate(ctx,t)
    gates=decisions(ctx,t)
    publish(t,write)
    content=encoded(gates)
    if write:Path('DECISIONS.json').write_bytes(content)
    else:
        match(Path('DECISIONS.json').read_bytes(),content,'decisions')
        check({p.stem for p in Path('.').glob('*.csv')}==set(t),'derived inventory')
    return t,gates

if __name__=='__main__':
    print(json.dumps(build(True)[1],indent=2))
