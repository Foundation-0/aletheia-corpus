from prepare import ROOT, records, plan
import json, math, sys, subprocess, os
from sgq4_lean_verifier import verify_proof
from pathlib import Path
from statistics import NormalDist
from collections import defaultdict

def verify(r,proof):
    b=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'
    v=verify_proof(context_prefix=r['context_prefix'],expected_statement_signature=r['statement_signature'],
        theorem_name=r['theorem_name'],qualified_name=r['qualified_name'],candidate_text=proof,
        lean_bin=str(b/'lean'),leanchecker_bin=str(b/'leanchecker'),axiom_mode='pure_init_strict',
        unwrap_markdown=True,use_leanchecker_fresh=True,lean_timeout_s=60,leanchecker_timeout_s=60)
    return all(v.get(k) is True for k in ('verified','zero_axioms','axiom_ok','lean_compile_ok','leanchecker_fresh_ok','immutability_ok','static_ok')) and v['axioms_used']==[],v.get('error_code')

def wilson(k,n):
    p=k/n
    z=NormalDist().inv_cdf(.975)
    a=z*z/n
    return dict(k=k,n=n,rate=p,ci95=[(p+a/2+s*z*math.sqrt((p*(1-p)+a/4)/n))/(1+a) for s in (-1,1)])

def paired(a,b):
    x=sum(i and not j for i,j in zip(a,b))
    y=sum(j and not i for i,j in zip(a,b))
    return dict(short_only=x,long_only=y,p=min(1,2*sum(math.comb(x+y,i) for i in range(min(x,y)+1))/2**(x+y)))

def score(rows):
    out={}
    for m,L in rows.items():
        hits=[x['ok'] for x in L]
        tokens=sum(x['tokens'] for x in L)
        wins=sum(any(hits[i:i+8]) for i in range(0,1600,8))
        out[m]=dict(pass1=wilson(sum(hits),1600),first_draw=wilson(sum(hits[::8]),200),
            pass8=wilson(wins,200),tokens=tokens,solved_per_M_tokens=wins*1e6/tokens if tokens else None)
    for k in (1,8):
        out[f'mcnemar_first{k}']=paired(*[[any(x['ok'] for x in rows[m][i:i+k]) for i in range(0,1600,8)] for m in (1024,2048)])
    return out

def main():
    rec={r['record_id']:r for r in records()}
    if '--smoke' in sys.argv:
        r=next(iter(rec.values()))
        print(verify(r,r['proof_body']),verify(r,':= by sorry'))
        return
    data={}
    for row in map(json.loads,(ROOT/'generations.jsonl').read_text().splitlines()):
        key=row['max_tokens'],row['seed']
        if key in data: raise ValueError('duplicate')
        data[key]=row
    if len(data)!=3200: raise ValueError('incomplete')
    results=defaultdict(list)
    with (ROOT/'verdicts.jsonl').open('w') as f:
        for p in plan():
            for m in (1024,2048):
                x=data[m,p['seed']]
                if x['record_id']!=p['record_id'] or not 0<=x['tokens']<=m: raise ValueError('pair')
                ok,err=verify(rec[x['record_id']],x['text'])
                row=dict(seed=x['seed'],record_id=x['record_id'],tokens=x['tokens'],ok=ok and x['finish']=='stop',error=err,max_tokens=m)
                results[m].append(row)
                print(json.dumps(row),file=f,flush=True)
    (ROOT/'metrics.json').write_text(json.dumps(score(results),indent=2))

if __name__=='__main__':
    import fcntl
    with open('/tmp/lean_build.lock','a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        main()
