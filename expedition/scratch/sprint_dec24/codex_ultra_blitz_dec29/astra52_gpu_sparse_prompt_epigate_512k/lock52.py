"""Validation-only model selection. Identical template on base and instruct."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from metrics48 import *
from register52 import MODELS,prompt_audit
from statistics import mean
CANDIDATES=['P1','P2','P3']
WEIGHTS=[0,.125,.25,.5,1,2,4]
THRESH=[None,8,6,4,2,1,0]
def fuse(p,z,w):return [[a+w*b for a,b in zip(u,v,strict=True)] for u,v in zip(p,z,strict=True)]
def orient(ev,d,t):
    a,r,b,s=ev
    return [b,r,a,s] if t is not None and d is not None and d>t else list(ev)
def selection():
    plans={};artifacts={};log=[];data={}
    def score(m,seed,k,va,z):
        v=calibrate(va,z)
        v['objective']=(v['balanced']+v['auc'])/2
        plans[m+str(seed)][k]=v
        log.append(dict(model=m,seed=seed,head=k,**v))
    lock=obj('LOCK.json') if Path('LOCK.json').exists() else {}
    direct={str(t):0 for t in THRESH}
    operands=[]
    for m in MODELS:
        for seed in SEEDS:
            key=m+str(seed);path='raw/'+key
            for ext in ('.val.json','.pt'):
                f=path+ext
                artifacts[f]=digest(f) if Path(f).exists() else lock['artifacts'][f]
            va=list(samples(seed,'validation'));tr=list(samples(seed,'train'))
            d=obj(path+'.val.json')
            data[key]=va,d
            plans[key]={}
            for k,z in (controls(tr,va,d['lens'][:len(va)])|{k:d[k] for k in ['mix','mlp']+CANDIDATES}).items():score(m,seed,k,va,z)
            for t in THRESH if m=='instruct' else [None]:
                ev=d['events']
                if t is not None:
                    ev=[orient(e,b,t) for e,b in zip(ev[:len(va)],d['dir'],strict=True)]+ev[len(va):]
                acc,q,prose_ok=valid_operands(seed,va,ev)
                hits=round(len(va)*acc)
                if m=='instruct':direct[str(t)]+=hits
                operands.append(dict(model=m,seed=seed,threshold=str(t),n=len(va),hits=hits,query_hits=round(q*120),prose_clear=round(prose_ok*240)))
    def averages(m,ks):
        return {k:mean(plans[m+str(s)][k]['objective'] for s in SEEDS) for k in ks}
    phrasings={m:averages(m,CANDIDATES) for m in MODELS}
    win=max(CANDIDATES,key=phrasings['instruct'].get)
    weights={};scores={}
    for m in MODELS:
        for seed in SEEDS:
            key=m+str(seed)
            va,d=data[key]
            for w in WEIGHTS:score(m,seed,'w'+str(w),va,fuse(d[win],d['mix'],w))
        scores[m]=averages(m,['w'+str(w) for w in WEIGHTS])
        weights[m]=max(WEIGHTS,key=lambda w:scores[m]['w'+str(w)])
        for seed in SEEDS:
            p=plans[m+str(seed)]
            p['prompt']=p[win]
            p['hybrid']=p['w'+str(weights[m])]
    sources={f:digest(f) for f in ['lock52.py','core52.py','test52.py','live52.py','serve52.py','build/ledger48.so']}
    return dict(preregistration=digest('PREREGISTRATION.json'),choices=plans,artifacts=artifacts,sources=sources,
        prompt=win,weights=weights,winner='instruct',direction=max(THRESH,key=lambda t:direct[str(t)]),direction_hits=direct,
        objectives=scores,prompt_objectives=phrasings),log,operands
def main():
    check(not Path('TEST_OPEN.json').exists(),'already open')
    check(digest('PREREGISTRATION.json')==Path('PREREGISTRATION.sha256').read_text().split()[0],'seal')
    check(prompt_audit()==obj('PREREGISTRATION.json')['prompt_audit'],'templates')
    for m in MODELS:
        check(any(obj(f)['state']=='ok' and obj(f)['cleanup_bytes']==0 and list(map(int,Path(str(f).replace('.run.json','.post_mib')).read_text().split()))[1:] in [[0,mib] for mib in range(6)]
                  for f in Path('raw').glob('fit_'+m+'*.run.json')),'fit '+m)
    lock,rows,ptr=selection()
    if sys.argv[1]=='lock':
        table('VALIDATION.csv',rows);table('DIRECTION_VALIDATION.csv',ptr)
        dump('LOCK.json',dict(lock,locked_ns=time.time_ns()),True)
        print({k:v for k,v in lock.items() if k not in ('choices','artifacts','sources')})
    elif sys.argv[1]=='open':
        check(lock=={k:v for k,v in obj('LOCK.json').items() if k!='locked_ns'} and digest('LOCK.json')==Path('LOCK.sha256').read_text().split()[0],'lock')
        dump('TEST_OPEN.json',dict(lock=digest('LOCK.json'),opened_ns=time.time_ns()),True)
        print('opened',digest('TEST_OPEN.json'))
    else:raise ValueError('expected lock or open')
if __name__=='__main__':main()
