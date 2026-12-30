"""Decision rules use only frozen scores. Calibration consumes ID octets."""
from metrics48 import *
from bank55 import *
from ledger48 import bits
from statistics import mean
CTRL,NP,HYBRID,PURE=ARMS=['RAW-HYBRID-CTRL','NP-HYBRID','NP-CASCADE-HYBRID','NP-CASCADE-PURE-SPLIT']
MODELS=['instruct','base']
TAU=[i/2 for i in range(33)]+[20,24,32,48,64,1e6]
def operand(p,t):
    return p[:4] if not p[2] or bits(p[4])>=t else [0]*4
def margin(v):return v[0]-v[1]
def fact(arm,h,f,w):
    return margin(h)+(w['mix_f']*margin(f) if arm==HYBRID else 0)
def temporal(arm,h,t,w):
    return margin(t)+(w['mix_t']*margin(h) if arm==HYBRID else 0)
def hybrid(p,l):return [a+2*b for a,b in zip(p,l,strict=True)]
def decision(arm,z,w):
    if arm==CTRL:return max(range(3),key=z.__getitem__)
    if arm==NP:return 0 if z[0]-max(z[1:])>=w['a'] else 2 if z[2]-z[1]>=w['r'] else 1
    if z[0]<w['f']:return 1
    return 0 if z[1]>=w['a'] else 2
def dispatch(arm,pr,l,h,w):
    p,f,t,u=pr
    if arm in (CTRL,NP):z=hybrid(p,l)
    else:
        score= fact(arm,h,f,w)
        z=[score,temporal(arm,u,t,w) if score>=w['f'] else 0.,0.]
    return decision(arm,z,w),z
def rank_score(arm,z):
    return z[0]-max(z[1:]) if arm in (CTRL,NP) else z[0]
def feasible(k,n):return n>0 and 1000*k<=15*n
def quality(y,pred,auc,mask):
    check(len(y)==len(pred)==len(mask)==384,'ID size')
    good=[p==v for p,v in zip(pred,y)]
    perfect=sum(all(good[i:i+3]) for i in range(0,len(y),8))
    tp=sum(good[7::8])
    f=2*tp/(48+pred.count(2))
    score=.50*sum(good)/384+.20*f+.15*perfect/48+.15*auc
    neg=[p for v,p,m in zip(y,pred,mask) if v==1 and m]
    return dict(composite=score,correct=sum(good),triplets=perfect,r_f1=f,auc=auc,
        hits=[sum(good[i::8]) for i in range(8)],false_A=neg.count(0),
        false_F=len(neg)-neg.count(1),denom=len(neg))
def grid_f(arm,stage,pr,mask):
    for mix in ([.25,.5,1.,2.] if arm==HYBRID else [0.]):
        scores=[fact(arm,h,p[1],dict(mix_f=mix)) if m else -1e9
                for (_,l,h),p,m in zip(stage,pr,mask,strict=True)]
        n=sum(m and v==1 for m,v in zip(mask,Y*48))
        area=ranking(Y*48,scores)[0]
        for t in TAU:
            passed=[i for i,z in enumerate(scores) if z>=t]
            if feasible(sum(Y[i%8]==1 for i in passed),n):
                yield dict(f=t,mix_f=mix),passed,area
def needed(arm,stage,pr,mask):
    return sorted({i for w,passed,auc in grid_f(arm,stage,pr,mask) for i in passed})
def fit_time(arm,pr,passed):
    # The conditional fit sees only accepted gold A/R. No N examples contribute.
    pos=[i for i in passed if Y[i%8]==0]
    neg=[i for i in passed if Y[i%8]==2]
    best=None
    for m in ([.05,.15,.3] if arm==HYBRID else [0.]):
        def s(i):return temporal(arm,pr[i][3],pr[i][2],dict(mix_t=m))
        p=sorted(map(s,pos));n=sorted(map(s,neg))
        for a in [0,.25,.5,1.,1.5,2.,3.,4.]:
            hit=ratio(len(p)-bisect.bisect_left(p,a),len(p))+ratio(bisect.bisect_left(n,a),len(n))
            key=(hit,-a,-m)
            if best is None or key>best:best=key;pick=dict(a=a,mix_t=m)
    return dict(**pick,time_A=len(pos),time_R=len(neg))
def fit_gate(arm,d,threshold):
    stage=d['stage'][:384];pr=d['prompts']
    mask=[bool(operand(p,threshold)[2]) for p,_,_ in stage]
    y=Y*48
    def configs():
        if arm in (CTRL,NP):
            scores=[hybrid(p[0],l) if m else [-1e9,0.,-1e9] for p,(_,l,h),m in zip(pr,stage,mask,strict=True)]
            raw_z=raw(scores);area=ranking(y,[a for a,b in raw_z])[0]
            if arm==CTRL:
                yield dict(a=0,r=0),[decision(arm,z,{}) for z in scores],area
                return
            for a in TAU:
                n=sum(m and v==1 for m,v in zip(mask,y))
                if not feasible(sum(v==1 and x>=a for v,(x,r) in zip(y,raw_z)),n):continue
                for r in [i/2 for i in range(-8,9)]:
                    yield dict(a=a,r=r),[0 if x>=a else 2 if d>=r else 1 for x,d in raw_z],area
        else:
            for w,passed,area in grid_f(arm,stage,pr,mask):
                w.update(fit_time(arm,pr,passed))
                pred=[1]*384
                for i in passed:
                    pred[i]=0 if temporal(arm,pr[i][3],pr[i][2],w)>=w['a'] else 2
                yield w,pred,area
    best=None;count=0
    for w,pred,auc in configs():
        v=quality(y,pred,auc,mask)
        ok=feasible(v['false_F' if arm in (HYBRID,PURE) else 'false_A'],v['denom'])
        check(arm==CTRL or ok,'infeasible')
        count+=int(ok)
        key=(v['composite'],-w['a']-abs(w.get('r',0))-w.get('f',0),-w.get('mix_f',0),w.get('r',0))
        if best is None or key>best:best=key;pick=dict(w=w,eligible=ok,**v)
    return dict(**pick,feasible_count=count)
def pointer_grid(dev):
    data=[]
    for s in SEEDS:
        truth=development(s)
        with_ptr=dev['instruct'+str(s)]['stage']
        data.append([(group,(x,rs,y),p,event(p[:4]+[1])[:3],bits(p[4])) for (group,x,rs,y,_),(p,l,m) in zip(truth,with_ptr,strict=True)])
    logs=[]
    for threshold in range(-32,33):
        for seed,rows in zip(SEEDS,data):
            hits=queries=prose=proposed=0
            for g,gold,p,top,score in rows:
                write=bool(p[2] and score>=threshold)
                if g=='prose':prose+=write
                elif g=='query':queries+=gold==top
                else:hits+=write and gold==top;proposed+=write
            logs.append(dict(seed=seed,threshold=threshold,hits=hits,queries=queries,prose=prose,proposed=proposed))
    def candidates():
        for t in range(-32,33):
            group=[z for z in logs if z['threshold']==t]
            if max(r['prose'] for r in group)>6:continue
            yield sum(r['hits'] for r in group),sum(r['queries'] for r in group),-sum(r['prose'] for r in group),-abs(t),t
    return max(candidates())[-1],logs
def selection():
    dev={m+str(s):obj('raw/'+m+str(s)+'.val.json') for m in MODELS for s in SEEDS}
    thresh,grid=pointer_grid(dev)
    choices={key:{a:fit_gate(a,d,thresh) for a in ARMS} for key,d in dev.items()}
    scores={m:{a:mean(choices[m+str(s)][a]['composite'] for s in SEEDS) for a in ARMS} for m in MODELS}
    eligible=[a for a in [PURE,HYBRID,NP,CTRL] if all(choices['instruct'+str(s)][a]['eligible'] for s in SEEDS)]
    arm=max(eligible,key=scores['instruct'].get)
    return dict(winner='instruct',arm=arm,threshold=thresh,choices=choices,scores=scores,eligible=eligible),grid
