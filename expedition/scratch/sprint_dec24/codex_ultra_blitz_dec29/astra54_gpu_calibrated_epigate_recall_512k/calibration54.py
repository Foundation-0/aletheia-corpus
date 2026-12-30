"""Deterministic calibration and dispatch. No cue metadata is exposed to dispatch."""
from metrics48 import *
from bank54 import *
from ledger48 import bits
from statistics import mean
CTRL,THREEWAY,ORTHO,VETO=ARMS=['ASTRA52-CTRL','PROMPT-3WAY-CAL','PROMPT-ORTHO-2AXIS','MLP-VETO-PROMPT-DECOUPLED']
MODELS=['instruct','base']
def operand(p,t):
    return p[:4] if not p[2] or bits(p[4])>=t else [0]*4
def evidence(arm,pr,linear,w):
    p,f,t=pr
    if arm==CTRL:return [a+2*b for a,b in zip(p,linear,strict=True)]
    if arm==ORTHO:
        F=(f[0]-f[1])/w['T']+w['a']
        C=(t[0]-t[1])/w['T']+w['d']
        return [F-math.log1p(math.exp(-C)),0.,F-math.log1p(math.exp(C))]
    return [p[0]/w['T']+w['a'],p[1]/w['T'],p[2]/w['T']+w['d']]
def decision(arm,z,mlp,w):
    if arm==CTRL:return choose((z[0]-max(z[1:]),z[2]-z[1]),w)
    best=max(range(3),key=z.__getitem__)
    if arm==VETO and best!=1 and 0<=z[best]-z[1]<=w['weak'] and mlp[1]-max(mlp[0],mlp[2])>=w['strong']:return 1
    return best
def dispatch(arm,pr,lin,mlp,w):
    z=evidence(arm,pr,lin,w)
    return decision(arm,z,mlp,w),z
def quality(y,pred,auc):
    check(len(y)==len(pred)==384,'octet bank')
    good=[p==v for p,v in zip(pred,y)]
    perfect=sum(all(good[i:i+3]) for i in range(0,len(y),8))
    tp=sum(good[7::8])
    f=2*tp/(48+pred.count(2))
    score=.50*sum(good)/384+.20*f+.15*perfect/48+.15*auc
    return dict(composite=score,correct=sum(good),triplets=perfect,r_f1=f,auc=auc,
        hits=[sum(good[i::8]) for i in range(8)],false_A=sum(a==1 and b==0 for a,b in zip(y,pred)))
def auc(y,z):return ranking(y,[a-max(n,r) for a,n,r in z])[0]
def fit_gate(arm,rows):
    y=Y*48
    if arm==CTRL:
        z=[evidence(arm,p,l,{}) for p,l,m in rows]
        pseudo=[(KINDS[k],) for i in range(48) for k in (0,2,1,5,3,4,7,6)]
        w=calibrate(pseudo,z)
        pred=[decision(arm,u,None,w) for u in z]
        return dict(w=w,**quality(y,pred,auc(y,z)))
    def logits(w):return [evidence(arm,p,l,w) for p,l,m in rows]
    def cost(t):
        z=logits(dict(T=t,a=0,d=0))
        return sum(math.log(sum(math.exp(a-max(u)) for a in u))+max(u)-u[c] for u,c in zip(z,y,strict=True))/len(y)+.05*math.log(t)**2
    t=min([.75,1,1.25,1.5,2],key=cost)
    best=-1
    for a,d in itertools.product([0,-.25,.25,-.5,.5],repeat=2):
        w=dict(T=t,a=a,d=d)
        zs=logits(w);area=auc(y,zs)
        veto=[dict(weak=x,strong=b) for x in (.5,1.) for b in (3,6,9)] if arm==VETO else [{}]
        for u in veto:
            pred=[decision(arm,z,m,w|u) for z,(p,l,m) in zip(zs,rows,strict=True)]
            q=quality(y,pred,area)
            s=q['composite']-.02*(a*a+d*d)
            if s>best:
                best=s;pick=dict(w=w|u,**q)
    return pick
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
    choices={}
    for key,d in dev.items():
        rows=[(p,l,m) for p,(_,l,m) in zip(d['prompts'],d['stage'][:384],strict=True)]
        choices[key]={a:fit_gate(a,rows) for a in ARMS}
    scores={m:{a:mean(choices[m+str(s)][a]['composite'] for s in SEEDS) for a in ARMS} for m in MODELS}
    arm=max([THREEWAY,ORTHO,VETO,CTRL],key=scores['instruct'].get)
    return dict(winner='instruct',arm=arm,threshold=thresh,choices=choices,scores=scores),grid
