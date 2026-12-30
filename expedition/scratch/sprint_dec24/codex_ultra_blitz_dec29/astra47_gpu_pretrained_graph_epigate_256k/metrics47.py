from design47 import *
import math,struct,collections,bisect
from collections import Counter
DEPTH={'smol':32,'qwen':24}
ARMS=['terminal_linear','terminal_mlp','mean_linear','mean_mlp']
CONTROLS=['chars','tokens','unigram','keywords']
def unpack(f,n,depth):
    data=Path(f).read_bytes()
    check(len(data)==4*depth*n*12,'score shape '+f)
    it=struct.iter_unpack('<fff',data)
    for j in range(4):
        for l in range(depth):
            yield j,l,list(itertools.islice(it,n))
def raw(scores):
    return [(a-max(b,c),c-b) for a,b,c in scores]
def controls(tr,rows,lens):
    ct=[Counter() for i in range(3)];seen=[Counter() for i in range(3)];ns=[0]*3
    for row in tr:
        i=LABEL[KINDS.index(row[0])];ws=words(row[-1]);ct[i].update(ws);seen[i].update(set(ws));ns[i]+=1
    vocab=sorted(set.union(*(set(c) for c in ct)))
    nb=[{w:math.log((c[w]+1)/(c.total()+len(vocab))) for w in vocab} for c in ct]
    odds=[{w:math.log((c[w]+1)/(n-c[w]+1)) for w in vocab} for c,n in zip(seen,ns)]
    intercept=[sum(math.log((n-c[w]+1)/(n+2)) for w in vocab) for c,n in zip(seen,ns)]
    values={k:[] for k in CONTROLS}
    for row,nt in zip(rows,lens,strict=True):
        ws=words(row[-1]);distinct=sorted(set(ws))
        for k,size in [('chars',len(row[-1])),('tokens',nt)]:values[k].append((-size,0,size))
        values['unigram'].append(tuple(sum(c.get(w,0) for w in ws) for c in nb))
        values['keywords'].append(tuple(t+sum(c.get(w,0) for w in distinct) for c,t in zip(odds,intercept)))
    return values
def ratio(a,b):return a/b if b else 0.
def ranking(labels,a):
    pairs=sorted(((x,y==0) for x,y in zip(a,labels) if y!=2),reverse=True)
    p=fp=good=ap=0
    for s,g in itertools.groupby(pairs,key=lambda u:u[0]):
        group=list(g);k=sum(y for x,y in group);d=len(group)-k
        good+=(p+k*.5)*d;p+=k;fp+=d;ap+=k*p/(p+fp)
    return ratio(good,p*fp),ratio(ap,p)
def thresholds(kinds,ad):
    plain,con=[sorted(x for k,(x,d) in zip(kinds,ad) if k==group) for group in [0,1]]
    a=min(plain[len(plain)//20],con[len(con)//10])
    grid=[i*.25 for i in range(-48,49)]
    pos=[0]*98;allr=[0]*98
    for k,(x,d) in zip(kinds,ad):
        if x<a:
            j=bisect.bisect_right(grid,d);allr[j]+=1;pos[j]+=int(k==6)
    r=kinds.count(6)
    d=max((ratio(2*sum(pos[i+1:]),r+sum(allr[i+1:])),t) for i,t in enumerate(grid))[1]
    return dict(a=a,d=d)
def decisions(ad,t):return [0 if a>=t['a'] else 2 if d>=t['d'] else 1 for a,d in ad]
def metrics(kinds,ad,t,eligible=None):
    y=[LABEL[k] for k in kinds]
    actions=decisions(ad,t)
    auc,ap=ranking(y,[a for a,d in ad])
    n=Counter(kinds);act=Counter(zip(kinds,actions));c=Counter(zip(y,actions))
    r=n[6];tp=c[2,2];pr=actions.count(2);ns=y.count(1)
    out=dict(n=len(y),auc=auc,auprc=ap,plain=ratio(act[0,0],n[0]),contrast=ratio(act[1,0],n[1]),update=ratio(act[7,0],n[7]),
        non=ns,false_writes=c[1,0],fpr=ratio(c[1,0],ns),non_delete=ratio(c[1,2],ns),retract=r,true_delete=tp,
        recall=ratio(tp,r),precision=ratio(tp,pr),f1=ratio(2*tp,r+pr),del_plain=ratio(act[0,2],n[0]),del_update=ratio(act[7,2],n[7]),
        accuracy=ratio(sum(c[i,i] for i in range(3)),len(y)))
    if eligible is not None:
        at=[u for v,u,e in zip(y,actions,eligible) if v==1 and e]
        out.update(emitted=len(at),emitted_fp=at.count(0),conditional=ratio(at.count(0),len(at)) if at else '')
    return out
def kinds_of(rows):return [KINDS.index(r[0]) for r in rows]
def selection(models):
    layers=[];choices={};files={}
    for m in models:
        for seed in SEEDS:
            key=m+str(seed);root='raw/'+key
            for ext in ['.pt','.val','.lens.json']:files[root+ext]=digest(root+ext)
            tr=list(samples(seed,'train'));va=list(samples(seed,'validation'));k=kinds_of(va)
            candidates=[]
            for j,l,scores in unpack(root+'.val',len(va),DEPTH[m]):
                ad=raw(scores);t=thresholds(k,ad);stats=metrics(k,ad,t)
                q=stats['auc']+stats['f1']-stats['fpr']
                layers.append(dict(model=m,seed=seed,variant=ARMS[j],layer=l,objective=q,**t,**stats))
                candidates.append(dict(layer=l,variant=j,head=ARMS[j],score=q,**t))
            chosen=max(candidates,key=lambda z:z['score'])
            chosen['controls']={k2:thresholds(k,raw(scores)) for k2,scores in controls(tr,va,obj(root+'.lens.json')['validation']).items()}
            choices[key]=chosen
    return dict(preregistration=digest('PREREGISTRATION.json'),models=models,choices=choices,artifacts=files,
        hyperparameters=obj('PREREGISTRATION.json')['probes'],pointer=dict(layer=8,projection=64,context=5,hidden=64,epochs=10,batch=192,optimizer='AdamW lr=.003 defaults')),layers
