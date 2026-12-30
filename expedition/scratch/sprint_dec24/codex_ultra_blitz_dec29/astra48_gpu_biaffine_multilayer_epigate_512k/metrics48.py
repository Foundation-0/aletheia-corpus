from design48 import *
import math,struct,collections,bisect
from collections import Counter
CONTROLS=['chars','tokens','unigram','keywords']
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
from ledger48 import event
from register48 import LAYERS
def kinds_of(rows):return [KINDS.index(r[0]) for r in rows]
def choose(z,t):
    a,d=z
    return 0 if a/t['T']>=t['a'] else 2 if d/t['T']>=t['d'] else 1
def calibrate(rows,logits):
    k=kinds_of(rows);y=[LABEL[i] for i in k]
    def ce(t):
        return sum(math.log(sum(math.exp((v-max(z))/t) for v in z))+(max(z)-z[c])/t for c,z in zip(y,logits,strict=True))/len(k)
    T=min([.5,.75,1,1.5,2,3,4,6,8],key=ce)
    ad=raw(logits)
    grids=[i*.25 for i in range(-16,17)]
    best=None
    for a in grids:
        acts=Counter(i for i,(x,d) in zip(k,ad) if x/T>=a)
        score=sum(acts[i]/k.count(i) for i in (0,1,7))+1-sum(acts[i] for i in range(2,6))/y.count(1)
        rem=sorted((d/T,i==6) for i,(x,d) in zip(k,ad) if x/T<a)
        tp=sum(p for _,p in rem);j=0
        for d in grids:
            while j<len(rem) and rem[j][0]<d:
                tp-=rem[j][1];j+=1
            q=(score+2*tp/(k.count(6)+len(rem)-j))/5
            best=max(best or (-1,), (q,-abs(a)-abs(d),a,d))
    return dict(T=T,a=best[2],d=best[3],balanced=best[0],auc=ranking(y,[a for a,d in ad])[0],nll=ce(T))
def validation_queries(seed):
    g=random.Random(seed+48)
    for i in range(120):
        x=g.choice(vocabs()[seed,'validation'])
        rs=g.choices(range(3),k=i%4+1)
        g.choice(QV)
        yield x,rs[::-1],''
def valid_operands(seed,rows,ev):
    operands=[event(p+[0])[:3] for p in ev];n=len(rows)
    check(len(operands)==n+360,'validation count')
    return (sum(p==(r[4],[r[5]],r[6]) for p,r in zip(operands,rows))/n,
            sum(p==q for p,q in zip(operands[n:n+120],validation_queries(seed),strict=True))/120,
            sum(not p[2] for p in operands[n+120:])/240)
def selection():
    choices={};files={};records=[];scores={}
    for m in paths:
        totals=[]
        for seed in SEEDS:
            key=m+str(seed);root='raw/'+key
            for ext in ['.pt','.val.json']:files[root+ext]=digest(root+ext)
            tr=list(samples(seed,'train'));va=list(samples(seed,'validation'))
            data=obj(root+'.val.json')
            ptr,q,prose_ok=valid_operands(seed,va,data['events'])
            z=controls(tr,va,data['lens'][:len(va)])
            row=choices[key]=dict(layers=LAYERS[m],weights=data['mix_weights'])
            check(abs(sum(row['weights'])-1)<1e-5 and len(row['weights'])==3,'mix weights')
            for arm in ['mix']+(['single'] if m=='smol' else [])+CONTROLS:
                t=row[arm]=calibrate(va,data[arm] if arm in data else z[arm])
                objv=(t['auc']+t['balanced']+ptr+q+prose_ok)/5
                records.append(dict(model=m,seed=seed,head=arm,**t,triples=ptr,queries=q,prose_ok=prose_ok,objective=objv))
                if arm=='mix':totals.append(objv)
        scores[m]=sum(totals)/len(totals)
    return dict(preregistration=digest('PREREGISTRATION.json'),choices=choices,artifacts=files,hyperparameters=obj('PREREGISTRATION.json')['heads'],
                scores=scores,winner=max(scores,key=scores.get)),records
