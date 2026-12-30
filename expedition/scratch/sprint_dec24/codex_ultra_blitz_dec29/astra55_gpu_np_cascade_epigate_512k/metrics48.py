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
def kinds_of(rows):return [KINDS.index(r[0]) for r in rows]
