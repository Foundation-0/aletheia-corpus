import itertools
from potlib import cols
D=5;C=cols(D);I=list(itertools.combinations(range(D),2))
comp={(a,b) for a in I for b in I if len({*a,*b})==4 and max(a[0],b[0])<min(a[1],b[1])}
xc={c[:2] for c in C}; print(len(xc))
# feasibility of X-only: exists a distribution? simple check: weights in -2..2 w/ reversal classes
cls=[];ix={}
for i in I:
    r=(D-1-i[1],D-1-i[0])
    if i not in ix: ix[i]=ix[r]=len(cls);cls.append(i)
ms={tuple(sorted(ix[i] for i in c)) for c in xc};cp={tuple(sorted((ix[a],ix[b]))) for a,b in comp}
print(cls,ms)
ok=[w for w in itertools.product(range(-3,4),repeat=6) if all(w[a]+w[b]<=0 for a,b in cp) and all(w[a]+w[b]>=1 for a,b in ms)]
print(len(ok),ok[:4])
