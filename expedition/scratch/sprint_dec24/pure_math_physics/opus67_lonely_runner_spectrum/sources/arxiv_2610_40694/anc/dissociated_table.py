"""Exact checks for Table 5 (Section 21): for each set, superincrease, the exact value of ML by the corner
lemma, and the set of maximizing times on [0,1/2] by interval intersection at that level (rational arithmetic).
Also checks that {1,2,4,9,19,36,73,179,322,660} has no odd signed relation and ML = 4/21."""
from fractions import Fraction as F
from itertools import product
def ml_corner(V):
    best=F(0)
    for i,u in enumerate(V):
        for w in V[i:]:
            s=u+w
            for m in range(1,s//2+1):
                d=min(min((v*m)%s, s-(v*m)%s) for v in V)
                if F(d,s)>best: best=F(d,s)
    return best
def superlevel(V,x):
    """closed superlevel set {t in [0,1/2]: ||vt|| >= x for all v} as a list of closed intervals"""
    cur=[(F(0),F(1,2))]
    for v in V:
        allowed=[(F(m)/v+x/v, F(m+1)/v-x/v) for m in range(0,v//2+1)]
        nxt=[]
        for a,b in cur:
            for c,d in allowed:
                lo,hi=max(a,c),min(b,d)
                if lo<=hi: nxt.append((lo,hi))
        cur=nxt
    return cur
def superincreasing(V):
    s=0
    for v in sorted(V):
        if v<=s: return False
        s+=v
    return True
A=[1,2,4,8,18,35,69]; B=A+[140,282,623]; C=B+[1204,2393,4825]
rows=[(7,[1,2,4,9,19,36,76]),(8,A+[143]),(9,A+[140,298]),(10,B),(11,B+[1231]),(12,B+[1231,2420]),(13,C),(14,C+[9689]),(15,C+[9689,19417])]
for k,V in rows:
    x=ml_corner(V); S=superlevel(V,x)
    pts=[a for a,b in S if a==b]; nonpt=[(a,b) for a,b in S if a!=b]
    print(k, V, "superincreasing", superincreasing(V), "ML", x, "maximizers", pts, "intervals", nonpt)
W=[1,2,4,9,19,36,73,179,322,660]
odd=False
for signs in product((-1,0,1),repeat=len(W)):
    if sum(1 for s in signs if s)%2==1 and sum(s*w for s,w in zip(signs,W))==0: odd=True; break
print("4/21 set: odd signed relation:",odd,"ML",ml_corner(W))
