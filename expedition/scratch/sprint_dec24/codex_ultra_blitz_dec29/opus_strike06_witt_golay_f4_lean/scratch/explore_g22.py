from itertools import combinations
def blocks():
    out=[]
    for ix in combinations(range(22),6):
        b=sum(1<<k for k in ix); w=2*b+1
        while w.bit_length()>=12:
            w^=0b101011100011<<(w.bit_length()-12)
        if not w: out.append(b)
    return sorted(out)
B=blocks(); print("blocks",len(B))
inter=set(bin(a&b).count('1') for a,b in combinations(B,2)); print("intersections",inter)
# S(3,6,22): every triple in exactly one block
cnt={}
for b in B:
    pts=[i for i in range(22) if b>>i&1]
    for t in combinations(pts,3): cnt[t]=cnt.get(t,0)+1
print("triples covered",len(cnt),set(cnt.values()))
# span over F2
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return basis
bas=rank(B); print("rank of blocks",len(bas))
ONE=(1<<22)-1
bas2=rank(B+[ONE]); print("rank blocks+1",len(bas2))
code=[0]
for b in bas2: code=code+[c^b for c in code]
from collections import Counter
wd=Counter(bin(c).count('1') for c in code); print(sorted(wd.items()))
w6=sorted(c for c in code if bin(c).count('1')==6); print("weight6 == blocks:", w6==B)
print("self-orthogonal:", all(bin(a&b).count('1')%2==0 for a in bas2 for b in bas2))
# is ONE in span of blocks?
s=ONE
for b in bas: s=min(s,s^b)
print("ONE in span(blocks):", s==0)
