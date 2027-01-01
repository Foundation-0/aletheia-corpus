"""Finite data for product8.md. Use python3 product-check.py 8."""
from ext8 import *
assert n == 8
A=Module(systemcards()[8])
Z=w(77777)
def shifted(i):return tuple(1 if j+1==i else 0 for j in V)
expect={5:(w(11116),-11),9:(w(66666),-19),14:(w(7777777777),-29)}
for t in (5,9,14):
    table=systems(A.T,A.T,t)[O]
    assert set(table)==({0,1,2,10} if t==5 else {2*t})
    if t==5:
        assert [sum(len(e) for e in table[k].values()) for k in range(3)]==[1,2,1]
    v,=table[2*t]
    assert v==twist(*expect[t])
    (i,j,m),=table[2*t][v]
    assert m==1 and A.T[i]==A.T[j]==twist(Z,-5)
    print('Ext',t,2*t,label(v),i,j,m)
def charge(x):return dot(x,(2,3,4,6,5,4,3,0))
W=ch(w(7))
assert len(W)==56 and set(W.values())=={1}
assert Counter(map(charge,W))=={3:1,1:27,-1:27,-3:1}
X=sorted(set(x[:7] for x in W if charge(x)==1))
assert len(X)==27
U=[i for i,x in enumerate(X) if dot(x,(4,3,5,6,4,2,0))==2]
assert Counter(dot(x,(4,3,5,6,4,2,0)) for x in X)=={2:10,-1:16,-4:1}
y=(1,0,0,0,0,-1,1)
assert X.index(y) in U
for p,x in [(set(U)-{X.index(y)},w(11116)),(set(U),w(11111)),({0,2,3,5,6,9,10,11,13,14,15,17,20,21,23,24,26},w(66666))]:
    for i in p:
        for a in range(6):
            if X[i][a]<0:assert X.index(sr(X[i],a)) in p
    total=tuple(map(sum,zip(*(X[i] for i in p))))
    assert total[:6]==x[:6] and total[6]==(0 if len(p)==10 else -1)
    print('wedge',len(p),sorted(p),total)
eta=sub(w(11111),Z)
a=(0,1,1,2,2,2,1,0)
assert a in makeRoots(L)
alpha=tuple(sum(a[j]*roots[j][k] for j in L) for k in V)
assert alpha[:7]==sub(w(7),y) and dot(a,eta)==-5
assert eta[:7] in {tuple(5*t for t in x[:7]) for x in W}
print('Root and extreme line OK')
