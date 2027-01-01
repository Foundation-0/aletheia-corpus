"""Smith exponents and the full 5-primary test for ternary rank at most four."""
from itertools import product, combinations
from collections import Counter

def smith(a):  # nonzero factors via unimodular operations, exact integers
    factors=[]
    while any(map(any,a)):
        _,i,j=min((abs(x),i,j) for i,r in enumerate(a) for j,x in enumerate(r) if x)
        a[i],a[0]=a[0],a[i]
        for r in a: r[0],r[j]=r[j],r[0]
        p=a[0][0]
        for i,r in enumerate(a[1:],1):
            if r[0]:
                q=r[0]//p
                a[i]=[x-q*y for x,y in zip(r,a[0])]
        if any(r[0] for r in a[1:]): continue
        if any(x%p for x in a[0]):
            a=list(map(list,zip(*a)))
            continue
        for r in a[1:]:
            if any(x%p for x in r):
                a[0]=[x+y for x,y in zip(a[0],r)]
                break
        else:  # p divides the remaining matrix, first row clears by columns
            factors.append(abs(p))
            a=[r[1:] for r in a[1:]]
    return tuple(factors)

def predicts_five(a):
    n=len(a)
    if 4<=n<=6 and all(r.count(0)==1 for r in a):
        return sum(a[i][j]*a[j][k]*a[k][i] for i,j,k in combinations(range(n),3))==0
    if n!=8 or any(r.count(0)!=3 for r in a): return False
    seen={0}  # connected 2-regular complement
    for _ in range(7): seen|={j for i in seen for j,x in enumerate(a[i]) if not x}
    return len(seen)==8

if __name__=='__main__':
    counts,hits=Counter(),Counter()
    for t in (1,-1):
        def form(x,y): return (sum(i*j for i,j in zip(x,y))+(t-1)*x[3]*y[3]+1)%3-1
        points=[x for x in product(range(3),repeat=4) if next(filter(bool,x),0)==1 and not form(x,x)]
        assert len(points)==(16 if t==1 else 10)
        gram={x:{y:form(x,y) for y in points} for x in points}
        for n in range(len(points)+1):
            for subset in combinations(points,n):
                a=[[gram[x][y] for x in subset] for y in subset]
                d=smith([r[:] for r in a])
                assert sum(x%3!=0 for x in d)<=4
                counts[d[-1] if d else 1]+=1
                fives=[x for x in d if x%5==0]
                assert bool(fives)==predicts_five(a) and len(fives)<=1
                if fives: hits[n]+=1
    assert counts.total()==66560
    print('Smith exponents',dict(sorted(counts.items())), '5-torsion by size',dict(sorted(hits.items())))
    assert set(counts)=={1,2,3,5,6,9,12,15,18} and hits=={4:180,5:72,6:180,8:72}
    bad=[[0,-1,1,1,1],[-1,0,1,1,-1],[1,1,0,1,0],[1,1,1,0,0],[1,-1,0,0,0]]
    assert not predicts_five(bad) and smith(bad)==(1,1,1,1,10)
