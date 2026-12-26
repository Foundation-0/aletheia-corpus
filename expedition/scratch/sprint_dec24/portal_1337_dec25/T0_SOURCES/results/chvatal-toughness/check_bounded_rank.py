"""Finite independent checks of the label cleanup and divided cut bound."""
from fractions import Fraction
from itertools import product, combinations
from math import comb
from random import Random

def partition(n):
    if not n:
        yield ()
        return
    def walk(v):
        if len(v)==n:
            yield v
        else:
            for i in range(max(v)+2):
                yield from walk(v+(i,))
    yield from walk((0,))

def connected(n, edges):
    a=list(range(n))
    def find(i):
        while a[i]!=i:
            i=a[i]
        return i
    for u,v in edges:
        a[find(u)]=find(v)
    return len({find(i) for i in range(n)})==1

def rainbow(n, by_label):
    for pairs in product(*(tuple(set(e))+(None,) for e in by_label)):
        chosen=tuple(e for e in pairs if e is not None)
        if len(chosen)!=2*(n-1): continue
        indices=set(range(len(chosen)))
        for t in combinations(range(len(chosen)),n-1):
            if connected(n,[chosen[i] for i in t]) and connected(n,[chosen[i] for i in indices-set(t)]):
                return True
    return False

def main():
    rng=Random(45458)
    accepted=0
    for case in range(280):
        d=rng.choice((2,3,4))
        if case%2:
            packed=[]
            for _ in range(4):
                perm=rng.sample(range(d),d)
                packed.extend((perm[j],perm[rng.randrange(j)]) for j in range(1,d))
            rng.shuffle(packed)
            by_label=[packed[j:j+2] for j in range(0,len(packed),2)]
        else:
            by_label=[tuple(tuple(rng.sample(range(d),2)) for _ in range(rng.randint(1,3)))
                      for _ in range(rng.randint(1,2*d))]
        criterion=all(sum(any(q[u]!=q[v] for u,v in opts) for opts in by_label)>=2*max(q) for q in partition(d))
        assert rainbow(d,by_label)==criterion,(d,by_label)
        if case%2: assert criterion
        accepted+=criterion
    checked=0
    for _ in range(180):
        d=rng.randint(2,6)
        rr=rng.randint(2,d)
        cap=comb(rr,2)
        t=6*cap
        D=set(rng.sample(range(d),rng.randrange(d)))
        kept=[u for u in range(d) if u not in D]
        p=rng.choice(list(partition(len(kept))))
        color=dict(zip(kept,p))
        edges=[tuple(rng.sample(range(d),rng.randint(1,rr))) for _ in range(rng.randint(1,25))]
        x=sum(len({color[u] for u in e if u in color})>1 for e in edges)
        q=sum((Fraction(sum(u in color and v in color and color[u]!=color[v] for u,v in combinations(e,2)),comb(len(e),2))
               for e in edges if len(e)>=2),Fraction(0))
        assert cap*q>=x
        n=len(set(p))
        m=max(0,t*n-x)
        assert 6*n-q<=Fraction(6*m,t)
        checked+=1
    print(f"Checked 280 label-partition criteria ({accepted} positive) and {checked} rational split-cut inequalities.")

if __name__=="__main__":
    main()
