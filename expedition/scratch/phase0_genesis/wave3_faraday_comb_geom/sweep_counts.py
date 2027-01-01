"""Exact labeled counts for all binary relations, including arbitrary loops."""
from collections import Counter
from functools import cache
from math import factorial as fact, gcd, prod

@cache
def stirling(n,k):
    if k==0 or k>n: return int(n==k)
    return stirling(n-1,k-1)+k*stirling(n-1,k)

def types(n,lo=1):
    if not n: yield ()
    for t in range(lo,n+1):
        for suffix in types(n-t,t): yield (t,)+suffix

def count(n,loops):
    # Twin-free quotient on k labeled blocks; the loopless case forces each
    # block's internal rectangle to be empty. All ordered cross pairs are free.
    total=lambda k: 2**(k*(k-1+loops))
    twin_free=[0]
    for k in range(1,n+1):
        twin_free.append(total(k)-sum(stirling(k,l)*twin_free[l] for l in range(1,k)))
    seen=hits=actors=perms=full=0
    for p in types(n):
        k=len(p)
        numerator=fact(n)//prod(fact(v) for v in Counter(p).values())
        partitions=numerator//prod(map(fact,p))
        matrices=partitions*twin_free[k]
        choices=prod(sum(stirling(t,b) for b in range(min(t,3),t+1)) for t in p)
        assert (choices>1)==(max(p)>=4)
        seen+=matrices
        hits+=matrices*(choices>1)
        actors+=matrices*(choices-1)
        # Same integer partition as a permutation's cycle type.
        multiplicity=numerator//prod(p)
        orbits=sum(gcd(x,y) for x in p for y in p)-(1-loops)*k
        perms+=multiplicity
        full+=multiplicity*(2**orbits)
    assert seen==total(n) and perms==fact(n) and full%fact(n)==0
    return seen,hits,actors,full-seen

print('loops n matrices reduced_hits reduced_nonidentity full_nonidentity')
for loops in (1,0):
    rows=[]
    for n in range(1,9):
        result=count(n,loops)
        rows.append(result)
        print(loops,n,*result)
        if n==4: assert result[1:3]==(1+loops,6*(1+loops))
    totals=tuple(map(sum,zip(*rows)))
    if loops: assert totals==(18447307092416070162,2336529778,14125835622,31797957757784020)
    print(loops,'all',*totals)
