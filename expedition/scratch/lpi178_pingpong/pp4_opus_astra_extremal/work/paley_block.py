"""Paley period blocks: for prime p=2k-1, the 4k-2 balanced columns
   p≡1 (4): {inf}∪(Q+a), {a}∪(Q+a)        p≡3 (4): {inf}∪(Q+a), complement-in-Z_p of (Q+a)
   give red AND blue codegree exactly k-1 on every row pair. Exact int check, no asserts."""
import sys, itertools
def block(p):
    Q={(x*x)%p for x in range(1,p)}; INF=p
    cols=[frozenset({INF}|{(x+a)%p for x in Q}) for a in range(p)]
    if p%4==1: cols+=[frozenset({a}|{(x+a)%p for x in Q}) for a in range(p)]
    else:      cols+=[frozenset(set(range(p))-{(x+a)%p for x in Q}) for a in range(p)]
    return cols
def uniform(p):
    k=(p+1)//2; cols=block(p)
    if any(len(c)!=k for c in cols) or len(cols)!=4*k-2: return False
    for i,j in itertools.combinations(range(p+1),2):
        R=sum(1 for c in cols if i in c and j in c); B=sum(1 for c in cols if i not in c and j not in c)
        if R!=k-1 or B!=k-1: return False
    return True
if __name__=="__main__":
    ps=[p for p in range(3,int(sys.argv[1]) if len(sys.argv)>1 else 120) if all(p%d for d in range(2,p))]
    bad=[p for p in ps if not uniform(p)]
    print("Paley blocks uniform for primes", ps[0],"..",ps[-1], "FAILURES:",bad if bad else "none")
