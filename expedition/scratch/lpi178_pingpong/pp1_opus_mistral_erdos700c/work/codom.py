"""Co-dominability engine for Erdős #700.
For n and prime p | n, Sigma_p(n) = {k in [0,n] : base-p digits of k <= those of n} (Lucas: p ∤ C(n,k)).
For squarefree n:  n/f(n) = max{ prod(S) : S ⊆ primes(n), Sigma_S := ∩_{p∈S} Sigma_p ∋ some k with 0<k<n }.
Smallest common element >= x found by leapfrogging exact digit-box successors.
"""
import sys
from math import prod, log

def factorint(n):
    F={}; p=2
    while p*p<=n:
        while n%p==0: F[p]=F.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1: F[n]=F.get(n,0)+1
    return F
def primerange(a,b):
    return [q for q in range(max(a,2),b) if all(q%r for r in range(2,int(q**.5)+1))]

def digits(n, p):
    d = []
    while n:
        d.append(n % p); n //= p
    return d  # little-endian

def succ(x, p, D):
    """smallest y >= x with y ≼_p n (D = little-endian digits of n); None if none (y>n)."""
    L = len(D)
    xd = digits(x, p)
    if len(xd) > L: return None
    xd += [0]*(L-len(xd))
    # scan from top; find first position (from top) where xd[i] > D[i]
    bad = None
    for i in range(L-1, -1, -1):
        if xd[i] > D[i]:
            bad = i; break
    if bad is None:
        return x
    # need to increase at a position j > bad where xd[j] < D[j], take the lowest such j
    for j in range(bad+1, L):
        if xd[j] < D[j]:
            y = 0
            for i in range(L-1, j, -1): y = y*p + xd[i]
            y = y*p + xd[j] + 1
            y *= p**j
            return y
    return None

def common_min(n, S, start=1, maxsteps=10**7):
    """smallest k >= start in ∩_{p in S} Sigma_p(n); returns (k or None, steps)."""
    Ds = {p: digits(n, p) for p in S}
    x = start; steps = 0
    while steps < maxsteps:
        moved = False
        for p in S:
            y = succ(x, p, Ds[p]); steps += 1
            if y is None: return None, steps
            if y != x: x = y; moved = True
        if not moved: return x, steps
    raise RuntimeError("maxsteps")

def codominable(n, S):
    k, st = common_min(n, S, 1)
    return (k is not None and k < n), k

def nf_squarefree(n, verbose=False):
    """exact n/f(n) for squarefree composite n via apriori over co-dominable subsets."""
    F = factorint(n); assert all(e == 1 for e in F.values())
    ps = sorted(F)
    best, bestS, bestk = max(ps), (max(ps),), max(ps)
    layer = {(p,): p for p in ps}   # singletons always co-dominable (k=p)
    good = set(layer)
    size = 1
    while layer:
        size += 1
        cand = {}
        L = sorted(layer)
        for i, A in enumerate(L):
            for B in L[i+1:]:
                if A[:-1] != B[:-1]: continue
                C = A + (B[-1],)
                if all(C[:j]+C[j+1:] in good for j in range(len(C))):
                    cand[C] = None
        layer = {}
        for C in cand:
            ok, k = codominable(n, C)
            if ok:
                layer[C] = k; good.add(C)
                if prod(C) > best: best, bestS, bestk = prod(C), C, k
    return best, bestS, bestk

if __name__ == "__main__":
    for a in sys.argv[1:]:
        n = int(a)
        b, S, k = nf_squarefree(n)
        print(n, "n/f=", b, "S=", S, "k=", k)
