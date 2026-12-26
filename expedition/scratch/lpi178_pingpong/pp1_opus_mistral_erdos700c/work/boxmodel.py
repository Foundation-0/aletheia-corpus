"""Digit-box random model for n/f(n), squarefree n.
T_p(n) = prod (d_i+1) = |Sigma_p(n)|.  Model: Sigma_p behave like independent random sets of density T_p/(n+1).
E(S) = (n+1) * prod_{p in S} T_p/(n+1)  ~ expected size of the common intersection.
Prediction: n/f(n) ≈ max{ prod S : E(S) >= 2 + theta }  (the elements 0,n are always present).
We report the model's best prod S with E(S)>=3 and compare to the exact value.
Also kappa_p(n) := 1 - log T_p / log(n+1)  ('digit cost'), E(S) = (n+1)^{1 - sum kappa}.
"""
import sys, itertools
from math import log, prod
from codom import digits, primerange

def T(n, p): return prod(d+1 for d in digits(n, p))

def model(n, ps, thresh=3.0):
    kap = {p: 1 - log(T(n, p))/log(n+1) for p in ps}
    best, bestS = max(ps), (max(ps),)
    # branch: subsets sorted by product, prune by sum kappa
    ps_sorted = sorted(ps, key=lambda p: -log(p)/kap[p])
    budget = 1 - log(thresh)/log(n+1)
    def rec(i, s, S, pr):
        nonlocal best, bestS
        if pr > best: best, bestS = pr, tuple(sorted(S))
        for j in range(i, len(ps_sorted)):
            p = ps_sorted[j]
            if s + kap[p] <= budget:
                rec(j+1, s+kap[p], S+[p], pr*p)
    rec(0, 0.0, [], 1)
    return best, bestS, kap

if __name__ == "__main__":
    import re
    for line in open(sys.argv[1]):
        m = re.search(r"y=\s*(\d+).*n/f=(\d+) S=\(([^)]*)\)", line)
        if not m: continue
        y = int(m.group(1)); ex = int(m.group(2))
        ps = primerange(2, y+1); n = prod(ps)
        b, S, kap = model(n, ps)
        print(f"y={y:3d} exact n/f={ex:>9d}  model={b:>9d} S_model={S}  log(exact)/log(model)={log(ex)/log(b):.3f}")
