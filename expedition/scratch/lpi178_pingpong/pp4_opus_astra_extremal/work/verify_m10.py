"""Independent exact verifier for the 10-row law (k=5) and the general-k lower bound.
Pure stdlib; ints only; no floats; no bare assert. Reads work/k5_seeds.json."""
import json, sys, itertools
from math import comb
def fail(msg): print("FAIL:", msg); sys.exit(1)
def codegrees(k, cols):
    R = 2*k; n = len(cols); out = []
    for i, j in itertools.combinations(range(R), 2):
        red = sum(1 for c in cols if i in c and j in c)
        blue = sum(1 for c in cols if i not in c and j not in c)
        out += [red, blue]
    return out
def lower_bound(k, n, t):
    """General-k lower bound (Lemmas 1-6 of ROUND1_A.md), computed from scratch."""
    N = 2*k*(2*k-1); K = k*(k-1); q, s = divmod(n*K, N)
    f = lambda x: comb(x, t) if x >= 0 else 0
    best = N*f(q) + s*(f(q+1)-f(q))           # plain (D>=s, Z>=D)
    if n % 2 == 1 and q >= 1:
        P = 4*k-2; j = ((n % P)-1)//4 if (n % P) % 4 == 1 else None
        par = 1 if (j is not None and k % 2 == 1 and j % 2 == 1) else 0
        # centre q: Z >= ceil((K+s)/2) (+ parity bump when tight case is excluded)
        Z = max(s, -(-(K+s)//2) + (par if s < K else 0))
        d2 = f(q+1)-2*f(q)+f(q-1); best = max(best, N*f(q)+(f(q)-f(q-1))*s+d2*Z)
        # centre q+1: D' = s-N, Y >= ceil((K+D')/2)
        Dp = s-N; Y = max(0, -(-(K+Dp)//2) + (par if s > N-K else 0))
        d2b = f(q+2)-2*f(q+1)+f(q); best = max(best, N*f(q+1)+(f(q+1)-f(q))*Dp+d2b*Y)
    return best
def law(k, n, t):
    N = 2*k*(2*k-1); K = k*(k-1); q, s = divmod(n*K, N); P = 4*k-2
    base = N*comb(q, t)+s*comb(q, t-1)
    if n % 2 == 0 or (n % P) % 4 != 1: return base
    j = ((n % P)-1)//4
    if not 1 <= j <= k-2: return base
    c = 2*(-(-k*min(j, k-1-j)//2))
    return base + c*(comb(q-1, t-2) if s < K else comb(q, t-2))
data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "work/k5_seeds.json"))
k = data["k"]; block = [tuple(map(int, c)) for c in data["block"]]
bc = codegrees(k, block)
if len(set(bc)) != 1: fail("block not uniform")
lam = bc[0]; P = len(block)
seeds = {int(n): [tuple(map(int, c)) for c in cols] for n, cols in data["seeds"].items()}
lo = min(seeds); checked = 0
for n in range(lo, lo+8*P):
    m, rr = divmod(n-lo, P); cols = seeds[lo+rr] + block*m
    if len(cols) != n: fail(("length", n))
    if any(len(c) != k for c in cols): fail(("unbalanced column", n))
    v = codegrees(k, cols)
    for t in range(2, n//2+3):
        a = sum(comb(x, t) for x in v); L = law(k, n, t); B = lower_bound(k, n, t)
        if not (a == L == B): fail((n, t, a, L, B))
        checked += 1
# negative control 1: dropping the parity bump makes the formula strictly smaller than the bound
for n in (23, 31, 41, 49):
    N = 90; K = 20; q, s = divmod(n*K, N)
    plainrelax = N*comb(q, 2)+s*comb(q, 1)+(k*1)*(comb(q-1, 0) if s < K else comb(q, 0))
    if not plainrelax < lower_bound(k, n, 2): fail(("parity bump inactive", n))
# negative control 2: a one-bit perturbation of the block breaks uniformity
bad = [tuple(sorted(set(block[0]) ^ {block[0][0], (max(set(range(2*k))-set(block[0])))}))] + block[1:]
if len(set(codegrees(k, bad))) == 1: fail("perturbed block still uniform")
print(f"OK k={k}: block P={P} lambda={lam}; {checked} (n,t) pairs exact: cost == law == lower bound")
