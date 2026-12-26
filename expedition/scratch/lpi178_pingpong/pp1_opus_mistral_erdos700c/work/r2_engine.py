"""Round 2 (Model B): independent co-dominability checker + exact n/f(n) for
squarefree n via DFS with downward-closedness pruning.

My own succ() implementation (recursive digit DP), structurally different from
work/codom.py. Cross-validated against codom.common_min on random cases, and
every witness is checked against the LD divisibility lemma (k % prod(S) == 0)
and by direct digit comparison.

Usage:
  python3 r2_engine.py check N      # cross-validate checker vs codom on random cases
  python3 r2_engine.py nf N...      # exact n/f for each squarefree N (DFS)
  python3 r2_engine.py primorial Y  # exact n/f for y# (product of primes <= Y)
"""
import sys, os, random, itertools
from math import prod

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

def factorint(n):
    F = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            F[p] = F.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        F[n] = F.get(n, 0) + 1
    return F

def primes_upto(b):
    return [q for q in range(2, b + 1) if all(q % r for r in range(2, int(q ** .5) + 1))]

def digits_of(x, p):
    d = []
    while x:
        d.append(x % p)
        x //= p
    return d or [0]

def leq_digits(k, n, p):
    """True iff every base-p digit of k <= that of n (k <= n assumed)."""
    while k or n:
        if k % p > n % p:
            return False
        k //= p
        n //= p
    return True

def succ_mine(x, p, D):
    """smallest y >= x with y digitwise <= D (little-endian digits of n in base p).
    Recursive digit-DP formulation; returns None if none exists (y would exceed n)."""
    L = len(D)
    xd = digits_of(x, p)
    if len(xd) > L:
        return None
    xd = xd + [0] * (L - len(xd))
    # find highest position where xd violates
    bad = -1
    for i in range(L - 1, -1, -1):
        if xd[i] > D[i]:
            bad = i
            break
    if bad == -1:
        return x
    # need to increment at some j > bad with xd[j] < D[j]; choose lowest such j
    for j in range(bad + 1, L):
        if xd[j] < D[j]:
            y = 0
            for i in range(L - 1, j, -1):
                y = y * p + xd[i]
            y = y * p + (xd[j] + 1)
            y *= p ** j
            return y
    return None

def common_min_mine(n, S, start=1, cap=10 ** 8):
    """smallest k >= start in all digit boxes; leapfrog with my succ."""
    Ds = {p: digits_of(n, p) for p in S}
    x = start
    steps = 0
    while steps < cap:
        moved = False
        for p in S:
            y = succ_mine(x, p, Ds[p])
            steps += 1
            if y is None:
                return None, steps
            if y != x:
                x = y
                moved = True
        if not moved:
            return x, steps
    raise RuntimeError("cap")

def codominable_mine(n, S):
    k, st = common_min_mine(n, S, 1)
    if k is None or k >= n:
        return False, None
    # independent verification: direct digit comparison + LD divisibility
    P = prod(S)
    assert k % P == 0, (n, S, k, P)   # LD lemma must hold
    for p in S:
        assert leq_digits(k, n, p), (n, S, k, p)
    assert 0 < k < n
    return True, k

def nf_dfs(n, ps, time_budget_steps=10 ** 9):
    """exact n/f(n) for squarefree n: max prod(S) over co-dominable S.
    DFS over primes sorted descending; prune non-co-dominable nodes."""
    ps = sorted(ps, reverse=True)
    best = [max(ps), (max(ps),)]  # singleton always co-dominable (k = p)
    steps = [0]
    suffix_prod = [1] * (len(ps) + 1)
    for i in range(len(ps) - 1, -1, -1):
        suffix_prod[i] = suffix_prod[i + 1] * ps[i]

    def dfs(i, S, pr):
        steps[0] += 1
        if steps[0] > time_budget_steps:
            raise RuntimeError("step budget")
        if pr * suffix_prod[i] <= best[0]:
            return
        if i >= len(ps):
            return
        # option 1: skip ps[i]
        dfs(i + 1, S, pr)
        # option 2: take ps[i]
        S2 = S + (ps[i],)
        pr2 = pr * ps[i]
        if pr2 > best[0]:
            ok, k = codominable_mine(n, S2)
            if ok:
                if pr2 > best[0]:
                    best[0] = pr2
                    best[1] = S2
                dfs(i + 1, S2, pr2)
            # else: prune (downward closed)
        else:
            # pr2 <= best: taking ps[i] cannot improve best directly, but a
            # superset could still... no: any superset has product >= pr2 but
            # we prune by suffix bound at entry; still need to explore if
            # pr2 * suffix_prod[i+1] > best
            if pr2 * suffix_prod[i + 1] > best[0]:
                ok, k = codominable_mine(n, S2)
                if ok:
                    dfs(i + 1, S2, pr2)

    dfs(0, (), 1)
    return best[0], best[1], steps[0]

def cmd_check(N):
    from codom import common_min
    rnd = random.Random(7)
    bad = 0
    tot = 0
    for _ in range(N):
        n = rnd.randrange(100, 200000)
        F = factorint(n)
        ps = sorted(F)
        if len(ps) < 2:
            continue
        S = tuple(sorted(rnd.sample(ps, rnd.randint(1, len(ps)))))
        k1, s1 = common_min(n, S, 1)
        k2, s2 = common_min_mine(n, S, 1)
        tot += 1
        if k1 != k2:
            bad += 1
            print("MISMATCH", n, S, k1, k2)
    print(f"checker cross-validation: {tot} random (n,S), {bad} mismatches vs codom.common_min")

def cmd_nf(nums):
    for a in nums:
        n = int(a)
        F = factorint(n)
        assert all(e == 1 for e in F.values()), "not squarefree"
        ps = sorted(F)
        b, S, steps = nf_dfs(n, ps)
        print(f"n={n} n/f={b} S={S} steps={steps}", flush=True)

def cmd_primorial(Y):
    ps = primes_upto(Y)
    n = prod(ps)
    b, S, steps = nf_dfs(n, ps)
    import math
    L = math.log(n)
    print(f"y={Y} logn={L:.2f} n/f={b} S={S} steps={steps} "
          f"logR/loglog={math.log(b)/math.log(L):.3f} logR/loglog^2={math.log(b)/math.log(L)**2:.3f}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "check":
        cmd_check(int(sys.argv[2]))
    elif cmd == "nf":
        cmd_nf(sys.argv[2:])
    elif cmd == "primorial":
        for y in sys.argv[2:]:
            cmd_primorial(int(y))
