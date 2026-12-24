from fractions import Fraction
from itertools import combinations, product

# EXACT ANALYSIS OF CROSS-INTERSECTING PAIRS (A, B) ON [5]!!
# A maximal cross-intersecting pair (A, B) on [5] consists of an upward-closed family A
# and its blocker (transversal family) B = { S subset [5] : S hits every T in A }!
# Wait: A and B are cross-intersecting <=> B subset Blocker(A)!
# Since B is upward-closed, we only need minimal sets min(A) and min(B) = minimal transversals of min(A)!
# HOW MANY upward-closed families A exist on [5]?!
# Dedekind number M(5) = 7,581 (actually only ~210 isomorphism classes up to S_5!!)!
# Let's check for EVERY monotone Boolean function (antichain) on [5] up to S_5, OR even simpler:
# First check our specific questions!
# Q1: Does there exist a cross-intersecting pair (mu_1, mu_2) on [5] with ALL marginals <= 1/2?!
#     Wait: if mu_1 has all marginals <= 1/2 and mu_2 has all marginals <= 1/2,
#     by symmetrizing over S_5, mu_1 is supported on sets of sizes s_1..s_m,
#     and wait: symmetrizing breaks cross-intersecting! So we MUST check asymmetric antichains on [5]!
# Let's enumerate ALL antichains on [5] up to S_5 symmetry (only 210 of them!!)!

from itertools import permutations
perms5 = list(permutations(range(5)))

def canon_family(fam):
    # fam: frozenset of bitmasks in 0..31
    best = None
    for p in perms5:
        mapped = []
        for s in fam:
            ns = 0
            for i in range(5):
                if (s >> i) & 1:
                    ns |= (1 << p[i])
            mapped.append(ns)
        mapped.sort()
        t = tuple(mapped)
        if best is None or t < best:
            best = t
    return best

def minimal_transversals(antichain):
    # All inclusion-minimal subsets of [5] hitting every set in antichain
    # Wait: if antichain is empty or contains 0, trivial
    if not antichain or 0 in antichain:
        return ()
    hits = [s for s in range(1, 32) if all((s & a) != 0 for a in antichain)]
    hits.sort(key=lambda x: x.bit_count())
    mins = []
    for s in hits:
        if not any((m & s) == m for m in mins):
            mins.append(s)
    return tuple(mins)

# Exact simplex for packing LP on [5]: max sum p_i s.t. A p <= b, p >= 0 (feasible iff >= 1)
def simplex_5(min_sets, b):
    for bj in b:
        if bj < 0:
            return False
    m = len(min_sets)
    if m == 0:
        return False
    ncols = m + 5
    tab = []
    for j in range(5):
        row = [Fraction(1 if ((min_sets[i] >> j) & 1) else 0) for i in range(m)]
        row += [Fraction(1 if k == j else 0) for k in range(5)]
        row.append(b[j])
        tab.append(row)
    obj = [Fraction(-1) for _ in range(m)] + [Fraction(0)] * 6
    tab.append(obj)
    basis = [m + j for j in range(5)]
    for _ in range(100):
        enter = -1
        for c in range(ncols):
            if tab[5][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(5):
            a = tab[r][enter]
            if a > 0:
                ratio = tab[r][ncols] / a
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    leave = r
                    best_ratio = ratio
        if leave == -1:
            return True
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(6):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(ncols + 1)]
        basis[leave] = enter
        if tab[5][ncols] >= 1:
            return True
    return tab[5][ncols] >= 1

# Generate ALL isomorphism classes of non-trivial antichains on [5] via BFS adding elements!
seen = set()
queue = []
# Start from singletons of sizes 1..5
for s in [1, 3, 7, 15, 31]:
    c = canon_family([s])
    if c not in seen:
        seen.add(c)
        queue.append(c)

idx = 0
while idx < len(queue):
    cur = queue[idx]
    idx += 1
    # Try adding any subset s in 1..30 incomparable with all sets in cur
    for s in range(1, 31):
        ok = True
        for a in cur:
            if (a & s) == a or (a & s) == s:
                ok = False
                break
        if ok:
            nxt = canon_family(list(cur) + [s])
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)

print(f"Total S_5-inequivalent non-trivial antichains on [5]: {len(queue)}")

# Build all (A, Blocker(A)) pairs (dedup up to swapping A, B)
pairs_ab = []
for A in queue:
    B = minimal_transversals(A)
    pairs_ab.append((A, B))

# TEST 1: Does ANY (A, B) admit p = q = (1/2, 1/2, 1/2, 1/2, 1/2)?
half = [Fraction(1, 2)] * 5
hits_half = []
for A, B in pairs_ab:
    if simplex_5(A, half) and simplex_5(B, half):
        hits_half.append((A, B))
print(f"Cross-intersecting pairs feasible at p = q = (1/2)^5: {len(hits_half)}")

# TEST 2: Find the EXACT minimum c such that SOME (A, B) is feasible at p = q = (c)^5!
# Wait: for p = (a)^5 and q = (1-a)^5, check EVERY a in [0, 1] (grid denom 20)!
print("\n=== For 5 identical profiles (a, 1-a) on E1 cup E2: which a are KILLED? ===")
for num in range(1, 20):
    a = Fraction(num, 20)
    p_vec = [1 - a] * 5
    q_vec = [a] * 5
    killed_by = None
    for A, B in pairs_ab:
        if simplex_5(A, p_vec) and simplex_5(B, q_vec):
            killed_by = (A, B)
            break
    print(f"  a = {str(a):>5s} ({float(a):.2f}): {'KILLED' if killed_by else 'SURVIVES!'}")

# TEST 3: Check 2-profile families {a_L, a_R} on E1 cup E2 against ALL 210 cross-intersecting pairs!
# What is the MAXIMUM tau of a bipartite hypergraph H_0 on E1 cup E2 (w1 = w2 = 1) satisfying
# ONLY bipartite P(5, (1, 1))?!
# Recall tau = min(1 - a_1, a_p, min_m (1 - (a_{m+1} - a_m)))!
# Wait: if a_1 = 0 (E_2) and a_p = 1 (E_1) are included? Even without them, check what profiles survive!
# Wait: FIRST check: for a SINGLE pair (a_L, a_R), with m copies of a_L and 5-m copies of a_R,
# which pairs (a_L, a_R) SURVIVE all 210 cross-intersecting pairs?!
# Note: in our 2-class hypergraph with E1, E2 ALREADY present (a=0, a=1), to get tau > c we need:
#   a_1 <= 1 - c, a_p >= c, and every consecutive gap <= 1 - c!
# Wait: let's check which singletons a survive (0.50 ALREADY SURVIVES? Let's see!).
print("\n=== Checking max tau of bipartite P(5,(1,1)) 2-class hypergraph on E1 cup E2 ===")
# For each pair (a_L, a_R) in grid denom 12 (0/12 .. 12/12), check if (a_L, a_R) is killed!
grid = [Fraction(i, 12) for i in range(0, 13)]
# First filter grid to profiles that survive 5 copies of themselves:
self_ok = []
for a in grid:
    p_vec = [1 - a] * 5
    q_vec = [a] * 5
    if not any(simplex_5(A, p_vec) and simplex_5(B, q_vec) for A, B in pairs_ab):
        self_ok.append(a)
print("Self-surviving profiles (denom 12):", [str(x) for x in self_ok])

# Now check pairwise compatibility on self_ok!
compat = {}
for i, aL in enumerate(self_ok):
    for j, aR in enumerate(self_ok):
        if j <= i:
            continue
        killed = False
        # Check m copies of aL, 5-m copies of aR (m=1..4) across all subsets of [5] of size m
        for m in range(1, 5):
            for L_idx in combinations(range(5), m):
                L_set = set(L_idx)
                p_vec = [1 - aL if e in L_set else 1 - aR for e in range(5)]
                q_vec = [aL if e in L_set else aR for e in range(5)]
                for A, B in pairs_ab:
                    if simplex_5(A, p_vec) and simplex_5(B, q_vec):
                        killed = True
                        break
                if killed:
                    break
            if killed:
                break
        compat[(aL, aR)] = not killed
        if not killed:
            print(f"  COMPATIBLE pair: ({aL}, {aR}), gap = {aR - aL}, 1-gap = {1 - (aR - aL)}")
