import sys
from itertools import combinations, product
from fractions import Fraction

# Part 1: Enumerate ALL maximal intersecting families on [r] for small r,
# and test our exact polytope criterion on 2-class and 3-class continuous hypergraphs!
# First, let's check: how many isomorphism classes of maximal intersecting families on [r]?
# Even better, for r=7, let's test the key families (stars, majority, Fano, (6,1), etc.)
# AND check discrete hypergraphs directly!

def has_p_r_2_bitmasks(edge_masks, r, num_vertices):
    # edge_masks: list of int bitmasks over num_vertices vertices (1 = vertex in edge)
    # Wait: P(r,2) means every <= r edges have a 2-transversal.
    # Equivalently, for every r-tuple of edges (or r distinct edges if >= r),
    # there exist u, v in [0, num_vertices) such that (u in E or v in E) for all E in tuple.
    # Precompute pair coverage mask: for each pair (u, v), which edges it hits.
    m = len(edge_masks)
    if m == 0:
        return True
    # vertex_hits[u] = bitmask of edges containing u
    vhits = [0] * num_vertices
    for ei, em in enumerate(edge_masks):
        x = em
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            vhits[u] |= (1 << ei)
            x ^= lsb
    pair_hits = set()
    for u in range(num_vertices):
        for v in range(u, num_vertices):
            pair_hits.add(vhits[u] | vhits[v])
    pair_hits = list(pair_hits)
    # Check if every r-subset of edges is a subset of some mask in pair_hits
    if m < r:
        full = (1 << m) - 1
        return any((ph & full) == full for ph in pair_hits)
    for comb in combinations(range(m), r):
        need = 0
        for ei in comb:
            need |= (1 << ei)
        if not any((ph & need) == need for ph in pair_hits):
            return False, comb
    return True, None

# Let's check the EXACT maximum tau of K_N^(k) = ([N] choose k) with P(7, 2)!
# A complete hypergraph ([N] choose k) has P(7, 2) iff there is NO intersecting family
# (as a multiset of N subsets of [7]) where every element of [7] appears exactly N - k times!
# Let's compute the exact threshold N_max(k, 7) for k = 1..20!

def can_violate_complete(N, k, r=7):
    # Does there exist a multiset of N sets S_1, ..., S_N in 2^[r], pairwise intersecting,
    # such that each j in [r] lies in exactly d = N - k of the sets?
    d = N - k
    if d <= 0:
        return False
    # Necessary condition: d >= ceil(gamma(r) * N)? Not quite for discrete, let's check exact!
    # Wait: if d >= ceil(N/2), star {1} fails regularity unless we add other elements,
    # wait: for r=7, if d >= (3*N + 6)//7? Let's check!
    # Actually, let's test via exact backtracking over maximal intersecting families, or just
    # check Fano / star / 2-set families!
    # Wait: let's check if ANY intersecting multiset of size N has all degrees == d.
    # For N <= 25, we can check if there is an intersecting family F of subsets of [7]
    # and integer counts c_S >= 0 summing to N with sum_{S ni j} c_S = d.
    # Notice: adding elements to S ONLY INCREASES degrees and preserves intersecting!
    # Wait: we want EXACT degree d, NOT >= d!
    # If sum_{S ni j} c_S >= d and every S is intersecting, can we shrink sets to hit EXACTLY d?
    # NO! Shrinking a set might break intersecting!
    # Wait: we can ALWAYS shrink ONLY sets of size >= 4? Not necessarily.
    # Still, if S_v = missed edges of v, we MUST have EXACTLY d = N - k per edge j!
    return None

# Instead, let's test the CONTINUOUS 2-CLASS and 3-CLASS polytope problem!
# First, let's generate ALL maximal intersecting families on [7] up to S_7?
# Wait: how fast can we generate ALL minimal intersecting bases (or maximal intersecting families) on [7]?
# Let's generate ALL intersecting families on [5] and [6] first, and key families on [7].
# Actually, how many maximal intersecting families on [7] exist?
# Let's check by generating canonical representatives on [5], [6], [7] or using a fast exact solver!

# Wait: for a fixed set of M classes with target missing-vectors b[0], ..., b[M-1] in Q^7 (normalized to [0,1]^7),
# we want to know if there exists an intersecting family F and probability distributions p_i on F
# such that E_{p_i}[1_S] = b[i] for all i = 0..M-1!
# Wait: since we can check whether a single maximal intersecting family M works by LP (simplex in Fraction),
# let's FIRST check the "TWO DISJOINT CLICKS / TWO PROFILES / N PROFILES" on M=2 classes
# using the 30 known symmetry classes of maximal intersecting families on [7] (let's generate a rich set!).

def generate_mifs_on_r(r):
    # For r=5,6 we can enumerate all; for r=7 let's generate via threshold / weighted majority / Fano /
    # projective / composition / random greedy extensions!
    all_sets = list(range(1, 1 << r))
    full = (1 << r) - 1
    # Canonical pairs {S, full^S} with S < full^S
    pairs = [(s, full ^ s) for s in range(1 << (r - 1))]
    # Let's find all MIFs for r <= 5 directly
    if r <= 5:
        mifs = []
        # Backtrack on upward-closed MIFs
        # Maintain forced_in (bitmask of sets? Better: list of minimal elements)
        def bt(idx, current_in):
            if idx == len(pairs):
                mifs.append(frozenset(current_in))
                return
            a, b = pairs[idx]
            # Wait: a=0 (empty set) can never be in, so full is forced in
            for choice, other in ((a, b), (b, a)):
                if choice == 0:
                    continue
                # Check if choice intersects all sets in current_in
                ok = True
                for s in current_in:
                    if (s & choice) == 0:
                        ok = False
                        break
                if ok:
                    current_in.append(choice)
                    bt(idx + 1, current_in)
                    current_in.pop()
        bt(0, [])
        return mifs
    return []

mifs5 = generate_mifs_on_r(5)
print(f"r=5 total MIFs: {len(mifs5)}")

# For r=7, let's test the EXACT discrete search for hypergraphs with P(7, 2) and tau > 3/4 * k!
# Wait: look at k = 4, 5, 6, 7, 8!
# Known from FKW99:
#   f(4, 7) >= 4
#   f(5, 7) = 5
#   f(8, 7) >= 7
#   f(9, 7) = 8
# What about k = 4? Can a 4-uniform hypergraph with P(7,2) have tau = 5?!
# Wait: k=4, tau=5 would be 5/4 = 1.25 > 1!
# Wait: f(k, 6) = k! Since P(7, 2) => P(6, 2), f(k, 7) <= f(k, 6) = k ALWAYS!
# WHOA! So f(4, 7) <= 4 => f(4, 7) = 4, and f(5, 7) <= 5 => f(5, 7) = 5!
# What about k = 6? f(6, 7) <= 6! What is the lower bound for k = 6?
# Check ([10] choose 6): N=10, k=6, d=4. 4/10 = 0.4 < 3/7 = 0.42857!
# So ([10] choose 6) has P(7, 2) and tau = 5!
# Can ([11] choose 6) have P(7, 2)? N=11, k=6, d=5, 5/11 = 0.4545 > 3/7!
# Let's check if 11 vertices with d=5 on [7] can form an intersecting multiset!
# Take 7 Fano lines (degree 3 each) + 4 more sets covering each of [7] twice (total size 14):
# e.g. 2 copies of {1,2,3,4} and 2 copies of {4,5,6,7} ->Wait: 4 has degree 4, others 2!
# Better: {1,2,3,4}, {1,5,6,7}, {2,3,5,6}, {4,7,...}: wait, 4 sets of sizes 4,4,3,3 (sum 14)!
# Take {1,2,3,4}, {1,2,5,6}, {3,4,5,7}, {6,7,1}? No, {1,2,3,4} & {6,7,1} intersect,
# wait: {1,2,3,4}, {1,5,6,7}, {2,3,5,7}, {4,6,?} -> degrees:
# 1:2, 2:2, 3:2, 4:2, 5:2, 6:2, 7:2! Total = 14!
# Let's check if 4 pairwise-intersecting sets on [7] can cover every element TWICE (2-regular)!
# Wait: if 4 sets cover each of 7 elements twice, sum of sizes = 14, so sizes can be 4,4,3,3!
# Actually, ANY 4 sets of size 4,4,3,3: wait, do they ALSO have to intersect all 7 Fano lines?
# A set of size 4 ALWAYS intersects every Fano line? NO! The complement of a Fano line has size 4 and misses that line!
# So each of the 4 sets just needs to NOT be a complement of a Fano line (and size 3 sets MUST BE Fano lines!).
# Let's check!

fano_lines = [
    0b0000111, # {1,2,3}
    0b0011001, # {1,4,5}
    0b1100001, # {1,6,7}
    0b0101010, # {2,4,6}
    0b1010010, # {2,5,7}
    0b1001100, # {3,4,7}
    0b0110100, # {3,5,6}
]
# Verify Fano lines are pairwise intersecting and 3-regular
for a in fano_lines:
    for b in fano_lines:
        if (a & b) == 0:
            raise RuntimeError("Fano broken")
for j in range(7):
    cnt = sum(1 for a in fano_lines if (a >> j) & 1)
    if cnt != 3:
        raise RuntimeError(f"Fano deg broken at {j}: {cnt}")
print("Fano lines verified.")

# Check for N=11, d=5: can we find 4 sets hitting all fano_lines, pairwise intersecting, 2-regular?
# Wait: the upward closure of fano_lines is a maximal intersecting family M_Fano!
m_fano = [s for s in range(1, 128) if all((s & fl) != 0 for fl in fano_lines)]
print(f"|M_Fano| = {len(m_fano)}") # must be 64!

# Check for each (N, k) whether M_Fano can produce an N-vertex multiset with exact degree d = N - k!
# Using simple DP/BFS over degree vectors? No, for d <= 8, just check Fano-symmetric or small backtracking!
def check_m_fano_violation(N, d):
    # Can we pick N elements (with repetition) from m_fano so every bit 0..6 has count == d?
    # First check: we only need minimal sets or sets of size <= 7; actually m_fano has 64 sets.
    # Let's use quick randomized / greedy or exact ILP-free check for small N!
    # Wait: if we subtract q copies of all 7 fano_lines, we reduce (N, d) -> (N - 7q, d - 3q)!
    # That handles large N instantly if remainder is solvable!
    # For small N <= 12, let's check directly with DFS + pruning.
    # Order m_fano by popcount
    sets_by_size = sorted(m_fano, key=lambda x: x.bit_count())
    # Only sets of size <= 7*d - 3*(N-1) can ever be used, since min set size in m_fano is 3!
    if 7 * d < 3 * N:
        return None
    # Wait: try subtracting q = min(N//7, d//3) - 1 copies of Fano? Not always optimal, so let's check small (N, d)!
    # Better: check ALL pairs (n_rem, d_rem) with n_rem <= 14!
    pass

# Let's check small (N, d) directly using DFS on m_fano!
def find_m_fano_multiset(N, d):
    if 7 * d < 3 * N or d > N:
        return None
    # DFS over counts: actually we want to pick N sets (non-decreasing index) from m_fano
    # to hit target (d,d,d,d,d,d,d).
    # Precompute bit tuples
    cand = sorted(m_fano, key=lambda x: (x.bit_count(), x))
    total_bits = 7 * d
    # Check if achievable with sizes 3 and 4 only first (fast!)
    cand34 = [s for s in cand if s.bit_count() <= 4]
    def dfs(rem_n, rem_deg, start_idx, chosen, pool):
        rem_bits = sum(rem_deg)
        if rem_n == 0:
            return chosen if rem_bits == 0 else None
        if rem_bits < 3 * rem_n or rem_bits > 7 * rem_n:
            return None
        if max(rem_deg) > rem_n:
            return None
        # Also if min(rem_deg) == 0, any set with that bit is forbidden
        for i in range(start_idx, len(pool)):
            s = pool[i]
            # Check if s fits in rem_deg
            ok = True
            for j in range(7):
                if ((s >> j) & 1) and rem_deg[j] == 0:
                    ok = False
                    break
            if not ok:
                continue
            nxt = [rem_deg[j] - ((s >> j) & 1) for j in range(7)]
            res = dfs(rem_n - 1, nxt, i, chosen + [s], pool)
            if res is not None:
                return res
        return None
    res = dfs(N, [d]*7, 0, [], cand34)
    if res is not None:
        return res
    return dfs(N, [d]*7, 0, [], cand)

for k in range(3, 13):
    # Find largest N such that ([N] choose k) has NO M_Fano violation!
    for N in range(k + 1, 2*k + 1):
        d = N - k
        if N <= 17:
            sol = find_m_fano_multiset(N, d)
            if sol is not None:
                print(f"k={k}: N={N} (tau={N-k+1}) VIOLATED by M_Fano! sizes={[s.bit_count() for s in sol]}")
                break
            else:
                print(f"k={k}: N={N} (tau={N-k+1}, d={d}) OK against M_Fano")
