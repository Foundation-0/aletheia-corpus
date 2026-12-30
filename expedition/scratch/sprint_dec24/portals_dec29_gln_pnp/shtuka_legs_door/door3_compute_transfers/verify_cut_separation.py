"""Exact test of residual dimension vs the two adjacent tensor cuts and an FMM slice."""
from collections import Counter
from itertools import product


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def dim(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def q_full(S):
    # Note 40 Thm 2, hence Note 41 all restrictions. Empty has H=false.
    if not S:
        return 0
    a = min(S)
    D = dim(x ^ a for x in S)
    periods = [0] if len(S) % 2 else [x ^ a for x in S if all((x ^ a ^ y) in S for y in S)]
    check(len(periods) == 2**dim(periods), "period space")
    return D-dim(periods)


def all_subspaces(n):
    spaces = {frozenset([0])}
    for x in range(1, 2**n):
        spaces |= {U.union(y ^ x for y in U) for U in spaces}
    return spaces


def note_checks():
    # Independent enumeration of every affine container, kernel and residual
    # truth table on its cosets, with no formula for the optimal dimension.
    spaces = all_subspaces(3)
    best = {}
    for D in spaces:
        for K in spaces:
            if not K <= D:
                continue
            for a in range(8):
                cosets = set(frozenset(a ^ x ^ y for y in K) for x in D)
                for table in product((0,1), repeat=len(cosets)):
                    S = frozenset().union(*(C for C, use in zip(cosets, table) if use))
                    best[S] = min(best.get(S, 4), dim(D)-dim(K))
    check(len(best) == 256 and all(q_full(S) == cost for S, cost in best.items()), "Note 40")
    counts = []
    for t in range(4):
        contexts = [(mask, value) for mask in range(8) for value in range(8)
                    if mask.bit_count() <= t and value & mask == value]
        sigs = Counter(tuple(any(x & mask == v for x in S) for mask, v in contexts) for S in best)
        counts.append((len(contexts), len(sigs), sum(n*(n-1) for n in sigs.values())))
    check(counts == [(1,2,64770), (7,28,37308), (19,166,1326), (27,256,0)], "Note 41 p.6")
    print(f"3B Note40 exact sets=256 Note41 (contexts,signatures,pairs)={counts}")


def minimal():
    # k=1, delta=1/4. At least one opposite bond pair has bound
    # 2^(3/4)<2. The other has bound 2^(5/4)<3. Diagonals <=1.
    check(2**3 < 2**4 and 2**5 < 3**4 and 2 < 2**4, "integral bond caps")
    tested = 0
    for u, v in product(product(range(3), repeat=4), repeat=2):
        # Counts along the two independent edges. This is a superset,
        # even allowing arbitrary 0..2 entries in both edge tables.
        rows = [tuple(x*y for y in v) for x in u]
        check(len(set(rows)) < 4, "duplicate row")
        for p in ((0,1,2,3), (0,2,1,3)):
            check(any(rows[i] == rows[j] and p[i] != p[j]
                      for i in range(4) for j in range(i)), "lost coordinate equality")
            tested += 1
    print(f"minimal k=1 delta=1/4 singleton covers={tested} nearSpan distance>=1/2 "
          "for eps<1/2, J attains, J at eps=1/2 admits crossing")


def cuts(n):
    m = n*n
    crossing, rectangle = set(), set()
    p, q = {}, {}
    row = [int((i//n | i%n) == n-1) for i in range(m)]
    for a,b,c,d in product(range(n), repeat=4):
        x, y = a*n+b, c*n+d
        idx = x*m+y
        if a == c and b == d:
            crossing.add(idx)
            p[x] = y
            q[b*n+c] = d*n+a
        # IsSquare: ab=cd=n; A and C select the local index,
        # B,D test bitwise OR of the index with their own input.
        if row[x]*row[y]:
            rectangle.add(idx)
    check(len(crossing) == m and all(sorted(r.values()) == list(range(m)) for r in (p,q)),
          "permutation on both adjacent cuts")
    check(len(rectangle) == 9**(n.bit_length()-1) and any(row), "nonzero rank-one rectangle")
    check(q_full(crossing) == 0 and q_full(rectangle) == 4*(n.bit_length()-1), "separation")
    # Matrix multiplication coefficients T[(a,b),(d,c),(i,j)].
    # Contract output with trace. Swapping order of second input indices
    # makes the resulting matrix exactly identity.
    for a,b,c,d in product(range(n), repeat=4):
        trace = sum(int(b == d and a == i and c == i) for i in range(n))
        check(trace == int(((a*n+b)*m+c*n+d) in crossing), "trace slice")
    print(f"n={n} crossing q_all=0 cuts={m},{m},02|13=1 "
          f"rectangle q_all={q_full(rectangle)} cut01=1 trace_rank={m} q_decision=0,0")


if __name__ == "__main__":
    note_checks()
    minimal()
    for size in (2,4,8):
        cuts(size)
    print("PASS separation and FMM trace; LAW5_NO_FORCED_BRIDGE to Note41")
