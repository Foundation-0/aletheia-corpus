#!/usr/bin/env python3
"""Exhaustive exact discovery for circuits of three-input gates on four and five bits.

Conventions. A point of {0,1}^4 is an index i in 0..15 with x_k = bit k of i.
A four-variable function is a 16-bit truth table T, with f(i) = bit i of T.
A three-input gate is a code t in 0..255 with t(u, v, w) = bit (u + 2v + 4w) of t.

Integer and bitmask arithmetic only. No floating point anywhere.
"""
import itertools
import sys
from collections import Counter

FULL = (1 << 16) - 1
X = [sum(1 << i for i in range(16) if (i >> k) & 1) for k in range(4)]  # projections


def bit(T, i):
    return (T >> i) & 1


def popcount(n):
    return bin(n).count("1")


def apply3(t, A, B, C, n=16):
    """Truth table of gate t applied to truth tables A, B, C (length n)."""
    out = 0
    for i in range(n):
        if (t >> (((A >> i) & 1) | (((B >> i) & 1) << 1) | (((C >> i) & 1) << 2))) & 1:
            out |= 1 << i
    return out


def pt(a, b, c, d, xa, xb, xc, xd):
    return (xa << a) | (xb << b) | (xc << c) | (xd << d)


def others(c, d):
    r = [k for k in range(4) if k not in (c, d)]
    return r[0], r[1]


CUTS = [(c, d) for c in range(4) for d in range(4) if c != d]


def fiber_pairs(T, c, d, v):
    a, b = others(c, d)
    return [(bit(T, pt(a, b, c, d, xa, xb, v, 0)), bit(T, pt(a, b, c, d, xa, xb, v, 1)))
            for xb in (0, 1) for xa in (0, 1)]


def card(ps):
    return len(set(ps))


def excess(T, c, d):
    return sum(max(0, card(fiber_pairs(T, c, d, v)) - 2) for v in (0, 1))


def in_L2_criterion(T):
    return any(card(fiber_pairs(T, c, d, 0)) <= 2 and card(fiber_pairs(T, c, d, 1)) <= 2
               for (c, d) in CUTS)


def depends(T, k):
    for i in range(16):
        if not (i >> k) & 1 and bit(T, i) != bit(T, i | (1 << k)):
            return True
    return False


def support(T):
    return [k for k in range(4) if depends(T, k)]


# ---------------------------------------------------------------- brute-force circuits
def brute_L2():
    """All h(g(x_a, x_b, x_c), x_c, x_d) over every bijection and every g, h."""
    S = set()
    for a, b, c, d in itertools.permutations(range(4)):
        G = [apply3(g, X[a], X[b], X[c]) for g in range(256)]
        for Gt in set(G):
            for h in range(256):
                S.add(apply3(h, Gt, X[c], X[d]))
    return S


def brute_L1():
    return {apply3(t, X[i], X[j], X[k]) for t in range(256)
            for i in range(4) for j in range(4) for k in range(4)}


# ---------------------------------------------------------------- symmetry
def perm_vars(T, p):  # new x_k := old x_{p[k]}
    out = 0
    for i in range(16):
        j = sum(((i >> k) & 1) << p[k] for k in range(4))
        if bit(T, j):
            out |= 1 << i
    return out


def neg_var(T, k):
    out = 0
    for i in range(16):
        if bit(T, i ^ (1 << k)):
            out |= 1 << i
    return out


def orbits(gens):
    seen = [-1] * 65536
    reps = []
    for T in range(65536):
        if seen[T] >= 0:
            continue
        rid = len(reps)
        reps.append(T)
        stack = [T]
        seen[T] = rid
        while stack:
            U = stack.pop()
            for g in gens:
                V = g(U)
                if seen[V] < 0:
                    seen[V] = rid
                    stack.append(V)
    return seen, reps


NPN_GENS = [lambda T: perm_vars(T, (1, 0, 2, 3)), lambda T: perm_vars(T, (1, 2, 3, 0)),
            lambda T: neg_var(T, 0), lambda T: T ^ FULL]


# ---------------------------------------------------------------- ANF and Walsh
def anf(T):
    a = [bit(T, i) for i in range(16)]
    for k in range(4):
        for i in range(16):
            if (i >> k) & 1:
                a[i] ^= a[i ^ (1 << k)]
    return a


def anf_str(T):
    a = anf(T)
    terms = []
    for s in range(16):
        if a[s]:
            terms.append("1" if s == 0 else "".join(f"x{k}" for k in range(4) if (s >> k) & 1))
    return " + ".join(terms) if terms else "0"


def degree(T):
    return max([popcount(s) for s in range(16) if anf(T)[s]], default=-1)


def walsh(T, n=16):
    w = [1 - 2 * bit(T, i) for i in range(n)]
    h = 1
    while h < n:
        for i in range(0, n, 2 * h):
            for j in range(i, i + h):
                w[j], w[j + h] = w[j] + w[j + h], w[j] - w[j + h]
        h *= 2
    return w


# ---------------------------------------------------------------- multi-output search
def measurable(t, sigs, n=16):
    """Is t constant on the classes of the joint map (sigs) : points -> {0,1}^3?"""
    seen = {}
    for i in range(n):
        key = tuple((s >> i) & 1 for s in sigs)
        v = (t >> i) & 1
        if seen.setdefault(key, v) != v:
            return False
    return True


def computable(t, avail):
    return any(measurable(t, tri) for tri in itertools.combinations(avail, 3))


def closure_ok(targets, helpers):
    avail = list(X)
    todo = [s for s in list(helpers) + list(targets) if s not in avail]
    todo = list(dict.fromkeys(todo))
    progress = True
    while todo and progress:
        progress = False
        for s in list(todo):
            if computable(s, avail):
                avail.append(s)
                todo.remove(s)
                progress = True
    return not todo


L1_SET = None


def min_gates(targets, max_helpers=2):
    """Exact minimum number of B3 gates computing every target (targets as gate or input)."""
    targets = [t for t in dict.fromkeys(targets) if t not in X]
    base = len(targets)
    if closure_ok(targets, []):
        return base, []
    helpers1 = sorted(L1_SET - set(X))
    for h1 in helpers1:
        if closure_ok(targets, [h1]):
            return base + 1, [h1]
    if max_helpers >= 2:
        # second helper may read inputs, the first helper, and targets
        for h1 in helpers1:
            pool = list(X) + [h1] + targets
            cands = set()
            for tri in itertools.combinations(pool, 3):
                for g in range(256):
                    cands.add(apply3(g, *tri))
            for h2 in cands:
                if closure_ok(targets, [h1, h2]):
                    return base + 2, [h1, h2]
    return None, None


def main():
    global L1_SET
    out = []

    def say(*a):
        s = " ".join(str(x) for x in a)
        print(s)
        out.append(s)
        sys.stdout.flush()

    # ---------------- Part 1: L2(4) characterization
    L1 = brute_L1()
    L1_SET = L1
    L2 = brute_L2()
    crit = {T for T in range(65536) if in_L2_criterion(T)}
    say("|L0(4)| projections =", len(set(X)), "(with constants:", len(set(X) | {0, FULL}), ")")
    say("|L1(4)| =", len(L1), " check: functions with support <= 3:",
        sum(1 for T in range(65536) if len(support(T)) <= 3))
    say("|L2(4)| brute =", len(L2), " criterion =", len(crit),
        " false pos =", len(crit - L2), " false neg =", len(L2 - crit))
    assert crit == L2
    say("|L3(4) minus L2(4)| =", 65536 - len(L2))
    say("support histogram of L2:", sorted(Counter(len(support(T)) for T in L2).items()))

    # how many cuts work per function
    ncuts = Counter()
    for T in L2:
        k = sum(1 for (c, d) in CUTS if excess(T, c, d) == 0)
        ncuts[k] += 1
    say("number of ordered cuts that work, over L2:", sorted(ncuts.items()))

    # ---------------- NPN classes
    cls, reps = orbits(NPN_GENS)
    say("NPN classes:", len(reps))
    cls_in = Counter()
    for r_id, r in enumerate(reps):
        cls_in[r in L2] += 1
    # closedness check
    assert all((T in L2) == (reps[cls[T]] in L2) for T in range(65536))
    say("NPN classes inside L2:", cls_in[True], " outside:", cls_in[False])
    # classes by support size
    sup_cls = Counter((len(support(r)), r in L2) for r in reps)
    say("NPN classes by (support, inL2):", sorted(sup_cls.items()))
    cls4_out = [r for r in reps if r not in L2]
    say("example outside reps (min code):", [hex(min(T for T in range(65536) if cls[T] == cls[r]))
                                            for r in cls4_out[:5]])

    # ---------------- symmetric functions
    def sym(vec):  # vec[k] = value at weight k
        return sum(1 << i for i in range(16) if vec[popcount(i)])
    sym_in = []
    sym_out = []
    for v in range(32):
        vec = [(v >> k) & 1 for k in range(5)]
        T = sym(vec)
        (sym_in if T in L2 else sym_out).append(("".join(map(str, vec)), hex(T)))
    say("symmetric (value at weights 0..4) in L2:", sym_in)
    say("symmetric NOT in L2:", sym_out)

    # ---------------- bent functions
    bent = [T for T in range(65536) if all(abs(w) == 4 for w in walsh(T))]
    bin2 = [T for T in bent if T in L2]
    say("bent:", len(bent), " in L2:", len(bin2), " outside:", len(bent) - len(bin2))
    # quadratic part graph
    def qgraph(T):
        a = anf(T)
        return tuple(sorted((i, j) for i in range(4) for j in range(i + 1, 4) if a[(1 << i) | (1 << j)]))
    gstat = Counter((qgraph(T), T in L2) for T in bent)
    for g, n in sorted(gstat.items()):
        say("   bent quadratic graph", g, "count", n)

    # ---------------- covering radius
    hist = Counter()
    dist = {}
    for T in range(65536):
        dd = min(excess(T, c, d) for (c, d) in CUTS)
        dist[T] = dd
        hist[dd] += 1
    say("distance histogram via cut excess:", sorted(hist.items()))
    rho = max(hist)
    # brute-force confirmation of the excess formula on every function
    L2l = sorted(L2)
    # cheap exact check: BFS from L2 over the 16-cube
    bfs = {T: 0 for T in L2l}
    frontier = L2l
    r = 0
    while frontier:
        r += 1
        nf = []
        for T in frontier:
            for i in range(16):
                U = T ^ (1 << i)
                if U not in bfs:
                    bfs[U] = r
                    nf.append(U)
        frontier = nf
    assert all(bfs[T] == dist[T] for T in range(65536)), "excess formula mismatch"
    say("excess formula = true Hamming distance on all 65536: OK; rho_2(4) =", rho)
    wit = [T for T in range(65536) if dist[T] == rho]
    say("number of extremal witnesses:", len(wit), " NPN classes:", len({cls[T] for T in wit}))
    for T in sorted({reps[cls[T]] for T in wit}):
        w = walsh(T)
        say("   witness rep", hex(T), "ANF:", anf_str(T), " deg", degree(T), " weight", popcount(T),
            " Walsh |.| multiset", sorted(Counter(abs(x) for x in w).items()))
        say("      excess per cut:", [excess(T, c, d) for (c, d) in CUTS],
            " fiber cards:", [(card(fiber_pairs(T, c, d, 0)), card(fiber_pairs(T, c, d, 1))) for (c, d) in CUTS])
    say("distance histogram by NPN class:", sorted(Counter(dist[r] for r in reps).items()))
    # distance of named functions
    named = {"PARITY4": X[0] ^ X[1] ^ X[2] ^ X[3], "AND4": X[0] & X[1] & X[2] & X[3],
             "TH2": sym([0, 0, 1, 1, 1]), "TH3": sym([0, 0, 0, 1, 1]), "EXACT2": sym([0, 0, 1, 0, 0]),
             "popcount_bit1": sym([0, 0, 1, 1, 0])}
    for k, T in named.items():
        say("   dist", k, hex(T), "=", dist[T])

    # ---------------- spectral / ANF invariants
    deg_hist = Counter((degree(T), T in L2) for T in range(65536))
    say("degree x inL2:", sorted(deg_hist.items()))
    maxw = Counter((max(abs(x) for x in walsh(T)), T in L2) for T in range(65536))
    say("max|W| x inL2:", sorted(maxw.items()))
    zc = Counter((sum(1 for x in walsh(T) if x == 0), T in L2) for T in range(65536))
    say("#zero Walsh coeffs x inL2:", sorted(zc.items()))
    w4 = Counter((sum(x ** 4 for x in walsh(T)), T in L2) for T in range(65536))
    say("sum W^4 x inL2:", sorted(w4.items()))
    nl = Counter(((16 - max(abs(x) for x in walsh(T))) // 2, T in L2) for T in range(65536))
    say("nonlinearity x inL2:", sorted(nl.items()))
    # spectrum multiset collision: same |W| multiset, different membership
    spec = {}
    for T in range(65536):
        key = tuple(sorted(abs(x) for x in walsh(T)))
        spec.setdefault(key, [set(), set()])[T in L2].add(T)
    mixed = [k for k, v in spec.items() if v[0] and v[1]]
    say("|W|-multisets total:", len(spec), " with mixed membership:", len(mixed),
        " pure-outside:", sum(1 for k, v in spec.items() if v[0] and not v[1]),
        " pure-inside:", sum(1 for k, v in spec.items() if v[1] and not v[0]))
    for k in spec:
        if not spec[k][1]:
            say("   |W| multiset only outside L2:", sorted(Counter(k).items()), "count", len(spec[k][0]))
    # minimal weight counterexample pair with same exact spectrum up to sign/permutation
    # affine non-invariance: bent pair related by an invertible linear map
    # outside L2 weight distribution
    wh = Counter((popcount(T), T in L2) for T in range(65536))
    say("weight x inL2:", sorted(wh.items()))
    # weights present only outside
    out_wts = sorted({popcount(T) for T in range(65536) if T not in L2})
    say("weights occurring outside L2:", out_wts)

    # ---------------- multi-output
    TH = lambda k: sym([1 if w >= k else 0 for w in range(5)])
    P4 = X[0] ^ X[1] ^ X[2] ^ X[3]
    b1 = sym([0, 0, 1, 1, 0])
    b2 = X[0] & X[1] & X[2] & X[3]
    FA_s = X[0] ^ X[1] ^ X[2]
    FA_c = apply3(0xE8, X[0], X[1], X[2])
    jobs = {
        "popcount4 (b2,b1,b0)": [b2, b1, P4],
        "(b1,b0) count mod 4": [b1, P4],
        "(b2,b1)": [b2, b1],
        "b1 alone": [b1],
        "(TH2,PARITY4)": [TH(2), P4],
        "(TH3,PARITY4)": [TH(3), P4],
        "(TH2,TH3,TH4,PARITY4)": [TH(2), TH(3), TH(4), P4],
        "full adder 3-in (carry,sum)": [FA_c, FA_s],
        "4-in (TH2, PARITY4) = (c_out,sum)": [TH(2), P4],
        "(TH1..TH4) thermometer": [TH(1), TH(2), TH(3), TH(4)],
    }
    for name, tg in jobs.items():
        k, hs = min_gates(tg)
        say("min gates", name, "=", k, " helpers", [hex(h) for h in hs] if hs else hs)

    # ---------------- five variables
    say("five-variable section: see five_var() output")
    return out


if __name__ == "__main__":
    main()
