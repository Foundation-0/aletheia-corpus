#!/usr/bin/env python3
"""
metacyclic_sieve.py -- READY-3 Task B: sub-200 metacyclic / non-abelian
two-block group-algebra CSS quantum code sieve.

Construction (per spec):
  Qubits: two blocks indexed by G, n = 2|G|.
  (L_S)_{x,y} = #{s in S : s*y = x} mod 2   (|G| x |G| F2 matrix)
  H_X = [L_A | L_B],  H_Z = [L_{B^-1} | L_{A^-1}]   (orientation 1)
  CSS: H_X H_Z^T = L_{A*B} + L_{B*A} = 0 over F2, i.e. for every g in G the
  parities of #{ab=g} and #{ba=g} agree (multiset condition, checked exactly).
  Alternative orientation 2: H_Z = [L_B | L_A], condition A*B^-1 == B*A^-1 mod 2.
  k = 2|G| - rank_F2(H_X) - rank_F2(H_Z);  both ranks are computed exactly
  (for orientation 2, rank(H_Z)=rank(H_X) exactly since H_Z is a column
  permutation of H_X; for orientation 1 the two ranks can differ in
  non-abelian groups, so k uses rX and rZ separately).

Pure Python 3 stdlib, exact integer arithmetic only, NO floats anywhere,
no bare assert (require() raises RuntimeError), deterministic (fixed seed).

Outputs: metacyclic_sub200_shortlist.json + metacyclic_sieve_notes.md,
summary to stdout.  Screening only -- no certified distances claimed.
"""

import json
import math
import random
import time
from collections import Counter
from itertools import combinations, permutations

SEED = 20241229
WORKSPACE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve"
OUT_JSON = WORKSPACE + "/metacyclic_sub200_shortlist.json"
OUT_NOTES = WORKSPACE + "/metacyclic_sieve_notes.md"

ORDER_MIN = 48
ORDER_MAX = 100
K_MIN = 12
W_MAX = 6
SHORTLIST_SIZE = 20


def require(cond, msg):
    if not cond:
        raise RuntimeError("REQUIRE-FAILED: " + msg)


# ----------------------------------------------------------------------------
# F2 linear algebra on bitsets (rows are Python ints)
# ----------------------------------------------------------------------------

def rank_f2(rows, ncols, mode=0):
    """Exact rank over F2. mode 0: lowest-set-bit pivots, rows in given order.
    mode 1: highest-set-bit pivots, rows reversed (independent 2nd computation)."""
    piv = [0] * ncols
    r = 0
    rowlist = rows if mode == 0 else rows[::-1]
    for row in rowlist:
        x = row
        while x:
            if mode == 0:
                c = (x & -x).bit_length() - 1
            else:
                c = x.bit_length() - 1
            p = piv[c]
            if p:
                x ^= p
            else:
                piv[c] = x
                r += 1
                break
    return r


# ----------------------------------------------------------------------------
# Group representation
# ----------------------------------------------------------------------------

class Group:
    def __init__(self, name, presentation, elements, word_fn, kind, is_metacyclic):
        self.name = name
        self.presentation = presentation
        self.elements = list(elements)
        self.n = len(self.elements)
        self.index = {}
        for i, g in enumerate(self.elements):
            require(g not in self.index, "duplicate element in " + name)
            self.index[g] = i
        self.word_fn = word_fn
        self.kind = kind
        self.is_metacyclic = is_metacyclic
        self.mul = None
        self.inv = None
        self.e = None

    def build_tables(self, mul_fn, inv_fn, e_elem):
        n = self.n
        idx = self.index
        mt = [[0] * n for _ in range(n)]
        for i in range(n):
            gi = self.elements[i]
            row = mt[i]
            for j in range(n):
                row[j] = idx[mul_fn(gi, self.elements[j])]
        self.mul = mt
        self.inv = [idx[inv_fn(g)] for g in self.elements]
        self.e = idx[e_elem]
        return self


def build_metacyclic(b, m, u):
    """C_b ⋊_u C_m: (i,j)*(i',j') = (i + u^j*i' mod b, j+j' mod m)."""
    elems = [(i, j) for i in range(b) for j in range(m)]

    def mul_fn(p, q):
        return ((p[0] + pow(u, p[1], b) * q[0]) % b, (p[1] + q[1]) % m)

    def inv_fn(p):
        return ((-p[0] * pow(u, (-p[1]) % m, b)) % b, (-p[1]) % m)

    def word_fn(p):
        parts = []
        if p[0]:
            parts.append("x" if p[0] == 1 else "x^%d" % p[0])
        if p[1]:
            parts.append("y" if p[1] == 1 else "y^%d" % p[1])
        return " ".join(parts) if parts else "1"

    name = "C_%d ⋊_%d C_%d" % (b, u, m)
    if m == 2 and u == b - 1:
        name += " (dihedral D_%d)" % (2 * b)
    pres = "<x,y | x^%d=1, y^%d=1, y x y^-1 = x^%d>" % (b, m, u)
    g = Group(name, pres, elems, word_fn, "metacyclic", True)
    return g.build_tables(mul_fn, inv_fn, (0, 0))


def build_dicyclic(t, name=None, pres=None, kind="dicyclic"):
    """Dic_t, order 4t: a^(2t)=1, b^2=a^t, b a = a^-1 b. Elements (i,s)=a^i b^s."""
    T = 2 * t
    elems = [(i, s) for i in range(T) for s in (0, 1)]

    def mul_fn(p, q):
        i, s = p
        i2, s2 = q
        if s == 0:
            return ((i + i2) % T, s2)
        if s2 == 0:
            return ((i - i2) % T, 1)
        return ((i - i2 + t) % T, 0)

    def inv_fn(p):
        i, s = p
        if s == 0:
            return ((-i) % T, 0)
        return ((t + i) % T, 1)

    def word_fn(p):
        i, s = p
        w = "1" if i == 0 else ("a" if i == 1 else "a^%d" % i)
        if s:
            w = (w + " b") if i else "b"
        return w

    if name is None:
        name = "Dic_%d (dicyclic, order %d)" % (t, 4 * t)
    if pres is None:
        pres = "<a,b | a^%d=1, b^2=a^%d, b a b^-1 = a^-1>" % (T, t)
    g = Group(name, pres, elems, word_fn, kind, True)
    return g.build_tables(mul_fn, inv_fn, (0, 0))


def build_cyclic(c):
    elems = list(range(c))
    g = Group("C_%d" % c, "<c | c^%d=1>" % c, elems,
              lambda p: "1" if p == 0 else ("c" if p == 1 else "c^%d" % p),
              "cyclic", False)
    return g.build_tables(lambda p, q: (p + q) % c, lambda p: (-p) % c, 0)


def build_dihedral(nn, name, pres):
    """D_{2nn} order 2nn: (i,s)=r^i s^s, s r = r^-1 s."""
    elems = [(i, s) for i in range(nn) for s in (0, 1)]

    def mul_fn(p, q):
        i, s = p
        i2, s2 = q
        if s == 0:
            return ((i + i2) % nn, s2)
        return ((i - i2) % nn, 1 - s2)

    def inv_fn(p):
        if p[1] == 0:
            return ((-p[0]) % nn, 0)
        return (p[0], 1)

    def word_fn(p):
        i, s = p
        w = "1" if i == 0 else ("r" if i == 1 else "r^%d" % i)
        if s:
            w = (w + " s") if i else "s"
        return w

    g = Group(name, pres, elems, word_fn, "dihedral", True)
    return g.build_tables(mul_fn, inv_fn, (0, 0))


def build_q8():
    BMT = {(0, 0): (0, 0), (0, 1): (1, 0), (0, 2): (2, 0), (0, 3): (3, 0),
           (1, 0): (1, 0), (1, 1): (0, 1), (1, 2): (3, 0), (1, 3): (2, 1),
           (2, 0): (2, 0), (2, 1): (3, 1), (2, 2): (0, 1), (2, 3): (1, 0),
           (3, 0): (3, 0), (3, 1): (2, 0), (3, 2): (1, 1), (3, 3): (0, 1)}
    elems = [(b, s) for b in range(4) for s in (0, 1)]

    def mul_fn(p, q):
        b3, s3 = BMT[(p[0], q[0])]
        return (b3, p[1] ^ q[1] ^ s3)

    def inv_fn(p):
        if p[0] == 0:
            return (0, p[1])
        return (p[0], 1 - p[1])

    names = ["1", "i", "j", "k"]

    def word_fn(p):
        w = names[p[0]]
        return ("-" + w) if p[1] else w

    g = Group("Q8", "<i,j | i^4=1, i^2=j^2, j i j^-1 = i^-1>", elems,
              word_fn, "quaternion", False)
    return g.build_tables(mul_fn, inv_fn, (0, 0))


def perm_parity(p):
    cnt = 0
    n = len(p)
    for i in range(n):
        pi = p[i]
        for j in range(i + 1, n):
            if pi > p[j]:
                cnt += 1
    return cnt % 2


def perm_word(p):
    n = len(p)
    seen = [False] * n
    parts = []
    for i in range(n):
        if seen[i]:
            continue
        seen[i] = True
        if p[i] == i:
            continue
        cyc = []
        j = i
        while not seen[j]:
            seen[j] = True
            cyc.append(j + 1)
            j = p[j]
        parts.append("(" + " ".join(str(x) for x in cyc) + ")")
    return "".join(parts) if parts else "id"


def build_perm_group(n, even_only, name, pres):
    elems = []
    for p in permutations(range(n)):
        if even_only and perm_parity(p) != 0:
            continue
        elems.append(tuple(p))

    def mul_fn(p, q):
        return tuple(p[q[i]] for i in range(n))

    def inv_fn(p):
        r = [0] * n
        for i in range(n):
            r[p[i]] = i
        return tuple(r)

    g = Group(name, pres, elems, perm_word, "permutation", False)
    return g.build_tables(mul_fn, inv_fn, tuple(range(n)))


def build_sl23():
    elems = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        elems.append((a, b, c, d))
    require(len(elems) == 24, "SL(2,3) must have 24 elements, got %d" % len(elems))

    def mul_fn(p, q):
        a, b, c, d = p
        e, f, g, h = q
        return ((a * e + b * g) % 3, (a * f + b * h) % 3,
                (c * e + d * g) % 3, (c * f + d * h) % 3)

    def inv_fn(p):
        a, b, c, d = p
        return (d % 3, (-b) % 3, (-c) % 3, a % 3)

    def word_fn(p):
        return "[[%d,%d],[%d,%d]]" % p

    g = Group("SL(2,3)",
              "SL(2,3): 2x2 matrices over F3 with det=1; gen [[1,1],[0,1]], [[0,1],[2,0]]",
              elems, word_fn, "matrix", False)
    return g.build_tables(mul_fn, inv_fn, (1, 0, 0, 1))


def build_product(g1, g2, name, pres, kind="product", is_metacyclic=False):
    idx1 = g1.index
    idx2 = g2.index
    elems = [(x, y) for x in g1.elements for y in g2.elements]

    def mul_fn(p, q):
        return (g1.elements[g1.mul[idx1[p[0]]][idx1[q[0]]]],
                g2.elements[g2.mul[idx2[p[1]]][idx2[q[1]]]])

    def inv_fn(p):
        return (g1.elements[g1.inv[idx1[p[0]]]],
                g2.elements[g2.inv[idx2[p[1]]]])

    def word_fn(p):
        return "(" + g1.word_fn(p[0]) + ", " + g2.word_fn(p[1]) + ")"

    g = Group(name, pres, elems, word_fn, kind, is_metacyclic)
    return g.build_tables(mul_fn, inv_fn, (g1.elements[g1.e], g2.elements[g2.e]))


def build_library():
    lib = {}
    lib["S3"] = build_perm_group(3, False, "S3", "<a,b | a^2=1, b^2=1, (ab)^3=1>")
    lib["D8"] = build_dihedral(4, "D8", "<r,s | r^4=1, s^2=1, s r s^-1 = r^-1>")
    lib["Q8"] = build_q8()
    lib["D10"] = build_dihedral(5, "D10", "<r,s | r^5=1, s^2=1, s r s^-1 = r^-1>")
    lib["A4"] = build_perm_group(4, True, "A4", "<a,b | a^2=1, b^3=1, (ab)^3=1>")
    lib["D12"] = build_dihedral(6, "D12", "<r,s | r^6=1, s^2=1, s r s^-1 = r^-1>")
    lib["Dic3"] = build_dicyclic(3, name="Dic3", pres="<a,b | a^6=1, b^2=a^3, b a b^-1 = a^-1>")
    lib["D14"] = build_dihedral(7, "D14", "<r,s | r^7=1, s^2=1, s r s^-1 = r^-1>")
    lib["D16"] = build_dihedral(8, "D16", "<r,s | r^8=1, s^2=1, s r s^-1 = r^-1>")
    lib["SL23"] = build_sl23()
    lib["S4"] = build_perm_group(4, False, "S4", "<a,b | a^2=1, b^4=1, (ab)^3=1>")
    lib["A5"] = build_perm_group(5, True, "A5", "<a,b | a^2=1, b^3=1, (ab)^5=1>")
    return lib


# ----------------------------------------------------------------------------
# Axiom verification
# ----------------------------------------------------------------------------

def verify_group(g, require_nonabelian=True):
    n = g.n
    mt = g.mul
    inv = g.inv
    e = g.e
    for x in range(n):
        require(mt[e][x] == x and mt[x][e] == x,
                "identity axiom failed in " + g.name)
    for x in range(n):
        require(mt[x][inv[x]] == e and mt[inv[x]][x] == e,
                "inverse axiom failed in " + g.name)
    for i in range(n):
        for v in mt[i]:
            require(0 <= v < n, "closure failed in " + g.name)
    if require_nonabelian:
        nonab = False
        for x in range(n):
            mx = mt[x]
            for y in range(n):
                if mx[y] != mt[y][x]:
                    nonab = True
                    break
            if nonab:
                break
        require(nonab, "group is abelian: " + g.name)
    # associativity on ALL triples, via row comparison: (x*y)*z == x*(y*z)
    for x in range(n):
        mx = mt[x]
        for y in range(n):
            require(mt[mx[y]] == [mx[v] for v in mt[y]],
                    "associativity failed in %s at x=%d y=%d" % (g.name, x, y))
    return True


# ----------------------------------------------------------------------------
# Subgroups
# ----------------------------------------------------------------------------

def subgroup_closure(mt, e, gens, cap):
    """Closure of gens under multiplication; None if size exceeds cap."""
    n = len(mt)
    inset = [False] * n
    elems = []

    def add(g):
        if not inset[g]:
            inset[g] = True
            elems.append(g)
            return True
        return False

    add(e)
    for g in gens:
        add(g)
    i = 0
    while i < len(elems):
        a = elems[i]
        i += 1
        ra = mt[a]
        j = 0
        while j < len(elems):
            b = elems[j]
            j += 1
            add(ra[b])
            add(mt[b][a])
            if len(elems) > cap:
                return None
    return elems


def enumerate_subgroups(g, max_order, closure_cap):
    """All subgroups of order <= max_order, found by BFS extension of cyclic
    subgroups by single elements (covers pair/triple-generated subgroups).
    Deterministic; capped by closure_cap closure computations."""
    n = g.n
    mt = g.mul
    e = g.e
    seen = set()
    buckets = [[] for _ in range(max_order + 1)]

    def register(fs):
        if fs not in seen:
            seen.add(fs)
            buckets[len(fs)].append(fs)

    register(frozenset([e]))
    closures = 0
    for x in range(n):
        if x == e:
            continue
        cl = subgroup_closure(mt, e, [x], max_order)
        closures += 1
        if cl is not None:
            register(frozenset(cl))
    for size in range(1, max_order + 1):
        bi = 0
        while bi < len(buckets[size]):
            S = buckets[size][bi]
            bi += 1
            if size >= max_order:
                continue
            Slist = sorted(S)
            for x in range(n):
                if x in S:
                    continue
                if closures >= closure_cap:
                    return [f for b in buckets for f in b]
                cl = subgroup_closure(mt, e, Slist + [x], max_order)
                closures += 1
                if cl is not None:
                    register(frozenset(cl))
    return [f for b in buckets for f in b]


# ----------------------------------------------------------------------------
# Group invariants (exact)
# ----------------------------------------------------------------------------

def group_invariants(g):
    n = g.n
    mt = g.mul
    inv = g.inv
    e = g.e
    center = 0
    for x in range(n):
        ok = True
        mx = mt[x]
        for y in range(n):
            if mx[y] != mt[y][x]:
                ok = False
                break
        if ok:
            center += 1
    seen = [False] * n
    class_sizes = []
    for x in range(n):
        if seen[x]:
            continue
        cls = set()
        for y in range(n):
            cls.add(mt[mt[y][x]][inv[y]])
        for c in cls:
            seen[c] = True
        class_sizes.append(len(cls))
    class_sizes.sort()
    comms = set()
    for x in range(n):
        xi = inv[x]
        mxx = mt[x]
        for y in range(n):
            comms.add(mt[mt[mxx[y]][xi]][inv[y]])
    derived = subgroup_closure(mt, e, sorted(comms), n)
    require(derived is not None, "derived subgroup closure overflow")
    dorder = len(derived)
    orders = []
    for x in range(n):
        k = 1
        cur = x
        while cur != e:
            cur = mt[cur][x]
            k += 1
            require(k <= n, "element order overflow in " + g.name)
        orders.append(k)
    exponent = 1
    for k in orders:
        exponent = exponent * k // math.gcd(exponent, k)
    profile = Counter(orders)
    return {
        "center_order": center,
        "num_conjugacy_classes": len(class_sizes),
        "class_sizes": class_sizes,
        "derived_subgroup_order": dorder,
        "num_linear_characters": n // dorder,
        "exponent": exponent,
        "order_profile": sorted(profile.items()),
    }


def irreducible_degree_analysis(n, num_classes, num_ones,
                                cap_solutions=4000, cap_nodes=300000):
    """Consistency enumeration (NOT a computed character table): multisets
    {d_i} of positive integers with sum(d_i^2)=|G|, count=#classes,
    # of 1s = |G/G'|, each d_i divides |G|."""
    divs = [d for d in range(1, n + 1) if n % d == 0]
    solutions = []
    nodes = [0]
    capped = [False]
    base = n - num_ones          # sum of squares of the non-linear degrees
    cnt = num_classes - num_ones  # number of non-linear degrees

    def dfs(rem_sum, rem_cnt, min_d, current):
        nodes[0] += 1
        if nodes[0] > cap_nodes or len(solutions) >= cap_solutions:
            capped[0] = True
            return
        if rem_cnt == 0:
            if rem_sum == 0:
                solutions.append(tuple(current))
            return
        if rem_sum < rem_cnt * min_d * min_d:
            return
        maxd = math.isqrt(rem_sum - (rem_cnt - 1) * min_d * min_d)
        for d in divs:
            if d < min_d or d > maxd or d < 2:
                continue
            current.append(d)
            dfs(rem_sum - d * d, rem_cnt - 1, d, current)
            current.pop()

    if cnt >= 0 and base >= 0:
        dfs(base, cnt, 2, [1] * num_ones)
    uniq = (len(solutions) == 1) and not capped[0]
    max_deg = 0
    for s in solutions:
        if s and max(s) > max_deg:
            max_deg = max(s)
    return {
        "note": ("Consistency enumeration over divisor multisets {d_i} with "
                 "sum(d_i^2)=|G|, #parts=#conjugacy classes, #ones=|G/G'|, "
                 "d_i divides |G|. NOT a computed character table."),
        "target_order": n,
        "num_classes": num_classes,
        "num_linear_characters": num_ones,
        "unique_multiset": uniq,
        "num_consistent_multisets": len(solutions),
        "capped": capped[0],
        "example_multisets": [list(s) for s in solutions[:6]],
        "max_possible_degree": max_deg,
    }


# ----------------------------------------------------------------------------
# CSS condition, check matrices, ranks, 4-cycles
# ----------------------------------------------------------------------------

def css_check(g, A, B, orientation):
    """Exact multiset parity condition. orientation 1: A*B vs B*A.
    orientation 2: A*B^-1 vs B*A^-1."""
    mt = g.mul
    inv = g.inv
    left = {}
    right = {}
    if orientation == 1:
        for a in A:
            ma = mt[a]
            for b in B:
                p = ma[b]
                left[p] = left.get(p, 0) ^ 1
                q = mt[b][a]
                right[q] = right.get(q, 0) ^ 1
    else:
        for a in A:
            ma = mt[a]
            ia = inv[a]
            for b in B:
                p = ma[inv[b]]
                left[p] = left.get(p, 0) ^ 1
                q = mt[b][ia]
                right[q] = right.get(q, 0) ^ 1
    for k in set(left) | set(right):
        if left.get(k, 0) != right.get(k, 0):
            return False
    return True


def css_check_brute(g, A, B, orientation):
    mt = g.mul
    inv = g.inv
    if orientation == 1:
        L = Counter(mt[a][b] for a in A for b in B)
        R = Counter(mt[b][a] for a in A for b in B)
    else:
        L = Counter(mt[a][inv[b]] for a in A for b in B)
        R = Counter(mt[b][inv[a]] for a in A for b in B)
    for k in set(L) | set(R):
        if (L.get(k, 0) % 2) != (R.get(k, 0) % 2):
            return False
    return True


def build_rows_X(g, A, B):
    """Rows of H_X = [L_A | L_B] as ints (2n bits). Row x of L_S has support
    {s^-1 * x : s in S}."""
    n = g.n
    mt = g.mul
    inv = g.inv
    rows = []
    for x in range(n):
        row = 0
        for a in A:
            row |= 1 << mt[inv[a]][x]
        for b in B:
            row |= 1 << (n + mt[inv[b]][x])
        rows.append(row)
    return rows


def build_rows_Z1(g, A, B):
    """Rows of H_Z = [L_{B^-1} | L_{A^-1}] (orientation 1)."""
    n = g.n
    mt = g.mul
    rows = []
    for x in range(n):
        row = 0
        for b in B:
            row |= 1 << mt[b][x]
        for a in A:
            row |= 1 << (n + mt[a][x])
        rows.append(row)
    return rows


def four_cycles_fast(g, A, B, which):
    """Exact 4-cycle count of the Tanner graph via the ratio formula:
    shared(x,x') depends only on g = x'x^-1; f(g) = #pairs giving ratio g;
    fc = (n/2) * sum_{g!=e} C(f(g),2).  which in {'X','Z1'}."""
    n = g.n
    mt = g.mul
    inv = g.inv
    e = g.e
    f = [0] * n
    if which == "X":
        # H_X = [L_A | L_B]: left block pairs (a,a') with a'*a^-1 = g
        for a in A:
            ia = inv[a]
            for a2 in A:
                f[mt[a2][ia]] += 1
        for b in B:
            ib = inv[b]
            for b2 in B:
                f[mt[b2][ib]] += 1
    else:
        # H_Z = [L_{B^-1} | L_{A^-1}]: left block pairs (b,b') with b'^-1*b = g
        for b in B:
            for b2 in B:
                f[mt[inv[b2]][b]] += 1
        for a in A:
            for a2 in A:
                f[mt[inv[a2]][a]] += 1
    S = 0
    for gi in range(n):
        if gi == e:
            continue
        c = f[gi]
        if c >= 2:
            S += c * (c - 1) // 2
    total = n * S
    require(total % 2 == 0, "four-cycle count parity error")
    return total // 2


def row_sets(g, A, B, which):
    n = g.n
    mt = g.mul
    inv = g.inv
    sets = []
    if which == "X":
        for x in range(n):
            s = set()
            for a in A:
                s.add(mt[inv[a]][x])
            for b in B:
                s.add(n + mt[inv[b]][x])
            sets.append(s)
    elif which == "Z1":
        for x in range(n):
            s = set()
            for b in B:
                s.add(mt[b][x])
            for a in A:
                s.add(n + mt[a][x])
            sets.append(s)
    else:  # Z2: H_Z = [L_B | L_A]
        for x in range(n):
            s = set()
            for b in B:
                s.add(mt[inv[b]][x])
            for a in A:
                s.add(n + mt[inv[a]][x])
            sets.append(s)
    return sets


def four_cycles_brute(g, A, B, which):
    sets = row_sets(g, A, B, which)
    n = len(sets)
    total = 0
    for i in range(n):
        si = sets[i]
        for j in range(i + 1, n):
            sh = len(si & sets[j])
            if sh >= 2:
                total += sh * (sh - 1) // 2
    return total


def tanner_components(g, A, B):
    """Exact number of connected components of the bipartite Tanner graph of
    H_X = [L_A | L_B].  Nodes: n check-rows + n left-block columns + n
    right-block columns (3n total).  Union-find over row-column edges.
    Cross-checkable: components == [G : K] with K = <A A^-1 ∪ B B^-1>."""
    n = g.n
    parent = list(range(3 * n))

    def find(x):
        r = x
        while parent[r] != r:
            r = parent[r]
        while parent[x] != r:
            parent[x], x = r, parent[x]
        return r

    mt = g.mul
    inv = g.inv
    for x in range(n):
        rx = find(x)
        for a in A:
            y = n + mt[inv[a]][x]          # row x -- left column a^-1 x
            ry = find(y)
            if rx != ry:
                parent[rx] = ry
                rx = ry
        for b in B:
            y = 2 * n + mt[inv[b]][x]      # row x -- right column b^-1 x
            ry = find(y)
            if rx != ry:
                parent[rx] = ry
                rx = ry
    roots = set()
    for x in range(3 * n):
        roots.add(find(x))
    return len(roots)


# ----------------------------------------------------------------------------
# Self-test: cross-check fast formulas against brute force on small groups
# ----------------------------------------------------------------------------

def self_test():
    rng = random.Random(999)
    for _ in range(60):
        ncols = rng.randrange(8, 80)
        rows = [rng.getrandbits(ncols) for _ in range(rng.randrange(4, 50))]
        require(rank_f2(rows, ncols, 0) == rank_f2(rows, ncols, 1),
                "rank_f2 modes disagree")
    tests = [
        build_metacyclic(7, 3, 2),
        build_dicyclic(3),
        build_dihedral(5, "D10t", "<r,s | r^5=1, s^2=1, srs^-1=r^-1>"),
        build_q8(),
        build_perm_group(3, False, "S3t", "<a,b | a^2=1,b^2=1,(ab)^3=1>"),
        build_product(build_cyclic(5), build_cyclic(2), "C5xC2t", "t"),
        build_sl23(),
    ]
    for g in tests:
        n = g.n
        for _ in range(40):
            sa = rng.randrange(1, 4)
            sb = rng.randrange(1, 4)
            A = tuple(sorted(rng.sample(range(n), sa)))
            B = tuple(sorted(rng.sample(range(n), sb)))
            require(four_cycles_fast(g, A, B, "X") == four_cycles_brute(g, A, B, "X"),
                    "fc fast/brute mismatch (X) in " + g.name)
            require(four_cycles_fast(g, A, B, "Z1") == four_cycles_brute(g, A, B, "Z1"),
                    "fc fast/brute mismatch (Z1) in " + g.name)
            require(four_cycles_fast(g, B, A, "X") == four_cycles_brute(g, A, B, "Z2"),
                    "fc fast/brute mismatch (Z2) in " + g.name)
            for o in (1, 2):
                require(css_check(g, A, B, o) == css_check_brute(g, A, B, o),
                        "css fast/brute mismatch in " + g.name)
            # rank([L_A|L_B]) == rank([L_B|L_A]) always (column swap);
            # orientation-1 ranks rX vs rZ may differ in non-abelian groups.
            rX = rank_f2(build_rows_X(g, A, B), 2 * n, 0)
            rZ2 = rank_f2(build_rows_X(g, B, A), 2 * n, 0)
            require(rX == rZ2, "rank([L_A|L_B]) != rank([L_B|L_A]) in " + g.name)
    print("self-test passed (rank modes, css fast vs brute, 4-cycle fast vs brute,"
          " column-swap rank invariance)")


# ----------------------------------------------------------------------------
# (A,B) candidate search
# ----------------------------------------------------------------------------

def powers_list(g, x, limit):
    out = []
    cur = x
    while cur != g.e and len(out) < limit:
        out.append(cur)
        cur = g.mul[cur][x]
    return out


def gen_candidates(Hlist, e, rng, cap):
    """(A,B) subsets of H\\{e}, |A|,|B| even, |A|+|B| <= 6, deduped up to
    swapping A<->B (equivalent codes). Capped deterministically."""
    nonid = [h for h in Hlist if h != e]
    pairs = list(combinations(nonid, 2))
    quads = list(combinations(nonid, 4)) if len(nonid) >= 4 else []
    if len(pairs) > 40:
        pairs = rng.sample(pairs, 40)
    if len(quads) > 40:
        quads = rng.sample(quads, 40)
    c22 = []
    crest = []
    seen = set()

    def add(lst, A, B):
        key = (A, B) if A <= B else (B, A)
        if key in seen:
            return
        seen.add(key)
        lst.append(key)

    for A in pairs:
        for B in pairs:
            add(c22, A, B)
    for A in pairs:
        for B in quads:
            add(crest, A, B)
    for A in quads:
        for B in pairs:
            add(crest, A, B)
    half = cap // 2
    out = []
    if len(c22) > half:
        out.extend(rng.sample(c22, half))
    else:
        out.extend(c22)
    room = cap - len(out)
    if len(crest) > room:
        out.extend(rng.sample(crest, room))
    else:
        out.extend(crest)
    return out


def evaluate_candidate(g, A, B, css1, css2, anchor_order, klb, fcX, fcZ, counters):
    n = g.n
    counters["rank_computed"] += 1
    rX = rank_f2(build_rows_X(g, A, B), 2 * n, 0)
    if css1:
        rZ = rank_f2(build_rows_Z1(g, A, B), 2 * n, 0)
        orient = "both" if css2 else "o1"
    else:
        rZ = rank_f2(build_rows_X(g, B, A), 2 * n, 0)  # H_Z = [L_B | L_A]
        orient = "o2"
        require(rX == rZ, "column-swap rank invariance failed for " + g.name)
    if css1 and rX != rZ:
        counters["rank_xz_differ"] += 1
    k = 2 * n - rX - rZ
    if k < 10:
        return None
    if k >= K_MIN:
        counters["k_ge_12"] += 1
    # does <A ∪ B> generate G? (exact subgroup closure)
    gen = subgroup_closure(g.mul, g.e, sorted(set(A) | set(B)), n)
    require(gen is not None, "generated-subgroup closure overflow")
    gen_order = len(gen)
    generates_G = (gen_order == n)
    if generates_G:
        counters["kept_genG_true"] += 1
    return {
        "group": g.name,
        "order": n,
        "A_idx": A,
        "B_idx": B,
        "A": [g.word_fn(g.elements[a]) for a in A],
        "B": [g.word_fn(g.elements[b]) for b in B],
        "A_elements": [g.elements[a] for a in A],
        "B_elements": [g.elements[b] for b in B],
        "w": len(A) + len(B),
        "css_orientation": orient,
        "rank_r": rX,
        "rank_r_Z": rZ,
        "k_exact": k,
        "k_lower_bound_annihilator": klb,
        "anchor_subgroup_order": anchor_order,
        "four_cycles_X": fcX,
        "four_cycles_Z": fcZ,
        "four_cycles_total": fcX + fcZ,
        "generates_G": generates_G,
        "subgroup_generated_order": gen_order,
        "tier": 1 if generates_G else 2,
    }


def search_group(g, rng, caps, counters):
    n = g.n
    e = g.e
    mt = g.mul
    inv = g.inv
    out = []
    seen_cands = set()
    max_h = n // 6
    ranks_anchored = 0
    ranks_supp = 0
    anchored = []
    if max_h >= 3:
        subs = enumerate_subgroups(g, max_h, caps["closure_cap"])
        anchored = [s for s in subs if 3 <= len(s) <= max_h]
        anchored.sort(key=lambda s: (len(s), sorted(s)))
        if len(anchored) > caps["max_subgroups"]:
            k1 = caps["max_subgroups"] * 2 // 3
            keep = anchored[:k1]
            rest = anchored[k1:]
            need = caps["max_subgroups"] - len(keep)
            step = max(1, len(rest) // need) if need > 0 else 1
            anchored = keep + rest[::step][:need]
        for H in anchored:
            Hlist = sorted(H)
            horder = len(H)
            klb = 2 * n // horder
            for (A, B) in gen_candidates(Hlist, e, rng, caps["cand_per_subgroup"]):
                key = (A, B) if A <= B else (B, A)
                if key in seen_cands:
                    continue
                seen_cands.add(key)
                counters["evaluated"] += 1
                css1 = css_check(g, A, B, 1)
                css2 = css_check(g, A, B, 2)
                if not (css1 or css2):
                    continue
                counters["passing_css"] += 1
                # cheap exact 4-cycle screen BEFORE spending rank budget:
                # fc_total > 4 can never pass the gates (max relaxation fc<=4)
                if css1:
                    fcX = four_cycles_fast(g, A, B, "X")
                    fcZ = four_cycles_fast(g, A, B, "Z1")
                else:
                    fcX = four_cycles_fast(g, A, B, "X")
                    fcZ = four_cycles_fast(g, B, A, "X")
                if fcX + fcZ > 4:
                    counters["passing_css_fc_gt_4"] += 1
                    continue
                if ranks_anchored >= caps["ranks_anchored"]:
                    counters["passing_css_not_ranked"] += 1
                    continue
                ranks_anchored += 1
                cand = evaluate_candidate(g, A, B, css1, css2, horder, klb,
                                          fcX, fcZ, counters)
                if cand is not None:
                    out.append(cand)
    # supplementary: structured (powers of elements) + random pairs
    # + targeted GENERATING pairs (cross-subgroup anchors whose union
    #   generates G, and sampled generator pairs) so that generates_G=true
    #   candidates exist for the ranking preference
    allnonid = [x for x in range(n) if x != e]
    supp = []
    gen_cands = []
    if anchored:
        pairs_tried = 0
        for i in range(len(anchored)):
            if pairs_tried >= caps["cross_anchor_pairs"]:
                break
            for j in range(i + 1, len(anchored)):
                if pairs_tried >= caps["cross_anchor_pairs"]:
                    break
                H1 = anchored[i]
                H2 = anchored[j]
                cl = subgroup_closure(mt, e, sorted(H1 | H2), n)
                if cl is None or len(cl) < n:
                    continue
                pairs_tried += 1
                n1 = [h for h in sorted(H1) if h != e]
                n2 = [h for h in sorted(H2) if h != e]
                for A in list(combinations(n1, 2))[:3]:
                    for B in list(combinations(n2, 2))[:3]:
                        gen_cands.append((A, B))
    for _ in range(caps["gen_pairs"]):
        g1 = rng.randrange(n)
        g2 = rng.randrange(n)
        if g1 == e or g2 == e or g1 == g2:
            continue
        cl = subgroup_closure(mt, e, [g1, g2], n)
        if cl is None or len(cl) < n:
            continue
        h = mt[g1][g2]
        gen_cands.append((tuple(sorted((g1, g2))), tuple(sorted((g1, g2)))))
        gen_cands.append((tuple(sorted((g1, g2))),
                          tuple(sorted(set((h, inv[h]))))))
    supp.extend(gen_cands)
    for _ in range(caps["structured"]):
        g1 = rng.randrange(n)
        g2 = rng.randrange(n)
        if g1 == e or g2 == e:
            continue
        pa = powers_list(g, g1, 4)
        pb = powers_list(g, g2, 4)
        sa = rng.choice((2, 3))
        sb = rng.choice((2, 3))
        if len(pa) < sa or len(pb) < sb:
            continue
        supp.append((tuple(sorted(pa[:sa])), tuple(sorted(pb[:sb]))))
    for _ in range(caps["random"]):
        sa = rng.choice((1, 2, 3))
        sb = rng.choice((1, 2, 3))
        supp.append((tuple(sorted(rng.sample(allnonid, sa))),
                     tuple(sorted(rng.sample(allnonid, sb)))))
    for (A, B) in supp:
        key = (A, B) if A <= B else (B, A)
        if key in seen_cands:
            continue
        seen_cands.add(key)
        counters["evaluated"] += 1
        css1 = css_check(g, A, B, 1)
        css2 = css_check(g, A, B, 2)
        if not (css1 or css2):
            continue
        counters["passing_css"] += 1
        if css1:
            fcX = four_cycles_fast(g, A, B, "X")
            fcZ = four_cycles_fast(g, A, B, "Z1")
        else:
            fcX = four_cycles_fast(g, A, B, "X")
            fcZ = four_cycles_fast(g, B, A, "X")
        if fcX + fcZ > 4:
            counters["passing_css_fc_gt_4"] += 1
            continue
        if ranks_supp >= caps["ranks_supp"]:
            counters["passing_css_not_ranked"] += 1
            continue
        ranks_supp += 1
        cand = evaluate_candidate(g, A, B, css1, css2, None, None,
                                  fcX, fcZ, counters)
        if cand is not None:
            out.append(cand)
    return out


# ----------------------------------------------------------------------------
# Main driver
# ----------------------------------------------------------------------------

def main():
    t0 = time.monotonic_ns()
    rng = random.Random(SEED)
    self_test()

    caps = {
        "closure_cap": 6000,
        "max_subgroups": 40,
        "cand_per_subgroup": 192,
        "ranks_anchored": 400,
        "ranks_supp": 140,
        "random": 2000,
        "structured": 100,
        "cross_anchor_pairs": 30,
        "gen_pairs": 40,
    }
    counters = {
        "evaluated": 0,
        "passing_css": 0,
        "passing_css_fc_gt_4": 0,
        "passing_css_not_ranked": 0,
        "rank_computed": 0,
        "k_ge_12": 0,
        "rank_xz_differ": 0,
        "kept_genG_true": 0,
    }
    ctx = {
        "built": 0,
        "unique": 0,
        "dups": 0,
        "seen": {},
        "registry": {},
        "group_info": {},
        "kind_counts": {},
        "candidates": [],
    }

    def process(g, registry_entry):
        ctx["built"] += 1
        verify_group(g)
        inv = group_invariants(g)
        key = (g.n, inv["num_linear_characters"], tuple(inv["class_sizes"]),
               tuple(inv["order_profile"]))
        if key in ctx["seen"]:
            ctx["dups"] += 1
            ctx["seen"][key]["dups"].append(g.name)
            return
        ctx["seen"][key] = {"name": g.name, "dups": []}
        ctx["unique"] += 1
        ctx["kind_counts"][g.kind] = ctx["kind_counts"].get(g.kind, 0) + 1
        ctx["registry"][g.name] = registry_entry
        info = dict(inv)
        info["presentation"] = g.presentation
        info["kind"] = g.kind
        info["is_metacyclic"] = g.is_metacyclic
        info["dedup_key"] = key
        ctx["group_info"][g.name] = info
        for c in search_group(g, rng, caps, counters):
            c["dedup_key"] = key
            ctx["candidates"].append(c)
        if ctx["unique"] % 25 == 0:
            print("  ... unique=%d built=%d candidates=%d elapsed=%d ms" % (
                ctx["unique"], ctx["built"], len(ctx["candidates"]),
                (time.monotonic_ns() - t0) // 1000000))

    # (a) metacyclic semidirect products C_b ⋊_u C_m
    for b in range(3, ORDER_MAX + 1):
        for m in range(2, ORDER_MAX + 1):
            if not (ORDER_MIN <= b * m <= ORDER_MAX):
                continue
            for u in range(2, b):
                if math.gcd(u, b) != 1:
                    continue
                if pow(u, m, b) != 1:
                    continue
                canon = min(pow(u, k, b) for k in range(1, m + 1)
                            if math.gcd(k, m) == 1)
                if canon != u:
                    continue
                process(build_metacyclic(b, m, u),
                        (lambda b=b, m=m, u=u: build_metacyclic(b, m, u)))
    print("metacyclic done: built=%d unique=%d elapsed=%d ms" % (
        ctx["built"], ctx["unique"], (time.monotonic_ns() - t0) // 1000000))

    # (b) dicyclic groups Dic_t, order 4t in [48,100]
    for t in range(12, 26):
        process(build_dicyclic(t), (lambda t=t: build_dicyclic(t)))
    print("dicyclic done: built=%d unique=%d elapsed=%d ms" % (
        ctx["built"], ctx["unique"], (time.monotonic_ns() - t0) // 1000000))

    # (c) direct products from the library
    lib = build_library()
    for lname in sorted(lib):
        verify_group(lib[lname])
    cyclic_cache = {}

    def get_cyclic(c):
        if c not in cyclic_cache:
            cyclic_cache[c] = build_cyclic(c)
            verify_group(cyclic_cache[c], require_nonabelian=False)
        return cyclic_cache[c]

    lib_names = sorted(lib)
    for hname in lib_names:
        H = lib[hname]
        for c in range(2, ORDER_MAX + 1):
            if ORDER_MIN <= H.n * c <= ORDER_MAX:
                name = "%s × C_%d" % (hname, c)
                pres = "(%s) × (<c | c^%d=1>)" % (H.presentation, c)
                process(build_product(H, get_cyclic(c), name, pres),
                        (lambda H=H, c=c, name=name, pres=pres:
                         build_product(H, get_cyclic(c), name, pres)))
    for i in range(len(lib_names)):
        for j in range(i, len(lib_names)):
            H1 = lib[lib_names[i]]
            H2 = lib[lib_names[j]]
            if ORDER_MIN <= H1.n * H2.n <= ORDER_MAX:
                name = "%s × %s" % (lib_names[i], lib_names[j])
                pres = "(%s) × (%s)" % (H1.presentation, H2.presentation)
                process(build_product(H1, H2, name, pres),
                        (lambda H1=H1, H2=H2, name=name, pres=pres:
                         build_product(H1, H2, name, pres)))
    print("products done: built=%d unique=%d elapsed=%d ms" % (
        ctx["built"], ctx["unique"], (time.monotonic_ns() - t0) // 1000000))

    # (d) A5 alone (order 60)
    process(lib["A5"], (lambda: build_library()["A5"]))
    print("A5 done: built=%d unique=%d elapsed=%d ms" % (
        ctx["built"], ctx["unique"], (time.monotonic_ns() - t0) // 1000000))

    # ---------------- tier system: exact Tanner components for genG candidates ----
    cands = ctx["candidates"]
    rebuild_cache = {}

    def get_rebuilt(name):
        if name not in rebuild_cache:
            rebuild_cache[name] = ctx["registry"][name]()
        return rebuild_cache[name]

    for c in cands:
        if c["generates_G"]:
            g = get_rebuilt(c["group"])
            c["tanner_components"] = tanner_components(g, c["A_idx"], c["B_idx"])

    def gates_ok(c, fc_max, k_min):
        return (c["k_exact"] >= k_min and c["four_cycles_total"] <= fc_max
                and c["w"] <= W_MAX)

    tier1_strict = [c for c in cands if c["generates_G"] and gates_ok(c, 0, K_MIN)]
    tier1_fc4 = [c for c in cands if c["generates_G"] and gates_ok(c, 4, K_MIN)]
    tier1_k10 = [c for c in cands if c["generates_G"] and gates_ok(c, 4, 10)]
    tier1_stats = {
        "definition": ("Tier 1 = generates_G=true (<A∪B>=G exactly), CSS-passing, "
                       "w<=6; strict = k>=12 and four_cycles_total==0. Counts are "
                       "over rank-computed candidates (fc<=4 screen + per-group "
                       "rank caps applied)."),
        "count_strict_fc0_kge12": len(tier1_strict),
        "count_fc_le4_kge12": len(tier1_fc4),
        "count_fc_le4_kge10": len(tier1_k10),
        "distinct_groups_strict": len(set(c["dedup_key"] for c in tier1_strict)),
        "min_n_qubits_strict": min((2 * c["order"] for c in tier1_strict), default=None),
        "max_k_strict": max((c["k_exact"] for c in tier1_strict), default=None),
        "min_n_qubits_fc4_kge12": min((2 * c["order"] for c in tier1_fc4), default=None),
        "max_k_fc4_kge12": max((c["k_exact"] for c in tier1_fc4), default=None),
        "count_n_le_144_and_k_ge_12_strict": sum(
            1 for c in tier1_strict if 2 * c["order"] <= 144),
        "count_n_le_144_and_k_ge_12_fc4": sum(
            1 for c in tier1_fc4 if 2 * c["order"] <= 144),
        "count_connected_tanner_strict": sum(
            1 for c in tier1_strict if c.get("tanner_components") == 1),
        "count_connected_tanner_fc4": sum(
            1 for c in tier1_fc4 if c.get("tanner_components") == 1),
        "connected_candidates_strict": [
            {"group": c["group"], "order": c["order"], "n_qubits": 2 * c["order"],
             "k_exact": c["k_exact"], "w": c["w"],
             "four_cycles_total": c["four_cycles_total"],
             "A": c["A"], "B": c["B"],
             "A_elements": c["A_elements"], "B_elements": c["B_elements"],
             "css_orientation": c["css_orientation"]}
            for c in tier1_strict if c.get("tanner_components") == 1][:10],
        "note": ("generates_G=true does NOT guarantee a connected Tanner graph: "
                 "components = [G:K] with K=<A A^-1 ∪ B B^-1>; tanner_components "
                 "is computed exactly by union-find for every genG candidate."),
    }
    print("Tier 1 (generates_G=true) strict pool: %d candidates / %d groups; "
          "min n=%s max k=%s; n<=144&k>=12: %d (fc<=4: %d); connected Tanner: %d/%d"
          % (tier1_stats["count_strict_fc0_kge12"],
             tier1_stats["distinct_groups_strict"],
             tier1_stats["min_n_qubits_strict"], tier1_stats["max_k_strict"],
             tier1_stats["count_n_le_144_and_k_ge_12_strict"],
             tier1_stats["count_n_le_144_and_k_ge_12_fc4"],
             tier1_stats["count_connected_tanner_strict"],
             tier1_stats["count_strict_fc0_kge12"]))

    # ---------------- ranking, gates, relaxation, diversity ----------------
    # Mission: beat IBM Gross [[144,12,12]] at n<=200 -> SMALL n first.
    # Tier 1 (generates_G=true) always ranks before Tier 2 (anchored/degenerate).

    def rank_key(c):
        # (tier asc, n_qubits asc, k desc, 4-cycles asc, w asc, group, A, B)
        return (c["tier"], 2 * c["order"], -c["k_exact"], c["four_cycles_total"],
                c["w"], c["group"], c["A"], c["B"])

    strict = [c for c in cands if c["k_exact"] >= K_MIN
              and c["four_cycles_total"] == 0 and c["w"] <= W_MAX]
    relax1 = [c for c in cands if c["k_exact"] >= K_MIN
              and c["four_cycles_total"] <= 4 and c["w"] <= W_MAX]
    relax2 = [c for c in cands if c["k_exact"] >= 10
              and c["four_cycles_total"] <= 4 and c["w"] <= W_MAX]

    def select_diverse(pool, cap_per_group=2, size=SHORTLIST_SIZE):
        """Greedy over rank-sorted pool, at most cap_per_group entries per
        distinct group (dedup key)."""
        counts = {}
        sel = []
        for c in sorted(pool, key=rank_key):
            dk = c["dedup_key"]
            if counts.get(dk, 0) >= cap_per_group:
                continue
            counts[dk] = counts.get(dk, 0) + 1
            sel.append(c)
            if len(sel) >= size:
                break
        return sel, len(counts)

    top = []
    level = 2
    distinct = 0
    pool_distinct = {}
    for lvl, pool in ((0, strict), (1, relax1), (2, relax2)):
        pool_distinct[lvl] = len(set(c["dedup_key"] for c in pool))
        sel, d = select_diverse(pool)
        if len(sel) >= SHORTLIST_SIZE or lvl == 2:
            top, level, distinct = sel, lvl, d
            break
    print("gate pools: strict=%d relax_fc<=4=%d relax_k>=10=%d -> level=%d, "
          "selected=%d, distinct groups=%d (pool distinct: %s)"
          % (len(strict), len(relax1), len(relax2), level, len(top), distinct,
             pool_distinct))

    # ---------------- independent verification of the top entries ----------------
    for c in top:
        g = ctx["registry"][c["group"]]()
        verify_group(g)
        require(g.n == c["order"], "rebuilt group order mismatch")
        A = c["A_idx"]
        B = c["B_idx"]
        css1 = css_check(g, A, B, 1)
        css2 = css_check(g, A, B, 2)
        require(css1 or css2, "CSS re-verification failed for " + c["group"])
        rX2 = rank_f2(build_rows_X(g, A, B), 2 * g.n, 1)
        if css1:
            rZ2 = rank_f2(build_rows_Z1(g, A, B), 2 * g.n, 1)
        else:
            rZ2 = rank_f2(build_rows_X(g, B, A), 2 * g.n, 1)
        require(rX2 == c["rank_r"] and rZ2 == c["rank_r_Z"],
                "independent rank mismatch for " + c["group"])
        require(2 * g.n - rX2 - rZ2 == c["k_exact"], "k mismatch for " + c["group"])
        if c["css_orientation"] == "o2":
            fcX_b = four_cycles_brute(g, A, B, "X")
            fcZ_b = four_cycles_brute(g, A, B, "Z2")
        else:
            fcX_b = four_cycles_brute(g, A, B, "X")
            fcZ_b = four_cycles_brute(g, A, B, "Z1")
        require(fcX_b == c["four_cycles_X"] and fcZ_b == c["four_cycles_Z"],
                "brute 4-cycle mismatch for " + c["group"])
        gen2 = subgroup_closure(g.mul, g.e, sorted(set(A) | set(B)), g.n)
        require(gen2 is not None and len(gen2) == c["subgroup_generated_order"]
                and (len(gen2) == g.n) == c["generates_G"],
                "generates_G mismatch for " + c["group"])
        # exact Tanner components + independent cross-check via K=<AA^-1 ∪ BB^-1>
        tc = tanner_components(g, A, B)
        ratios = set()
        for a1 in A:
            for a2 in A:
                ratios.add(g.mul[a2][g.inv[a1]])
        for b1 in B:
            for b2 in B:
                ratios.add(g.mul[b2][g.inv[b1]])
        K = subgroup_closure(g.mul, g.e, sorted(ratios), g.n)
        require(K is not None and g.n % len(K) == 0 and tc == g.n // len(K),
                "tanner components cross-check failed for " + c["group"])
        c["tanner_components"] = tc
        c["tanner_components_verified"] = True
        c["rank_independent_verified"] = True
        c["four_cycles_brute_verified"] = True
        c["generates_G_verified"] = True
    print("top-%d independently re-verified (rank mode 1, brute 4-cycles, CSS,"
          " generates_G, tanner components + K-formula cross-check)" % len(top))

    # ---------------- irrep degree analysis for shortlisted groups ----------------
    irrep_cache = {}
    for c in top:
        gn = c["group"]
        if gn not in irrep_cache:
            info = ctx["group_info"][gn]
            irrep_cache[gn] = irreducible_degree_analysis(
                c["order"], info["num_conjugacy_classes"],
                info["num_linear_characters"])
        c["irreducible_degree_analysis"] = irrep_cache[gn]

    # ---------------- assemble output ----------------
    orient_str = {
        "o1": "H_Z=[L_{B^-1}|L_{A^-1}]",
        "o2": "H_Z=[L_B|L_A]",
        "both": "both hold; H_Z=[L_{B^-1}|L_{A^-1}] used",
    }
    shortlist = []
    for i, c in enumerate(top):
        info = ctx["group_info"][c["group"]]
        gates = []
        if c["four_cycles_total"] > 0:
            gates.append("four_cycles<=4")
        if c["k_exact"] < K_MIN:
            gates.append("k>=10")
        flags = []
        if c["tier"] == 2:
            flags.append("degenerate_disconnected: tier 2, generates_G=false; "
                         "<A∪B> proper subgroup (order %d); Tanner graph splits "
                         "into %d components" % (c["subgroup_generated_order"],
                                                 c.get("tanner_components")))
        elif c.get("tanner_components", 1) != 1:
            flags.append("generates_G=true but Tanner graph has %d components "
                         "(K=<AA^-1∪BB^-1> proper)" % c["tanner_components"])
        shortlist.append({
            "rank": i + 1,
            "group": c["group"],
            "presentation": info["presentation"],
            "order": c["order"],
            "n_qubits": 2 * c["order"],
            "is_metacyclic": info["is_metacyclic"],
            "group_kind": info["kind"],
            "center_order": info["center_order"],
            "num_conjugacy_classes": info["num_conjugacy_classes"],
            "class_sizes": info["class_sizes"],
            "derived_subgroup_order": info["derived_subgroup_order"],
            "num_linear_characters": info["num_linear_characters"],
            "exponent": info["exponent"],
            "order_profile": info["order_profile"],
            "irreducible_degree_analysis": c["irreducible_degree_analysis"],
            "A": c["A"],
            "B": c["B"],
            "A_elements": c["A_elements"],
            "B_elements": c["B_elements"],
            "w": c["w"],
            "css_orientation": orient_str[c["css_orientation"]],
            "css_condition_verified": True,
            "rank_r": c["rank_r"],
            "rank_r_Z": c["rank_r_Z"],
            "k_exact": c["k_exact"],
            "k_lower_bound_annihilator": c["k_lower_bound_annihilator"],
            "anchor_subgroup_order": c["anchor_subgroup_order"],
            "four_cycles_X": c["four_cycles_X"],
            "four_cycles_Z": c["four_cycles_Z"],
            "four_cycles_total": c["four_cycles_total"],
            "generates_G": c["generates_G"],
            "subgroup_generated_order": c["subgroup_generated_order"],
            "tier": c["tier"],
            "degenerate_disconnected": c["tier"] == 2,
            "tanner_components": c.get("tanner_components"),
            "component_count": c.get("tanner_components"),
            "connected_tanner": c.get("tanner_components") == 1,
            "tanner_components_verified": c.get("tanner_components_verified", False),
            "flags": flags,
            "rank_independent_verified": c.get("rank_independent_verified", False),
            "four_cycles_brute_verified": c.get("four_cycles_brute_verified", False),
            "generates_G_verified": c.get("generates_G_verified", False),
            "gates_relaxed": gates,
        })

    dup_examples = []
    for v in ctx["seen"].values():
        for d in v["dups"][:2]:
            dup_examples.append("%s  (duplicate of %s)" % (d, v["name"]))
        if len(dup_examples) >= 10:
            break

    out = {
        "task": "READY-3 Task B sub-200 metacyclic/non-abelian qLDPC sieve",
        "construction": (
            "Two-block group-algebra CSS code: qubits indexed by G x {0,1}, "
            "n=2|G|. (L_S)_{x,y}=#{s in S: s*y=x} mod 2. H_X=[L_A|L_B], "
            "H_Z=[L_{B^-1}|L_{A^-1}] (orientation 1; alternative orientation 2: "
            "H_Z=[L_B|L_A]). CSS condition checked exactly per (A,B): for every "
            "g, parity of #{ab=g} equals parity of #{ba=g} (orientation 1), or "
            "parity of #{a*b^-1=g} equals #{b*a^-1=g} (orientation 2). "
            "k = 2|G| - rank_F2(H_X) - rank_F2(H_Z) with both ranks computed exactly by "
            "bitset Gaussian elimination (orientation 2: rank(H_Z)=rank(H_X) by "
            "column swap; orientation 1: ranks computed separately, they can "
            "differ in non-abelian groups). "
            "4-cycles counted exactly in both Tanner graphs. Screening only; "
            "no certified distances."),
        "seed": SEED,
        "groups_enumerated": ctx["built"],
        "groups_nonabelian": ctx["unique"],
        "groups_note": ("groups_enumerated = all groups built and axiom-verified "
                        "(incl. duplicates); groups_nonabelian = unique non-abelian "
                        "groups after dedup by (order, |G/G'|, class-size multiset, "
                        "element-order profile)"),
        "groups_duplicates_skipped": ctx["dups"],
        "duplicate_examples": dup_examples[:10],
        "group_kind_counts": ctx["kind_counts"],
        "candidates_evaluated": counters["evaluated"],
        "candidates_passing_css": counters["passing_css"],
        "candidates_passing_css_fc_gt_4_not_ranked": counters["passing_css_fc_gt_4"],
        "candidates_passing_css_not_ranked": counters["passing_css_not_ranked"],
        "candidates_rank_computed": counters["rank_computed"],
        "candidates_k_ge_12": counters["k_ge_12"],
        "candidates_kept_generates_G_true": counters["kept_genG_true"],
        "rank_x_ne_z_count_orientation1": counters["rank_xz_differ"],
        "caps": caps,
        "mission": ("beat IBM Gross [[144,12,12]] at n<=200: small n_qubits is "
                    "prioritized over large k; Tier 1 (generates_G=true, connected "
                    "Tanner graph) always ranks before Tier 2 (anchored, "
                    "degenerate/disconnected)"),
        "ranking": ("tier ascending (1=generates_G true first), n_qubits ascending, "
                    "k_exact descending, four_cycles_total ascending, w ascending, "
                    "group name, A, B"),
        "tier_system": tier1_stats,
        "tier_counts_in_shortlist": {
            "tier1": sum(1 for e in shortlist if e["tier"] == 1),
            "tier2": sum(1 for e in shortlist if e["tier"] == 2),
        },
        "diversity_cap_per_group": 2,
        "diversity_note": ("at most 2 shortlist entries per distinct group (dedup "
                           "key); shortlist spans %d distinct groups" % distinct),
        "distinct_groups_in_shortlist": distinct,
        "gates": "w<=6, k>=12, CSS verified, four_cycles_total==0 preferred; relax fc<=4 then k>=10",
        "relaxation_level": level,
        "gate_pool_sizes": {"strict": len(strict), "fc_le_4": len(relax1),
                            "k_ge_10": len(relax2)},
        "gate_pool_distinct_groups": pool_distinct,
        "runtime_ms": (time.monotonic_ns() - t0) // 1000000,
        "shortlist": shortlist,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=1)

    # ---------------- notes ----------------
    lines = []
    lines.append("# metacyclic_sieve notes (READY-3 Task B)")
    lines.append("")
    lines.append("Screening sieve for two-block group-algebra CSS codes, n=2|G| in [96,200],")
    lines.append("|G| in [48,100], non-abelian groups only, w=|A|+|B|<=6, k>=12, 4-cycle screen.")
    lines.append("")
    lines.append("## Counts")
    lines.append("- groups built & axiom-verified (incl. duplicates): %d" % ctx["built"])
    lines.append("- unique non-abelian groups after dedup: %d (kinds: %s)"
                 % (ctx["unique"], ctx["kind_counts"]))
    lines.append("- duplicates skipped (labelled): %d" % ctx["dups"])
    lines.append("- (A,B) candidates CSS-checked: %d" % counters["evaluated"])
    lines.append("- passing CSS (either orientation): %d (of which fc>4, not ranked: %d)"
                 % (counters["passing_css"], counters["passing_css_fc_gt_4"]))
    lines.append("- exact ranks computed: %d (capped per group: %s)"
                 % (counters["rank_computed"], caps))
    lines.append("- with k>=12: %d" % counters["k_ge_12"])
    lines.append("- gate pools: strict(fc=0,k>=12)=%d, fc<=4=%d, k>=10=%d; relaxation level=%d"
                 % (len(strict), len(relax1), len(relax2), level))
    lines.append("- runtime: %d ms" % out["runtime_ms"])
    lines.append("")
    lines.append("## Tier system")
    lines.append("- Tier 1 = generates_G=true (<A∪B>=G exactly); Tier 2 = anchored")
    lines.append("  generates_G=false (degenerate/disconnected Tanner graph).")
    lines.append("- Tier 1 strict (CSS-passing, w<=6, k>=12, fc=0): %d candidates / %d groups;"
                 % (tier1_stats["count_strict_fc0_kge12"],
                    tier1_stats["distinct_groups_strict"]))
    lines.append("  min n=%s, max k=%s; with n<=144 & k>=12: %d (fc<=4 relaxed: %d);"
                 % (tier1_stats["min_n_qubits_strict"], tier1_stats["max_k_strict"],
                    tier1_stats["count_n_le_144_and_k_ge_12_strict"],
                    tier1_stats["count_n_le_144_and_k_ge_12_fc4"]))
    lines.append("  connected Tanner (components==1): %d of %d strict."
                 % (tier1_stats["count_connected_tanner_strict"],
                    tier1_stats["count_strict_fc0_kge12"]))
    lines.append("- shortlist tier counts: tier1=%d tier2=%d."
                 % (sum(1 for e in shortlist if e["tier"] == 1),
                    sum(1 for e in shortlist if e["tier"] == 2)))
    lines.append("- tanner_components computed exactly (union-find) for every")
    lines.append("  shortlisted entry; cross-checked against [G:K], K=<AA^-1∪BB^-1>.")
    lines.append("- IMPORTANT exact finding: generates_G=true does NOT imply a")
    lines.append("  connected Tanner graph. Of %d Tier-1 strict candidates only %d"
                 % (tier1_stats["count_strict_fc0_kge12"],
                    tier1_stats["count_connected_tanner_strict"]))
    lines.append("  have tanner_components==1 (see tier_system.connected_candidates_strict")
    lines.append("  in the JSON). Connectivity is governed by K=<AA^-1∪BB^-1>=G,")
    lines.append("  not by <A∪B>=G. A K=G-targeted search is the next step if")
    lines.append("  connected codes are required.")
    lines.append("")
    lines.append("## Top 5 shortlist entries")
    for e in shortlist[:5]:
        lines.append("- #%d tier%d %s | n=%d k=%d w=%d fc=%d+%d genG=%s comp=%s anchor=%s"
                     % (e["rank"], e["tier"], e["group"], e["n_qubits"], e["k_exact"],
                        e["w"], e["four_cycles_X"], e["four_cycles_Z"],
                        e["generates_G"], e["tanner_components"],
                        e["anchor_subgroup_order"]))
    lines.append("")
    lines.append("## Diversity / ranking")
    lines.append("- ranking: n_qubits asc, k desc, 4-cycles asc, w asc, generates_G")
    lines.append("  true first, group name (mission: beat IBM Gross [[144,12,12]] at n<=200).")
    lines.append("- diversity cap: at most 2 entries per distinct group (dedup key);")
    lines.append("  shortlist spans %d distinct groups (pool distinct: %s)."
                 % (distinct, pool_distinct))
    lines.append("")
    lines.append("## Gates relaxed")
    if level == 0:
        lines.append("- none: %d candidates passed all strict gates (w<=6, k>=12, fc=0)."
                     % len(strict))
    else:
        lines.append("- relaxation level %d was needed; per-entry marks in JSON `gates_relaxed`."
                     % level)
    lines.append("")
    lines.append("## Caveats (honest)")
    lines.append("- SCREENING ONLY: no certified circuit distance d_circ; distance/hook")
    lines.append("  analysis deferred to the later exact solver (Astra).")
    lines.append("- irreducible_degree_analysis is a consistency enumeration over divisor")
    lines.append("  multisets, NOT a computed character table.")
    lines.append("- subgroup enumeration and (A,B) enumeration are capped per group")
    lines.append("  (deterministic, seeded); exact k is computed only for the capped")
    lines.append("  ranked subset, so this is not an exhaustive search.")
    lines.append("- dedup key (order, |G/G'|, class sizes, order profile) is an approximate")
    lines.append("  isomorphism filter; some non-isomorphic groups may be merged.")
    lines.append("- candidates with four_cycles_total>4 are never ranked (they cannot")
    lines.append("  pass the gates even fully relaxed); exact k is computed only for")
    lines.append("  the capped fc<=4 subset, so this is not an exhaustive search.")
    lines.append("- generates_G=true does NOT imply a connected Tanner graph")
    lines.append("  (components = [G:K], K=<AA^-1∪BB^-1>); exact component counts")
    lines.append("  are reported per entry. Tier 2 entries are degenerate")
    lines.append("  (disconnected, distance capped by small components).")
    lines.append("- high-k anchored candidates can still have poor distance; this is a")
    lines.append("  screening shortlist for the later exact distance solver only.")
    lines.append("")
    with open(OUT_NOTES, "w") as f:
        f.write("\n".join(lines))

    # ---------------- stdout summary ----------------
    print("")
    print("=== metacyclic_sieve summary ===")
    print("groups built+verified: %d | unique non-abelian: %d | dups skipped: %d"
          % (ctx["built"], ctx["unique"], ctx["dups"]))
    print("kind counts: %s" % ctx["kind_counts"])
    print("candidates evaluated: %d | passing CSS: %d | rank-computed: %d | k>=12: %d"
          % (counters["evaluated"], counters["passing_css"],
             counters["rank_computed"], counters["k_ge_12"]))
    print("gate pools strict/fc<=4/k>=10: %d/%d/%d | relaxation level: %d"
          % (len(strict), len(relax1), len(relax2), level))
    print("shortlist size: %d | distinct groups: %d | tier1/tier2: %d/%d | runtime: %d ms"
          % (len(shortlist), distinct,
             sum(1 for e in shortlist if e["tier"] == 1),
             sum(1 for e in shortlist if e["tier"] == 2), out["runtime_ms"]))
    print("Tier 1 strict pool: %d candidates / %d groups | min n=%s max k=%s | "
          "n<=144&k>=12: %d (fc<=4: %d) | connected: %d"
          % (tier1_stats["count_strict_fc0_kge12"],
             tier1_stats["distinct_groups_strict"],
             tier1_stats["min_n_qubits_strict"], tier1_stats["max_k_strict"],
             tier1_stats["count_n_le_144_and_k_ge_12_strict"],
             tier1_stats["count_n_le_144_and_k_ge_12_fc4"],
             tier1_stats["count_connected_tanner_strict"]))
    print("top 10 (tier | group | order | n | k | w | fc_X+fc_Z | genG | tanner_comp):")
    for e in shortlist[:10]:
        print("  #%d t%d %-28s ord=%3d n=%3d k=%3d w=%d fc=%d+%d genG=%-5s comp=%s"
              % (e["rank"], e["tier"], e["group"][:28], e["order"], e["n_qubits"],
                 e["k_exact"], e["w"], e["four_cycles_X"], e["four_cycles_Z"],
                 e["generates_G"], e["tanner_components"]))
    print("wrote %s" % OUT_JSON)
    print("wrote %s" % OUT_NOTES)


if __name__ == "__main__":
    main()
