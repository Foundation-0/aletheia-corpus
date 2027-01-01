#!/usr/bin/env python3
"""Exact integer oracle for the ferromagnetic Lee-Yang quotient.

Pal_n^G(x) is defined by the moment transform. With x = exp(-2K) and
p_m(x) = sum_{|S|=m} x^{cut(S)}, cut(S) the total weight of edges with
exactly one end in S,

    G_1 = -p_1,
    G_m = -m p_m - sum_{j=1}^{m-1} G_j p_{m-j},
    (1-x)^n Pal_n^G(x) = binom(2n-1, n-1) |V|
        + sum_{m=1}^{n} binom(2n, n+m) G_m(x).

All arithmetic is int or fractions.Fraction. No floating point.
"""

from __future__ import annotations

import hashlib
import random
import sys
from fractions import Fraction


class OracleError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise OracleError(msg)


def ptrim(p: list[int]) -> list[int]:
    i = len(p) - 1
    while i > 0 and p[i] == 0:
        i -= 1
    return p[: i + 1] if p else [0]


def padd(a: list[int], b: list[int]) -> list[int]:
    if len(a) < len(b):
        a, b = b, a
    out = a[:]
    for i, v in enumerate(b):
        out[i] += v
    return ptrim(out)


def psub(a: list[int], b: list[int]) -> list[int]:
    out = a[:] + [0] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        out[i] -= v
    return ptrim(out)


def pscale(a: list[int], s: int) -> list[int]:
    if s == 0 or a == [0]:
        return [0]
    return ptrim([c * s for c in a])


def pmul(a: list[int], b: list[int]) -> list[int]:
    if a == [0] or b == [0]:
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av == 0:
            continue
        for j, bv in enumerate(b):
            if bv:
                out[i + j] += av * bv
    return ptrim(out)


def monom(k: int, coeff: int = 1) -> list[int]:
    if coeff == 0:
        return [0]
    return [0] * k + [coeff]


_BINOM: dict[tuple[int, int], int] = {}


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k2 = min(k, n - k)
    key = (n, k2)
    hit = _BINOM.get(key)
    if hit is not None:
        return hit
    c = 1
    for i in range(k2):
        c = c * (n - i) // (i + 1)
    _BINOM[key] = c
    return c


def div_1mx(p: list[int], n: int) -> list[int]:
    cur = ptrim(p)
    for _ in range(n):
        if sum(cur) != 0:
            raise OracleError("not divisible by (1-x)")
        if cur == [0]:
            return [0]
        acc = 0
        quot: list[int] = []
        for coef in cur[:-1]:
            acc += coef
            quot.append(acc)
        if acc + cur[-1] != 0:
            raise OracleError("division residual")
        cur = ptrim(quot) if quot else [0]
    return cur


def one_minus_pow(d: int) -> list[int]:
    if d <= 0:
        return [0]
    poly = [0] * (d + 1)
    poly[0] = 1
    poly[d] = -1
    return poly


def binom_1px(n: int) -> list[int]:
    poly = [1]
    step = [1, 1]
    for _ in range(n):
        poly = pmul(poly, step)
    return poly


def degree_seq(nv: int, edges: list[tuple[int, int, int]]) -> list[int]:
    deg = [0] * nv
    for u, v, w in edges:
        deg[u] += w
        deg[v] += w
    return deg


def pal1_closed(nv: int, edges: list[tuple[int, int, int]]) -> list[int]:
    deg = degree_seq(nv, edges)
    top = max(deg) if deg else 0
    if top == 0:
        return [0]
    return [sum(1 for d in deg if d >= k + 1) for k in range(top)]


def pal2_closed(nv: int, edges: list[tuple[int, int, int]]) -> list[int]:
    deg = degree_seq(nv, edges)
    total = [0]
    bracket = [0]
    for dv in deg:
        om = one_minus_pow(dv)
        total = padd(total, pmul(om, om))
        bracket = padd(bracket, om)
    for u, v, w in edges:
        shift = deg[u] + deg[v] - 2 * w
        require(shift >= 0, "negative edge shift in n=2 formula")
        term = pmul(monom(shift), one_minus_pow(2 * w))
        bracket = psub(bracket, term)
    total = padd(total, pscale(bracket, 2))
    return div_1mx(total, 2)


def subset_buckets(nv: int, edges: list[tuple[int, int, int]], max_m: int) -> list[dict[int, int]]:
    buckets: list[dict[int, int]] = [{} for _ in range(max_m + 1)]
    buckets[0][0] = 1
    inc: list[list[tuple[int, int]]] = [[] for _ in range(nv)]
    for u, v, w in edges:
        inc[u].append((v, w))
        inc[v].append((u, w))
    full = 1 << nv
    for mask in range(1, full):
        m = mask.bit_count()
        if m > max_m:
            continue
        cut = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            bit = 1 << u
            for v, w in inc[u]:
                if (mask & (1 << v)) == 0:
                    cut += w
            mm ^= bit
        bucket = buckets[m]
        bucket[cut] = bucket.get(cut, 0) + 1
    return buckets


def buckets_to_polys(buckets: list[dict[int, int]]) -> list[list[int]]:
    out: list[list[int]] = []
    for bucket in buckets:
        if not bucket:
            out.append([0])
            continue
        poly = [0] * (max(bucket) + 1)
        for exp, coef in bucket.items():
            poly[exp] = coef
        out.append(ptrim(poly))
    return out


def cumulants(polys: list[list[int]], max_n: int) -> list[list[int]]:
    g_list: list[list[int]] = [[0]] * (max_n + 1)
    for m in range(1, max_n + 1):
        acc = pscale(polys[m], -m)
        for j in range(1, m):
            acc = psub(acc, pmul(g_list[j], polys[m - j]))
        g_list[m] = ptrim(acc)
    return g_list


def assemble(nv: int, g_list: list[list[int]], n: int) -> list[int]:
    total = [binom(2 * n - 1, n - 1) * nv]
    for m in range(1, n + 1):
        total = padd(total, pscale(g_list[m], binom(2 * n, n + m)))
    return div_1mx(total, n)


def pal_table(nv: int, edges: list[tuple[int, int, int]], max_n: int) -> list[list[int]]:
    buckets = subset_buckets(nv, edges, max_n)
    polys = buckets_to_polys(buckets)
    expect = [0]
    for dv in degree_seq(nv, edges):
        expect = padd(expect, monom(dv))
    require(polys[1] == expect, "p_1 does not match vertex degrees")
    if nv <= max_n:
        for k in range(nv + 1):
            require(polys[k] == polys[nv - k], "spin-flip symmetry failed")
    g_list = cumulants(polys, max_n)
    return [assemble(nv, g_list, n) if n else [1] for n in range(max_n + 1)]


def normalize(nv: int, edges: list[tuple[int, int, int]]) -> tuple[int, tuple[tuple[int, int, int], ...]]:
    acc: dict[tuple[int, int], int] = {}
    for u, v, w in edges:
        require(0 <= u < nv and 0 <= v < nv and u != v, "bad edge")
        require(isinstance(w, int) and w > 0, "weight must be a positive integer")
        a, b = (u, v) if u < v else (v, u)
        acc[(a, b)] = acc.get((a, b), 0) + w
    packed = tuple(sorted((a, b, w) for (a, b), w in acc.items()))
    return nv, packed


def is_connected(nv: int, edges: list[tuple[int, int, int]]) -> bool:
    if nv <= 1:
        return True
    parent = list(range(nv))

    def find(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for u, v, _w in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[rv] = ru
    root = find(0)
    return all(find(i) == root for i in range(nv))


def defects(poly: list[int]) -> list[int]:
    if len(poly) < 3:
        return []
    return [poly[k] * poly[k] - poly[k - 1] * poly[k + 1] for k in range(1, len(poly) - 1)]


def weak_lc(poly: list[int]) -> bool:
    return all(d >= 0 for d in defects(poly))


def is_unimodal(poly: list[int]) -> bool:
    i = 1
    while i < len(poly) and poly[i] >= poly[i - 1]:
        i += 1
    while i < len(poly) and poly[i] <= poly[i - 1]:
        i += 1
    return i == len(poly)


def is_palindrome(poly: list[int]) -> bool:
    return poly == poly[::-1]


def fmt_poly(poly: list[int]) -> str:
    if len(poly) <= 48:
        return ",".join(str(c) for c in poly)
    head = ",".join(str(c) for c in poly[:8])
    tail = ",".join(str(c) for c in poly[-8:])
    digest = hashlib.sha256(",".join(str(c) for c in poly).encode("ascii")).hexdigest()
    return "deg=%d;min=%d;head=%s;tail=%s;sha256=%s" % (len(poly) - 1, min(poly), head, tail, digest)


def fmt_edges(edges: list[tuple[int, int, int]] | tuple[tuple[int, int, int], ...]) -> str:
    if not edges:
        return "-"
    return ",".join("%d-%d:%d" % (u, v, w) for u, v, w in edges)


# --- exact real-root and unit-circle tests (Fraction only) ---

def ftrim(p: list[Fraction]) -> list[Fraction]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def feval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def fdeg(p: list[Fraction]) -> int:
    p = ftrim(p[:])
    if p == [Fraction(0)]:
        return -1
    return len(p) - 1


def frem(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = ftrim(a[:])
    b = ftrim(b[:])
    require(b != [Fraction(0)], "zero divisor in remainder")
    while fdeg(a) >= fdeg(b):
        shift = fdeg(a) - fdeg(b)
        factor = a[-1] / b[-1]
        for i, bv in enumerate(b):
            a[i + shift] -= factor * bv
        a = ftrim(a)
    return a


def fderiv(p: list[Fraction]) -> list[Fraction]:
    return ftrim([Fraction(i) * p[i] for i in range(1, len(p))])


def fgcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a, b = ftrim(a[:]), ftrim(b[:])
    while b != [Fraction(0)]:
        a, b = b, frem(a, b)
    return a


def sturm_chain(p: list[Fraction]) -> list[list[Fraction]]:
    p0 = ftrim(p[:])
    if fdeg(p0) <= 0:
        return [p0]
    chain = [p0, fderiv(p0)]
    while chain[-1] != [Fraction(0)]:
        chain.append(ftrim([-c for c in frem(chain[-2], chain[-1])]))
        if len(chain) > fdeg(p0) + 3:
            break
    if chain[-1] == [Fraction(0)]:
        chain.pop()
    return chain


def sign_variations(chain: list[list[Fraction]], where: Fraction | str) -> int:
    prev = 0
    changes = 0
    for poly in chain:
        if where == "pinf":
            s = 1 if poly[-1] > 0 else -1
        elif where == "ninf":
            s = 1 if poly[-1] > 0 else -1
            if (len(poly) - 1) % 2:
                s = -s
        else:
            val = feval(poly, where)  # type: ignore[arg-type]
            if val == 0:
                continue
            s = 1 if val > 0 else -1
        if prev != 0 and s != prev:
            changes += 1
        prev = s
    return changes


def distinct_real_roots(p: list[Fraction]) -> tuple[int, int, bool]:
    p = ftrim(p[:])
    deg = fdeg(p)
    if deg <= 0:
        return 0, deg, True
    chain = sturm_chain(p)
    nreal = sign_variations(chain, "ninf") - sign_variations(chain, "pinf")
    g = fgcd(p, fderiv(p))
    sdeg = deg - max(fdeg(g), 0)
    return nreal, sdeg, nreal == sdeg


def div_root(p: list[Fraction], root: Fraction) -> list[Fraction]:
    p = ftrim(p[:])
    acc = Fraction(0)
    hi: list[Fraction] = []
    for c in reversed(p):
        acc = c + acc * root
        hi.append(acc)
    rem = hi.pop()
    require(rem == 0, "exact root division failed")
    return ftrim(list(reversed(hi)))


def roots_in_closed_interval(p: list[Fraction], lo: Fraction, hi: Fraction) -> bool:
    guard = 0
    while fdeg(p) >= 1 and feval(p, lo) == 0 and guard < 32:
        p = div_root(p, lo)
        guard += 1
    guard = 0
    while fdeg(p) >= 1 and feval(p, hi) == 0 and guard < 32:
        p = div_root(p, hi)
        guard += 1
    if fdeg(p) <= 0:
        return True
    _nreal, _sdeg, all_real = distinct_real_roots(p)
    if not all_real:
        return False
    chain = sturm_chain(p)
    left = sign_variations(chain, "ninf") - sign_variations(chain, lo)
    right = sign_variations(chain, hi) - sign_variations(chain, "pinf")
    return left == 0 and right == 0


def div_t_plus_one(p: list[Fraction]) -> list[Fraction]:
    acc = Fraction(0)
    quot: list[Fraction] = []
    for c in p[:-1]:
        acc = c - acc
        quot.append(acc)
    require(p[-1] - acc == 0, "not divisible by (t+1)")
    return ftrim(quot)


def zeros_on_unit_circle(coeffs: list[Fraction]) -> bool:
    c = ftrim(coeffs[:])
    n = fdeg(c)
    if n <= 0:
        return True
    for k in range(n + 1):
        require(c[k] == c[n - k], "fugacity polynomial is not reciprocal")
    # Bound by the original degree. Comparing against the shrinking degree
    # stops one factor early on (t+1)^n for n >= 4.
    limit = n + 1
    guard = 0
    while n >= 1 and feval(c, Fraction(-1)) == 0 and guard < limit:
        c = div_t_plus_one(c)
        n = fdeg(c)
        guard += 1
    if n <= 0:
        return True
    if n % 2 == 1:
        return False
    m = n // 2
    phis: list[list[Fraction]] = [[Fraction(2)], [Fraction(0), Fraction(1)]]
    for _k in range(2, m + 1):
        umul = [Fraction(0)] + phis[-1]
        prev = phis[-2]
        nxt = umul[:] + [Fraction(0)] * max(0, len(prev) - len(umul))
        for i, v in enumerate(prev):
            nxt[i] -= v
        phis.append(ftrim(nxt))
    bpoly = [c[m]]
    for j in range(1, m + 1):
        term = [coef * c[m + j] for coef in phis[j]]
        width = max(len(bpoly), len(term))
        acc = [Fraction(0)] * width
        for i, v in enumerate(bpoly):
            acc[i] += v
        for i, v in enumerate(term):
            acc[i] += v
        bpoly = ftrim(acc)
    return roots_in_closed_interval(bpoly, Fraction(-2), Fraction(2))


def fugacity_coeffs(nv: int, edges: list[tuple[int, int, int]], x0: Fraction) -> list[Fraction]:
    coefs = [Fraction(0)] * (nv + 1)
    coefs[0] = Fraction(1)
    inc: list[list[tuple[int, int]]] = [[] for _ in range(nv)]
    for u, v, w in edges:
        inc[u].append((v, w))
        inc[v].append((u, w))
    for mask in range(1, 1 << nv):
        m = mask.bit_count()
        cut = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            for v, w in inc[u]:
                if (mask & (1 << v)) == 0:
                    cut += w
            mm ^= lsb
        coefs[m] += x0 ** cut
    return coefs


# --- antiferromagnetic control, Laurent dictionaries ---

def ltrim(d: dict[int, int]) -> dict[int, int]:
    return {k: v for k, v in d.items() if v}


def ladd(a: dict[int, int], b: dict[int, int], s: int = 1) -> dict[int, int]:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + s * v
    return ltrim(out)


def lmul(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
    out: dict[int, int] = {}
    for i, av in a.items():
        for j, bv in b.items():
            out[i + j] = out.get(i + j, 0) + av * bv
    return ltrim(out)


def lscale(a: dict[int, int], s: int) -> dict[int, int]:
    if s == 0:
        return {}
    return ltrim({k: v * s for k, v in a.items()})


def af_pal_n1_single_edge() -> dict[int, int]:
    """One antiferromagnetic edge of strength 1, normalized at the empty set.

    Relative weight of a cut edge is x^{-1}. The n=1 quotient is -2 x^{-1}.
    """
    p1 = {-1: 2}
    g1 = lscale(p1, -1)
    c1 = ladd({0: 2}, g1)
    # x * C = -2 (1-x), so Pal = -2 x^{-1}
    return c1


# --- graph builders ---

def cycle(n: int, w: int = 1) -> tuple[int, list[tuple[int, int, int]]]:
    return n, [(i, (i + 1) % n, w) for i in range(n)]


def path(weights: list[int]) -> tuple[int, list[tuple[int, int, int]]]:
    return len(weights) + 1, [(i, i + 1, w) for i, w in enumerate(weights)]


def star(leaf_weights: list[int]) -> tuple[int, list[tuple[int, int, int]]]:
    return len(leaf_weights) + 1, [(0, i + 1, w) for i, w in enumerate(leaf_weights)]


def complete(n: int, w: int = 1) -> tuple[int, list[tuple[int, int, int]]]:
    edges = [(i, j, w) for i in range(n) for j in range(i + 1, n)]
    return n, edges


def complete_bipartite(a: int, b: int, w: int = 1) -> tuple[int, list[tuple[int, int, int]]]:
    edges = [(i, a + j, w) for i in range(a) for j in range(b)]
    return a + b, edges


def circulant(n: int, steps: dict[int, int]) -> tuple[int, list[tuple[int, int, int]]]:
    acc: dict[tuple[int, int], int] = {}
    for i in range(n):
        for s, w in steps.items():
            j = (i + s) % n
            if i == j or w <= 0:
                continue
            a, b = (i, j) if i < j else (j, i)
            acc[(a, b)] = w
    return n, [(a, b, w) for (a, b), w in sorted(acc.items())]


def prism(n: int, rim: int, spoke: int) -> tuple[int, list[tuple[int, int, int]]]:
    edges = []
    for i in range(n):
        edges.append((i, (i + 1) % n, rim))
        edges.append((n + i, n + (i + 1) % n, rim))
        edges.append((i, n + i, spoke))
    return 2 * n, edges


def petersen() -> tuple[int, list[tuple[int, int, int]]]:
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5, 1))
        edges.append((i, 5 + i, 1))
        edges.append((5 + i, 5 + (i + 2) % 5, 1))
    return 10, edges


def cube(axis: tuple[int, int, int] = (1, 1, 1)) -> tuple[int, list[tuple[int, int, int]]]:
    edges = []
    for i in range(8):
        for bit in range(3):
            j = i ^ (1 << bit)
            if i < j:
                edges.append((i, j, axis[bit]))
    return 8, edges


def torus(rows: int, cols: int, wh: int = 1, wv: int = 1) -> tuple[int, list[tuple[int, int, int]]]:
    def vid(i: int, j: int) -> int:
        return i * cols + j

    edges = []
    for i in range(rows):
        for j in range(cols):
            edges.append((vid(i, j), vid(i, (j + 1) % cols), wh))
            edges.append((vid(i, j), vid((i + 1) % rows, j), wv))
    return rows * cols, edges


def grid(rows: int, cols: int, w: int = 1) -> tuple[int, list[tuple[int, int, int]]]:
    def vid(i: int, j: int) -> int:
        return i * cols + j

    edges = []
    for i in range(rows):
        for j in range(cols):
            if j + 1 < cols:
                edges.append((vid(i, j), vid(i, j + 1), w))
            if i + 1 < rows:
                edges.append((vid(i, j), vid(i + 1, j), w))
    return rows * cols, edges


def clique_on(verts: list[int], w: int) -> list[tuple[int, int, int]]:
    edges = []
    for i, a in enumerate(verts):
        for b in verts[i + 1 :]:
            edges.append((a, b, w))
    return edges


def shift_edges(edges: list[tuple[int, int, int]], off: int) -> list[tuple[int, int, int]]:
    return [(u + off, v + off, w) for u, v, w in edges]


def wheel6() -> tuple[int, list[tuple[int, int, int]]]:
    edges = [(0, i, 1) for i in range(1, 6)]
    edges += [(i, i + 1, 1) for i in range(1, 5)]
    edges.append((5, 1, 1))
    return 6, edges


def k4_weighted() -> tuple[int, list[tuple[int, int, int]]]:
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    weights = [1, 1, 2, 5, 1, 8]
    return 4, [(a, b, w) for (a, b), w in zip(pairs, weights)]


def k33_plus_chord() -> tuple[int, list[tuple[int, int, int]]]:
    nv, edges = complete_bipartite(3, 3, 1)
    edges = list(edges) + [(0, 1, 1)]
    return nv, edges


def structured_catalog() -> list[tuple[str, int, list[tuple[int, int, int]], bool]]:
    """Return (name, nv, edges, vertex_transitive)."""
    cat: list[tuple[str, int, list[tuple[int, int, int]], bool]] = []

    def add(name: str, built: tuple[int, list[tuple[int, int, int]]], vt: bool) -> None:
        nv, edges = built
        cat.append((name, nv, edges, vt))

    for w in (1, 2, 5, 20, 50):
        add("K2_w%d" % w, (2, [(0, 1, w)]), True)
    for n in range(3, 9):
        add("C%d" % n, cycle(n, 1), True)
    for n, w in ((3, 5), (4, 20), (5, 7), (6, 50), (8, 2)):
        add("C%d_w%d" % (n, w), cycle(n, w), True)
    add("P_1_2_100", path([1, 2, 100]), False)
    add("P_1_1_50_1", path([1, 1, 50, 1]), False)
    add("P_20_1_1_5", path([20, 1, 1, 5]), False)
    for leaves in ([1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 50], [1, 1, 5, 20], [1, 1, 1, 50], [50, 50, 1]):
        add("star_" + "_".join(str(x) for x in leaves), star(leaves), False)
    for n in range(3, 7):
        add("K%d" % n, complete(n, 1), True)
    add("K4_wts_1_1_2_5_1_8", k4_weighted(), False)
    add("K3_w_1_1_5", (3, [(0, 1, 1), (1, 2, 1), (2, 0, 5)]), False)
    add("K3_w_1_2_7", (3, [(0, 1, 1), (1, 2, 2), (2, 0, 7)]), False)
    add("K3_w_1_1_50", (3, [(0, 1, 1), (1, 2, 1), (2, 0, 50)]), False)
    add("K3_w_1_20_50", (3, [(0, 1, 1), (1, 2, 20), (2, 0, 50)]), False)
    for a, b in ((2, 2), (2, 3), (3, 3), (2, 4), (3, 4)):
        add("K%d_%d" % (a, b), complete_bipartite(a, b, 1), a == b)
    add("K2_3_w5", complete_bipartite(2, 3, 5), False)
    add("K3_3_w20", complete_bipartite(3, 3, 20), True)
    add("Petersen", petersen(), True)
    add("cube", cube(), True)
    add("cube_axes_1_1_50", cube((1, 1, 50)), True)
    add("cube_axes_1_5_20", cube((1, 5, 20)), True)
    add("torus_3x3", torus(3, 3), True)
    add("torus_3x4", torus(3, 4), True)
    add("torus_3x3_h1_v50", torus(3, 3, 1, 50), True)
    add("grid_2x3", grid(2, 3), False)
    add("grid_3x3", grid(3, 3), False)
    add("wheel6", wheel6(), False)
    add("k33_chord", k33_plus_chord(), False)
    for rim, spoke in ((1, 1), (1, 5), (1, 20), (1, 50), (50, 1), (5, 20), (20, 5)):
        for n in (3, 4, 5):
            add("prism%d_%d_%d" % (n, rim, spoke), prism(n, rim, spoke), True)
    for n, steps in (
        (6, {1: 1, 2: 1}),
        (6, {1: 1, 2: 50}),
        (7, {1: 1, 2: 1}),
        (7, {1: 1, 2: 6}),
        (7, {1: 3, 2: 5}),
        (8, {1: 1, 3: 1}),
        (8, {1: 1, 3: 50}),
        (8, {1: 20, 3: 1}),
        (9, {1: 1, 2: 1, 4: 1}),
        (9, {1: 1, 2: 20, 4: 5}),
    ):
        add("circ%d_%s" % (n, "_".join("%d:%d" % (s, w) for s, w in sorted(steps.items()))), circulant(n, steps), True)
    for m, rung in ((3, 1), (4, 1), (4, 50), (5, 1), (5, 20)):
        add("mobius_%d_rung_%d" % (2 * m, rung), circulant(2 * m, {1: 1, m: rung}), True)
    # dumbbells, bowtie, broom, tadpole, double star, asymmetric tree
    add("dumbbell_K3", (6, clique_on([0, 1, 2], 1) + clique_on([3, 4, 5], 1) + [(2, 3, 1)]), False)
    add("dumbbell_K3_bridge9", (6, clique_on([0, 1, 2], 1) + clique_on([3, 4, 5], 1) + [(2, 3, 9)]), False)
    add("dumbbell_K3_bridge50", (6, clique_on([0, 1, 2], 1) + clique_on([3, 4, 5], 1) + [(2, 3, 50)]), False)
    add("dumbbell_K4", (8, clique_on([0, 1, 2, 3], 1) + clique_on([4, 5, 6, 7], 1) + [(3, 4, 1)]), False)
    add("bowtie", (5, [(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 1), (3, 4, 1), (4, 0, 1)]), False)
    add("bowtie_heavy", (5, [(0, 1, 1), (1, 2, 50), (2, 0, 1), (0, 3, 50), (3, 4, 1), (4, 0, 1)]), False)
    add("broom", (8, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (4, 6, 1), (4, 7, 50)]), False)
    add("tadpole", (6, [(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 1), (3, 4, 5), (4, 5, 20)]), False)
    add("double_star", (7, [(0, 1, 1), (0, 2, 1), (0, 3, 50), (1, 4, 1), (1, 5, 2), (1, 6, 20)]), False)
    add("asymm_tree", (7, [(0, 1, 1), (1, 2, 2), (2, 3, 5), (3, 4, 20), (2, 5, 1), (5, 6, 50)]), False)
    add("two_triangles_share_vertex", (5, [(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 1), (3, 4, 1), (4, 0, 5)]), False)
    # disjoint unions (not vertex transitive when components differ)
    e_match = [(0, 1, 1), (2, 3, 1)]
    add("two_edges", (4, e_match), False)
    add("C3_disj_C5", (8, cycle(3)[1] + shift_edges(cycle(5)[1], 3)), False)
    add("C3_disj_edge", (5, cycle(3)[1] + [(3, 4, 1)]), False)
    add("K4_disj_K2", (6, complete(4)[1] + [(4, 5, 1)]), False)
    return cat


def random_graph(rng: random.Random, nv: int, thresh: int, weights: list[int]) -> list[tuple[int, int, int]]:
    edges = []
    for u in range(nv):
        for v in range(u + 1, nv):
            if rng.randrange(100) < thresh:
                edges.append((u, v, weights[rng.randrange(len(weights))]))
    return edges


def distance_profiles(nv: int, edges: list[tuple[int, int, int]]) -> tuple[tuple[tuple[int, int], ...], ...]:
    adj: list[list[int]] = [[] for _ in range(nv)]
    for u, v, _w in edges:
        adj[u].append(v)
        adj[v].append(u)
    profiles = []
    for s in range(nv):
        dist = [-1] * nv
        dist[s] = 0
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        hist: dict[int, int] = {}
        for d in dist:
            hist[d] = hist.get(d, 0) + 1
        profiles.append(tuple(sorted(hist.items())))
    return tuple(profiles)


class Tally:
    def __init__(self) -> None:
        self.graphs = 0
        self.unique: set[tuple[int, tuple[tuple[int, int, int], ...]]] = set()
        self.with_edge = 0
        self.polys_3_6 = 0
        self.negative = 0
        self.zero_coeff_polys = 0
        self.min_key: tuple | None = None
        self.min_poly: list[int] | None = None
        self.min_edges: tuple[tuple[int, int, int], ...] = ()
        self.vt_polys = 0
        self.vt_weak_fail = 0
        self.vt_n1_ties = 0
        self.vt_ge2 = 0
        self.vt_ge2_min_def: tuple | None = None
        self.vt_fail_example = ""
        self.irregular_lc_fail = 0
        self.regular_non_vt = 0
        self.regular_non_vt_lc_fail = 0
        self.unimodal_fail = 0
        self.nonneg_polys = 0
        self.y_tested = 0
        self.y_negative = 0
        self.y_example = ""

    def consider_min(self, name: str, nv: int, edges: tuple[tuple[int, int, int], ...], n: int, poly: list[int]) -> None:
        if not edges or poly == [0]:
            return
        mc = min(poly)
        maxw = max(w for _u, _v, w in edges)
        key = (mc, n, nv, len(edges), maxw, name)
        if self.min_key is None or key < self.min_key:
            self.min_key = key
            self.min_poly = poly
            self.min_edges = edges


def consume(tally: Tally, name: str, nv: int, edges: list[tuple[int, int, int]], vt: bool, max_n: int, check_closed: bool) -> None:
    nv, packed = normalize(nv, edges)
    edges_l = list(packed)
    tally.graphs += 1
    tally.unique.add((nv, packed))
    if packed:
        tally.with_edge += 1
    table = pal_table(nv, edges_l, max_n)
    p1 = pal1_closed(nv, edges_l)
    require(table[1] == p1, "n=1 closed form mismatch on %s" % name)
    if check_closed:
        require(table[2] == pal2_closed(nv, edges_l), "n=2 closed form mismatch on %s" % name)
    for n in (1, 2):
        require(min(table[n]) >= 0, "proved range n<=2 went negative on %s" % name)
    connected = is_connected(nv, edges_l)
    for n in range(1, max_n + 1):
        if connected and n < nv and edges_l:
            require(table[n][0] == nv * binom(2 * n - 1, n - 1), "constant term mismatch on %s n=%d" % (name, n))
    deg = degree_seq(nv, edges_l)
    regular = len(set(deg)) <= 1
    not_vt = False
    if packed and nv <= 10 and not vt:
        profiles = distance_profiles(nv, edges_l)
        if len(set(profiles)) > 1:
            not_vt = True
    even_deg = all(d % 2 == 0 for d in deg)
    for n in range(1, max_n + 1):
        poly = table[n]
        mc = min(poly)
        if n >= 3:
            tally.polys_3_6 += 1
        if mc < 0:
            tally.negative += 1
            tally.consider_min(name, nv, packed, n, poly)
        elif 0 in poly and poly != [0] and n >= 3:
            tally.zero_coeff_polys += 1
            tally.consider_min(name, nv, packed, n, poly)
        elif n >= 3:
            tally.consider_min(name, nv, packed, n, poly)
        if mc >= 0 and poly != [0]:
            tally.nonneg_polys += 1
            if not is_unimodal(poly):
                tally.unimodal_fail += 1
        ds = defects(poly)
        bad = any(d < 0 for d in ds)
        if vt and edges_l:
            tally.vt_polys += 1
            if n == 1 and ds and any(d == 0 for d in ds) and not bad:
                tally.vt_n1_ties += 1
            if n >= 2:
                tally.vt_ge2 += 1
                if ds:
                    md = min(ds)
                    rec = (md, n, nv, name)
                    if tally.vt_ge2_min_def is None or rec < tally.vt_ge2_min_def:
                        tally.vt_ge2_min_def = rec
            if bad:
                tally.vt_weak_fail += 1
                if not tally.vt_fail_example:
                    tally.vt_fail_example = "%s n=%d poly=%s" % (name, n, fmt_poly(poly))
        elif bad and edges_l:
            tally.irregular_lc_fail += 1
        if regular and not_vt and edges_l:
            tally.regular_non_vt += 1
            if bad:
                tally.regular_non_vt_lc_fail += 1
        if even_deg and edges_l and n <= 4 and len(poly) < 400:
            ypoly = y_quotient(poly, n)
            if ypoly is not None:
                tally.y_tested += 1
                if min(ypoly) < 0:
                    tally.y_negative += 1
                    if not tally.y_example:
                        tally.y_example = "%s n=%d y=%s" % (name, n, fmt_poly(ypoly))


def y_quotient(pal_x: list[int], n: int) -> list[int] | None:
    """If Pal_x(x) = (1+x)^n Pal_y(x^2), return Pal_y. Else None."""
    cur = pal_x[:]
    for _ in range(n):
        if cur == [0]:
            return [0]
        acc = 0
        quot = []
        for c in cur[:-1]:
            acc = c - acc
            quot.append(acc)
        if not cur or cur[-1] - acc != 0:
            return None
        cur = ptrim(quot) if quot else [0]
    for i, c in enumerate(cur):
        if i % 2 and c:
            return None
    evens = [cur[i] for i in range(0, len(cur), 2)]
    return ptrim(evens) if evens else [0]


def run_anchors() -> list[str]:
    lines: list[str] = []
    # Published cubic G polynomials, per site, variable y.
    g1 = [0, 0, 0, -1]
    g2 = [0, 0, 0, 0, 0, -6, 7]
    g3 = [0, 0, 0, 0, 0, 0, 0, -45, 108, -64]

    def from_g(n: int, gs: list[list[int]]) -> list[int]:
        total = [binom(2 * n - 1, n - 1)]
        for m in range(1, n + 1):
            total = padd(total, pscale(gs[m - 1], binom(2 * n, n + m)))
        return div_1mx(total, n)

    require(from_g(1, [g1]) == [1, 1, 1], "published Pal_1")
    require(from_g(2, [g1, g2]) == [3, 6, 9, 8, 7], "published Pal_2")
    require(from_g(3, [g1, g2, g3]) == [10, 30, 60, 85, 105, 84, 64], "published Pal_3")
    lines.append("anchor_published_cubic=PASS")

    for n in range(1, 7):
        table = pal_table(2, [(0, 1, 1)], n)
        require(table[n] == [2 ** n], "K2 Pal_%d" % n)
    lines.append("anchor_K2=2^n PASS")

    tri = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
    tri_table = pal_table(3, tri, 6)
    for n in range(1, 7):
        require(tri_table[n] == pscale(binom_1px(n), 3 ** n), "triangle Pal_%d" % n)
    lines.append("anchor_triangle=3^n*(1+x)^n PASS")

    cyc_ok = 0
    for nverts in range(3, 11):
        _nv, edges = cycle(nverts, 1)
        max_n = min(6, nverts - 1)
        table = pal_table(nverts, edges, max_n)
        for n in range(1, max_n + 1):
            expect = pscale(binom_1px(n), nverts * binom(2 * n - 1, n - 1))
            require(table[n] == expect, "cycle identity C_%d n=%d" % (nverts, n))
            ypoly = y_quotient(table[n], n)
            require(ypoly == [nverts * binom(2 * n - 1, n - 1)], "1D y-constant")
            cyc_ok += 1
    lines.append("anchor_cycle_and_1d_y=%d PASS" % cyc_ok)

    # matching additivity and closed value
    m2 = pal_table(4, [(0, 1, 1), (2, 3, 1)], 4)
    for n in range(1, 5):
        require(m2[n] == [2 * 2 ** n], "matching")
    a = pal_table(3, tri, 3)
    b = pal_table(2, [(0, 1, 5)], 3)
    union_edges = tri + [(3, 4, 5)]
    u = pal_table(5, union_edges, 3)
    for n in range(1, 4):
        require(padd(a[n], b[n]) == u[n], "additivity n=%d" % n)
    lines.append("anchor_additivity=PASS")

    star_poly = pal_table(5, [(0, i, 1) for i in range(1, 5)], 1)[1]
    require(star_poly == [5, 1, 1, 1], "star Pal_1")
    require(not is_palindrome(star_poly), "star is not palindromic")
    require(pal_table(4, complete(4)[1], 1)[1] == [4, 4, 4], "K4 Pal_1")
    require(pal_table(*petersen(), 1)[1] == [10, 10, 10], "Petersen Pal_1")
    lines.append("anchor_pal1_shapes=PASS")

    heavy = [(0, 1, 1), (1, 2, 1), (2, 0, 5)]
    ht = pal_table(3, heavy, 8)
    require(ht[2] == [9, 18, 21, 24, 28, 32, 24, 16, 12, 8, 4], "tri 1,1,5 Pal_2")
    require(min(ht[8]) == 256, "tri 1,1,5 Pal_8 min")
    lines.append("anchor_tri115=PASS")

    # degree-regular Pal_1 is the flat polynomial, hence a weak-LC tie for degree >= 3
    k4 = [4, 4, 4]
    require(defects(k4) == [0], "K4 n=1 tie")
    require(weak_lc(k4) and not all(d > 0 for d in defects(k4)), "strict fails, weak holds")
    lines.append("anchor_n1_tie=PASS")

    af = af_pal_n1_single_edge()
    require(af.get(-1) == -2 and af.get(0) == 2, "AF edge cumulant")
    # Cleared quotient carries coefficient -2.
    require(any(v < 0 for v in af.values()), "AF control did not go negative")
    lines.append("anchor_af_control=PASS")

    # unit-circle self tests
    def mono_ok(coeffs: list[int], expected: bool) -> None:
        got = zeros_on_unit_circle([Fraction(c) for c in coeffs])
        require(got is expected, "circle test %s expected %s" % (coeffs, expected))

    mono_ok([1, 2, 1], True)
    mono_ok([1, 0, 1], True)
    mono_ok([1, 3, 3, 1], True)
    mono_ok([1, 4, 6, 4, 1], True)
    mono_ok([1, 5, 10, 10, 5, 1], True)
    mono_ok([2, -5, 2], False)
    lines.append("anchor_unit_circle_algebra=PASS")
    return lines


def lee_yang_suite(graphs: list[tuple[str, int, list[tuple[int, int, int]]]]) -> tuple[int, int]:
    tested = 0
    failed = 0
    samples = (Fraction(1, 1), Fraction(1, 2), Fraction(1, 5))
    for _name, nv, edges in graphs:
        if nv > 7 or nv == 0:
            continue
        for x0 in samples:
            coefs = fugacity_coeffs(nv, edges, x0)
            tested += 1
            if not zeros_on_unit_circle(coefs):
                failed += 1
    return tested, failed


def real_root_report() -> list[str]:
    lines = []
    samples = [
        ("K4_n1", [4, 4, 4]),
        ("Petersen_n1", [10, 10, 10]),
        ("star_n1", [5, 1, 1, 1]),
        ("K2_n3", [8]),
        ("C5_n2", pscale(binom_1px(2), 15)),
        ("tri_n3", pscale(binom_1px(3), 27)),
    ]
    fails = 0
    for name, poly in samples:
        nreal, sdeg, all_real = distinct_real_roots([Fraction(c) for c in poly])
        if not all_real:
            fails += 1
        lines.append("real_root %s deg=%d distinct_real=%d square_free_deg=%d all_real=%s" % (
            name, len(poly) - 1, nreal, sdeg, "yes" if all_real else "no"))
    # exact discriminant of 1+x+x^2
    disc = 1 * 1 - 4 * 1 * 1
    lines.append("K4_reduced_quadratic=1+x+x^2 discriminant=%d" % disc)
    lines.append("real_root_gallery_failures=%d/%d" % (fails, len(samples)))
    return lines


def hunt(level: str) -> Tally:
    tally = Tally()
    catalog = structured_catalog()
    for name, nv, edges, vt in catalog:
        consume(tally, name, nv, edges, vt, 6, True)

    rng = random.Random(20270101)
    if level == "verify":
        plans = [(6, 40, 45, [1, 1, 2, 5, 20]), (7, 20, 35, [1, 2, 5]), (5, 30, 60, [1, 5, 20, 50])]
    else:
        plans = [
            (5, 200, 50, [1, 1, 2, 5, 20, 50]),
            (6, 400, 45, [1, 1, 2, 5, 20, 50]),
            (7, 250, 35, [1, 2, 5, 20]),
            (8, 150, 30, [1, 2, 5]),
            (9, 80, 25, [1, 2, 5]),
            (4, 120, 70, [1, 50]),
        ]
    seen = 0
    for nv, count, thresh, weights in plans:
        for i in range(count):
            edges = random_graph(rng, nv, thresh, weights)
            consume(tally, "er_v%d_%d" % (nv, i), nv, edges, False, 6, True)
            seen += 1

    if level == "deep":
        # every simple graph on at most 5 vertices
        for nv in range(1, 6):
            pairs = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
            m = len(pairs)
            for code in range(1 << m):
                edges = [(pairs[b][0], pairs[b][1], 1) for b in range(m) if (code >> b) & 1]
                consume(tally, "simple_v%d_%d" % (nv, code), nv, edges, False, 6, nv <= 4)
        # all weight assignments on 4 vertices with weights in {0,1,2,5}
        pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        choices = (0, 1, 2, 5)
        total = 1
        for _ in pairs:
            total *= len(choices)
        for code in range(total):
            edges = []
            x = code
            for a, b in pairs:
                w = choices[x % len(choices)]
                x //= len(choices)
                if w:
                    edges.append((a, b, w))
            consume(tally, "w4_%d" % code, 4, edges, False, 6, False)
        # one heavy edge plus an arbitrary unit graph on 5 vertices: too many.
        # instead every 5-vertex graph with weights in {1,5} on a spanning subset of a fixed 7 edges
        # is already covered by random. Add all trees on 6 vertices via Prufer sample of all codes
        # with a stride so the set is deterministic and large.
        for code in range(6 ** 4):
            if code % 3 != 0:
                continue
            prufer = []
            x = code
            for _ in range(4):
                prufer.append(x % 6)
                x //= 6
            edges = prufer_tree(prufer, 6)
            # sprinkle a heavy weight on the first edge
            if edges and code % 5 == 0:
                u, v, _w = edges[0]
                edges[0] = (u, v, 20)
            consume(tally, "tree6_%d" % code, 6, edges, False, 4, False)
    return tally


def prufer_tree(code: list[int], nv: int) -> list[tuple[int, int, int]]:
    deg = [1] * nv
    for v in code:
        deg[v] += 1
    edges = []
    for v in code:
        for u in range(nv):
            if deg[u] == 1:
                a, b = (u, v) if u < v else (v, u)
                edges.append((a, b, 1))
                deg[u] -= 1
                deg[v] -= 1
                break
    leaves = [i for i in range(nv) if deg[i] == 1]
    require(len(leaves) == 2, "prufer did not end with two leaves")
    a, b = leaves
    if a > b:
        a, b = b, a
    edges.append((a, b, 1))
    return edges


def report(level: str) -> str:
    anchor_lines = run_anchors()
    tally = hunt(level)
    ly_graphs = [(name, nv, edges) for name, nv, edges, _vt in structured_catalog()]
    ly_tested, ly_fail = lee_yang_suite(ly_graphs)
    require(ly_fail == 0, "Lee-Yang unit circle failed on a ferromagnetic graph")
    lines = ["PAL_ORACLE_V1", "mode=%s" % level]
    lines.append("definition=(1-x)^n Pal_n = binom(2n-1,n-1)*|V| + sum_m binom(2n,n+m)*G_m")
    lines.append("G_1=-p_1; G_m=-m*p_m - sum_{j<m} G_j*p_{m-j}")
    lines.append("p_m=sum_{|S|=m} x^{cut(S)}; x=exp(-2K); w_e positive integers")
    lines.extend(anchor_lines)
    lines.append("graphs=%d" % tally.graphs)
    lines.append("unique_graphs=%d" % len(tally.unique))
    lines.append("graphs_with_edge=%d" % tally.with_edge)
    lines.append("polys_n3_to_n6=%d" % tally.polys_3_6)
    lines.append("negative_coefficients=%d" % tally.negative)
    lines.append("zero_coefficient_polys=%d" % tally.zero_coeff_polys)
    if tally.min_key is None or tally.min_poly is None:
        lines.append("min_coeff=none")
    else:
        mc, n, nv, ne, maxw, name = tally.min_key
        lines.append("min_coeff=%d" % mc)
        lines.append("min_coeff_witness=%s n=%d nv=%d ne=%d maxw=%d" % (name, n, nv, ne, maxw))
        lines.append("min_coeff_edges=%s" % fmt_edges(tally.min_edges))
        lines.append("min_coeff_poly=%s" % fmt_poly(tally.min_poly))
    lines.append("vt_polys=%d" % tally.vt_polys)
    lines.append("vt_weak_lc_failures=%d" % tally.vt_weak_fail)
    lines.append("vt_n1_flat_ties=%d" % tally.vt_n1_ties)
    lines.append("vt_n_ge_2_polys=%d" % tally.vt_ge2)
    if tally.vt_ge2_min_def is None:
        lines.append("vt_n_ge_2_min_defect=none")
    else:
        md, n, nv, name = tally.vt_ge2_min_def
        lines.append("vt_n_ge_2_min_defect=%d" % md)
        lines.append("vt_n_ge_2_min_defect_witness=%s n=%d nv=%d" % (name, n, nv))
    if tally.vt_fail_example:
        lines.append("vt_weak_lc_example=%s" % tally.vt_fail_example)
    lines.append("irregular_weak_lc_failures=%d" % tally.irregular_lc_fail)
    lines.append("regular_certified_not_vt=%d" % tally.regular_non_vt)
    lines.append("regular_not_vt_weak_lc_failures=%d" % tally.regular_non_vt_lc_fail)
    lines.append("unimodal_failures_among_nonnegative=%d" % tally.unimodal_fail)
    lines.append("y_even_degree_tested=%d" % tally.y_tested)
    lines.append("y_negative=%d" % tally.y_negative)
    if tally.y_example:
        lines.append("y_negative_example=%s" % tally.y_example)
    lines.append("lee_yang_tested=%d" % ly_tested)
    lines.append("lee_yang_failures=%d" % ly_fail)
    lines.extend(real_root_report())
    # fixed structural witnesses
    star = pal_table(5, [(0, i, 1) for i in range(1, 5)], 2)
    lines.append("witness_star_n1=%s" % fmt_poly(star[1]))
    lines.append("witness_star_n2=%s" % fmt_poly(star[2]))
    lines.append("witness_star_n2_unimodal=%s" % ("yes" if is_unimodal(star[2]) else "no"))
    lines.append("witness_star_n2_min_defect=%d" % min(defects(star[2])))
    k4 = pal_table(4, complete(4)[1], 3)
    lines.append("witness_K4_n2=%s" % fmt_poly(k4[2]))
    lines.append("witness_K4_n2_palindrome=%s" % ("yes" if is_palindrome(k4[2]) else "no"))
    lines.append("witness_K4_n3_min=%d" % min(k4[3]))
    pet = pal_table(*petersen(), 3)
    lines.append("witness_petersen_n1_defect=%d" % defects(pet[1])[0])
    lines.append("witness_petersen_n2_min_defect=%d" % min(defects(pet[2])))
    lines.append("witness_petersen_n3_min=%d" % min(pet[3]))
    lines.append("verdict_negative=%d" % tally.negative)
    lines.append("verdict_vt_weak_lc_fail=%d" % tally.vt_weak_fail)
    lines.append("END")
    body = "\n".join(lines) + "\n"
    digest = hashlib.sha256(body.encode("ascii")).hexdigest()
    return body + "sha256=%s\n" % digest


def main(argv: list[str]) -> int:
    flags = [a for a in argv[1:] if a.startswith("--")]
    unknown = [a for a in flags if a not in ("--verify", "--deep-hunt")]
    if unknown:
        sys.stdout.write("unknown flag\n")
        return 2
    level = "deep" if "--deep-hunt" in flags else "verify"
    try:
        text = report(level)
    except OracleError as exc:
        sys.stdout.write("ORACLE_FAIL\n%s\n" % exc)
        return 1
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
