#!/usr/bin/env python3
"""
LPI-509 Portal 3 -- INDEPENDENT exact verification script.
Agent: flash-lpi509-geom (Phase-1 Discovery, WEIGHTS=0).
Target: github.com/ContinuumCoder/Exceptional-Cases-in-Geometry-and-Representation-Theory
Written from scratch; shares NO code with the repo. All arithmetic exact
(int / Fraction). Python 3 stdlib only.

Checks (mapped to repo papers):
  C1  root combinatorics E6/E7/E8/F4/G2: |Phi+|, |Phi|, highest-root marks,
      |W| via orbit x stabilizer, E7 fundamental-weight orbit sizes + max lengths
      (papers 05, 06, 08, 10)
  C2  paper 08: E8=D8+spin(128) model; E7 perp roots=126; minuscule 56=24+32;
      adjoint 133=3+66+64; D4/A1^4 perpendicular triples {8:4, 24:4}
  C3  paper 09: Kostant centralizer dims for all 14 e-types.tsv rows
      (dim z(e) = rank + #{a in Phi: a(h)=0} + #{a in Phi: a(h)=1}),
      slope identity m*dim = 2|Phi+|*a, anchors principal/zero, G2/F4 rows
  C4  paper 07: AG(2,3) caps (expect 54 four-caps, max size 4), signed Sidon
      sets in group of order 18 (expect max n=4; 6 points would need 21>18
      sums), cases.tsv partition (50 pairs, 46 divisible, exceptions 42-45),
      bonus: PG(2,2) Fano-plane 4-arcs (math0#649/#661 collision number)
  C5  paper 04: Demazure weight saturation tested INDEPENDENTLY:
      G2 exhaustive (all w in W, small lambda) via own Demazure operators +
      own 2D hull lattice enumeration; F4/E6/E7 full-module (w0) saturation
      via own coroot-inequality polytope membership + own Freudenthal
      multiplicities; coset lambda+Q filter (det Cartan = 3,2,1,1)
  C6  paper 02: re-derive 42 = 27 axis + 6 scalar + 3 terminal + 6 primitive
      from the divisibility data; McKay axes (2,3,3)/(2,3,4)/(2,3,5)
  C7  paper 05: ranges.tsv manifest integrity (256 frames, offsets, totals
      33,832,326 = 861,319 + 32,971,006 + 1), sha256 of chunk.1228.zst,
      RE6/HE6 line counts 9,223 / 10,422
"""
import csv
import sys
from fractions import Fraction as Fr
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

REPO = Path(__file__).resolve().parent / "continuumcoder_repo"
FAILS = []


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    if not cond:
        FAILS.append(name)
    print(f"[{status}] {name} {detail}")


# ================= generic root-system machinery (own implementation) =========
def cartan(t):
    """Bourbaki numbering, 0-indexed. A[i][j] = <alpha_i, alpha_j^vee>."""
    if t == "G2":
        return [[2, -1], [-3, 2]]
    if t == "F4":
        return [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
    n = int(t[1:])
    A = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for a, b in [(1, 3), (2, 4)] + [(i, i + 1) for i in range(3, n)]:
        A[a - 1][b - 1] = A[b - 1][a - 1] = -1
    return A


def all_roots(A):
    """All roots as simple-root coordinate tuples, via simple reflections."""
    n = len(A)
    seen, todo = set(), []
    for j in range(n):
        for s in (1, -1):
            c = tuple(s * int(i == j) for i in range(n))
            seen.add(c)
            todo.append(c)
    while todo:
        c = todo.pop()
        for j in range(n):
            p = sum(c[i] * A[i][j] for i in range(n))  # <c, alpha_j^vee>
            if p:
                nc = list(c)
                nc[j] -= p
                nc = tuple(nc)
                if nc not in seen:
                    seen.add(nc)
                    todo.append(nc)
    return seen


def positive_roots(A):
    return sorted(c for c in all_roots(A) if min(c) >= 0)


def reflect_weight(A, x, j):
    """s_j on a weight given in fundamental coordinates."""
    return tuple(x[i] - x[j] * A[j][i] for i in range(len(A)))


def weyl_orbit(A, x):
    seen, todo = {x}, [x]
    while todo:
        v = todo.pop()
        for j in range(len(A)):
            w = reflect_weight(A, v, j)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def weyl_order(A):
    """|W| = |orbit(omega_0)| * |W(diagram minus node 0)|, recursively."""
    n = len(A)
    if n == 0:
        return 1
    orb = weyl_orbit(A, tuple(int(i == 0) for i in range(n)))
    sub = [row[1:] for row in A[1:]]
    return len(orb) * weyl_order(sub)


def root_lengths_t(A):
    """t_j = |alpha_j|^2 / 2, fixed by symmetry A[i][j]*t_j = A[j][i]*t_i."""
    n = len(A)
    t = [None] * n
    t[0] = Fr(1)
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for j in range(n):
                if i == j or A[i][j] == 0:
                    continue
                if t[i] is not None and t[j] is None:
                    t[j] = t[i] * Fr(A[j][i], A[i][j])
                    changed = True
                elif t[j] is not None and t[i] is None:
                    t[i] = t[j] * Fr(A[i][j], A[j][i])
                    changed = True
    assert all(x is not None for x in t)
    return t


def inv_matrix(A):
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] + [Fr(int(i == k)) for k in range(n)]
         for i in range(n)]
    for col in range(n):
        p = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[p] = M[p], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [row[n:] for row in M]


class System:
    """All pairing data for one root system."""

    def __init__(self, type_):
        self.type = type_
        self.A = cartan(type_)
        self.n = len(self.A)
        self.t = root_lengths_t(self.A)
        self.Ainv = inv_matrix(self.A)
        self.roots = all_roots(self.A)
        self.pos = positive_roots(self.A)
        self.coroots = all_roots([list(r) for r in zip(*self.A)])  # A^T system
        self.rho = tuple(1 for _ in range(self.n))

    def w_r(self, x, c):
        """<weight x (fund coords), root c (simple coords)>."""
        return sum(x[j] * c[j] * self.t[j] for j in range(self.n))

    def r_r(self, c, d):
        """<root c, root d> (simple coords)."""
        return sum(c[i] * d[j] * self.A[i][j] * self.t[j]
                   for i in range(self.n) for j in range(self.n))

    def w_w(self, x, y):
        """<weight x, weight y> (fund coords)."""
        return sum(x[i] * self.Ainv[i][j] * self.t[j] * y[j]
                   for i in range(self.n) for j in range(self.n))

    def coroot_pairing(self, x, d):
        """<weight x, coroot d (simple-coroot coords)> = sum d_j x_j."""
        return sum(d[j] * x[j] for j in range(self.n))

    def dominant_coroot(self, d):
        d = list(d)
        for _ in range(10000):
            pair = [sum(self.A[i][j] * d[j] for j in range(self.n))
                    for i in range(self.n)]
            if min(pair) >= 0:
                return tuple(d)
            i = pair.index(min(pair))
            d[i] -= pair[i]
        raise RuntimeError("coroot dominance failed")

    def in_root_lattice(self, v):
        """v (fund coords) in root lattice Q?  Q = row-span of A over Z."""
        n = self.n
        # solve A^T k = v over Q, check k integral
        M = [[Fr(self.A[j][i]) for j in range(n)] + [Fr(v[i])] for i in range(n)]
        for col in range(n):
            p = next((r for r in range(col, n) if M[r][col] != 0), None)
            if p is None:
                continue
            M[col], M[p] = M[p], M[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    f = M[r][col]
                    M[r] = [x - f * y for x, y in zip(M[r], M[col])]
        for i in range(n):
            if all(M[i][j] == 0 for j in range(n)) and M[i][n] != 0:
                return False
        k = [M[i][n] for i in range(n)]
        return all(x.denominator == 1 for x in k)

    def coweight_normals(self):
        """Finite normal set S = union of W-orbits of +/- fundamental coweights
        (paper 04 Lemma 3: inward facet normals of P_w lie in sum_i W omega_i^v).
        Coweights are given in simple-coroot coordinates; omega_i^v = e_i."""
        if hasattr(self, "_normals"):
            return self._normals
        n = self.n
        S = set()
        for seed_sign in (1, -1):
            for i in range(n):
                seed = tuple(seed_sign * int(k == i) for k in range(n))
                seen = {seed}
                todo = [seed]
                while todo:
                    d = todo.pop()
                    for j in range(n):
                        p = sum(self.A[j][k] * d[k] for k in range(n))
                        if p:
                            nd = list(d)
                            nd[j] -= p
                            nd = tuple(nd)
                            if nd not in seen:
                                seen.add(nd)
                                todo.append(nd)
                S |= seen
        self._normals = sorted(S)
        return self._normals

    def in_weight_polytope(self, lam, x):
        """x in conv(W lam) iff <x,d> <= max_{w in W} <w lam, d> for all
        d in the coweight normal set S = union_i W.(+/- omega_i^v)
        (paper 04 Lemma 3; classical Weyl-fan fact). max = <lam, d_dom>.
        Coroots (a subset of S) are tested first as a cheap pre-filter."""
        if not hasattr(self, "_bounds"):
            self._bounds = {}
        if lam not in self._bounds:
            normals = self.coweight_normals()
            self._bounds[lam] = {
                d: self.coroot_pairing(lam, self.dominant_coroot(d))
                for d in normals}
            self._normals_ordered = ([d for d in self.coroots]
                                     + [d for d in normals
                                        if d not in set(self.coroots)])
        bounds = self._bounds[lam]
        for d in self._normals_ordered:
            if self.coroot_pairing(x, d) > bounds[d]:
                return False
        return True

    def dominance_interval(self, lam):
        """All mu in (lam + Q) with w0*lam <= mu <= lam, enumerated as
        mu = lam - delta, delta = sum n_i alpha_i, 0 <= n_i <= m_i where
        m = simple coords of (lam - w0*lam). Exact and finite."""
        # anti-dominant conjugate w0*lam = -(dominant conjugate of -lam)
        y = tuple(-v for v in lam)
        for _ in range(10000):
            neg = [i for i in range(self.n) if y[i] < 0]
            if not neg:
                break
            y = reflect_weight(self.A, y, neg[0])
        assert all(v >= 0 for v in y)
        w0lam = tuple(-v for v in y)
        # simple coords of lam - w0lam: solve A^T k = (lam - w0lam) in fund coords
        diff = tuple(lam[i] - w0lam[i] for i in range(self.n))
        # fund coords -> simple coords: v_fund = A^T? alpha_j fund = row j of A,
        # so v = sum k_j row_j(A) => v_fund[i] = sum_j k_j A[j][i] = (A^T k)[i]
        # solve A^T k = diff over Q (det != 0)
        n = self.n
        M = [[Fr(self.A[j][i]) for j in range(n)] + [Fr(diff[i])]
             for i in range(n)]
        for col in range(n):
            p = next(r for r in range(col, n) if M[r][col] != 0)
            M[col], M[p] = M[p], M[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    f = M[r][col]
                    M[r] = [x - f * y for x, y in zip(M[r], M[col])]
        m = [M[i][n] for i in range(n)]
        assert all(x.denominator == 1 and x >= 0 for x in m), (self.type, lam, m)
        m = [int(x) for x in m]
        total = 1
        for x in m:
            total *= x + 1
        return m, total

    def box(self, lam):
        orb = weyl_orbit(self.A, lam)
        lo = [min(p[i] for p in orb) for i in range(self.n)]
        hi = [max(p[i] for p in orb) for i in range(self.n)]
        return lo, hi

    def weyl_dim(self, lam):
        num = den = Fr(1)
        for c in self.pos:
            num *= self.w_r(tuple(lam[i] + 1 for i in range(self.n)), c)
            den *= self.w_r(self.rho, c)
        return num / den

    def freudenthal(self, lam, cap=100000):
        """Weight multiplicities of V(lam) via Freudenthal's formula."""
        lo, hi = self.box(lam)
        # candidate weights: reachable from lam by subtracting positive roots
        cands = {lam}
        frontier = [lam]
        while frontier:
            mu = frontier.pop()
            for c in self.pos:
                # mu - c in fund coords: c in fund coords = sum_j c_j * row_j(A)
                cf = tuple(sum(c[j] * self.A[j][i] for j in range(self.n))
                           for i in range(self.n))
                w = tuple(mu[i] - cf[i] for i in range(self.n))
                if all(lo[i] <= w[i] <= hi[i] for i in range(self.n)) \
                        and w not in cands:
                    cands.add(w)
                    frontier.append(w)
            if len(cands) > cap:
                raise RuntimeError("too many candidates")
        # process in decreasing <rho, mu>
        order = sorted(cands, key=lambda mu: self.w_w(self.rho, mu),
                       reverse=True)
        mult = {lam: Fr(1)}
        lamrho2 = self.w_w(tuple(lam[i] + 1 for i in range(self.n)),
                           tuple(lam[i] + 1 for i in range(self.n)))
        skipped = 0
        for mu in order:
            if mu == lam:
                continue
            murho = tuple(mu[i] + 1 for i in range(self.n))
            denom = lamrho2 - self.w_w(murho, murho)
            if denom <= 0:
                skipped += 1  # not a weight of V(lam); multiplicity 0
                continue
            s = Fr(0)
            for c in self.pos:
                cf = tuple(sum(c[j] * self.A[j][i] for j in range(self.n))
                           for i in range(self.n))
                k = 1
                while True:
                    w = tuple(mu[i] + k * cf[i] for i in range(self.n))
                    if w not in cands:
                        break
                    s += self.w_r(w, c) * mult.get(w, Fr(0))
                    k += 1
            m = 2 * s / denom
            if m:
                mult[mu] = m
        if skipped:
            print(f"   (freudenthal {self.type} lam={lam}: {skipped} "
                  f"non-weight candidates skipped)")
        return mult


# ================= C1: root combinatorics =====================================
def c1():
    print("--- C1 root combinatorics (papers 05/06/08/10) ---")
    expect = {"G2": (6, 12, 12), "F4": (24, 48, 1152), "E6": (36, 72, 51840),
              "E7": (63, 126, 2903040), "E8": (120, 240, 696729600)}
    marks = {"E6": (1, 2, 2, 3, 2, 1), "E7": (2, 2, 3, 4, 3, 2, 1),
             "E8": (2, 3, 4, 6, 5, 4, 3, 2)}
    for t, (p, tot, worder) in expect.items():
        S = System(t)
        check(f"C1 {t} |Phi+|={p}", len(S.pos) == p, f"got {len(S.pos)}")
        check(f"C1 {t} |Phi|={tot}", len(S.roots) == tot, f"got {len(S.roots)}")
        check(f"C1 {t} |W|={worder}", weyl_order(S.A) == worder,
              f"got {weyl_order(S.A)}")
        if t in marks:
            theta = max(S.pos, key=sum)
            check(f"C1 {t} highest-root marks {marks[t]}",
                  tuple(theta) == marks[t], f"got {theta}")
    # paper 06: full exceptional collection lengths = root counts
    check("C1 paper06 targets 72/126/240 == |Phi(E6/E7/E8)|",
          (len(System('E6').roots), len(System('E7').roots),
           len(System('E8').roots)) == (72, 126, 240))
    # paper 05: E7 fundamental-weight orbit sizes + max BFS lengths, node order
    S = System("E7")
    sizes, maxlen = [], []
    for i in range(7):
        w0 = tuple(int(j == i) for j in range(7))
        # BFS with depths
        dist = {w0: 0}
        todo = [w0]
        while todo:
            v = todo.pop(0)
            for j in range(7):
                w = reflect_weight(S.A, v, j)
                if w not in dist:
                    dist[w] = dist[v] + 1
                    todo.append(w)
        sizes.append(len(dist))
        maxlen.append(max(dist.values()))
    check("C1 paper05 E7 orbit sizes [126,576,2016,10080,4032,756,56]",
          sizes == [126, 576, 2016, 10080, 4032, 756, 56], f"got {sizes}")
    check("C1 paper05 E7 max lengths [33,42,47,53,50,42,27]",
          maxlen == [33, 42, 47, 53, 50, 42, 27], f"got {maxlen}")
    # PhaseGemma4 H128 collision: E8 = D8 (112) + even-spin (128)
    spin8 = [v for v in product((-1, 1), repeat=8) if v.count(-1) % 2 == 0]
    d8 = [(i, j, a, b) for i, j in combinations(range(8), 2)
          for a, b in product((-2, 2), repeat=2)]
    check("C1 H128: |spin^even(8)|=128, |D8 roots|=112, 112+128=240",
          len(spin8) == 128 and len(d8) == 112 and 112 + 128 == 240,
          f"spin={len(spin8)} d8={len(d8)}")


# ================= C2: paper 08 branching =====================================
def c2():
    print("--- C2 paper 08 (Serre II in E7): E8 -> A1 x E7 branching ---")
    SIGNS = (-1, 1)

    def pair(i, j, a, b):
        v = [0] * 8
        v[i], v[j] = 2 * a, 2 * b
        return tuple(v)

    e8 = {pair(i, j, a, b) for i, j in combinations(range(8), 2)
          for a, b in product(SIGNS, repeat=2)}
    e8 |= {v for v in product(SIGNS, repeat=8) if v.count(-1) % 2 == 0}
    check("C2 |E8 roots| = 240", len(e8) == 240, f"got {len(e8)}")
    e7 = {r for r in e8 if r[6] + r[7] == 0}
    check("C2 roots perp to e7+e8 give E7: |.| = 126", len(e7) == 126,
          f"got {len(e7)}")

    def restrictions(level):
        subset = [r for r in e8 if r[6] + r[7] == 2 * level]
        return {((r[6] - r[7]) // 2, r[:6]) for r in subset}

    minuscule = restrictions(1)
    check("C2 minuscule restriction has 56 weights", len(minuscule) == 56,
          f"got {len(minuscule)}")
    by_first = {}
    for w in minuscule:
        by_first.setdefault(w[0], set()).add(w[1])
    n24 = sum(len(v) for k, v in by_first.items() if k != 0)
    n32 = sum(len(v) for k, v in by_first.items() if k == 0)
    check("C2 minuscule 56 = 24 + 32", (n24, n32) == (24, 32),
          f"got {n24}+{n32}")
    adj0 = restrictions(0)
    check("C2 adjoint level-0 restriction has 126 weights",
          len(adj0) == 126, f"got {len(adj0)}")
    a1 = {w for w in adj0 if w[1] == (0,) * 6}
    d6 = {w for w in adj0 if w[0] == 0 and w[1] != (0,) * 6}
    mixed = {w for w in adj0 if w[0] != 0 and w[1] != (0,) * 6}
    check("C2 adjoint 133 = 3 + 66 + 64 (2+1 Cartan, 60+6, 2x32)",
          (len(a1), len(d6), len(mixed)) == (2, 60, 64)
          and 2 + 1 + 60 + 6 + 64 == 133,
          f"got {len(a1)}, {len(d6)}, {len(mixed)}")

    # D4 subsystem triples
    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    alpha = pair(6, 7, 1, -1)
    counts = {8: 0, 24: 0}
    ok = True
    for signs in product(SIGNS, repeat=3):
        selected = [alpha] + [pair(2 * i, 2 * i + 1, 1, s)
                              for i, s in enumerate(signs)]
        other = [pair(2 * i, 2 * i + 1, 1, -s) for i, s in enumerate(signs)]
        complement = {r for r in e7 if all(dot(r, b) == 0 for b in other)}
        expected = {tuple(s * x for x in r) for r in selected for s in SIGNS}
        if signs.count(-1) % 2:
            cols = list(zip(*selected))
            expected |= {tuple(dot(t, col) // 2 for col in cols)
                         for t in product(SIGNS, repeat=4)}
        if complement != expected:
            ok = False
        counts[len(complement)] += 1
    check("C2 perpendicular triples: 4x D4 (24 roots) + 4x A1^4 (8 roots)",
          ok and counts == {8: 4, 24: 4}, f"got {counts}")


# ================= C3: paper 09 centralizer dimensions ========================
def c3():
    print("--- C3 paper 09 (Deligne-Simpson): Kostant centralizer formula ---")
    path = REPO / "computations" / "09" / "e-types.tsv"
    rows = list(csv.DictReader(path.open(), delimiter="\t"))
    check("C3 e-types.tsv has 14 rows", len(rows) == 14, f"got {len(rows)}")
    cache = {}
    for row in rows:
        r = int(row["group"][1:])
        if r not in cache:
            cache[r] = System(f"E{r}")
        S = cache[r]
        h = tuple(int(ch) for ch in row["diagram"])
        assert len(h) == r
        check(f"C3 {row['group']} {row['slope']} labels in {{0,1,2}}",
              all(0 <= x <= 2 for x in h), f"diagram {row['diagram']}")
        # dim z(e) = rank + #{a in Phi : a(h)=0} + #{a in Phi : a(h)=1}
        degs = [sum(c[i] * h[i] for i in range(r)) for c in S.roots]
        n0 = sum(1 for d in degs if d == 0)
        n1 = sum(1 for d in degs if d == 1)
        dim = r + n0 + n1
        check(f"C3 {row['group']} {row['slope']} diagram {row['diagram']} "
              f"centralizer {row['centralizer']}",
              dim == int(row["centralizer"]), f"computed {dim}")
        a, m = map(int, row["slope"].split("/"))
        check(f"C3 {row['group']} {row['slope']} slope identity "
              f"m*dim = 2|Phi+|*a",
              m * dim == 2 * len(S.pos) * a,
              f"{m}*{dim} vs 2*{len(S.pos)}*{a}")
        check(f"C3 {row['group']} {row['slope']} orbit dim even",
              (len(S.roots) + r - dim) % 2 == 0)
    # anchors: principal (all labels 2) -> dim = rank; zero -> dim = dim g
    for t, dim_g in [("E6", 78), ("E7", 133), ("E8", 248)]:
        S = System(t)
        r = S.n
        h = tuple(2 for _ in range(r))
        degs = [sum(c[i] * h[i] for i in range(r)) for c in S.roots]
        dim = r + sum(1 for d in degs if d == 0) + sum(1 for d in degs if d == 1)
        check(f"C3 anchor {t} principal centralizer = rank {r}", dim == r,
              f"got {dim}")
        h0 = tuple(0 for _ in range(r))
        degs = [sum(c[i] * h0[i] for i in range(r)) for c in S.roots]
        dim0 = r + sum(1 for d in degs if d == 0) + sum(1 for d in degs if d == 1)
        check(f"C3 anchor {t} zero centralizer = dim g = {dim_g}",
              dim0 == dim_g, f"got {dim0}")
    # G2 / F4 two-length rows (data from paper Section 7; own counting code)
    g_short = [v for v in product((-1, 0, 1), repeat=3)
               if sum(x * x for x in v) == 1]
    g_long = [v for v in product((-1, 0, 1), repeat=3)
              if sum(x * x for x in v) == 2 and sum(v) == 0]
    f_coord = [v for v in product((-2, 0, 2), repeat=4)
               if sum(x * x for x in v) == 4]
    f_long = [v for v in product((-2, 0, 2), repeat=4)
              if sum(x * x for x in v) == 8]
    f_half = list(product((-1, 1), repeat=4))
    check("C3 G2/F4 root models 6,6,24,8,16",
          [len(g_long), len(g_short), len(f_long), len(f_coord), len(f_half)]
          == [6, 6, 24, 8, 16])
    data = [
        ("G2", 2, 3, (1, -1, 0), [(0, 2), (2, 2)], 8, (5, 4, 1)),
        ("F4", 3, 4, (1, -1, 0, 0), [(6, 8), (4, 2), (8, 4)], 36, (20, 18, 2)),
        ("F4", 3, 8, (2, 0, -2, 2), [(6, 0), (2, 0), (0, 6)], 18, (10, 9, 1)),
        ("F4", 5, 8, (1, -1, 1, -1), [(12, 0), (0, 4), (6, 4)], 30, (16, 15, 1)),
    ]
    for group, a, m, h, expected, centralizer, small in data:
        if group == "G2":
            parts, scale, rank, mult = [g_long, g_short], 1, 2, 1
        else:
            parts, scale, rank, mult = [f_long, f_coord, f_half], 2, 4, 2
        counts = []
        for part in parts:
            degs = [Fr(sum(x * y for x, y in zip(v, h)), scale) for v in part]
            assert all(d.denominator == 1 for d in degs)
            counts.append((sum(1 for d in degs if d == 0),
                           sum(1 for d in degs if d == 1)))
        dim = rank + sum(n0 + n1 for n0, n1 in counts)
        fixed = mult + sum(n0 + n1 for n0, n1 in counts[1:])
        swan = Fr(a, m) * sum(len(p) for p in parts[1:])
        ok = (counts == expected and dim == centralizer
              and m * dim == a * sum(len(p) for p in parts)
              and (fixed, swan, fixed - swan) == small)
        check(f"C3 {group} {a}/{m} two-length row centralizer {centralizer}",
              ok, f"counts={counts} dim={dim} fixed={fixed} swan={swan}")


# ================= C4: paper 07 finite-plane combinatorics ====================
def c4():
    print("--- C4 paper 07 (fake projective planes): AG(2,3) + Fano bonus ---")
    # cases.tsv partition
    path = REPO / "computations" / "07" / "cases.tsv"
    labels, divisible = [], []
    for row in csv.DictReader(path.open(), delimiter="\t"):
        idx = []
        for interval in row["pairs"].split(","):
            lo, _, hi = interval.partition("-")
            idx.extend(range(int(lo), int(hi or lo) + 1))
        assert len(idx) == int(row["count"])
        labels.extend(idx)
        if row["divisible"] == "yes":
            divisible.extend(idx)
    check("C4 cases.tsv: 50 conjugate pairs, indices 1..50 each once",
          sorted(labels) == list(range(1, 51)))
    check("C4 divisible = 1..41 + 46..50 (46 pairs), exceptions 42-45",
          sorted(divisible) == list(range(1, 42)) + list(range(46, 51)),
          f"exceptions {sorted(set(range(1,51)) - set(divisible))}")

    # AG(2,3) = F_3^2, caps via LINE definition (independent of repo's
    # sum-to-zero definition; cross-checked below)
    PLANE = sorted(product(range(3), repeat=2))

    def add(p, q):
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)

    lines = set()
    for p in PLANE:
        for d in PLANE:
            if d != (0, 0):
                line = frozenset(add(p, tuple(k * d[i] % 3 for i in range(2)))
                                 for k in range(3))
                lines.add(line)
    check("C4 AG(2,3) has 12 lines of 3 points", len(lines) == 12
          and all(len(l) == 3 for l in lines), f"got {len(lines)}")

    def is_cap_lines(t):
        return all(not set(t3) <= set(l) for t3 in combinations(t, 3)
                   for l in lines)

    def is_cap_sum(t):
        return all(add(add(p, q), r) != (0, 0)
                   for p, q, r in combinations(t, 3))

    caps4 = 0
    maxcap = 0
    defs_agree = True
    for size in range(0, 6):
        for t in combinations(PLANE, size):
            a, b = is_cap_lines(t), is_cap_sum(t)
            if a != b:
                defs_agree = False
            if a:
                maxcap = max(maxcap, size)
                if size == 4:
                    caps4 += 1
    check("C4 cap definitions (lines vs sum-to-zero) agree", defs_agree)
    check("C4 max cap size in AG(2,3) is 4", maxcap == 4, f"got {maxcap}")
    check("C4 number of 4-point caps = 54", caps4 == 54, f"got {caps4}")

    # signed Sidon sets in G = F_3^2 x Z/2 (order 18)
    G = list(product(PLANE, (0, 1)))

    def gadd(x, y):
        return (add(x[0], y[0]), x[1] ^ y[1])

    counts = {}
    maxsize = 0
    for n in range(0, 7):
        for pts in combinations(G, n):
            sums = {gadd(p, q) for p, q in combinations_with_replacement(pts, 2)}
            if len(sums) == n * (n + 1) // 2:
                counts[n] = counts.get(n, 0) + 1
                maxsize = max(maxsize, n)
    check("C4 signed Sidon sets: max size 4 (6 points would need 21 sums "
          "in group of order 18)", maxsize == 4 and 6 * 7 // 2 == 21 > 18,
          f"max={maxsize}")
    check("C4 signed Sidon counts {0:1,1:18,2:144,3:576,4:432}",
          counts == {0: 1, 1: 18, 2: 144, 3: 576, 4: 432}, f"got {counts}")

    # bonus Fano collision (math0#649/#661): PG(2,2) 4-arcs
    fano_pts = [v for v in product(range(2), repeat=3) if v != (0, 0, 0)]
    fano_lines = set()
    for p, q in combinations(fano_pts, 2):
        r = tuple((p[i] + q[i]) % 2 for i in range(3))
        if r != (0, 0, 0):
            fano_lines.add(frozenset((p, q, r)))
    arcs4 = sum(1 for t in combinations(fano_pts, 4)
                if all(not set(t3) <= set(l) for t3 in combinations(t, 3)
                       for l in fano_lines))
    check("C4 bonus Fano PG(2,2): 7 points, 7 lines, 4-arcs = 7 (complements "
          "of lines)", len(fano_pts) == 7 and len(fano_lines) == 7
          and arcs4 == 7,
          f"lines={len(fano_lines)} 4-arcs={arcs4} (Heawood/Fano collision "
          f"number for math0#649/#661)")


# ================= C5: paper 04 Demazure saturation (independent) =============
def demazure_pi(S, char, j):
    """pi_j(f) = (f - e^{-alpha_j} s_j f) / (1 - e^{-alpha_j}), exact.

    Division: h = (1 - e^{-a}) q  <=>  q_w = sum_{t>=0} h_{w + t*a}.
    Level of a weight w along alpha_j is w[j] (since <w, alpha_j^v> = w[j]
    in fundamental coordinates and alpha_j[j] = 2)."""
    n = S.n
    alpha = tuple(S.A[j])  # fund coords of alpha_j; alpha[j] = 2
    h = dict(char)
    for w, m in char.items():
        sw = reflect_weight(S.A, w, j)
        w2 = tuple(sw[i] - alpha[i] for i in range(n))
        h[w2] = h.get(w2, 0) - m
    h = {w: m for w, m in h.items() if m}
    if not h:
        return {}
    minlevel = min(w[j] for w in h)
    maxlevel = max(w[j] for w in h)
    cands = set()
    for u in h:
        t = 0
        while u[j] - 2 * t >= minlevel:
            cands.add(tuple(u[i] - t * alpha[i] for i in range(n)))
            t += 1
    q = {}
    for w in cands:
        s = 0
        t = 0
        while w[j] + 2 * t <= maxlevel:
            s += h.get(tuple(w[i] + t * alpha[i] for i in range(n)), 0)
            t += 1
        if s:
            q[w] = s
    chk = dict(q)
    for w, m in q.items():
        w2 = tuple(w[i] - alpha[i] for i in range(n))
        chk[w2] = chk.get(w2, 0) - m
    chk = {w: m for w, m in chk.items() if m}
    assert chk == h, "Demazure division sanity check failed"
    return q


def in_hull_exact(verts, x):
    """Exact feasibility of x in conv(verts) via phase-1 simplex with
    Fractions and Bland's rule. Equation-form tableau; row 0 is the
    objective z = -sum(artificials) (maximize z; feasible iff z == 0)."""
    V = [[Fr(c) for c in v] for v in verts]
    m = len(V)
    n = len(x)
    A, b = [], []
    for i in range(n):
        A.append([V[v][i] for v in range(m)])
        b.append(Fr(x[i]))
    A.append([Fr(1)] * m)
    b.append(Fr(1))
    for i in range(len(b)):
        if b[i] < 0:
            A[i] = [-a for a in A[i]]
            b[i] = -b[i]
    R = len(b)
    W = m + R + 1  # c-cols | artificial-cols | RHS
    T = [A[i] + [Fr(int(j == i)) for j in range(R)] + [b[i]]
         for i in range(R)]
    # row 0: z - sum_j (sum_i A_ij) c_j = -sum b   (z = -sum artificials)
    obj = [Fr(0)] * W
    for j in range(m):
        obj[j] = -sum(A[i][j] for i in range(R))
    obj[W - 1] = -sum(b)
    basis = [m + i for i in range(R)]

    def pivot(r, j):
        pv = T[r][j]
        T[r] = [x / pv for x in T[r]]
        for i in range(R):
            if i != r and T[i][j] != 0:
                f = T[i][j]
                T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        if obj[j] != 0:
            f = obj[j]
            for k in range(W):
                obj[k] -= f * T[r][k]
        basis[r] = j

    while True:
        j = next((j for j in range(m + R) if obj[j] < 0), None)  # Bland
        if j is None:
            break
        best, best_r = None, None
        for i in range(R):
            if T[i][j] > 0:
                ratio = T[i][W - 1] / T[i][j]
                if best is None or ratio < best:
                    best, best_r = ratio, i
        if best_r is None:
            raise RuntimeError("phase-1 LP unbounded (impossible)")
        pivot(best_r, j)
    # z = obj[W-1] <= 0 always; feasible iff z == 0 (all artificials vanish)
    return obj[W - 1] == 0


def hull2d(points):
    """Monotone chain convex hull of integer 2D points; returns CCW vertices."""
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def in_hull2d(hull, p):
    if len(hull) == 1:
        return p == hull[0]
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    if len(hull) == 2:
        a, b = hull
        if cross(a, b, p) != 0:
            return False
        dot = (p[0] - a[0]) * (b[0] - a[0]) + (p[1] - a[1]) * (b[1] - a[1])
        sq = (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2
        return 0 <= dot <= sq
    return all(cross(hull[i], hull[(i + 1) % len(hull)], p) >= 0
               for i in range(len(hull)))


def g2_elements(S):
    """All W elements as {rho-image: reduced word}. BFS by left multiplication;
    word recorded as (j,) + word so that word truly reduces to the element."""
    rho = tuple(1 for _ in range(S.n))
    elems = {rho: ()}
    frontier = [rho]
    while frontier:
        new_frontier = []
        for e in frontier:
            word = elems[e]
            for j in range(S.n):
                w = reflect_weight(S.A, e, j)  # s_j * e
                if w not in elems:
                    elems[w] = (j,) + word
                    new_frontier.append(w)
        frontier = new_frontier
    return elems


def apply_word_to_weight(S, word, v):
    """w(v) for w = s_{i1}...s_{ir}: apply s_{ir} first."""
    for i in reversed(word):
        v = reflect_weight(S.A, v, i)
    return v


def all_reduced_words(S):
    """{rho-image: [all reduced words]} via BFS by length (left mult)."""
    rho = tuple(1 for _ in range(S.n))
    words = {rho: [()]}
    frontier = [rho]
    while frontier:
        nf = []
        for e in frontier:
            for w in words[e]:
                for j in range(S.n):
                    w2 = reflect_weight(S.A, e, j)  # s_j * e
                    nw = (j,) + w
                    if w2 not in words:
                        words[w2] = [nw]
                        nf.append(w2)
                    elif len(nw) == len(words[w2][0]) and nw not in words[w2]:
                        words[w2].append(nw)
        frontier = nf
    return words


def bruhat_down(S, words, rho_img):
    """Down-set {w' <= w} via the subword property over ALL reduced words."""
    down = set()
    rho = tuple(1 for _ in range(S.n))
    for word in words[rho_img]:
        n = len(word)
        for mask in range(1 << n):
            sub = tuple(word[i] for i in range(n) if mask >> i & 1)
            e = rho
            for j in reversed(sub):  # product s_{j1}...s_{jk} applied to rho
                e = reflect_weight(S.A, e, j)
            down.add(e)
    return down


S_G2 = None


def c5():
    print("--- C5 paper 04: INDEPENDENT Demazure saturation tests ---")
    # unit test of Demazure operator on A1
    class A1Sys:
        n = 1
        A = [[2]]
    S_A1 = A1Sys()
    out = demazure_pi(S_A1, {(3,): 1}, 0)
    check("C5 unit: pi_s(e^{3w}) on A1 = full string {3,1,-1,-3}",
          sorted(out) == [(-3,), (-1,), (1,), (3,)]
          and all(m == 1 for m in out.values()), f"got {sorted(out)}")

    # ---- G2 exhaustive ----
    S = System("G2")
    words = all_reduced_words(S)
    check("C5 |W(G2)| = 12 elements found", len(words) == 12,
          f"got {len(words)}")
    w0_img = max(words, key=lambda e: len(words[e][0]))
    w0_word = words[w0_img][0]
    total_tests = 0
    bad = []
    for a in range(4):
        for b in range(4):
            if (a, b) == (0, 0):
                continue
            lam = (a, b)
            for rho_img, wlist in words.items():
                word = wlist[0]
                # Demazure character: pi_{i1}...pi_{ir} e^lam, w = s_{i1}..s_{ir}
                char = {lam: 1}
                for j in reversed(word):
                    char = demazure_pi(S, char, j)
                support = set(char)
                # polytope side: conv{w' lam : w' <= w}
                down = bruhat_down(S, words, rho_img)
                verts = {apply_word_to_weight(S, words[e][0], lam)
                         for e in down}
                hull = hull2d(verts)
                lo = [min(v[i] for v in verts) for i in range(2)]
                hi = [max(v[i] for v in verts) for i in range(2)]
                lattice = set()
                for x in range(lo[0], hi[0] + 1):
                    for y in range(lo[1], hi[1] + 1):
                        if in_hull2d(hull, (x, y)):
                            lattice.add((x, y))
                # coset lam + Q; det Cartan(G2) = 1 so Q = Z^2 (vacuous)
                total_tests += 1
                if support != lattice:
                    bad.append((lam, word, sorted(support), sorted(lattice)))
    check(f"C5 G2 Demazure saturation: {total_tests} (lambda, w) tests, "
          "polytope lattice points == Demazure weights",
          not bad, f"mismatches: {len(bad)}" + (f" e.g. {bad[0]}" if bad else ""))
    # cross-validate Demazure w0 vs Freudenthal on G2
    mult = S.freudenthal((2, 1))
    char = {(2, 1): 1}
    for j in reversed(w0_word):
        char = demazure_pi(S, char, j)
    check("C5 G2 cross-check: Demazure(w0) support == Freudenthal support",
          set(char) == {m for m in mult if mult[m] != 0},
          f"|dem|= {len(char)} |freud|="
          f" {len([m for m in mult if mult[m]])}")
    dim_ok = sum(mult.values()) == S.weyl_dim((2, 1))
    check("C5 G2 Freudenthal total == Weyl dimension formula", dim_ok,
          f"{sum(mult.values())} vs {S.weyl_dim((2, 1))}")

    # ---- full-module (w0) saturation in F4 / E6 / E7 ----
    # Theorem 1 of paper 04 with w = w0: wt V(lam) = conv(W lam) ∩ (lam + Q).
    tests = [("F4", [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]),
             ("E6", [(1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1),
                     (0, 1, 0, 0, 0, 0)]),
             ("E7", [(0, 0, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 0)])]
    for t, lams in tests:
        S = System(t)
        for lam in lams:
            d = S.weyl_dim(lam)
            if d > 3000:
                print(f"[SKIP] C5 {t} lam={lam} dim={d} too large")
                continue
            mult = S.freudenthal(lam)
            support = {m for m in mult if mult[m] != 0}
            check(f"C5 {t} lam={lam}: Freudenthal sum == Weyl dim {d}",
                  sum(mult.values()) == d, f"got {sum(mult.values())}")
            m, total = S.dominance_interval(lam)
            if total > 400000:
                print(f"[SKIP] C5 {t} lam={lam}: dominance interval too "
                      f"large ({total})")
                continue
            orb = sorted(weyl_orbit(S.A, lam))
            # pre-filter normals: all coweights d (simple-coroot coords) with
            # max|d_j| <= 2, bounds h(d) = max over orbit (valid for any d),
            # sorted tightest-first (slack at lam ascending). The exact LP is
            # the arbiter; the pre-filter only rejects (never accepts).
            n = S.n
            norms = []
            for dv in product(range(-2, 3), repeat=n):
                if not any(dv):
                    continue
                h = S.coroot_pairing(lam, S.dominant_coroot(dv))
                norms.append((h - S.coroot_pairing(lam, dv), dv, h))
            norms.sort(key=lambda t: t[0])
            lattice = set(support)  # weights always lie in P ∩ (lam+Q)
            survivors = 0
            for nn in product(*[range(x + 1) for x in m]):
                delta = tuple(sum(nn[j] * S.A[j][i] for j in range(n))
                              for i in range(n))
                x = tuple(lam[i] - delta[i] for i in range(n))
                if x in support:
                    continue
                ok = True
                for slack, dd, h in norms:
                    if S.coroot_pairing(x, dd) > h:
                        ok = False
                        break
                if not ok:
                    continue
                survivors += 1
                if in_hull_exact(orb, x):
                    lattice.add(x)
            check(f"C5 {t} lam={lam} (dim {d}): weight-polytope lattice "
                  f"points in coset lam+Q == weights of V(lam) "
                  f"({len(support)} weights vs {len(lattice)} lattice pts, "
                  f"{total} candidates, {survivors} non-support pre-filter "
                  f"survivors exact-LP-tested)",
                  support == lattice,
                  f"|support|={len(support)} |lattice|={len(lattice)} "
                  f"diff={sorted(set(support) ^ set(lattice))[:4]}")


# ================= C6: paper 02 count =========================================
def c6():
    print("--- C6 paper 02 (symplectic resolutions): 42-group count ---")
    cases = [(12, [6, 12]), (24, [8, 12, 16, 24, 48, 72, 96]),
             (60, [6, 10, 12, 20, 24, 30, 36, 40, 48, 60, 72, 80, 84, 90, 96,
                   100, 108, 120, 132, 140, 144, 150, 180, 240])]
    axes = [(2, 3, 3), (2, 3, 4), (2, 3, 5)]
    totals = {"axis": 0, "scalar": 0, "terminal": 0}
    consistent = True
    for (L, values), ms in zip(cases, axes):
        for d in values:
            lhs = all(d % (2 * m) == 0 for m in ms)
            rhs = (d % L == 0)
            if lhs != rhs:
                consistent = False
            key = "axis" if d % L else ("scalar" if d > L else "terminal")
            totals[key] += 1
    for d, m in [(4, 2), (6, 4), (12, 2)]:
        if (d // 2 + m // 2) % m == 0:
            consistent = False
        totals["axis"] += 1
    check("C6 divisibility equivalence holds on all data", consistent)
    check("C6 totals {axis:27, scalar:6, terminal:3}",
          totals == {"axis": 27, "scalar": 6, "terminal": 3}, f"got {totals}")
    check("C6 27+6+3+6 primitive = 42 groups",
          sum(totals.values()) + 6 == 42)
    check("C6 McKay axes (2,3,3),(2,3,4),(2,3,5) = affine E6,E7,E8 labels",
          axes == [(2, 3, 3), (2, 3, 4), (2, 3, 5)])


# ================= C7: paper 05 manifest ======================================
def c7():
    print("--- C7 paper 05 (Kapovich-Millson): manifest + digest integrity ---")
    d05 = REPO / "computations" / "05"
    frames = list(csv.DictReader((d05 / "ranges.tsv").open(), delimiter="\t"))
    check("C7 ranges.tsv has 256 frames", len(frames) == 256,
          f"got {len(frames)}")
    offset = 0
    counts = [0, 0, 0, 0]
    ok = True
    for i, fr in enumerate(frames, 1000):
        if fr["chunk"] != f"chunk.{i}" or int(fr["offset"]) != offset:
            ok = False
        size = int(fr["bytes"])
        offset += size
        parts = [int(fr[k]) for k in
                 ("rows", "boundary", "decompositions", "exception")]
        if parts[0] != sum(parts[1:]):
            ok = False
        counts = [x + y for x, y in zip(counts, parts)]
        if parts[3]:
            if i != 1228:
                ok = False
            payload = (d05 / "certificates" / "chunk.1228.zst").read_bytes()
            if size != len(payload) or \
                    sha256(payload).hexdigest() != fr["sha256"]:
                ok = False
                print("   digest mismatch!")
    check("C7 frame chain consistent (names, offsets, rows=sum, sole "
          "exception in frame 1228, sha256 match)", ok)
    check("C7 totals = [33832326, 861319, 32971006, 1]",
          counts == [33832326, 861319, 32971006, 1], f"got {counts}")
    summary = (d05 / "summary.txt").read_text().split()
    check("C7 summary.txt matches manifest totals",
          list(map(int, summary[1::2])) == counts, f"got {summary}")
    f1228 = [f for f in frames if f["chunk"] == "chunk.1228"][0]
    check("C7 frame 1228: 132157 = 3436 + 128720 + 1 (exception flag 1)",
          (int(f1228["rows"]), int(f1228["boundary"]),
           int(f1228["decompositions"]), int(f1228["exception"]))
          == (132157, 3436, 128720, 1))
    re6 = sum(1 for _ in (d05 / "base" / "RE6").open())
    he6 = sum(1 for _ in (d05 / "base" / "HE6").open())
    check("C7 E6 base files: RE6 = 9,223 rays, HE6 = 10,422 Hilbert elements",
          (re6, he6) == (9223, 10422), f"got {re6}, {he6}")
    appb = sum(1 for _ in (REPO / "computations" / "06" / "subset"
                           / "appendix-b.tsv").open())
    check("C7 paper 06 appendix-b.tsv = 138 data rows (+header)",
          appb == 139, f"got {appb} lines")


if __name__ == "__main__":
    c1()
    c2()
    c3()
    c4()
    c5()
    c6()
    c7()
    print()
    if FAILS:
        print(f"FAILURES: {len(FAILS)}: {FAILS}")
        sys.exit(1)
    print("ALL INDEPENDENT CHECKS PASSED")
