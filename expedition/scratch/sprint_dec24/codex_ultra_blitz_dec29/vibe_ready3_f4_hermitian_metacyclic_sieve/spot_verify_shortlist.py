#!/usr/bin/env python3
"""
spot_verify_shortlist.py -- INDEPENDENT end-to-end spot-check of 3 entries of
metacyclic_sub200_shortlist.json.

Deliberately does NOT import metacyclic_sieve.py.  For each chosen entry it:
  1. parses the entry's presentation string and rebuilds the group with fresh
     code (own builders, own multiplication tables),
  2. verifies group axioms (identity, inverses, full associativity),
  3. maps A_elements / B_elements (JSON encodings) into the rebuilt group,
  4. rebuilds L_A, L_B, L_{A^-1}, L_{B^-1} directly from the definition
     (L_S)_{x,y} = #{s in S : s*y = x} mod 2 as explicit 0/1 matrices,
  5. recomputes the CSS multiset condition from scratch (exact counts),
  6. recomputes rank_F2(H_X), rank_F2(H_Z) with a fresh list-based Gaussian
     elimination (different pivot order than the sieve's bitset code),
  7. recomputes k = 2|G| - rX - rZ,
  8. recomputes 4-cycle counts by brute force over row pairs,
  9. recomputes <A ∪ B> and generates_G,
and compares every value against the JSON.  Prints MATCH/MISMATCH per entry.
Pure stdlib, exact integer arithmetic, no floats.
"""

import json
import re
import sys
from itertools import permutations

WORKSPACE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve"
JSON_PATH = WORKSPACE + "/metacyclic_sub200_shortlist.json"


def require(cond, msg):
    if not cond:
        raise RuntimeError("SPOT-CHECK REQUIRE-FAILED: " + msg)


# ---------------------------------------------------------------- fresh builders

class FG:
    """Fresh group: elements + mul/inv/e, tables built by dict lookups."""
    def __init__(self, elements, mul, inv, e):
        self.elements = list(elements)
        self.n = len(self.elements)
        self.idx = {}
        for i, g in enumerate(self.elements):
            require(g not in self.idx, "dup element")
            self.idx[g] = i
        self.e = self.idx[e]
        self.mul = [[self.idx[mul(a, b)] for b in self.elements] for a in self.elements]
        self.inv = [self.idx[inv(a)] for a in self.elements]

    def m(self, i, j):
        return self.mul[i][j]


def fg_metacyclic(b, m, u):
    elems = [(i, j) for i in range(b) for j in range(m)]
    def mul(p, q):
        return ((p[0] + pow(u, p[1], b) * q[0]) % b, (p[1] + q[1]) % m)
    def inv(p):
        return ((-p[0] * pow(u, (-p[1]) % m, b)) % b, (-p[1]) % m)
    return FG(elems, mul, inv, (0, 0))


def fg_dicyclic(t):
    T = 2 * t
    elems = [(i, s) for i in range(T) for s in (0, 1)]
    def mul(p, q):
        i, s = p
        i2, s2 = q
        if s == 0:
            return ((i + i2) % T, s2)
        if s2 == 0:
            return ((i - i2) % T, 1)
        return ((i - i2 + t) % T, 0)
    def inv(p):
        i, s = p
        return ((-i) % T, 0) if s == 0 else ((t + i) % T, 1)
    return FG(elems, mul, inv, (0, 0))


def fg_dihedral(nn):
    elems = [(i, s) for i in range(nn) for s in (0, 1)]
    def mul(p, q):
        i, s = p
        i2, s2 = q
        if s == 0:
            return ((i + i2) % nn, s2)
        return ((i - i2) % nn, 1 - s2)
    def inv(p):
        return ((-p[0]) % nn, 0) if p[1] == 0 else (p[0], 1)
    return FG(elems, mul, inv, (0, 0))


def fg_cyclic(c):
    return FG(list(range(c)), lambda p, q: (p + q) % c, lambda p: (-p) % c, 0)


def fg_q8():
    BMT = {(0,0):(0,0),(0,1):(1,0),(0,2):(2,0),(0,3):(3,0),
           (1,0):(1,0),(1,1):(0,1),(1,2):(3,0),(1,3):(2,1),
           (2,0):(2,0),(2,1):(3,1),(2,2):(0,1),(2,3):(1,0),
           (3,0):(3,0),(3,1):(2,0),(3,2):(1,1),(3,3):(0,1)}
    elems = [(b, s) for b in range(4) for s in (0, 1)]
    def mul(p, q):
        b3, s3 = BMT[(p[0], q[0])]
        return (b3, p[1] ^ q[1] ^ s3)
    def inv(p):
        return (0, p[1]) if p[0] == 0 else (p[0], 1 - p[1])
    return FG(elems, mul, inv, (0, 0))


def fg_perms(n, even_only):
    def parity(p):
        c = 0
        for i in range(n):
            for j in range(i + 1, n):
                if p[i] > p[j]:
                    c += 1
        return c % 2
    elems = [tuple(p) for p in permutations(range(n))
             if (not even_only) or parity(p) == 0]
    def mul(p, q):
        return tuple(p[q[i]] for i in range(n))
    def inv(p):
        r = [0] * n
        for i in range(n):
            r[p[i]] = i
        return tuple(r)
    return FG(elems, mul, inv, tuple(range(n)))


def fg_sl23():
    elems = [(a, b, c, d) for a in range(3) for b in range(3)
             for c in range(3) for d in range(3) if (a * d - b * c) % 3 == 1]
    require(len(elems) == 24, "SL23 order")
    def mul(p, q):
        a, b, c, d = p
        e, f, g, h = q
        return ((a*e + b*g) % 3, (a*f + b*h) % 3, (c*e + d*g) % 3, (c*f + d*h) % 3)
    def inv(p):
        a, b, c, d = p
        return (d % 3, (-b) % 3, (-c) % 3, a % 3)
    return FG(elems, mul, inv, (1, 0, 0, 1))


def fg_product(g1, g2):
    elems = [(x, y) for x in g1.elements for y in g2.elements]
    def mul(p, q):
        return (g1.elements[g1.mul[g1.idx[p[0]]][g1.idx[q[0]]]],
                g2.elements[g2.mul[g2.idx[p[1]]][g2.idx[q[1]]]])
    def inv(p):
        return (g1.elements[g1.inv[g1.idx[p[0]]]],
                g2.elements[g2.inv[g2.idx[p[1]]]])
    return FG(elems, mul, inv, (g1.elements[g1.e], g2.elements[g2.e]))


# ---------------------------------------------------------------- presentation parser

def split_top_level(s, sep):
    parts = []
    depth = 0
    cur = ""
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            parts.append(cur)
            cur = ""
            i += len(sep)
            continue
        cur += ch
        i += 1
    parts.append(cur)
    return [p.strip() for p in parts]


def build_from_presentation(pres):
    pres = pres.strip()
    if " × " in pres:
        parts = split_top_level(pres, " × ")
        require(len(parts) == 2, "product presentation split: " + pres)
        g1 = build_from_presentation(parts[0])
        g2 = build_from_presentation(parts[1])
        return fg_product(g1, g2)
    p = pres
    if p.startswith("(") and p.endswith(")"):
        p = p[1:-1].strip()
    if p.startswith("SL(2,3)"):
        return fg_sl23()
    m = re.match(r"^<x,y \| x\^(\d+)=1, y\^(\d+)=1, y x y\^-1 = x\^(\d+)>$", p)
    if m:
        return fg_metacyclic(int(m.group(1)), int(m.group(2)), int(m.group(3)))
    m = re.match(r"^<a,b \| a\^(\d+)=1, b\^2=a\^(\d+), b a b\^-1 = a\^-1>$", p)
    if m:
        T = int(m.group(1))
        t = int(m.group(2))
        require(T == 2 * t, "dicyclic presentation inconsistent")
        return fg_dicyclic(t)
    m = re.match(r"^<r,s \| r\^(\d+)=1, s\^2=1, s r s\^-1 = r\^-1>$", p)
    if m:
        return fg_dihedral(int(m.group(1)))
    m = re.match(r"^<c \| c\^(\d+)=1>$", p)
    if m:
        return fg_cyclic(int(m.group(1)))
    if p == "<i,j | i^4=1, i^2=j^2, j i j^-1 = i^-1>":
        return fg_q8()
    m = re.match(r"^<a,b \| a\^2=1, b\^(\d+)=1, \(ab\)\^(\d+)=1>$", p)
    if m:
        be, ae = int(m.group(1)), int(m.group(2))
        table = {(2, 3): (3, False), (3, 3): (4, True),
                 (4, 3): (4, False), (3, 5): (5, True)}
        require((be, ae) in table, "unknown perm presentation " + p)
        n, even = table[(be, ae)]
        return fg_perms(n, even)
    raise RuntimeError("cannot parse presentation: " + pres)


# ---------------------------------------------------------------- fresh verification math

def verify_axioms(g):
    n = g.n
    for x in range(n):
        require(g.mul[g.e][x] == x and g.mul[x][g.e] == x, "identity")
        require(g.mul[x][g.inv[x]] == g.e and g.mul[g.inv[x]][x] == g.e, "inverse")
    for x in range(n):
        for y in range(n):
            for z in range(n):
                require(g.mul[g.mul[x][y]][z] == g.mul[x][g.mul[y][z]],
                        "associativity at %d,%d,%d" % (x, y, z))


def conv(x):
    if isinstance(x, list):
        return tuple(conv(y) for y in x)
    return x


def L_matrix(g, S):
    """(L_S)_{x,y} = #{s in S : s*y = x} mod 2, built directly from definition."""
    n = g.n
    L = [[0] * n for _ in range(n)]
    for s in S:
        si = g.idx[s]
        for y in range(n):
            x = g.mul[si][y]
            L[x][y] ^= 1
    return L


def rank_list(M):
    """Fresh Gaussian elimination over F2 on an explicit list-of-lists matrix.
    Pivots scanned column-by-column left to right, rows processed bottom-up."""
    M = [row[:] for row in M]
    nrows = len(M)
    ncols = len(M[0]) if nrows else 0
    r = 0
    for col in range(ncols):
        piv = -1
        for row in range(nrows - 1, r - 1, -1):
            if M[row][col] == 1:
                piv = row
                break
        if piv < 0:
            continue
        M[r], M[piv] = M[piv], M[r]
        for row in range(nrows):
            if row != r and M[row][col] == 1:
                Mr = M[row]
                Mp = M[r]
                for c in range(ncols):
                    Mr[c] ^= Mp[c]
        r += 1
        if r == nrows:
            break
    return r


def hstack(A, B):
    return [ra + rb for ra, rb in zip(A, B)]


def css_condition_fresh(g, A, B, orientation):
    """Exact multiset parity check with plain multiplicity dicts."""
    def counts(pairs):
        d = {}
        for (x, y) in pairs:
            p = g.mul[g.idx[x]][g.idx[y]]
            d[p] = d.get(p, 0) + 1
        return d
    inv_el = [g.elements[g.inv[g.idx[x]]] for x in g.elements]
    if orientation == 1:
        L = counts([(a, b) for a in A for b in B])
        R = counts([(b, a) for a in A for b in B])
    else:
        Ainv = [inv_el[g.idx[a]] for a in A]
        Binv = [inv_el[g.idx[b]] for b in B]
        L = counts([(a, b) for a in A for b in Binv])
        R = counts([(b, a) for a in B for a in Ainv])
    for k in set(L) | set(R):
        if (L.get(k, 0) % 2) != (R.get(k, 0) % 2):
            return False
    return True


def four_cycles_fresh(rows):
    """rows: list of sets of column indices. Brute force over row pairs."""
    total = 0
    n = len(rows)
    for i in range(n):
        for j in range(i + 1, n):
            sh = len(rows[i] & rows[j])
            if sh >= 2:
                total += sh * (sh - 1) // 2
    return total


def row_col_sets(M):
    return [set(c for c in range(len(row)) if row[c] == 1) for row in M]


def closure_fresh(g, gens):
    seen = set([g.e])
    elems = [g.e]
    for x in gens:
        xi = g.idx[x]
        if xi not in seen:
            seen.add(xi)
            elems.append(xi)
    i = 0
    while i < len(elems):
        a = elems[i]
        i += 1
        for b in list(elems):
            for c in (g.mul[a][b], g.mul[b][a]):
                if c not in seen:
                    seen.add(c)
                    elems.append(c)
    return elems


# ---------------------------------------------------------------- main spot-check

def main():
    with open(JSON_PATH) as f:
        data = json.load(f)
    shortlist = data["shortlist"]
    require(len(shortlist) >= 3, "shortlist too small")

    # choose 3 entries: rank 1, first generates_G=false (if any) else middle, last
    picks = [0]
    false_idx = None
    for i, e in enumerate(shortlist):
        if not e["generates_G"]:
            false_idx = i
            break
    if false_idx is not None:
        picks.append(false_idx)
    else:
        picks.append(len(shortlist) // 2)
    picks.append(len(shortlist) - 1)
    seen = set()
    picks = [p for p in picks if not (p in seen or seen.add(p))]
    while len(picks) < 3:
        for i in range(len(shortlist)):
            if i not in picks:
                picks.append(i)
                break
    picks = picks[:3]

    all_ok = True
    for pi in picks:
        e = shortlist[pi]
        print("=== spot-check rank #%d: %s ===" % (e["rank"], e["group"]))
        ok = True

        def check(cond, msg):
            nonlocal ok
            if cond:
                print("  OK   " + msg)
            else:
                ok = False
                print("  FAIL " + msg)

        # 1. rebuild group from presentation string
        g = build_from_presentation(e["presentation"])
        check(g.n == e["order"], "order %d == JSON %d" % (g.n, e["order"]))
        check(2 * g.n == e["n_qubits"], "n_qubits %d" % (2 * g.n))
        verify_axioms(g)
        print("  OK   group axioms (identity/inverses/full associativity) verified")

        # 2. map element encodings
        A = [conv(x) for x in e["A_elements"]]
        B = [conv(x) for x in e["B_elements"]]
        for x in A + B:
            require(x in g.idx, "element encoding not in rebuilt group: %r" % (x,))
        check(len(A) + len(B) == e["w"], "w = %d" % (len(A) + len(B)))

        # 3. CSS condition from scratch (orientation(s) from JSON string)
        ostr = e["css_orientation"]
        if "both" in ostr:
            c1 = css_condition_fresh(g, A, B, 1)
            c2 = css_condition_fresh(g, A, B, 2)
            check(c1 and c2, "CSS both orientations hold (fresh)")
            orient = 1
        elif "L_{B^-1}" in ostr:
            check(css_condition_fresh(g, A, B, 1), "CSS orientation 1 holds (fresh)")
            orient = 1
        else:
            check(css_condition_fresh(g, A, B, 2), "CSS orientation 2 holds (fresh)")
            orient = 2

        # 4. rebuild L matrices from definition, stack H_X / H_Z
        LA = L_matrix(g, A)
        LB = L_matrix(g, B)
        Ainv = [g.elements[g.inv[g.idx[a]]] for a in A]
        Binv = [g.elements[g.inv[g.idx[b]]] for b in B]
        LAinv = L_matrix(g, Ainv)
        LBinv = L_matrix(g, Binv)
        HX = hstack(LA, LB)
        if orient == 1:
            HZ = hstack(LBinv, LAinv)
        else:
            HZ = hstack(LB, LA)

        # 5. ranks with fresh list-based elimination
        rX = rank_list(HX)
        rZ = rank_list(HZ)
        check(rX == e["rank_r"], "rank_r %d == JSON %d" % (rX, e["rank_r"]))
        check(rZ == e["rank_r_Z"], "rank_r_Z %d == JSON %d" % (rZ, e["rank_r_Z"]))
        k = 2 * g.n - rX - rZ
        check(k == e["k_exact"], "k %d == JSON %d" % (k, e["k_exact"]))

        # 6. 4-cycles brute force from the fresh matrices
        fcX = four_cycles_fresh(row_col_sets(HX))
        fcZ = four_cycles_fresh(row_col_sets(HZ))
        check(fcX == e["four_cycles_X"], "fc_X %d == JSON %d" % (fcX, e["four_cycles_X"]))
        check(fcZ == e["four_cycles_Z"], "fc_Z %d == JSON %d" % (fcZ, e["four_cycles_Z"]))

        # 7. generates_G from scratch
        gen = closure_fresh(g, A + B)
        check(len(gen) == e["subgroup_generated_order"],
              "|<A∪B>| %d == JSON %d" % (len(gen), e["subgroup_generated_order"]))
        check((len(gen) == g.n) == e["generates_G"],
              "generates_G %s == JSON %s" % (len(gen) == g.n, e["generates_G"]))
        check((1 if e["generates_G"] else 2) == e["tier"],
              "tier %d consistent with generates_G" % e["tier"])

        # 8. Tanner components from scratch: BFS on the EXPLICIT H_X matrix
        # (nodes = n rows + 2n columns; edge iff HX[i][j]==1) -- independent
        # of any row-support formula.
        n = g.n
        ncols = 2 * n
        adj = [[] for _ in range(n + ncols)]
        for i in range(n):
            row = HX[i]
            for j in range(ncols):
                if row[j] == 1:
                    adj[i].append(n + j)
                    adj[n + j].append(i)
        comps = 0
        seen = [False] * (n + ncols)
        for s in range(n + ncols):
            if seen[s]:
                continue
            comps += 1
            stack = [s]
            seen[s] = True
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if not seen[v]:
                        seen[v] = True
                        stack.append(v)
        check(comps == e["tanner_components"],
              "tanner_components %d == JSON %s (BFS on explicit H_X)"
              % (comps, e["tanner_components"]))
        check(comps == e["component_count"], "component_count consistent")
        check((comps == 1) == e["connected_tanner"], "connected_tanner consistent")

        print("  => %s" % ("MATCH" if ok else "MISMATCH"))
        all_ok = all_ok and ok

    print("")
    print("SPOT-CHECK VERDICT: %s (%d entries checked)"
          % ("ALL MATCH" if all_ok else "MISMATCH FOUND", len(picks)))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
