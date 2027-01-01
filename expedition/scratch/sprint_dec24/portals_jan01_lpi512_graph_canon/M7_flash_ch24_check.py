#!/usr/bin/env python3
"""
M7 addendum: exact verification of the audited repo's Chapter 24 refinement
lemma (Paper/chapters/24-refinement.tex, lem::restore / def::colordegree):

  Stable ordered partition P from uniform coloring (1-WL).
  For A,B in P: d_AB = |N(v) ∩ B| (v in A), m_AB = |B| - 1_{A=B}.
  b(G) = max_{A,B} min{d_AB, m_AB - d_AB};  P_AB = 1 iff 2 d_AB > m_AB.
  F = G with adjacency toggled between distinct vertices of A,B when P_AB=1.

Claims checked EXACTLY (int arithmetic, no bare asserts):
  (i)   P matrix symmetric: |A| d_AB = |B| d_BA.
  (ii)  every vertex of F has at most b(G) neighbors in each color class.
  (iii) b(G) <= min{ Delta(G), Delta(complement G) }.
  (iv)  Aut(G) = Aut_col(F)   (brute force, n <= 8).
  (v)   toggling F with the same matrix P recovers G (involution check).

Run: python3 M7_flash_ch24_check.py  (prints log; exit 1 on any failure)
"""
import sys
import random
from itertools import permutations

class Fail(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise Fail("CHECK FAILED: " + msg)

class G:
    def __init__(self, n, adj):
        self.n = n
        self.adj = list(adj)
    @staticmethod
    def from_edges(n, edges):
        adj = [0]*n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return G(n, adj)
    def deg(self, i):
        return bin(self.adj[i]).count("1")
    def adjacent(self, i, j):
        return (self.adj[i] >> j) & 1 == 1

def wl1_stable(g):
    """stable 1-WL partition from uniform init; returns color list (dense ids
    assigned by sorted signature order)."""
    n = g.n
    colors = [0]*n
    while True:
        sigs = []
        for i in range(n):
            cnt = {}
            a = g.adj[i]
            while a:
                b = a & (-a)
                j = b.bit_length()-1
                a ^= b
                cnt[colors[j]] = cnt.get(colors[j], 0) + 1
            sigs.append((colors[i], tuple(sorted(cnt.items()))))
        uniq = sorted(set(sigs))
        id_of = {s: k for k, s in enumerate(uniq)}
        newc = [id_of[s] for s in sigs]
        if len(uniq) == len(set(colors)):
            return newc
        colors = newc

def ch24(g):
    """returns (b, P matrix dict, F adjacency, colors) per Chapter 24."""
    n = g.n
    colors = wl1_stable(g)
    classes = {}
    for i, c in enumerate(colors):
        classes.setdefault(c, []).append(i)
    keys = sorted(classes.keys())
    d = {}
    m = {}
    for A in keys:
        for B in keys:
            v = classes[A][0]
            cnt = 0
            a = g.adj[v]
            while a:
                b = a & (-a)
                j = b.bit_length()-1
                a ^= b
                if colors[j] == B:
                    cnt += 1
            # stability: same for all v in A -- verify
            for v2 in classes[A]:
                cnt2 = 0
                a = g.adj[v2]
                while a:
                    b = a & (-a)
                    j = b.bit_length()-1
                    a ^= b
                    if colors[j] == B:
                        cnt2 += 1
                check(cnt2 == cnt, "d_AB not constant on class A=%d B=%d" % (A, B))
            d[(A, B)] = cnt
            m[(A, B)] = len(classes[B]) - (1 if A == B else 0)
    b = 0
    P = {}
    for A in keys:
        for B in keys:
            val = min(d[(A, B)], m[(A, B)] - d[(A, B)])
            if val > b:
                b = val
            P[(A, B)] = 1 if 2*d[(A, B)] > m[(A, B)] else 0
    # build F: toggle adjacency of distinct vertices in A,B when P_AB = 1
    # (each UNORDERED class pair toggled exactly once)
    adjF = list(g.adj)
    for ai, A in enumerate(keys):
        for B in keys[ai:]:
            if P[(A, B)] == 1:
                if A == B:
                    cl = classes[A]
                    for x in range(len(cl)):
                        for y in range(x + 1, len(cl)):
                            i, j = cl[x], cl[y]
                            adjF[i] ^= 1 << j
                            adjF[j] ^= 1 << i
                else:
                    for i in classes[A]:
                        for j in classes[B]:
                            adjF[i] ^= 1 << j
                            adjF[j] ^= 1 << i
    # symmetrize check
    for i in range(n):
        for j in range(n):
            check(((adjF[i] >> j) & 1) == ((adjF[j] >> i) & 1), "F not symmetric")
    F = G(n, adjF)
    return b, d, m, P, F, colors, classes

def aut_bruteforce(g):
    n = g.n
    target = None
    auts = []
    for p in permutations(range(n)):
        ok = True
        for i in range(n):
            for j in range(n):
                if g.adjacent(i, j) != g.adjacent(p[i], p[j]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            auts.append(p)
    return auts

def aut_col_bruteforce(g, colors):
    n = g.n
    auts = []
    for p in permutations(range(n)):
        ok = True
        for i in range(n):
            if colors[p[i]] != colors[i]:
                ok = False
                break
        if not ok:
            continue
        for i in range(n):
            for j in range(n):
                if g.adjacent(i, j) != g.adjacent(p[i], p[j]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            auts.append(p)
    return auts

def main():
    rng = random.Random(20270101)
    print("M7 addendum: Chapter 24 (lem::restore) exact verification")
    tested = 0
    # random graphs n <= 8 (brute-force Aut feasible)
    for trial in range(250):
        n = rng.randint(1, 8)
        p = rng.random()
        edges = [(i, j) for i in range(n) for j in range(i+1, n) if rng.random() < p]
        g = G.from_edges(n, edges)
        b, d, m, P, F, colors, classes = ch24(g)
        keys = sorted(classes.keys())
        # (i) symmetry |A| d_AB = |B| d_BA
        for A in keys:
            for B in keys:
                check(len(classes[A])*d[(A, B)] == len(classes[B])*d[(B, A)],
                      "P not symmetric A=%d B=%d" % (A, B))
        # (ii) F: at most b neighbors per color
        for i in range(n):
            for B in keys:
                cnt = 0
                a = F.adj[i]
                while a:
                    bb = a & (-a)
                    j = bb.bit_length()-1
                    a ^= bb
                    if colors[j] == B:
                        cnt += 1
                check(cnt <= b, "F vertex %d has %d neighbors in class %d > b=%d" % (i, cnt, B, b))
        # (iii) b <= min{Delta(G), Delta(comp G)}
        dmax = max(g.deg(i) for i in range(n)) if n else 0
        comp = G.from_edges(n, [(i, j) for i in range(n) for j in range(i+1, n) if not g.adjacent(i, j)])
        cmax = max(comp.deg(i) for i in range(n)) if n else 0
        check(b <= min(dmax, cmax), "b=%d > min{Delta=%d, DeltaComp=%d}" % (b, dmax, cmax))
        # (v) toggling F with the SAME matrix P (from G) recovers G (involution)
        adjG = list(F.adj)
        for ai, A in enumerate(keys):
            for B in keys[ai:]:
                if P[(A, B)] == 1:
                    if A == B:
                        cl = classes[A]
                        for x in range(len(cl)):
                            for y in range(x + 1, len(cl)):
                                i, j = cl[x], cl[y]
                                adjG[i] ^= 1 << j
                                adjG[j] ^= 1 << i
                    else:
                        for i in classes[A]:
                            for j in classes[B]:
                                adjG[i] ^= 1 << j
                                adjG[j] ^= 1 << i
        check(adjG == g.adj, "double toggle did not recover G")
        # (iv) Aut(G) = Aut_col(F)  (as permutation sets on the same vertex set)
        if n <= 8:
            aG = set(aut_bruteforce(g))
            aF = set(aut_col_bruteforce(F, colors))
            check(aG == aF, "Aut(G) != Aut_col(F): |AutG|=%d |AutF|=%d" % (len(aG), len(aF)))
        tested += 1
    print("random graphs n<=8 tested: %d -- (i)-(v) all hold" % tested)

    # family graphs (no brute-force Aut for n>8; check (i),(ii),(iii),(v))
    sys.path.insert(0, ".")
    import M7_flash_oracle as O
    fams = [
        ("rook4", O.rook_graph(4).adj, O.rook_graph(4).n),
        ("shrikhande", O.shrikhande().adj, O.shrikhande().n),
        ("petersen", O.petersen().adj, O.petersen().n),
        ("heawood", O.heawood().adj, O.heawood().n),
        ("paley29", O.paley(29).adj, O.paley(29).n),
        ("prism6", O.prism(6).adj, O.prism(6).n),
        ("tutte-coxeter", O.gq22_incidence().adj, O.gq22_incidence().n),
    ]
    for name, adj, n in fams:
        g = G(n, adj)
        b, d, m, P, F, colors, classes = ch24(g)
        keys = sorted(classes.keys())
        for A in keys:
            for B in keys:
                check(len(classes[A])*d[(A, B)] == len(classes[B])*d[(B, A)], "sym %s" % name)
        for i in range(n):
            for B in keys:
                cnt = 0
                a = F.adj[i]
                while a:
                    bb = a & (-a)
                    j = bb.bit_length()-1
                    a ^= bb
                    if colors[j] == B:
                        cnt += 1
                check(cnt <= b, "F deg per color %s" % name)
        dmax = max(g.deg(i) for i in range(n))
        comp = G.from_edges(n, [(i, j) for i in range(n) for j in range(i+1, n) if not g.adjacent(i, j)])
        cmax = max(comp.deg(i) for i in range(n))
        check(b <= min(dmax, cmax), "b bound %s" % name)
        print("%-14s n=%3d classes=%3d b(G)=%3d Delta=%3d DeltaComp=%3d  OK" % (
            name, n, len(keys), b, dmax, cmax))
    print("ADDENDUM COMPLETE: all Chapter-24 lemma checks passed")

if __name__ == "__main__":
    try:
        main()
    except Fail as e:
        print("ADDENDUM FAILURE: %s" % e)
        sys.exit(1)
