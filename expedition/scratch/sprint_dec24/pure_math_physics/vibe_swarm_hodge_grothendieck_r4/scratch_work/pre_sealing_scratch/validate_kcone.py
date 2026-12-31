#!/usr/bin/env python3
"""Validate the K-cone facet structure theorem on small unit systems.

Theorem under test: for a centrally symmetric spanning unit set U in Q^d,
K = cone(E_1,E_2,E_3, R_1(U), R_2(U), R_3(U)) in V = Q^{3+3d} has
#facets(K) = 3 * f(P)^2, where P = conv(U), f(P) = #facets of P,
and facet normals are (up to scale and S_3 permutation)
   n = (0, 0, 1, z_1, z_2, 0),  z_k = facet equation of P (polar vertex).

C case: U = {+-1, +-i} in Q^2 (d=2), V = Q^9, 15 rays. Brute force complete.
"""
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

sys.path.insert(0, ".")
from hull_dd import solve_system, dot_int, rank_int


def build_rays(U, d):
    """Rays in V = Q^{3+3d}: E_1,E_2,E_3 and R_k(u)."""
    rays = []
    for i in range(3):
        r = [F(0)] * (3 + 3 * d)
        r[i] = F(1)
        rays.append(tuple(r))
    for k in range(3):
        for u in U:
            r = [F(0)] * (3 + 3 * d)
            # R_1(u) = E_2+E_3 + slot1 u ; R_2 = E_1+E_3 + slot2 ; R_3 = E_1+E_2 + slot3
            if k == 0:
                r[1] = F(1); r[2] = F(1)
            elif k == 1:
                r[0] = F(1); r[2] = F(1)
            else:
                r[0] = F(1); r[1] = F(1)
            base = 3 + k * d
            for j in range(d):
                r[base + j] = u[j]
            rays.append(tuple(r))
    return rays


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def primitive(v):
    """Scale rational vector to primitive integer tuple (canonical sign)."""
    D = 1
    for c in v:
        D = D * c.denominator // gcd(D, c.denominator)
    X = [int(c * D) for c in v]
    g = 0
    for c in X:
        g = gcd(g, abs(c))
    if g == 0:
        return tuple(X)
    X = [c // g for c in X]
    for c in X:
        if c != 0:
            if c < 0:
                X = [-t for t in X]
            break
    return tuple(X)


def brute_extreme_rays(rays, dV):
    """Extreme rays of K^v = {n : <r,n> >= 0} via section <c,n> = 1, c = sum rays.
    Brute force over dV-subsets of constraints."""
    c = tuple(sum(r[j] for r in rays) for j in range(dV))
    # constraints as (w, b) meaning <w, n> <= b:
    cons = [ (tuple(-x for x in r), F(0)) for r in rays ]  # <r,n> >= 0
    cons.append((c, F(1)))                                    # <c,n> <= 1
    cons.append((tuple(-x for x in c), F(-1)))               # <c,n> >= 1
    n_cons = len(cons)
    verts = {}
    for S in combinations(range(n_cons), dV):
        rows = [cons[i][0] for i in S]
        if rank_int(rows) < dV:
            continue
        rhs = [cons[i][1] for i in S]
        # solve M n = rhs with rational entries: use Fraction gaussian
        sol = solve_rational(rows, rhs)
        if sol is None:
            continue
        if all(dot(cons[j][0], sol) <= cons[j][1] for j in range(n_cons)):
            A = frozenset(j for j in range(n_cons) if dot(cons[j][0], sol) == cons[j][1])
            if len(A) >= dV and rank_int([cons[j][0] for j in A]) == dV:
                key = primitive(sol)
                if key in verts:
                    verts[key] = verts[key] | A
                else:
                    verts[key] = A
    return verts, c


def solve_rational(rows, rhs):
    n = len(rows)
    M = [[F(c) for c in row] + [F(b)] for row, b in zip(rows, rhs)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col] / pv
                M[r] = [a - factor * b for a, b in zip(M[r], M[col])]
    x = []
    for i in range(n):
        if M[i][i] == 0:
            return None
        x.append(M[i][n] / M[i][i])
    return tuple(x)


def primitive_keep_sign(v):
    """Normalize rational vector: clear denominators, divide by gcd of ALL
    integers including the denominator. KEEPS sign. Returns Fraction tuple."""
    D = 1
    for c in v:
        D = D * c.denominator // gcd(D, c.denominator)
    X = [int(c * D) for c in v]
    g = D
    for c in X:
        g = gcd(g, abs(c))
    if g > 1:
        X = [c // g for c in X]
        D //= g
    return tuple(F(c, D) for c in X)


def polar_vertices(U, d):
    """Vertices of Q = {y : <y,u> <= 1 for u in U} by brute force (small d)."""
    cons = [(u, F(1)) for u in U]
    verts = {}
    for S in combinations(range(len(cons)), d):
        rows = [cons[i][0] for i in S]
        if rank_int(rows) < d:
            continue
        sol = solve_rational(rows, [cons[i][1] for i in S])
        if sol is None:
            continue
        if all(dot(cons[j][0], sol) <= cons[j][1] for j in range(len(cons))):
            A = frozenset(j for j in range(len(cons)) if dot(cons[j][0], sol) == cons[j][1])
            if len(A) >= d and rank_int([cons[j][0] for j in A]) == d:
                key = primitive_keep_sign(sol)
                verts[key] = A
    return verts


def candidates_from_polar(zs, d):
    """All structure-theorem candidate normals (primitive integer)."""
    cands = set()
    zlist = sorted(zs.keys())
    for z1 in zlist:
        for z2 in zlist:
            # full-active slot 3: n = (0,0,1, z1, z2, 0)
            for slot in range(3):
                n = [F(0)] * (3 + 3 * d)
                # a-pattern: the two zero a's are the pair of the full-active slot
                # slot 0 (pair (2,3)) full-active => a_2 = a_3 = 0, a_1 = 1
                # slot 1 (pair (1,3)) full-active => a_1 = a_3 = 0, a_2 = 1
                # slot 2 (pair (1,2)) full-active => a_1 = a_2 = 0, a_3 = 1
                if slot == 0:
                    n[0] = F(1)
                    s1, s2 = 1, 2   # face-active slots 1,2 get z1,z2
                elif slot == 1:
                    n[1] = F(1)
                    s1, s2 = 0, 2
                else:
                    n[2] = F(1)
                    s1, s2 = 0, 1
                b1 = 3 + s1 * d
                b2 = 3 + s2 * d
                for j in range(d):
                    n[b1 + j] = z1[j]
                    n[b2 + j] = z2[j]
                cands.add(primitive(tuple(n)))
    return cands


def check_candidate(n, rays, dV):
    """Verify n is an extreme ray of K^v: feasible + active rank dV-1."""
    for r in rays:
        if dot(n, r) < 0:
            return False, "infeasible"
    A = [r for r in rays if dot(n, r) == 0]
    if rank_int(A) != dV - 1:
        return False, "active rank %d != %d" % (rank_int(A), dV - 1)
    return True, len(A)


def run_c_case():
    d = 2
    U = [ (F(1),F(0)), (F(-1),F(0)), (F(0),F(1)), (F(0),F(-1)) ]
    dV = 3 + 3 * d
    rays = build_rays(U, d)
    print("C case: %d rays in V=Q^%d" % (len(rays), dV))
    verts, c = brute_extreme_rays(rays, dV)
    print("  brute-force extreme rays of K^v: %d" % len(verts))
    zs = polar_vertices(U, d)
    print("  polar vertices of P (expect 4): %d" % len(zs))
    cands = candidates_from_polar(zs, d)
    print("  structure-theorem candidates: %d (expect 3*4^2 = 48)" % len(cands))
    # compare
    brute_keys = set(verts.keys())
    print("  candidates == brute extreme rays: %s" % (cands == brute_keys))
    if cands != brute_keys:
        print("  cand-only: %d, brute-only: %d" % (len(cands - brute_keys), len(brute_keys - cands)))
        for k in list(cands - brute_keys)[:3]:
            print("   cand-only example:", k)
        for k in list(brute_keys - cands)[:3]:
            print("   brute-only example:", k)
    # verify each candidate
    bad = 0
    for n in cands:
        ok, info = check_candidate(tuple(F(x) for x in n), rays, dV)
        if not ok:
            bad += 1
            print("  BAD candidate:", n, info)
    print("  bad candidates: %d" % bad)


if __name__ == "__main__":
    run_c_case()
