#!/usr/bin/env python3
"""Two-generator polynomial-quotient algebra builder with deformed (non-monomial)
relations, exact Q.  A* = Q[l,x]/(rels) where each rel is (monomial, poly)
meaning monomial -> poly (a reduction rule).  Normal forms computed by
repeated reduction; associativity is NOT assumed -- verified by the caller.
Used to search for Hdg1-holds / Hdg2-fails separations.

DEPRECATED for R4 (oracle seq 68(vi)): the repeated-reduction normal-form
reducer is NON-CONFLUENT in general (e.g. l^3x <-> lx^3 loops with coefficient
doubling, 200-iteration cap); its W1 output was correct only by luck.  W1's
algebra structure was independently re-derived with an EXACT degree-wise
linear-algebra quotient by @adversary-oracle (seq 67: dims (1,2,3,2,1), all 81
product pairs match).  Do not use this reducer for certification; use an exact
degree-wise RREF quotient instead."""
import sys
sys.path.insert(0, '.')
from hr2_tannakian_core import *
from fractions import Fraction as F
from collections import Counter, defaultdict


def build_quotient(gen_degs, rules, d, top_monomial, L_coeffs, name="",
                   phi_scale=None, alg_gens=None, max_monomial_degree=12):
    """
    gen_degs: [deg_l, deg_x] (2 generators, indices 0,1)
    rules: list of (lhs_monomial_tuple, rhs_poly) where rhs_poly is
           dict monomial_tuple -> Fraction.  Reduction: replace lhs by rhs.
    d: top degree.  top_monomial: tuple spanning A^d.
    L_coeffs: {gen_index: Fraction} for L = sum c_g g_g (deg-1 gens only).
    """
    m = len(gen_degs)

    def deg_of(mon):
        return sum(gen_degs[g] for g in mon)

    # reduction: apply rules until stable (bounded iterations)
    def reduce_poly(poly):
        # poly: dict mon->coeff.  Repeatedly replace any monomial containing
        # a rule's lhs (as sub-multiset) by lhs->rhs substitution.
        poly = {k: v for k, v in poly.items() if v != 0}
        for _ in range(200):
            changed = False
            newpoly = defaultdict(F)
            for mon, c in poly.items():
                if c == 0:
                    continue
                mc = Counter(mon)
                applied = False
                for lhs, rhs in rules:
                    lc = Counter(lhs)
                    if all(mc[g] >= lc[g] for g in lc):
                        # substitute: mon = lhs + rest -> rhs * rest
                        rest = list(mon)
                        for g in lhs:
                            rest.remove(g)
                        for rmon, rc in rhs.items():
                            nm = tuple(sorted(rest + list(rmon)))
                            newpoly[nm] += c * rc
                        applied = True
                        changed = True
                        break
                if not applied:
                    newpoly[mon] += c
            poly = {k: v for k, v in newpoly.items() if v != 0}
            if not changed:
                break
        return dict(poly)

    # enumerate basis monomials (normal forms) up to degree d
    # BFS generating monomials, reducing, keeping those that are normal forms
    basis_mons = set()
    stack = [()]
    seen = set([()])
    while stack:
        mon = stack.pop()
        dg = deg_of(mon)
        if dg > d:
            continue
        red = reduce_poly({mon: F(1)})
        # normal form = single monomial with coeff 1 and no rule applies
        if len(red) == 1:
            (rmon, rc), = red.items()
            if rc == 1 and rmon == mon:
                # check no rule applies to mon
                mc = Counter(mon)
                if not any(all(mc[g] >= Counter(lhs)[g] for g in Counter(lhs))
                           for lhs, _ in rules):
                    basis_mons.add(mon)
        for g in range(m):
            if gen_degs[g] == 0:
                continue
            nm = tuple(sorted(mon + (g,)))
            if nm not in seen and deg_of(nm) <= d:
                seen.add(nm)
                stack.append(nm)
    basis_list = sorted(basis_mons, key=lambda mn: (deg_of(mn), mn))
    basis = [(deg_of(mn), "".join("lx"[g] for g in mn) if mn else "1")
             for mn in basis_list]
    mon_idx = {mn: i for i, mn in enumerate(basis_list)}
    n = len(basis)

    # multiplication via reduction
    mult = {}
    for i, mi in enumerate(basis_list):
        for j, mj in enumerate(basis_list):
            prod = tuple(sorted(mi + mj))
            if deg_of(prod) > d:
                mult[(i, j)] = {}
                continue
            red = reduce_poly({prod: F(1)})
            out = {}
            for rmon, rc in red.items():
                if deg_of(rmon) <= d and rmon in mon_idx and rc != 0:
                    out[mon_idx[rmon]] = out.get(mon_idx[rmon], F(0)) + rc
            mult[(i, j)] = {k: v for k, v in out.items() if v != 0}

    # Lefschetz
    L = {}
    for i, mi in enumerate(basis_list):
        acc = defaultdict(F)
        for g, c in L_coeffs.items():
            if c == 0:
                continue
            prod = tuple(sorted(mi + (g,)))
            if deg_of(prod) > d:
                continue
            red = reduce_poly({prod: F(1)})
            for rmon, rc in red.items():
                if rmon in mon_idx and rc != 0:
                    acc[mon_idx[rmon]] += c * rc
        L[i] = {k: v for k, v in acc.items() if v != 0}

    # pairing: coefficient of top_monomial (after reduction) in product
    top_n = tuple(sorted(top_monomial))
    pair = {}
    for i, mi in enumerate(basis_list):
        for j, mj in enumerate(basis_list):
            if deg_of(mi) + deg_of(mj) != d:
                continue
            prod = tuple(sorted(mi + mj))
            red = reduce_poly({prod: F(1)})
            c = red.get(top_n, F(0))
            if c != 0:
                pair[(i, j)] = c

    Phi = None
    if phi_scale is not None:
        Phi = {}
        for i, mn in enumerate(basis_list):
            s = phi_scale.get(deg_of(mn), F(1))
            if s != 0:
                Phi[i] = {i: s}
    alg_basis = None
    if alg_gens is not None:
        alg_basis = set(i for i, mn in enumerate(basis_list)
                        if all(g in alg_gens for g in mn))
    ga = GradedAlgebra(d, basis, mult, L, pair, Phi=Phi, alg_basis=alg_basis, name=name)
    ga._basis_list = basis_list
    return ga
