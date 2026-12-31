#!/usr/bin/env python3
"""Monomial-quotient graded commutative algebra builder (exact Q).
A* = Q[g_1..g_m] / (relation monomials), deg(g_i) assigned, top degree d.
Basis = monomials not divisible by any relation, of degree <= d.
Cup = polynomial multiplication mod relations.  Pairing (if PD): coefficient
of the chosen top monomial.  Used to build Witness 1 and re-derive examples."""
import sys
sys.path.insert(0, '.')
from hr2_tannakian_core import *
from fractions import Fraction as F
from itertools import combinations_with_replacement


def build_monomial_algebra(gen_degs, relations, d, top_monomial, L_gen_coeffs,
                           name="", phi_scale=None, alg_gens=None):
    """
    gen_degs: list of int degrees of generators g_0..g_{m-1}
    relations: list of monomials (tuples of generator indices, sorted) that = 0
    d: top degree
    top_monomial: tuple (sorted generator indices) spanning A^d (must be unique)
    L_gen_coeffs: dict gen_index -> Fraction, L = sum c_i g_i  (must be deg 1)
    phi_scale: dict degree -> Fraction, Phi acts as scale[k] on A^k (or None)
    alg_gens: set of generator indices declared algebraic (for axiom D);
              default all.  A monomial is algebraic if all its gens are algebraic.
    Returns GradedAlgebra.
    """
    m = len(gen_degs)
    from collections import Counter
    relset = [Counter(r) for r in relations]

    def is_zero_monomial(mon):
        mc = Counter(mon)
        for rc in relset:
            # r divides mon iff for every gen, count in mon >= count in r
            if all(mc[g] >= rc[g] for g in rc):
                return True
        return False

    def deg_of(mon):
        return sum(gen_degs[g] for g in mon)

    # enumerate basis monomials by degree
    basis_mons = []  # list of (degree, monomial tuple)
    # BFS over monomials up to degree d
    from collections import defaultdict
    by_deg = defaultdict(list)
    # start with empty monomial
    stack = [()]
    seen = set([()])
    while stack:
        mon = stack.pop()
        dg = deg_of(mon)
        if dg > d:
            continue
        if is_zero_monomial(mon):
            continue
        by_deg[dg].append(mon)
        for g in range(m):
            if gen_degs[g] == 0:
                continue
            newmon = tuple(sorted(mon + (g,)))
            if newmon not in seen and deg_of(newmon) <= d:
                seen.add(newmon)
                stack.append(newmon)
    for dg in sorted(by_deg):
        for mon in sorted(by_deg[dg]):
            basis_mons.append((dg, mon))

    def mon_name(mon):
        if not mon:
            return "1"
        return "".join("g%d" % g for g in mon)

    basis = [(dg, mon_name(mon)) for dg, mon in basis_mons]
    mon_idx = {mon: i for i, (dg, mon) in enumerate(basis_mons)}
    n = len(basis)

    # multiplication
    mult = {}
    for i, (di, mi) in enumerate(basis_mons):
        for j, (dj, mj) in enumerate(basis_mons):
            prod = tuple(sorted(mi + mj))
            if deg_of(prod) > d or is_zero_monomial(prod):
                mult[(i, j)] = {}
            else:
                mult[(i, j)] = {mon_idx[prod]: F(1)}

    # Lefschetz L = sum c_g g_g  (cup)
    L = {}
    for i, (di, mi) in enumerate(basis_mons):
        acc = {}
        for g, c in L_gen_coeffs.items():
            if c == 0:
                continue
            prod = tuple(sorted(mi + (g,)))
            if deg_of(prod) <= d and not is_zero_monomial(prod):
                k = mon_idx[prod]
                acc[k] = acc.get(k, F(0)) + c
        L[i] = {k: v for k, v in acc.items() if v != 0}

    # pairing: coefficient of top_monomial in product (PD if nondegenerate)
    top_idx = mon_idx.get(tuple(sorted(top_monomial)))
    pair = {}
    if top_idx is not None:
        for i, (di, mi) in enumerate(basis_mons):
            for j, (dj, mj) in enumerate(basis_mons):
                if di + dj == d:
                    prod = tuple(sorted(mi + mj))
                    if prod == tuple(sorted(top_monomial)):
                        pair[(i, j)] = F(1)
                    # else 0
    # Phi
    Phi = None
    if phi_scale is not None:
        Phi = {}
        for i, (di, mi) in enumerate(basis_mons):
            s = phi_scale.get(di, F(1))
            if s != 0:
                Phi[i] = {i: s}
    # algebraic subset
    if alg_gens is None:
        alg_basis = None
    else:
        alg_basis = set()
        for i, (di, mi) in enumerate(basis_mons):
            if all(g in alg_gens for g in mi):
                alg_basis.add(i)
    ga = GradedAlgebra(d, basis, mult, L, pair, Phi=Phi, alg_basis=alg_basis, name=name)
    ga._mon_idx = mon_idx
    ga._basis_mons = basis_mons
    return ga
