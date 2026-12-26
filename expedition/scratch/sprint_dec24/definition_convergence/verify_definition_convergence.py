#!/usr/bin/env python3
"""LPI-359 exact verifier: [REDACTED_SECRET:private_org_ref] x (phi / 2I -> A5 / sqrt5 uniformizer,
quotient arrow of time, CoreBridge sign-flip test).

Pure stdlib (int, Fraction, json, hashlib, itertools). No floats. No bare asserts:
every check goes through check(), failures are collected and the exit code is 1.
Run in isolated mode, e.g.  python3 -I -B verify_definition_convergence.py
stdout is deterministic (sorted JSON, no sets of str, no timestamps).
"""
import hashlib
import json
import sys
from fractions import Fraction
from itertools import permutations, product

FAILS = []
COUNT = [0]


def check(name, cond):
    COUNT[0] += 1
    if not cond:
        FAILS.append(name)
    return bool(cond)


# ---------------------------------------------------------------------------
# Z[phi] arithmetic: (a, b) stands for a + b*phi with phi^2 = phi + 1.
# ---------------------------------------------------------------------------
ZERO = (0, 0)
ONE = (1, 0)
PHI = (0, 1)
VARPI = (-1, 2)  # 2*phi - 1 = sqrt5


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zneg(x):
    return (-x[0], -x[1])


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def znorm(x):
    a, b = x
    return a * a + a * b - b * b


def zhalf(x):
    if x[0] % 2 or x[1] % 2:
        raise ValueError("odd Z[phi] coordinate in halving")
    return (x[0] // 2, x[1] // 2)


def in_varpi_ideal(x):
    """x in varpi*Z[phi] by explicit division: varpi^-1 = varpi/5."""
    num = zmul(x, VARPI)
    return num[0] % 5 == 0 and num[1] % 5 == 0


def residue5(x):
    """Ring map Z[phi] -> F_5, phi |-> 3 (the double root of x^2 - x - 1 mod 5)."""
    return (x[0] + 3 * x[1]) % 5


def section_t1_arith():
    out = {}
    # phi is a unit
    check("phi^2 = phi + 1", zmul(PHI, PHI) == zadd(PHI, ONE))
    check("phi*(phi-1) = 1", zmul(PHI, zsub(PHI, ONE)) == ONE)
    check("N(phi) = -1", znorm(PHI) == -1)
    # phi*Z[phi] contains 1, so it is the whole ring
    box = range(-12, 13)
    whole = all(zmul(PHI, zmul(zsub(PHI, ONE), (a, b))) == (a, b) for a in box for b in box)
    check("phi*Z[phi] = Z[phi] on box", whole)
    # norm multiplicativity on a box
    nm = all(znorm(zmul((a, b), (c, d))) == znorm((a, b)) * znorm((c, d))
             for a in range(-4, 5) for b in range(-4, 5) for c in range(-4, 5) for d in range(-4, 5))
    check("N multiplicative on box", nm)
    # varpi
    check("varpi = 2phi - 1", VARPI == zsub(zadd(PHI, PHI), ONE))
    check("varpi^2 = 5", zmul(VARPI, VARPI) == (5, 0))
    check("N(varpi) = -5", znorm(VARPI) == -5)
    # ideal (varpi) = {a + b phi : a + 3b = 0 mod 5} = kernel of residue map
    ideal_ok = all(in_varpi_ideal((a, b)) == (residue5((a, b)) == 0) for a in box for b in box)
    check("(varpi) = ker(residue5) on box", ideal_ok)
    hom_ok = all(residue5(zmul((a, b), (c, d))) == (residue5((a, b)) * residue5((c, d))) % 5
                 and residue5(zadd((a, b), (c, d))) == (residue5((a, b)) + residue5((c, d))) % 5
                 for a in range(-6, 7) for b in range(-6, 7) for c in range(-6, 7) for d in range(-6, 7))
    check("residue5 is a ring hom on box", hom_ok)
    surj = sorted({residue5((a, 0)) for a in range(5)}) == [0, 1, 2, 3, 4]
    check("residue5 onto F_5 (index 5)", surj)
    check("1 not in (varpi)", not in_varpi_ideal(ONE))
    check("phi not in (varpi): v_varpi(phi) = 0", not in_varpi_ideal(PHI))
    # prime: F_5 has no zero divisors
    f5_domain = all((x * y) % 5 != 0 for x in range(1, 5) for y in range(1, 5))
    check("F_5 has no zero divisors => (varpi) prime", f5_domain)
    # v_varpi(5) = 2: 5 = varpi^2, 5 not in varpi^3 Z[phi]
    v3 = zmul(VARPI, zmul(VARPI, VARPI))
    check("varpi^3 = 5*varpi", v3 == (-5, 10))
    # 5 = varpi^3 * y would need y = 1/varpi: solve exactly over Q
    # varpi^3*(c + d phi) = (-5c + 10d) + (10c + 5d) phi
    det = (-5) * 5 - 10 * 10
    c = Fraction(5 * 5 - 10 * 0, det)
    d = Fraction(-5 * 0 - 10 * 5, det)
    check("5 = varpi^3*y forces non-integral y", (c.denominator, d.denominator) != (1, 1))
    # ramification: x^2 - x - 1 = (x - 3)^2 mod 5; inert at 2; split at 11
    check("x^2-x-1 = (x-3)^2 mod 5", ((-6) % 5, 9 % 5) == ((-1) % 5, (-1) % 5))
    roots = {p: sorted(r for r in range(p) if (r * r - r - 1) % p == 0) for p in (2, 3, 5, 11, 19)}
    check("root pattern of x^2-x-1", roots == {2: [], 3: [], 5: [3], 11: [4, 8], 19: [5, 15]})
    out["phi"] = {"phi_times_phi_minus_1": list(zmul(PHI, zsub(PHI, ONE))), "norm": znorm(PHI),
                  "unit": True, "strict_ideal": False}
    out["varpi"] = {"coords_a_b": list(VARPI), "square": list(zmul(VARPI, VARPI)),
                    "norm": znorm(VARPI), "ideal": "{a+b*phi : a+3b = 0 mod 5}",
                    "residue_field": "F_5", "v_varpi_5": 2, "v_varpi_phi": 0}
    out["roots_x2_x_1_mod_p"] = {str(k): v for k, v in sorted(roots.items())}
    return out


# ---------------------------------------------------------------------------
# Icosians (doubled coordinates: quaternion q = v/2, v in Z[phi]^4)
# ---------------------------------------------------------------------------
def qmul(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    M, A, S = zmul, zadd, zsub
    r0 = S(S(S(M(a1, a2), M(b1, b2)), M(c1, c2)), M(d1, d2))
    r1 = S(A(A(M(a1, b2), M(b1, a2)), M(c1, d2)), M(d1, c2))
    r2 = A(A(S(M(a1, c2), M(b1, d2)), M(c1, a2)), M(d1, b2))
    r3 = A(S(A(M(a1, d2), M(b1, c2)), M(c1, b2)), M(d1, a2))
    return tuple(zhalf(r) for r in (r0, r1, r2, r3))


def qconj(p):
    return (p[0], zneg(p[1]), zneg(p[2]), zneg(p[3]))


def qneg(p):
    return tuple(zneg(x) for x in p)


def qnorm_doubled(p):
    s = ZERO
    for x in p:
        s = zadd(s, zmul(x, x))
    return s


QONE = ((2, 0), ZERO, ZERO, ZERO)


def parity(p):
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv += 1
    return inv % 2


def build_2I():
    els = set()
    for k in range(4):
        for s in (2, -2):
            v = [ZERO] * 4
            v[k] = (s, 0)
            els.add(tuple(v))
    for signs in product((1, -1), repeat=4):
        els.add(tuple((s, 0) for s in signs))
    vals0 = [ZERO, ONE, (-1, 1), (0, 1)]  # 0, 1, 1/phi, phi (doubled coords)
    for p in permutations(range(4)):
        if parity(p):
            continue
        for s1, s2, s3 in product((1, -1), repeat=3):
            vals = [ZERO, (s1 * vals0[1][0], s1 * vals0[1][1]),
                    (s2 * vals0[2][0], s2 * vals0[2][1]), (s3 * vals0[3][0], s3 * vals0[3][1])]
            v = [None] * 4
            for i in range(4):
                v[p[i]] = vals[i]
            els.add(tuple(v))
    return sorted(els)


class Group:
    def __init__(self, els):
        self.els = els
        self.idx = {g: i for i, g in enumerate(els)}
        n = len(els)
        self.n = n
        self.table = [[self.idx[qmul(els[i], els[j])] for j in range(n)] for i in range(n)]
        self.e = self.idx[QONE]
        self.inv = [self.idx[qconj(g)] for g in els]

    def mul(self, i, j):
        return self.table[i][j]

    def order(self, i):
        k, x = 1, i
        while x != self.e:
            x = self.mul(x, i)
            k += 1
        return k

    def comm(self, i, j):
        return self.mul(self.mul(i, j), self.mul(self.inv[i], self.inv[j]))

    def closure(self, gens):
        S = {self.e}
        frontier = list(S)
        gens = list(gens)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.mul(x, g)
                    if y not in S:
                        S.add(y)
                        new.append(y)
            frontier = new
        return S

    def derived(self, sub):
        sub = sorted(sub)
        comms = {self.comm(i, j) for i in sub for j in sub}
        return self.closure(comms)

    def is_subgroup(self, sub):
        return self.e in sub and all(self.mul(i, j) in sub for i in sub for j in sub)


def hnf_rows(rows, m):
    A = [list(r) for r in rows if any(r)]
    r = 0
    for col in range(m):
        while True:
            piv = [i for i in range(r, len(A)) if A[i][col] != 0]
            if not piv:
                break
            i0 = min(piv, key=lambda i: abs(A[i][col]))
            A[r], A[i0] = A[i0], A[r]
            clean = True
            for i in range(r + 1, len(A)):
                if A[i][col] != 0:
                    q = A[i][col] // A[r][col]
                    A[i] = [x - q * y for x, y in zip(A[i], A[r])]
                    if A[i][col] != 0:
                        clean = False
            if clean:
                break
        if r < len(A) and A[r][col] != 0:
            if A[r][col] < 0:
                A[r] = [-x for x in A[r]]
            r += 1
        A = A[:r] + [row for row in A[r:] if any(row)]
        if r == len(A):
            break
    return A[:r]


def coords_in_basis(B, v):
    v = list(v)
    out = []
    for row in B:
        p = next(k for k, x in enumerate(row) if x != 0)
        if v[p] % row[p] != 0:
            raise ValueError("non-integral coordinate")
        c = v[p] // row[p]
        out.append(c)
        v = [x - c * y for x, y in zip(v, row)]
    if any(v):
        raise ValueError("vector outside lattice")
    return out


def f2_rank(masks):
    basis = []
    for m in masks:
        x = m
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return len(basis)


def gluing_invariants(G, sub, use_phi):
    """Lift of CyclotomicGluing's F_2 invariant to sub <= G (contains -1).

    ring rank: F_2-rank of integral ring coordinates (Z-span, or Z[phi]-span if use_phi)
    reduced mod 2 on the quotient sub/{+-1}; coset rank: F_2-rank of the span of the
    indicators of left cosets of order-3 subgroups of sub/{+-1}."""
    neg1 = G.idx[qneg(QONE)]
    sub = sorted(sub)
    rep = {}
    for i in sub:
        j = G.mul(i, neg1)
        rep[i] = min(i, j)
    Q = sorted(set(rep.values()))
    qpos = {x: k for k, x in enumerate(Q)}

    def qm(x, y):
        return rep[G.mul(x, y)]

    e = rep[G.e]
    # order-3 subgroups of the quotient
    subs3 = set()
    for x in Q:
        if x != e and qm(qm(x, x), x) == e:
            subs3.add(frozenset((e, x, qm(x, x))))
    cosets = set()
    for C in subs3:
        for g in Q:
            cosets.add(frozenset(qm(g, c) for c in C))
    masks = sorted(sum(1 << qpos[x] for x in cs) for cs in cosets)
    coset_rank = f2_rank(masks)
    # ring Z-basis
    def flat(g):
        if use_phi:
            return [c for z in g for c in z]
        return [z[0] for z in g]
    gens = [flat(G.els[i]) for i in sub]
    if use_phi:
        gens += [flat(tuple(zmul(PHI, z) for z in G.els[i])) for i in sub]
    m = 8 if use_phi else 4
    B = hnf_rows(gens, m)
    coords = {x: coords_in_basis(B, flat(G.els[x])) for x in Q}
    neg_ok = all([c % 2 for c in coords_in_basis(B, flat(G.els[G.mul(x, neg1)]))] ==
                 [c % 2 for c in coords[x]] for x in Q)
    rows = []
    for k in range(len(B)):
        rows.append(sum((coords[x][k] % 2) << qpos[x] for x in Q))
    ring_rank = f2_rank(rows)
    orth = all(bin(r & c).count("1") % 2 == 0 for r in rows for c in masks)
    # naive doubled coordinates mod 2 (CyclotomicGluing's collapsing index-2 control)
    naive = []
    for k in range(m):
        naive.append(sum((flat(G.els[x])[k] % 2) << qpos[x] for x in Q))
    return {"quotient_order": len(Q), "order3_subgroups": len(subs3), "order3_cosets": len(masks),
            "coset_rank": coset_rank, "coset_corank": len(Q) - coset_rank,
            "ring_Z_rank": len(B), "ring_rank_mod2": ring_rank, "naive_doubled_rank_mod2": f2_rank(naive),
            "rows_orthogonal_to_all_cosets": orth, "descends_mod_sign": neg_ok}


def section_t1_groups():
    out = {}
    els = build_2I()
    check("|2I| = 120", len(els) == 120)
    check("all icosians have norm 1", all(qnorm_doubled(g) == (4, 0) for g in els))
    G = Group(els)  # raises KeyError if not closed
    check("2I closed under multiplication (120x120 table)", len(G.table) == 120)
    check("inverse = conjugate", all(G.mul(i, G.inv[i]) == G.e for i in range(120)))
    orders = {}
    for i in range(120):
        o = G.order(i)
        orders[o] = orders.get(o, 0) + 1
    check("2I order statistics", orders == {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24})
    classes = set()
    for i in range(120):
        classes.add(frozenset(G.mul(G.mul(h, i), G.inv[h]) for h in range(120)))
    csizes = sorted(len(c) for c in classes)
    check("2I has 9 classes 1,1,12,12,12,12,20,20,30", csizes == [1, 1, 12, 12, 12, 12, 20, 20, 30])
    center = [i for i in range(120) if all(G.mul(i, h) == G.mul(h, i) for h in range(120))]
    neg1 = G.idx[qneg(QONE)]
    check("Z(2I) = {+-1}", sorted(center) == sorted([G.e, neg1]))
    invols = [i for i in range(120) if i != G.e and G.mul(i, i) == G.e]
    check("unique involution of 2I is -1", invols == [neg1])
    D = G.derived(range(120))
    check("[2I,2I] = 2I (perfect)", len(D) == 120)
    # explicit commutator certificates: every element is a single commutator?
    single = {}
    for i in range(120):
        for j in range(120):
            single.setdefault(G.comm(i, j), (i, j))
    every_comm = len(single) == 120
    check("every element of 2I is a commutator", every_comm)
    # 2T = rational icosians = Hurwitz units
    T = {i for i, g in enumerate(els) if all(z[1] == 0 for z in g)}
    check("|2T| = 24 (Hurwitz units)", len(T) == 24)
    check("2T is a subgroup of 2I", G.is_subgroup(T))
    check("index [2I:2T] = 5", 120 // len(T) == 5 and 120 % len(T) == 0)
    conj_subs = set()
    for g in range(120):
        conj_subs.add(frozenset(G.mul(G.mul(g, h), G.inv[g]) for h in T))
    conj_list = sorted(sorted(s) for s in conj_subs)
    check("2T has 5 conjugates in 2I", len(conj_list) == 5)
    pos = {tuple(s): k for k, s in enumerate(conj_list)}
    perms = []
    for g in range(120):
        p = tuple(pos[tuple(sorted(G.mul(G.mul(g, h), G.inv[g]) for h in s))] for s in conj_list)
        perms.append(p)
    hom = all(perms[G.mul(a, b)] == tuple(perms[a][perms[b][k]] for k in range(5))
              for a in range(120) for b in range(120))
    check("conjugation action 2I -> S5 is a homomorphism", hom)
    image = sorted(set(perms))
    check("image has order 60", len(image) == 60)
    check("image consists of even permutations (= A5)", all(parity(p) == 0 for p in image))
    kernel = sorted(g for g in range(120) if perms[g] == (0, 1, 2, 3, 4))
    check("kernel of 2I -> A5 is {+-1}", kernel == sorted([G.e, neg1]))
    # 2T derived series and abelianization
    T1 = G.derived(T)
    T2 = G.derived(T1)
    T3 = G.derived(T2)
    Q8 = {i for i in T if sum(1 for z in els[i] if z != ZERO) == 1}
    check("[2T,2T] = Q8", T1 == Q8 and len(T1) == 8)
    check("[Q8,Q8] = {+-1}", T2 == {G.e, neg1})
    check("[{+-1},{+-1}] = 1", T3 == {G.e})
    check("2T/[2T,2T] has order 3", len(T) // len(T1) == 3)
    out["2I"] = {"order": 120, "order_stats": {str(k): v for k, v in sorted(orders.items())},
                 "class_sizes": csizes, "center": 2, "involutions": 1, "perfect": len(D) == 120,
                 "every_element_a_commutator": every_comm}
    out["2T_in_2I"] = {"order": 24, "index": 5, "conjugates": 5, "action_image_order": len(image),
                       "action_image_even": True, "kernel_order": len(kernel)}
    out["derived_series"] = {"2T": [24, len(T1), len(T2), len(T3)], "2I": [120, len(D)]}
    out["abelianization_order"] = {"2T": len(T) // len(T1), "2I": 120 // len(D)}
    out["nonsplit_central_extension"] = {
        "reason": "-1 is the only involution of 2I and A5 has 15 involutions, so no subgroup "
                  "of 2I maps isomorphically onto A5",
        "consequence": "Z/2 is a quotient of H_2(A5,Z); equality H_2(A5,Z) = Z/2 is Schur (cited, N0)"}
    # CyclotomicGluing invariant: 2T (reproduce 4 == 4) and 2I lift
    inv2T = gluing_invariants(G, T, use_phi=False)
    inv2I = gluing_invariants(G, range(120), use_phi=True)
    check("2T reproduces CyclotomicGluing: 16 cosets, rank 8, corank 4",
          (inv2T["order3_cosets"], inv2T["coset_rank"], inv2T["coset_corank"]) == (16, 8, 4))
    check("2T Hurwitz ring rank mod 2 = 4", inv2T["ring_rank_mod2"] == 4)
    check("2T naive doubled coordinates collapse to rank 1", inv2T["naive_doubled_rank_mod2"] == 1)
    check("2T 4 == 4", inv2T["ring_rank_mod2"] == inv2T["coset_corank"])
    check("2T rows orthogonal to cosets", inv2T["rows_orthogonal_to_all_cosets"])
    check("2I icosian ring rows orthogonal to all order-3 cosets", inv2I["rows_orthogonal_to_all_cosets"])
    check("2I icosian coordinates descend to A5", inv2I["descends_mod_sign"])
    check("2I icosian ring has Z-rank 8", inv2I["ring_Z_rank"] == 8)
    check("2I order-3 coset rank 52 and spinor rank = corank = 8",
          (inv2I["order3_subgroups"], inv2I["order3_cosets"], inv2I["coset_rank"],
           inv2I["ring_rank_mod2"], inv2I["coset_corank"], inv2I["naive_doubled_rank_mod2"])
          == (10, 200, 52, 8, 8, 4))
    out["gluing_2T"] = inv2T
    out["gluing_2I"] = inv2I
    out["gluing_lift_equality_holds"] = inv2I["ring_rank_mod2"] == inv2I["coset_corank"]
    return out


# ---------------------------------------------------------------------------
# T2: quotient arrow of time
# ---------------------------------------------------------------------------
def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_eval(p, x):
    s = 0
    for c in reversed(p):
        s = s * x + c
    return s


def ker_count(m, mod):
    a, b, c, d = m
    return sum(1 for x in range(mod) for y in range(mod)
               if (a * x + b * y) % mod == 0 and (c * x + d * y) % mod == 0)


def v5(n):
    n = abs(n)
    if n == 0:
        return None
    k = 0
    while n % 5 == 0:
        n //= 5
        k += 1
    return k


def tripod_add(x, y):
    """Witnesses.Tripod.coneAdd: x = None (apex) or (branch, r>0)."""
    if x is None:
        return y
    if y is None:
        return x
    (b1, r1), (b2, r2) = x, y
    if b1 == b2:
        return (b1, r1 + r2)
    if r2 < r1:
        return (b1, r1 - r2)
    if r1 < r2:
        return (b2, r2 - r1)
    return None


def minimax_err(a, b):
    """min over rational e of max(|e-a|, |e-b|), attained at the midpoint."""
    e = Fraction(a + b, 2)
    return max(abs(e - a), abs(e - b))


def section_t2():
    out = {}
    # no periodic orbit under monotone descent: exhaustive on 3 states, values 0..2
    cases = 0
    ok = True
    for F in product(range(3), repeat=3):
        for k in range(1, 5):
            for walk in product(range(3), repeat=k):
                xs = list(walk) + [walk[0]]
                steps = [(F[xs[i + 1]], F[xs[i]]) for i in range(k)]
                if all(a <= b for a, b in steps):
                    cases += 1
                    if not all(a == b for a, b in steps):
                        ok = False
    check("monotone closed walks are level (exhaustive)", ok)
    out["no_periodic_orbit"] = {"closed_monotone_walks_tested": cases, "all_level": ok}
    # equivariant coarse-graining of a bijection is reversible on the image
    X = range(4)
    eq_cases = 0
    eq_ok = True
    noneq_multi = 0
    for g in permutations(X):
        for P in product(range(3), repeat=4):
            fwd = all(P[g[x]] == P[g[y]] for x in X for y in X if P[x] == P[y])
            if fwd:
                eq_cases += 1
                G = {}
                for x in X:
                    G[P[x]] = P[g[x]]
                img = sorted(set(P))
                if sorted(G[y] for y in img) != img:
                    eq_ok = False
            else:
                noneq_multi += 1
    check("equivariant quotient of a bijection is a bijection of the image", eq_ok)
    out["equivariant_quotient"] = {"pairs_tested": eq_cases, "all_bijective_on_image": eq_ok,
                                   "non_equivariant_pairs_multivalued": noneq_multi}
    # CoreBridge fiber
    A = (5, 0, 0, 5)
    B = (3, -4, 4, 3)

    def gram(m):
        a, b, c, d = m
        return (a * a + c * c, a * b + c * d, b * b + d * d)

    def det(m):
        return m[0] * m[3] - m[1] * m[2]

    check("Gram(5I) = Gram(Rot34) = 25 I", gram(A) == gram(B) == (25, 0, 25))
    check("det(5I) = det(Rot34) = 25", det(A) == det(B) == 25)
    R = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    RtR = [[sum(R[k][i] * R[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    check("R = Rot34/5 is orthogonal (reversible micro-symmetry)", RtR == [[1, 0], [0, 1]])
    fiveR = tuple(int(5 * R[i][j]) for i in range(2) for j in range(2))
    check("Rot34 = (5I) * R", fiveR == B)
    k5 = (ker_count(A, 5), ker_count(B, 5))
    k25 = (ker_count(A, 25), ker_count(B, 25))
    check("mod-5 kernels 25 vs 5", k5 == (25, 5))
    check("mod-25 kernels 25 vs 25", k25 == (25, 25))
    idx1 = (v5(k5[0]), v5(k5[1]))
    idx2 = (v5(k25[0]), v5(k25[1]))
    check("depth-1 indices 2 vs 1 (CoreBridge)", idx1 == (2, 1))
    check("depth-2 indices 2 vs 2 (CoreBridge saturation)", idx2 == (2, 2))
    # R has infinite order: (3+4i)/5 is not a root of unity; check R^k != I for k <= 60
    P = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    periodic = False
    for _ in range(60):
        P = [[sum(P[i][k] * R[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        if P == [[1, 0], [0, 1]]:
            periodic = True
    check("micro-symmetry R has no period <= 60", not periodic)
    floor_core = minimax_err(25, 5)
    check("minimax floor for kernel count from (Gram, det) = 10", floor_core == 10)
    int_best = min(max(abs(e - 25), abs(e - 5)) for e in range(-50, 80))
    check("integer estimators cannot beat 10", int_best == 10)
    out["corebridge_fiber"] = {"gram": list(gram(A)), "det": det(A), "kernel_mod5": list(k5),
                               "kernel_mod25": list(k25), "index_depth1": list(idx1),
                               "index_depth2": list(idx2), "minimax_floor_kernel": str(floor_core),
                               "minimax_floor_index_depth1": str(minimax_err(2, 1))}
    # Barrier fiber
    f = [6, -5, 1]      # (x-2)(x-3)
    g = [-3, 7, -2]     # (1-2x)(x-3)
    af = poly_mul(f, list(reversed(f)))
    ag = poly_mul(g, list(reversed(g)))
    check("f = (x-2)(x-3)", poly_mul([-2, 1], [-3, 1]) == f)
    check("g = (1-2x)(x-3)", poly_mul([1, -2], [-3, 1]) == g)
    check("autocorr(f) = autocorr(g) = [6,-35,62,-35,6]", af == ag == [6, -35, 62, -35, 6])
    check("f(2) = 0, g(2) = 3", (poly_eval(f, 2), poly_eval(g, 2)) == (0, 3))
    check("Barrier minimax floor 3/2", minimax_err(0, 3) == Fraction(3, 2))
    out["barrier_fiber"] = {"autocorr": af, "f2": poly_eval(f, 2), "g2": poly_eval(g, 2),
                            "minimax_floor": str(minimax_err(0, 3))}
    # Tripod
    e0, e1, e2 = (0, Fraction(1)), (1, Fraction(1)), (2, Fraction(1))
    check("e0 + e1 = e0 + e2 = apex", tripod_add(e0, e1) == tripod_add(e0, e2) is None)
    check("e1 != e2", e1 != e2)
    lhs = tripod_add(tripod_add(e0, e1), e2)
    rhs = tripod_add(e0, tripod_add(e1, e2))
    check("tripod non-associative (branch 2 vs branch 0)", lhs == e2 and rhs == e0)
    states = [None, e0, e1, e2]
    imgs = [tripod_add(e0, s) for s in states]
    distinct = len({repr(x) for x in imgs})
    check("macro update c -> e0 + c is not injective (4 states -> 3)", distinct == 3)
    out["tripod"] = {"e0_plus_e1": "apex", "e0_plus_e2": "apex", "update_image_size": distinct,
                     "domain_size": 4}
    # truncated index is monotone in depth (truncatedIndex_mono) for both CoreBridge operators
    seqA = [min(1, n) + min(1, n) for n in range(5)]
    seqB = [min(0, n) + min(2, n) for n in range(5)]
    check("depth sequences monotone", all(s[i] <= s[i + 1] for s in (seqA, seqB) for i in range(4)))
    out["depth_index_sequences"] = {"5I": seqA, "Rot34": seqB}
    return out


# ---------------------------------------------------------------------------
# T3: CoreBridge non-diagonal sign-flip test
# ---------------------------------------------------------------------------
def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def smith5(m):
    a, b, c, d = m
    g = gcd(gcd(a, b), gcd(c, d))
    D = abs(a * d - b * c)
    return (v5(g), v5(D) - v5(g))


def apply(m, v):
    return (m[0] * v[0] + m[1] * v[1], m[2] * v[0] + m[3] * v[1])


def subgroup_gen(vs, mod):
    S = {(0, 0)}
    for v in vs:
        new = set()
        for s in S:
            for k in range(mod):
                new.add(((s[0] + k * v[0]) % mod, (s[1] + k * v[1]) % mod))
        S = new
    return S


def line_index_bruteforce(t, v, n):
    """I(t, S, n) for the line S = Q v (v primitive), computed as
    log5 |lat(tS,n) / (t lat(S,n) + 5^n o^2)| inside (Z/5^n)^2."""
    mod = 5 ** n
    tv = apply(t, v)
    cont = gcd(tv[0], tv[1])
    u = (tv[0] // cont, tv[1] // cont)
    big = len(subgroup_gen([u], mod))
    small = len(subgroup_gen([tv], mod))
    q = big // small
    return v5(q), v5(cont)


def full_index(t, n):
    return v5(ker_count(t, 5 ** n))


# rational lattices in Q^2: (D, [[a, b], [0, d]]) with columns (a,0), (b,d), lattice = (1/D) span
def hnf2(cols):
    cols = [list(c) for c in cols if c[0] or c[1]]
    # make second coordinates gcd into one column
    while sum(1 for c in cols if c[1] != 0) > 1:
        nz = [c for c in cols if c[1] != 0]
        p = min(nz, key=lambda c: abs(c[1]))
        for c in cols:
            if c is not p and c[1] != 0:
                q = c[1] // p[1]
                c[0] -= q * p[0]
                c[1] -= q * p[1]
        cols = [c for c in cols if c[0] or c[1]]
    piv = [c for c in cols if c[1] != 0]
    rest = [c for c in cols if c[1] == 0]
    if len(piv) != 1 or not rest:
        raise ValueError("not full rank")
    p = piv[0]
    if p[1] < 0:
        p = [-p[0], -p[1]]
    a = 0
    for c in rest:
        a = gcd(a, c[0])
    b = p[0] % a
    return (a, b, p[1])


def lat_make(cols_frac):
    D = 1
    for c in cols_frac:
        for x in c:
            D = D * Fraction(x).denominator // gcd(D, Fraction(x).denominator)
    ints = [[int(Fraction(x) * D) for x in c] for c in cols_frac]
    a, b, d = hnf2(ints)
    return (Fraction(a, D), Fraction(b, D), Fraction(d, D))


def lat_cols(L):
    a, b, d = L
    return [[a, Fraction(0)], [b, d]]


def lat_sum(L1, L2):
    return lat_make(lat_cols(L1) + lat_cols(L2))


def lat_dual(L):
    a, b, d = L
    # basis matrix M = [[a, b], [0, d]] (columns); dual basis = columns of M^{-T}
    inv = [[1 / a, -b / (a * d)], [Fraction(0), 1 / d]]
    # M^{-T} columns = rows of M^{-1}
    return lat_make([[inv[0][0], inv[0][1]], [inv[1][0], inv[1][1]]])


def lat_inter(L1, L2):
    return lat_dual(lat_sum(lat_dual(L1), lat_dual(L2)))


def lat_apply(t, L):
    cols = lat_cols(L)
    return lat_make([[t[0] * c[0] + t[1] * c[1], t[2] * c[0] + t[3] * c[1]] for c in cols])


def lat_apply_inv(t, L):
    a, b, c, d = t
    det = a * d - b * c
    ti = (Fraction(d, det), Fraction(-b, det), Fraction(-c, det), Fraction(a, det))
    cols = lat_cols(L)
    return lat_make([[ti[0] * x[0] + ti[1] * x[1], ti[2] * x[0] + ti[3] * x[1]] for x in cols])


def lat_val(L):
    a, b, d = L
    det = a * d
    return -(v5(det.numerator) - v5(det.denominator))


def lat_scale(L, s):
    a, b, d = L
    return lat_make([[a * s, Fraction(0)], [b * s, d * s]])


O2 = (Fraction(1), Fraction(0), Fraction(1))


def ray(v, n):
    """lat(S, n) = (S cap Z^2) + 5^n Z^2 for S = Q v (v primitive); v = None: S = W; v = 0: S = 0."""
    if v is None:
        return O2
    if v == (0, 0):
        return lat_scale(O2, Fraction(5 ** n))
    return lat_make([[Fraction(v[0]), Fraction(v[1])], [Fraction(5 ** n), Fraction(0)],
                     [Fraction(0), Fraction(5 ** n)]])


def trunc_index(t, v, n):
    """Layer-3 truncatedIndex: val(lat(tS,n)) - val(t lat(S,n) + B_n)."""
    if v is None or v == (0, 0):
        img = v
    else:
        tv = apply(t, v)
        c = gcd(tv[0], tv[1])
        img = (tv[0] // c, tv[1] // c)
    Bn = lat_scale(O2, Fraction(5 ** n))
    return lat_val(ray(img, n)) - lat_val(lat_sum(lat_apply(t, ray(v, n)), Bn))


def primitive_lines(H):
    out = set()
    for x in range(-H, H + 1):
        for y in range(0, H + 1):
            if gcd(x, y) != 1:
                continue
            if y == 0 and x != 1:
                continue
            out.add((x, y))
    return sorted(out)


def section_t3():
    out = {}
    mats = {
        "5I": (5, 0, 0, 5),
        "Rot34": (3, -4, 4, 3),
        "Rot34T": (3, 4, -4, 3),
        "varpi_mult": (-1, 2, 2, 1),   # x -> varpi*x on Z[phi] in basis (1, phi)
        "phi_mult": (0, 1, 1, 1),      # x -> phi*x, a unit
        "Rot34_varpi": None,
        "varpi_Rot34": None,
    }

    def mm(p, q):
        return (p[0] * q[0] + p[1] * q[2], p[0] * q[1] + p[1] * q[3],
                p[2] * q[0] + p[3] * q[2], p[2] * q[1] + p[3] * q[3])

    mats["Rot34_varpi"] = mm(mats["Rot34"], mats["varpi_mult"])
    mats["varpi_Rot34"] = mm(mats["varpi_mult"], mats["Rot34"])
    check("Rot34 and varpi_mult do not commute", mats["Rot34_varpi"] != mats["varpi_Rot34"])
    check("varpi_mult = multiplication by varpi", apply(mats["varpi_mult"], (1, 0)) == (-1, 2)
          and apply(mats["varpi_mult"], (0, 1)) == (2, 1))
    check("phi_mult squared = phi_mult + I",
          mm(mats["phi_mult"], mats["phi_mult"]) == (1, 1, 1, 2))
    names = sorted(mats)
    smith = {k: smith5(mats[k]) for k in names}
    check("Smith exponents", smith == {"5I": (1, 1), "Rot34": (0, 2), "Rot34T": (0, 2),
                                      "Rot34_varpi": (0, 3), "phi_mult": (0, 0),
                                      "varpi_Rot34": (1, 2), "varpi_mult": (0, 1)})
    check("non-commuting products: same v5(det) = 3, different Smith forms (0,3) vs (1,2)",
          sum(smith["Rot34_varpi"]) == sum(smith["varpi_Rot34"]) == 3
          and smith["Rot34_varpi"] != smith["varpi_Rot34"])
    # brute-force full-space truncated index = |ker t mod 5^n| vs Smith formula
    full_ok = True
    for k in names:
        e1, e2 = smith[k]
        for n in (1, 2, 3):
            if full_index(mats[k], n) != min(e1, n) + min(e2, n):
                full_ok = False
    check("I(t,W,n) = sum min(e_i,n), brute force n<=3", full_ok)
    # HNF box: 93 lattices with diagonal entries dividing 25. Containment
    # of (0,25) also requires a | b*(25/d). Keep the larger stress test.
    lats = []
    for a in (1, 5, 25):
        for d in (1, 5, 25):
            for b in range(a):
                lats.append((Fraction(a), Fraction(b), Fraction(d)))
    check("93 distinct lattices in HNF box", len(set(lats)) == len(lats) == 93)
    ball = lat_scale(O2, Fraction(25))
    interval = [L for L in lats if lat_sum(L, ball) == L]
    check("45 lattices between 25Z^2 and Z^2", len(interval) == 45 and
          interval == [L for L in lats if (25 * L[1]) % (L[0] * L[2]) == 0])
    mod_cases = 0
    mod_ok = True
    for k in ("Rot34", "varpi_mult", "Rot34_varpi"):
        t = mats[k]
        for A in lats:
            tA = lat_apply(t, A)
            for B in lats:
                V = lat_sum(tA, B)
                Z = lat_inter(A, lat_apply_inv(t, B))
                mod_cases += 1
                if lat_val(V) + lat_val(Z) != lat_val(A) + lat_val(B):
                    mod_ok = False
    check("val(tA+B) + val(A cap t^-1 B) = val A + val B (non-diagonal, 3 x 93^2)", mod_ok)
    # IsRay for line rays
    lines = primitive_lines(30)
    sample = [v for v in lines if abs(v[0]) <= 8 and v[1] <= 8] + [(-7, 1), (18, 1), (43, 1)]
    ray_ok = True
    ray_cases = 0
    for v in sample:
        for kk in range(3):
            for n in range(3):
                for ll in range(3):
                    X = ray(v, kk + n + ll)
                    lhs = lat_sum(lat_inter(O2, lat_scale(X, Fraction(1, 5 ** kk))),
                                  lat_scale(O2, Fraction(5 ** n)))
                    ray_cases += 1
                    if lhs != ray(v, n):
                        ray_ok = False
    check("IsRay holds for line rays (S cap Z^2) + 5^n Z^2", ray_ok)
    # val(lat(S,n)) = n (dim S - 2)
    vl_ok = all(lat_val(ray(v, n)) == n * (1 - 2) for v in sample for n in range(4))
    check("val_lat for lines", vl_ok)
    # line truncated index: lattice algebra vs brute force vs closed form min(v5(content(tv)), n)
    li_ok = True
    for k in names:
        t = mats[k]
        for v in sample[:60]:
            for n in (1, 2, 3):
                bf, c = line_index_bruteforce(t, v, n)
                la = trunc_index(t, v, n)
                if not (bf == la == min(c, n)):
                    li_ok = False
    check("line index: lattice algebra = brute force = min(v5(content(tv)), n)", li_ok)
    # four-way local sum on transversal line pairs: Delta = I(0) + I(W) - I(S) - I(U)
    flips = {}
    pred_ok = True
    for k in names:
        t = mats[k]
        e1, e2 = smith[k]
        per = {}
        for n in (1, 2, 3):
            cvals = {}
            for v in lines:
                tv = apply(t, v)
                cvals[v] = min(v5(gcd(tv[0], tv[1])), n)
            IW = min(e1, n) + min(e2, n)
            vals = sorted(cvals.items(), key=lambda kv: (-kv[1], kv[0]))
            top = vals[0][1]
            tops = [vv for vv, c in vals if c == top]
            if len(tops) >= 2:
                dmin = IW - 2 * top
                wit = [list(tops[0]), list(tops[1])]
            else:
                dmin = IW - top - vals[1][1]
                wit = [list(vals[0][0]), list(vals[1][0])]
            dmax = IW - 2 * min(cvals.values())
            per[str(n)] = {"I_W": IW, "min_delta": dmin, "max_delta": dmax, "witness_lines": wit}
            if dmin != min(e1, n) - min(e2, n):
                pred_ok = False
        flips[k] = per
    check("min Delta = min(e1,n) - min(e2,n) for every t, n", pred_ok)
    check("5I: no sign flip at any depth", all(flips["5I"][n]["min_delta"] == 0 and
                                               flips["5I"][n]["max_delta"] == 0 for n in ("1", "2", "3")))
    check("Rot34 at depth 2: Delta = -2 from actual lattices", flips["Rot34"]["2"]["min_delta"] == -2)
    check("varpi_mult at depth 1: Delta = -1", flips["varpi_mult"]["1"]["min_delta"] == -1)
    # explicit witness (-7,1), (18,1)
    w1 = (trunc_index(mats["Rot34"], (-7, 1), 2), trunc_index(mats["Rot34"], (18, 1), 2))
    wW = trunc_index(mats["Rot34"], None, 2)
    w0 = trunc_index(mats["Rot34"], (0, 0), 2)
    check("Rot34 witness: I(S)=I(U)=2, I(W)=2, I(0)=0", w1 == (2, 2) and wW == 2 and w0 == 0)
    check("Rot34 * (-7,1) = -25*(1,1); Rot34 * (18,1) = 25*(2,3)",
          apply(mats["Rot34"], (-7, 1)) == (-25, -25) and apply(mats["Rot34"], (18, 1)) == (50, 75))
    # the same quadruple at the volume level: modular sum of the ray lattices is 0
    vol = [lat_val(ray(v, 2)) for v in ((0, 0), None, (-7, 1), (18, 1))]
    check("ray volumes of the witness quadruple are modular (sum 0)",
          vol[0] + vol[1] - vol[2] - vol[3] == 0)
    # diagonal model cannot see the flip: coordinate lines only
    diag = (1, 0, 0, 25)
    coord_c = [min(v5(gcd(*apply(diag, v))), 2) for v in ((1, 0), (0, 1))]
    check("coordinate lines under diag(1,25): indices 0 and 2 (Delta = 0)",
          coord_c == [0, 2] and (min(0, 2) + min(2, 2)) - sum(coord_c) == 0)
    noncoord = [min(v5(gcd(*apply(diag, v))), 2) for v in ((0, 1), (25, 1))]
    check("non-coordinate line (25,1) under diag(1,25) gives Delta = -2",
          (min(0, 2) + min(2, 2)) - sum(noncoord) == -2)
    # ramified base change to Z_5[varpi]: lengths scale by e = 2, sign invariant
    ram_ok = all(min(2 * e1, 2 * n) + min(2 * e2, 2 * n) == 2 * (min(e1, n) + min(e2, n))
                 and (min(2 * e1, 2 * n) - min(2 * e2, 2 * n)) == 2 * (min(e1, n) - min(e2, n))
                 for e1 in range(4) for e2 in range(4) for n in range(5))
    check("varpi-refinement doubles indices and Delta (sign invariant)", ram_ok)
    refine = {"5I_varpi_exponents": [2, 2], "Rot34_varpi_exponents": [0, 4],
              "5I_varpi_depth_1_to_4": [min(2, m) + min(2, m) for m in range(1, 5)],
              "Rot34_varpi_depth_1_to_4": [min(0, m) + min(4, m) for m in range(1, 5)]}
    check("varpi-refined CoreBridge: 2,4,4,4 vs 1,2,3,4",
          refine["5I_varpi_depth_1_to_4"] == [2, 4, 4, 4] and refine["Rot34_varpi_depth_1_to_4"] == [1, 2, 3, 4])
    out["smith_exponents"] = {k: list(v) for k, v in sorted(smith.items())}
    out["modularity"] = {"cases": mod_cases, "holds": mod_ok, "hnf_box": len(lats),
                         "interval_25": len(interval)}
    out["isray_line_cases"] = ray_cases
    out["four_way_line_sums"] = flips
    out["witness"] = {"t": "Rot34", "depth": 2, "S": [-7, 1], "U": [18, 1],
                      "I_S": w1[0], "I_U": w1[1], "I_W": wW, "I_0": w0, "delta": w0 + wW - w1[0] - w1[1],
                      "ray_volume_sum": vol[0] + vol[1] - vol[2] - vol[3]}
    out["varpi_refinement"] = refine
    out["source_of_corebridge_minus2"] = "hand-typed indices (1,1,0,0) in AdelicAlignment.badLocalIndexModel / CoreBridge ToyPres"
    out["rees_pairing_in_definition_repo"] = "not constructed (AGENT_CONTEXT.md:70)"
    return out


def main():
    payload = {
        "T1_arithmetic": section_t1_arith(),
        "T1_groups": section_t1_groups(),
        "T2_quotient_arrow": section_t2(),
        "T3_sign_flip": section_t3(),
    }
    payload["checks_total"] = COUNT[0]
    payload["checks_failed"] = sorted(FAILS)
    text = json.dumps(payload, sort_keys=True, indent=1)
    payload["payload_sha256"] = hashlib.sha256(text.encode()).hexdigest()
    payload["result"] = "FAIL" if FAILS else "PASS"
    print(json.dumps(payload, sort_keys=True, indent=1))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
