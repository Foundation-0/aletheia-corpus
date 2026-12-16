#!/usr/bin/env python3
"""Standalone exact-Z/Q verifier for the 1337isnot1337 Dec 14-16 wave cross-pollination.

Zero shared code with the upstream repository and with the exploration scripts.
Integers, fractions.Fraction and (for two symbolic identities) SymPy only.
No bare asserts: every claim is recorded by check(); any failure exits 1.
Writes a deterministic DEC16_WAVE_CERT.json (canonical JSON + SHA-256).

Blocks
  A  trifferent codes (0f77022): sharpened row lemma and fourth-moment constant,
     MacWilliams cross-check, signed-triple constant, Delsarte+box LP certificates,
     B_3 / q>=4 obstructions.
  B  Shannon capacity (7ab4f7d): telescoping identity, C5 data, Lovasz umbrella,
     exact first admissible parameter of the explicit reduction.
  C  Cerny connected swaps (29b87bb): exhaustive extremal reset thresholds,
     path+end-merge family, research-branch cycle+transposition subcase.
  D  edge decks (4930a2a): sign-character system on the 24 path orders.
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
CHECKS: list[dict] = []
DATA: dict = {}


def canon(v):
    if isinstance(v, Q):
        return str(v)
    if isinstance(v, bool) or v is None or isinstance(v, (int, str)):
        return v
    if isinstance(v, dict):
        return {str(k): canon(x) for k, x in sorted(v.items(), key=lambda kv: str(kv[0]))}
    if isinstance(v, (list, tuple)):
        return [canon(x) for x in v]
    raise TypeError(f"non-canonical value {type(v)}")


def check(name: str, ok, **detail) -> None:
    CHECKS.append({"name": name, "ok": bool(ok), "detail": canon(detail)})


# =====================================================================
# Block A: trifferent codes
# =====================================================================
EMB = (1, 2, 3)  # ternary letter -> nonzero element of F_2^2 encoded as 2-bit int


def is_trifferent(code) -> bool:
    return all(any(len({a, b, c}) == 3 for a, b, c in zip(x, y, z)) for x, y, z in combinations(code, 3))


def trifferent_codes(n: int) -> list[tuple]:
    words = list(product(range(3), repeat=n))
    found: list[tuple] = []

    def grow(cur: list, start: int) -> None:
        found.append(tuple(cur))
        for i in range(start, len(words)):
            w = words[i]
            if all(any(len({a, b, c}) == 3 for a, b, c in zip(x, y, w)) for x, y in combinations(cur, 2)):
                cur.append(w)
                grow(cur, i + 1)
                cur.pop()

    grow([], 0)
    return [c for c in found if c]


def hd(x, y) -> int:
    return sum(a != b for a, b in zip(x, y))


# Gaussian integers as (re, im)
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gnorm(a) -> int:
    return a[0] * a[0] + a[1] * a[1]


def gconj(a):
    return (a[0], -a[1])


IPOW = ((1, 0), (0, 1), (-1, 0), (0, -1))


def weight_systems(code):
    const = {x: (1, 0) for x in code}
    varied = {x: gmul((i + 1, 0), IPOW[i % 4]) for i, x in enumerate(code)}
    return (("const", const), ("varied", varied))


def fourth_moment(code, w, t: Q) -> Q:
    n = len(code[0])
    total = Q(0)
    for v in product(range(4), repeat=n):
        s = (0, 0)
        for x in code:
            sign = sum(1 for a, b in zip(x, v) if b and EMB[a] != b) & 1
            s = gadd(s, (-w[x][0], -w[x][1]) if sign else w[x])
        total += t ** sum(1 for b in v if b) * gnorm(s) ** 2
    return total


def fourth_moment_macwilliams(code, w, t: Q) -> Q:
    """Independent route: (1+3t)^n sum_{x,y,x',y'} w_x w_y conj(w_x' w_y') sigma^{wt(x+y+x'+y')}."""
    n = len(code[0])
    sigma = (1 - t) / (1 + 3 * t)
    emb = {x: tuple(EMB[a] for a in x) for x in code}
    pair = {}
    for x in code:
        for y in code:
            key = tuple(p ^ q for p, q in zip(emb[x], emb[y]))
            pair.setdefault(key, (0, 0))
            pair[key] = gadd(pair[key], gmul(w[x], w[y]))
    re = Q(0)
    im = Q(0)
    for u1, c1 in pair.items():
        for u2, c2 in pair.items():
            wt = sum(1 for p, q in zip(u1, u2) if p ^ q)
            z = gmul(c1, gconj(c2))
            f = sigma ** wt
            re += f * z[0]
            im += f * z[1]
    return (1 + 3 * t) ** n * re, im


def averaged_projected_energy(code, w, t: Q) -> Q:
    """E_I[4^|I| sum_v |R_v|^2], I keeps each coordinate w.p. t, R_v over ordered distinct pairs."""
    n = len(code[0])
    emb = {x: tuple(EMB[a] for a in x) for x in code}
    total = Q(0)
    for mask in range(1 << n):
        kept = [i for i in range(n) if mask >> i & 1]
        r = {}
        for x in code:
            for y in code:
                if x == y:
                    continue
                key = tuple(emb[x][i] ^ emb[y][i] for i in kept)
                r[key] = gadd(r.get(key, (0, 0)), gmul(w[x], w[y]))
        prob = t ** len(kept) * (1 - t) ** (n - len(kept))
        total += prob * 4 ** len(kept) * sum(gnorm(z) for z in r.values())
    return total


def sqrt_sum_bound_ok(lhs: Q, alpha: Q, beta: Q) -> bool:
    """lhs <= (sqrt(alpha) + sqrt(beta))^2, exactly."""
    dlt = lhs - alpha - beta
    return dlt <= 0 or dlt * dlt <= 4 * alpha * beta


def rainbow_parity(x, y, z) -> int:
    return sum(1 for a, b, c in zip(x, y, z) if len({a, b, c}) == 3) & 1


def signed_triple_max(code) -> Q:
    """max over a in {+-1}^M of sum_{y!=z} 2^-d(y,z) |sum_{x not in {y,z}} a_x (-1)^r(x,y,z)| (optimal c)."""
    m = len(code)
    sgn = {}
    for yi in range(m):
        for zi in range(m):
            if yi != zi:
                sgn[(yi, zi)] = [(xi, -1 if rainbow_parity(code[xi], code[yi], code[zi]) else 1)
                                 for xi in range(m) if xi not in (yi, zi)]
    wts = {k: Q(1, 2 ** hd(code[k[0]], code[k[1]])) for k in sgn}
    best = Q(0)
    for bits in range(1 << (m - 1)):  # a_0 = +1 by global sign symmetry
        a = [1] + [(-1 if bits >> j & 1 else 1) for j in range(m - 1)]
        val = sum(wts[k] * abs(sum(a[xi] * s for xi, s in lst)) for k, lst in sgn.items())
        best = max(best, val)
    return best


def krawtchouk(n: int, q: int, k: int, i: int) -> int:
    return sum((-1) ** j * (q - 1) ** (k - j) * comb(i, j) * comb(n - i, k - j) for j in range(k + 1))


def simplex_max(c, rows, rhs):
    """max c.x s.t. rows.x <= rhs (rhs >= 0), x >= 0; Bland's rule; returns (value, x, y)."""
    m, n = len(rows), len(c)
    tab = [[Q(v) for v in rows[i]] + [Q(int(i == j)) for j in range(m)] + [Q(rhs[i])] for i in range(m)]
    z = [-Q(v) for v in c] + [Q(0)] * (m + 1)
    basis = [n + i for i in range(m)]
    for _ in range(10000):
        enter = next((j for j in range(n + m) if z[j] < 0), None)
        if enter is None:
            break
        best = None
        for i in range(m):
            if tab[i][enter] > 0:
                ratio = tab[i][-1] / tab[i][enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            return None
        p = best[1]
        pv = tab[p][enter]
        tab[p] = [v / pv for v in tab[p]]
        for i in range(m):
            if i != p and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [a - f * b for a, b in zip(tab[i], tab[p])]
        f = z[enter]
        z = [a - f * b for a, b in zip(z, tab[p])]
        basis[p] = enter
    x = [Q(0)] * n
    for i, bv in enumerate(basis):
        if bv < n:
            x[bv] = tab[i][-1]
    return z[-1], x, z[n:n + m]


def lp_certificate_ok(c, rows, rhs, x, y, value) -> bool:
    if any(v < 0 for v in x) or any(v < 0 for v in y):
        return False
    if any(sum(Q(a) * b for a, b in zip(r, x)) > rhs[i] for i, r in enumerate(rows)):
        return False
    for j in range(len(c)):
        if sum(Q(rows[i][j]) * y[i] for i in range(len(rows))) < c[j]:
            return False
    return sum(Q(a) * b for a, b in zip(c, x)) == value == sum(Q(b) * v for b, v in zip(rhs, y))


def hash_lp(q: int, n: int):
    """Delsarte H(n,q) + averaged box sum_i A_i pi^i <= q-2, pi=(q-2)/(q-1); objective 1+sum A_i."""
    pi = Q(q - 2, q - 1)
    rows = [[-krawtchouk(n, q, k, i) for i in range(1, n + 1)] for k in range(1, n + 1)]
    rhs = [Q(krawtchouk(n, q, k, 0)) for k in range(1, n + 1)]
    rows.append([pi ** i for i in range(1, n + 1)])
    rhs.append(Q(q - 2))
    c = [1] * n
    res = simplex_max(c, rows, rhs)
    if res is None:
        return None, False
    val, x, y = res
    return 1 + val, lp_certificate_ok(c, rows, rhs, x, y, val)


def block_a() -> None:
    codes = {n: trifferent_codes(n) for n in (1, 2, 3)}
    counts = {n: len(c) for n, c in codes.items()}
    sizes = {n: max(len(c) for c in cs) for n, cs in codes.items()}
    check("A1.enumeration_counts", counts == {1: 7, 2: 102, 3: 4770} and counts[1] + counts[2] == 109,
          counts=counts, upstream_n_le_2=109)
    check("A1.max_sizes_T(1..3)", sizes == {1: 3, 2: 4, 3: 6}, sizes=sizes)
    tetra = [(a, b, (a + b) % 3, (a - b) % 3) for a, b in product(range(3), repeat=2)]
    tetra_ext = [x + (0,) for x in tetra]
    check("A1.tetracode_trifferent", is_trifferent(tetra) and is_trifferent(tetra_ext), size=len(tetra))

    # A2 sharpened row lemma: max_x sum_{y!=x} rho^d(x,y) = 2 rho (rho <= 1/2), attained
    allc = codes[1] + codes[2] + codes[3] + [tetra, tetra_ext]
    row = {}
    for rho in (Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 7)):
        worst = max(sum(rho ** hd(x, y) for y in c if y != x) for c in allc for x in c)
        row[str(rho)] = worst
        check(f"A2.row_lemma_rho={rho}", worst == 2 * rho, max_row=worst, bound=2 * rho)

    # A3 fourth moment: original (1), sharpened bound, MacWilliams cross-check, averaged energy step
    fam = codes[1] + codes[2] + [c for c in codes[3] if len(c) >= 4] + [tetra, tetra_ext]
    ratios = {}
    for t in (Q(1, 3), Q(1, 2), Q(1)):
        rho = (1 - t) / (1 + t)
        ok_orig = ok_sharp = True
        worst = Q(0)
        for c in fam:
            n = len(c[0])
            for _, w in weight_systems(c):
                amass = sum(gnorm(w[x]) for x in c)
                bsq = gnorm(reduce(gadd, (gmul(w[x], w[x]) for x in c)))
                lhs = fourth_moment(c, w, t)
                ok_orig &= lhs <= 9 * (2 + 2 * t) ** n * amass ** 2
                alpha = 2 * (1 + 2 * rho) * (2 + 2 * t) ** n * amass ** 2
                beta = (1 + 3 * t) ** n * bsq
                ok_sharp &= sqrt_sum_bound_ok(lhs, alpha, beta)
                worst = max(worst, lhs / ((2 + 2 * t) ** n * amass ** 2))
        ratios[str(t)] = worst
        check(f"A3.moment_original_bound_t={t}", ok_orig, codes=len(fam))
        check(f"A3.moment_sharpened_bound_t={t}", ok_sharp, codes=len(fam),
              asymptotic_constant=2 + 4 * rho, max_observed_ratio=worst)
    DATA["A3_max_observed_ratio"] = ratios

    small = codes[1] + codes[2] + [c for c in codes[3] if len(c) == 6] + [tetra]
    mw_ok = True
    en_ok = True
    for c in small:
        n = len(c[0])
        for _, w in weight_systems(c):
            amass = sum(gnorm(w[x]) for x in c)
            for t in (Q(1, 3), Q(1, 2), Q(1)):
                direct = fourth_moment(c, w, t)
                mw, im = fourth_moment_macwilliams(c, w, t)
                mw_ok &= (mw == direct and im == 0)
                rho = (1 - t) / (1 + t)
                en_ok &= averaged_projected_energy(c, w, t) <= 2 * (1 + 2 * rho) * (2 + 2 * t) ** n * amass ** 2
    check("A3.macwilliams_krawtchouk_crosscheck", mw_ok, codes=len(small))
    check("A3.sharpened_averaged_energy_step", en_ok, codes=len(small),
          statement="E_I[4^|I| sum_v |R_v|^2] <= 2(1+2rho)(2+2t)^n A^2")

    # A4 signed triple constant
    cmax = Q(219, 50)
    delta = (Q(119, 50) ** 4) / 4 - Q(13, 3)
    check("A4.constant_2+(4C)^(1/4)<=219/50", delta > 0 and 4 * Q(10, 3) <= delta * delta,
          C_uniform="(sqrt(10/3)+1)^2", asymptotic="(40/3)^(1/4)~1.911 (vs 36^(1/4)~2.449)")
    st_ok_orig = st_ok_new = True
    st_worst = Q(0)
    st_family = [c for c in codes[1] + codes[2] if len(c) >= 3] + [tetra, tetra_ext]
    for c in st_family:
        n = len(c[0])
        m = len(c)
        val = signed_triple_max(c)
        r4 = (val / m) ** 4 / Q(9, 2) ** n  # (val / (M (9/2)^{n/4}))^4
        st_worst = max(st_worst, r4)
        st_ok_orig &= r4 <= 5 ** 4
        st_ok_new &= r4 <= cmax ** 4
    check("A4.signed_triple_bounds", st_ok_orig and st_ok_new, codes=len(st_family),
          max_ratio_pow4=st_worst, original_pow4=625, sharpened_pow4=cmax ** 4)

    # A5 Delsarte + averaged box LP (exact primal/dual certificates)
    lp3 = {}
    lp_ok = True
    for n in range(1, 13):
        val, ok = hash_lp(3, n)
        lp3[n] = val
        lp_ok &= ok and val is not None and val <= 2 * Q(3, 2) ** n
    check("A5.delsarte_box_lp_q3", lp_ok, values=lp3)
    expected = {1: Q(3), 2: Q(21, 5), 3: Q(6), 4: Q(9), 5: Q(63, 5), 6: Q(423, 23), 7: Q(759, 29), 8: Q(8343, 215)}
    check("A5.lp_q3_values_n<=8", all(lp3[k] == v for k, v in expected.items()),
          integer_bounds={n: int(v) for n, v in lp3.items()})
    wall_ok = True
    for n in range(1, 13):
        mm = 1 + Q(3 ** n - 1, 2 ** n - 1)
        a = {i: (mm - 1) * comb(n, i) * 2 ** i / (3 ** n - 1) for i in range(1, n + 1)}
        kr = all(krawtchouk(n, 3, k, 0) + sum(a[i] * krawtchouk(n, 3, k, i) for i in a) >= 0 for k in range(1, n + 1))
        bx = sum(a[i] / 2 ** i for i in a) <= 1
        wall_ok &= kr and bx and lp3[n] >= mm
    check("A5.pair_lp_wall_feasible_point", wall_ok,
          statement="A_i=(M-1)C(n,i)2^i/(3^n-1), M=1+(3^n-1)/(2^n-1) is Delsarte+box feasible: pair LPs cannot beat (3/2)^n rate")
    lpq = {}
    q_ok = True
    for q in (4, 5, 7):
        for n in range(1, 9):
            val, ok = hash_lp(q, n)
            lpq[f"q{q}n{n}"] = val
            q_ok &= ok and val is not None and val <= (q - 1) * Q(q, q - 1) ** n
    check("A5.delsarte_box_lp_qhash_q457", q_ok, values=lpq)

    # A6 obstructions
    b3_code = ((0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 1), (2, 1, 2), (2, 2, 0))
    emb = [tuple(EMB[a] for a in w) for w in b3_code]

    def xsum(ws):
        return tuple(reduce(lambda p, q: p ^ q, cs) for cs in zip(*ws))

    lhs = xsum([emb[0], emb[4], emb[5]])
    rhs = xsum([emb[1], emb[2], emb[3]])
    check("A6.B3_failure_witness_n3", is_trifferent(b3_code) and lhs == rhs,
          code=b3_code, relation="x0+x4+x5=x1+x2+x3 in (F_2^2)^3")
    temb = [tuple(EMB[a] for a in w) for w in tetra]
    tsums = {xsum([temb[i] for i in tr]) for tr in combinations(range(9), 3)}
    psums = [xsum([temb[i], temb[j]]) for i, j in combinations(range(9), 2)]
    check("A6.tetracode_B3_and_Sidon", len(tsums) == 84 and len(set(psums)) == 36)
    coll = 0
    for c in codes[3]:
        e = [tuple(EMB[a] for a in w) for w in c]
        seen = set()
        for tr in combinations(range(len(e)), 3):
            s = xsum([e[i] for i in tr])
            coll += s in seen
            seen.add(s)
    check("A6.B3_collisions_all_n3_codes", coll == 360, collisions=coll)

    def partitions(k, mx=None):
        mx = k if mx is None else mx
        if k == 0:
            yield ()
            return
        for part in range(min(k, mx), 0, -1):
            for rest in partitions(k - part, part):
                yield (part,) + rest

    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    table = {}
    snf_ok = True
    for q in range(3, 10):
        rain = comb(q, 2)
        others = {rain - sum(comb(l, 2) for l in lam) for lam in partitions(q) if len(lam) < q}
        m = next(mm for mm in range(2, 500) if all((rain - o) % mm for o in others))
        jm = Matrix(q, q, lambda i, j: 0 if i == j else 1)
        snf = smith_normal_form(jm, domain=ZZ)
        diag = sorted(abs(int(snf[i, i])) for i in range(q))
        snf_ok &= diag == [1] * (q - 1) + [q - 1]
        table[q] = {"modulus": m, "min_group_order": m ** q // gcd(q - 1, m)}
    check("A6.rainbow_detector_moduli", snf_ok and table[3] == {"modulus": 2, "min_group_order": 4}
          and table[4]["modulus"] == 4 and table[5]["modulus"] == 7, table=table)
    # q=4: no symmetric Gram W (any diagonal) mod 2 or mod 3 detects 4-rainbows via pairwise sums
    multisets = [ms for ms in product(range(4), repeat=4) if list(ms) == sorted(ms)]
    detect = 0
    for mod in (2, 3):
        for vals in product(range(mod), repeat=10):
            w = [[0] * 4 for _ in range(4)]
            idx = 0
            for i in range(4):
                for j in range(i, 4):
                    w[i][j] = w[j][i] = vals[idx]
                    idx += 1
            sums = {ms: sum(w[ms[i]][ms[j]] for i, j in combinations(range(4), 2)) % mod for ms in multisets}
            tau = sums[(0, 1, 2, 3)]
            if all(v != tau for ms, v in sums.items() if ms != (0, 1, 2, 3)):
                detect += 1
    check("A6.q4_no_pairwise_detector_mod_2_or_3", detect == 0, symmetric_grams_tested=2 ** 10 + 3 ** 10)


# =====================================================================
# Block B: Shannon capacity
# =====================================================================
def strong_product(g1, g2):
    """graphs as (n, adjacency set of frozenset pairs); returns same."""
    n1, e1 = g1
    n2, e2 = g2
    verts = [(a, b) for a in range(n1) for b in range(n2)]
    index = {v: i for i, v in enumerate(verts)}
    edges = set()
    for (a, b), (c, d) in combinations(verts, 2):
        adj1 = a == c or frozenset((a, c)) in e1
        adj2 = b == d or frozenset((b, d)) in e2
        if adj1 and adj2:
            edges.add(frozenset((index[(a, b)], index[(c, d)])))
    return len(verts), edges


def alpha(g) -> int:
    n, e = g
    nbr = [0] * n
    for pr in e:
        a, b = tuple(pr)
        nbr[a] |= 1 << b
        nbr[b] |= 1 << a
    best = 0

    def rec(cand: int, size: int) -> None:
        nonlocal best
        if size + bin(cand).count("1") <= best:
            return
        if cand == 0:
            best = max(best, size)
            return
        v = (cand & -cand).bit_length() - 1
        rec(cand & ~(1 << v) & ~nbr[v], size + 1)
        rec(cand & ~(1 << v), size)

    rec((1 << n) - 1, 0)
    return best


def cycle(n):
    return n, {frozenset((i, (i + 1) % n)) for i in range(n)}


def block_b() -> None:
    import sympy as sp
    a, b = sp.symbols("a b", positive=True)
    tele_ok = True
    for k in range(1, 9):
        al = sp.symbols(f"al0:{k + 1}")
        lhs = b * sum(a ** (k - 1 - j) * b ** j * al[j + 1] for j in range(k)) - a * sum(
            a ** (k - 1 - j) * b ** j * al[j] for j in range(k))
        tele_ok &= sp.expand(lhs - (b ** k * al[k] - a ** k * al[0])) == 0
    check("B1.telescoping_identity_(2)_k<=8", tele_ok)

    c5 = cycle(5)
    c5u = (6, c5[1] | {frozenset((5, i)) for i in range(5)})
    k1 = (1, set())
    a1 = alpha(c5)
    a2 = alpha(strong_product(c5, c5))
    a1u = alpha(c5u)
    a2u = alpha(strong_product(c5u, c5u))
    check("B2.alpha_C5_and_universal", (a1, a2, a1u, a2u) == (2, 5, 2, 5), values=[a1, a2, a1u, a2u])
    tests = {"K1": k1, "K2": (2, {frozenset((0, 1))}), "E2": (2, set()), "P3": (3, {frozenset((0, 1)), frozenset((1, 2))}), "C5": c5}
    inv = {name: (alpha(strong_product(c5, bg)), alpha(strong_product(c5u, bg))) for name, bg in tests.items()}
    check("B2.universal_vertex_preserves_tests", all(x == y for x, y in inv.values()), values=inv)
    # fractional clique cover number P via LP max sum w s.t. clique sums <= 1
    cl5 = [[1 if v in (i, (i + 1) % 5) else 0 for v in range(5)] for i in range(5)]
    cl5u = [[1 if v in (i, (i + 1) % 5, 5) else 0 for v in range(6)] for i in range(5)]
    p5 = simplex_max([1] * 5, cl5, [1] * 5)
    p5u = simplex_max([1] * 6, cl5u, [1] * 5)
    ok5 = p5 is not None and p5[0] == Q(5, 2) and lp_certificate_ok([1] * 5, cl5, [Q(1)] * 5, p5[1], p5[2], p5[0])
    ok5u = p5u is not None and p5u[0] == Q(5, 2) and lp_certificate_ok([1] * 6, cl5u, [Q(1)] * 5, p5u[1], p5u[2], p5u[0])
    check("B2.fractional_clique_cover_P=5/2", ok5 and ok5u)
    ycomp = (5, {frozenset((i, j)) for i, j in combinations(range(5), 2) if frozenset((i, j)) not in c5[1]})
    check("B2.weighted_complement_Y", alpha(ycomp) == 2 and alpha(strong_product(ycomp, c5)) == 5,
          statement="|V(Y)|=DP=5, alpha(Y)=D=2, alpha(Y*G)=DP=5")
    # Lovasz umbrella for C5: unit vectors, orthogonal on non-edges, handle overlap^2 = 1/sqrt5
    s5 = sp.sqrt(5)
    h2 = 1 / s5
    r2 = 1 - h2
    vecs = [sp.Matrix([sp.sqrt(r2) * sp.cos(2 * sp.pi * i / 5), sp.sqrt(r2) * sp.sin(2 * sp.pi * i / 5), sp.sqrt(h2)])
            for i in range(5)]
    unit = all(sp.simplify(v.dot(v) - 1) == 0 for v in vecs)
    orth = all(sp.simplify(vecs[i].dot(vecs[(i + 2) % 5])) == 0 for i in range(5))
    check("B3.lovasz_umbrella_theta(C5)<=sqrt5<P", unit and orth and Q(5) < Q(25, 4))

    # B4 exact first admissible s for the explicit reduction with G=E_2, a=1, b=2
    d = 2  # ceil(log2(g+1)), g=2

    def first_s(cc: int, limit: int):
        for s in range(1, limit):
            w = s * s // (4 * cc)
            m = w // (4 * d)
            if m < 1 or 4 * m > w or w < s + 5:
                continue
            u = s + (16 * w).bit_length() if cc == 17 else s + ((cc - 1) * w).bit_length()
            if m * cc - w >= cc * isqrt(u ** 3):
                return s
        return None

    c_min = next(cc for cc in range(2, 100) if 2 ** cc > 2 ** (8 * d))
    s_by_c = {cc: first_s(cc, 4_000_000) for cc in range(17, 21)}
    s_star = s_by_c[17]
    cc = 17
    s = s_star
    w = s * s // (4 * cc)
    m = w // (4 * d)
    lval = 1 << s
    k = cc * lval
    n_exact = m + s + w * (k - lval) + 5          # ceil(log2(N+1)), N = 2^w + 17*2^(m+s+w(k-L))
    u = (n_exact + 1).bit_length()                # ceil(log2(n+1)); n+1 is not a power of two
    h = n_exact // (u * u)
    v = s + w * (k - lval) + 5                    # ceil(log2(M+1)), M = 17*2^(s+w(k-L))
    tt = 4 * (lval + 1) * lval * v + 1
    dd = lval * lval * k * tt
    conds = {
        "m>=1": m >= 1, "g^m<=q^(1/4)": 4 * m <= w, "q>=k": w >= s + 5, "1<=h<=L": 1 <= h <= lval,
        "2LD<q^(1/4)": ((2 * lval * dd) ** 4).bit_length() <= w,
        "q^(C-1)b^(mC)>=(RF)^C": m * cc - w >= cc * isqrt(u ** 3),
        "u_formula": u == s + (16 * w).bit_length(),
    }
    w1 = (s - 1) ** 2 // (4 * cc)
    m1 = w1 // (4 * d)
    u1 = (s - 1) + (16 * w1).bit_length()
    fails_before = m1 * cc - w1 < cc * isqrt(u1 ** 3)
    check("B4.first_admissible_reduction_parameter", c_min == 17 and all(conds.values()) and fails_before
          and s_star == min(x for x in s_by_c.values() if x is not None),
          C_min=c_min, s_star=s_star, s_by_C=s_by_c, conditions=conds, w=w,
          log2_N_bitlength=n_exact.bit_length(), h_bitlength=h.bit_length())
    DATA["B4"] = {"s_star": s_star, "log2N_bits": n_exact.bit_length()}


# =====================================================================
# Block C: Cerny
# =====================================================================
def subset_tables(n, maps):
    size = 1 << n
    out = []
    for f in maps:
        t = [0] * size
        for s in range(1, size):
            low = s & -s
            t[s] = t[s ^ low] | (1 << f[low.bit_length() - 1])
        out.append(t)
    return out


def reset_length(n, tabs):
    full = (1 << n) - 1
    seen = bytearray(1 << n)
    seen[full] = 1
    frontier = [full]
    dist = 0
    while frontier:
        dist += 1
        nxt = []
        for s in frontier:
            for t in tabs:
                img = t[s]
                if not seen[img]:
                    if img & (img - 1) == 0:
                        return dist
                    seen[img] = 1
                    nxt.append(img)
        frontier = nxt
    return None


def cyc_perm(n, cyc):
    p = list(range(n))
    for x, y in zip(cyc, cyc[1:] + cyc[:1]):
        p[x] = y
    return tuple(p)


def norm_letter(c):
    if len(c) == 2:
        return tuple(sorted(c))
    rots = [c, (c[1], c[2], c[0]), (c[2], c[0], c[1])]
    return min(rots)


def minimal_family_orbits(n):
    letters = [tuple(c) for c in combinations(range(n), 2)]
    for i, j, k in combinations(range(n), 3):
        letters += [(i, j, k), (i, k, j)]
    masks = [sum(1 << v for v in c) for c in letters]
    full = (1 << n) - 1

    def conn(idx):
        reach = 1
        changed = True
        while changed:
            changed = False
            for i in idx:
                if reach & masks[i] and (reach | masks[i]) != reach:
                    reach |= masks[i]
                    changed = True
        return reach == full

    seen = set()
    reps = []
    labelled = 0
    perms = list(permutations(range(n)))
    for size in range(1, n):
        for idx in combinations(range(len(letters)), size):
            u = 0
            for i in idx:
                u |= masks[i]
            if u != full or not conn(idx):
                continue
            if not all(not conn(idx[:i] + idx[i + 1:]) for i in range(size)):
                continue
            labelled += 1
            fam = frozenset(norm_letter(letters[i]) for i in idx)
            if fam in seen:
                continue
            reps.append(sorted(fam))
            for p in perms:
                seen.add(frozenset(norm_letter(tuple(p[x] for x in c)) for c in fam))
    return labelled, reps


def block_c() -> None:
    extremal = {}
    labelled_counts = {}
    hist_top = {}
    for n in (3, 4, 5, 6):
        labelled, reps = minimal_family_orbits(n)
        labelled_counts[n] = labelled
        ptabs = [subset_tables(n, [cyc_perm(n, c) for c in fam]) for fam in reps]
        best = -1
        nonsync = 0
        witness = None
        for c in product(range(n), repeat=n):
            rk = len(set(c))
            if rk == n:
                continue
            ct = subset_tables(n, [c])
            for fam, pt in zip(reps, ptabs):
                r = reset_length(n, pt + ct)
                if r is None:
                    nonsync += 1
                elif r > best:
                    best, witness = r, (fam, c)
        extremal[n] = best
        hist_top[n] = {"orbits": len(reps), "nonsync": nonsync, "witness": witness,
                       "singular_letters": "all"}
        check(f"C1.extremal_reset_n={n}", nonsync == 0 and best == n * (n + 1) // 2 - 2 and best <= (n - 1) ** 2,
              max_reset=best, formula=n * (n + 1) // 2 - 2, cerny=(n - 1) ** 2, **hist_top[n])
    check("C1.labelled_family_counts_match_upstream", labelled_counts[3] == 5 and labelled_counts[4] == 64
          and labelled_counts[5] == 1045, counts=labelled_counts)
    DATA["C1"] = extremal

    path_ok = True
    vals = {}
    for n in range(3, 13):
        perms = []
        for i in range(n - 1):
            p = list(range(n))
            p[i], p[i + 1] = i + 1, i
            perms.append(tuple(p))
        cmap = tuple([1] + list(range(1, n)))
        r = reset_length(n, subset_tables(n, perms + [cmap]))
        # explicit word of length n(n+1)/2-2: c, then for r=1..n-2: s0, s_r, s_(r-1), ..., s_1, c  (s_j = (j j+1))
        word = ["c"]
        for holes in range(1, n - 1):
            word += ["s0"] + [f"s{j}" for j in range(holes, 0, -1)] + ["c"]
        state = set(range(n))
        for letter in word:
            if letter == "c":
                state = {cmap[x] for x in state}
            else:
                j = int(letter[1:])
                state = {j + 1 if x == j else (j if x == j + 1 else x) for x in state}
        vals[n] = r
        path_ok &= r == n * (n + 1) // 2 - 2 and len(word) == r and len(state) == 1
    check("C2.path_end_merge_family", path_ok, reset=vals,
          statement="adjacent transpositions on a path + idempotent merging an end into its neighbour: n(n+1)/2-2")

    ho = {}
    ho_ok = True
    for n in range(3, 8):
        mm = n - 1
        a_ = tuple([(i + 1) % mm for i in range(mm)] + [mm])
        b_ = tuple([mm] + list(range(1, mm)) + [0])
        base = subset_tables(n, [a_, b_])
        best = -1
        ns = 0
        for c in product(range(n), repeat=n):
            rk = len(set(c))
            if rk == n or (n == 7 and rk != n - 1):
                continue
            r = reset_length(n, base + subset_tables(n, [c]))
            if r is None:
                ns += 1
            else:
                best = max(best, r)
        ho[n] = best
        ho_ok &= ns == 0 and best <= (n - 1) ** 2
    check("C3.research_handoff_cycle_plus_transposition", ho_ok and ho == {3: 4, 4: 8, 5: 14, 6: 19, 7: 25},
          max_reset=ho, scope="all singular letters n<=6, rank n-1 at n=7")


# =====================================================================
# Block D: edge-deck sign system
# =====================================================================
def block_d() -> None:
    from sympy import Matrix
    orders = list(permutations(range(4)))
    idx = {o: i for i, o in enumerate(orders)}
    rows = []

    def compose(o, pos):  # positions permuted
        return tuple(o[p] for p in pos)

    for o in orders:
        for pos, sgn in (((3, 2, 1, 0), 1), ((1, 2, 3, 0), -1), ((1, 0, 2, 3), -1)):
            r = [0] * 24
            r[idx[o]] += 1
            r[idx[compose(o, pos)]] -= sgn
            rows.append(r)
    ns = Matrix(rows).nullspace()

    def parity(p):
        return sum(1 for i, j in combinations(range(4), 2) if p[i] > p[j]) & 1

    ok = len(ns) == 1
    if ok:
        vec = ns[0]
        ref = vec[idx[(0, 1, 2, 3)]]
        ok = ref != 0 and all(vec[idx[o]] == (ref if parity(o) == 0 else -ref) for o in orders)
    classes = {frozenset((o, o[::-1])) for o in orders}
    check("D1.path_order_sign_character", ok and len(classes) == 12, undirected_orders=len(classes),
          statement="reversal-invariant, rotation and adjacent transposition anti-invariant => F = lambda*sgn, 6+6 split")


def main() -> int:
    block_a()
    block_b()
    block_c()
    block_d()
    payload = {"schema": "aletheia.portal_1337_dec16_wave.cert.v1", "checks": CHECKS, "data": canon(DATA),
               "n_checks": len(CHECKS), "n_pass": sum(c["ok"] for c in CHECKS)}
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    digest = hashlib.sha256(blob.encode()).hexdigest()
    cert = {"payload": payload, "sha256": digest}
    (OUT_DIR / "DEC16_WAVE_CERT.json").write_text(json.dumps(cert, sort_keys=True, indent=1) + "\n")
    for c in CHECKS:
        print(("PASS " if c["ok"] else "FAIL ") + c["name"])
    print(f"CHECKS {payload['n_pass']}/{payload['n_checks']}")
    print(f"CERT_SHA256 {digest}")
    return 0 if payload["n_pass"] == payload["n_checks"] else 1


if __name__ == "__main__":
    sys.exit(main())
