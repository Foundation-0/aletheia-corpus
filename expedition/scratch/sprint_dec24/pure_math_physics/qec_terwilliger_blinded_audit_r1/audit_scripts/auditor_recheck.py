"""Auditor's independent exact re-derivation of all 350 records.

Written from first principles by the auditor; shares NO code with the snapshot.
Only int / fractions.Fraction arithmetic. Reads certificate JSON read-only.

Usage: python3 -I auditor_recheck.py SNAPSHOT_DIR [--only PATTERN]
"""

import json
import sys
from collections import defaultdict, Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, isqrt
from pathlib import Path


class Fail(Exception):
    pass


def ensure(cond, msg):
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- polynomials
def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


@lru_cache(None)
def gen(n, i, q):
    """Coefficients of (1+(q-1)z)^(n-i) (1-z)^i, padded to length n+1."""
    p = [1]
    for _ in range(n - i):
        p = pmul(p, [1, q - 1])
    for _ in range(i):
        p = pmul(p, [1, -1])
    p = p + [0] * (n + 1 - len(p))
    return tuple(p)


def kr(n, j, i, q=4):
    return gen(n, i, q)[j]


# ---------------------------------------------------------------- Rains LP
def rains_rows(n, K, d, mode):
    """Return (rows, kind) with kind[label] in {'eq','ge'}; rows over (A_0..A_n)."""
    rows, kind = {}, {}
    for j in range(n + 1):
        # 2^n (B_j - A_j) with B_j = K 2^-n sum_i P_j(i) A_i
        rows[f"D{j}"] = [K * kr(n, j, i) - (2**n if i == j else 0) for i in range(n + 1)]
        kind[f"D{j}"] = "eq" if (j < d or K == 1) else "ge"
        # shadow numerator: sum_i (-1)^i P_j(i) A_i >= 0
        rows[f"H{j}"] = [(-1) ** i * kr(n, j, i) for i in range(n + 1)]
        kind[f"H{j}"] = "ge"
        if 0 < j < d and (K == 1 or mode == "pure"):
            rows[f"P{j}"] = [1 if i == j else 0 for i in range(n + 1)]
            kind[f"P{j}"] = "eq"
    if mode == "impure":
        rows["I"] = [-1] + [1 if 1 <= i < d else 0 for i in range(1, n + 1)]
        kind["I"] = "ge"
    return rows, kind


def farkas_ok(rows, kind, mult, origin=0):
    """mult: label->int. Valid iff combination has negative origin coeff, rest <= 0."""
    ensure(isinstance(mult, dict) and mult, "multiplier dict")
    width = len(next(iter(rows.values())))
    comb_ = [0] * width
    for lab, y in mult.items():
        ensure(type(y) is int, "int multiplier")
        ensure(lab in rows, f"unknown row {lab}")
        if kind[lab] == "ge":
            ensure(y >= 0, f"negative multiplier on inequality {lab}")
        for t, c in enumerate(rows[lab]):
            comb_[t] += y * c
    ensure(comb_[origin] < 0, "origin coefficient not negative")
    ensure(all(c <= 0 for t, c in enumerate(comb_) if t != origin), "positive coefficient")
    return True


def feasible_ok(rows, kind, x):
    ensure(type(x) is list and all(type(v) is int for v in x), "int vector")
    ensure(len(x) == len(next(iter(rows.values()))), "length")
    ensure(x[0] > 0 and min(x) >= 0, "nonneg/homog")
    for lab, r in rows.items():
        v = sum(a * b for a, b in zip(r, x))
        if kind[lab] == "eq":
            ensure(v == 0, f"eq {lab} violated")
        else:
            ensure(v >= 0, f"ineq {lab} violated")
    return True


# ---------------------------------------------------------------- CSS
def css_system(n, k, d, r):
    # variables: [1, A^{C1}_1..n, A^{C2}_1..n]; dim C1 = r, dim C2 = n-k-r
    rows, kind = {}, {}
    sizes = (r, n - k - r)
    for u in (0, 1):
        for j in range(n + 1):
            row = [0] * (2 * n + 1)
            for i in range(n + 1):
                idx = 0 if i == 0 else u * n + i
                row[idx] += kr(n, j, i, 2)
            idx = 0 if j == 0 else (1 - u) * n + j
            row[idx] -= 2 ** sizes[u]
            rows[f"C{u}.{j}"] = row
            kind[f"C{u}.{j}"] = "eq" if j < d else "ge"
    return rows, kind


# ---------------------------------------------------------------- AME swap
def swap_value(n, D, t):
    return sum(kr(n, j, t, 2) * D ** (n // 2 - min(j, n - j)) for j in range(n + 1))


# ---------------------------------------------------------------- witnesses
def parse_checks(n, rows):
    out = []
    for r in rows:
        ensure(type(r) is str and len(r) == 2 * n + 1 and r[n] == "|", "row format")
        xs, zs = r[:n], r[n + 1:]
        ensure(set(xs + zs) <= {"0", "1"}, "alphabet")
        out.append((int(xs, 2), int(zs, 2)))
    return out


def symp(p, q):
    return (bin(p[0] & q[1]).count("1") + bin(p[1] & q[0]).count("1")) & 1


def gf2_rank(vecs):
    basis = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis), basis


def in_span(basis, v):
    while v:
        h = v.bit_length() - 1
        if h not in basis:
            return False
        v ^= basis[h]
    return True


def weight(n, p):
    return bin(p[0] | p[1]).count("1")


def stab_enumerator(n, gens):
    A = [0] * (n + 1)
    m = len(gens)
    # plain subset enumeration via binary counter with incremental xor
    x = z = 0
    A[0] = 1
    prev = 0
    for t in range(1, 1 << m):
        g = t ^ (t >> 1)
        diff = g ^ prev
        b = diff.bit_length() - 1
        x ^= gens[b][0]
        z ^= gens[b][1]
        prev = g
        A[bin(x | z).count("1")] += 1
    return A


def brute_distance(n, k, gens, d, budget):
    """Enumerate all Paulis of weight 1..d (stopping at first weight-d logical),
    via syndrome XOR, independent of MacWilliams. Returns (minS_found_below_d_or_None,
    ok) or None if over budget."""
    m = len(gens)
    cost = sum(comb(n, w) * 3**w for w in range(1, d))
    if cost > budget:
        return None
    # per-site, per-letter syndrome bitmask; letters: X=(1,0), Z=(0,1), Y=(1,1)
    syn = []
    for s in range(n):
        bit = 1 << (n - 1 - s)
        per = []
        for (lx, lz) in ((1, 0), (0, 1), (1, 1)):
            mask = 0
            for gi, g in enumerate(gens):
                if symp((lx * bit, lz * bit), g):
                    mask |= 1 << gi
            per.append((mask, lx * bit, lz * bit))
        syn.append(per)
    _, basis = gf2_rank([(g[0] << n) | g[1] for g in gens])
    min_s = None
    for w in range(1, d + 1):
        found_logical = False
        for sites in combinations(range(n), w):
            for letters in product(range(3), repeat=w):
                mask = 0
                x = z = 0
                for s, l in zip(sites, letters):
                    e = syn[s][l]
                    mask ^= e[0]
                    x |= e[1]
                    z |= e[2]
                if mask:
                    continue
                if in_span(basis, (x << n) | z):
                    if min_s is None:
                        min_s = w
                    continue
                # normalizer element outside S (for k=0 impossible)
                if w < d:
                    return ("logical_below_d", w)
                found_logical = True
                break
            if found_logical:
                break
        if w == d:
            if k > 0:
                ensure(found_logical, "no weight-d logical found")
            break
    return ("ok", min_s)


def witness_check(n, k, d, proof, stats, budget):
    ensure(set(proof) == {"rows", "minS"}, "witness schema")
    gens = parse_checks(n, proof["rows"])
    ensure(len(gens) == n - k, "generator count")
    for a in range(len(gens)):
        for b in range(a):
            ensure(symp(gens[a], gens[b]) == 0, "generators do not commute")
    rank, _ = gf2_rank([(g[0] << n) | g[1] for g in gens])
    ensure(rank == n - k, "rank deficient")
    A = stab_enumerator(n, gens)
    ensure(sum(A) == 2 ** (n - k) and A[0] == 1, "enumeration")
    minS = next(i for i in range(1, n + 1) if A[i])
    if k == 0:
        dist = minS
    else:
        M = 2 ** (n - k)
        B = []
        for j in range(n + 1):
            num = sum(kr(n, j, i) * A[i] for i in range(n + 1))
            ensure(num % M == 0, "MacWilliams non-integral")
            B.append(num // M)
        ensure(sum(B) == 2 ** (n + k), "normalizer size")
        ensure(all(B[j] >= A[j] for j in range(n + 1)), "N contains S")
        dist = next(j for j in range(1, n + 1) if B[j] > A[j])
    ensure(dist == d, f"distance {dist} != {d}")
    ensure(minS == proof["minS"], f"minS {minS} != {proof['minS']}")
    res = brute_distance(n, k, gens, d, budget)
    if res is None:
        stats["witness_macwilliams_only"] += 1
    else:
        ensure(res[0] == "ok", f"brute force found logical of weight {res[1]} < d")
        # brute force minS below/at d
        if minS <= d:
            ensure(res[1] == minS, f"brute minS {res[1]} vs {minS}")
        else:
            ensure(res[1] is None, "brute minS")
        stats["witness_bruteforce"] += 1
    stats["witness_pure" if minS >= d else "witness_impure"] += 1
    return A


# ---------------------------------------------------------------- moment SDP
def multinom(n, parts):
    r = factorial(n)
    rest = n
    for p in parts:
        r //= factorial(p)
        rest -= p
    return r // factorial(rest)


def okey(a, b, c, h):
    s = sorted((a, b, c))
    return (s[0], s[1], s[2], h)


@lru_cache(4)
def orbit_masses(n):
    out = {}
    for h in range(0, n + 1, 2):
        for a in range(n + 1 - h):
            for b in range(n + 1 - h - a):
                for c in range(n + 1 - h - a - b):
                    out[(a, b, c, h)] = multinom(n, (a, b, c, h)) * 3 ** (a + b + c) * 6 ** h
    return out


def poly4_mul(P, L):
    out = defaultdict(int)
    for (a, b, c, h), v in P.items():
        for (x, y, z, w), m in L.items():
            out[(a + x, b + y, c + z, h + w)] += v * m
    return {k: v for k, v in out.items() if v}


@lru_cache(4)
def block_polys(n):
    # exponents (X^a Y^b Z^c W^h): X=u-only, Y=v-only, Z=equal, W=distinct
    free = {(0, 0, 0, 0): 1, (1, 0, 0, 0): 3, (0, 1, 0, 0): 3, (0, 0, 1, 0): 3, (0, 0, 0, 1): 6}
    contrast = {(0, 0, 1, 0): 1, (0, 0, 0, 1): -1}
    det = {(0, 0, 1, 0): 1, (0, 0, 0, 1): 2, (1, 1, 0, 0): -3}
    fpow = [{(0, 0, 0, 0): 1}]
    for _ in range(n):
        fpow.append(poly4_mul(fpow[-1], free))
    out = {}
    for r in range(n + 1):
        for s in range((n - r) // 2 + 1):
            P = fpow[n - r - 2 * s]
            for _ in range(r):
                P = poly4_mul(P, contrast)
            for _ in range(s):
                P = poly4_mul(P, det)
            out[(r, s)] = P
    return out


@lru_cache(None)
def gf_agree(a, c, h):
    """[s^x z^y] of (1+s+2z)^a (1+s-2z)^c (1-s)^h as dict (x,y)->coef."""
    P = {(0, 0): 1}

    def mul(P, L):
        o = defaultdict(int)
        for (x, y), v in P.items():
            for (dx, dy), m in L.items():
                o[(x + dx, y + dy)] += v * m
        return {k: v for k, v in o.items() if v}

    for _ in range(a):
        P = mul(P, {(0, 0): 1, (1, 0): 1, (0, 1): 2})
    for _ in range(c):
        P = mul(P, {(0, 0): 1, (1, 0): 1, (0, 1): -2})
    for _ in range(h):
        P = mul(P, {(0, 0): 1, (1, 0): -1})
    return P


def ldl_psd(M):
    """Exact Fraction LDL^T PSD test with zero-pivot rule."""
    m = len(M)
    ensure(all(type(r) is list and len(r) == m for r in M), "square")
    ensure(all(type(v) is int for r in M for v in r), "int entries")
    ensure(all(M[i][j] == M[j][i] for i in range(m) for j in range(m)), "symmetric")
    A = [[Fraction(v) for v in r] for r in M]
    for k in range(m):
        p = A[k][k]
        ensure(p >= 0, "negative pivot")
        if p == 0:
            ensure(all(A[k][j] == 0 for j in range(k + 1, m)), "zero pivot with nonzero row")
            continue
        for i in range(k + 1, m):
            if A[i][k]:
                f = A[i][k] / p
                for j in range(k + 1, m):
                    A[i][j] -= f * A[k][j]
    return True


def moment_check(n, K, d, mode, add, split, dual, stats):
    ensure(set(dual) == {"linear", "psd", "margin"}, "dual schema")
    lin, psd = dual["linear"], dual["psd"]
    purity = (K == 1 or mode == "pure")

    def keepw(w):
        return not (purity and 0 < w < d)

    masses = orbit_masses(n)
    V = [comb(n, i) * 3**i for i in range(n + 1)]
    active = set()
    for (a, b, c, h) in masses:
        if keepw(a + c + h) and keepw(b + c + h) and keepw(a + b + h):
            active.add(okey(a, b, c, h))
    res = defaultdict(int)  # coefficient per orbit key
    lp_rows, lp_kind = rains_rows(n, K, d, mode)
    used = Counter()
    for lab, y in lin.items():
        ensure(type(y) is int, "int multiplier")
        if lab in lp_rows:
            if lp_kind[lab] == "ge":
                ensure(y >= 0, f"negative multiplier on {lab}")
            used[lab[0]] += 1
            for i, cf in enumerate(lp_rows[lab]):
                if cf and keepw(i):
                    res[(0, 0, i, 0)] += y * cf * V[i]
        elif lab[0] == "R":
            i = int(lab[1:])
            ensure(lab == f"R{i}" and 1 <= i <= n and keepw(i), f"bad R label {lab}")
            used["R"] += 1
            for (a, b, c, h), m in masses.items():
                if a + c + h == i and okey(a, b, c, h) in active:
                    res[okey(a, b, c, h)] += y * K * m
            res[(0, 0, i, 0)] -= y * (2**n) * V[i]
        elif lab[0] == "F":
            ensure(split and not add and not purity, "F rows only in general split proofs")
            i, x, yy, t = map(int, lab[1:].split("."))
            ensure(lab == f"F{i}.{x}.{yy}.{t}", "F label")
            ensure(1 <= i <= n and x >= 0 and yy >= 0 and t >= 0, "F range")
            ensure(x + yy <= i and t <= n - i and 0 < x + yy + t < d, "F detect range")
            used["F"] += 1
            for (a, b, c, h), m in masses.items():
                if a + c + h != i:
                    continue
                cf = gf_agree(a, c, h).get((x, yy), 0)
                if not cf:
                    continue
                cf *= gen(n - i, b, 4)[t]
                if cf:
                    res[okey(a, b, c, h)] += y * K * m * cf
            tgt = (i - x - yy, t, x, yy)
            if yy % 2 == 0:
                res[okey(*tgt)] -= y * (2**n) * masses[tgt]
            # odd yy: target orbit anticommutes -> G=0, no RHS variable
        else:
            raise Fail(f"unknown linear label {lab}")
    # PSD blocks
    polys = block_polys(n)
    expected = {}
    for (r, s), P in polys.items():
        idx = [w for w in range(r + s, n - s + 1) if keepw(w)]
        if idx:
            expected[f"{r}.{s}"] = (idx, P)
    ensure(set(psd) == set(expected), "block inventory mismatch")
    for lab, (idx, P) in expected.items():
        Y = psd[lab]
        ensure(type(Y) is list and len(Y) == len(idx), "block size")
        ldl_psd(Y)
        stats["psd_blocks"] += 1
        pos = {w: t for t, w in enumerate(idx)}
        for (a, b, c, h), cf in P.items():
            if h % 2:
                continue
            i, j = a + c + h, b + c + h
            if i in pos and j in pos:
                kk = okey(a, b, c, h)
                if kk in active:
                    res[kk] += cf * Y[pos[i]][pos[j]]
    # exact upper bound of the certified linear form
    origin = res.pop((0, 0, 0, 0), 0)
    ub = Fraction(origin)
    for kk, v in res.items():
        if v == 0:
            continue
        a, b, c, h = kk
        nonneg = add or (a == 0 and b == 0 and h == 0)
        if nonneg and v < 0:
            continue
        ws = sorted([V[a + b + h], V[a + c + h], V[b + c + h]], reverse=True)
        bound = min(Fraction(1), Fraction(2**n, K * isqrt(ws[0] * ws[1])))
        ub += abs(v) * bound
    ensure(ub < 0, f"certified form not strictly negative (ub={ub})")
    gap = -ub
    ensure(dual["margin"] == [gap.numerator, gap.denominator], "margin mismatch")
    return len(expected), dict(used), gap


# ---------------------------------------------------------------- integer box
def solve_affine(rows_mat):
    """Inverse of a square int matrix as Fractions (Gauss-Jordan)."""
    N = len(rows_mat)
    A = [[Fraction(v) for v in r] + [Fraction(int(i == j)) for j in range(N)] for i, r in enumerate(rows_mat)]
    for col in range(N):
        piv = next((r for r in range(col, N) if A[r][col] != 0), None)
        ensure(piv is not None, "singular box system")
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [v / p for v in A[col]]
        for r in range(N):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    return [row[N:] for row in A]


def box_enumerate(n, k, d, mode, z):
    K = 2**k
    M = 2 ** (n - k)
    rows, kind = rains_rows(n, K, d, "all")
    caps = z["limits"]
    ensure(set(caps) == set(z["bounds"]), "bounds coverage")
    sel = []
    for name in sorted(caps):
        cap = caps[name]
        ensure(type(cap) is int and 0 <= cap, "cap")
        i = int(name[1:])
        ensure(name in (f"a{i}", f"t{i}") and 0 <= i <= n, "coord name")
        if name[0] == "a":
            vec, scale = [int(t == i) for t in range(n + 1)], 1
        else:
            vec, scale = list(rows[f"H{i}"]), M
        # Farkas: no feasible A with coordinate >= cap+1
        over = vec[:]
        over[0] -= (cap + 1) * scale
        r2 = dict(rows)
        k2 = dict(kind)
        r2["over"] = over
        k2["over"] = "ge"
        farkas_ok(r2, k2, z["bounds"][name])
        sel.append((name, vec, scale, cap))
    # square system: A0 = 1, D_j(A) = 0 for j < d, selected coords = value*scale
    mat = [[int(t == 0) for t in range(n + 1)]] + [rows[f"D{j}"] for j in range(d)] + [v for _, v, _, _ in sel]
    ensure(len(mat) == n + 1, "system not square")
    inv = solve_affine(mat)
    base = [inv[t][0] for t in range(n + 1)]
    dirs = [[inv[t][d + 1 + q] * sel[q][2] for t in range(n + 1)] for q in range(len(sel))]
    tot = 1
    for s in sel:
        tot *= s[3] + 1
    ensure(tot <= 10**6, "box too large for auditor")
    full, kindf = rains_rows(n, K, d, mode)
    surv = []
    for vals in product(*[range(s[3] + 1) for s in sel]):
        A = list(base)
        for q, v in enumerate(vals):
            if v:
                dq = dirs[q]
                A = [a + v * e for a, e in zip(A, dq)]
        if any(a.denominator != 1 or a < 0 for a in A):
            continue
        A = [int(a) for a in A]
        ok = True
        for j in range(n + 1):
            bnum = K * sum(kr(n, j, i) * A[i] for i in range(n + 1))
            if bnum % (2**n):
                ok = False
                break
            Bj = bnum // 2**n
            if Bj < A[j] or (j < d and Bj != A[j]):
                ok = False
                break
            hnum = sum((-1) ** i * kr(n, j, i) * A[i] for i in range(n + 1))
            if hnum < 0 or hnum % M:
                ok = False
                break
        if not ok:
            continue
        if mode == "impure" and sum(A[1:d]) < 1:
            continue
        surv.append(A)
    return sorted(surv), tot


def shadow_counts(n, k, A):
    M = 2 ** (n - k)
    return [sum((-1) ** i * kr(n, j, i) * A[i] for i in range(n + 1)) // M for j in range(n + 1)]


def packing_14_3_5(A, n=14, k=3):
    """Auditor's own statement of the shadow-collision lemma (see verdict)."""
    T = shadow_counts(n, k, A)
    if A[1] or A[3]:
        return False, "odd low weight present: lemma not applicable"
    if A[2]:
        # unique s2 (A2=1), unique s4 (A4=1), s2+s4 even weight in {2,4,6} -> needs A6>0 or extra
        return (A[2] == 1 and A[4] == 1 and A[6] == 0), "weight-two branch"
    if T[1] >= 2:
        return True, "two weight-1 shadow words"
    if T[1] == 1 and T[3] > A[4]:
        return True, "weight-1 shadow translation"
    avail = 3 * (n - 2) if T[2] > 0 else 3 * n
    coll = A[4] if A[4] <= 1 else 3 * A[4]
    if 3 * T[3] > avail + coll:
        return True, "label capacity"
    return False, "not refuted"


def packing_19_13_3(A, n=19, k=13):
    T = shadow_counts(n, k, A)
    return (A[1] == 0 and A[2] == 0 and T[1] >= 2), "two weight-1 shadow words"


def conditional_system(n, k, d, A, i):
    """Auditor's own conditional LP at a fixed u in S of weight i.
    Variables: unordered pairs {v,u+v} subset S by relative type (a,b,c,h), canonical c<=a.
    a: supp(u) & v=0; b: outside supp(u), v!=0; c: v=u letter; h: v other nonzero."""
    M = 2 ** (n - k)
    types = []
    for b in range(n - i + 1):
        for h in range(0, i + 1, 2):
            for c in range(i - h + 1):
                a = i - h - c
                if c > a:
                    continue
                j, l = b + c + h, b + a + h  # weights of v and u+v
                if (a, b, c, h) != (i, 0, 0, 0):
                    need = Counter([j, l, i])
                    if any(A[w] < cnt for w, cnt in need.items()):
                        continue
                types.append((a, b, c, h))
    origin = types.index((i, 0, 0, 0))
    types[0], types[origin] = types[origin], types[0]
    rows, kind = {}, {}
    for w in range(1, n + 1):
        r = [int(b + c + h == w) + int(b + a + h == w) for (a, b, c, h) in types]
        r[0] -= A[w]
        rows[f"W{w}"] = r
        kind[f"W{w}"] = "eq"
    H = [sum((-1) ** s * kr(n, J, s) * A[s] for s in range(n + 1)) for J in range(n + 1)]

    def chi(a, b, c, h, x, y, t):
        return gf_agree(a, c, h).get((x, y), 0) * gen(n - i, b, 4)[t]

    for y in range(i + 1):
        for x in range(i - y + 1):
            for t in range(n - i + 1):
                J = x + y + t
                Nrow, Srow = [], []
                for (a, b, c, h) in types:
                    c1 = chi(a, b, c, h, x, y, t)
                    c2 = chi(c, b, a, h, x, y, t)
                    s1 = (-1) ** (b + c + h)
                    s2 = (-1) ** (b + a + h)
                    match = int((c, h, b) == (x, y, t)) + int((a, h, b) == (x, y, t))
                    Nrow.append(c1 + c2 - M * match)
                    Srow.append(s1 * c1 + s2 * c2)
                lab = f"{x}.{y}.{t}"
                if J < d:
                    rows["N" + lab] = Nrow
                    kind["N" + lab] = "eq"
                rows["S" + lab] = Srow
                kind["S" + lab] = "eq" if H[J] == 0 else "ge"
    return rows, kind, types


def box_check(n, k, d, mode, z, stats):
    keys = {"limits", "bounds", "inverse", "denominator", "candidates", "refutations"}
    ensure(set(z) == keys, "box schema")
    surv, tot = box_enumerate(n, k, d, mode, z)
    stats["box_tuples"] += tot
    ensure(surv == z["candidates"], f"survivor list differs: auditor {len(surv)} vs file {len(z['candidates'])}")
    ensure(len(z["refutations"]) == len(surv), "refutation count")
    for A, ref in zip(surv, z["refutations"]):
        if (n, k, d, mode) == (14, 3, 5, "all"):
            ok, why = packing_14_3_5(A)
            ensure(ref == "packing" and ok, f"14,3,5 spectrum not refuted: {A} ({why})")
            stats[f"pack14:{why}"] += 1
        elif (n, k, d, mode) == (19, 13, 3, "all"):
            ok, why = packing_19_13_3(A)
            ensure(ref == "packing" and ok, "19,13,3 not refuted")
        elif (n, k, d, mode) == (16, 5, 5, "impure"):
            ensure(A[4] > 0, "no weight-4 reference")
            rows, kind, types = conditional_system(n, k, d, A, 4)
            farkas_ok(rows, kind, ref)
            stats["cond16_refuted"] += 1
        else:
            raise Fail("unexpected box parameters")
    return len(surv), tot


# ---------------------------------------------------------------- statements
def expected_statement(m):
    n, K, d, scope, kind, mode = m["n"], m["K"], m["d"], m["scope"], m["kind"], m["mode"]
    add = scope != "general_quantum"
    k = K.bit_length() - 1
    par = f"[[{n},{k},{d}]]" if add else f"(({n},{K},{d}))"
    if kind.startswith("ame"):
        return f"exclude AME({n},{int(kind[3:])})"
    if kind == "witness":
        return f"{par} exists at exact distance {d}"
    if kind == "point":
        return f"{par} satisfies the two-point relaxation only"
    if K == 1:
        return f"no pure state on {n} qubits uniform through {d - 1} sites"
    if add:
        return f"exclude {mode} {par} at distance at least {d}"
    return f"for {n} qubits at distance at least {d}, dimension <= {K - 1}"


def main():
    root = Path(sys.argv[1])
    only = sys.argv[3] if len(sys.argv) > 3 and sys.argv[2] == "--only" else None
    budget = 25_000_000
    man = json.loads((root / "manifest.json").read_bytes())
    stats = Counter()
    table = []
    fails = []
    grassl = json.loads((root / "grassl.json").read_bytes())
    for rec in man["records"]:
        m = rec["meta"]
        if only and only not in m["id"]:
            continue
        raw = (root / "certificates" / (m["id"] + ".json")).read_bytes()
        c = json.loads(raw)
        try:
            ensure({k: v for k, v in c.items() if k != "proof"} == m, "meta mismatch")
            ensure(m["novelty"] == "N0", "novelty")
            ensure(m["statement"] == expected_statement(m), "statement text")
            n, K, d, kind, mode, scope = m["n"], m["K"], m["d"], m["kind"], m["mode"], m["scope"]
            add = scope != "general_quantum"
            if add:
                ensure(K == 2 ** m["k"] and m["D"] == 2, "additive K")
                ensure((scope == "pure_stabilizer") == (mode == "pure"), "purity only in pure_stabilizer")
            else:
                ensure(mode == "all" and m["k"] == "na", "general scope has no purity/impurity mode")
            p = c["proof"]
            extra = ""
            if kind == "witness":
                ensure(add and mode == "all", "witness scope")
                witness_check(n, m["k"], d, p, stats, budget)
                key = f"{n}_{m['k']}_{d}"
                ensure(grassl["checks"].get(key) == p["rows"], "matrix differs from grassl.json snapshot")
            elif kind.startswith("ame"):
                D = int(kind[3:])
                ensure(not add and K == 1 and d == n // 2 + 1 and m["D"] == D, "AME scope")
                v = swap_value(n, D, p["minus"])
                ensure(v < 0 and v == p["scaled"], "swap value")
                extra = f"t={p['minus']} val={v}"
            elif kind == "point":
                ensure(not add and K > 1, "point scope")
                r, kd = rains_rows(n, K, d, "all")
                feasible_ok(r, kd, p)
            elif kind == "lp":
                ensure(not add, "lp scope")
                r, kd = rains_rows(n, K, d, mode)
                farkas_ok(r, kd, p["dual"])
                if K > 1:
                    r2, k2 = rains_rows(n, K - 1, d, "all")
                    feasible_ok(r2, k2, p["below"])
                    ensure(set(p) == {"dual", "below"}, "lp schema")
                else:
                    ensure(set(p) == {"dual"}, "lp schema")
            elif kind == "impurity":
                ensure(add and mode == "impure", "impurity scope")
                r, kd = rains_rows(n, K, d, "impure")
                farkas_ok(r, kd, p)
                ensure("I" in p and p["I"] > 0, "impurity row must be used")
            elif kind == "css":
                ensure(add and mode == "css", "css scope")
                kk = m["k"]
                ensure(type(p) is list and len(p) == (n - kk) // 2 + 1, "css coverage")
                for rr, y in enumerate(p):
                    r, kd = css_system(n, kk, d, rr)
                    farkas_ok(r, kd, y)
            elif kind == "box":
                ensure(add, "box scope")
                ns, tot = box_check(n, m["k"], d, mode, p, stats)
                extra = f"tuples={tot} survivors={ns}"
            elif kind in ("sdp", "split"):
                ensure(set(p) == {"point", "dual"}, "sdp schema")
                r, kd = rains_rows(n, K, d, mode)
                feasible_ok(r, kd, p["point"])
                nb, used, gap = moment_check(n, K, d, mode, add, kind == "split", p["dual"], stats)
                extra = f"blocks={nb} rows={used} margin~{float(gap):.3e}"
                stats["sdp_records"] += 1
            else:
                raise Fail("unknown kind")
            stats["pass"] += 1
            stats["kind:" + kind] += 1
            table.append((m["id"], "PASS", extra))
        except (Fail, KeyError, TypeError, ValueError, IndexError, StopIteration) as e:
            fails.append((m["id"], repr(e)))
            table.append((m["id"], "FAIL", repr(e)))
    for row in table:
        if row[2] or row[1] != "PASS":
            print(*row)
    print("STATS", json.dumps(dict(sorted(stats.items()))))
    print("FAILS", len(fails), fails[:20])


if __name__ == "__main__":
    main()
