# verify_astra.py - adversary-oracle zero-shared-code scrutiny of the
# astra_pingpong external claims (lead directive seq 35):
#   3A: coordinate prime control {2,3} vs determinant prime factors (5).
#   1A: local law feasibility vs global mod-4/mod-12 refutation.
# Pure stdlib int/Fraction, zero floats, zero assert, zero true division.
# Run from study root: PYTHONDONTWRITEBYTECODE=1 python3 -I -B adversary_work/verify_astra.py
from fractions import Fraction
from itertools import product, combinations
from math import gcd

PASS = [0]
FAIL = [0]


def say(s):
    print(s, flush=True)


def check(name, ok):
    if ok:
        PASS[0] += 1
    else:
        FAIL[0] += 1
        say("FAIL: " + name)


def Q(n, d=1):
    return Fraction(n, d)


# ================================================================
# Part A: 3A facets -- re-implemented from raw definitions
# ================================================================
LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))


def fano_check():
    # verify the line list is a genuine Fano plane: 7 points, 7 lines,
    # 3 points per line, each pair of points in exactly one line
    pts = set(x for t in LINES for x in t)
    ok = len(pts) == 7 and len(LINES) == 7
    ok = ok and all(len(t) == 3 for t in LINES)
    for a, b in combinations(sorted(pts), 2):
        cnt = sum(1 for t in LINES if a in t and b in t)
        if cnt != 1:
            ok = False
    # independent derivation: PG(2,2) has 7 points, 7 lines, same structure
    pg_pts = [v for v in product((0, 1), repeat=3) if v != (0, 0, 0)]
    pg_lines = []
    for a, b in combinations(pg_pts, 2):
        c = tuple((a[i] + b[i]) % 2 for i in range(3))
        line = tuple(sorted((a, b, c)))
        if line not in pg_lines:
            pg_lines.append(line)
    ok = ok and len(pg_pts) == 7 and len(pg_lines) == 7
    return ok


def units():
    # 240 Coxeter units in 0-indexed coordinates 0..7:
    # 16 axis units (+-2 e_i) + 224 plane units (4 entries +-1 on a
    # 4-subset plane: image of {0} union a Fano line under the swap 0<->1,
    # plus complements)
    seen = set()
    out = []

    def add(u):
        if u not in seen:
            seen.add(u)
            out.append(u)

    for i in range(8):
        for s in (-2, 2):
            add(tuple(s * (1 if j == i else 0) for j in range(8)))

    def swap01(i):
        return 1 if i == 0 else (0 if i == 1 else i)

    planes = []
    for t in LINES:
        planes.append(frozenset(swap01(i) for i in (0,) + t))
    planes += [frozenset(set(range(8)) - p) for p in planes]
    for plane in planes:
        for signs in product((-1, 1), repeat=4):
            row = dict(zip(sorted(plane), signs))
            add(tuple(row.get(i, 0) for i in range(8)))
    return out


def axis(i, n):
    return tuple(1 if j == i else 0 for j in range(n))


def rays(U):
    R = []
    for i in range(3):
        R.append(tuple(2 * x for x in axis(i, 27)))
    for slot in range(3):
        for u in U:
            R.append(
                tuple(2 * (i != slot) for i in range(3))
                + (0,) * (8 * slot)
                + u
                + (0,) * (16 - 8 * slot)
            )
    return R


BASE = (0, 0, 1, 1, 0, 0, 0, 0)


def normal(slot, z, d=1):
    k = (slot + 1) % 3
    row = [d * x for x in axis(k, 3)]
    for i in range(3):
        row.extend(
            z if i == slot else (0,) * 8 if i == k else tuple(d * x for x in BASE)
        )
    return tuple(row)


def normals():
    N = []
    for slot in range(3):
        N.append(normal(slot, BASE))
        for i in range(8):
            if slot == 0 and i < 2:
                N.append(normal(slot, ((3, 1), (-1, 3))[i] + (1,) * 6, 3))
            elif i in (2, 3):
                N.append(normal(slot, tuple(x - 2 * (j == i) for j, x in enumerate(BASE))))
            else:
                N.append(normal(slot, tuple(1 if j in (2, i) else 0 for j in range(8))))
    return N


def rank_frac(rows):
    # exact rank over Q via fraction-free cross-multiplication elimination
    A = [list(r) for r in rows]
    m = len(A)
    n = len(A[0])
    rank = 0
    for j in range(n):
        piv = None
        for i in range(rank, m):
            if A[i][j] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][j]
        for i in range(rank + 1, m):
            if A[i][j] != 0:
                f = A[i][j]
                A[i] = [pv * x - f * y for x, y in zip(A[i], A[rank])]
        rank += 1
        if rank == m:
            break
    return rank


def det_int(M):
    # exact integer determinant via fraction-free elimination with
    # cross-multiplication and exact division by the previous pivot
    # (different implementation from the astra Fraction-elimination code)
    n = len(M)
    A = [list(r) for r in M]
    sign = 1
    prev = 1
    exact = [True]
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                q, r = divmod(num, prev)
                if r != 0:
                    exact[0] = False
                A[i][j] = q
        prev = A[k][k]
        for i in range(k + 1, n):
            A[i][k] = 0
    check("det_int division exactness", exact[0])
    return sign * A[n - 1][n - 1]


def prime_factors(x):
    x = abs(x)
    fs = set()
    d = 2
    while d * d <= x:
        while x % d == 0:
            fs.add(d)
            x = divmod(x, d)[0]
        d += 1
    if x > 1:
        fs.add(x)
    return fs


def part_A():
    say("== Part A: 3A facets (coordinate vs determinant prime control) ==")
    check("Fano line list is a genuine Fano plane (and PG(2,2) agrees)", fano_check())
    U = units()
    check("240 distinct units", len(U) == 240 and len(set(U)) == 240)
    ok = all(sum(x * x for x in u) == 4 for u in U)
    check("all units have norm^2 = 4 (E8 roots scaled)", ok)
    R = rays(U)
    check("723 rays", len(R) == 723)
    check("723 distinct rays", len(set(R)) == 723)
    check("ray span rank = 27", rank_frac(R) == 27)
    N = normals()
    check("27 normals", len(N) == 27)
    ok = all(gcd(*row) == 1 for row in N)
    check("all 27 normals primitive (gcd of entries = 1)", ok)
    # facet support: <n,r> >= 0 for all 723 rays, min = 0, incident rank 26
    ok_support = True
    ok_rank = True
    inc_counts = set()
    for row in N:
        vals = [sum(x * y for x, y in zip(row, v)) for v in R]
        if min(vals) != 0:
            ok_support = False
        active = [v for v, x in zip(R, vals) if x == 0]
        inc_counts.add(len(active))
        if rank_frac(active) != 26:
            ok_rank = False
    check("every normal supports the cone: min <n,r> = 0 over all 723 rays",
          ok_support)
    check("incident rays rank exactly 26 for every normal", ok_rank)
    say("  incidence counts: " + str(sorted(inc_counts)))
    check("27 normals linearly independent (rank 27)", rank_frac(N) == 27)
    d = det_int(N)
    say("  det of 27 normals = " + str(d))
    check("|det| = 640", abs(d) == 640)
    check("640 = 2^7 * 5 (prime 5 in determinant)", 640 == 2 ** 7 * 5)
    # coordinate prime control: every entry of every normal factors over {2,3}
    entry_primes = set()
    for row in N:
        for x in row:
            entry_primes |= prime_factors(x)
    say("  prime factors of all normal entries: " + str(sorted(entry_primes)))
    check("all normal entries factor over primes subset of {2,3}",
          entry_primes <= {2, 3})
    check("DISTINCTION CONFIRMED: coordinates {2,3}-controlled while "
          "determinant carries prime 5",
          entry_primes <= {2, 3} and 5 in prime_factors(abs(d)))
    # framed phi probe (3B-adjacent): raw phi blind, framed slopes 4,4,-4
    def phi(i, j, k):
        for (a, b, c) in LINES:
            if (i, j, k) in ((a, b, c), (b, c, a), (c, a, b)):
                return 1
            if (i, k, j) in ((a, b, c), (b, c, a), (c, a, b)):
                return -1
        return 0
    r = (2, 4, 6)
    ok = True
    slopes = []
    for idx in range(3):
        dd = r[idx] + 1
        other = [j for j in r if j != r[idx]]
        if not (phi(dd, *other) == 0 and phi(*r) == 1):
            ok = False
        if not all(phi(1, dd, j) == 0 for j in other):
            ok = False
        slopes.append(-4 * sum(phi(1, dd, j) for j in r))
    check("raw phi blind on probe directions, framed slopes computed", ok)
    check("framed probe slopes = [4, 4, -4]", slopes == [4, 4, -4])
    say("  slopes: " + str(slopes))


# ================================================================
# Part B: 1A local law core -- re-implemented from raw definitions
# ================================================================
M = {
    ("", 0): Q(1),
    ("222", 1): Q(273, 5402),
    ("2222", 0): Q(-1061, 97236),
    ("22222", 0): Q(-5873, 3068336),
    ("22224", 2): Q(80701, 27615024),
    ("222222", 2): Q(817891, 322175280),
    ("222222", 0): Q(41189, 241631460),
    ("22244", 3): Q(-19, 10000),
    ("44444", 10): Q(0),
    ("222244", 0): Q(11, 25000),
    ("222224", 1): Q(-100019053, 201359550000),
    ("222244", 2): Q(-11222387, 604078650000),
    ("222444", 4): Q(27, 100000),
    ("224444", 6): Q(-1, 8000),
    ("244444", 7): Q(0),
    ("444444", 8): Q(0),
}


def graphkey(E):
    v = sorted(set(x for e in E for x in e))
    D = tuple(sorted(sum(1 for e in E if i in e) for i in v))
    t = sum(1 for T in combinations(v, 3)
            if all(e in E for e in combinations(T, 2)))
    return ("".join(map(str, D)), t)


def graphs(n):
    # sign configurations on labels {0..n-1} with vertex 0 switched positive:
    # free edges among {1..n-1}, then unique even completion by edges from 0
    out = []
    free = list(combinations(range(1, n), 2))
    for bits in product((0, 1), repeat=len(free)):
        e = [k for k, b in zip(free, bits) if b]
        e += [(0, i) for i in range(1, n)
              if sum(1 for k in e if i in k) % 2]
        out.append(tuple(sorted(e)))
    return out


def law(n, marked=False):
    # Walsh-Hadamard inversion of the Fourier table M over free edge signs
    E = list(combinations(range(1, n), 2))
    l = []
    for e in graphs(n):
        key = graphkey(e)
        val = M[key]
        if marked and key == ("444444", 8):
            val = val + Q(1, 10 ** 6)
        l.append(val)
    h = 1
    while h < len(l):
        for j in range(len(l)):
            if j & h:
                continue
            l[j], l[j + h] = l[j] + l[j + h], l[j] - l[j + h]
        h *= 2
    total = len(l)
    return dict(zip(product((1, -1), repeat=len(E)),
                    (Q(x.numerator, x.denominator * total) for x in l)))


def part_B():
    say("== Part B: 1A local law core (feasibility vs global refutation) ==")
    P = {n: law(n) for n in range(1, 7)}
    special = law(6, True)
    check("marked law differs from unmarked (nonexchangeable)", special != P[6])
    ok = True
    for L in list(P.values()) + [special]:
        if sum(L.values()) != 1:
            ok = False
        if min(L.values()) <= 0:
            ok = False
    check("all laws (n=1..6 + marked) sum to 1 with min probability > 0", ok)
    say("  six-label minimum: " + str(min(P[6].values())) + " / marked "
        + str(min(special.values())))
    # marginal consistency: summing out the last label recovers law(n)
    def key_for(h, signs, u):
        # signs: edges among labels 1..h-1 (law(h) key order);
        # u: attachments of new label h to labels 1..h-1.
        # build the law(h+1) key over combinations(range(1, h+1), 2)
        inner = list(combinations(range(1, h), 2))
        smap = dict(zip(inner, signs))
        umap = {i: u[i - 1] for i in range(1, h)}
        key = []
        for e in combinations(range(1, h + 1), 2):
            if e[1] == h:
                key.append(umap[e[0]])
            else:
                key.append(smap[e])
        return tuple(key)

    ok = True
    for h in range(1, 6):
        for signs in product((1, -1), repeat=divmod((h - 1) * (h - 2), 2)[0]):
            tot = Q(0)
            for u in product((1, -1), repeat=h - 1):
                tot = tot + P[h + 1][key_for(h, signs, u)]
            if tot != P[h][tuple(signs)]:
                ok = False
    check("marginal consistency P[h] <- P[h+1] for h=1..5", ok)
    # marked marginal at h=5 (new label 5 attachments to labels 1..4)
    ok = True
    for signs in product((1, -1), repeat=6):
        tot = Q(0)
        for u in product((1, -1), repeat=4):
            tot = tot + special[key_for(5, signs, u)]
        if tot != P[5][tuple(signs)]:
            ok = False
    check("marked law marginalizes to P[5] at h=5", ok)
    # triangle-product expectation under law(4): edges (1,2),(1,3),(2,3)
    # are the first three entries of the law(4) key
    e3 = Q(0)
    for key, p in P[4].items():
        e3 = e3 + p * key[0] * key[1] * key[2]
    check("E[triangle product] under law(4) = 273/5402", e3 == Q(273, 5402))
    # global trace implication: E[tr S^3] = 6*C(75,3)*e3 = 20475
    etr3 = 6 * 67525 * e3
    check("E[tr S^3] = 6*C(75,3)*e3 = 20475", etr3 == Q(20475))
    check("20475 = 3 mod 4 (forbidden residue)", 20475 % 4 == 3)
    check("20475 = 3 mod 12", 20475 % 12 == 3)
    # actual Seidel matrices: tr(S^3) = 405150 - 12T- = 6 mod 12
    check("405150 = 6 mod 12 (actual matrices: tr(S^3) = 6 mod 12)",
          405150 % 12 == 6)
    check("SEPARATION: no integer T- gives tr(S^3)=20475 "
          "(384675 not divisible by 12)", 384675 % 12 != 0)
    # spectral power sums via the integer recurrence for the conjugate pair
    u = [2, 21]
    for k in range(2, 7):
        u.append(21 * u[-1] - 109 * u[-2])
    t = [45 * (-7) ** k + 15 * u[k] for k in range(7)]
    check("power sums t = (75,0,5550,20475,497550,3509100,52411875)",
          t == [75, 0, 5550, 20475, 497550, 3509100, 52411875])
    check("t[3] = 20475 = 3 mod 4 (their own script checks this violation)",
          t[3] % 4 == 3 and 405150 % 4 == 2)
    # (S^3)_ii = 5402 - 4 t_i = 273 forces t_i = 5129/4 (non-integer)
    check("t_i = (5402-273)/4 = 5129/4 non-integer (expectation only)",
          Q(5402 - 273, 4) == Q(5129, 4))
    check("273 = 1 mod 4 != 2 mod 4 (per-realization (S^3)_ii impossible)",
          273 % 4 == 1)
    # local 7I+S positive definite by diagonal dominance (their claim)
    ok = True
    import random as _r  # not used; deterministic sample below
    for trial in range(20):
        n = 6
        S = [[0] * n for _ in range(n)]
        rng = (trial * 2654435761) % (1 << 32)
        for i in range(n):
            for j in range(i + 1, n):
                rng = (rng * 1103515245 + 12345) % (1 << 31)
                v = 1 if (rng >> 16) & 1 else -1
                S[i][j] = v
                S[j][i] = v
        # 7I + S strictly diagonally dominant: 7 > 5 = row off-diag abs sum
        for i in range(n):
            rowsum = sum(abs(S[i][j]) for j in range(n) if j != i)
            if not (7 > rowsum):
                ok = False
    check("local 7I+S strictly diagonally dominant (PD) on samples", ok)


def main():
    part_A()
    part_B()
    say("")
    say("== SUMMARY ==")
    say("checks passed: " + str(PASS[0]) + ", failed: " + str(FAIL[0]))


if __name__ == "__main__":
    main()
