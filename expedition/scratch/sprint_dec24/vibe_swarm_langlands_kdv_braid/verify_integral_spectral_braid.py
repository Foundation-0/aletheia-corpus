#!/usr/bin/env python3
"""Exact cross-pillar verification for the Integral Spectral Braid.

100% int/Fraction arithmetic. ZERO floats. ZERO bare asserts.
Tests finite consequences of the proofs in the report. Geometric inputs
are supplied by the source pillars.
  A: T^p-I valuation transfer (KdV cusp <-> I_n Kodaira monodromy)
  B: Brauer-Manin reciprocity (cubic Hilbert symbols at 2,3)
  C: Fermat d=35, p=2 mod-4 W_2 obstruction (Gauss sums over F_4096)
  D: Moving-leg filtration over Z/p^2Z (mod-p jet vs mod-p^2 Witt flags)
  F: Adversarial finite comparisons
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, gcd

counts = Counter()


def check(section, condition, *detail):
    if not condition:
        raise ValueError(section, detail)
    counts[section] += 1


# ---------------------------------------------------------------------------
# Exact matrix helpers over Z and Z/p^k (adapted from W2 unifier verifier)
# ---------------------------------------------------------------------------

def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b, mod):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) % mod for col in cols]
            for row in a]


def power(a, e, mod):
    out = identity(len(a))
    while e:
        if e & 1:
            out = multiply(out, a, mod)
        a = multiply(a, a, mod)
        e >>= 1
    return out


def minus_id(a):
    return [[x - int(i == j) for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def plus_id(a):
    return [[x + int(i == j) for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def valuation(x, p, cap):
    e = 0
    while e < cap and x % p == 0:
        x //= p
        e += 1
    return e


def smith(a, p, k):
    """Smith valuations of matrix a over Z/p^k via row elimination."""
    m = p ** k
    a = [row[:] for row in a]
    result = []
    while a:
        v, i, j = min((valuation(x, p, k), i, j)
                      for i, row in enumerate(a)
                      for j, x in enumerate(row))
        if v == k:
            return result + [k] * len(a)
        result.append(v)
        row = a.pop(i)
        inv = pow(row[j] // (p ** v), -1, m)
        for r in a:
            mult = (r[j] // (p ** v)) * inv
            r[:] = [(x - mult * y) % m for x, y in zip(r, row)]
            r.pop(j)
    return result


def nilpotent_jordan(n):
    """Single nilpotent Jordan block of size n (superdiagonal ones)."""
    return [[int(j == i + 1) for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# Section A: T^p - I valuation transfer (KdV cusp <-> I_n Kodaira)
# ---------------------------------------------------------------------------

def section_a():
    # --- A1: Short blocks 2 <= n <= p-2, translation lift ---
    # Theorem (W2 unifier §5): for a single unipotent Jordan block of size n
    # with 2 <= n <= p-2, at age p the Smith valuations of T^p - I are
    # (1, 1, ..., 1, 1 + v_p(det(T-I))) with n-1 ones.
    # For the translation lift T = I + N (N nilpotent), det(T-I) = det(N) = 0,
    # so v_p = infinity and the last valuation is capped at the precision.
    for p in (5, 7, 11):
        for n in range(2, p - 1):
            N = nilpotent_jordan(n)
            T = plus_id(N)
            cap = 6
            mod = p ** cap
            MpI = minus_id(power(T, p, mod))
            vals = smith(MpI, p, cap)
            # n-1 ones, last is cap (representing infinity)
            expected = [1] * (n - 1) + [cap]
            check("A1_short", vals == expected, p, n, vals, expected)

    # --- A1b: Short blocks with perturbed lift L = N + p^a * e_{n-1,0} ---
    # det(T-I) = det(L) = ±p^a, so last valuation = 1 + a.
    # NOTE: a >= 1 required so that L ≡ N mod p (residual stays nilpotent).
    for p, n in [(5, 3), (7, 3), (7, 5), (11, 4)]:
        for a in (1, 2, 3):
            N = nilpotent_jordan(n)
            L = [row[:] for row in N]
            L[n - 1][0] += p ** a
            T = plus_id(L)
            cap = 8
            mod = p ** cap
            MpI = minus_id(power(T, p, mod))
            vals = smith(MpI, p, cap)
            expected = [1] * (n - 1) + [min(cap, 1 + a)]
            check("A1_perturb", vals == expected, p, n, a, vals, expected)

    # --- A2: Age shift p^(1+j) adds j to each valuation ---
    for p, n in [(5, 3), (7, 3)]:
        N = nilpotent_jordan(n)
        T = plus_id(N)
        cap = 8
        for j in (0, 1, 2):
            age = p ** (1 + j)
            mod = p ** cap
            MpI = minus_id(power(T, age, mod))
            vals = smith(MpI, p, cap)
            expected = [min(cap, 1 + j)] * (n - 1) + [cap]
            check("A2_age", vals == expected, p, n, j, vals, expected)

    # --- A3: Boundary n = p — one perturbed lift with a drop ---
    # W2 unifier §6: at n=p, for L = N + p*e_{p-1,0}, one has L^p = pI and
    # (T^p-I)/p has unit constant term. ALL p Smith valuations are 1
    # despite v_p(det L) = 1. This is the boundary drop.
    for p in (3, 5, 7):
        n = p
        N = nilpotent_jordan(n)
        # Translation lift: T = I + N, det(T-I) = 0
        T_trans = plus_id(N)
        cap = 6
        mod = p ** cap
        MpI = minus_id(power(T_trans, p, mod))
        vals_trans = smith(MpI, p, cap)
        # For translation at n=p: n-1 ones and last = cap (infinity)
        expected_trans = [1] * (n - 1) + [cap]
        check("A3_trans", vals_trans == expected_trans, p, vals_trans)

        # Perturbed lift: L = N + p * e_{p-1,0}
        L = [row[:] for row in N]
        L[n - 1][0] += p
        T_pert = plus_id(L)
        MpI_pert = minus_id(power(T_pert, p, mod))
        vals_pert = smith(MpI_pert, p, cap)
        # At n=p boundary: ALL p valuations are 1 (the drop!)
        # This differs from the short-block formula which would give
        # (1,...,1, 1+v_p(det L)) = (1,...,1, 2).
        expected_pert = [1] * n
        check("A3_drop", vals_pert == expected_pert, p, vals_pert,
              expected_pert)
        # Verify this is genuinely different from the short-block prediction
        short_block_prediction = [1] * (n - 1) + [2]
        check("A3_differs", vals_pert != short_block_prediction, p,
              vals_pert, short_block_prediction)

    # --- A4: I_n multiplicative reduction monodromy ---
    # For I_m reduction (Tate curve), monodromy on H^1 is T = I + m*E_{12}
    # (a single size-2 unipotent Jordan block scaled by m).
    # At age p: T^p - I = p*m*E_{12} (since (I+mE12)^p = I + p*m*E12 mod p^2
    # for the 2x2 case where E12^2 = 0).
    # Smith valuations of [[0, p*m], [0, 0]]: (1+v_p(m), infinity).
    # Astra guardrail: "I_m always rank two T=I+mE12, sole finite valuation
    # 1+v_p(m) at age p."
    #
    # Test with CLOUD12 Kodaira values: m ∈ {1, 4, 8, 9, 13, 16, 18}
    # and various primes p (distinct from bad prime for tame interpretation).
    cloud12_m_values = (1, 4, 8, 9, 13, 16, 18)
    for p in (2, 3, 5, 7, 11, 13):
        for m in cloud12_m_values:
            T = [[1, m], [0, 1]]
            cap = 8
            mod = p ** cap
            MpI = minus_id(power(T, p, mod))
            vals = smith(MpI, p, cap)
            vm = valuation(m, p, cap)
            expected = sorted([min(cap, 1 + vm), cap])
            check("A4_In", vals == expected, p, m, vals, expected)
            # Verify T^p - I = p*m*E12 exactly (for 2x2 nilpotent E12)
            direct = [[0, p * m % mod], [0, 0]]
            check("A4_direct", MpI == direct, p, m, MpI, direct)
            # When p|m: E = (T^p-I)/p = m*E12 has E mod p = 0 (rank ZERO)
            if vm > 0:
                E = [[x // p % p for x in row] for row in MpI]
                rank_E = matrix_rank_mod(E, p)
                check("A4_Erank0", rank_E == 0, p, m, rank_E)

    # --- A5: Cross-pillar comparison — cusp conductor vs Kodaira type ---
    # KdV cusp (CLOUD2 Thm 13-14): spectral algebra R[z^2, z^{2g+1}],
    # conductor = (z^{2g}), defect E = (M^p-I)/p has Ann(im E) = (z^{2g}).
    # For g=1: conductor colength = 2, defect rank = 2.
    # I_n Kodaira (CLOUD12 §11): multiplicative reduction, monodromy is a
    # size-2 unipotent block. The minimal discriminant valuation at the bad place is n.
    #
    # The cusp translation and elliptic inertia have unipotent matrices.
    # Only the elliptic comparison here uses a Tate parameter.
    # But the Jordan block SIZES differ: KdV cusp has size 2g+1 >= 3,
    # I_n has size exactly 2. The valuation patterns are therefore
    # structurally different — this is a PARTIAL transfer, not an identity.

    # Verify KdV cusp defect rank = conductor colength = 2g
    for g in (1, 2):
        p = 2 * g + 3  # ensure p > 2g
        n = 2 * g + 1
        N = nilpotent_jordan(n)
        T = plus_id(N)
        k = 3
        mod = p ** k
        # E = (T^p - I) / p over Z/p^(k-1)
        MpI = minus_id(power(T, p, p ** (k + 1)))
        E = [[x // p % (p ** (k - 1)) for x in row] for row in MpI]
        # Rank of E modulo p should be 2g
        E_mod_p = [[x % p for x in row] for row in E]
        rank = matrix_rank_mod(E_mod_p, p)
        check("A5_cusp", rank == 2 * g, g, p, rank)

    # Verify I_n monodromy rank: T-I has rank 1 (single Jordan block size 2)
    for m in (1, 2, 3, 5):
        T = [[1, m], [0, 1]]
        TmI = minus_id(T)
        rank = matrix_rank_mod(TmI, 7)  # any prime not dividing m
        check("A5_In", rank == 1, m, rank)

    # Same short-block Smith list, different embedding outcomes.
    for c1 in (0, 5):
        L = [[0, 1, 0], [0, 0, 1], [0, -c1, 0]]
        vals = smith(minus_id(power(plus_id(L), 5, 5**4)), 5, 4)
        check("A5_same_smith", vals == [1, 1, 4], c1, vals)

    # --- A6: Intertwiner theorem (astra seq 5) ---
    # N1 sharp transfer: Every intertwiner B from I+mE12 to cusp I+N over
    # R=Z/p^k has columns (a·f0, b·f0 + m·a·f1), since NB = B·mE12.
    # Kernel ≥ p^min(k,v_p(m)) by projecting image to f1.
    # Faithful embedding iff p∤m. Over Z_p minimum index in bottom two
    # jets is p^v_p(m).
    #
    # We verify by enumerating 3x2 matrices B mod p^k satisfying
    # N·B = B·mE12, where N is the 3x3 nilpotent Jordan block (cusp side,
    # g=1) and mE12 is the 2x2 elliptic monodromy minus I.

    def enumerate_intertwiners(p, k, m):
        """Enumerate 3x2 matrices B over Z/p^k with N·B = B·mE12."""
        mod = p ** k
        N = nilpotent_jordan(3)  # 3x3 cusp nilpotent (g=1)
        mE12 = [[0, m], [0, 0]]  # 2x2 elliptic L = T-I
        results = []
        for entries in product(range(mod), repeat=6):
            B = [[entries[0], entries[1]],
                 [entries[2], entries[3]],
                 [entries[4], entries[5]]]
            # Compute N·B (3x3 · 3x2 = 3x2)
            NB = multiply(N, B, mod)
            # Compute B·mE12 (3x2 · 2x2 = 3x2)
            BmE = multiply(B, mE12, mod)
            if NB == BmE:
                results.append(B)
        return results

    # Test at p=3, k=1 (mod 3) for various m
    p, k = 3, 1
    mod = p ** k
    for m in (1, 2, 4, 8, 13, 16, 18):
        intertwiners = enumerate_intertwiners(p, k, m)
        # All intertwiners have columns (a·f0, b·f0 + m·a·f1)
        # i.e., B = [[a, b], [0, m*a], [0, 0]] mod p
        # Verify this column structure:
        for B in intertwiners:
            a = B[0][0]
            b = B[0][1]
            check("A6_col1", B[1][0] == 0 and B[2][0] == 0, m, B)
            check("A6_col2", B[1][1] == (m * a) % mod and B[2][1] == 0,
                  m, B)
        # Count: a,b free mod p → p^2 intertwiners
        check("A6_count", len(intertwiners) == p ** 2, m,
              len(intertwiners))

        # The domain here is the elliptic module. Count ker(B) itself.
        sizes = [sum(all((x*u+y*v) % mod == 0 for x, y in B)
                     for u, v in product(range(mod), repeat=2))
                 for B in intertwiners]
        check("A6_min_kernel", min(sizes) == gcd(m, mod), m, sizes)
        check("A6_embedding", (1 in sizes) == (m % p != 0), m)

    cyclic_intertwiners()
    graph_collision()
    print("A T^p-I: short blocks, size-p translation and perturbation, "
          "I_m monodromy, cyclic intertwiners and equal-Smith counterexample")


def cyclic_intertwiners():
    # Variations of c2 check independence of higher coefficients. At the
    # larger levels fix c2=0. In all cases exhaust c0,c1 in pR and m in R.
    for p, k in ((2, 2), (3, 2), (5, 2), (2, 4), (3, 3)):
        q = p**k
        multiples = range(0, q, p)
        high = multiples if q <= 9 else (0,)

        @lru_cache(maxsize=None)
        def kernel(x, y):
            # Count (u,v) with ux+vy=0 directly by matching multiples.
            neg = Counter(((-u*x[0]) % q, (-u*x[1]) % q, (-u*x[2]) % q)
                          for u in range(q))
            return sum(neg[(v*y[0] % q, v*y[1] % q, v*y[2] % q)] for v in range(q))

        cases = 0
        for c0, c1, c2 in product(multiples, multiples, high):
            # Enumerate actual columns and group by their image under L.
            # Joining the two tables enforces Lx=0 and Ly=mx, without
            # assuming any formula for the shape of an intertwiner.
            targets = {}
            for a, b, c in product(range(q), repeat=3):
                image = (b, c, (-c0*a-c1*b-c2*c) % q)
                targets.setdefault(image, []).append((a, b, c))
            xs = targets[(0, 0, 0)]
            t, h = valuation(c0, p, k), valuation(c1, p, k)
            for m in range(q):
                sizes = [kernel(x, y) for x in xs
                         for y in targets.get(tuple(m*i % q for i in x), ())]
                s = valuation(m, p, k)
                alpha = max(k-t, t-s-h)
                delta = min(k-t, s+h+alpha-t)
                predicted = p**min(k+delta, s+2*alpha)
                case = (q, c0, c1, c2, m)
                check("A7_min", min(sizes) == predicted, case, min(sizes), predicted)
                check("A7_injective", (1 in sizes) == (s == 0 and c0 == c1 == 0), case)
                if q == 25 and c0 == c2 == 0 and c1 in (0, 5) and m == 1:
                    check("A7_collision", min(sizes) == (1 if c1 == 0 else 25), case)
                cases += 1
        print("A cyclic modulus", q, "cases", cases)


def graph_collision():
    # Lift the same residual embedding and pair the error with
    # Y = [[0,1,0],[0,0,1]]. This uses all 5^6 possible corrections.
    for c1 in (0, 5):
        L = [[0, 1, 0], [0, 0, 1], [0, -c1, 0]]
        D = [[0, 1], [0, 0]]
        lifts = 0
        traces = set()
        for a, b, c, d, e, f in product(range(5), repeat=6):
            B = [[1+5*a, 5*b], [5*c, 1+5*d], [5*e, 5*f]]
            left, right = multiply(L, B, 25), multiply(B, D, 25)
            lifts += left == right
            traces.add((left[1][0]-right[1][0]+left[2][1]-right[2][1]) % 25)
        check("A7_graph", lifts == (25 if c1 == 0 else 0), c1, lifts)
        check("A7_trace", traces == {(-c1) % 25}, c1, traces)


def matrix_rank_mod(a, p):
    """Rank of matrix over F_p via Gaussian elimination."""
    m = [row[:] for row in a]
    rows, cols = len(m), len(m[0])
    rank = 0
    for col in range(cols):
        pivot = next((r for r in range(rank, rows) if m[r][col] % p), None)
        if pivot is None:
            continue
        m[rank], m[pivot] = m[pivot], m[rank]
        inv = pow(m[rank][col], -1, p)
        m[rank] = [x * inv % p for x in m[rank]]
        for r in range(rows):
            if r != rank and m[r][col] % p:
                factor = m[r][col]
                m[r] = [(x - factor * y) % p
                        for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# Section B: Brauer-Manin reciprocity (cubic Hilbert symbols at 2,3)
# ---------------------------------------------------------------------------

# Cyclotomic arithmetic in Z[zeta_3] basis (1, pi) where pi = 1 - zeta.
# pi^2 = 3*pi - 3 since zeta^2 + zeta + 1 = 0.
def cyclo_mul(x, y):
    a, b = x
    c, d = y
    # (a + b*pi)(c + d*pi) = ac + (ad+bc)*pi + bd*pi^2
    # pi^2 = (1-zeta)^2 = 1 - 2*zeta + zeta^2 = 1 - 2*zeta + (-1-zeta)
    #      = -3*zeta = -3*(1-pi) = -3 + 3*pi
    # So pi^2 = -3 + 3*pi
    return (a * c - 3 * b * d, a * d + b * c + 3 * b * d)


def cyclo_pow(x, n):
    result = (1, 0)
    while n:
        if n & 1:
            result = cyclo_mul(result, x)
        x = cyclo_mul(x, x)
        n >>= 1
    return result


def build_unit_table():
    """Build the 54-unit table modulo 9 in Z[zeta_3]."""
    D = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                x = (1, 0)
                for y, n in [((1, -1), a), ((-2, 3), b), ((-8, 6), c)]:
                    for _ in range(n):
                        x = cyclo_mul(x, y)
                for s in (-1, 1):
                    key = tuple(s * t % 9 for t in x)
                    D[key] = (a, b, c)
    check("B_units", len(D) == 54, len(D))
    return D


UNIT_TABLE = build_unit_table()


def cyclo_cls(x):
    """Classify a cyclotomic integer by valuation and unit class mod 9.

    Matches CLOUD12 verifier: extracts factors of pi = 1-zeta by checking
    a%3==0 (since pi | a+b*pi iff 3 | a in the (1,pi) basis).
    """
    a, b = x
    if a == 0 and b == 0:
        raise ValueError("zero has no class")
    v = 0
    while a % 3 == 0:
        a, b = a + b, -(a // 3)
        v += 1
    key = (a % 9, b % 9)
    if key not in UNIT_TABLE:
        raise ValueError("unit not in table", x, key)
    return (v,) + UNIT_TABLE[key]


def wild_symbol(x, y):
    """Wild cubic Hilbert symbol at p=3 (exponent mod 3)."""
    i, a, b, c = cyclo_cls(x)
    j, d, e, f = cyclo_cls(y)
    return (2 * (i * f - c * j) + a * e - b * d) % 3


def tame_symbol(x, y, p, r=None):
    """Tame cubic Hilbert symbol at p != 3 (exponent mod 3).

    r is the chosen reduction of pi when p splits (p ≡ 1 mod 3).
    """
    split = p % 3 == 1
    if split:
        if r is None:
            raise ValueError("split prime needs r")
        if (r * r - 3 * r + 3) % p != 0:
            raise ValueError("bad r")
    elif r is not None:
        raise ValueError("inert prime should not have r")

    def red(u):
        a, b = u
        if split:
            return ((a + b * r) % p, 0)
        return (a % p, b % p)

    def lead(u):
        a, b = u
        if a == 0 and b == 0:
            raise ValueError("zero")
        i = 0
        if not split:
            while a % p == 0 and b % p == 0:
                a, b, i = a // p, b // p, i + 1
            return i, red((a, b))
        t, m = r, p
        while (a + b * t) % m == 0:
            t = next(s for s in range(t, t + p * m, m)
                     if (s * s - 3 * s + 3) % (m * p) == 0)
            m *= p
            i += 1
        return i, ((a + b * t) // (m // p) % p, 0)

    i, u = lead(x)
    j, v = lead(y)

    def exp_mod(z, n):
        a = (1, 0)
        while n:
            if n % 2:
                a = red(cyclo_mul(a, z))
            z = red(cyclo_mul(z, z))
            n //= 2
        return a

    q = p if split else p * p
    t = red(cyclo_mul(exp_mod(v, i % 3), exp_mod(u, (-j) % 3)))
    cubes = [exp_mod((1, -1), k) for k in range(3)]
    target = exp_mod(t, (q - 1) // 3)
    return cubes.index(target)


def cubic_surface_params(d):
    """Return (coeffs, Theta, A, r, s, h, u) for the BM construction."""
    if d == 10:
        # (3,4,10,15) surface, reordered as 3x^3+15y^3+4z^3+10t^3=0
        return ((3, 15, 4, 10), 4, 5, "x", "x+y", "y", "2z")
    else:
        # (5,9,10,d) family, reordered as 5x^3+10y^3+9z^3+dt^3=0
        return ((5, 10, 9, d), 3 * d // 2, 2, "-x", "2x-y", "2y", "3z")


def eval_polynomial(d, x, y, z, t):
    """Evaluate the BM construction polynomial f at a point."""
    coeffs, theta, A, _, _, _, _ = cubic_surface_params(d)
    if d == 10:
        r, s, h, u = x, x + y, y, 2 * z
    else:
        r, s, h, u = -x, 2 * x - y, 2 * y, 3 * z
    a = (r - u) ** 3 - u ** 3 + 3 * A * u * s * h
    b = A * (s ** 3 + theta * t ** 3)
    c = A * A * h ** 3
    return (a + b - 2 * c, c - b)


def section_b():
    # --- B0: Steinberg relation for wild and tame symbols ---
    for a in range(-6, 7):
        for b in range(-6, 7):
            if b == 0 and a in (0, 1):
                continue
            x = (a, b)
            y = (1 - a, -b)
            if x == (0, 0) or y == (0, 0):
                continue
            check("B0_steinberg_wild", wild_symbol(x, y) == 0, a, b)
            for p, r in [(2, None), (5, None), (7, 4), (7, 6)]:
                check("B0_steinberg_tame",
                      tame_symbol(x, y, p, r) == 0, a, b, p)

    # CLOUD12 §§5–6. These are independent expected residue histograms
    # (valuation, symbol) -> number of lifting classes. Compute totals below.
    expected = {
        12: (0, {(3, 1): 2187}), 10: (1, {(1, 0): 2187}),
        36: (0, {(1, 0): 2187}), 4: (0, {(1, i): 1458 for i in range(3)}),
        6: (0, {(3, i): 729 for i in range(3)}),
    }
    pairs = {}
    for d, (at2, histogram) in expected.items():
        coeff, theta, *_ = cubic_surface_params(d)
        target = (theta, 0)
        def equation(point):
            return sum(a*x**3 for a, x in zip(coeff, point))

        # At 2 the d=6 parameter is a rational unit, hence a cube in Q_2.
        tame = set()
        if d == 6:
            check("B2_unit", theta % 2 == 1, theta)
            tame.add(0)
        else:
            for point in product(range(8), repeat=4):
                if not any(x % 2 for x in point) or equation(point) % 8:
                    continue
                value = eval_polynomial(d, *point)
                check("B2_unit", any(x % 2 for x in value), d, point)
                tame.add(tame_symbol(value, target, 2))
        check("B2_image", tame == {at2}, d, tame)

        # Cubes mod 27 depend only on residues mod 9.
        for point in product(range(9), repeat=4):
            if not any(x % 3 for x in point) or equation(point) % 27:
                continue
            x, y, z, t = point
            check("B3_chart", t % 3 != 0 and (d != 36 or x % 3 == y % 3 == 0),
                  d, point)
        a, b, c, e = (15, 30, 1, 4) if d == 36 else coeff
        h = 3 if d == 36 else 1
        zs = {}
        for z in range(81):
            zs.setdefault((-c*z**3-e) % 243, []).append(z)
        counts3 = Counter()
        for x, y in product(range(81), repeat=2):
            for z in zs.get((a*x**3+b*y**3) % 243, ()):
                check("B3_hensel", any(t % 3 for t in (a*x, b*y, c*z)), d, x, y, z)
                raw = eval_polynomial(d, h*x, h*y, z, 1)
                check("B3_cube", all(t % h**3 == 0 for t in raw), d, raw)
                value = tuple(t // h**3 for t in raw)
                v = cyclo_cls(value)[0]
                check("B3_precision", v+4 <= 8, d, v)
                counts3[v, wild_symbol(value, target)] += 1
        check("B3_histogram", dict(counts3) == histogram, d, counts3)
        pairs[d] = {(i, j) for i in tame for _, j in counts3}
        totals = {Fraction((i+j) % 3, 3) for i, j in pairs[d]}
        want = {Fraction(i, 3) for i in range(3)} if d in (4, 6) else {Fraction(int(d != 36), 3)}
        check("B_total", totals == want, d, totals)
        print("B", coeff, "wild", sorted(counts3.items()), "pairs", sorted(pairs[d]))
    for d, point in ((4, (1, 0, -1, 1)), (6, (1, 1, -1, -1)), (36, (-3, -6, -1, 4))):
        coeff = cubic_surface_params(d)[0]
        check("B_witness", sum(a*x**3 for a, x in zip(coeff, point)) == 0, d, point)
    return pairs


def section_c():
    # --- C1: Gauss sum signs over F_4096 ---
    # F_4096 = F_2[x]/(x^12 + x^6 + x^4 + x + 1)
    # Build the field by iterating powers of x.
    powers = []
    t = 1
    for _ in range(4095):
        powers.append(t)
        t = (t << 1) ^ (0x1053 if t & 2048 else 0)
    check("C1_field", t == 1 and set(powers) == set(range(1, 4096)),
          "F_4096 construction")

    # Build Gauss coefficient vector C[j] for j=0..34
    # C[j] = sum_{i: i mod 35 = j} (1 - 2*Tr(x^i))
    C = [0] * 35
    for i in range(4095):
        tr = 0
        for j in range(12):
            tr ^= powers[(i << j) % 4095]
        check("C1_trace", tr in (0, 1), i, tr)
        C[i % 35] += 1 - 2 * tr

    # The two locally non-inductive characters
    A_minus = (1, 3, 8, 10, 26, 28, 31, 33)
    A_plus = (1, 6, 11, 16, 21, 26, 28, 31)

    # Verify balance: sum_{a in A} [t*a]_35 = 140 for all units t mod 35
    units_35 = [t for t in range(35) if gcd(t, 35) == 1]
    check("C1_units", len(units_35) == 24, len(units_35))
    for A in (A_minus, A_plus):
        for t in units_35:
            s = sum((t * a) % 35 for a in A)
            check("C1_balance", s == 140, A, t, s)

    # Verify the Gauss product identity in Z[X]/(X^35-1):
    # (1-X^5)(1-X^7) * (prod_{a in A} G_a(X) - sign * 4096^4) = 0
    # where G_a(X) = sum_j C[j] * X^(a*j mod 35)
    def gauss_poly(A, sign):
        poly = [1] + [0] * 34
        for a in A:
            new_poly = [0] * 35
            for i in range(35):
                for j in range(35):
                    new_poly[(i + a * j) % 35] += poly[i] * C[j]
            poly = new_poly
        poly[0] -= sign * 4096 ** 4
        # Multiply by (1-X^5)(1-X^7)
        for s in (5, 7):
            poly = [poly[i] - poly[(i - s) % 35] for i in range(35)]
        return poly

    poly_minus = gauss_poly(A_minus, -1)
    poly_plus = gauss_poly(A_plus, 1)
    check("C1_gauss_minus", poly_minus == [0] * 35, "A_minus sign -1")
    check("C1_gauss_plus", poly_plus == [0] * 35, "A_plus sign +1")

    # --- C2: Mod-2 vs mod-4 distinction ---
    # On the Frobenius orbit lattice, T = F^12 / 2^36 = ±I.
    # Mod 2: T = I for both (since -1 ≡ 1 mod 2).
    # Mod 4: T = -I for A_-, T = I for A_+.
    # Enumerate actual vectors in (Z/4Z)^d and (Z/2Z)^d to verify the
    # kernel sizes and the lifting map image.

    for d in (1, 2, 3):
        # Enumerate all vectors mod 2 and mod 4
        vecs_mod2 = list(product(range(2), repeat=d))
        vecs_mod4 = list(product(range(4), repeat=d))

        # For A_-: T = -I mod 4, so T-I = -2I ≡ 2I mod 4.
        # ker(T-I mod 4) = {v : 2v ≡ 0 mod 4} = {v : each coord even}
        ker_minus_mod4 = [v for v in vecs_mod4
                          if all((2 * x) % 4 == 0 for x in v)]
        # ker(T-I mod 2) = everything (since T=I mod 2)
        ker_minus_mod2 = vecs_mod2

        # The reduction map ker(T-I mod 4) → ker(T-I mod 2):
        # v mod 4 ↦ v mod 2. For v with all coords even, v mod 2 = 0.
        image_minus = {tuple(x % 2 for x in v) for v in ker_minus_mod4}
        check("C2_ker_minus_mod4", len(ker_minus_mod4) == 2 ** d,
              d, len(ker_minus_mod4))
        check("C2_image_minus", image_minus == {(0,) * d}, d, image_minus)
        # Zero image on nonzero elements: only (0,...,0) is hit.

        # For A_+: T = I mod 4, so T-I = 0 mod 4, ker = everything.
        ker_plus_mod4 = vecs_mod4
        image_plus = {tuple(x % 2 for x in v) for v in ker_plus_mod4}
        check("C2_ker_plus_mod4", len(ker_plus_mod4) == 4 ** d,
              d, len(ker_plus_mod4))
        check("C2_image_plus", image_plus == set(vecs_mod2), d)
        # Surjective: every mod-2 vector lifts.

    # --- C3: Fixed-VECTOR (not fixed-LINE) obstruction ---
    # Astra guardrail (seq 4, 10): "Fermat scalar ±I fixes ALL ordinary lines.
    # Use graph [1:x] under diag(1,±1), x odd mod 4, to realize fixed VECTOR
    # failure. C3 graph is NOT fixed, [-1:-x] differs from [1:-x] for odd x.
    # Compare scalar vs diag by unit multiples."
    #
    # Over Z/4Z: scalar -I = diag(3,3) maps every free line to itself
    # (since -1 is a unit, [-a:-b] = [a:b]).
    # But diag(1,-1) = diag(1,3) maps span((1,x)) to span((1,3x)).
    # For odd x: span((1,x)) ≠ span((1,3x)) because (1,3x) = u·(1,x)
    # requires u=1 and 3x=x, i.e., 2x=0 mod 4, i.e., x even.
    mod4 = 4

    def line_elements(gen, mod):
        a, b = gen
        return {(u * a % mod, u * b % mod) for u in range(mod)}

    # Scalar -I fixes ALL free lines:
    scalar_fixed_count = 0
    total_free_lines = 0
    seen_lines = set()
    for a in range(mod4):
        for b in range(mod4):
            if (a % 2 == 0 and b % 2 == 0) or (a == 0 and b == 0):
                continue
            elements = frozenset(line_elements((a, b), mod4))
            if elements in seen_lines:
                continue
            seen_lines.add(elements)
            total_free_lines += 1
            # Apply scalar -I = diag(3,3)
            image = frozenset(line_elements((3 * a % mod4, 3 * b % mod4), mod4))
            if image == elements:
                scalar_fixed_count += 1
    check("C3_scalar_all", scalar_fixed_count == total_free_lines,
          scalar_fixed_count, total_free_lines)

    # diag(1,-1) does NOT fix span((1,x)) for odd x:
    diag_not_fixed = 0
    for x in (1, 3):
        L = frozenset(line_elements((1, x), mod4))
        # diag(1,3)·(1,x) = (1, 3x)
        image = frozenset(line_elements((1, (3 * x) % mod4), mod4))
        if image != L:
            diag_not_fixed += 1
        # Also verify: the vector (1,x) itself is sent to (1,-x) ≠ (1,x)
        check("C3_vec", (1, x % mod4) != (1, (-x) % mod4), x)
        # And [-1:-x] ≠ [1:-x] as vectors (they differ by sign on first coord)
        check("C3_negvec", (-1 % mod4, (-x) % mod4) != (1, (-x) % mod4), x)
    check("C3_diag", diag_not_fixed == 2, diag_not_fixed)

    for sign, packet, expected in ((-1, A_minus, 25), (1, A_plus, 24)):
        n = sum(35 <= 4*((a*2**j) % 35) < 70 for a in packet for j in range(12))
        check("C4_sign", n == expected and (-1)**n == sign, n, packet)
        check("C4_witt", (sign % 2, ((sign-1)//2) % 2) == (1, n % 2), sign)

    print("C Fermat d=35: Gauss signs ±2^36, mod2/mod4 distinction, "
          "fixed-vector obstruction, Witt coordinates verified")


# ---------------------------------------------------------------------------
# Section D: Moving-leg filtration over Z/p^2Z
# ---------------------------------------------------------------------------

def section_d():
    # --- D1: Relative position and conservation law ---
    # Theorem 1 (CLOUD2): For filtrations P, Q on an n-dim vector space,
    # there is a basis with depth vectors x, y such that
    # pos(P,Q) = {y_i - x_i} and sum pos(P,Q) = w(Q) - w(P).

    def weight(depths):
        return sum(depths)

    def relative_position(x, y):
        return sorted(y_i - x_i for x_i, y_i in zip(x, y))

    # Test on explicit examples
    test_cases = [
        ((0, 0, 0), (2, 1, 0)),  # trivial -> full flag
        ((2, 1, 0), (0, 0, 0)),  # full flag -> trivial
        ((1, 1, 0), (2, 0, 0)),  # partial flags
        ((2, 2, 0), (1, 1, 1)),
    ]
    for x, y in test_cases:
        pos = relative_position(x, y)
        cons = sum(pos) == weight(y) - weight(x)
        check("D1_conservation", cons, x, y, pos)

    # --- D2: Permutation-walk realizability criterion ---
    # Theorem 3 (CLOUD2): A moving-leg sequence is realizable iff
    # (0,...,0) is in X_m, where X_h is defined recursively by
    # adding permutations of lambda_h and sorting decreasing.

    def realizable(lambdas, n, r):
        from itertools import permutations
        X = {(0,) * n}
        for lam in lambdas:
            X_new = set()
            for x in X:
                for sigma in set(permutations(lam)):
                    y = tuple(x[i] + sigma[i] for i in range(n))
                    if all(0 <= v <= r for v in y):
                        X_new.add(tuple(sorted(y, reverse=True)))
            X = X_new
            if not X:
                return False
        return (0,) * n in X

    # Test: conservation is necessary
    # lambda_1 = (2, -1, -1), lambda_2 = (-2, 1, 1): sum = 0
    lambdas = [(2, -1, -1), (-2, 1, 1)]
    n, r = 3, 2
    total = sum(sum(lam) for lam in lambdas)
    check("D2_conservation", total == 0, total)

    # A clearly realizable example: lambda_1 = (1,0), lambda_2 = (-1,0)
    # P_0=0 -> P_1 has depths (1,0) -> P_2=0
    lambdas_ok = [(1, 0), (-1, 0)]
    res_ok = realizable(lambdas_ok, 2, 1)
    check("D2_ok", res_ok, res_ok)

    # A non-realizable example: lambda_1 = (1,-1) from 0 is impossible
    # (would require negative depth)
    lambdas_bad = [(1, -1), (-1, 1)]
    res_bad = realizable(lambdas_bad, 2, 2)
    check("D2_bad", not res_bad, res_bad)

    # --- D3: Mod-p jet flags vs mod-p^2 Witt flags ---
    # Here the invariant of a pair of lines is their equality.
    # Reduction can turn a distinct pair into an equal pair.
    #
    # Example: Consider the filtration on (Z/p^2)^2 given by
    # P^1 = <(p, 1)>, P^2 = 0.
    # Mod p: P^1 mod p = <(0, 1)>, which is a line.
    # But over Z/p^2, the generator (p,1) has a Witt carry component.
    #
    # Compare the pairs (P,P) and (P,Q) below. The wedge ideal
    # changes from zero to (p), which vanishes under reduction.

    p = 3
    mod = p * p  # 9

    # Filtration P: P^1 = <(p, 1)>, P^2 = 0 over Z/9
    # Filtration Q: Q^1 = <(0, 1)>, Q^2 = 0 over Z/9
    # Mod 3: both reduce to <(0,1)>, so mod-p relative position is trivial.
    # But over Z/9: (p,1) = (3,1) and (0,1) are NOT related by a unit
    # (the second coordinate forces the multiplier to be one).

    # Check that (3,1) and (0,1) generate different submodules over Z/9
    def submodule_eq(g1, g2, mod):
        """Check if two vectors generate the same submodule over Z/mod."""
        # g1 generates g2 iff g2 = u*g1 for some unit u mod mod
        for u in range(mod):
            if gcd(u, mod) == 1:
                if all((u * a - b) % mod == 0
                       for a, b in zip(g1, g2)):
                    return True
        return False

    same_mod_p2 = submodule_eq((p, 1), (0, 1), mod)
    check("D3_distinct", not same_mod_p2, "mod-p^2 flags differ")

    # Mod p they are the same:
    same_mod_p = submodule_eq((p % p, 1 % p), (0, 1), p)
    check("D3_same_modp", same_mod_p, "mod-p flags agree")

    # --- D4: Defect-power filtration and depth vector ---
    # From CLOUD2 §20: the defect-power filtration P_g^j = im(E^j) mod p
    # has depth vector x_g = (2g, 2g-1, ..., 1, 0).
    # This gives a two-leg shtuka with lambda_1 = x_g, lambda_2 = -x_g.

    for g in (1, 2):
        p = 2 * g + 3
        n = 2 * g + 1
        N = nilpotent_jordan(n)
        T = plus_id(N)
        k = 2
        mod = p ** (k + 1)
        MpI = minus_id(power(T, p, mod))
        E = [[x // p % (p ** k) for x in row] for row in MpI]

        # Compute codimensions of im(E^j) mod p for j=0,...,2g+1
        # codim(im(E^j)) = n - rank(im(E^j)) = j for j=0,...,2g+1
        # The depth vector (conjugate partition) is (2g, 2g-1, ..., 1, 0)
        codims = []
        E_power = identity(n)
        for j in range(2 * g + 2):
            E_mod_p = [[x % p for x in row] for row in E_power]
            r = matrix_rank_mod(E_mod_p, p)
            codims.append(n - r)
            E_power = multiply(E_power, E, p ** k)
        expected_codims = list(range(0, 2 * g + 2))
        check("D4_codims", codims == expected_codims, g, p, codims,
              expected_codims)
        # Verify the depth vector (conjugate) is (2g, 2g-1, ..., 1, 0)
        # depth_i = max{j : dim P^j >= i} = max{j : n - codim_j >= i}
        depth_vector = sorted(
            (max(j for j in range(2 * g + 2) if n - codims[j] >= i)
             for i in range(1, n + 1)),
            reverse=True)
        expected_depth = list(range(2 * g, -1, -1))
        check("D4_depthvec", depth_vector == expected_depth, g, p,
              depth_vector, expected_depth)

    # D5. Compare ordered transports on a free line. These checks do
    # not assign field relative-position multisets to arbitrary ring flags.
    p = 3
    mod = p*p
    A = [[1, 1], [0, 1]]
    B = [[1, 0], [p, 1]]
    AB = multiply(A, B, mod)
    BA = multiply(B, A, mod)
    check("D5_noncomm", AB != BA, "matrices over Z/p^2 don't commute")

    # Mod p they DO commute:
    AB_modp = [[x % p for x in row] for row in AB]
    BA_modp = [[x % p for x in row] for row in BA]
    check("D5_comm_modp", AB_modp == BA_modp, "they commute mod p")

    # Verify B ≡ I mod p (so the non-commutativity is invisible mod p)
    B_modp = [[x % p for x in row] for row in B]
    check("D5_B_is_I", B_modp == identity(2), "B ≡ I mod p")

    check("D5_lines", not submodule_eq((AB[0][1], AB[1][1]),
                                         (BA[0][1], BA[1][1]), mod), AB, BA)
    print("D Moving-leg: conservation, permutation-walk, mod-p vs mod-p^2 "
          "flags, defect-depth, non-commutativity verified")


# ---------------------------------------------------------------------------
# Section F: Adversarial falsification suite
# ---------------------------------------------------------------------------

def section_f(pairs):
    # --- F1: "I_n Kodaira type IS the KdV cusp conductor" — FALSIFIED ---
    # Compute actual Smith valuations for both sides and show they differ
    # structurally: I_n has 1 finite valuation, KdV cusp (g=1) has 2.
    p = 5
    cap = 6
    mod = p ** cap

    # I_n side: T = I + m*E12 with m=1 (p∤m), size-2 block
    T_In = [[1, 1], [0, 1]]
    MpI_In = minus_id(power(T_In, p, mod))
    vals_In = smith(MpI_In, p, cap)
    finite_In = sum(1 for v in vals_In if v < cap)

    # KdV cusp side: T = I + N with N size-3 nilpotent Jordan block (g=1)
    N = nilpotent_jordan(3)
    T_cusp = plus_id(N)
    MpI_cusp = minus_id(power(T_cusp, p, mod))
    vals_cusp = smith(MpI_cusp, p, cap)
    finite_cusp = sum(1 for v in vals_cusp if v < cap)

    check("F1_sizes", len(vals_In) == 2 and len(vals_cusp) == 3,
          len(vals_In), len(vals_cusp))
    check("F1_vals", finite_In == 1 and finite_cusp == 2,
          finite_In, finite_cusp)
    # I_n: valuations (1, ∞) — one finite
    # KdV cusp g=1: valuations (1, 1, ∞) — two finite
    # Structurally different patterns.

    # F2. The total loses local information. It also changes at the switch.
    def readout(d):
        return {(a+b) % 3 for a, b in pairs[d]}
    check("F2_collision", pairs[12] != pairs[10] and readout(12) == readout(10), pairs)
    check("F2_switch", readout(12) != readout(36), pairs)
    # F3. Scalar action versus framed action.
    # Compute explicitly: scalar -I fixes ALL lines in P^1(Z/4Z), but
    # diag(1,-1) does NOT fix the graph line span((1,x)) for odd x.
    #
    # Enumerate all free rank-1 submodules (lines) of (Z/4Z)^2.
    # A line is free iff its generator has at least one unit (odd) coordinate.
    mod4 = 4

    def line_elements(gen):
        """All elements of the submodule generated by gen over Z/4Z."""
        a, b = gen
        return {(u * a % mod4, u * b % mod4) for u in range(mod4)}

    def is_free_line(gen):
        """Check if gen generates a free rank-1 submodule."""
        a, b = gen
        return (a % 2 == 1 or b % 2 == 1) and (a, b) != (0, 0)

    def lines_equal(L1, L2):
        return line_elements(L1) == line_elements(L2)

    # Scalar -I = diag(3,3) mod 4: maps every line to itself
    scalar_minus_I = [[3, 0], [0, 3]]
    all_lines_fixed_by_scalar = True
    tested_lines = 0
    for a in range(mod4):
        for b in range(mod4):
            if not is_free_line((a, b)):
                continue
            tested_lines += 1
            image = ((scalar_minus_I[0][0] * a + scalar_minus_I[0][1] * b) % mod4,
                     (scalar_minus_I[1][0] * a + scalar_minus_I[1][1] * b) % mod4)
            if not lines_equal((a, b), image):
                all_lines_fixed_by_scalar = False
    check("F3_scalar", all_lines_fixed_by_scalar and tested_lines > 0,
          tested_lines)

    # diag(1,-1) = diag(1,3) mod 4: does NOT fix span((1,x)) for odd x
    diag_1_minus1 = [[1, 0], [0, 3]]
    odd_x_not_fixed = 0
    for x in (1, 3):  # odd x mod 4
        gen = (1, x)
        image = ((diag_1_minus1[0][0] * 1 + diag_1_minus1[0][1] * x) % mod4,
                 (diag_1_minus1[1][0] * 1 + diag_1_minus1[1][1] * x) % mod4)
        # image = (1, 3x) mod 4
        # span((1,x)) = span((1,3x)) iff (1,3x) = u*(1,x) for some unit u
        # u=1 gives 3x=x → 2x=0 mod 4 → x even. For odd x, no unit u works.
        fixed = lines_equal(gen, image)
        if not fixed:
            odd_x_not_fixed += 1
    check("F3_diag", odd_x_not_fixed == 2, odd_x_not_fixed)

    # The vector [1:x] itself is not fixed by diag(1,-1) for odd x:
    # diag(1,-1)·(1,x) = (1,-x) ≠ (1,x) mod 4 when x is odd.
    for x in (1, 3):
        vx = (1, x % mod4)
        image_v = (1, (-x) % mod4)
        check("F3_vector", vx != image_v, x, vx, image_v)

    # --- F4: "Mod-p data determines mod-p^2 behavior" — FALSIFIED ---
    # CLOUD2 §19: two lifts M and M' with M ≡ M' mod 3 can have different
    # defect ranks mod 9 (rank 2 vs rank 0).
    p = 3
    mod9 = 9
    M = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    M_prime = [[-2, 1, 0], [-3, 1, 1], [0, 0, 1]]

    # They agree mod 3
    M_mod3 = [[x % 3 for x in row] for row in M]
    Mp_mod3 = [[x % 3 for x in row] for row in M_prime]
    check("F4_same_modp", M_mod3 == Mp_mod3, "same mod 3")

    # But (M^3-I)/3 has different ranks mod 3
    M3 = power(M, 3, mod9)
    Mp3 = power(M_prime, 3, mod9)
    E_M = [[(x - int(i == j)) // 3 % 3 for j, x in enumerate(row)]
           for i, row in enumerate(M3)]
    E_Mp = [[(x - int(i == j)) // 3 % 3 for j, x in enumerate(row)]
            for i, row in enumerate(Mp3)]
    rank_M = matrix_rank_mod(E_M, 3)
    rank_Mp = matrix_rank_mod(E_Mp, 3)
    check("F4_diff_rank", rank_M != rank_Mp, rank_M, rank_Mp)
    check("F4_ranks", rank_M == 2 and rank_Mp == 0, rank_M, rank_Mp)

    # F5. CLOUD2 §8. Fix L=e1 at depth two of the endpoint (2,1).
    # Split along A and L if transverse, along L and a complement otherwise.
    for q in (2, 3, 5):
        lines = [(1, i) for i in range(q)] + [(0, 1)]
        def final_type(line, depth):
            endpoint = (2, 1) if line == (1, 0) else (1, 2)
            return sorted((endpoint[0]-depth, endpoint[1]))
        forward = sum(final_type(line, 1) == [0, 2] for line in lines)
        reverse = sum(final_type(line, 2) == [0, 1] for line in lines)
        check("F5_fusion", (forward, reverse) == (q, 1), q, forward, reverse)

    # F6. Test the annihilator on the two images for the respective shifts.
    for T, E, index in ((M, E_M, 2), (M_prime, E_Mp, 0)):
        N = minus_id(T)
        j = next(i for i in range(4)
                 if not any(map(any, multiply(power(N, i, 3), E, 3))))
        check("F6_ann", j == index, T, j)

    # --- F7: "Mod-p reduction determines mod-p^2 submodule" — FALSIFIED ---
    # False implication: if two free rank-1 submodules of (Z/p^2Z)^2 have
    # the same mod-p reduction, they are equal.
    # Counterexample over Z/4Z: span((1,1)) and span((1,3)).
    mod4 = 4

    def submodule_elements(gen, mod):
        a, b = gen
        return {(u * a % mod, u * b % mod) for u in range(mod)}

    L1 = submodule_elements((1, 1), mod4)  # {(0,0),(1,1),(2,2),(3,3)}
    L2 = submodule_elements((1, 3), mod4)  # {(0,0),(1,3),(2,2),(3,1)}

    # Same mod-2 reduction:
    L1_mod2 = {(a % 2, b % 2) for a, b in L1}
    L2_mod2 = {(a % 2, b % 2) for a, b in L2}
    check("F7_same_mod2", L1_mod2 == L2_mod2, L1_mod2, L2_mod2)
    # But distinct mod 4:
    check("F7_distinct_mod4", L1 != L2, "span((1,1)) != span((1,3)) mod 4")
    # Both are free rank-1 (4 elements each):
    check("F7_both_free", len(L1) == 4 and len(L2) == 4, len(L1), len(L2))

    print("F Seven finite comparisons passed")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    section_a()
    pairs = section_b()
    section_c()
    section_d()
    section_f(pairs)
    total = sum(counts.values())
    print("sections", {s: sum(n for k, n in counts.items() if k.startswith(s)) for s in "ABCDF"})
    print("PASS", total, dict(sorted(counts.items())))
    print("counts SHA256", sha256(repr(sorted(counts.items())).encode()).hexdigest())
