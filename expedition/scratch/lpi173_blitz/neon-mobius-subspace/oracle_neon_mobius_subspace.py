#!/usr/bin/env python3
"""Independent exact-Q verification oracle for neon-mobius-subspace.

Zero floats, zero bare asserts (all checks raise RuntimeError so -O cannot strip them).
Covers all three Lean 4.36.0 modules:
  1. SharpIteratedExpansion.lean  (geometric-mean volume, h(h-1)/(2(n+1)), max-budget obstruction, rational/PGL2 bivariate)
  2. StratifiedSubspaceDescent.lean (BB stratum exact parametrization, slope-2 bounds, diagonal/4567 margins)
  3. MobiusCrossRatioRigidity.lean (Case-4 normal form, 4-point CR rigidity, 3-point pole recovery,
                                    involution & slope symmetry, 3 SOP-27 T4 obstructions)
"""

from fractions import Fraction
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_CHECK_FAILED: {msg}")


def cross_ratio(a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> Fraction:
    return ((a - c) * (b - d)) / ((a - d) * (b - c))


def radical_int(n: int) -> int:
    n = abs(n)
    require(n > 0, "radical_int requires nonzero integer")
    rad = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            rad *= d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        rad *= n
    return rad


def check_module1_sharp_iterated() -> int:
    checks = 0
    # 1. Strict improvement h(h-1)/2 < (h-1)^2 for all h in 3..30, n in 0..10
    for h in range(3, 31):
        for n in range(0, 11):
            old_exp = Fraction(h, 1) - Fraction((h - 1) ** 2, n + 1)
            new_exp = Fraction(h, 1) - Fraction(h * (h - 1), 2 * (n + 1))
            require(old_exp < new_exp, f"strict improvement failed at h={h}, n={n}")
            # Exact sum identity: 1 + sum_{i=1}^{h-1} (1 - (1 + (h-1) + i)/(3*(n+1))) == new_exp
            m = h - 1
            telescoped = Fraction(1, 1) + sum(
                Fraction(1, 1) - Fraction(1 + m + i, 3 * (n + 1))
                for i in range(1, m + 1)
            )
            require(telescoped == new_exp, f"telescoping identity mismatch at h={h}, n={n}")
            checks += 1

    # Equality at h = 2
    for n in range(0, 11):
        old_exp = Fraction(2, 1) - Fraction(1, n + 1)
        new_exp = Fraction(2, 1) - Fraction(2 * 1, 2 * (n + 1))
        require(old_exp == new_exp, f"h=2 agreement failed at n={n}")
        checks += 1

    # 2. SOP-27 T4 max-budget two-sequence obstruction for rational eps in (0, 1/2)
    for denom in [3, 4, 5, 7, 10, 17, 100, 999]:
        eps = Fraction(1, denom)
        a = [Fraction(1), Fraction(2) - eps, Fraction(2) - eps]
        b = [Fraction(1), Fraction(2) - 2 * eps + eps * eps, Fraction(3) - 4 * eps + 2 * eps * eps]
        require(a[0] <= a[1] <= a[2], "a not monotone")
        require(b[0] <= b[1] <= b[2], "b not monotone")
        for i in (0, 1):
            for j in (0, 1):
                thresh = Fraction(1) - eps * max(a[i], b[j])
                ok = (a[i + 1] - a[i] >= thresh) or (b[j + 1] - b[j] >= thresh)
                require(ok, f"two-sequence condition failed at eps={eps}, i={i}, j={j}")
        require(max(a[2], b[2]) == b[2], "max(a2, b2) mismatch")
        require(max(a[2], b[2]) < Fraction(3) - 3 * eps, "obstruction strict inequality failed")
        checks += 1

    # 3. Finite-set exact-Q test for bivariate full Case-4 Mobius image {g(y)*a + (alpha*y+beta)/(gamma*y+delta)}
    A = [Fraction(2**i) for i in range(1, 13)]  # GP of size 12, |A*A| = 23
    prod_set = {x * y for x in A for y in A}
    require(len(prod_set) == 2 * len(A) - 1, "GP product set cardinality mismatch")
    alpha, beta, gamma, delta = Fraction(3), Fraction(5), Fraction(7), Fraction(11)
    require(alpha * delta - beta * gamma != 0, "Mobius determinant zero")
    biv_set = {
        y * a + (alpha * y + beta) / (gamma * y + delta)
        for a in A
        for y in A
        if gamma * y + delta != 0
    }
    require(len(biv_set) > 4 * len(prod_set), "Case-4 bivariate rational image failed to expand")
    checks += 1
    return checks


def check_module2_stratified_descent() -> int:
    checks = 0
    # 1. Browkin-Brzezinski stratum parametrization and exact identities for k = 1..25
    for k in range(1, 26):
        q = 2 ** k
        x = [(q - 1) ** 2, -(q ** 2), 2 * q, -1]
        require(sum(x) == 0, f"BB sum != 0 at k={k}")
        require(math.gcd(math.gcd(abs(x[0]), abs(x[1])), math.gcd(abs(x[2]), abs(x[3]))) == 1,
                f"BB not primitive at k={k}")
        u = Fraction(x[1], x[3])
        v = Fraction(x[2], x[3])
        require(v * v == 4 * u, f"BB curve equation failed at k={k}")
        t = Fraction(x[2], 2 * x[3])
        require(Fraction(x[0], x[3]) == -((t + 1) ** 2), "BB x0/x3 param mismatch")
        require(Fraction(x[1], x[3]) == t * t, "BB x1/x3 param mismatch")
        require(Fraction(x[2], x[3]) == 2 * t, "BB x2/x3 param mismatch")
        # Exact integer height vs radical^2 bounds:
        # max |x_i| = 2^(2k), rad(prod x_i) <= 2^(k+1), so max|x_i| <= rad^2 * 4? Wait: lower bound is rad^2 / 4 <= max|x_i|
        # and upper bound for BB stratum is max|x_i| <= 4 * (rad_param)^2; here rad_param = rad(t*(t+1)) = rad(2^k * (2^k - 1)) = 2 * rad(2^k - 1) = rad(prod x_i)!
        max_abs = max(abs(c) for c in x)
        rad_prod = radical_int(x[0] * x[1] * x[2] * x[3])
        require(max_abs == 2 ** (2 * k), f"BB max abs mismatch at k={k}")
        require(rad_prod <= 2 ** (k + 1), f"BB rad upper mismatch at k={k}")
        # Lower bound certified by FrontierNegativeControls: rad^2 / 4 <= max_abs
        require(rad_prod * rad_prod <= 4 * max_abs, f"BB lower slope-2 bound failed at k={k}")
        checks += 1

    # 2. General rational points on BB stratum V^2 = 4U for arbitrary nonzero t = r/s (coprime, t != -1)
    for r in range(1, 10):
        for s in range(1, 10):
            if math.gcd(r, s) != 1:
                continue
            t = Fraction(r, s)
            # Projective integral representative: x = (-(r+s)^2, r^2, 2 r s, s^2)
            x = [-((r + s) ** 2), r * r, 2 * r * s, s * s]
            require(sum(x) == 0, "general BB sum != 0")
            u = Fraction(x[1], x[3])
            v = Fraction(x[2], x[3])
            require(v * v == 4 * u, "general BB curve failed")
            # Height comparison: max|x_i| <= 4 * max(|r|, |s|, |r+s|)^2
            max_x = max(abs(c) for c in x)
            max_p = max(abs(r), abs(s), abs(r + s))
            require(max_x <= 4 * max_p * max_p, "BB height_le_two_param violated")
            checks += 1

    # 3. Exact rational margins for diagonal N = 5, 6, 8 and mixed (4, 5, 6, 7)
    for N, B, expected in [(5, 6, Fraction(1, 30)), (6, 4, Fraction(1, 12)), (8, 3, Fraction(1, 6))]:
        margin = Fraction(1) - Fraction(1, B) - Fraction(4, N)
        require(margin == expected and margin > 0, f"diagonal margin mismatch for N={N}")
        require(3 <= 2 ** (B - 1), f"room condition failed for B={B}")
        checks += 1
    mixed_margin = Fraction(1) - Fraction(1, 5) - (
        Fraction(1, 4) + Fraction(1, 5) + Fraction(1, 6) + Fraction(1, 7)
    )
    require(mixed_margin == Fraction(17, 420), "mixed (4,5,6,7) margin mismatch")
    checks += 1
    return checks


def check_module3_mobius_rigidity() -> int:
    checks = 0
    # 1. Exact Case-4 normal form preserving #(A^h) and #(Y^h)
    A = [Fraction(i) for i in range(1, 9)]
    for alpha, beta, gamma, delta in [
        (Fraction(2), Fraction(3), Fraction(5), Fraction(7)),
        (Fraction(3), Fraction(-5), Fraction(2), Fraction(11)),
        (Fraction(-4), Fraction(7), Fraction(3), Fraction(-13)),
    ]:
        require(alpha * delta - beta * gamma != 0, "degenerate test Mobius")
        pole = -delta / gamma
        X = [x for x in A if x != pole]
        u = (beta * gamma) / (alpha * delta)
        require(u != 0 and u != 1, "normal form u in {0,1}")
        S = [(gamma / delta) * x for x in X]
        Y = [(alpha * x + beta) / (gamma * x + delta) for x in X]
        Yu = [(x + u) / (x + 1) for x in S]
        for h in (1, 2, 3):
            def pow_set(elems: list[Fraction], exp: int) -> set[Fraction]:
                cur = {Fraction(1)}
                for _ in range(exp):
                    cur = {p * q for p in cur for q in elems}
                return cur
            require(len(pow_set(S, h)) == len(pow_set(X, h)), f"normal form S^{h} mismatch")
            require(len(pow_set(Yu, h)) == len(pow_set(Y, h)), f"normal form Yu^{h} mismatch")
            checks += 1

    # 2. Four-point cross-ratio rigidity, 3-point linear pole recovery, involution & slope invariance
    for u, c, d in [
        (Fraction(2), Fraction(3), Fraction(5)),
        (Fraction(-3, 2), Fraction(7, 4), Fraction(11, 5)),
        (Fraction(5, 7), Fraction(-2, 3), Fraction(13, 2)),
    ]:
        bs = [Fraction(1), Fraction(2), Fraction(4), Fraction(7)]
        for b in bs:
            require(b != d, "test abscissa hits pole")
        zs = [c * (u * b - d) / (d - b) for b in bs]
        for b, z in zip(bs, zs):
            require(d * (z + c) == b * (z + u * c), "point not on Case-4 hyperbola")
        # 4-point cross-ratio rigidity
        cr_z = cross_ratio(zs[0], zs[1], zs[2], zs[3])
        cr_b = cross_ratio(bs[0], bs[1], bs[2], bs[3])
        require(cr_z == cr_b, "4-point cross-ratio rigidity failed")
        # 3-point linear pole recovery
        cr_pole = cross_ratio(bs[0], bs[1], bs[2], d)
        ratio_z = (zs[0] - zs[2]) / (zs[1] - zs[2])
        require(cr_pole == ratio_z, "3-point linear pole recovery failed")
        # Involution & exact slope invariance
        b0, z0 = bs[0], zs[0]
        a0 = z0 / c
        require((u / a0 + u) / (u / a0 + 1) == u / ((a0 + u) / (a0 + 1)), "involution failed")
        deriv_direct = (u - 1) * c * d / ((b0 - d) ** 2)
        def slope_fn(c_val: Fraction) -> Fraction:
            return -((z0 + c_val) * (z0 + u * c_val)) / ((1 - u) * b0 * c_val)
        require(deriv_direct == slope_fn(c), "exact derivative formula failed")
        c_ghost = (z0 * z0) / (u * c)
        require(slope_fn(c_ghost) == slope_fn(c), "ghost-branch slope invariance failed")
        checks += 1

    # 3. Three SOP-27 T4 obstruction certificates
    # 3a. 2x2 independent product space: exact probabilities for W(a,c) = a + c
    pts = [(a, c) for a in (0, 1) for c in (0, 1)]
    # P(c = 1) = 1/2, fibres of W = a+c have sizes (1, 2, 1), only W=1 has non-trivial conditional prob 1/2
    w_fibres: dict[int, list[tuple[int, int]]] = {}
    for p in pts:
        w_fibres.setdefault(p[0] + p[1], []).append(p)
    require(len(w_fibres[0]) == 1 and len(w_fibres[1]) == 2 and len(w_fibres[2]) == 1,
            "2x2 fibre sizes mismatch")
    # Check single-valued predictor error on W=1 for L = 50 across test values
    L = Fraction(50)
    for g1 in [Fraction(-10), Fraction(0), Fraction(49), Fraction(50), Fraction(51), Fraction(100)]:
        bad_count = sum(
            1 for a, c in pts
            if abs((2 * L if c == 1 else Fraction(0)) - (Fraction(0) if a + c == 0 else (2 * L if a + c == 2 else g1))) >= L
        )
        require(Fraction(bad_count, 4) >= Fraction(1, 4), "2-branch single-predictor lower bound failed")
        checks += 1

    # 3b. Monomial-annulus flattening for k in 2..12 and a across [2^k, 2^(2k)]
    for k in range(2, 13):
        P = Fraction(2 ** k)
        u = Fraction(2 ** (3 * k))
        for a in [P, P + 1, P * P // 2, P * P - 1, P * P]:
            rel_err = abs(((a + u) / (a + 1) - u / a) / (u / a))
            slope_err = abs(((a + 1) * (a + u)) / ((u - 1) * a) - 1)
            require(rel_err <= Fraction(2, 2 ** k), f"monomial rel_err failed k={k}, a={a}")
            require(slope_err <= Fraction(5, 2 ** k), f"monomial slope_err failed k={k}, a={a}")
            checks += 1

    # 3c. Exponential-spacing archimedean quantile rigidity for N = 2..15
    for N in range(2, 16):
        B = [Fraction(2 ** i) for i in range(1, N + 1)]
        for j in range(1, N + 1):
            center = Fraction(2 ** j)
            closed_cnt = sum(1 for x in B if abs(center - x) <= center)
            strict_cnt = sum(1 for x in B if abs(center - x) < Fraction(2 ** (j - 1)))
            require(closed_cnt >= j, f"exp quantile closed ball failed N={N}, j={j}")
            require(strict_cnt == 1, f"exp quantile strict ball failed N={N}, j={j}")
            checks += 1

    return checks


def main() -> None:
    c1 = check_module1_sharp_iterated()
    c2 = check_module2_stratified_descent()
    c3 = check_module3_mobius_rigidity()
    total = c1 + c2 + c3
    print(f"ORACLE_PASS module1={c1} module2={c2} module3={c3} total={total}")


if __name__ == "__main__":
    main()
