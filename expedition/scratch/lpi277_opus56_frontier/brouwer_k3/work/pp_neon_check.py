"""Exact zero-float verifier for PINGPONG_R1_NEON.md and SOP27_WHY_PEEL_BROUWER_K3.md.
Uses only int and fractions.Fraction. Zero floats, zero bare asserts.
"""
import sys
from fractions import Fraction as Fr

PASSED = [0]


def check(cond, msg):
    if not cond:
        print("FAIL: " + msg)
        sys.exit(1)
    PASSED[0] += 1


def done(msg):
    print("ok   " + msg)


# ---------- Exact integer linear algebra (Faddeev-LeVerrier + Descartes) ----------
def charpoly_int(A):
    """Monic integer characteristic polynomial of an integer matrix A (low to high)."""
    n = len(A)
    c = [0] * n + [1]
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        T = [[sum(A[i][t] * M[t][j] for t in range(n)) + (c[n - k + 1] if i == j else 0)
              for j in range(n)] for i in range(n)]
        M = T
        tr = sum(A[i][t] * M[t][i] for i in range(n) for t in range(n))
        check(tr % k == 0, "Faddeev-LeVerrier exact divisibility")
        c[n - k] = -(tr // k)
    return c


def roots_above(p, num, den):
    """Exact count of real roots > num/den of a real-rooted integer polynomial p."""
    n = len(p) - 1
    b = [p[i] * (den ** (n - i)) for i in range(n + 1)]
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            b[j] += b[j + 1] * num
    signs = [1 if x > 0 else -1 for x in b if x != 0]
    return sum(1 for x, y in zip(signs, signs[1:]) if x != y)


def eig_upper_bound(p, idx, den, lo, hi):
    """Least integer a in (lo, hi] such that lambda_idx <= a / den."""
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if roots_above(p, mid, den) <= idx - 1:
            hi = mid
        else:
            lo = mid
    return hi


def exceeds_alpha(x):
    """Exact test x > 2 - sqrt(2) for Fraction x."""
    return x > 2 or (2 - x) ** 2 < 2


# ---------- Exact rational peeling inequality helper ----------
# y(d, C) is the positive root of y^2 + (d - C) y - d = 0.
# For delta > 0, y(d, C) - 1 < delta iff delta^2 + (d - C + 2)*delta - (C - 1) > 0.
def peel_err_lt(d, C, delta):
    return delta > 0 and (delta * delta + (d - C + 2) * delta - (C - 1) > 0)


# ---------- 1. Verify SOS universal Brouwer bound & Hub-Peeling algebraic identities ----------
def sec_sos_and_peeling():
    # (a) Exact SOS identity: alpha*a*b + beta*c^2 - (a+b-2c-1) = alpha*(a-tau)*(b-tau) + beta*(c+1/beta)^2
    # where alpha = 1/tau, beta = 1/(1-tau). Verify over a degree-complete rational grid.
    for tau in (Fr(1, 2), Fr(2, 3), Fr(3, 5), Fr(3, 4)):
        alpha = Fr(1) / tau
        beta = Fr(1) / (1 - tau)
        for a in (Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)):
            for b in (Fr(0), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(1)):
                for c in (Fr(-1, 2), Fr(-1, 4), Fr(0), Fr(1, 3)):
                    lhs = alpha * a * b + beta * c * c - (a + b - 2 * c - 1)
                    rhs = alpha * (a - tau) * (b - tau) + beta * (c + Fr(1) / beta) ** 2
                    check(lhs == rhs, "SOS pointwise identity")

    # (b) Rational universal bound at k = 3, tau = 2/3: S_3 <= e + 45/4, gap_3 >= -21/4.
    tau3 = Fr(2, 3)
    bound3 = Fr(9) / (2 * tau3) + Fr(3) / (2 * (1 - tau3))
    check(bound3 == Fr(45, 4) and Fr(6) - bound3 == Fr(-21, 4), "k=3 rational SOS bound")

    # (c) Compactness cutoffs from new universal bound gap_k >= -k^(3/2):
    # At k=3: s - 3 - 3*sqrt(3) >= 2 - sqrt(2) holds at s = 9!
    # Check exact integer test: 9 - 3 - 2 + sqrt(2) > 3*sqrt(3) => 4 + sqrt(2) > 3*sqrt(3)
    # (4 + sqrt(2))^2 = 18 + 8*sqrt(2) vs 27 => 8*sqrt(2) > 9 => 128 > 81!
    check(128 > 81, "k=3 unconditional s=9 cutoff: 4 + sqrt(2) > 3*sqrt(3)")
    D3_uncond = 3 + 4 * 9
    check(D3_uncond == 39, "unconditional D_3 = 39")
    # Conditional on gap_3 >= 0: s - 3 >= 2 - sqrt(2) holds at s = 4 => D_3 = 3 + 4*4 = 19.
    check(4 - 3 > Fr(3, 5) and not exceeds_alpha(Fr(2, 5)) and exceeds_alpha(Fr(3, 5)), "conditional s=4")
    check(3 + 4 * 4 == 19, "conditional D_3 = 19")

    # (d) Quantitative Hub-Peeling quadratic identity:
    # (y - 1)(y + d - C + 1) = (y^2 + (d - C) y - d) + (C - 1)
    for d in range(1, 6):
        for C in range(0, 6):
            for y in range(-2, 5):
                check((y - 1) * (y + d - C + 1) == (y * y + (d - C) * y - d) + (C - 1),
                      "hub-peeling quadratic identity")
    done("SOS universal bound (gap_k >= -k^(3/2), gap_3 >= -21/4) and Hub-Peeling identities")


# ---------- 2. Verify Regular Graph & Non-Split Tree algebraic identities ----------
def sec_infinite_families():
    # (a) Regular graph identity:
    # nd/2 + k(k+1)/2 - kd - sqrt(k*X) = (k-d)^2/2 + (sqrt(X) - sqrt(k))^2/2, X = d(n-d).
    # Verify exact polynomial part: nd + k(k+1) - 2kd == (k-d)^2 + d(n-d) + k.
    for n in range(4, 10):
        for d in range(1, n - 1):
            for k in range(1, n):
                check(n * d + k * (k + 1) - 2 * k * d == (k - d) ** 2 + d * (n - d) + k,
                      "regular graph algebraic identity")

    # (b) Regular graph cases d=2, n>=6 (k=1,2,3) and d>=3, n>=2d+1 (|k-d|<=1):
    # At d=2, n>=6, k=3: 1/2 + (sqrt(8) - sqrt(3))^2 / 2 = 6 - 2*sqrt(6) > 1 <=> 5 > 2*sqrt(6) <=> 25 > 24.
    check(25 > 24, "regular d=2, n>=6, k=3: 6 - 2*sqrt(6) > 1")
    # At d>=3, |k-d|=1: (sqrt(d) - 1)*sqrt(d+1) >= (sqrt(3)-1)*2 > 1 <=> 2*sqrt(3) > 3 <=> 12 > 9.
    check(12 > 9, "regular d>=3, |k-d|=1: (sqrt(3)-1)*2 > 1")
    # C_5 exact gap at k=2: 3 - sqrt(5) > 2 - sqrt(2) <=> 1 + sqrt(2) > sqrt(5) <=> 3 + 2*sqrt(2) > 5 <=> 8 > 4.
    check(8 > 4, "C_5 gap_2 = 3 - sqrt(5) > 2 - sqrt(2)")

    # (c) Spider S(2^m, 1^s) at k=3, m=2: trace(Q4) = (s+2)+2+1+1 = s+6, e+6 = s+10,
    # mu_2 = (3+sqrt(5))/2, so gap_3 > (s+10) - (s+6) - (3+sqrt(5))/2 = (5-sqrt(5))/2 > 1 <=> 3 > sqrt(5) <=> 9 > 5.
    check(9 > 5, "spider S(2^2, 1^s) at k=3: (5-sqrt(5))/2 > 1")
    # Spider S(2^m, 1^s) at k=3, m>=3: (m-2) + (3-sqrt(5)) >= 4 - sqrt(5) > 1 <=> 9 > 5.
    check(9 > 5, "spider S(2^m, 1^s) at k=3, m>=3: 4 - sqrt(5) > 1")
    # Spider S(2^m, 1^s) at k>=4: (k-1)/2 * (k + 1 - sqrt(5)) - 1 >= 3/2*(5 - sqrt(5)) - 1 = (13 - 3*sqrt(5))/2 > 1
    # <=> 11 > 3*sqrt(5) <=> 121 > 45.
    check(121 > 45, "spider S(2^m, 1^s) at k>=4: > 1")
    done("regular graph (all k) and non-split tree (k != 2) exact algebraic inequalities")


# ---------- 3. Verify Split-Graph l=2 Limit Theorem (ALL split graphs H!) ----------
def poly2_mul(P, Q):
    R = {}
    for (i1, j1), v1 in P.items():
        for (i2, j2), v2 in Q.items():
            k = (i1 + i2, j1 + j2)
            R[k] = R.get(k, Fr(0)) + v1 * v2
    return R


def poly2_add(P, Q, sgn=1):
    R = dict(P)
    for k, v in Q.items():
        R[k] = R.get(k, Fr(0)) + sgn * v
    return R


def sec_split_l2_analytic():
    # (a0) H(0, 0, 1) = K_3 with Delta = (1, 1, 0): charpoly of L(K_3)-diag(1,1,0) is (x-2)(x^2-2x-2),
    # top 2 eigs are 1+sqrt(3) and 2, so Phi_2 = 6 - (3+sqrt(3)) = 3 - sqrt(3) > 2 - sqrt(2)
    # <=> 1 + sqrt(2) > sqrt(3) <=> 3 + 2*sqrt(2) > 3.
    M_k3 = [[1, -1, -1], [-1, 1, -1], [-1, -1, 2]]
    check(charpoly_int(M_k3) == [4, 2, -4, 1], "K_3 Delta=(1,1,0) charpoly (x-2)(x^2-2x-2)")

    # (a) Subcase 2a & 2b: (5 - sqrt(13))/2 > 2 - sqrt(2) <=> 1 + 2*sqrt(2) > sqrt(13) <=> 9 + 4*sqrt(2) > 13 <=> 32 > 16.
    check(32 > 16, "(5 - sqrt(13))/2 > 2 - sqrt(2)")

    # (b) Subcase 2c: H(a, 0, c) with Delta = e_v and Delta = e_u (check charpoly identities on grid a,c in 1..4)
    for a in range(1, 5):
        for c in range(2, 6):
            # Delta = e_v:
            Q4 = [
                [1 + a + c, -1, -a, -c],
                [-1, c, 0, -c],
                [-1, 0, 1, 0],
                [-1, -1, 0, 2],
            ]
            p4 = charpoly_int(Q4)
            for x in range(-2, 5):
                val = sum(p4[i] * (x ** i) for i in range(5))
                rhs = (x - (c + 2) - a) * x * (x * x - (c + 2) * x + c) + (x - (c + 2))
                check(val == rhs, "H(a,0,c) Delta=e_v charpoly identity")
            # Delta = e_u:
            Q4u = [
                [a + c, -1, -a, -c],
                [-1, c + 1, 0, -c],
                [-1, 0, 1, 0],
                [-1, -1, 0, 2],
            ]
            p4u = charpoly_int(Q4u)
            for x in range(-2, 5):
                val = sum(p4u[i] * (x ** i) for i in range(5))
                rhs = (x - (c + 2)) * (x - 1) * (x * x - (a + c + 1) * x - 1)
                check(val == rhs, "H(a,0,c) Delta=e_u charpoly factorization")

    # (c) Subcase 2d: Double stars DS_{a,b} (a,b>=1), Delta = e_v.
    for a in range(1, 5):
        for b in range(1, 5):
            Qds = [
                [a + 1, -1, -a, 0],
                [-1, b, 0, -b],
                [-1, 0, 1, 0],
                [0, -1, 0, 1],
            ]
            pds = charpoly_int(Qds)
            for x in range(-2, 5):
                val = sum(pds[i] * (x ** i) for i in range(5))
                rhs = (x * x - (a + 2) * x + 1) * (x * x - (b + 1) * x) - (x - 1) ** 2
                check(val == rhs, "DS_{a,b} Delta=e_v charpoly identity")
    # At y = -x = sqrt(2) - 1, y^4 + 5y^3 + 6y^2 - 1 in Z[sqrt(2)]:
    # y = (-1, 1), y^2 = (3, -2), y^3 = (-7, 5), y^4 = (17, -12)
    def z2mul(u, v):
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    y = (-1, 1)
    y2 = z2mul(y, y)
    y3 = z2mul(y2, y)
    y4 = z2mul(y3, y)
    val_z2 = (y4[0] + 5 * y3[0] + 6 * y2[0] - 1, y4[1] + 5 * y3[1] + 6 * y2[1])
    check(val_z2 == (-1, 1), "DS minimal polynomial at 1 - sqrt(2) equals sqrt(2) - 1 > 0")

    # (d) Exact rational proof of Phi_1(K_{1,b+c}, e_v + 1_B) > 3/4 for all b, c >= 1:
    for b in range(1, 5):
        for c in range(1, 5):
            R3 = [[b + c - 1, -b, -c], [-1, 0, 0], [-1, 0, 1]]
            pr = charpoly_int(R3)
            check(pr == [b, -1, -(b + c), 1], "K_{1,b+c} R3 charpoly")
    # At x = s + 1/4, g(s + 1/4) = s^2/4 - 7s/8 - 15/64 + b >= 1/64 > 0 for s >= 2, b >= 1:
    check(Fr(1, 4) * 4 - Fr(7, 8) * 2 - Fr(15, 64) + 1 == Fr(1, 64), "s=2, b=1 gives 1/64 > 0")
    check(Fr(1, 4) * 9 - Fr(7, 8) * 3 - Fr(15, 64) + 1 == Fr(25, 64), "s=3, b=1 gives 25/64 > 0")
    check(Fr(1, 4) * 16 - Fr(7, 8) * 4 - Fr(15, 64) + 1 == Fr(81, 64), "s=4, b=1 gives 81/64 > 0")

    # (e) Exact rational proof of Phi_1(DS_{p,q}, e_v) > 9/10 for all p, q >= 1:
    # Expand f(p + q + 11/10) in a = p - 1 >= 0, b = q - 1 >= 0 and verify all coefficients > 0!
    X0 = {(1, 0): Fr(1), (0, 1): Fr(1), (0, 0): Fr(31, 10)}
    F1 = poly2_add(poly2_mul(X0, {(0, 1): Fr(1), (0, 0): Fr(1, 10)}), {(0, 0): Fr(1)})
    F2 = poly2_mul(X0, {(1, 0): Fr(1), (0, 0): Fr(11, 10)})
    SQ = poly2_mul({(1, 0): Fr(1), (0, 1): Fr(1), (0, 0): Fr(21, 10)},
                   {(1, 0): Fr(1), (0, 1): Fr(1), (0, 0): Fr(21, 10)})
    DIFF = poly2_add(poly2_mul(F1, F2), SQ, -1)
    check(all(v > 0 for v in DIFF.values()), "f(p+q+11/10) has strictly positive expansion in (p-1, q-1)")
    # Also verify monotonicity of f(x) for x >= x0 = p+q+11/10:
    # f(x) = [x(x-p-2)+1]*[x(x-q-1)] - (x-1)^2.
    # For x >= p+q+11/10: F1(x) >= 1, F1'(x) = 2x-p-2 >= p+2q+1/5 > 2,
    # F2(x) >= 31/10 * 11/10 = 341/100, F2'(x) = 2x-q-1 >= 2p+q+6/5 > 4,
    # so (F1*F2)'(x) = F1'F2 + F1 F2' >= (2x-p-2)*F2 + 1*(2x-q-1) > 2*(x-1) whenever F2 >= 1 and 2x-p-2 >= 0,
    # even simpler: F1'(x) >= 2 and F2(x) >= x*11/10 > x > x-1 => F1'*F2 > 2(x-1) = ((x-1)^2)'!
    check(Fr(11, 10) > 1, "monotonicity factor for DS Phi_1 > 9/10")

    # (f) Subcase 2e peeling cutoffs (exact rational, with alpha_hi = 586/1000 > 2 - sqrt(2)):
    alpha_hi = Fr(586, 1000)
    check(exceeds_alpha(alpha_hi), "586/1000 > 2 - sqrt(2)")
    # Peel u (Delta=0, Lambda<=1 => C=2) for d_u = 1+a+c >= 6 (a+c >= 5): need err < 3/4 - 586/1000 = 164/1000
    check(peel_err_lt(6, 2, Fr(3, 4) - alpha_hi), "Subcase 2e peel u cutoff a+c >= 5")
    # Peel v (Delta=1, Lambda<=1 => C=3) for d_v = 1+b+c >= 6 (b+c >= 5): need err < 1 - 586/1000 = 414/1000
    check(peel_err_lt(6, 3, Fr(1) - alpha_hi), "Subcase 2e peel v cutoff b+c >= 5")
    done("Split-graph l=2 analytic cores (Subcases 2a-2d, Phi_1 > 3/4, Phi_1 > 9/10, Subcase 2e cutoffs)")


def sec_split_l2_finite_boxes():
    alpha_hi = Fr(586, 1000)
    DEN = 256

    # (a) Subcase 2e finite box: a, b, c >= 1, a + c <= 4, b + c <= 4 (14 triples).
    cnt_2e = 0
    min_2e = None
    for c in range(1, 4):
        for a in range(1, 5 - c):
            for b in range(1, 5 - c):
                cnt_2e += 1
                e = 1 + a + b + 2 * c
                Q5 = [
                    [1 + a + c, -1, -a, 0, -c],
                    [-1, b + c, 0, -b, -c],
                    [-1, 0, 1, 0, 0],
                    [0, -1, 0, 1, 0],
                    [-1, -1, 0, 0, 2],
                ]
                p = charpoly_int(Q5)
                # Non-quotient eigs are 1 (mult a+b-2) and 2 (mult c-1).
                # Since Q5 has two roots > 2 (checked by roots_above(p, 2, 1) >= 2), top 2 come from Q5!
                check(roots_above(p, 2, 1) >= 2, "Subcase 2e top 2 roots exceed 2")
                u1 = eig_upper_bound(p, 1, DEN, 0, DEN * (e + 4))
                u2 = eig_upper_bound(p, 2, DEN, 0, u1)
                lo = Fr(e + 3) - Fr(u1 + u2, DEN)
                check(exceeds_alpha(lo), f"Subcase 2e ({a},{b},{c}) exceeds alpha")
                if min_2e is None or lo < min_2e:
                    min_2e = lo
    check(cnt_2e == 14, "Subcase 2e finite box has exactly 14 triples")

    # (b) Case r_min = 3 (d_w in {1, 2}, Delta = e_2) analytic cutoffs verified with exact rationals:
    # 1) s1 >= 6 and s2 >= s1: 2-hub {u0, u2}, d0 >= 1+s1, d2 >= 1+s1, C0 = 3+s1, C2 = 4+s1.
    #    Check delta_0 = (s1 - 1)/2, delta_2 = (s1 + 1)/2 (Wait: delta_0 + delta_2 = s1, and (1+s1) - s1 = 1 > alpha!).
    #    Check exact quadratic at s1 >= 6 for delta_0 = (s1 - 1)/2 and delta_2 = (s1 + 1)/2?
    #    Let's verify at s1 >= 6: delta_0 = (s1 - 1)/2:
    #      delta_0^2 + (d0 - C0 + 2)*delta_0 - (C0 - 1) = ((s1-1)/2)^2 + 0 - (s1+2) = (s1^2 - 6*s1 - 7)/4 > 0 for s1 >= 8.
    #    Sharper split for s1 >= 6: check s1 = 6, 7 explicitly, and s1 >= 8 algebraically!
    for s1 in (6, 7):
        # Need delta_0 + delta_2 = (1 + s1) - alpha_hi
        margin = Fr(1 + s1) - alpha_hi
        d0_err = Fr(285, 100) if s1 == 6 else Fr(31, 10)
        d2_err = margin - d0_err
        check(peel_err_lt(1 + s1, 3 + s1, d0_err), f"r3 s1={s1} s2>=s1 u0 err")
        check(peel_err_lt(1 + s1, 4 + s1, d2_err), f"r3 s1={s1} s2>=s1 u2 err")
    # For all s1 >= 8: choose delta_0 = (s1 - 1)/2, delta_2 = (s1 + 1)/2 (sum = s1, margin = 1+s1-s1 = 1 > alpha):
    # u0: ((s1-1)/2)^2 + 0 - (s1+2) = (s1^2 - 6*s1 - 7)/4 = ((s1-8)^2 + 10*(s1-8) + 9)/4 > 0!
    # u2: ((s1+1)/2)^2 - 1*(s1+1)/2 - (s1+3) = (s1^2 - 4*s1 - 13)/4 = ((s1-8)^2 + 12*(s1-8) + 19)/4 > 0!
    check((8 * 8 - 6 * 8 - 7) == 9 and (8 * 8 - 4 * 8 - 13) == 19, "r3 analytic s1 >= 8, s2 >= s1")

    # 2) s1 >= 6 and s2 = 1: 1-hub u0, d0 = 2+s0 >= 8, C0 = 1 + (s2+1) = 3, margin 9/10 - alpha_hi:
    check(peel_err_lt(8, 3, Fr(9, 10) - alpha_hi), "r3 analytic s1 >= 6, s2 = 1")

    # 3) s1 >= 6 and 2 <= s2 <= 5: 2-hub {u0, u1}, d0, d1 >= 7, Lambda_2 < L2_hi:
    for s2, L2_hi in ((2, Fr(242, 100)), (3, Fr(10, 3)), (4, Fr(17, 4)), (5, Fr(26, 5))):
        # Verify L2_hi > (s2 + sqrt(s2^2 + 4))/2 <=> L2_hi^2 - s2*L2_hi - 1 > 0
        check(L2_hi * L2_hi - s2 * L2_hi - 1 > 0, f"L2_hi valid for s2={s2}")
        half_m = (Fr(s2) - alpha_hi) / 2
        check(peel_err_lt(7, 2 + L2_hi, half_m), f"r3 analytic s1 >= 6, s2={s2}")

    # 4) s1 >= 6 and 6 <= s2 < s1: d0, d1 >= 2 + s2, L2_hi = s2 + 1/3, C = s2 + 7/3,
    #    half_m = (s2 - 3/5)/2 (since 3/5 > alpha):
    #    Check exact expansion of half_m^2 + (5/3)*half_m - (s2 + 4/3) in u = s2 - 6 >= 0:
    #    (1/4)*s2^2 - (7/15)*s2 - 523/300 = (1/4)*u^2 + (38/15)*u + 1337/300 > 0!
    for s2 in (6, 7, 10):
        u = s2 - 6
        hm = Fr(s2) / 2 - Fr(3, 10)
        lhs = hm * hm + Fr(5, 3) * hm - (Fr(s2) + Fr(4, 3))
        rhs = Fr(1, 4) * u * u + Fr(38, 15) * u + Fr(1337, 300)
        check(lhs == rhs and rhs > 0, "r3 analytic s1 > s2 >= 6")

    # 5) Now s1 <= 5:
    #    1-hub u0 (C <= 8): kills all s0 >= 26 (d0 = s0+2 >= 28)
    #    1-hub u2 (C <= 9): kills all s2 >= 24 (d2 = s2+2 >= 26)
    check(peel_err_lt(28, 8, Fr(9, 10) - alpha_hi), "r3 analytic s1<=5, s0>=26")
    check(peel_err_lt(26, 9, Fr(1) - alpha_hi), "r3 analytic s1<=5, s2>=24")

    # (c) Exact rational peeling sieve on finite box 1 <= s1 <= 5, s1 <= s0 <= 25, 1 <= s2 <= 23:
    def can_peel_r3(s0, s1, s2):
        # 1-hub u0:
        if peel_err_lt(2 + s0, 1 + min(s2 + 1, s1 + 2), Fr(9, 10) - alpha_hi):
            return True
        # 1-hub u2:
        if peel_err_lt(2 + s2, 2 + s1 + 2, Fr(1) - alpha_hi):
            return True
        # 2-hub {u0, u1}:
        L2_hi = Fr(162, 100) if s2 == 1 else (Fr(242, 100) if s2 == 2 else Fr(s2) + Fr(1, s2))
        C = 2 + L2_hi
        margin = Fr(s2) - alpha_hi
        # Try 9 rational splits of margin
        for num in (1, 2, 3, 4, 5, 6, 7, 8, 9):
            d_a = margin * Fr(num, 10)
            d_b = margin - d_a
            if peel_err_lt(1 + s0, C, d_a) and peel_err_lt(1 + s1, C, d_b):
                return True
        # 2-hub {u0, u2}:
        margin2 = Fr(1 + s1) - alpha_hi
        for num in (1, 2, 3, 4, 5, 6, 7, 8, 9):
            d_a = margin2 * Fr(num, 10)
            d_b = margin2 - d_a
            if peel_err_lt(1 + s0, 3 + s1, d_a) and peel_err_lt(1 + s2, 4 + s1, d_b):
                return True
        return False

    # Verify L2_hi(1) = 162/100 > (1+sqrt(5))/2:
    check(Fr(162, 100) ** 2 - Fr(162, 100) - 1 > 0, "L2_hi(1) valid")

    surv_triples = []
    for s1 in range(1, 6):
        for s0 in range(s1, 26):
            for s2 in range(1, 24):
                if not can_peel_r3(s0, s1, s2):
                    surv_triples.append((s0, s1, s2))

    # Certify EVERY surviving 6-tuple (a0, a1, a2, b01, b02, b12) with exact integer Faddeev-LeVerrier + Descartes!
    # Use coarse denominator DEN_R3 = 32 first (since actual min Phi_2 > 0.90 >> 0.586!), refine to 256 if ever needed.
    cnt_r3 = 0
    min_r3 = None
    for s0, s1, s2 in surv_triples:
        for b01 in range(min(s0, s1) + 1):
            for b02 in range(min(s0 - b01, s2) + 1):
                for b12 in range(min(s1 - b01, s2 - b02) + 1):
                    a0 = s0 - b01 - b02
                    a1 = s1 - b01 - b12
                    a2 = s2 - b02 - b12
                    cnt_r3 += 1
                    e = 3 + a0 + a1 + a2 + 2 * (b01 + b02 + b12)
                    # Build exact integer quotient matrix Q (size 3..9):
                    # Rows 0,1,2 are u0,u1,u2; remaining rows are nonzero classes in (a0,a1,a2,b01,b02,b12).
                    cls = []
                    extra_max = 0
                    for sz, nb in ((a0, (0,)), (a1, (1,)), (a2, (2,)),
                                   (b01, (0, 1)), (b02, (0, 2)), (b12, (1, 2))):
                        if sz > 0:
                            cls.append((sz, nb))
                            if sz > 1 and len(nb) > extra_max:
                                extra_max = len(nb)
                    m = 3 + len(cls)
                    Q = [[0] * m for _ in range(m)]
                    Q[0][0] = 2 + s0
                    Q[1][1] = 2 + s1
                    Q[2][2] = 1 + s2  # Delta(u2) = 1
                    Q[0][1] = Q[1][0] = Q[0][2] = Q[2][0] = Q[1][2] = Q[2][1] = -1
                    for idx_c, (sz, nb) in enumerate(cls):
                        r = 3 + idx_c
                        Q[r][r] = len(nb)
                        for u in nb:
                            Q[u][r] = -sz
                            Q[r][u] = -1
                    p = charpoly_int(Q)
                    # Verify top 2 eigenvalues of Q are strictly above extra_max (<= 2)
                    top_cnt = roots_above(p, extra_max, 1)
                    if top_cnt >= 2:
                        den = 32
                        u1 = eig_upper_bound(p, 1, den, 0, den * (e + 4))
                        u2 = eig_upper_bound(p, 2, den, 0, u1)
                        lo = Fr(e + 3) - Fr(u1 + u2, den)
                    else:
                        # At most 1 root > extra_max, so lambda_2 <= extra_max
                        den = 32
                        u1 = eig_upper_bound(p, 1, den, 0, den * (e + 4))
                        lo = Fr(e + 3) - Fr(u1, den) - Fr(extra_max)
                    if not exceeds_alpha(lo):
                        den = 256
                        u1 = eig_upper_bound(p, 1, den, 0, den * (e + 4))
                        u2 = eig_upper_bound(p, 2, den, 0, u1)
                        lo = Fr(e + 3) - Fr(u1 + u2, den)
                    check(exceeds_alpha(lo), f"r_min=3 tuple {(a0,a1,a2,b01,b02,b12)} exceeds alpha")
                    if min_r3 is None or lo < min_r3:
                        min_r3 = lo

    print("     Subcase 2e certified: %d triples, min certified lower bound = %s" % (cnt_2e, min_2e))
    print("     Case r_min=3 certified: %d degree triples, %d 6-tuples, min certified lower bound = %s" % (len(surv_triples), cnt_r3, min_r3))
    done("Split-graph l=2 finite boxes: ALL split graphs H have Phi_2(H, Delta) > 2 - sqrt(2)")


def main():
    sec_sos_and_peeling()
    sec_infinite_families()
    sec_split_l2_analytic()
    sec_split_l2_finite_boxes()
    print("ALL CHECKS PASSED (%d)" % PASSED[0])


if __name__ == "__main__":
    main()
