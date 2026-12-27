# Pure-integer verification script for ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound
# Zero imports, strictly integer +, -, *.


def pow_int(base, exp):
    res = 1
    i = 0
    while i < exp:
        res = res * base
        i = i + 1
    return res


def xor_bit(a, b):
    if a == b:
        return 0
    return 1


# GF(16) = GF(2)[a] / (a^4 + a + 1), represented as 4-tuples (c0, c1, c2, c3) in {0, 1}^4.
def gf16_zero():
    return (0, 0, 0, 0)


def gf16_one():
    return (1, 0, 0, 0)


def gf16_add(x, y):
    return (
        xor_bit(x[0], y[0]),
        xor_bit(x[1], y[1]),
        xor_bit(x[2], y[2]),
        xor_bit(x[3], y[3]),
    )


def gf16_mul(x, y):
    # Polynomial product mod (a^4 + a + 1) over GF(2), purely via + and *
    p = [0, 0, 0, 0, 0, 0, 0]
    i = 0
    while i < 4:
        j = 0
        while j < 4:
            p[i + j] = xor_bit(p[i + j], x[i] * y[j])
            j = j + 1
        i = i + 1
    # Reduce degree 6, 5, 4 using a^4 = a + 1
    k = 6
    while k >= 4:
        if p[k] == 1:
            p[k - 3] = xor_bit(p[k - 3], 1)
            p[k - 4] = xor_bit(p[k - 4], 1)
            p[k] = 0
        k = k - 1
    return (p[0], p[1], p[2], p[3])


def gf16_pow(x, e):
    res = gf16_one()
    i = 0
    while i < e:
        res = gf16_mul(res, x)
        i = i + 1
    return res


def gf16_all():
    elems = []
    b0 = 0
    while b0 < 2:
        b1 = 0
        while b1 < 2:
            b2 = 0
            while b2 < 2:
                b3 = 0
                while b3 < 2:
                    elems.append((b0, b1, b2, b3))
                    b3 = b3 + 1
                b2 = b2 + 1
            b1 = b1 + 1
        b0 = b0 + 1
    return elems


def gf16_inv(x):
    z = gf16_zero()
    assert x != z
    # In GF(16)*, x^15 = 1 so x^-1 = x^14
    inv = gf16_pow(x, 14)
    assert gf16_mul(x, inv) == gf16_one()
    return inv


def check_gf16_and_t2_splitting():
    elems = gf16_all()
    assert len(elems) == 16
    z = gf16_zero()
    one = gf16_one()

    # Check multiplicative group identity and inverses
    nonzero_count = 0
    for x in elems:
        assert gf16_pow(x, 16) == x
        assert gf16_add(x, x) == z
        if x != z:
            nonzero_count = nonzero_count + 1
            inv = gf16_inv(x)
            assert gf16_mul(inv, x) == one
    assert nonzero_count == 15

    # Identify GF(4) = {x in GF(16) : x^4 = x} and check omega^2 + omega + 1 = 0
    f4 = []
    for x in elems:
        if gf16_pow(x, 4) == x:
            f4.append(x)
    assert len(f4) == 4
    omegas = []
    for x in f4:
        if x != z and x != one:
            assert gf16_add(gf16_add(gf16_mul(x, x), x), one) == z
            omegas.append(x)
    assert len(omegas) == 2

    # Check Omega = {alpha in GF(16) : alpha^4 + alpha != 0}
    omega_set = []
    for a in elems:
        tr = gf16_add(gf16_pow(a, 4), a)
        # Verify Tr maps GF(16) into GF(4)
        assert tr in f4
        if tr != z:
            omega_set.append(a)
    assert len(omega_set) == 12

    # For every alpha in Omega, verify alpha != 0, alpha^3 + 1 != 0,
    # c = alpha^4 / (alpha^3 + 1) in GF(4) \ {0}, and T^4 + T = c has 4 distinct roots in Omega.
    checks = 0
    for a in omega_set:
        assert a != z
        den = gf16_add(gf16_pow(a, 3), one)
        assert den != z
        c = gf16_mul(gf16_pow(a, 4), gf16_inv(den))
        assert c != z
        assert gf16_pow(c, 4) == c
        assert c in f4
        roots = []
        for b in elems:
            if gf16_add(gf16_pow(b, 4), b) == c:
                roots.append(b)
                assert b in omega_set
        assert len(roots) == 4
        checks = checks + 1

    # Verify Artin-Schreier splitting in Step 2 of Theorem 1:
    #   T^2 + T = 0 has exactly 2 distinct roots {0, 1}
    #   T^2 + T = 1 has exactly 2 distinct roots {omega, omega^2}
    #   T^4 + T = 0 has exactly 4 distinct roots = GF(4)
    r0 = []
    r1 = []
    r4 = []
    for b in elems:
        val2 = gf16_add(gf16_mul(b, b), b)
        if val2 == z:
            r0.append(b)
        if val2 == one:
            r1.append(b)
        val4 = gf16_add(gf16_pow(b, 4), b)
        if val4 == z:
            r4.append(b)
    assert len(r0) == 2 and z in r0 and one in r0
    assert len(r1) == 2 and omegas[0] in r1 and omegas[1] in r1
    assert len(r4) == 4
    for x in f4:
        assert x in r4
    # Verify (z^2 + z)^2 + (z^2 + z) == z^4 + z for all z in GF(16)
    for b in elems:
        w = gf16_add(gf16_mul(b, b), b)
        lhs = gf16_add(gf16_mul(w, w), w)
        rhs = gf16_add(gf16_pow(b, 4), b)
        assert lhs == rhs
    print("GF16_AND_T2_SPLITTING_OK omega_size=12 fiber_checks=" + str(checks) + " as_roots=(2,2,4)")


def check_theorem1_inequalities():
    # q = 16, r = 4, even m in {2, 4, 6, 8, 10, 12, 14}
    q = 16
    r = 4
    cases = 0
    for m in [2, 4, 6, 8, 10, 12, 14]:
        # m = 2 * h
        h = 0
        while 2 * h < m:
            h = h + 1
        assert 2 * h == m
        rm = pow_int(r, m)
        rh = pow_int(r, h)
        gm = (rh - 1) * (rh - 1)
        assert gm < rm
        nf_m_lb = (r - 1) * rm + 1
        S = 3 * gm
        assert nf_m_lb - 1 >= S
        t = 8 * gm + 5
        # Verify t is odd: t = 2*(4*gm + 2) + 1
        assert t == 2 * (4 * gm + 2) + 1
        # Divisor D1 = (t - 1) P0 - sum Q_i has deg > 2*gm - 2
        deg_d1 = (t - 1) - S
        assert deg_d1 == 5 * gm + 4
        assert deg_d1 > 2 * gm - 2
        # Two-step Artin-Schreier Hurwitz formula:
        #   2*g(K) - 2 = 2*(2*gm - 2) + (t + 1) = 4*gm + t - 3
        #   2*g(F) - 2 = 2*(4*gm + t - 3) + (t + 1) = 8*gm + 3*t - 5
        two_gk_m2 = 2 * (2 * gm - 2) + (t + 1)
        assert two_gk_m2 == 4 * gm + t - 3
        two_gf_m2 = 2 * two_gk_m2 + (t + 1)
        assert two_gf_m2 == 8 * gm + 3 * t - 5
        gF = 16 * gm + 6
        assert two_gf_m2 == 2 * gF - 2
        # Rational places |Y| = 4*S = 12*gm, N(F) >= 12*gm + 1
        Y = 4 * S
        nf_lb = Y + 1
        assert Y == 12 * gm
        # Divisor G = t * P0_tilde
        degG = t
        assert 0 < degG and degG < gF
        # Con_{F/Fm}((2*gm + 1) P0) = 4*(2*gm + 1) P0_tilde <= t P0_tilde
        assert 4 * (2 * gm + 1) < degG
        # dim_F(G) >= gm + 3 > gm
        dimG_lb = gm + 3
        assert dimG_lb > gm
        # Closure check: D*(gm + 1) <= 2*gm + 1 => D < 2
        assert 2 * (gm + 1) > 2 * gm + 1
        # Bound against Lemma 4.2 / Remark 4.3:
        if m >= 4:
            assert gm >= 225
            assert (q + 1) * degG < 12 * Y
            assert (q + 1) * degG < 12 * nf_lb
        else:
            # At m = 2 (gm = 9), strictly < 13
            assert gm == 9
            assert (q + 1) * degG < 13 * nf_lb
        cases = cases + 1
    print("THEOREM1_INEQUALITIES_OK m_even=2..14 cases=" + str(cases) + " ratio_lt_12_for_m_ge_4=True")


def check_theorem2_inequalities():
    rs = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16]
    checks = 0
    for r in rs:
        q = r * r
        for m in [2, 4, 6, 8]:
            h = 0
            while 2 * h < m:
                h = h + 1
            rm = pow_int(r, m)
            rh = pow_int(r, h)
            gm = (rh - 1) * (rh - 1)
            assert gm < rm
            nf_m_lb = (r - 1) * rm + 1
            assert nf_m_lb > (r - 1) * gm + 1
            # Part 1: G = (2*gm + 1) P0
            degG = 2 * gm + 1
            assert 2 * (gm + 1) > degG
            # (r - 1) * degG * (q + 1) < 3 * (q + 1) * N(F_m)
            assert (r - 1) * degG * (q + 1) < 3 * (q + 1) * nf_m_lb
            checks = checks + 1
            # Part 2: l = gm, G = (gm + l) P0 = 2*gm P0
            degG2 = 2 * gm
            assert (r - 1) * degG2 * (q + 1) < 2 * (q + 1) * nf_m_lb
            if r >= 3:
                assert degG2 < nf_m_lb - 1
            checks = checks + 1
        # Check odd m genus formula g(F_m) = (r^((m-1)/2) - 1)*(r^((m+1)/2) - 1) < r^m
        for m in [1, 3, 5, 7]:
            h = 0
            while 2 * h + 1 < m:
                h = h + 1
            gm_odd = (pow_int(r, h) - 1) * (pow_int(r, h + 1) - 1)
            assert gm_odd < pow_int(r, m)
            nf_m_lb = (r - 1) * pow_int(r, m) + 1
            assert nf_m_lb > (r - 1) * gm_odd + 1
            checks = checks + 1
    # Verify eps in {1/2, 1/4, 1/8, 1/16} with prime power r satisfying 2 / (r - 1) <= eps
    # i.e. 2 * eps_den <= r - 1
    for eps_den, r in [(2, 5), (4, 9), (8, 17), (16, 37)]:
        assert 2 * eps_den <= r - 1
        q = r * r
        gm = (r * r - 1) * (r * r - 1)
        rm = pow_int(r, 4)
        nf_lb = (r - 1) * rm + 1
        degG = 2 * gm
        # degG / nf_lb < 1 / eps_den  <=>  degG * eps_den < nf_lb
        assert degG * eps_den < nf_lb
        assert (r - 1) * degG * (q + 1) < 2 * (q + 1) * nf_lb
    print("THEOREM2_INEQUALITIES_OK r_count=10 checks=" + str(checks) + " eps_cases=4")


def check_t2_hurwitz_sanity():
    # Exact check of T_2 floor m=2 genus: 2*g(F_2) - 2 = r*(2*0 - 2) + (r)*(r - 1)*(1 + 1)
    # Poles of x_1^r / (x_1^(r-1) + 1) in F_1: infinity (1 pole) + (r-1) roots of x_1^(r-1)+1=0 = r simple poles.
    # Each simple pole contributes different exponent (r - 1)*(1 + 1) = 2*(r - 1).
    for r in [2, 3, 4, 5, 7, 8, 9]:
        num_poles = 1 + (r - 1)
        diff_deg = num_poles * (r - 1) * 2
        two_g2_m2 = r * (0 - 2) + diff_deg
        expected = (r - 1) * (r - 1)
        assert two_g2_m2 == 2 * expected - 2
    # Also check r=2, m=3: 2 poles of order 1 (at P_inf and P_1), (0,1) unramified => g(F_3) = 3 = (2-1)(4-1)
    two_g3_m2 = 2 * (2 * 1 - 2) + 2 * (2 - 1) * 2
    assert two_g3_m2 == 2 * 3 - 2
    # Check r=4, m=2 Hasse-Weil consistency: N(F_2) >= 49 <= 16 + 1 + 2*4*9 = 89
    assert 49 <= 16 + 1 + 2 * 4 * 9
    # Check r=4, m=4 Hasse-Weil consistency: N(F_4) >= 769 <= 16 + 1 + 2*4*225 = 1817
    assert 769 <= 16 + 1 + 2 * 4 * 225
    print("T2_HURWITZ_SANITY_OK r_count=7 r2_m3_g=3 hasse_weil_ok=True")


def main():
    check_gf16_and_t2_splitting()
    check_theorem1_inequalities()
    check_theorem2_inequalities()
    check_t2_hurwitz_sanity()
    print("ALL_CHECKS_PASSED")


main()
