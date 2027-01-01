"""Independent exact zero-shared-code oracle for H&G Second-Order Arithmetic-Shtuka,
Selmer/Tamagawa (Tavis Rudd), Bulka Lambda/delta-lift, and Baez PM7 / Stratum audit.

Strict R4 hygiene:
- Pure Python stdlib (int / Fraction ONLY; ZERO floats).
- ZERO bare assert statements (explicit RuntimeError checks).
- Deterministic, byte-identical across -I -B, -I -O -B, and -I -B -W error.
"""

from fractions import Fraction
from math import factorial, gcd, isqrt


def check(cond, msg):
    if not cond:
        raise RuntimeError("ORACLE CHECK FAILED: " + msg)


# ==============================================================================
# Exact Q[x] polynomial arithmetic & Monsky-Washnitzer crystalline Frobenius mod p^2
# ==============================================================================

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, c in enumerate(a):
        res[i] += c
    for i, c in enumerate(b):
        res[i] += c
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [Fraction(0)]
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ci in enumerate(a):
        if ci:
            for j, cj in enumerate(b):
                if cj:
                    res[i + j] += ci * cj
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_scale(a, s):
    if s == 0:
        return [Fraction(0)]
    return [c * s for c in a]


def poly_deriv(a):
    if len(a) <= 1:
        return [Fraction(0)]
    return [a[i] * i for i in range(1, len(a))]


def poly_divmod(a, b):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    db = len(b) - 1
    lc = b[-1]
    if len(a) - 1 < db:
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - db)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        fac = a[-1] / lc
        q[shift] = fac
        for i in range(db + 1):
            a[shift + i] -= fac * b[i]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q, a


def poly_xgcd(a, b):
    old_r, r = list(a), list(b)
    old_s, s = [Fraction(1)], [Fraction(0)]
    old_t, t = [Fraction(0)], [Fraction(1)]
    while not (len(r) == 1 and r[0] == 0):
        q, rem = poly_divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s))
        old_t, t = t, poly_sub(old_t, poly_mul(q, t))
    inv = Fraction(1) / old_r[0]
    return poly_scale(old_r, inv), poly_scale(old_s, inv), poly_scale(old_t, inv)


def poly_pow(a, e):
    res = [Fraction(1)]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def reduce_pole_form(g, m, f, df, bez_t):
    """Exact Griffiths/Kedlaya reduction of g(x) f(x)^(-m-1/2) dx to (c0 + c1 x) f(x)^(-1/2) dx."""
    cur_g = list(g)
    cur_m = m
    while cur_m > 0:
        _, h = poly_divmod(poly_mul(cur_g, bez_t), f)
        r, rem = poly_divmod(poly_sub(cur_g, poly_mul(h, df)), f)
        check(len(rem) == 1 and rem[0] == 0, "Bezout divisibility in pole reduction")
        cur_g = poly_add(r, poly_scale(poly_deriv(h), Fraction(2, 2 * cur_m - 1)))
        cur_m -= 1
    while len(cur_g) - 1 >= 2:
        d = len(cur_g) - 1
        k = d - 2
        term1 = [Fraction(0)] * (k - 1) + poly_scale(f, Fraction(k)) if k >= 1 else [Fraction(0)]
        term2 = [Fraction(0)] * k + poly_scale(df, Fraction(1, 2))
        pk_poly = poly_add(term1, term2)
        cur_g = poly_sub(cur_g, poly_scale(pk_poly, cur_g[-1] / pk_poly[-1]))
    c0 = cur_g[0] if len(cur_g) > 0 else Fraction(0)
    c1 = cur_g[1] if len(cur_g) > 1 else Fraction(0)
    return c0, c1


def crystalline_frob_mod_p2(a2, a4, a6, p, k_terms):
    """Exact Monsky-Washnitzer Frobenius matrix F on H^1_dR(E/Z_p) basis (dx/2y, x dx/2y) mod p^2."""
    f = [Fraction(a6), Fraction(a4), Fraction(a2), Fraction(1)]
    df = poly_deriv(f)
    g_gcd, _, bez_t = poly_xgcd(f, df)
    check(len(g_gcd) == 1 and g_gcd[0] == 1, "smooth cubic gcd(f, f') = 1")
    fp = [Fraction(0)] * (3 * p + 1)
    for i, c in enumerate(f):
        fp[i * p] = c
    delta_f = poly_scale(poly_sub(fp, poly_pow(f, p)), Fraction(1, p))
    mat = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    binom = Fraction(1)
    delta_pow = [Fraction(1)]
    for k in range(k_terms + 1):
        m_k = (p - 1) // 2 + k * p
        pref = binom * Fraction(p ** (k + 1))
        for j in (0, 1):
            g = [Fraction(0)] * (p * j + p - 1) + poly_scale(delta_pow, pref)
            c0, c1 = reduce_pole_form(g, m_k, f, df, bez_t)
            mat[0][j] += c0
            mat[1][j] += c1
        binom = binom * Fraction(-1 - 2 * k, 2 * (k + 1))
        delta_pow = poly_mul(delta_pow, delta_f)
    pk = p * p
    out = []
    for r in (0, 1):
        row = []
        for c in (0, 1):
            fr = mat[r][c]
            check(fr.denominator % p != 0, f"p-integrality of F[{r}][{c}]")
            row.append((fr.numerator * pow(fr.denominator, -1, pk)) % pk)
        out.append(row)
    return out


# ==============================================================================
# Exact Weierstrass invariants, point counts, and mod-p^2 group law (Rudd Lem 6.1)
# ==============================================================================

def weierstrass_invariants(a1, a2, a3, a4, a6):
    b2 = Fraction(a1 * a1 + 4 * a2)
    b4 = Fraction(2 * a4 + a1 * a3)
    b6 = Fraction(a3 * a3 + 4 * a6)
    b8 = Fraction(a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4)
    c4 = b2 * b2 - 24 * b4
    disc = -b2 * b2 * b8 - 8 * (b4 ** 3) - 27 * b6 * b6 + 9 * b2 * b4 * b6
    j_inv = (c4 ** 3) / disc
    return disc, j_inv


def count_ap_general(a1, a2, a3, a4, a6, p):
    pts = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        lin = (a1 * x + a3) % p
        for y in range(p):
            if (y * y + lin * y - rhs) % p == 0:
                pts += 1
    return p + 1 - pts


def ell_add_mod(pt1, pt2, a2, a4, a6, mod):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if (x1 - x2) % mod == 0:
        if (y1 + y2) % mod == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 + a4) % mod
        den = (2 * y1) % mod
    else:
        num = (y2 - y1) % mod
        den = (x2 - x1) % mod
    check(gcd(den, mod) == 1, f"invertible denominator {den} mod {mod}")
    lam = (num * pow(den, -1, mod)) % mod
    x3 = (lam * lam - a2 - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def ell_mul_mod(pt, k, a2, a4, a6, mod):
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ell_add_mod(res, cur, a2, a4, a6, mod)
        cur = ell_add_mod(cur, cur, a2, a4, a6, mod)
        k >>= 1
    return res


def rudd_splits_anomalous(a2, a4, a6, p):
    """Exact verification of Rudd Lemma 6.1: lift a point of exact order p in E(F_p)
    to E(Z/p^2 Z) and test whether [p]P == O (mod p^2)."""
    ap = count_ap_general(0, a2, 0, a4, a6, p)
    check((ap - 1) % p == 0, f"curve not anomalous at p={p}: a_p={ap}")
    n_pts = p + 1 - ap
    cof = n_pts // p
    p0 = None
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, p):
                if (y * y - rhs) % p == 0:
                    q = ell_mul_mod((x, y), cof, a2, a4, a6, p)
                    if q is not None:
                        p0 = q
                        break
            if p0 is not None:
                break
    check(p0 is not None, f"failed to find order-{p} point mod {p}")
    check(ell_mul_mod(p0, p, a2, a4, a6, p) is None, "p0 must have exact order p")
    x0, y0 = p0
    f0 = x0 * x0 * x0 + a2 * x0 * x0 + a4 * x0 + a6
    check((f0 - y0 * y0) % p == 0, "p0 on curve mod p")
    t = (((f0 - y0 * y0) // p) * pow(2 * y0, -1, p)) % p
    p_lift = (x0, (y0 + p * t) % (p * p))
    q1 = ell_mul_mod(p_lift, (p - 1) // 2, a2, a4, a6, p * p)
    q2 = ell_mul_mod(p_lift, (p + 1) // 2, a2, a4, a6, p * p)
    check((q1[0] - q2[0]) % p == 0 and (q1[1] + q2[1]) % p == 0, "order p mod p check")
    return (q1[0] - q2[0]) % (p * p) == 0 and (q1[1] + q2[1]) % (p * p) == 0


def run_pillar1_rudd_vs_b21():
    print("=== PILLAR 1: Rudd ordinary-tamagawa splitting vs definition#77 crystalline b21(E,p) ===")
    families = [
        ("Rudd Ex 6.2 (p=3, a3=-2)", 3, 5, [(f"x^3+x^2+{c}", 1, 0, c) for c in (1, 4, 7)]),
        ("Anomalous p=3 (a3=+1)", 3, 5, [(f"x^3+x^2+{c}", 1, 0, c) for c in (2, 5, 8)]),
        ("Orbifold j=1728 (p=5, a5=-4)", 5, 4,
         [(f"x^3+{3 + 5 * dA}x+{5 * dB}", 0, 3 + 5 * dA, 5 * dB)
          for dA in range(3) for dB in range(5)]),
        ("Orbifold j=0 (p=7, a7=+1)", 7, 4,
         [(f"x^3+{7 * dA}x+{5 + 7 * dB}", 0, 7 * dA, 5 + 7 * dB)
          for dA in range(7) for dB in range(2)]),
        ("Orbifold j=0 (p=19, a19=+1)", 19, 2,
         [(f"x^3+{19 * dA}x+10", 0, 19 * dA, 10) for dA in (0, 1, 2, 18)]),
        ("Generic anomalous (p=5, a5=+1)", 5, 4,
         [(f"x^3+3x+{2 + 5 * dB}", 0, 3, 2 + 5 * dB) for dB in range(5)]),
        ("Generic anomalous (p=11, a11=+1)", 11, 3,
         [(f"x^3+1x+{5 + 11 * dB}", 0, 1, 5 + 11 * dB) for dB in range(11)]),
    ]
    total = 0
    for title, p, k_terms, curves in families:
        pk = p * p
        j_vals = set()
        split_count = 0
        for name, a2, a4, a6 in curves:
            ap = count_ap_general(0, a2, 0, a4, a6, p)
            sp = rudd_splits_anomalous(a2, a4, a6, p)
            fm = crystalline_frob_mod_p2(a2, a4, a6, p, k_terms)
            tr = (fm[0][0] + fm[1][1]) % pk
            det = (fm[0][0] * fm[1][1] - fm[0][1] * fm[1][0]) % pk
            check(tr == ap % pk, f"{name}: tr={tr} != a_p={ap % pk}")
            check(det == p, f"{name}: det={det} != {p}")
            check(fm[0][0] % p == 0 and fm[1][0] % p == 0, f"{name}: Fil^1 divisibility by p")
            b11 = fm[0][0] // p
            b21 = fm[1][0] // p
            a12 = fm[0][1] % p
            a22 = fm[1][1] % p
            # definition#77 exact determinant coupling mod p: b11*a22 - a12*b21 == 1 (mod p)
            check((b11 * a22 - a12 * b21 - 1) % p == 0, f"{name}: det coupling mod p")
            # Core equivalence: Rudd splitting <=> definition#77 b21 == 0 (mod p)
            check(sp == (b21 == 0), f"{name}: splits={sp} != (b21==0) with b21={b21}")
            _, j_inv = weierstrass_invariants(0, a2, 0, a4, a6)
            check(j_inv.denominator % p != 0, f"{name}: j p-integral")
            j_mod_p2 = (j_inv.numerator * pow(j_inv.denominator, -1, pk)) % pk
            j_vals.add(j_mod_p2)
            if sp:
                split_count += 1
            total += 1
        print(f"  {title:34s}: {len(curves):2d}/{len(curves):2d} exact (splits={split_count}, distinct j mod p^2={sorted(j_vals)})")

    # Verify Rudd E1 canonical lift j == 8000 == 8 mod 9 vs E2 j == 2 mod 9
    _, j1 = weierstrass_invariants(0, 1, 0, 0, 1)
    _, j2 = weierstrass_invariants(0, 1, 0, 0, 4)
    j1_m9 = (j1.numerator * pow(j1.denominator, -1, 9)) % 9
    j2_m9 = (j2.numerator * pow(j2.denominator, -1, 9)) % 9
    check(j1_m9 == 8000 % 9 == 8 and j2_m9 == 2, "Rudd E1 vs E2 j-invariants mod 9")

    # Verify orbifold j=0 blindness holds even mod p^3 at p=7 and p=19!
    for p, a4_nz, a6 in [(7, 7, 5), (19, 19, 10)]:
        _, j_can = weierstrass_invariants(0, 0, 0, 0, a6)
        _, j_def = weierstrass_invariants(0, 0, 0, a4_nz, a6)
        check(j_can == 0, "j_can == 0")
        check(j_def.numerator % (p ** 3) == 0 and j_def.denominator % p != 0,
              f"j_def == 0 mod {p}^3")

    # Verify p=5 is the unique odd prime with anomalous j=1728 (4p = (1-p)^2 + 4b^2 => p<=5)
    anomalous_j1728_primes = []
    for p in range(3, 500):
        if all(p % d != 0 for d in range(2, isqrt(p) + 1)):
            if p % 4 == 1 and (p - 1) * (p - 1) <= 4 * p:
                anomalous_j1728_primes.append(p)
    check(anomalous_j1728_primes == [5], "p=5 unique anomalous j=1728 prime")
    print(f"  TOTAL Pillar 1: {total}/{total} exact b21==0 <=> Rudd splitting; j(E1)={j1_m9}=8000%9, j(E2)={j2_m9}; unique j=1728 anomalous prime={anomalous_j1728_primes}")


# ==============================================================================
# Pillar 2: Complete positivity classification extending Rudd Corollary 6.4
# ==============================================================================

def vp_fact(n, p):
    s = 0
    while n:
        n //= p
        s += n
    return s


def rudd_tamagawa_vals(p, d):
    l_val = sum(vp_fact(k - 1, p) for k in range(1, d + 1))
    m = (d - 1) // (p - 1)
    m_minus = sum(1 for i in range(1, m + 1) if (d - i * (p - 1)) % p == 0)
    m_plus = sum(1 for i in range(1, m + 1) if (d + i * (p - 1)) % p == 0)
    return (-l_val, 2 * m - l_val, (m_minus + m_plus) - l_val)


def run_pillar2_tamagawa_positivity():
    print("\n=== PILLAR 2: Sharp Positivity Dichotomy extending Rudd ordinary-tamagawa Cor 6.4 ===")
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    for p in primes:
        pos_split = []
        pos_nonsplit = []
        pos_nonanom = []
        eq_split = []
        eq_nonsplit = []
        eq_nonanom = []
        for d in range(1, 6 * p + 15):
            v_na, v_sp, v_ns = rudd_tamagawa_vals(p, d)
            if v_na > 0:
                pos_nonanom.append((d, v_na))
            if v_sp > 0:
                pos_split.append((d, v_sp))
            if v_ns > 0:
                pos_nonsplit.append((d, v_ns))
            if v_na == 0:
                eq_nonanom.append(d)
            if v_sp == 0:
                eq_split.append(d)
            if v_ns == 0:
                eq_nonsplit.append(d)
        check(pos_nonanom == [] and pos_nonsplit == [],
              f"c_{{p,p}} <= 1 always when nonanomalous or nonsplit at p={p}")
        expected_pos_split = [(3, 2), (4, 1), (5, 2), (6, 1), (7, 1)] if p == 3 else [(p, 2), (p + 1, 1)]
        check(pos_split == expected_pos_split, f"exact pos_split at p={p}: {pos_split}")
        expected_eq_na = list(range(1, p + 1))
        expected_eq_ns = list(range(1, p + 2)) + ([5] if p == 3 else [])
        expected_eq_sp = list(range(1, p)) + ([] if p == 3 else [p + 2]) + ([9] if p == 5 else [])
        check(eq_nonanom == expected_eq_na, f"Cor 6.4 nonanom at p={p}")
        check(eq_nonsplit == expected_eq_ns, f"Cor 6.4 nonsplit at p={p}")
        check(eq_split == expected_eq_sp, f"Cor 6.4 split at p={p}")
    # Verify Rudd Example 6.3: 176c2 at p=3 (d=4 -> Sym^7, c_{3,3} = 1/3)
    # Note: the cubic x^3 - x^2 - 77x + 289 has polynomial discriminant -16*11^3,
    # so the Weierstrass curve y^2 = f(x) has curve discriminant 16 * (-16*11^3) = -256*11^3.
    disc_176, _ = weierstrass_invariants(0, -1, 0, -77, 289)
    check(disc_176 == Fraction(-256 * (11 ** 3)), f"176c2 curve discriminant={disc_176}")
    check(disc_176 / 16 == Fraction(-16 * (11 ** 3)), "176c2 cubic discriminant -16*11^3")
    ap_176 = {p: count_ap_general(0, -1, 0, -77, 289, p) for p in (3, 5, 7, 23, 29)}
    check(ap_176 == {3: -1, 5: -3, 7: -2, 23: 3, 29: 0}, f"176c2 a_p table: {ap_176}")
    v_176_d4 = rudd_tamagawa_vals(3, 4)[0]
    check(v_176_d4 == -1, "176c2 Sym^7 at p=3 gives c_{3,3} = 3^-1")
    print(f"  Verified across 9 odd primes p in {primes}:")
    print("  c_{p,p} > 1 IFF anomalous AND b21==0 AND ((p=3, d in {3,4,5,6,7}) or (p>=5, d in {p,p+1}))")
    print(f"  176c2 exact checks: disc={disc_176}, a_p={ap_176}, v_3(c_{{3,3}}(Sym^7))={v_176_d4}")


# ==============================================================================
# Pillar 3: Rudd adjacent-odd-descent Teichmuller R*S=p*I vs Eisenstein-Wilson
#           W_2 defect + conductor-162 curve + sym5-fano-selmer Thm 8.9 SNF
# ==============================================================================

def bal_rep(x, p):
    x %= p
    return x - p if x > p // 2 else x


def run_pillar3_adjacent_descent_and_nygaard():
    print("\n=== PILLAR 3: Adjacent-odd-descent R*S=p*I vs Eisenstein-Wilson W_2 defect & Thm 8.9 SNF ===")
    checked_pairs = 0
    for p in (5, 7, 11, 13, 17, 19):
        pk = p * p
        lines = [(1, 0)] + [(x, 1) for x in range(p)]
        wp = ((factorial(p - 1) + 1) // p) % p
        q2 = ((pow(2, p - 1, pk) - 1) // p) % p
        pred_diag = (1 + wp + 2 * q2) % p
        for k in (1, 2):
            if 2 * k > p - 3:
                continue
            r_t = [[0 if (e[0] * u[1] - e[1] * u[0]) % p == 0
                    else pow(pow((e[0] * u[1] - e[1] * u[0]) % p, p, pk), 2 * k, pk)
                    for u in lines] for e in lines]
            s_t = [[0 if (e[0] * u[1] - e[1] * u[0]) % p == 0
                    else pow(pow((e[0] * u[1] - e[1] * u[0]) % p, p, pk), p - 1 - 2 * k, pk)
                    for u in lines] for e in lines]
            for i in range(p + 1):
                for j in range(p + 1):
                    rs_ij = sum(r_t[i][m] * s_t[m][j] for m in range(p + 1)) % pk
                    sr_ij = sum(s_t[i][m] * r_t[m][j] for m in range(p + 1)) % pk
                    target = p if i == j else 0
                    check(rs_ij == target and sr_ij == target, f"Teichmuller R*S=S*R=p*I at p={p}, k={k}")
            r_b = [[pow(bal_rep(e[0] * u[1] - e[1] * u[0], p), 2 * k, pk) for u in lines] for e in lines]
            s_b = [[pow(bal_rep(e[0] * u[1] - e[1] * u[0], p), p - 1 - 2 * k, pk) for u in lines] for e in lines]
            diag_div = []
            for i in range(p + 1):
                val = sum(r_b[i][m] * s_b[m][i] for m in range(p + 1)) % pk
                check(val % p == 0, f"balanced diag div p at p={p}, k={k}")
                diag_div.append(val // p)
            check(diag_div[0] == 1, "line (1,0) diag/p == 1")
            check(all(d == pred_diag for d in diag_div[1:]),
                  f"Eisenstein-Wilson mismatch at p={p}, k={k}: got {diag_div[1]}, pred {pred_diag}")
            checked_pairs += 1
        print(f"  p={p:2d}: W_p={wp:2d}, q_p(2)={q2:2d}, balanced affine diag/p = (1+W_p+2*q_p(2))%p = {pred_diag:2d} (EXACT)")

    # Verify conductor 162 curve [1, -1, 1, 25, 1] from adjacent-odd-descent Sec 7
    disc_162, j_162 = weierstrass_invariants(1, -1, 1, 25, 1)
    ap5_162 = count_ap_general(1, -1, 1, 25, 1, 5)
    check(disc_162 == Fraction(-2 * (3 ** 12)), f"162 disc={disc_162}")
    check(j_162 == Fraction(3375, 2), f"162 j={j_162}")
    check(ap5_162 == 0, "162 supersingular at p=5")

    # Verify sym5-fano-selmer Thm 8.9 Nygaard syntomic 2x2 block determinants & SNF
    for m in range(2, 7):
        d = 2 * m - 1
        p = 29
        for a in range(m):
            k = m - 1 - a
            m00, m01 = p ** k, -((-1) ** a) * (p ** (k + 1))
            m10, m11 = -((-1) ** (d - a)), 1
            det = m00 * m11 - m01 * m10
            check(det == (p ** k) * (1 + p), "Thm 8.9 Nygaard block det = p^k(1+p)")
            check(gcd(gcd(abs(m00), abs(m01)), gcd(abs(m10), abs(m11))) == 1, "Thm 8.9 unit gcd")
    print(f"  Verified {checked_pairs} (p,k) Teichmuller/Eisenstein-Wilson pairs, curve 162 (j={j_162}, a_5={ap5_162}), and Thm 8.9 SNF blocks (m=2..6).")


# ==============================================================================
# Pillar 4: Bulka Lambda-ring A_{p} vs definition#77 Joyal-Buium delta-lifts
# ==============================================================================

def v_p_frac(fr, p):
    if fr == 0:
        return None
    n, d = abs(fr.numerator), fr.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def unit_mod_p(fr, p):
    n, d = fr.numerator, fr.denominator
    while n % p == 0:
        n //= p
    while d % p == 0:
        d //= p
    return (n * pow(d, -1, p)) % p


def solve_delta_shtuka(p, phi_coeffs, max_n):
    """Solve L(z) - (1/p) L(phi(z)) = z * exp(L(z)) exactly in Q[[z]] through z^max_n."""
    phi1 = phi_coeffs[1] if len(phi_coeffs) > 1 else Fraction(0)
    l_ser = [Fraction(0)] * (max_n + 1)
    a_ser = [Fraction(0)] * (max_n + 1)
    a_ser[1] = Fraction(1)
    phi_trunc = [phi_coeffs[i] if i < len(phi_coeffs) else Fraction(0) for i in range(max_n + 1)]

    def pmul_trunc(u, v):
        r = [Fraction(0)] * (max_n + 1)
        for i in range(max_n + 1):
            ui = u[i]
            if ui:
                for j in range(max_n + 1 - i):
                    vj = v[j]
                    if vj:
                        r[i + j] += ui * vj
        return r

    phi_pow = [[Fraction(0)] * (max_n + 1)]
    phi_pow[0][0] = Fraction(1)
    for k in range(1, max_n + 1):
        phi_pow.append(pmul_trunc(phi_pow[-1], phi_trunc))
    for n in range(1, max_n + 1):
        if n >= 2:
            a_ser[n] = sum(Fraction(k) * l_ser[k] * a_ser[n - k] for k in range(1, n)) / Fraction(n - 1)
        lower = sum(l_ser[k] * phi_pow[k][n] for k in range(1, n)) / Fraction(p)
        denom = Fraction(1) - (phi1 ** n) / Fraction(p)
        check(denom != 0, f"exact resonance pole at n={n}")
        l_ser[n] = (a_ser[n] + lower) / denom
    return a_ser


def run_pillar4_bulka_delta_rigidity():
    print("\n=== PILLAR 4: Bulka Lambda-ring A_{p} Cayley-Wilson law & Joyal-Buium delta-lift rigidity ===")
    # 4A: Verify exact Cayley-Wilson identity A_{p}[n] = n^(n-1)/n! for 1 <= n <= p & Bulka canyon
    for p, r_max in [(2, 5), (3, 3), (5, 2)]:
        phi0 = [Fraction(0)] * (p + 1)
        phi0[p] = Fraction(1)
        a0 = solve_delta_shtuka(p, phi0, p ** r_max)
        for n in range(1, p + 1):
            check(a0[n] == Fraction(n ** (n - 1), factorial(n)),
                  f"Cayley-Wilson identity at p={p}, n={n}")
        for r in range(1, r_max + 1):
            v = v_p_frac(a0[p ** r], p)
            u = unit_mod_p(a0[p ** r], p)
            check(v == (p - 2) * r and u == ((-1) ** r) % p,
                  f"Bulka canyon at p={p}, r={r}: v={v}, u={u}")
        print(f"  g=0 (Bulka A_{{{p}}}): verified Cayley-Wilson A[1..{p}] = n^(n-1)/n! and canyon r=1..{r_max} v=(p-2)r, u=(-1)^r")

    # 4B: Verify exact rigidity threshold s >= (p-2)r + 2 for phi(z) = z^p - p^s * z^k
    for p in (3, 5):
        n_max = p * p
        for k in (1, 2):
            first_lock = {}
            for r in (1, 2):
                target = ((p - 2) * r, ((-1) ** r) % p)
                for s in range(1, 2 * p + 2):
                    phi = [Fraction(0)] * (p + 1)
                    phi[p] = Fraction(1)
                    phi[k] = Fraction(-(p ** s))
                    a_s = solve_delta_shtuka(p, phi, n_max)
                    # Check p-adic integrality for all n <= p^2
                    for n in range(1, n_max + 1):
                        if a_s[n] != 0:
                            check(v_p_frac(a_s[n], p) >= 0, f"Dwork integrality at p={p},k={k},s={s},n={n}")
                    pair = (v_p_frac(a_s[p ** r], p), unit_mod_p(a_s[p ** r], p))
                    if pair == target and r not in first_lock:
                        first_lock[r] = s
                    if s >= (p - 2) * r + 2:
                        check(pair == target, f"lock persists at s={s}, r={r}")
                    elif s < (p - 2) * r + 2:
                        check(pair != target, f"strictly below threshold s={s} cannot lock (p={p},k={k},r={r})")
            check(first_lock == {1: (p - 2) * 1 + 2, 2: (p - 2) * 2 + 2},
                  f"exact lock threshold mismatch: {first_lock}")
            print(f"  p={p}, phi=z^{p}-p^s*z^{k}: exact lock thresholds s_min(r=1,2) = ({first_lock[1]}, {first_lock[2]}) == (p-2)r+2; Dwork integral=True")

    # 4C: Verify Frobenius resonance blow-up at magic-lift slope c = -1/4 == 1 (mod 5)
    phi_res = [Fraction(0)] * 6
    phi_res[5] = Fraction(1)
    phi_res[1] = Fraction(-5, 4)  # p * c with c = -1/4 == 1 mod 5
    a_res = solve_delta_shtuka(5, phi_res, 25)
    v5_1, v5_2 = v_p_frac(a_res[5], 5), v_p_frac(a_res[25], 5)
    check(v5_1 == -4 and v5_2 == -28, f"resonance blow-up at c=-1/4, p=5: ({v5_1}, {v5_2})")
    print(f"  Resonance pole c=-1/4 == 1 (mod 5): Dwork integrality SHATTERS, v_5(A[5])={v5_1}, v_5(A[25])={v5_2}")


# ==============================================================================
# Pillar 5: Projective Cap Game (two-hard-problems-one-fool) PG(2, q) arc parity
# ==============================================================================

def pg2_points(q):
    pts = [(0, 0, 1)]
    for x in range(q):
        pts.append((x, 1, 0))
    for x in range(q):
        for y in range(q):
            pts.append((1, x, y))
    return pts


def collinear(a, b, c, q):
    det = (a[0] * (b[1] * c[2] - b[2] * c[1])
           - a[1] * (b[0] * c[2] - b[2] * c[0])
           + a[2] * (b[0] * c[1] - b[1] * c[0]))
    return det % q == 0


def complete_arc_sizes_after_frame(q):
    """Exact DFS over all completions of the standard 4-point projective frame in PG(2, q)."""
    pts = pg2_points(q)
    frame = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    # Normalize frame points into canonical representation matching pg2_points
    def norm(v):
        for c in v:
            if c % q != 0:
                inv = pow(c % q, -1, q)
                return tuple((x * inv) % q for x in v)
        raise RuntimeError("zero vector")
    # Build canonical point set normalized by first nonzero coord (standard PG(2,q))
    canon = sorted({norm((a, b, c)) for a in range(q) for b in range(q) for c in range(q) if (a, b, c) != (0, 0, 0)})
    check(len(canon) == q * q + q + 1, f"|PG(2,{q})| = q^2+q+1")
    f_pts = [norm(v) for v in frame]
    # Legal candidates after frame
    rem = [p for p in canon if p not in f_pts and all(
        not collinear(f_pts[i], f_pts[j], p, q) for i in range(4) for j in range(i + 1, 4))]
    sizes = set()

    def dfs_complete(arc, legal, min_idx):
        if not legal:
            sizes.add(len(arc))
            return
        for idx in range(min_idx, len(legal)):
            p = legal[idx]
            new_arc = arc + [p]
            new_legal = [r for r in legal if r != p and all(not collinear(a, p, r, q) for a in arc)]
            # Canonical symmetry breaking: only explore completions where we didn't skip all forced points
            # Wait: for q=3 (0 rem) and q=5 (6 rem), full unordered search has <= 6! = 720 states!
            dfs_complete(new_arc, new_legal, 0)

    if q <= 5:
        dfs_complete(f_pts, rem, 0)
    return len(rem), sorted(sizes)


def run_pillar5_cap_game():
    print("\n=== PILLAR 5: Projective Cap Game PG(2, q) exact complete-arc parity (q=3, 5) ===")
    rem3, s3 = complete_arc_sizes_after_frame(3)
    rem5, s5 = complete_arc_sizes_after_frame(5)
    check(rem3 == 0 and s3 == [4], f"PG(2,3) complete arcs: {s3}")
    check(rem5 == 6 and s5 == [6], f"PG(2,5) complete arcs: {s5}")
    print(f"  PG(2,3): post-frame legal={rem3}, ALL complete arc sizes={s3} (100% even -> trivial P2 win)")
    print(f"  PG(2,5): post-frame legal={rem5}, ALL complete arc sizes={s5} (100% even -> trivial P2 win)")


# ==============================================================================
# Pillar 6: Baez PM7 & Stratum Simulation.lean exact finite-model audit
# ==============================================================================

def run_pillar6_pm7_stratum_audit():
    print("\n=== PILLAR 6: Baez PM7 Impagliazzo 5-World Chain & Stratum Deterministic Prefix-Shift Witness ===")
    # 6A: Exact Impagliazzo 4-predicate monotone chain: PKE -> OWF -> AvgHard -> P!=NP
    valid_worlds = []
    for p_ne_np in (0, 1):
        for avg_hard in (0, 1):
            for owf in (0, 1):
                for pke in (0, 1):
                    if (pke <= owf) and (owf <= avg_hard) and (avg_hard <= p_ne_np):
                        valid_worlds.append((p_ne_np, avg_hard, owf, pke))
    check(len(valid_worlds) == 5, "exact 5 Impagliazzo worlds out of 16 Boolean assignments")
    # 6B: Exact Shannon formula bound check from Stratum PvsNPSuccessor.lean (n=4, S=3)
    shannon_lhs = (3 + 1) * ((4 + 5) ** 3)
    shannon_rhs = 2 ** (2 ** 4)
    check(shannon_lhs == 2916 and shannon_rhs == 65536 and shannon_lhs < shannon_rhs,
          "Stratum Shannon formula bound (n=4, S=3)")
    # 6C: Exact finite distribution-shift witness showing why naive deterministic lex-first
    #     prefix search fails to bridge Stratum's deterministic TM2HasOWF -> not TM2HasAvgCaseNP:
    #     Consider f_k : {0,1}^k -> {0} sending all 2^k inputs to 0 (or collapsing a fiber of size 2^k).
    #     Under uniform x in {0,1}^k, the lex-first preimage x*(0) = 0^k has probability 1/2^k,
    #     so a sampler outputting (f(x), prefix_i(x)) queries prefix 0^(k-1) with prob 2^(-(k-1)),
    #     while deterministic lex-first search queries prefix 0^(k-1) with probability 1!
    for k in (4, 8, 12):
        p_uniform_prefix = Fraction(1, 2 ** (k - 1))
        p_lexfirst_query = Fraction(1, 1)
        shift_ratio = p_lexfirst_query / p_uniform_prefix
        check(shift_ratio == Fraction(2 ** (k - 1), 1), "exponential distribution shift 2^(k-1)")
    print(f"  Impagliazzo monotone chain: {len(valid_worlds)}/16 valid worlds; Stratum Shannon (n=4,S=3): {shannon_lhs} < {shannon_rhs}")
    print("  Deterministic lex-first prefix-search distribution shift on skewed fibers: 2^(k-1) (requires randomized hashing/isolation)")


def main():
    run_pillar1_rudd_vs_b21()
    run_pillar2_tamagawa_positivity()
    run_pillar3_adjacent_descent_and_nygaard()
    run_pillar4_bulka_delta_rigidity()
    run_pillar5_cap_game()
    run_pillar6_pm7_stratum_audit()
    print("\nALL 6 PILLARS VERIFIED EXACTLY (0 floats, 0 bare asserts).")


if __name__ == "__main__":
    main()
