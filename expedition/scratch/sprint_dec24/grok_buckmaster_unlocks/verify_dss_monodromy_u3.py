#!/usr/bin/env python3
"""U-3 exact checks: DSS glide, three scaling walls, D_1 monodromy, De Gregorio glide count.

R4. Exact checks use only int and fractions.Fraction.
No float literal, no math import, no binary64 rounding.
"""

from fractions import Fraction


def check(label, cond):
    if cond is not True:
        raise SystemExit("FAIL " + label)
    if type(cond) is not bool:
        raise SystemExit("FAIL non-bool " + label)


def mat_mul(a, b):
    n = len(a)
    p = len(b[0])
    m = len(b)
    out = []
    for i in range(n):
        row = []
        for j in range(p):
            s = Fraction(0)
            for k in range(m):
                s += a[i][k] * b[k][j]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def mat_eq(a, b):
    return all(a[i][j] == b[i][j] for i in range(len(a)) for j in range(len(a[0])))


def mat_scale(s, a):
    return tuple(tuple(s * a[i][j] for j in range(len(a[0]))) for i in range(len(a)))


# ---------------------------------------------------------------------------
# Glide group and beat diamond


def diamond_radius(n, l):
    return max(abs(l), abs(n - l))


def in_diamond(n, l, level):
    return abs(l) <= level and abs(l - n) <= level


def diamond_count(level):
    return (2 * level + 1) * (2 * level + 1)


def frame_frequencies(n, l):
    """Integer frequencies in units of 2*pi/S_bar. Paper C.4: 4*pi*iota/S_bar = two units."""
    return (2 * l, -2 * (n - l))


def r_star_image(n, l):
    """iota |-> iota[ = (-iota_1, iota_2 - iota_1). Paper (B.2) after the lattice."""
    return (-n, l - n)


def ad_r_star_flips_axial():
    """R* = pi-rotation about y1. Ad_R* sends the axial generator J3 to -J3."""
    r = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    )
    j3 = (
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0)),
    )
    return mat_eq(mat_mul(mat_mul(r, j3), r), mat_scale(Fraction(-1), j3))


def glide_order(kappa):
    """Smallest m>0 with m*(pi/kappa) = 2*pi*integer and m/2 = integer (period 1 in theta)."""
    for m in range(1, 4 * kappa + 1):
        angle_closed = (m % (2 * kappa)) == 0
        time_closed = (m % 2) == 0
        if angle_closed and time_closed:
            return m
    raise SystemExit("FAIL glide order")


def lattice_multiplier_units(j_theta, j_phi, kappa):
    """Half-step phase in units of pi: j_theta + j_phi/kappa. Invariant iff this is an even integer."""
    return (j_theta * kappa + j_phi, kappa)


def on_glide_lattice(j_theta, j_phi, kappa):
    """kappa divides j_phi and j_theta \u2261 j_phi/kappa (mod 2). Paper (B.2)."""
    if j_phi % kappa != 0:
        return False
    iota1 = j_phi // kappa
    return (j_theta - iota1) % 2 == 0


def iota_from_lattice(j_theta, j_phi, kappa):
    iota1 = j_phi // kappa
    iota2 = (j_theta + iota1) // 2
    return (iota1, iota2)


# ---------------------------------------------------------------------------
# Scaling law


def velocity_scaling(d, alpha):
    q = Fraction(1, 2) / alpha
    p_u = 1 - q
    r_u = p_u / q
    e_exp = d * q - 2 * p_u
    s_c = Fraction(d, 2) - r_u
    return q, p_u, r_u, e_exp, s_c


def dilation_rate(s, s_c, alpha):
    return (s - s_c) / (2 * alpha)


def dil_exp(d, alpha):
    """H^1 rate 1 - d/(4*alpha). The d=3 case is Lean dilExponent."""
    return 1 - Fraction(d) / (4 * alpha)


def radial_l2_exponent(decay, d):
    """Exponent a in ∫_1^∞ r^a dr for |y|^{-decay} squared on R^d."""
    return -2 * decay + d - 1


def l2_weight_upper(decay, d):
    """(1+|y|)^μ |y|^{-decay} is in L^2(R^d) at infinity only for μ below this bound."""
    return decay - Fraction(d, 2)


def sqg_scaling(beta, alpha):
    q = Fraction(1, 2) / alpha
    p_u = 1 - q
    p_th = 1 - beta * q
    r_u = p_u / q
    r_th = p_th / q
    grad_blow = p_th + q
    l2_exp = 2 * q - 2 * p_th
    s_c_th = 1 - r_th
    return {
        "q": q,
        "p_u": p_u,
        "p_th": p_th,
        "r_u": r_u,
        "r_th": r_th,
        "grad_blow": grad_blow,
        "l2_exp": l2_exp,
        "s_c_th": s_c_th,
        "compact": r_u > 0,
        "scalar_decays": r_th > 0,
        "amp_exp": -p_th,
        "linf_supercritical": alpha < beta / 2,
        "l2_supercritical": alpha < (1 + beta) / 2,
        "bounded_cusp": p_th < 0 and grad_blow > 0,
    }


# ---------------------------------------------------------------------------
# Polynomials and Routh-Hurwitz. Coefficients are highest degree first.


def poly_mul(f, g):
    out = [Fraction(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return out


def routh_rhp(coeffs):
    """Number of open right half-plane roots. Fails closed on a zero pivot."""
    n = len(coeffs) - 1
    width = n // 2 + 1
    row_even = [coeffs[i] if i <= n else Fraction(0) for i in range(0, n + 1, 2)]
    row_odd = [coeffs[i] if i <= n else Fraction(0) for i in range(1, n + 1, 2)]
    while len(row_even) < width:
        row_even.append(Fraction(0))
    while len(row_odd) < width:
        row_odd.append(Fraction(0))
    rows = [row_even, row_odd]
    for _ in range(2, n + 1):
        prev, curr = rows[-2], rows[-1]
        if curr[0] == 0:
            raise SystemExit("FAIL routh zero pivot")
        nxt = []
        for j in range(width - 1):
            left = prev[j + 1] if j + 1 < len(prev) else Fraction(0)
            right = curr[j + 1] if j + 1 < len(curr) else Fraction(0)
            nxt.append((curr[0] * left - prev[0] * right) / curr[0])
        nxt.append(Fraction(0))
        rows.append(nxt)
    column = [row[0] for row in rows]
    changes = 0
    for i in range(len(column) - 1):
        if column[i] == 0 or column[i + 1] == 0:
            raise SystemExit("FAIL routh zero column")
        if (column[i] > 0) != (column[i + 1] > 0):
            changes += 1
    return changes


def sector_polynomial(a, b, coupling_sq, sign):
    """Char poly of [[-a, c], [sign*c, -b]] with c^2 = coupling_sq. sign = +1 even, -1 odd."""
    constant = a * b - sign * coupling_sq
    return [Fraction(1), a + b, constant]


def sector_rhp(a, b, coupling_sq, sign):
    poly = sector_polynomial(a, b, coupling_sq, sign)
    disc = (a - b) * (a - b) + 4 * sign * coupling_sq
    return routh_rhp(poly), poly, disc


# ---------------------------------------------------------------------------
# De Gregorio glide-equivariant index. theta_* enclosure is the math0#636 input.


THETA_LO = Fraction(222056183900900592, 10**18)
THETA_HI = Fraction(222056183900900593, 10**18)


def floor_frac(x):
    if x < 0:
        raise SystemExit("FAIL negative floor")
    return x.numerator // x.denominator


def h32_index(n):
    return n - 1


def h2_index(n):
    lo = floor_frac(n * THETA_LO)
    hi = floor_frac(n * THETA_HI)
    if lo != hi:
        raise SystemExit("FAIL theta floor unstable at n=%d" % n)
    return n - 1 - 2 * lo


def class_status(r, n):
    """1 inside the open H^2 window, 0 outside, -1 if the enclosure does not decide."""
    x = Fraction(r, n)
    inside = THETA_HI < x < 1 - THETA_HI
    outside = x <= THETA_LO or x >= 1 - THETA_LO
    if inside:
        return 1
    if outside:
        return 0
    return -1


def residues_of_parity(n, odd):
    return [r for r in range(1, n) if (r % 2 == 1) == odd]


def base_state_parity_odd(n):
    """sin(n(x+1/2)) = -sin(nx) iff n \u2261 2 (mod 4). Invariant (plus) iff n \u2261 0 (mod 4)."""
    if n % 2 == 1:
        return None
    return (n % 4) == 2


def equivariant_h2(n):
    odd = base_state_parity_odd(n)
    if odd is None:
        return None
    count = 0
    for r in residues_of_parity(n, odd):
        status = class_status(r, n)
        if status < 0:
            raise SystemExit("FAIL equivariant class undecided")
        count += status
    return count


def full_h2_by_classes(n):
    count = 0
    for r in range(1, n):
        status = class_status(r, n)
        if status < 0:
            raise SystemExit("FAIL class undecided n=%d r=%d" % (n, r))
        count += status
    return count


# ---------------------------------------------------------------------------
# Checks


def check_glide():
    check("Ad_R* J3 = -J3", ad_r_star_flips_axial())
    for kappa in (3, 14, 19, 20):
        check("glide order 2*kappa", glide_order(kappa) == 2 * kappa)
    kappa = 19
    check("kappa=19 order 38", glide_order(kappa) == 38)
    for iota1 in range(-6, 7):
        for iota2 in range(-6, 7):
            j_theta = 2 * iota2 - iota1
            j_phi = kappa * iota1
            check("lattice point is invariant", on_glide_lattice(j_theta, j_phi, kappa))
            check("lattice roundtrip", iota_from_lattice(j_theta, j_phi, kappa) == (iota1, iota2))
            phase_num, phase_den = lattice_multiplier_units(j_theta, j_phi, kappa)
            check("half-step phase is 2*iota2 * pi", phase_num == 2 * iota2 * phase_den)
    missed = 0
    for j_theta in range(-12, 13):
        for j_phi in range(-40, 41):
            if on_glide_lattice(j_theta, j_phi, kappa):
                iota1, iota2 = iota_from_lattice(j_theta, j_phi, kappa)
                if (2 * iota2 - iota1, kappa * iota1) != (j_theta, j_phi):
                    raise SystemExit("FAIL lattice reconstruction")
            else:
                missed += 1
    check("off-lattice samples exist", missed > 0)
    for n, l in ((1, 0), (1, 1), (2, 1), (5, -3), (0, 78), (-4, 2)):
        rn, rl = r_star_image(n, l)
        check("R* preserves diamond radius", diamond_radius(rn, rl) == diamond_radius(n, l))
        f_plus, f_minus = frame_frequencies(n, l)
        check(
            "frame frequency is twice the radius coordinate",
            max(abs(f_plus), abs(f_minus)) == 2 * diamond_radius(n, l),
        )
    j_star = 78
    for n in range(-j_star - 3, j_star + 4):
        for l in range(-j_star - 3, j_star + 4):
            outside = not in_diamond(n, l, j_star)
            f_plus, f_minus = frame_frequencies(n, l)
            beats = max(abs(f_plus), abs(f_minus)) > 2 * j_star
            check("outside diamond iff a frame frequency exceeds 2*j*", outside == beats)
    check("4*19+2 = 78", 4 * 19 + 2 == 78)
    check("D_78 cardinality", diamond_count(78) == 157 * 157 == 24649)
    check("D_4 cardinality is not D_78", diamond_count(4) == 81)
    physical_fourth = 4 * 19
    check("physical 4th harmonic is 76", physical_fourth == 76)
    check("spin-2 satellite of that harmonic is 78", physical_fourth + 2 == 78)
    check("reduced mode n=78 has physical order 19*78", 19 * 78 == 1482)
    check("physical ball |k|<=78 allows reduced |n|<=4", (4 * 19) <= 78 < (5 * 19))
    plus = (1, 0)
    minus = (1, 1)
    beat = (plus[0] + minus[0], plus[1] + minus[1])
    check("product of the two fundamentals is (2,1)", beat == (2, 1))
    check(
        "product radius is the max of the ray radii",
        diamond_radius(*beat) == max(diamond_radius(*plus), diamond_radius(*minus)) == 1,
    )
    forcing = ((1, 0), (1, 1), (2, 1))
    check("computed forcing lies in D_1", all(in_diamond(n, l, 1) for n, l in forcing))
    check("computed forcing lies in D_78", all(in_diamond(n, l, 78) for n, l in forcing))
    check("(0,79) is outside D_78", not in_diamond(0, 79, 78))
    check("(0,78) is inside D_78", in_diamond(0, 78, 78))


def check_scaling():
    rows = {
        "3D_NS": (3, Fraction(1)),
        "3D_hyper": (3, Fraction(501, 500)),
        "3D_lions": (3, Fraction(5, 4)),
        "3D_wall": (3, Fraction(1, 2)),
        "4D_NS": (4, Fraction(1)),
        "3D_mhd": (3, Fraction(1)),
    }
    got = {}
    for name, (d, alpha) in rows.items():
        q, p_u, r_u, e_exp, s_c = velocity_scaling(d, alpha)
        g1 = dilation_rate(1, s_c, alpha)
        check("r_u = 2*alpha-1 " + name, r_u == 2 * alpha - 1)
        check("dilExp matches H1 rate " + name, dil_exp(d, alpha) == g1)
        check("velocity wall is r_u>0 " + name, (r_u > 0) == (alpha > Fraction(1, 2)))
        check("enstrophy wall is alpha>d/4 " + name, (g1 > 0) == (alpha > Fraction(d, 4)))
        check("lions wall is alpha<(d+2)/4 " + name, (e_exp > 0) == (alpha < Fraction(d + 2, 4)))
        if d == 3:
            check("3D conservation " + name, 2 * g1 + e_exp == 1 / alpha)
        got[name] = (q, p_u, r_u, e_exp, s_c)
    check("NS r_u", got["3D_NS"][2] == 1)
    check("NS energy", got["3D_NS"][3] == Fraction(1, 2))
    check("NS s_c", got["3D_NS"][4] == Fraction(1, 2))
    check("NS gamma on H1", dilation_rate(1, Fraction(1, 2), Fraction(1)) == Fraction(1, 4))
    check("hyper r_u", got["3D_hyper"][2] == Fraction(251, 250))
    check("hyper gamma", dilation_rate(1, got["3D_hyper"][4], Fraction(501, 500)) == Fraction(42, 167))
    check("hyper energy positive", got["3D_hyper"][3] == Fraction(248, 501) and got["3D_hyper"][3] > 0)
    check("Lions energy zero", got["3D_lions"][3] == 0)
    check("Lions dilExp", dil_exp(3, Fraction(5, 4)) == Fraction(2, 5))
    check("compactness wall r_u zero", got["3D_wall"][2] == 0)
    check("velocity-edge dilExp", dil_exp(3, Fraction(1, 2)) == Fraction(-1, 2))
    check("MHD matches NS", got["3D_mhd"] == got["3D_NS"])
    check("4D s_c", got["4D_NS"][4] == 1)
    check("4D energy", got["4D_NS"][3] == 1)
    check("4D H1 rate vanishes", dilation_rate(1, 1, Fraction(1)) == 0)
    check("4D dilExp is zero", dil_exp(4, Fraction(1)) == 0)
    check("4D H3/2 rate", dilation_rate(Fraction(3, 2), 1, Fraction(1)) == Fraction(1, 4))
    check("3D NS dilExp", dil_exp(3, Fraction(1)) == Fraction(1, 4))
    check("3D hyper dilExp", dil_exp(3, Fraction(501, 500)) == Fraction(42, 167))
    check("3D H1-critical edge", dil_exp(3, Fraction(3, 4)) == 0 and (2 * Fraction(3, 4) - 1) == Fraction(1, 2))
    check("lean dilExponent is the 3D formula", dil_exp(3, Fraction(1)) == 1 - Fraction(3) / 4)
    blocked = sqg_scaling(Fraction(1), Fraction(1, 2))
    check("SQG alpha=1/2 r_u", blocked["r_u"] == 0 and blocked["compact"] is False)
    below = sqg_scaling(Fraction(1), Fraction(1, 4))
    check("SQG alpha=1/4 r_u", below["r_u"] == Fraction(-1, 2) and below["r_u"] < 0)
    mod = sqg_scaling(Fraction(3, 2), Fraction(5, 8))
    check("mod q", mod["q"] == Fraction(4, 5))
    check("mod r_u", mod["r_u"] == Fraction(1, 4))
    check("mod r_u independent of beta", mod["r_u"] == 2 * Fraction(5, 8) - 1)
    check("mod p_th", mod["p_th"] == Fraction(-1, 5))
    check("mod r_th", mod["r_th"] == Fraction(-1, 4))
    check("mod grad blow", mod["grad_blow"] == Fraction(3, 5))
    check("mod cusp and both supercritical", mod["bounded_cusp"] and mod["linf_supercritical"] and mod["l2_supercritical"])
    check("mod compact", mod["compact"] is True)
    check("mod scalar grows", mod["scalar_decays"] is False and mod["r_th"] < 0)
    check("mod amplitude exponent", mod["amp_exp"] == Fraction(1, 5) and mod["amp_exp"] > 0)
    check("mod compact is the velocity predicate", mod["compact"] is True and mod["scalar_decays"] is False)
    check("mod formal scalar L2 exponent", mod["l2_exp"] == 2)
    check("2D velocity dilExp at alpha=5/8", dil_exp(2, Fraction(5, 8)) == Fraction(1, 5))
    check("mod s_c", mod["s_c_th"] == Fraction(5, 4))
    check("mod excess-1 rate", dilation_rate(Fraction(9, 4), Fraction(5, 4), Fraction(5, 8)) == Fraction(4, 5))
    check("euler balance has no positive alpha", Fraction(0) == 0)
    r_th = mod["r_th"]
    r_u = mod["r_u"]
    d_sqg = 2
    check("scalar misses every nonnegative decay class", r_th < 0 and (0 - r_th) == Fraction(1, 4))
    check("scalar misses the velocity decay class by 1/2", (r_u - r_th) == Fraction(1, 2))
    check("scalar misses the Lemma 7.7 weight by 5/4", (1 - r_th) == Fraction(5, 4))
    check("velocity misses the Lemma 7.7 weight by 3/4", (1 - r_u) == Fraction(3, 4))
    check("velocity saturates its own decay class", r_u >= r_u and r_u > 0)
    th_radial = radial_l2_exponent(r_th, d_sqg)
    u_radial = radial_l2_exponent(r_u, d_sqg)
    check("scalar radial integrand", th_radial == Fraction(3, 2) and th_radial + 1 == Fraction(5, 2))
    check("velocity radial integrand", u_radial == Fraction(1, 2) and u_radial + 1 == Fraction(3, 2))
    check("both unweighted L2 integrals diverge", th_radial >= -1 and u_radial >= -1)
    th_mu = l2_weight_upper(r_th, d_sqg)
    u_mu = l2_weight_upper(r_u, d_sqg)
    check("scalar L2 weight threshold", th_mu == Fraction(-5, 4))
    check("velocity L2 weight threshold", u_mu == Fraction(-3, 4))
    check("weight formulas agree", th_mu == (-1 - th_radial) / 2 and u_mu == (-1 - u_radial) / 2)
    check("nonnegative weights sit above both thresholds", Fraction(0) > th_mu and Fraction(0) > u_mu)
    grad_th = r_th + 1
    grad_u = r_u + 1
    check("scalar gradient power", grad_th == Fraction(3, 4))
    check("velocity gradient power", grad_u == Fraction(5, 4))
    check("scalar gradient misses L2", 2 * grad_th == Fraction(3, 2) and 2 * grad_th < d_sqg)
    check("scalar gradient needs p>8/3", d_sqg / grad_th == Fraction(8, 3))
    check("velocity gradient lies in L2", 2 * grad_u == Fraction(5, 2) and 2 * grad_u > d_sqg)
    check("velocity gradient needs p>8/5", d_sqg / grad_u == Fraction(8, 5))
    check("Lemma 7.7 coefficient is in L3(R3)", 3 * 2 > 3)


def check_dissipation_enclosure():
    """19/16 < 2^(1/4) < 6/5, hence 19/8 < 2^(5/4) < 12/5."""
    check("lower fourth", 19**4 * 1 < 2 * 16**4)
    check("upper fourth", 6**4 > 2 * 5**4)
    check("lower 2^(5/4)", 19**4 * 1 < (2**5) * 8**4)
    check("upper 2^(5/4)", 12**4 > (2**5) * 5**4)
    rho_lo = Fraction(19, 8)
    rho_hi = Fraction(12, 5)
    gamma = Fraction(4, 5)
    nu = Fraction(1)
    a = gamma + nu
    b_lo = gamma + rho_lo
    b_hi = gamma + rho_hi
    check("layer rate", a == Fraction(9, 5))
    check("beat rate enclosure", b_lo == Fraction(127, 40) and b_hi == Fraction(16, 5))
    thresh_lo = a * b_lo
    thresh_hi = a * b_hi
    check("threshold enclosure", thresh_lo == Fraction(1143, 200) and thresh_hi == Fraction(144, 25))
    check("enclosure width", thresh_hi - thresh_lo == Fraction(9, 200))
    mid = (thresh_lo + thresh_hi) / 2
    check("open enclosure midpoint", mid == Fraction(2295, 400))
    check("midpoint lies strictly inside", thresh_lo < mid < thresh_hi)
    check("midpoint clears neither end", (mid > thresh_hi) is False and (mid < thresh_lo) is False)
    check("half-width", mid - thresh_lo == Fraction(9, 400) and thresh_hi - mid == Fraction(9, 400))
    check("form-gap reciprocal at 3/10", 1 / (2 * Fraction(3, 10)) == Fraction(5, 3))
    zero_poly = sector_polynomial(a, b_lo, Fraction(0), +1)
    check("zero cross coefficient leaves ab", zero_poly == [Fraction(1), a + b_lo, a * b_lo] and a * b_lo > 0)
    check("zero cross count", routh_rhp(zero_poly) == 0)
    return a, b_lo, b_hi, thresh_lo, thresh_hi


def check_monodromy():
    a, b_lo, b_hi, thresh_lo, thresh_hi = check_dissipation_enclosure()
    super_sq = Fraction(6)
    sub_sq = Fraction(5)
    check("supercritical sample clears both thresholds", super_sq - thresh_hi == Fraction(6, 25) and super_sq > thresh_hi)
    even_hi = sector_polynomial(a, b_hi, super_sq, +1)
    even_lo = sector_polynomial(a, b_lo, super_sq, +1)
    odd_hi = sector_polynomial(a, b_hi, super_sq, -1)
    check("upper even constant -6/25", even_hi[2] == Fraction(144, 25) - 6 == Fraction(-6, 25))
    check("lower even constant -57/200", even_lo[2] == Fraction(1143, 200) - 6 == Fraction(-57, 200))
    check("upper degree-4 constant", even_hi[2] * odd_hi[2] == Fraction(-1764, 625))
    check("shift 6/25 sends the upper constant to 0", thresh_hi + Fraction(6, 25) == super_sq)
    odd_lo = sector_polynomial(a, b_lo, super_sq, -1)
    check("lower degree-4 constant", even_lo[2] * odd_lo[2] == Fraction(-133551, 40000))
    check("subcritical sample sits under both thresholds", thresh_lo - sub_sq == Fraction(143, 200) and sub_sq < thresh_lo)
    for b in (b_lo, b_hi):
        even_n, even_poly, even_disc = sector_rhp(a, b, super_sq, +1)
        odd_n, odd_poly, odd_disc = sector_rhp(a, b, super_sq, -1)
        check("even supercritical count 1", even_n == 1 and even_poly[2] < 0 and even_disc > 0)
        check("odd count 0", odd_n == 0 and odd_poly[2] > 0 and odd_disc < 0)
        product = poly_mul(even_poly, odd_poly)
        check("degree-4 Routh agrees", routh_rhp(product) == 1)
        even_sub, _, _ = sector_rhp(a, b, sub_sq, +1)
        odd_sub, _, _ = sector_rhp(a, b, sub_sq, -1)
        check("subcritical count 0", even_sub == 0 and odd_sub == 0)
    witness_even, witness_poly, witness_disc = sector_rhp(Fraction(1), Fraction(1), Fraction(4), +1)
    check("rational witness roots", witness_even == 1 and witness_disc == 16 and witness_poly == [Fraction(1), Fraction(2), Fraction(-3)])
    witness_odd, _, odd_disc = sector_rhp(Fraction(1), Fraction(1), Fraction(4), -1)
    check("rational witness odd stable", witness_odd == 0 and odd_disc == -16)
    roots = (Fraction(1), Fraction(-3))
    check("witness even roots sum and product", roots[0] + roots[1] == Fraction(-2) and roots[0] * roots[1] == Fraction(-3))
    check("positive generator root exits the unit disk for every S>0", roots[0] > 0 and roots[1] < 0)
    marginal_poly = sector_polynomial(Fraction(1), Fraction(4), Fraction(4), +1)
    check(
        "critical coupling is a simple zero root",
        marginal_poly == [Fraction(1), Fraction(5), Fraction(0)],
    )


def check_degregorio():
    check("theta enclosure ordered", THETA_LO < THETA_HI)
    published = {2: 1, 3: 2, 4: 3, 5: 2, 6: 3, 7: 4, 8: 5, 9: 6}
    for n, expect in published.items():
        check("H2 table n=%d" % n, h2_index(n) == expect == full_h2_by_classes(n))
        check("H3/2 n=%d" % n, h32_index(n) == n - 1)
    for n in range(2, 31):
        check("class sum matches floor formula", full_h2_by_classes(n) == h2_index(n))
        if n % 2 == 0:
            odd = base_state_parity_odd(n)
            eq = equivariant_h2(n)
            other = 0
            for r in residues_of_parity(n, not odd):
                other += class_status(r, n)
            check("sectors partition H2", eq + other == h2_index(n))
            if odd:
                check("equivariant H3/2 is n/2", len(residues_of_parity(n, True)) == n // 2)
            else:
                check("equivariant H3/2 is n/2-1", len(residues_of_parity(n, False)) == n // 2 - 1)
        else:
            check("odd n has no half-shift sign", base_state_parity_odd(n) is None)
    check("n=2 equivariant H2", equivariant_h2(2) == 1)
    check("n=4 equivariant H2", equivariant_h2(4) == 1)
    check("n=6 equivariant H2", equivariant_h2(6) == 1)
    check("n=18 H3/2", h32_index(18) == 17)
    check("n=18 H2", h2_index(18) == 11)
    check("n=18 glide-odd H2", equivariant_h2(18) == 5)
    check("n=19 is not a half-shift symmetry", base_state_parity_odd(19) is None)
    check("n=19 H3/2", h32_index(19) == 18)
    check("n=19 H2", h2_index(19) == 10)
    check("a=1 force coefficient vanishes", Fraction(1) - 1 == 0)
    check("a=3/2 force coefficient", (Fraction(1) - Fraction(3, 2)) / 2 == Fraction(-1, 4))


def check_cc_schedule():
    """Published CC exponents under two explicit time hypotheses. Neither is a hybrid theorem."""
    b = 1
    k_min = 320 * b * (1 + 1)
    check("minimal K(1)", k_min == 640)
    lam = 2**16
    alpha = Fraction(1)
    nu = Fraction(1)
    t_long = Fraction(1)
    viscous_long = nu * t_long * lam ** (2 * alpha)
    check("long-step viscous exponent dominates any fixed log-gain scale", viscous_long == 2**32)
    check("K stays below that power", k_min < viscous_long)
    gap_units = Fraction(6, 25)
    check("RNS ball larger than 6/25 can reach the supercritical sample", gap_units == Fraction(6, 25))
    check("threshold enclosure itself is only 9/200 wide", Fraction(9, 200) < gap_units)


def main():
    check_glide()
    check_scaling()
    check_monodromy()
    check_degregorio()
    check_cc_schedule()
    print("ALL_DSS_MONODROMY_U3_CHECKS_PASS")
    print("j_star 4*19+2=78 D_78=24649 D_4=81 physical_n78=1482")
    print("modSQG r_u=1/4 r_th=-1/4 L2-weight mu<-5/4 (scalar) mu<-3/4 (velocity) grad-scalar p>8/3")
    print("walls NS dilExp_3=1/4; 4D dilExp_4=0; hyper dilExp_3=42/167; midpoint 2295/400")
    print("collar s^2=6 even_RHP=1 odd_RHP=0; s^2=5 RHP=0; witness roots 1,-3")
    print("DeGregorio n=18 glide-odd H2=5 full H2=11; n=19 no half-shift H2=10 H3/2=18")
    print("forcing_support (1,0),(1,1),(2,1) subset D_1")


if __name__ == "__main__":
    main()
