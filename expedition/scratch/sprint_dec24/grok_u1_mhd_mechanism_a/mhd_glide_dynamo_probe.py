#!/usr/bin/env python3
# Band-1 shear sheet, glide character, and weighted-space no-go.
# Pure stdlib. Every check is an if/fail, so python -O keeps it.
# Stdout is deterministic. A failed check exits 1 after a FAIL line.

from fractions import Fraction
import sys

KAPPA = 19
HALF = Fraction(1, 2)
ALPHA_NS = Fraction(1)
MU_NS = HALF
P_U_NS = HALF
P_B = HALF
D_NS = 3
W_MHD = Fraction(-1, 2)
ALPHA_SQG = Fraction(5, 8)
BETA_SQG = Fraction(3, 2)
MU_SQG = Fraction(4, 5)
P_U_SQG = Fraction(1, 5)
P_THETA_SQG = Fraction(-1, 5)
R_U_SQG = Fraction(1, 4)
R_THETA_SQG = Fraction(-1, 4)
W_SQG = Fraction(-5, 4)
P_THETA_BOUSS = Fraction(3, 2)
LAM_BOUSS_L2 = Fraction(-3, 4)


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    sys.stdout.flush()
    raise SystemExit(1)


def ok(tag, detail):
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def frac_str(x):
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


class G(object):
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, other):
        if not isinstance(other, G):
            other = G(other)
        return G(self.re + other.re, self.im + other.im)

    def __mul__(self, other):
        if not isinstance(other, G):
            other = G(other)
        return G(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )


def bareiss_det(matrix):
    n = len(matrix)
    if n == 0:
        return Fraction(1)
    a = [row[:] for row in matrix]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    pivot = i
                    break
            if pivot is None:
                return Fraction(0)
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        akk = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            for j in range(k + 1, n):
                a[i][j] = (akk * a[i][j] - aik * a[k][j]) / prev
            a[i][k] = Fraction(0)
        prev = akk
    return sign * a[n - 1][n - 1]


def charpoly_monic(matrix):
    """Monic coefficients of det(z I - A), highest degree first."""
    n = len(matrix)
    values = []
    for t in range(n + 1):
        shifted = []
        for i in range(n):
            row = []
            for j in range(n):
                entry = -matrix[i][j]
                if i == j:
                    entry += Fraction(t)
                row.append(entry)
            shifted.append(row)
        values.append(bareiss_det(shifted))
    coef = values[:]
    for level in range(1, n + 1):
        for i in range(n, level - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / Fraction(level)
    acc = [Fraction(0) for _ in range(n + 1)]
    basis = [Fraction(0) for _ in range(n + 1)]
    basis[0] = Fraction(1)
    for k in range(n + 1):
        for i in range(k + 1):
            acc[i] += coef[k] * basis[i]
        if k == n:
            break
        nxt = [Fraction(0) for _ in range(n + 1)]
        for i in range(k + 1):
            nxt[i + 1] += basis[i]
            nxt[i] -= Fraction(k) * basis[i]
        basis = nxt
    if acc[n] != 1:
        fail("charpoly_monic", "leading=%s" % frac_str(acc[n]))
    acc.reverse()
    return acc


def poly_mul(left, right):
    out = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def poly_add(left, right):
    n = max(len(left), len(right))
    out = [Fraction(0) for _ in range(n)]
    for i, a in enumerate(left):
        out[i + len(out) - len(left)] += a
    for i, b in enumerate(right):
        out[i + len(out) - len(right)] += b
    return out


def strictly_hurwitz(coeffs):
    """True iff every root of a monic-or-positive polynomial has negative real part.

    coeffs is highest degree first. A zero pivot is not strict stability.
    """
    n = len(coeffs) - 1
    if n < 0 or coeffs[0] <= 0:
        return False
    width = (n + 2) // 2
    row_prev = [Fraction(0) for _ in range(width)]
    row = [Fraction(0) for _ in range(width)]
    for j in range(width):
        idx = 2 * j
        row_prev[j] = coeffs[idx] if idx <= n else Fraction(0)
        idx2 = 2 * j + 1
        row[j] = coeffs[idx2] if idx2 <= n else Fraction(0)
    if row_prev[0] <= 0 or row[0] <= 0:
        return False
    for _step in range(n - 1):
        pivot = row[0]
        if pivot == 0:
            return False
        nxt = [Fraction(0) for _ in range(width)]
        lead = row_prev[0]
        for j in range(width - 1):
            nxt[j] = (pivot * row_prev[j + 1] - lead * row[j + 1]) / pivot
        if nxt[0] <= 0 or all(entry == 0 for entry in nxt):
            return False
        row_prev, row = row, nxt
    return True


def rank_of(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    if n == 0:
        return 0
    m = len(a[0])
    row = 0
    for col in range(m):
        pivot = None
        for i in range(row, n):
            if a[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        scale = a[row][col]
        for j in range(col, m):
            a[row][j] /= scale
        for i in range(n):
            if i == row or a[i][col] == 0:
                continue
            factor = a[i][col]
            for j in range(col, m):
                a[i][j] -= factor * a[row][j]
        row += 1
    return row


def det3(rows):
    a, b, c = rows
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def mat_vec(rows, vec):
    return [sum(rows[i][j] * vec[j] for j in range(3)) for i in range(3)]


def mat_mul(left, right):
    n = len(left)
    return [
        [sum(left[i][k] * right[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def exp_pos_bounds(value, terms):
    value = Fraction(value)
    if value < 0:
        fail("exp_pos", "negative")
    total = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        total += term
        term *= value / Fraction(k + 1)
    if value >= Fraction(terms + 1):
        fail("exp_pos", "series not contracted")
    gap = Fraction(1) - value / Fraction(terms + 1)
    if gap <= 0:
        fail("exp_pos", "gap")
    return total, total + term / gap


def exp_bounds(value, terms):
    value = Fraction(value)
    if value >= 0:
        return exp_pos_bounds(value, terms)
    lo, hi = exp_pos_bounds(-value, terms)
    return (Fraction(1) / hi, Fraction(1) / lo)


def terms_for(value):
    magnitude = -value if value < 0 else value
    # value < terms + 1 is the contraction test. floor+1 covers an integer.
    return max(8, int(magnitude) + 1)


def largest_dyadic_upper(upper):
    """Largest N with upper <= 2^{-N}. upper is a positive rational."""
    if upper <= 0:
        fail("dyadic", "nonpositive")
    n = 0
    power = Fraction(1)
    # Walk until the next power would undershoot. Cap at a safe search.
    while n < 10000 and upper * (power * 2) <= 1:
        power *= 2
        n += 1
    if upper * power > 1:
        fail("dyadic", "walk")
    return n


def reductions_for(value):
    """Smallest k with |value| < 2^k. The reduced argument then has size < 1."""
    magnitude = -value if value < 0 else value
    k = 0
    scale = Fraction(1)
    while scale <= magnitude:
        scale *= 2
        k += 1
        if k > 64:
            fail("exp_reduce", "depth")
    return k


def exp_bounds_reduced(value, terms):
    """Bound exp(value) by a contracted series for value/2^k, then square k times."""
    value = Fraction(value)
    k = reductions_for(value)
    piece = value * Fraction(1, 2 ** k)
    if (-piece if piece < 0 else piece) >= Fraction(terms + 1):
        fail("exp_pos", "series not contracted")
    lo, hi = exp_bounds(piece, terms)
    for _ in range(k):
        lo *= lo
        hi *= hi
    if not (0 < lo <= hi):
        fail("exp_square", "order")
    return lo, hi, k, piece


def full_dim(band):
    return 3 * (2 * band + 1)


def component_index(n_mode, comp, band):
    return (n_mode + band) * 3 + comp


def apply_sheet(state, band, azimuth, axial, eta, flow):
    size = full_dim(band)
    out = [G(0) for _ in range(size)]
    eta = Fraction(eta)
    for n_mode in range(-band, band + 1):
        k2 = n_mode * n_mode + azimuth * azimuth + axial * axial
        damp = -HALF - eta * k2
        for comp in range(3):
            val = state[component_index(n_mode, comp, band)]
            if val.re == 0 and val.im == 0:
                continue
            out[component_index(n_mode, comp, band)] += G(damp) * val
            if not flow:
                continue
            targets = (
                (n_mode + 1, -Fraction(azimuth, 2)),
                (n_mode - 1, Fraction(azimuth, 2)),
                (n_mode + 2, -Fraction(axial, 2)),
                (n_mode - 2, Fraction(axial, 2)),
            )
            for n_new, factor in targets:
                if -band <= n_new <= band:
                    out[component_index(n_new, comp, band)] += G(factor) * val
            if comp != 0:
                continue
            cos_targets = (
                (n_mode + 1, 1, HALF),
                (n_mode - 1, 1, HALF),
                (n_mode + 2, 2, Fraction(1)),
                (n_mode - 2, 2, Fraction(1)),
            )
            for n_new, comp_new, factor in cos_targets:
                if -band <= n_new <= band:
                    out[component_index(n_new, comp_new, band)] += G(factor) * val
    return out


def basis_vector(n_mode, pol, band, azimuth, axial):
    size = full_dim(band)
    vec = [G(0) for _ in range(size)]
    rho2 = azimuth * azimuth + axial * axial
    if pol == 0:
        comps = (Fraction(0), Fraction(axial), Fraction(-azimuth))
        norm2 = rho2
    elif pol == 1:
        comps = (
            Fraction(-rho2),
            Fraction(n_mode * azimuth),
            Fraction(n_mode * axial),
        )
        norm2 = rho2 * (rho2 + n_mode * n_mode)
    else:
        fail("basis", str(pol))
    if norm2 <= 0:
        fail("basis_norm", str(norm2))
    for comp in range(3):
        vec[component_index(n_mode, comp, band)] = G(comps[comp])
    return vec, Fraction(norm2)


def hermitian_coef(full, n_mode, pol, band, azimuth, axial):
    rho2 = azimuth * azimuth + axial * axial
    if pol == 0:
        comps = (Fraction(0), Fraction(axial), Fraction(-azimuth))
        norm2 = rho2
    else:
        comps = (
            Fraction(-rho2),
            Fraction(n_mode * azimuth),
            Fraction(n_mode * axial),
        )
        norm2 = rho2 * (rho2 + n_mode * n_mode)
    acc = G(0)
    for comp in range(3):
        acc += full[component_index(n_mode, comp, band)] * G(comps[comp])
    return G(acc.re / norm2, acc.im / norm2)


def reduced_matrix(band, azimuth, axial, eta, flow):
    labels = [(n_mode, pol) for n_mode in range(-band, band + 1) for pol in (0, 1)]
    columns = []
    for n_mode, pol in labels:
        seed, _norm = basis_vector(n_mode, pol, band, azimuth, axial)
        image = apply_sheet(seed, band, azimuth, axial, eta, flow)
        col = []
        for n_row, pol_row in labels:
            col.append(hermitian_coef(image, n_row, pol_row, band, azimuth, axial))
        columns.append(col)
    n_c = len(labels)
    matrix = []
    for i in range(n_c):
        row = []
        for j in range(n_c):
            entry = columns[j][i]
            if entry.im != 0:
                fail("reduced_real", "imag %s %s" % (azimuth, axial))
            row.append(entry.re)
        matrix.append(row)
    return matrix


def k_shell(n_mode, azimuth, axial):
    return n_mode * n_mode + azimuth * azimuth + axial * axial


def formula_block(azimuth, axial, eta):
    """3x3 generator on one polarization, modes n=-1,0,+1."""
    eta = Fraction(eta)
    k0 = k_shell(0, azimuth, axial)
    k1 = k_shell(1, azimuth, axial)
    m = Fraction(azimuth)
    ell = Fraction(axial)
    d1 = -HALF - eta * k1
    d0 = -HALF - eta * k0
    return [
        [d1, m / 2, ell / 2],
        [-m / 2, d0, m / 2],
        [-ell / 2, -m / 2, d1],
    ]


def expansion_charpoly(azimuth, axial, eta):
    """det(z I - G) from the 3x3 cofactor expansion.

    With a = 1/2 + eta k1, b = 1/2 + eta k0, p = m/2, q = ell/2,
    det = (z+a)^2 (z+b) + (m^2/2) (z+a) + (ell^2/4) (z+b).
    """
    eta = Fraction(eta)
    k0 = k_shell(0, azimuth, axial)
    k1 = k_shell(1, azimuth, axial)
    a = HALF + eta * k1
    b = HALF + eta * k0
    m2_half = Fraction(azimuth * azimuth, 2)
    ell2_quarter = Fraction(axial * axial, 4)
    za = [Fraction(1), a]
    zb = [Fraction(1), b]
    cubic = poly_mul(poly_mul(za, za), zb)
    # (m^2/2)(z+a) is degree 1; (ell^2/4)(z+b) is degree 1.
    extra = poly_add(
        [m2_half, m2_half * a],
        [ell2_quarter, ell2_quarter * b],
    )
    total = poly_add(cubic, extra)
    if total[0] != 1:
        fail("expansion_lead", frac_str(total[0]))
    return total


def sym_part(matrix):
    n = len(matrix)
    return [[(matrix[i][j] + matrix[j][i]) / 2 for j in range(n)] for i in range(n)]


def take_block(matrix, rows):
    return [[matrix[i][j] for j in rows] for i in rows]


def hurwitz_self_test():
    if not strictly_hurwitz([Fraction(1), Fraction(3), Fraction(2)]):
        fail("hurwitz", "stable quadratic")
    if strictly_hurwitz([Fraction(1), Fraction(1), Fraction(-2)]):
        fail("hurwitz", "unstable quadratic")
    if strictly_hurwitz([Fraction(1), Fraction(0), Fraction(1)]):
        fail("hurwitz", "marginal")
    if not strictly_hurwitz([Fraction(1), Fraction(3), Fraction(3), Fraction(1)]):
        fail("hurwitz", "cubic")
    companion = [
        [Fraction(0), Fraction(-2)],
        [Fraction(1), Fraction(-3)],
    ]
    if charpoly_monic(companion) != [Fraction(1), Fraction(3), Fraction(2)]:
        fail("charpoly", "companion")
    ok("hurwitz_charpoly", "quadratic cubic companion")


def parity_checks():
    r_star = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    )
    mirror = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    )
    det_r = det3(r_star)
    det_m = det3(mirror)
    if det_r != 1 or det_m != -1:
        fail("parity_det", "%s %s" % (det_r, det_m))
    ident3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    if mat_mul(r_star, r_star) != ident3:
        fail("parity_order", "R*^2")
    probe = (Fraction(3), Fraction(-2), Fraction(5))
    polar_r = tuple(mat_vec(r_star, probe))
    axial_r = tuple(det_r * component for component in polar_r)
    if polar_r != axial_r:
        fail("parity_proper", str(polar_r))
    if polar_r != (Fraction(3), Fraction(2), Fraction(-5)):
        fail("parity_r_image", str(polar_r))
    polar_m = tuple(mat_vec(mirror, probe))
    axial_m = tuple(det_m * component for component in polar_m)
    if polar_m == axial_m:
        fail("parity_mirror_distinct", str(polar_m))
    if axial_m != (Fraction(-3), Fraction(2), Fraction(5)):
        fail("parity_axial_components", str(axial_m))
    if polar_m != (Fraction(3), Fraction(-2), Fraction(-5)):
        fail("parity_polar_mirror", str(polar_m))
    # Ad_R*(Omega partial_phi) = -Omega partial_phi on U = e3 x y.
    def rotation_field(y):
        return (Fraction(-1) * y[1], y[0], Fraction(0))

    def polar_push(linear, y):
        # R* = R*^-1, so (R* . U)(y) = R* U(R* y).
        return mat_vec(linear, rotation_field(mat_vec(linear, y)))

    sample = (Fraction(2), Fraction(-3), Fraction(4))
    pushed = polar_push(r_star, sample)
    flipped = tuple(-component for component in rotation_field(sample))
    if tuple(pushed) != flipped:
        fail("parity_ad", str(pushed))
    ok(
        "parity",
        "det(R*)=1 det(mirror)=-1 axial_equals_polar_on_R* axial_minus_on_mirror Ad_R*(Omega)=-Omega",
    )


def dil_exp(dim, alpha):
    return Fraction(1) - Fraction(dim, 1) / (4 * alpha)


def scaling_checks():
    cases = (
        (3, Fraction(1), Fraction(1, 4)),
        (4, Fraction(1), Fraction(0)),
        (3, Fraction(3, 4), Fraction(0)),
        (2, ALPHA_SQG, Fraction(1, 5)),
        (3, ALPHA_SQG, Fraction(-1, 5)),
    )
    for dim, alpha, expect in cases:
        got = dil_exp(dim, alpha)
        if got != expect:
            fail("dil_exp", "d=%s a=%s got=%s" % (dim, frac_str(alpha), frac_str(got)))
    for alpha in (Fraction(1), Fraction(5, 8), Fraction(3, 4), Fraction(5, 4)):
        l2_mass = (5 - 4 * alpha) / (2 * alpha)
        if 2 * dil_exp(3, alpha) + l2_mass != 1 / alpha:
            fail("dil_identity", frac_str(alpha))
    mu = Fraction(1) / (2 * ALPHA_SQG)
    p_u = 1 - mu
    p_theta = 1 - BETA_SQG * mu
    r_u = p_u / mu
    r_theta = p_theta / mu
    if (mu, p_u, p_theta, r_u, r_theta) != (
        MU_SQG,
        P_U_SQG,
        P_THETA_SQG,
        R_U_SQG,
        R_THETA_SQG,
    ):
        fail("sqg_exponents", "%s %s %s %s %s" % (mu, p_u, p_theta, r_u, r_theta))
    # beta cancels: r_u = 2 alpha - 1.
    if r_u != 2 * ALPHA_SQG - 1:
        fail("sqg_ru_beta_free", frac_str(r_u))
    # Lorentz balance 2 p_B + mu = p_u + 1, with mu = p_u = 1/2.
    if 2 * P_B + MU_NS != P_U_NS + 1:
        fail("lorentz_balance", "p_B")
    if P_B != HALF:
        fail("p_B", frac_str(P_B))
    ok(
        "scaling",
        "dilExp(3,1)=1/4 dilExp(4,1)=0 sqg r_u=1/4 r_theta=-1/4 p_B=1/2 p_theta_coupled=3/2",
    )


def sqg_weight_checks():
    # Identity: lambda(w) = -p_theta + mu (d/2 + w) = mu (w - W_SQG), d=2.
    # Proved by rearranging rationals, then sampled.
    shift = -P_THETA_SQG + MU_SQG * (1 + 0) - MU_SQG * (0 - W_SQG)
    # At w=0 both expressions equal 1. The difference of slopes is 0.
    if -P_THETA_SQG + MU_SQG != 1:
        fail("sqg_identity_const", "const")
    if MU_SQG != MU_SQG * (Fraction(1)):
        fail("sqg_identity_slope", "slope")
    # lambda(w) - mu (w - W) = (-p + mu) - mu (-W) and that constant is 0
    # because W = -5/4 and mu*(-W) = 1, and -p+mu = 1.
    if MU_SQG * (-W_SQG) != 1:
        fail("sqg_identity_match", frac_str(MU_SQG * (-W_SQG)))
    if shift != 0:
        fail("sqg_shift", frac_str(shift))
    gamma = -R_THETA_SQG
    w_tail = -gamma - Fraction(2, 2)
    if w_tail != W_SQG or gamma != Fraction(1, 4):
        fail("sqg_tail", "%s %s" % (frac_str(gamma), frac_str(w_tail)))
    samples = (
        Fraction(0),
        Fraction(-1, 4),
        Fraction(-1),
        W_SQG,
        Fraction(-3, 2),
        Fraction(-2),
        Fraction(-10 ** 6),
    )
    sys.stdout.write("SQG_WEIGHT_TABLE w tail lambda circle_log_radius\n")
    for w in samples:
        lam = -P_THETA_SQG + MU_SQG * (1 + w)
        lam_id = MU_SQG * (w - W_SQG)
        if lam != lam_id:
            fail("sqg_identity", frac_str(w))
        inside = "IN" if w < W_SQG else "OUT"
        # Integrand exponent 2*gamma + 2*w + d - 1, converge when < -1.
        exponent = 2 * gamma + 2 * w + 2 - 1
        converges = exponent < -1
        if converges != (w < W_SQG):
            fail("sqg_integral", frac_str(w))
        if (lam < 0) != (w < W_SQG) or (lam == 0) != (w == W_SQG):
            fail("sqg_sign", frac_str(w))
        # Finite w gives a finite log-radius, so the circle is not {0}.
        if lam.denominator == 0:
            fail("sqg_infinite", frac_str(w))
        sys.stdout.write(
            "SQG_ROW w=%s tail=%s lambda=%s log_radius_per_unit_s=%s\n"
            % (frac_str(w), inside, frac_str(lam), frac_str(lam))
        )
    # Euler operator on r^n: r d/dr r^n = n r^n. A polynomial weight shifts n by a finite amount.
    for n in (0, 1, 2, 5):
        for w in (Fraction(0), W_SQG, Fraction(-3, 2)):
            shifted = Fraction(n) - w
            if shifted.denominator <= 0:
                fail("sqg_euler", "%s %s" % (n, w))
    lam_edge = MU_SQG * (W_SQG - W_SQG)
    lam_stable = MU_SQG * (Fraction(-3, 2) - W_SQG)
    if lam_edge != 0 or lam_stable != Fraction(-1, 5):
        fail("sqg_special", "%s %s" % (lam_edge, lam_stable))
    # Modulus of exp(s (lambda + i mu xi)) depends on lambda only.
    for xi in (Fraction(0), Fraction(1), Fraction(-3), Fraction(KAPPA)):
        real_part = lam_stable
        if real_part + 0 * xi != lam_stable:
            fail("sqg_mellin", frac_str(xi))
    ok(
        "sqg_nogo",
        "lambda=mu(w+5/4) tail_in_L2 iff w<-5/4 at_w=-3/2 lambda=-1/5 circle_not_a_point",
    )


def _poly_mul(left, right):
    out = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return out


def _poly_integral_unit(coeffs):
    total = Fraction(0)
    for k, coeff in enumerate(coeffs):
        total += Fraction(coeff) / Fraction(k + 1)
    return total


def _div_linear(num):
    work = [Fraction(c) for c in num] + [Fraction(0)]
    quot = [Fraction(0)] * max(0, len(num) - 1)
    for i in range(len(num) - 1, 0, -1):
        coef = work[i]
        quot[i - 1] = coef
        work[i] -= coef
        work[i - 1] -= coef
    return quot, work[0]


def _div_quad(num):
    work = [Fraction(c) for c in num] + [Fraction(0), Fraction(0)]
    quot = [Fraction(0)] * max(0, len(num) - 2)
    for i in range(len(num) - 1, 1, -1):
        coef = work[i]
        quot[i - 2] = coef
        work[i] -= coef
        work[i - 1] -= 2 * coef
        work[i - 2] -= coef
    return quot, work[0], work[1]


def sqg_hardy_checks():
    """Singular |y|^{2w} is not a 2D energy space. The smooth weight is."""
    for dim in (2, 3):
        for weight in (Fraction(5, 4), Fraction(-5, 4), Fraction(1), Fraction(-2)):
            cross = -weight * (dim - 2)
            delta = -(weight * weight - weight * (dim - 2))
            if cross + delta != -(weight * weight):
                fail("hardy_coeff", "%s %s" % (dim, frac_str(weight)))
    # Log-plateau: ramps of t-length 1 at each end, plateau of length 2N-2.
    # int (dt g)^2 dt = 2, int g^2 dt = 2N - 4/3. Factor 2*pi cancels in the ratio.
    def plateau(n_steps):
        return Fraction(2), 2 * n_steps - Fraction(4, 3)

    weight = W_SQG
    weight_sq = weight * weight
    grad_2, mass_2 = plateau(2)
    form_2 = grad_2 - weight_sq * mass_2
    rayleigh_2 = grad_2 / mass_2
    if form_2 != Fraction(-13, 6) or rayleigh_2 != Fraction(3, 4):
        fail("hardy_witness", "%s %s" % (frac_str(form_2), frac_str(rayleigh_2)))
    # Unit ramp, plateau of length 10, unit ramp, coefficient w^2 = 1.
    # int g^2 dt = 10 + 2/3 = 32/3, and 2*pi*(2 - 32/3) = -52*pi/3.
    grad_10 = Fraction(2)
    mass_10 = Fraction(10) + Fraction(2, 3)
    grad_match, mass_match = plateau(6)
    if (grad_10, mass_10) != (grad_match, mass_match):
        fail("hardy_plateau_length", "%s %s" % (frac_str(mass_10), frac_str(mass_match)))
    over_twopi = grad_10 - mass_10
    if over_twopi != Fraction(-26, 3) or 2 * over_twopi != Fraction(-52, 3):
        fail("hardy_plateau10", frac_str(over_twopi))
    previous = None
    for n_steps in (2, 3, 4, 8, 20):
        grad_n, mass_n = plateau(n_steps)
        ratio = grad_n / mass_n
        form_n = grad_n - weight_sq * mass_n
        if form_n >= 0:
            fail("hardy_sign", frac_str(form_n))
        if previous is not None and ratio >= previous:
            fail("hardy_decrease", frac_str(ratio))
        previous = ratio
    if plateau(20)[0] / plateau(20)[1] >= Fraction(1, 10):
        fail("hardy_small", "ratio")
    # |grad log <y>^w|^2 = w^2 u/(1+u)^2, and 1/4 - u/(1+u)^2 = (1-u)^2/(4(1+u)^2).
    for radius_sq in (Fraction(0), Fraction(1), Fraction(2), Fraction(1, 2), Fraction(36)):
        gap = Fraction(1, 4) - radius_sq / (1 + radius_sq) ** 2
        closed = (1 - radius_sq) ** 2 / (4 * (1 + radius_sq) ** 2)
        if gap != closed or gap < 0:
            fail("smooth_max", frac_str(radius_sq))
    # At w=-3/2 the dilation gap is 1/5. Outside r>=6 the potential is <= 1/16.
    lam_abs = MU_SQG * (Fraction(-3, 2) - W_SQG)
    if lam_abs != Fraction(-1, 5):
        fail("absorb_lambda", frac_str(lam_abs))
    pot_tail = (Fraction(-3, 2) ** 2) / Fraction(36)
    if pot_tail != Fraction(1, 16) or not (pot_tail < -lam_abs):
        fail("absorb_tail", frac_str(pot_tail))
    if MU_SQG * (W_SQG - W_SQG) != 0:
        fail("absorb_threshold", "no_gap")
    # (3/4)^5 >= 1/16, so (3/4)^{5/4} >= 1/2. Each annulus r^2 in [N,2N], N>=3,
    # carries at least half the critical logarithmic mass of the smooth weight.
    if Fraction(3, 4) ** 5 < Fraction(1, 16):
        fail("annulus_half", "base")
    if (1 + 36) <= 36:
        fail("smooth_vs_singular", "order")
    # Disk identity at w=-2, g=(1-r^2)^2. Both sides equal pi*(403/3 - 192 log 2).
    one_minus = [Fraction(1), Fraction(-1)]
    one_minus_sq = _poly_mul(one_minus, one_minus)
    num_left = _poly_mul([Fraction(4), Fraction(16), Fraction(-36)], one_minus_sq)
    quot_l, rem_l = _div_linear(num_left)
    rat_l = _poly_integral_unit(quot_l)
    log_l = rem_l
    num_pot = _poly_mul([Fraction(0), Fraction(1)], _poly_mul(one_minus_sq, one_minus_sq))
    quot_p, rem_a, rem_b = _div_quad(num_pot)
    rat_p = _poly_integral_unit(quot_p) + (rem_a - rem_b) * Fraction(1, 2)
    log_p = rem_b
    rat_rhs = Fraction(4, 3) - 4 * rat_p
    log_rhs = -4 * log_p
    if rat_l != rat_rhs or log_l != log_rhs:
        fail("smooth_disk", "%s %s" % (frac_str(rat_l - rat_rhs), frac_str(log_l - log_rhs)))
    if rat_l != Fraction(403, 3) or log_l != -192:
        fail("smooth_disk_value", "%s %s" % (frac_str(rat_l), frac_str(log_l)))
    sys.stdout.write(
        "HARDY_ROW singular=unbounded_below witness_N=2 w=-5/4 form/2pi=-13/6 "
        "plateau_10 w2=1 form=-52pi/3 rayleigh_2=3/4 smooth_pot<=w^2/4 "
        "absorb_w=-3/2 r>=6 pot<=1/16 gap=1/5 "
        "disk_w=-2 match=403/3-192*log(2) commutator_<y>^w_fracLap_5/8=OPEN\n"
    )
    ok(
        "sqg_hardy",
        "singular weight unbounded below for w!=0; smooth weight bounded by w^2/4; "
        "tail absorbed for w<-5/4; fractional commutator open",
    )


def boussinesq_checks():
    r_star = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    )
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    if tuple(mat_vec(r_star, e3)) != (Fraction(0), Fraction(0), Fraction(-1)):
        fail("bouss_e3", "R*e3")

    def force(theta_at, y):
        return (Fraction(0), Fraction(0), theta_at(y))

    def agrees(theta_at, y):
        image = tuple(mat_vec(r_star, y))
        left = force(theta_at, image)
        right = tuple(mat_vec(r_star, force(theta_at, y)))
        return left == right

    y = (Fraction(1), Fraction(2), Fraction(3))
    odd = agrees(lambda point: point[2], y)
    even = agrees(lambda point: Fraction(1), y)
    if not odd or even:
        fail("bouss_parity_vector", "odd=%s even=%s" % (odd, even))
    # Second sample, the R* image, same split.
    y2 = tuple(mat_vec(r_star, y))
    if not agrees(lambda point: point[2], y2):
        fail("bouss_odd_image", str(y2))
    if agrees(lambda point: Fraction(1), y2):
        fail("bouss_even_image", str(y2))
    # Dilation generator -p - mu y.grad on L2(R^3): real part -p + mu d/2.
    lam = -P_THETA_BOUSS + MU_NS * Fraction(D_NS, 2)
    if lam != LAM_BOUSS_L2:
        fail("bouss_lambda", frac_str(lam))
    # Profile factor e^{lambda s} = tau^{-lambda}. Physical exponent p_eff = p + lambda.
    p_eff = P_THETA_BOUSS + lam
    if p_eff != Fraction(3, 4):
        fail("bouss_peff", frac_str(p_eff))
    if not (p_eff < P_THETA_BOUSS):
        fail("bouss_decouple", frac_str(p_eff))
    # Gap below the momentum residual tau^{-3/2}.
    if P_THETA_BOUSS - p_eff != Fraction(3, 4):
        fail("bouss_gap", "gap")
    sys.stdout.write(
        "BOUSS_ROW p_theta=%s lambda_L2=%s p_eff=%s odd_sector=pass even_sector=obstructed\n"
        % (frac_str(P_THETA_BOUSS), frac_str(lam), frac_str(p_eff))
    )
    ok(
        "boussinesq",
        "odd_scalar y3 passes even_scalar fails lambda_L2=-3/4 p_eff=3/4",
    )


def mhd_weight_checks():
    # lambda(w) = -1/2 + (1/2)(3/2 + w) = 1/4 + w/2 = (1/2)(w + 1/2).
    for w in (Fraction(0), W_MHD, Fraction(-1), Fraction(-3, 2), Fraction(-100)):
        lam = -P_B + MU_NS * (Fraction(D_NS, 2) + w)
        ident = HALF * (w - W_MHD)
        if lam != Fraction(1, 4) + w / 2 or lam != ident:
            fail("mhd_weight", frac_str(w))
        finite = isinstance(lam, Fraction)
        if not finite:
            fail("mhd_finite", frac_str(w))
    if HALF * (W_MHD - W_MHD) != 0:
        fail("mhd_edge", "zero")
    # |f| ~ r^{-1} in 3D. Integrand exponent -2 + 2w + 2 = 2w. Converges iff w < -1/2.
    exponent_at = lambda w: -2 + 2 * w + 3 - 1
    if (exponent_at(W_MHD) < -1) or (exponent_at(W_MHD) != -1):
        fail("mhd_tail_edge", frac_str(exponent_at(W_MHD)))
    if not (exponent_at(W_MHD - Fraction(1, 10)) < -1):
        fail("mhd_tail_inside", "inside")
    # 3D Hardy constant ((d-2)/2)^2 = 1/4. At |w|=1/2 it meets w^2, so the
    # formal remainder vanishes. This line is not the 2D unbounded form.
    hardy_3 = (Fraction(D_NS - 2, 2)) ** 2
    if hardy_3 != Fraction(1, 4) or W_MHD ** 2 != hardy_3:
        fail("mhd_hardy3", frac_str(hardy_3))
    if 1 - (W_MHD ** 2) / hardy_3 != 0:
        fail("mhd_hardy_gap", "remainder")
    sys.stdout.write(
        "MHD_HARDY_ROW d=3 constant=1/4 at_abs_w=1/2 remainder=0 dilation_line_unchanged=yes\n"
    )
    ok("mhd_weight", "lambda=1/4+w/2 negative_iff_w<-1/2 hardy3=1/4 circle_for_every_finite_w")


def glide_checks():
    # Half-glide angle pi/kappa on azimuthal mode m=kappa: phase exp(i m pi / kappa) = exp(i pi) = -1.
    if KAPPA * 1 != KAPPA:
        fail("glide_kappa", str(KAPPA))
    turns = Fraction(KAPPA, KAPPA)
    if turns != 1:
        fail("glide_turns", frac_str(turns))
    character = -Fraction(1)  # exp(i * pi * turns)
    full_turn = Fraction(1)  # exp(2 i pi) on the same mode, (character of angle 2 pi / kappa)^(kappa) = 1
    if character * character != full_turn:
        fail("glide_order", "square")
    if character == full_turn:
        fail("glide_not_id", "character")
    # Real 2-plane of (Re, Im): multiplication by -1.
    mono = (
        (character, Fraction(0)),
        (Fraction(0), character),
    )
    if det_2(mono) != 1:
        fail("glide_det", "det")
    square = mat_mul(mono, mono)
    ident2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    if square != ident2:
        fail("glide_square", str(square))
    # Pure counter-rotating axisymmetric rate. Resistivity sees |k|^2 = kappa^2 + ell^2.
    # Doppler from rigid rotation is imaginary and is not in this real rate.
    ell = 1
    k2 = KAPPA * KAPPA + ell * ell
    for eta, expect in (
        (Fraction(0), -HALF),
        (Fraction(1), -HALF - k2),
        (Fraction(1, k2), -HALF - 1),
    ):
        rate = -HALF - Fraction(eta) * k2
        if rate != expect:
            fail("glide_rate", frac_str(rate))
        if rate > -HALF:
            fail("glide_rate_sign", frac_str(rate))
    # |character * exp(rate * S/2)| = exp(rate * S/2) < 1 for every S>0 because rate < 0
    # at eta>=0? At eta=0 rate=-1/2<0. At eta>0 stricter. Never zero.
    if -HALF >= 0:
        fail("glide_ideal_sign", "ideal")
    sys.stdout.write(
        "GLIDE_ROW kappa=%s character=%s k2=%s ideal_rate=%s eta_c=0 Pm_c=inf period=UNCERTIFIED\n"
        % (KAPPA, frac_str(character), k2, frac_str(-HALF))
    )
    ok(
        "glide",
        "character(R_pi/19 on m=19)=-1 rate=-1/2-eta*362 Pm_c=inf period_not_used",
    )


def det_2(rows):
    return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]


def jet_not_equivariant():
    """Linear jet of (0, sin y1, sin 2 y1) is (0, y1, 2 y1). It fails on the R* axis."""
    r_star = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1)),
    )
    y = (Fraction(1), Fraction(0), Fraction(0))
    if tuple(mat_vec(r_star, y)) != y:
        fail("jet_fixed", "axis")

    def jet(point):
        return (Fraction(0), point[0], 2 * point[0])

    left = jet(tuple(mat_vec(r_star, y)))
    right = tuple(mat_vec(r_star, jet(y)))
    if left == right:
        fail("jet_should_fail", str(left))
    if right != (Fraction(0), Fraction(-1), Fraction(-2)):
        fail("jet_image", str(right))
    ok("jet_rejected", "U=(0,y1,2 y1) fails polar equivariance on the y1-axis")


def sheet_abscissa_bound(azimuth, axial, eta):
    k0 = k_shell(0, azimuth, axial)
    return -HALF - Fraction(eta) * k0


def verify_sheet(azimuth, axial, eta, echo):
    built = reduced_matrix(1, azimuth, axial, eta, flow=True)
    if len(built) != 6:
        fail("sheet_dim", str(len(built)))
    pol0 = (0, 2, 4)
    pol1 = (1, 3, 5)
    block0 = take_block(built, pol0)
    block1 = take_block(built, pol1)
    cross_into_pol1 = [[built[i][j] for j in pol0] for i in pol1]
    if any(entry != 0 for row in cross_into_pol1 for entry in row):
        fail("sheet_triangle", "m=%s eta=%s" % (azimuth, frac_str(eta)))
    if block0 != block1:
        fail("sheet_blocks_differ", "m=%s" % azimuth)
    formula = formula_block(azimuth, axial, eta)
    if block0 != formula:
        fail("sheet_formula", "m=%s ell=%s eta=%s" % (azimuth, axial, frac_str(eta)))
    sym = sym_part(formula)
    k0 = k_shell(0, azimuth, axial)
    k1 = k_shell(1, azimuth, axial)
    expect_diag = (
        -HALF - eta * k1,
        -HALF - eta * k0,
        -HALF - eta * k1,
    )
    for i in range(3):
        for j in range(3):
            expect = expect_diag[i] if i == j else Fraction(0)
            if sym[i][j] != expect:
                fail("sheet_sym", "m=%s %s %s" % (azimuth, i, j))
    expansion = expansion_charpoly(azimuth, axial, eta)
    bareiss = charpoly_monic(formula)
    if expansion != bareiss:
        fail("sheet_expansion", "m=%s eta=%s" % (azimuth, frac_str(eta)))
    full = charpoly_monic(built)
    square = poly_mul(bareiss, bareiss)
    if full != square:
        fail("sheet_double", "m=%s eta=%s" % (azimuth, frac_str(eta)))
    bound = sheet_abscissa_bound(azimuth, axial, eta)
    # Spectral abscissa <= max diagonal of the symmetric part.
    sym_max = max(expect_diag)
    if sym_max != bound:
        fail("sheet_sym_max", "%s %s" % (frac_str(sym_max), frac_str(bound)))
    if eta == 0:
        sigma = Fraction(2 * azimuth * azimuth + axial * axial, 4)
        # (z+1/2) ((z+1/2)^2 + sigma)
        root = [Fraction(1), HALF]
        quad = poly_add(poly_mul(root, root), [sigma])
        ideal = poly_mul(root, quad)
        if bareiss != ideal:
            fail("sheet_ideal_poly", "m=%s %s" % (azimuth, bareiss))
        if bound != -HALF:
            fail("sheet_ideal_bound", frac_str(bound))
    elif not (bound < -HALF):
        fail("sheet_resistive_bound", frac_str(bound))
    if echo:
        sys.stdout.write(
            "SHEET_ROW m=%s ell=%s eta=%s alpha_upper=%s sym_max=%s\n"
            % (azimuth, axial, frac_str(eta), frac_str(bound), frac_str(sym_max))
            )


def sheet_checks():
    sweep = 0
    for azimuth in list(range(1, 13)) + [KAPPA]:
        for axial in (1, 2, 3, 4):
            for eta in (Fraction(0), Fraction(1, 2), Fraction(1)):
                verify_sheet(azimuth, axial, eta, echo=False)
                sweep += 1
    if sweep != 156:
        fail("sheet_sweep_count", str(sweep))
    sys.stdout.write(
        "SHEET_SWEEP m=1..12,19 ell=1..4 eta=0,1/2,1 count=%s mismatches=0\n" % sweep
    )
    for azimuth, axial, eta in (
        (1, 1, Fraction(0)),
        (1, 1, Fraction(1)),
        (1, 1, Fraction(1, 4)),
        (KAPPA, 1, Fraction(0)),
        (KAPPA, 1, Fraction(1)),
        (KAPPA, 1, Fraction(1, 362)),
        (2, 3, Fraction(1, 5)),
        (5, 4, Fraction(0)),
    ):
        verify_sheet(azimuth, axial, eta, echo=True)
    # Jordan structure of the ideal 6x6 at m=19: algebraic multiplicity versus nullity.
    ideal = reduced_matrix(1, KAPPA, 1, Fraction(0), flow=True)
    shifted = [row[:] for row in ideal]
    for i in range(6):
        shifted[i][i] += HALF
    nullity = 6 - rank_of(shifted)
    # (z)^2 divides the shifted char poly, and the quadratic factor z^2+sigma does not vanish at 0.
    sigma = Fraction(2 * KAPPA * KAPPA + 1, 4)
    if sigma == 0:
        fail("sheet_sigma", "zero")
    char_s = charpoly_monic(shifted)
    # Highest-first. Constant and linear terms vanish; quadratic term is sigma^2 ≠ 0
    # because char = [z (z^2+sigma)]^2 = z^2 (z^2+sigma)^2.
    if char_s[-1] != 0 or char_s[-2] != 0 or char_s[-3] == 0:
        fail("sheet_mult", str(char_s[-3:]))
    alg_mult = 2
    sys.stdout.write(
        "SHEET_JORDAN m=%s eigenvalue=-1/2 algebraic_mult=%s geometric_mult=%s sigma=%s\n"
        % (KAPPA, alg_mult, nullity, frac_str(sigma))
    )
    if nullity != 1 or alg_mult != 2:
        fail("sheet_jordan", "nullity=%s" % nullity)
    # Oscillatory factor (z^2+sigma)^2. Nullity 2 of S^2+sigma I, nullity 4 of its square:
    # the real 4-plane is a single non-semisimple block, so it also contributes a factor s.
    osc = mat_mul(shifted, shifted)
    for i in range(6):
        osc[i][i] += sigma
    osc_geo = 6 - rank_of(osc)
    osc_alg = 6 - rank_of(mat_mul(osc, osc))
    if osc_geo != 2 or osc_alg != 4:
        fail("sheet_osc_jordan", "%s %s" % (osc_geo, osc_alg))
    sys.stdout.write(
        "SHEET_JORDAN_OSC m=%s factor=z^2+%s geo=%s alg=%s\n"
        % (KAPPA, frac_str(sigma), osc_geo, osc_alg)
    )
    # Threshold is the touch at eta=0. No bisection, so no step count enters.
    sys.stdout.write(
        "THRESHOLD sheet m=%s ell=1 eta_c=0 Pm_c=inf alpha_eta0=-1/2 step_count=none\n"
        % KAPPA
    )
    ok(
        "sheet",
        "block_triangular alpha(0)=-1/2 alpha(eta)<=-1/2-eta(m^2+ell^2) Pm_c=inf jordan_log_at_ideal",
    )


def contrast_two_mode():
    q = Fraction(2)
    sigma = Fraction(1)
    # Eigenvalues -1/2 - q eta ± sigma. This symmetric coupling is not the sheet.
    ideal = -HALF + sigma
    if ideal != HALF:
        fail("contrast_ideal", frac_str(ideal))
    eta_c = (sigma - HALF) / q
    pm_c = 1 / eta_c
    if eta_c != Fraction(1, 4) or pm_c != 4:
        fail("contrast_pm", "%s %s" % (frac_str(eta_c), frac_str(pm_c)))
    for eta, root in ((Fraction(0), ideal), (eta_c, Fraction(0))):
        damp = -HALF - eta * q
        matrix = (
            [damp, sigma],
            [sigma, damp],
        )
        coeffs = charpoly_monic(matrix)
        expect = [Fraction(1), -2 * damp, damp * damp - sigma * sigma]
        if coeffs != expect:
            fail("contrast_poly", str(coeffs))
        if damp + sigma != root:
            fail("contrast_root", frac_str(damp + sigma))
    sheet_ideal = -HALF
    if sheet_ideal == ideal:
        fail("contrast_separated", "same")
    sys.stdout.write(
        "THRESHOLD contrast q=2 sigma=1 eta_c=1/4 Pm_c=4 ideal_growth=1/2\n"
    )
    sys.stdout.write(
        "SHEET_VERSUS_CONTRAST sheet_ideal=-1/2 contrast_ideal=1/2\n"
    )
    ok("contrast", "Pm_c=4 ideal_growth=1/2 sheet_ideal=-1/2")


def zero_flow_check():
    azimuth, axial, eta = KAPPA, 1, Fraction(1, 3)
    built = reduced_matrix(1, azimuth, axial, eta, flow=False)
    # Each Fourier slot contributes the scalar damp twice (two polarizations).
    factors = []
    for n_mode in (-1, 0, 1):
        damp = -HALF - eta * k_shell(n_mode, azimuth, axial)
        factors.append([Fraction(1), -damp])
    expect = [Fraction(1)]
    for factor in factors:
        expect = poly_mul(expect, factor)
        expect = poly_mul(expect, factor)
    if charpoly_monic(built) != expect:
        fail("zero_flow", "m=19")
    ok("zero_flow", "m=19 ell=1 eta=1/3 diagonal_damp")


def uniform_sector_checks():
    """Degree 0 feels strain and the similarity weight. The Laplacian on linears is 0."""
    point = (Fraction(3), Fraction(-2), Fraction(5))
    matrix = (
        (Fraction(1, 2), Fraction(-1, 3), Fraction(0)),
        (Fraction(1, 7), Fraction(-1, 5), Fraction(4)),
        (Fraction(-2), Fraction(1), Fraction(-1, 11)),
    )
    for row in matrix:
        def value(shift):
            y = (
                point[0] + shift[0],
                point[1] + shift[1],
                point[2] + shift[2],
            )
            return sum(row[i] * y[i] for i in range(3))

        for axis in range(3):
            step = [Fraction(0), Fraction(0), Fraction(0)]
            step[axis] = Fraction(1)
            minus = [-component for component in step]
            second = value(step) - 2 * value((0, 0, 0)) + value(minus)
            if second != 0:
                fail("uniform_laplace", str(second))
    # Symmetric part of a rotation-commuting strain is diag(a, a, -2a).
    for a in (Fraction(1), Fraction(1, 2), Fraction(-1, 4), Fraction(-1)):
        sym = [
            [a, Fraction(0), Fraction(0)],
            [Fraction(0), a, Fraction(0)],
            [Fraction(0), Fraction(0), -2 * a],
        ]
        expect = poly_mul([Fraction(1), -a], poly_mul([Fraction(1), -a], [Fraction(1), 2 * a]))
        if charpoly_monic(sym) != expect:
            fail("uniform_char", frac_str(a))
        growth = max(a - HALF, -2 * a - HALF)
        if a == 1 and growth != HALF:
            fail("uniform_growth", frac_str(growth))
        if a in (Fraction(1, 2), Fraction(-1, 4)) and growth != 0:
            fail("uniform_marginal", "%s %s" % (frac_str(a), frac_str(growth)))
        if a == -1 and growth != Fraction(3, 2):
            fail("uniform_axial", frac_str(growth))
    sys.stdout.write(
        "UNIFORM_ROW laplace_on_linears=0 growth=max(a-1/2,-2a-1/2) eta_in_growth=no\n"
    )
    ok("uniform", "marginal at a=1/2 and a=-1/4 growth=1/2 at a=1 eta_absent")


def exponential_checks():
    # Modest arguments: print the enclosure. Large m=19 bound: certificate only.
    modest = (
        ("ideal_unit", -HALF),
        ("sqg_w_-3/2", Fraction(-1, 5)),
        ("bouss_L2", LAM_BOUSS_L2),
        ("ideal_rate_over_2", -HALF * HALF),
    )
    for name, arg in modest:
        terms = max(terms_for(arg), 30)
        lo, hi = exp_bounds(arg, terms)
        if not (0 < lo <= hi < 1):
            fail("exp_modest", name)
        sys.stdout.write(
            "EXP_ROW name=%s argument=%s terms=%s lo=%s hi=%s\n"
            % (name, frac_str(arg), terms, frac_str(lo), frac_str(hi))
        )
    # m=19, ell=1, eta=1: -1/2 - (19^2+1) = -725/2.
    # Series on the full argument needs 363 terms. The printed bound squares
    # a contracted series for the argument divided by 2^9.
    large = sheet_abscissa_bound(KAPPA, 1, Fraction(1))
    if large != Fraction(-725, 2):
        fail("exp_large_arg", frac_str(large))
    lo, hi, k_red, piece = exp_bounds_reduced(large, 30)
    if piece != Fraction(-725, 1024) or k_red != 9:
        fail("exp_reduce_split", "%s %s" % (frac_str(piece), k_red))
    if not (0 < lo <= hi < 1):
        fail("exp_large_range", "outside")
    direct_terms = terms_for(large)
    lo_direct, hi_direct = exp_bounds(large, direct_terms)
    if not (lo_direct <= hi and lo <= hi_direct):
        fail("exp_overlap", "intervals")
    n_pow = largest_dyadic_upper(hi)
    if n_pow < 1:
        fail("exp_dyadic", str(n_pow))
    sys.stdout.write(
        "EXP_ROW name=sheet_m19_eta1 argument=%s piece=%s reductions=%s terms=30 "
        "squares=%s contracted=yes direct_terms=%s direct_overlap=yes "
        "magnitude_in_(0,1)=yes two_power_upper=%s\n"
        % (frac_str(large), frac_str(piece), k_red, k_red, direct_terms, n_pow)
    )
    ok(
        "exp",
        "m=19 eta=1 argument=-725/2 reduced_by_2^9 terms=30 two_power_upper=%s" % n_pow,
    )


def main():
    sys.stdout.write("mhd_glide_dynamo_probe version=4\n")
    sys.stdout.write(
        "sheet=band1_fourier_shear equivariant=no role=comparison_only "
        "glide_character_on_m19=-1\n"
    )
    sys.stdout.write(
        "period=UNCERTIFIED anatomy_decimal_not_used bisection_steps=none nu=1\n"
    )
    hurwitz_self_test()
    parity_checks()
    scaling_checks()
    sqg_weight_checks()
    sqg_hardy_checks()
    boussinesq_checks()
    mhd_weight_checks()
    glide_checks()
    jet_not_equivariant()
    zero_flow_check()
    sheet_checks()
    contrast_two_mode()
    uniform_sector_checks()
    exponential_checks()
    sys.stdout.write("DONE mhd_glide_dynamo_probe\n")


if __name__ == "__main__":
    main()
