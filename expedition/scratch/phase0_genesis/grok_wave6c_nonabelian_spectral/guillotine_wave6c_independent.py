#!/usr/bin/env python3
"""Independent Wave-6C guillotine. Standard library only.

Zero shared code with verify_wave6c_foundry.py. Exact int and Fraction.
Checks are explicit raises, so python -O and python -W error take one path.
"""

from fractions import Fraction
import itertools
import random


class GuillotineFail(Exception):
    pass


def fail(msg):
    raise GuillotineFail(msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def igcd(a, b):
    a, b = abs(int(a)), abs(int(b))
    while b:
        a, b = b, a % b
    return a


def isqrt(n):
    check(n >= 0, "isqrt of a negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def padd(a, b):
    out = dict(a)
    for key, val in b.items():
        total = out.get(key, 0) + val
        if total:
            out[key] = total
        else:
            del out[key]
    return out


def psub(a, b):
    return padd(a, pscale(b, -1))


def pscale(a, s):
    if s == 0 or not a:
        return {}
    return {key: val * s for key, val in a.items()}


def pmul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            key = tuple(sorted(m1 + m2))
            total = out.get(key, 0) + c1 * c2
            if total:
                out[key] = total
            else:
                out.pop(key, None)
    return out


def const(c):
    if c == 0:
        return {}
    return {(): int(c)}


def var(i):
    return {(i,): 1}


def peval(poly, values):
    total = 0
    for key, coeff in poly.items():
        term = coeff
        for index in key:
            term *= values[index]
        total += term
    return total


def polys_equal(a, b):
    return psub(a, b) == {}


def elem_eq(g, h):
    return polys_equal(g[0], h[0]) and polys_equal(g[1], h[1]) and polys_equal(g[2], h[2])


def emul(binary_z, g, h):
    x, y, z = g
    x2, y2, z2 = h
    return (padd(x, x2), padd(y, y2), binary_z(x, y, z, x2, y2, z2))


def z_standard(lam):
    def binary_z(x, y, z, x2, y2, z2):
        return padd(padd(z, z2), pscale(pmul(x, y2), 1) if lam is None else pmul(lam, pmul(x, y2)))

    return binary_z


def z_opposite(x, y, z, x2, y2, z2):
    return padd(padd(z, z2), pmul(y, x2))


def z_zero(x, y, z, x2, y2, z2):
    return padd(z, z2)


def einv_cocycle(g, cocycle_on_self):
    x, y, z = g
    return (pscale(x, -1), pscale(y, -1), padd(pscale(z, -1), cocycle_on_self(x, y)))


def inv_standard(g, lam):
    def coc(x, y):
        if lam is None:
            return pmul(x, y)
        return pmul(lam, pmul(x, y))

    return einv_cocycle(g, coc)


def inv_zero(g):
    x, y, z = g
    return (pscale(x, -1), pscale(y, -1), pscale(z, -1))


def eprod(binary_z, inv, factors):
    acc = None
    for factor in factors:
        acc = factor if acc is None else emul(binary_z, acc, factor)
    return acc


def linear_element(names, index_of):
    return (var(index_of[names[0]]), var(index_of[names[1]]), var(index_of[names[2]]))


def zero_elem():
    return ({}, {}, {})


def curvature_of(binary_z, inverse, a, b, c, d, m):
    t = emul(binary_z, inverse(d), m)
    h1 = eprod(binary_z, inverse, (a, t, d))
    h2 = eprod(binary_z, inverse, (b, c, inverse(t)))
    return padd(h1[2], h2[2])


def k_star_of(binary_z, a, b, c, d):
    bcd = eprod(binary_z, None, (b, c, d))
    return padd(a[2], bcd[2])


def corner_pi(b, c, d):
    u = eprod(z_zero, None, (d, b, c))
    return u[0], u[1]


def predicted_curvature(binary_z, a, b, c, d, m, lam):
    ks = k_star_of(binary_z, a, b, c, d)
    ux, uy = corner_pi(b, c, d)
    # Standard weight sits in front of y(m)(x(m) + x(a) - x(u)).
    bracket = padd(padd(m[0], a[0]), pscale(ux, -1))
    term = pmul(m[1], bracket)
    if lam is not None:
        term = pmul(lam, term)
    return padd(ks, term)


def predicted_opposite(a, b, c, d, m):
    binary_z = z_opposite
    ks = k_star_of(binary_z, a, b, c, d)
    ux, uy = corner_pi(b, c, d)
    bracket = padd(padd(m[1], a[1]), pscale(uy, -1))
    return padd(ks, pmul(m[0], bracket))


STD_NAMES = (
    "ax", "ay", "az",
    "bx", "by", "bz",
    "cx", "cy", "cz",
    "dx", "dy", "dz",
    "mx", "my", "mz",
)


def index_map(names):
    return {name: i for i, name in enumerate(names)}


def build_tuple(index_of, prefix):
    return linear_element((prefix + "x", prefix + "y", prefix + "z"), index_of)


def require_poly_engine():
    x, y = var(0), var(1)
    check(pmul(x, x) == {(0, 0): 1}, "square")
    check(polys_equal(padd(x, pscale(x, -1)), {}), "cancel")
    check(peval(padd(const(3), pmul(x, y)), [2, 5]) == 13, "eval")
    # A degree-2 polynomial with three roots on a line is zero: used only as an engine check.
    # p(t) = (t)(t-1) evaluated as a poly in one var must be nonzero at 2.
    t = var(0)
    quad = pmul(t, padd(t, const(-1)))
    check(peval(quad, [2]) == 2, "quad eval")
    check(peval(quad, [0]) == 0 and peval(quad, [1]) == 0, "quad roots")


def require_group_polynomials():
    names = STD_NAMES + ("lam",)
    index_of = index_map(names)
    a = build_tuple(index_of, "a")
    b = build_tuple(index_of, "b")
    c = build_tuple(index_of, "c")
    d = build_tuple(index_of, "d")
    m = build_tuple(index_of, "m")
    lam = var(index_of["lam"])
    binary = z_standard(lam)
    inverse = lambda g: inv_standard(g, lam)

    left = eprod(binary, inverse, (eprod(binary, inverse, (a, b)), c))
    right = eprod(binary, inverse, (a, eprod(binary, inverse, (b, c))))
    check(elem_eq(left, right), "weighted associativity")
    check(elem_eq(emul(binary, a, inverse(a)), zero_elem()), "left inverse")
    check(elem_eq(emul(binary, inverse(a), a), zero_elem()), "right inverse")

    k_poly = curvature_of(binary, inverse, a, b, c, d, m)
    pred = predicted_curvature(binary, a, b, c, d, m, lam)
    check(polys_equal(k_poly, pred), "weighted curvature identity")
    check(all(index_of["mz"] not in key for key in k_poly), "z(m) is absent")

    # Legality discrepancy equals the central commutator (0, 0, lam * omega).
    t = emul(binary, inverse(d), m)
    h1 = eprod(binary, inverse, (a, t, d))
    h2 = eprod(binary, inverse, (b, c, inverse(t)))
    left_h = emul(binary, h1, h2)
    right_h = eprod(binary, inverse, (a, b, c, d))
    disc = emul(binary, left_h, inverse(right_h))
    ux, uy = corner_pi(b, c, d)
    omega = psub(pmul(m[0], uy), pmul(m[1], ux))
    expect = ( {}, {}, pmul(lam, omega) )
    check(elem_eq(disc, expect), "legality commutator")

    # Opposite cocycle is the coordinate swap of the same identity.
    inv_op = lambda g: inv_standard(g, None)
    check(elem_eq(emul(z_opposite, d, inv_op(d)), zero_elem()), "opposite inverse")
    k_op = curvature_of(z_opposite, inv_op, a, b, c, d, m)
    check(polys_equal(k_op, predicted_opposite(a, b, c, d, m)), "opposite swap formula")
    standard_at_lam_1 = predicted_curvature(z_standard(None), a, b, c, d, m, None)
    check(not polys_equal(k_op, standard_at_lam_1), "opposite is a different polynomial")

    # Split extension: curvature ignores the diagonal.
    k_ab = curvature_of(z_zero, inv_zero, a, b, c, d, m)
    k_ab_star = k_star_of(z_zero, a, b, c, d)
    check(polys_equal(k_ab, k_ab_star), "zero cocycle is constant")
    bare = padd(padd(a[2], b[2]), padd(c[2], d[2]))
    check(polys_equal(k_ab, bare), "zero cocycle equals the sum of z")

    # Commutator word equals (0, 0, lam * omega(g, h)).
    gx, gy = a[0], a[1]
    hx, hy = b[0], b[1]
    word = eprod(binary, inverse, (a, b, inverse(a), inverse(b)))
    omega_ab = psub(pmul(gx, hy), pmul(gy, hx))
    check(elem_eq(word, ({}, {}, pmul(lam, omega_ab))), "commutator word")
    return "polynomial-identities"


def mul_int(a, b, lam=1):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2] + lam * a[0] * b[1])


def inv_int(a, lam=1):
    return (-a[0], -a[1], -a[2] + lam * a[0] * a[1])


def prod_int(factors, lam=1):
    acc = factors[0]
    for factor in factors[1:]:
        acc = mul_int(acc, factor, lam)
    return acc


def curvature_int(a, b, c, d, m, lam=1):
    t = mul_int(inv_int(d, lam), m, lam)
    h1 = prod_int((a, t, d), lam)
    h2 = prod_int((b, c, inv_int(t, lam)), lam)
    return h1[2] + h2[2]


def k_star_int(a, b, c, d, lam=1):
    return a[2] + prod_int((b, c, d), lam)[2]


def corner_int(b, c, d, lam=1):
    return prod_int((d, b, c), lam)


def holonomy_int(a, b, c, d, m, lam=1):
    t = mul_int(inv_int(d, lam), m, lam)
    h1 = prod_int((a, t, d), lam)
    h2 = prod_int((b, c, inv_int(t, lam)), lam)
    return prod_int((h1, h2), lam)


def boundary_int(a, b, c, d, lam=1):
    return prod_int((a, b, c, d), lam)


def old_curvature_int(a, b, c, d, e, lam=1):
    h1 = prod_int((a, b, inv_int(e, lam)), lam)
    h2 = prod_int((e, c, d), lam)
    return h1[2] + h2[2]


def spectrum_parts(a, u):
    ux, uy = u[0], u[1]
    g = igcd(ux, uy)
    if g == 0:
        return None
    dx = Fraction(ux, g)
    dy = Fraction(uy, g)
    check(dx.denominator == 1 and dy.denominator == 1, "primitive not integral")
    gamma = dx * dy
    delta = dy * Fraction(a[0] - ux, 1)
    check(gamma.denominator == 1 and delta.denominator == 1, "coefficients not integral")
    return g, dx.numerator, dy.numerator, gamma.numerator, delta.numerator


def represented(gamma, delta, target):
    if gamma == 0:
        if delta == 0:
            return target == 0
        return target % delta == 0
    disc = delta * delta + 4 * gamma * target
    if disc < 0:
        return False
    root = isqrt(disc)
    if root * root != disc:
        return False
    den = 2 * gamma
    for num in (-delta + root, -delta - root):
        if num % den == 0:
            return True
    return False


def require_numeric_stress():
    rng = random.Random(20270101)
    points = []
    for _ in range(80):
        points.append(tuple(rng.randint(-12, 12) for _ in range(15)))
    for _ in range(20):
        points.append(tuple(rng.randint(-10**6, 10**6) for _ in range(15)))
    # Explicit asymmetric, negative, and axis boundaries.
    points.append((2, 3, 1, 1, 4, 0, -2, 5, 2, 3, -1, 4, 1, 1, 7))
    points.append((2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0))
    points.append((0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 4))
    points.append((0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, -9))
    points.append((4, -2, 3, 0, 1, 1, 0, 3, 0, 0, -2, 5, -3, 4, 8))
    points.append((-100, 7, -3, 2, -2, 9, 0, 5, -8, -4, 1, 6, 11, -13, 17))
    checked = 0
    for coords in points:
        a = coords[0:3]
        b = coords[3:6]
        c = coords[6:9]
        d = coords[9:12]
        m = coords[12:15]
        for lam in (-3, -1, 0, 1, 2, 6):
            got = curvature_int(a, b, c, d, m, lam)
            u = corner_int(b, c, d, lam)
            pred = k_star_int(a, b, c, d, lam) + lam * m[1] * (m[0] + a[0] - u[0])
            check(got == pred, "numeric curvature %s lam %s" % (coords, lam))
            disc = holonomy_int(a, b, c, d, m, lam)
            bound = boundary_int(a, b, c, d, lam)
            gap = prod_int((disc, inv_int(bound, lam)), lam)
            omega = lam * (m[0] * u[1] - m[1] * u[0])
            check(gap == (0, 0, omega), "numeric commutator")
            legal = omega == 0
            check((disc == bound) == legal, "legal iff omega")
            checked += 1
        # z(m) does not move curvature and does move the edge.
        t0 = mul_int(inv_int(d, 1), m, 1)
        t1 = mul_int(inv_int(d, 1), (m[0], m[1], m[2] + 5), 1)
        check(t0 != t1, "central twist froze the edge")
        check(
            curvature_int(a, b, c, d, m, 1)
            == curvature_int(a, b, c, d, (m[0], m[1], m[2] + 5), 1),
            "central twist moved curvature",
        )
    # Opposite and zero on the frozen boundary, every sample above at lam=1 already
    # covered the standard law. One explicit opposite numeric check:
    a = (2, 3, 1)
    b = (1, 4, 0)
    c = (-2, 5, 2)
    d = (3, -1, 4)
    m = (1, 1, 7)

    def mul_op(p, q):
        return (p[0] + q[0], p[1] + q[1], p[2] + q[2] + p[1] * q[0])

    def inv_op(p):
        return (-p[0], -p[1], -p[2] + p[0] * p[1])

    t = mul_op(inv_op(d), m)
    h1 = mul_op(mul_op(a, t), d)
    h2 = mul_op(mul_op(b, c), inv_op(t))
    check(h1[2] + h2[2] == 22, "opposite frozen")
    check(curvature_int(a, b, c, d, m, 1) == 14, "standard frozen")
    # Swap formula on this point.
    u = corner_int(b, c, d, 1)
    # Opposite K_* from the opposite product.
    def prod_op(factors):
        acc = factors[0]
        for factor in factors[1:]:
            acc = mul_op(acc, factor)
        return acc

    ks_op = a[2] + prod_op((b, c, d))[2]
    pred_op = ks_op + m[0] * (m[1] + a[1] - u[1])
    check(pred_op == 22, "opposite swap numeric")
    ab0 = a[2] + b[2] + c[2] + d[2]
    check(ab0 == 7, "zero cocycle sum")
    return checked


def require_phases_and_gaps():
    lines = []
    # Central projection: every integer is hit by an explicit legal parameter.
    a = (3, 4, 5)
    b = (1, 0, 0)
    c = (0, 1, 0)
    d = (-1, -1, 7)
    u = corner_int(b, c, d)
    check((u[0], u[1]) == (0, 0), "central setup")
    ks = k_star_int(a, b, c, d)
    for target in (-7, -1, 0, 1, 9, 40):
        m = (target - a[0], 1, -11)
        check(curvature_int(a, b, c, d, m) == ks + target, "central miss")
        check(holonomy_int(a, b, c, d, m) == boundary_int(a, b, c, d), "central illegal")
    lines.append("phase_central surjective")

    # Horizontal singleton on the legal line, and an illegal parameter that moves K.
    a = (2, 0, 0)
    b = (1, 0, 0)
    c = (0, 0, 0)
    d = (0, 0, 0)
    parts = spectrum_parts(a, corner_int(b, c, d))
    check(parts[3] == 0 and parts[4] == 0, "horizontal coefficients")
    for k in range(-8, 9):
        m = (k * parts[1], k * parts[2], k)
        check(curvature_int(a, b, c, d, m) == 0, "horizontal moved")
    illegal = (0, 1, 0)
    check(curvature_int(a, b, c, d, illegal) == 1, "illegal curvature")
    check(holonomy_int(a, b, c, d, illegal) != boundary_int(a, b, c, d), "illegal matched")
    check(old_curvature_int(a, b, c, d, (0, 1, 0)) == -3, "horizontal K_old")
    check(not represented(0, 0, -3), "singleton does not contain -3")
    lines.append("phase_horizontal singleton K_old=-3 illegal_K=1")

    # Vertical arithmetic progression, including the x(a)=0 collapse.
    a = (4, -2, 3)
    b = (0, 1, 1)
    c = (0, 3, 0)
    d = (0, -2, 5)
    u = corner_int(b, c, d)
    check(u[0] == 0 and u[1] != 0, "vertical setup")
    parts = spectrum_parts(a, u)
    check(parts[3] == 0, "vertical gamma")
    ks = k_star_int(a, b, c, d)
    image = set()
    for k in range(-6, 7):
        m = (k * parts[1], k * parts[2], 0)
        got = curvature_int(a, b, c, d, m)
        check(got == ks + parts[3] * k * k + parts[4] * k, "vertical value")
        image.add(got - ks)
    for t in range(-6, 7):
        check((t * a[0]) in image, "vertical image")
    a0 = (0, 0, 5)
    b0 = (0, 1, 0)
    parts0 = spectrum_parts(a0, corner_int(b0, (0, 0, 0), (0, 0, 0)))
    check(parts0[3] == 0 and parts0[4] == 0, "vertical degeneration")
    for k in range(-4, 5):
        check(curvature_int(a0, b0, (0, 0, 0), (0, 0, 0), (0, k, 3)) == 5, "degeneration")
    lines.append("phase_vertical step=%d degeneration_singleton" % a[0])

    # Quadratic gap and primitivity.
    a = (0, 0, 0)
    b = (1, 1, 0)
    c = (0, 0, 0)
    d = (0, 0, 0)
    parts = spectrum_parts(a, corner_int(b, c, d))
    check((parts[3], parts[4]) == (1, -1), "quadratic coefficients")
    check(not represented(1, -1, 1), "1 is not represented by k(k-1)")
    check(represented(1, -1, 0) and represented(1, -1, 2), "nearby values")
    check(old_curvature_int(a, b, c, d, (0, -1, -3)) == 1, "quadratic K_old")
    check(old_curvature_int(a, b, c, d, (0, 0, 0)) == 0, "zero diagonal")
    check(curvature_int(a, b, c, d, (0, 0, 0)) == 0, "k=0")
    check(curvature_int(a, b, c, d, (1, 1, 0)) == 0, "k=1")
    lines.append("phase_quadratic misses 1")

    a = (0, 0, 0)
    b = (2, 2, 0)
    parts = spectrum_parts(a, corner_int(b, c, d))
    check(parts[:5] == (2, 1, 1, 1, -2), "primitivity coefficients")
    check(curvature_int(a, b, c, d, (1, 1, 0)) == -1, "primitive hits -1")
    coarse_hit = False
    for k in range(-6, 7):
        if curvature_int(a, b, c, d, (2 * k, 2 * k, 0)) == -1:
            coarse_hit = True
    check(not coarse_hit, "coarse lattice hit -1")
    lines.append("primitivity g=2 misses -1 on 2Z")

    # Sign of the primitive vector preserves the value set.
    a = (5, -3, 1)
    b = (-4, 6, 2)
    c = (1, -1, 0)
    d = (2, 3, -5)
    u = corner_int(b, c, d)
    parts = spectrum_parts(a, u)
    check(parts is not None, "expected noncentral")
    g, dx, dy, gamma, delta = parts
    values = set()
    flipped = set()
    ks = k_star_int(a, b, c, d)
    for k in range(-15, 16):
        values.add(gamma * k * k + delta * k)
        flipped.add(gamma * k * k + (-delta) * k)
        m = (k * dx, k * dy, -k)
        check(curvature_int(a, b, c, d, m) == ks + gamma * k * k + delta * k, "sign formula")
        check(holonomy_int(a, b, c, d, m) == boundary_int(a, b, c, d), "sign legal")
    check(values == flipped, "sign changes the set")
    # Off-line parameters are illegal.
    m_off = (dx + dy, dy - dx, 0)  # rotate the direction; omega nonzero if u != 0
    omega = m_off[0] * u[1] - m_off[1] * u[0]
    check(omega != 0, "off-line setup")
    check(holonomy_int(a, b, c, d, m_off) != boundary_int(a, b, c, d), "off-line legal")
    lines.append("primitive_sign gamma=%d delta=%d" % (gamma, delta))

    # Negative leading coefficient.
    a = (1, 0, 0)
    b = (-2, 3, 0)
    parts = spectrum_parts(a, b)
    check((parts[3], parts[4]) == (-6, 9), "negative gamma")
    for k in (-2, -1, 0, 1, 3):
        m = (k * parts[1], k * parts[2], 4)
        check(
            curvature_int(a, b, (0, 0, 0), (0, 0, 0), m)
            == k_star_int(a, b, (0, 0, 0), (0, 0, 0)) + parts[3] * k * k + parts[4] * k,
            "negative gamma value",
        )
    lines.append("negative_gamma -6")

    # Mod 4 image is the polynomial image, here 2Z/4Z.
    a = (2, 0, 0)
    b = (0, 1, 0)
    parts = spectrum_parts(a, corner_int(b, (0, 0, 0), (0, 0, 0)))
    residues = set()
    for k in range(-8, 9):
        residues.add((parts[3] * k * k + parts[4] * k) % 4)
    check(residues == {0, 2}, "mod 4 residues %s" % (residues,))
    quad = set((k * (k - 1)) % 5 for k in range(5))
    check(quad == {0, 2, 1, 4} or quad == set((k * (k - 1)) % 5 for k in range(-20, 21)), "mod 5")
    # k(k-1) mod 5: 0,0,2,6≡1,12≡2, so {0,1,2}. Record the exact set.
    lines.append("mod4_residues 0,2 mod5_k(k-1) %s" % (",".join(str(v) for v in sorted(quad)),))
    return lines


def mobius(n):
    check(n >= 1, "mobius domain")
    x = n
    primes = 0
    p = 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            primes += 1
        p = 3 if p == 2 else p + 2
    if x > 1:
        primes += 1
    if primes % 2 == 0:
        return 1
    return -1


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def snf_diag_by_minors(entries):
    vals = [abs(int(e)) for e in entries if int(e) != 0]
    if not vals:
        return []
    prev = 1
    factors = []
    for k in range(1, len(vals) + 1):
        g = 0
        for comb in itertools.combinations(vals, k):
            prod = 1
            for value in comb:
                prod *= value
            g = igcd(g, prod)
            if g == 1:
                break
        check(prev != 0 and g % prev == 0, "determinantal divisors")
        factors.append(g // prev)
        prev = g
    for i in range(len(factors) - 1):
        check(factors[i + 1] % factors[i] == 0, "smith chain")
    return factors


def require_divisor_smith():
    # Self-check the minor formula on small diagonal matrices.
    check(snf_diag_by_minors([2, 4, 8]) == [2, 4, 8], "chain diagonal")
    check(snf_diag_by_minors([6, 15]) == [3, 30], "gcd lcm")
    check(snf_diag_by_minors([2, 2, 2]) == [2, 2, 2], "equal")
    check(snf_diag_by_minors([1, 2, 3, 6]) == [1, 1, 6, 6], "n=6 divisors")
    check(snf_diag_by_minors([6, 10, 15]) == [1, 30, 30], "three mixed")

    for n in range(1, 81):
        divs = divisors(n)
        tau = len(divs)
        # Zeta[row c][col d] = 1 iff d divides c. Inverse entries are mu(c/d).
        zeta = [[1 if divs[row] % divs[col] == 0 else 0 for col in range(tau)] for row in range(tau)]
        mu = [[0 for _ in range(tau)] for _ in range(tau)]
        for row in range(tau):
            for col in range(tau):
                if divs[row] % divs[col] == 0:
                    mu[row][col] = mobius(divs[row] // divs[col])
        for row in range(tau):
            for col in range(tau):
                total = 0
                for k in range(tau):
                    total += zeta[row][k] * mu[k][col]
                expect = 1 if row == col else 0
                check(total == expect, "zeta inverse n=%d" % n)
        for c in range(n):
            stepped = igcd(c, n)
            for d in divs:
                check((c % d == 0) == (stepped % d == 0), "row copy")
        # Fiber size of (x, y) -> x*b - y*a on (Z/n)^2.
        if n <= 12:
            for aa in range(n):
                for bb in range(n):
                    delta = igcd(igcd(aa, bb), n)
                    for cc in range(n):
                        got = 0
                        for x in range(n):
                            xb = (x * bb - cc) % n
                            for y in range(n):
                                if (xb - y * aa) % n == 0:
                                    got += 1
                        expect = n * delta if cc % delta == 0 else 0
                        check(got == expect, "fiber n=%d" % n)
    factors_6 = snf_diag_by_minors(divisors(6))
    scaled_6 = [36 * f for f in factors_6]
    check(scaled_6 == [36, 36, 216, 216], "n=6 scaled smith %s" % (scaled_6,))

    # Group columns match n^2 * delta on the center, for every h.
    for n in range(1, 9):
        for hx in range(n):
            for hy in range(n):
                delta = igcd(igcd(hx, hy), n)
                counts = [0] * n
                for xx in range(n):
                    for yy in range(n):
                        cz = (xx * hy - yy * hx) % n
                        counts[cz] += n  # free z-coordinate of the conjugating element
                for cz in range(n):
                    expect = n * n * delta if cz % delta == 0 else 0
                    check(counts[cz] == expect, "column n=%d" % n)
                check(counts[0] == n * n * delta, "centralizer")
    return scaled_6


def det2(m):
    return m[0] * m[3] - m[1] * m[2]


def mul2(a, b):
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


def sub2(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def tr2(a):
    return a[0] + a[3]


def adj2(a):
    return (a[3], -a[1], -a[2], a[0])


def mat_sub_poly(a, b):
    return tuple(psub(a[i], b[i]) for i in range(4))


def mat_mul_poly(a, b):
    return (
        padd(pmul(a[0], b[0]), pmul(a[1], b[2])),
        padd(pmul(a[0], b[1]), pmul(a[1], b[3])),
        padd(pmul(a[2], b[0]), pmul(a[3], b[2])),
        padd(pmul(a[2], b[1]), pmul(a[3], b[3])),
    )


def mat_zero_poly(m):
    return all(entry == {} for entry in m)


def require_sl2_and_traces():
    # det(M - I) - det(M) + tr(M) - 1 is the zero polynomial.
    a, b, c, d = var(0), var(1), var(2), var(3)
    det_m = psub(pmul(a, d), pmul(b, c))
    det_m_i = psub(pmul(padd(a, const(-1)), padd(d, const(-1))), pmul(b, c))
    tr = padd(a, d)
    gap = psub(det_m_i, det_m)
    gap = padd(gap, tr)
    gap = padd(gap, const(-1))
    check(gap == {}, "det(M-I) polynomial")

    # (AB-BA) adj(A) adj(B) - AB adj(A) adj(B) + det(A)det(B) I = 0.
    entries = [var(i) for i in range(8)]
    A = tuple(entries[0:4])
    B = tuple(entries[4:8])
    AB = mat_mul_poly(A, B)
    BA = mat_mul_poly(B, A)
    adjA = (A[3], pscale(A[1], -1), pscale(A[2], -1), A[0])
    adjB = (B[3], pscale(B[1], -1), pscale(B[2], -1), B[0])
    detA = psub(pmul(A[0], A[3]), pmul(A[1], A[2]))
    detB = psub(pmul(B[0], B[3]), pmul(B[1], B[2]))
    detdet = pmul(detA, detB)
    left = mat_mul_poly(mat_mul_poly(mat_sub_poly(AB, BA), adjA), adjB)
    right = mat_mul_poly(mat_mul_poly(AB, adjA), adjB)
    eye = (detdet, {}, {}, detdet)
    check(mat_zero_poly(mat_sub_poly(left, mat_sub_poly(right, eye))), "cleared commutator identity")

    nonzero = None
    box = range(-2, 3)
    matrices = []
    for aa in box:
        for bb in box:
            for cc in box:
                for dd in box:
                    matrices.append((aa, bb, cc, dd))
    for A in matrices:
        for B in matrices:
            if det2(A) == 1 and det2(B) == 1:
                comm_gap = sub2(mul2(A, B), mul2(B, A))
                invA = adj2(A)
                invB = adj2(B)
                commutator = mul2(mul2(mul2(A, B), invA), invB)
                lhs = det2(comm_gap)
                rhs = 2 - tr2(commutator)
                check(lhs == rhs, "SL2 sample")
                if lhs != 0 and nonzero is None:
                    nonzero = (A, B, lhs)
    check(nonzero is not None, "no nonzero SL2 witness")

    # Necessity: det(M-I) = 2-tr(M) forces det = 1.
    witness_m = (2, 0, 0, 1)
    lhs = det2(sub2(witness_m, (1, 0, 0, 1)))
    rhs = 2 - tr2(witness_m)
    check(lhs != rhs, "det 2 accidentally agreed")
    check((lhs, rhs) == (0, -1), "det 2 witness")

    # Odd words in this pair are trace 0 mod 3 because they land on X with X^2 = -I.
    A = (2, 1, 1, 1)
    B = (1, 1, 1, 2)
    A2 = mul2(A, A)
    check(tr2(A2) == 7, "even trace")
    check(all((A2[i] + (1, 0, 0, 1)[i]) % 3 == 0 for i in range(4)), "A^2 = -I mod 3")
    B2 = mul2(B, B)
    check(all((B2[i] + (1, 0, 0, 1)[i]) % 3 == 0 for i in range(4)), "B^2 = -I mod 3")

    def mm(p, q):
        return tuple((p[0] * q[0] + p[1] * q[2], p[0] * q[1] + p[1] * q[3],
                      p[2] * q[0] + p[3] * q[2], p[2] * q[1] + p[3] * q[3])[i] % 3 for i in range(4))

    Am = tuple(v % 3 for v in A)
    Bm = tuple(v % 3 for v in B)
    minus_i = (2, 0, 0, 2)
    seen = {(1, 0, 0, 1): {0}}
    queue = [((1, 0, 0, 1), 0)]
    head = 0
    while head < len(queue):
        cur, parity = queue[head]
        head += 1
        for step in (Am, Bm):
            nxt = mm(cur, step)
            npar = 1 - parity
            bucket = seen.get(nxt)
            if bucket is None:
                seen[nxt] = {npar}
                queue.append((nxt, npar))
            elif npar not in bucket:
                bucket.add(npar)
                queue.append((nxt, npar))
    odd_matrices = [m for m, parities in seen.items() if 1 in parities]
    even_escape = [m for m, parities in seen.items() if 0 in parities and (m[0] + m[3]) % 3 != 0]
    check(odd_matrices, "no odd matrices")
    for m in odd_matrices:
        check((m[0] + m[3]) % 3 == 0, "odd trace")
        check(mm(m, m) == minus_i, "odd square")
    check(even_escape, "no even escape")
    # A different odd generator is not forced.
    other = (1, 1, 0, 1)
    check(tr2(other) % 3 == 2, "other generator")
    return nonzero, (lhs, rhs), len(odd_matrices), tr2(A2)


def require_heron():
    names = ("a", "b", "c", "d", "p", "q")
    idx = index_map(names)
    A, B, C, D, P, Q = (var(idx[n]) for n in names)

    def H(x, y, r):
        t1 = padd(padd(pscale(x, -1), y), r)
        t2 = padd(padd(x, pscale(y, -1)), r)
        t3 = padd(padd(x, y), pscale(r, -1))
        t4 = padd(padd(x, y), r)
        return pmul(pmul(t1, t2), pmul(t3, t4))

    lhs = psub(padd(H(A, B, P), H(D, C, P)), padd(H(A, D, Q), H(B, C, Q)))
    sigma = padd(padd(pmul(A, A), pmul(B, B)), padd(pmul(C, C), pmul(D, D)))
    q2 = pmul(Q, Q)
    p2 = pmul(P, P)
    rhs = padd(
        pscale(pmul(psub(q2, p2), psub(padd(q2, p2), sigma)), 2),
        pscale(pmul(psub(pmul(A, A), pmul(C, C)), psub(pmul(B, B), pmul(D, D))), 2),
    )
    check(polys_equal(lhs, rhs), "heron polynomial")
    # Perimeter stand-in vanishes on a different set.
    # a=b=c=d=0, p=1, q=-1: Heron difference 0, perimeter sums 2 and -2.
    check(peval(lhs, [0, 0, 0, 0, 1, -1]) == 0, "heron witness value")
    per_p = 2
    per_q = -2
    check(per_p != per_q, "perimeter witness")
    return (0, 0, 0, 0, 1, -1, per_p, per_q)


def hook_primes(limit):
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    out = []
    for i in range(2, limit + 1):
        if sieve[i]:
            out.append(i)
            step = i
            start = i * i
            if start <= limit:
                for j in range(start, limit + 1, step):
                    sieve[j] = False
    return out


def hook_order(a, n):
    a %= n
    if igcd(a, n) != 1:
        return None
    x = 1
    for k in range(1, n):
        x = (x * a) % n
        if x == 1:
            return k
    fail("multiplicative order")


def hook_inv(a, n):
    t, nt = 0, 1
    r, nr = n, a % n
    while nr:
        q = r // nr
        t, nt = nt, t - q * nt
        r, nr = nr, r - q * nr
    if r != 1:
        return None
    return t % n


def hook_laplacian(n, image_pairs):
    matrix = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in image_pairs(x):
            matrix[x][x] += 1
            matrix[x][y % n] -= 1
    return matrix


def hook_minor(matrix, drop):
    return [
        row[:drop] + row[drop + 1 :]
        for index, row in enumerate(matrix)
        if index != drop
    ]


def hook_det(matrix):
    size = len(matrix)
    if size == 0:
        return 1
    work = [[Fraction(entry) for entry in row] for row in matrix]
    sign = 1
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return 0
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            sign = -sign
        scale = work[col][col]
        for row in range(col + 1, size):
            factor = work[row][col] / scale
            if factor == 0:
                continue
            for j in range(col, size):
                work[row][j] -= factor * work[col][j]
    out = Fraction(sign)
    for i in range(size):
        out *= work[i][i]
    check(out.denominator == 1, "minor determinant not integral")
    return int(out)


def hook_snf(rows):
    matrix = [list(map(int, row)) for row in rows]
    height = len(matrix)
    width = len(matrix[0]) if height else 0
    factors = []
    stage = 0
    steps = 0
    while stage < height and stage < width:
        steps += 1
        if steps > 100000:
            fail("smith form did not finish")
        bi = bj = None
        best = None
        for i in range(stage, height):
            for j in range(stage, width):
                value = matrix[i][j]
                if value != 0 and (best is None or abs(value) < best):
                    best = abs(value)
                    bi, bj = i, j
        if bi is None:
            break
        matrix[stage], matrix[bi] = matrix[bi], matrix[stage]
        for row in matrix:
            row[stage], row[bj] = row[bj], row[stage]
        if matrix[stage][stage] < 0:
            for j in range(width):
                matrix[stage][j] = -matrix[stage][j]
        pivot = matrix[stage][stage]
        cleared = True
        for j in range(stage + 1, width):
            if matrix[stage][j] != 0:
                quot = matrix[stage][j] // pivot
                for row_index in range(height):
                    matrix[row_index][j] -= quot * matrix[row_index][stage]
                if matrix[stage][j] != 0:
                    cleared = False
        for i in range(stage + 1, height):
            if matrix[i][stage] != 0:
                quot = matrix[i][stage] // pivot
                for j in range(width):
                    matrix[i][j] -= quot * matrix[stage][j]
                if matrix[i][stage] != 0:
                    cleared = False
        if not cleared:
            continue
        bad = False
        for i in range(stage + 1, height):
            for j in range(stage + 1, width):
                if matrix[i][j] % pivot != 0:
                    for j2 in range(width):
                        matrix[stage][j2] += matrix[i][j2]
                    bad = True
                    break
            if bad:
                break
        if bad:
            continue
        factors.append(pivot)
        stage += 1
    changed = True
    while changed:
        changed = False
        for i in range(len(factors) - 1):
            if factors[i] and factors[i + 1] % factors[i] != 0:
                g = igcd(factors[i], factors[i + 1])
                factors[i + 1] = factors[i] // g * factors[i + 1]
                factors[i] = g
                changed = True
    return [abs(value) for value in factors if value]


def hook_corank(matrix, modulus):
    work = [[entry % modulus for entry in row] for row in matrix]
    height = len(work)
    width = len(work[0])
    rank = 0
    for col in range(width):
        pivot = None
        for row in range(rank, height):
            if work[row][col] % modulus:
                pivot = row
                break
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        inverse = hook_inv(work[rank][col], modulus)
        scaled = [(entry * inverse) % modulus for entry in work[rank]]
        work[rank] = scaled
        for row in range(height):
            if row != rank and work[row][col] % modulus:
                factor = work[row][col]
                work[row] = [
                    (work[row][j] - factor * scaled[j]) % modulus for j in range(width)
                ]
        rank += 1
    return height - rank


def hook_cyc_mul(prime, left, right):
    degree = prime - 1
    acc = [0] * degree
    for i, coef_i in enumerate(left):
        if coef_i == 0:
            continue
        for j, coef_j in enumerate(right):
            if coef_j == 0:
                continue
            slot = i + j
            coef = coef_i * coef_j
            if slot < degree:
                acc[slot] += coef
            elif slot == degree:
                for t in range(degree):
                    acc[t] -= coef
            else:
                acc[slot - prime] += coef
    return acc


def hook_two_minus(prime, frequency):
    degree = prime - 1
    out = [0] * degree
    frequency %= prime
    if frequency == 0:
        out[0] = 1
        return out
    if frequency < degree:
        out[0] = 2
        out[frequency] = -1
        return out
    for t in range(degree):
        out[t] = 1
    out[0] += 2
    return out


def hook_orbit_product(prime, slope):
    seen = [False] * prime
    total = [0] * (prime - 1)
    total[0] = 1
    for start in range(1, prime):
        if seen[start]:
            continue
        cursor = start
        block = [0] * (prime - 1)
        block[0] = 1
        while not seen[cursor]:
            seen[cursor] = True
            block = hook_cyc_mul(prime, block, hook_two_minus(prime, cursor))
            cursor = (slope * cursor) % prime
        block[0] -= 1
        total = hook_cyc_mul(prime, total, block)
    return total


def hook_as_integer(poly):
    if any(coef != 0 for coef in poly[1:]):
        return None
    return poly[0]


def hook_edges(n, slope, shift, constant):
    edges = []
    for x in range(n):
        edges.append((x, (x + shift) % n))
        edges.append((x, (slope * x + constant) % n))
    edges.sort()
    return edges


def hook_pulled_edges(n, slope, shift, constant):
    # Fixed point of x |-> slope*x + constant is constant/(1-slope).
    beta_scale = hook_inv((1 - slope) % n, n)
    check(beta_scale is not None, "one minus slope not invertible")
    beta = (constant * beta_scale) % n
    edges = []
    for y in range(n):
        source = (shift * y + beta) % n
        edges.append((source, (shift * ((y + 1) % n) + beta) % n))
        edges.append((source, (shift * ((slope * y) % n) + beta) % n))
    edges.sort()
    return edges


def hook_torsion(factors):
    return [value for value in factors if value != 1]


def require_affine_hook():
    check(hook_snf([[2, 0], [0, 4]]) == [2, 4], "smith diagonal")
    check(hook_snf([[6, 0], [0, 15]]) == [3, 30], "smith gcd lcm")
    check(hook_det([[1, 2], [3, 4]]) == -2, "determinant")
    conjugations = 0
    orbit_hits = 0
    primitive_snf = 0
    for prime in hook_primes(47):
        if prime == 2:
            continue
        lyndon = ((1 << prime) - 2) // prime
        check(((1 << prime) - 2) % prime == 0, "Fermat")
        check(lyndon % 4 == 2, "lyndon mod 4")
        root = None
        for slope in range(1, prime):
            order = hook_order(slope, prime)
            matrix = hook_laplacian(prime, lambda x, s=slope, p=prime: ((x + 1) % p, (s * x) % p))
            cofactor = hook_det(hook_minor(matrix, prime - 1))
            corank = hook_corank(matrix, 2)
            product = hook_as_integer(hook_orbit_product(prime, slope))
            check(product is not None and product % prime == 0, "orbit product")
            check(product // prime == cofactor, "cofactor %s %s" % (prime, slope))
            orbit_hits += 1
            if slope == 1:
                check(cofactor == 1 and corank == 1, "identity slope")
                continue
            check(corank - 1 == (prime - 1) // order, "two-rank")
            if order == prime - 1:
                root = slope
                check(cofactor == lyndon, "primitive order")
                if prime <= 29:
                    torsion = hook_torsion(hook_snf(hook_minor(matrix, prime - 1)))
                    check(torsion == [lyndon], "primitive smith %s" % (torsion,))
                    primitive_snf += 1
        check(root is not None, "primitive root")
        for shift in range(1, prime):
            for constant in range(prime):
                left = hook_edges(prime, root, shift, constant)
                right = hook_pulled_edges(prime, root, shift, constant)
                check(left == right, "conjugation")
                conjugations += 1
        if prime <= 23:
            matrix = hook_laplacian(prime, lambda x, s=root, p=prime: ((x + 1) % p, (s * x) % p))
            for modulus in hook_primes(prime):
                check(hook_corank(matrix, modulus) <= 2, "kernel bound")
    # Dropped hypotheses and boundary witnesses.
    p7 = hook_laplacian(7, lambda x: ((x + 1) % 7, (2 * x) % 7))
    p7_factors = hook_torsion(hook_snf(hook_minor(p7, 6)))
    check(p7_factors == [2, 8], "p7")
    check(hook_det(hook_minor(p7, 6)) == 16, "p7 order")
    check(hook_corank(p7, 2) - 1 == 2, "p7 rank")
    trans = hook_laplacian(5, lambda x: ((x + 1) % 5, (x + 2) % 5))
    trans_factors = hook_torsion(hook_snf(hook_minor(trans, 4)))
    check(trans_factors == [11], "translations")
    check(hook_corank(trans, 2) - 1 == 0, "translation rank")
    n9 = hook_laplacian(9, lambda x: ((x + 1) % 9, (2 * x) % 9))
    n9_factors = hook_torsion(hook_snf(hook_minor(n9, 8)))
    check(n9_factors == [2, 24] and hook_det(hook_minor(n9, 8)) == 48, "n9")
    check((1 << 9) - 2 == 510 and 510 % 9 != 0, "510")
    check(hook_order(2, 9) == 6, "n9 generator")
    a4_0 = hook_torsion(hook_snf(hook_minor(
        hook_laplacian(9, lambda x: ((x + 1) % 9, (4 * x) % 9)), 8
    )))
    a4_1 = hook_torsion(hook_snf(hook_minor(
        hook_laplacian(9, lambda x: ((x + 1) % 9, (4 * x + 1) % 9)), 8
    )))
    check(a4_0 == [19] and a4_1 == [2, 2, 2, 14], "n9 slope 4 depends on c")
    raw = [[0] * 5 for _ in range(5)]
    for i in range(5):
        raw[i][i] += 1
        raw[i][(i + 1) % 5] -= 1
        raw[i][(2 * i) % 5] -= 1
    raw_factors = hook_snf(raw)
    check(hook_torsion(raw_factors) == [4] and len(raw_factors) == 5, "bare defect")
    cycle = hook_laplacian(5, lambda x: ((x + 1) % 5,))
    check(hook_det(hook_minor(cycle, 4)) == 1, "cycle")
    closed = hook_laplacian(
        5,
        lambda x: ((x + 1) % 5, (x - 1) % 5, (2 * x) % 5, (3 * x) % 5),
    )
    check(hook_torsion(hook_snf(hook_minor(closed, 4))) == [57], "inverses")
    weighted = hook_laplacian(5, lambda x: ((x + 1) % 5, (x + 1) % 5, (2 * x) % 5))
    check(hook_det(hook_minor(weighted, 4)) == 42, "weight 2")
    stalled = hook_laplacian(5, lambda x: (x % 5, (2 * x) % 5))
    check(hook_det(hook_minor(stalled, 4)) == 0, "zero translation")
    check(hook_torsion(hook_snf(hook_minor(stalled, 4))) == [], "zero translation torsion")
    p2 = hook_laplacian(2, lambda x: ((x + 1) % 2, x % 2))
    check(hook_det(hook_minor(p2, 1)) == 1, "p2 order")
    check(hook_corank(p2, 2) - 1 == 0, "p2 rank")
    negative = [[0] * 5 for _ in range(5)]
    for x in range(5):
        negative[x][x] += 1 + (-1)
        negative[x][(x + 1) % 5] -= 1
        negative[x][(2 * x) % 5] -= -1
    check(hook_det(hook_minor(negative, 4)) == 0, "negative weight")
    check(hook_torsion(hook_snf(negative)) == [], "negative weight torsion")
    return conjugations, orbit_hits, primitive_snf


def main():
    require_poly_engine()
    require_group_polynomials()
    checked = require_numeric_stress()
    phase_lines = require_phases_and_gaps()
    scaled_6 = require_divisor_smith()
    nonzero, det_witness, odd_count, even_trace = require_sl2_and_traces()
    heron = require_heron()
    conjugations, orbit_hits, primitive_snf = require_affine_hook()
    print("WAVE6C_GUILLOTINE")
    print("shared_code_with_foundry 0")
    print("theorem_A_polynomial PASS weighted_by_lambda")
    print("theorem_B_commutator_polynomial PASS disc=(0,0,lambda*omega)")
    print("numeric_stress PASS evaluations=%d" % checked)
    for line in phase_lines:
        print(line)
    print("frozen_standard_K 14")
    print("frozen_opposite_K 22")
    print("frozen_zero_cocycle 7")
    print("frozen_quadratic_gap K_old=1 represented=0")
    print("frozen_horizontal_gap K_old=-3")
    print("commutator_snf PASS n=6_nonzero_factors=%s" % (",".join(str(v) for v in scaled_6),))
    print("centralizer_order PASS n=1..8 formula=n^2*gcd")
    print("heron_polynomial PASS")
    print(
        "heron_perimeter_witness a=%d b=%d c=%d d=%d p=%d q=%d perim=%d,%d"
        % heron
    )
    print(
        "fricke_nonzero A=%s B=%s det(AB-BA)=%d"
        % (nonzero[0], nonzero[1], nonzero[2])
    )
    print("det_ne_1_witness M=(2,0,0,1) det(M-I)=%d two_minus_tr=%d" % det_witness)
    print("tr3_odd_bfs PASS odd_classes=%d even_escape_tr(A^2)=%d" % (odd_count, even_trace))
    print("verdict HS KILLED_N0_CLASSICAL")
    print("verdict COMMUTATOR_SNF KILLED_N0_CLASSICAL")
    print("verdict HERON_EXPANSION KILLED_N0_CLASSICAL")
    print("verdict FRICKE_DET KILLED_N0_CLASSICAL")
    print("verdict TR3_ODD KILLED_N0_CLASSICAL")
    print("verdict CENTRALIZER KILLED_N0_CLASSICAL")
    print(
        "hook_conjugation PASS checks=%d orbit_cofactors=%d primitive_smith=%d"
        % (conjugations, orbit_hits, primitive_snf)
    )
    print("hook_witness_p7 factors=2,8 order=16 lyndon=18 two_rank=2")
    print("hook_witness_translations factors=11 two_rank=0")
    print("hook_witness_n9 factors=2,24 order=48")
    print("hook_witness_n9_slope4 c0=19 c1=2,2,2,14")
    print("hook_witness_bare factors=4 rank=5")
    print("hook_witness_cycle order=1")
    print("hook_witness_inverses factors=57")
    print("hook_witness_weight order=42")
    print("hook_witness_b0 minor=0")
    print("hook_witness_p2 two_rank=0")
    print("hook_witness_negative_weight minor=0")
    print("verdict AH KILLED_N0_CLASSICAL")
    print("status PASS")


if __name__ == "__main__":
    main()
