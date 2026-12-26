"""Numerical bounds for the common contour in G3-ANNULUS.md."""

from mpmath import iv


def _require(ok, name):
    if not ok:
        raise ArithmeticError(f"G3 annulus bound failed at {name}")


def integral_loss():
    """Bound the loss relative to the pure absolute integral at the trial radius."""
    v, pi = iv.mpf, iv.pi
    one = v(1)
    _require(iv.dps >= 50, "interval precision")
    angle = v(".072")
    sinc, cos = iv.sin(angle) / angle, iv.cos(angle)
    _require((v(".45") / (2 * pi)).b < iv.sin(angle).a, "angle")
    _require(sinc.a > v(".999").b and cos.a > v(".997").b, "sine and cosine")
    _require(iv.exp(-2 * pi * cos / iv.sin(angle)).b < v("1e-5").a, "R_y")
    _require((2 * pi * iv.cos(angle / 2) / angle).a > 87, "sine ratio")
    _require(iv.exp(-v(87)).b < v("1e-35").a, "T")
    power = v(131) / 132
    scale = (42 / (2 * pi ** 4 * sinc ** 4)) ** (one / 3)
    _require(scale.b < v(".61").a, "scale")
    _require((power * 87).a > 83 and
             (power * 2 * iv.cos(angle / 2) / v(".61")).a > 3, "exponents")
    split = v(50000)
    _require(split.a > 27, "monotone tail")
    n3q = max((split ** 3 * iv.exp(-83)).b,
              (split ** 3 * iv.exp(-3 * split ** (one / 3))).b)
    _require(n3q < v("1.3e-22").a, "polynomial times exponential")

    slope = v("1.01")
    _require((1 / cos ** 2).b < slope.a, "radial derivative")
    for case, cap in (
        ("A", 2 * pi * iv.sqrt(v(".030") * v(".40"))),
        ("B", v(".80") * v("1.02")),
        ("C and D", 40 * (v(".52") ** 2 - v(".25"))),
    ):
        _require((slope * cap).b < iv.log(v(3)).a, f"radius in {case}")

    t, y = v("1e-35"), v("1e-5")
    eps = v("1e-5")
    _require((3 * (1 + eps / 132)).b < v("3.01").a, "shifted radius")
    rho = 4 * y ** 2 * t
    u = 4 * t
    _require(((1 - rho) * (1 - y - rho)).a > v(".99").b and
             ((1 - u) * (1 - y - u * y)).a > v(".99").b, "root disks")
    dy = (4 + 4 * y ** 2) / (1 - rho)
    _require(dy.b < v("4.01").a, "relative change of y")
    terms = 12 * y ** 2 + dy
    _require((terms / (1 - terms * t)).b < 5 and
             (dy / (1 - dy * t)).b < 5, "root and logarithmic errors")
    _require((5 / cos).b < 6 and (11 / (1 - 6 * iv.exp(-83))).b < 13,
             "individual factors")
    _require(((4 * y ** 2 + 4 * y) / (1 - y)).b < 1, "prefactor")
    coeff = one + 13 * (1 + eps / 132) / eps
    _require(coeff.b < v("1.4e6").a, "sum of relative errors")
    total = v("1.4e6") * v("1.3e-22")
    change = iv.exp(total) - 1
    _require(change.b < v("2e-16").a, "product")
    loss = change / (1 - eps)
    _require(loss.b < v("3e-16").a, "comparison of angular means")
    return iv.mpf(loss.b)
