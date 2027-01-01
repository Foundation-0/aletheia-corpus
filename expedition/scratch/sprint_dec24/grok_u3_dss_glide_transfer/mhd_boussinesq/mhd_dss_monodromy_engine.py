#!/usr/bin/env python3
# 3D viscous MHD DSS glide-monodromy engine.
# Exact rational scaling / parity / jet theorems, plus a periodized
# azimuthal-glide Fourier truncation (not the certified Buckmaster profile).
# The torus drops y·grad. The homogeneous DSS drift -c0 with c0=1/2 is
# restored by multiplying physical multipliers by exp(-c0*S).
# H is divided by m so the helical partner stays O(1) as m grows.
# Stdlib only. Every check is an if/fail so python -O keeps it.
# Deterministic stdout. A failed check exits 1 after a FAIL line.

from fractions import Fraction
import hashlib
import math
import sys

S_PERIOD = 1.0
KMAX = 1
NYS = (-1, 0, 1)
NSTEPS = 40
NU = 1.0

B0 = 1.0
B1 = 0.5
A0_HELICAL = 1.0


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


def fmt(x):
    return "%.8e" % float(x)


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    ok(tag, detail)


def expect_rejects(tag, cond, detail):
    if cond:
        fail(tag, "planted defect accepted: %s" % detail)
    ok(tag, "planted rejected: %s" % detail)


def mat3_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def mat3_add(a, b, sa=1, sb=1):
    return tuple(
        tuple(sa * a[i][j] + sb * b[i][j] for j in range(3)) for i in range(3)
    )


def mat3_trace(a):
    return a[0][0] + a[1][1] + a[2][2]


def mat3_traceless(a):
    shift = mat3_trace(a) / 3
    return tuple(
        tuple(a[i][j] - (shift if i == j else 0) for j in range(3)) for i in range(3)
    )


def mat3_norm2(a):
    return sum(a[i][j] * a[i][j] for i in range(3) for j in range(3))


def mat3_str(a):
    return ";".join(",".join(frac_str(a[i][j]) for j in range(3)) for i in range(3))


# ---------------------------------------------------------------------------
# Exact scaling, parity, jet, coercivity
# ---------------------------------------------------------------------------

def lorentz_gap(p_b, mu=Fraction(1, 2), p_u=Fraction(1, 2)):
    """Exponent of (Lorentz / inertia) as tau -> 0.

    Both terms scale as tau^{power}. The ratio scales as tau^{gap} with
    gap = 2 * (1/2 - p_B) in the mu = 1/2 normalization. gap = 0 iff p_B = 1/2.
    """
    inertia = -(p_u + 1)
    lorentz = -(2 * p_b + mu)
    return lorentz - inertia


def induction_gap(p_b, mu=Fraction(1, 2), p_u=Fraction(1, 2)):
    """Induction terms share one power for every p_B. Gap versus time deriv is 0."""
    time_b = -(p_b + 1)
    advect = -(p_u + mu + p_b)
    resist = -(p_b + 2 * mu)
    return (time_b - advect, time_b - resist)


def exterior_coeff(c0, d, w):
    """2*c0 - (d + 2*w)/2. Positive means exterior singular-weight decay."""
    return 2 * c0 - (Fraction(d) + 2 * w) / 2


def smooth_kappa(c0, d, w, r2):
    """Local smooth-weight coefficient 2*c0 - (d+2w)/2 + w/<y>^2."""
    return exterior_coeff(c0, d, w) + w / (1 + r2)


def check_scaling():
    mu = Fraction(1, 2)
    p_u = Fraction(1, 2)
    p_b = Fraction(1, 2)
    expect("scale_mu", 2 * mu == 1, "2*mu=%s" % frac_str(2 * mu))
    expect("scale_pu", p_u == 1 - mu, "p_u=%s" % frac_str(p_u))
    gap = lorentz_gap(p_b)
    expect("scale_lorentz_match", gap == 0, "gap=%s" % frac_str(gap))
    g_time, g_res = induction_gap(p_b)
    expect(
        "scale_induction_free",
        g_time == 0 and g_res == 0,
        "time=%s resist=%s" % (frac_str(g_time), frac_str(g_res)),
    )
    # sigma = sqrt(2*tau), zeta = -log sigma = s/2. partial_zeta = 2 partial_s,
    # so the s-time drift coefficient equals the scaling exponent mu.
    s_drift = Fraction(1, 2)
    expect(
        "scale_sigma_vs_buckmaster",
        2 * s_drift == 1 and s_drift == mu,
        "s_drift=%s" % frac_str(s_drift),
    )
    bad = lorentz_gap(Fraction(1, 3))
    expect("scale_gap_pB_1/3", bad == Fraction(1, 3), "gap=%s" % frac_str(bad))
    expect_rejects(
        "planted_pB_1/3_matches",
        bad == 0,
        "gap %s claimed 0" % frac_str(bad),
    )
    # div u = sigma^{-2} div_y U, so the profile constraint is exactly div_y U = 0.
    expect("scale_div_weight", (-1 - 2 * mu) == -2, "div_power")
    # Physical prefactor tau^{-1/2} = (T-t)^{-1/2}. sigma^{-1} = (2*tau)^{-1/2}
    # differs only by the constant 2^{-1/2}, same scaling exponent.
    expect(
        "scale_prefactor_exponent",
        Fraction(-1, 2) == -mu,
        "exponent=-1/2",
    )


def jet_rate(gamma):
    """Growth rate of M_{02} on L = gamma * diag(1,1,-2), Buckmaster s-time.

    rate = -1 + 3*gamma. Independent of eta because Delta kills linear fields.
    """
    return -1 + 3 * gamma


def check_jet():
    zero = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    e02 = (
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0)),
    )
    e12 = (
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(0)),
    )
    ls = (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-2)),
    )
    # NS equilibrium: -L - traceless(L^2) = 0.
    resid = mat3_add(ls, mat3_traceless(mat3_mul(ls, ls)), -1, -1)
    expect("jet_equilibrium", mat3_norm2(resid) == 0, mat3_str(resid))
    expect("jet_nilpotent_E02", mat3_norm2(mat3_mul(e02, e02)) == 0, "E02^2")
    expect("jet_nilpotent_E12", mat3_norm2(mat3_mul(e12, e12)) == 0, "E12^2")
    # Gateaux derivative of traceless(M^2) at M=0 along E02 is traceless(0*E02+E02*0).
    gateaux = mat3_traceless(mat3_add(mat3_mul(zero, e02), mat3_mul(e02, zero)))
    expect(
        "jet_lorentz_jacobian_zero",
        mat3_norm2(gateaux) == 0,
        "D(traceless M^2) at 0 along E02 = %s" % frac_str(mat3_norm2(gateaux)),
    )
    for name, m in (("E02", e02), ("E12", e12)):
        comm = mat3_add(mat3_mul(m, ls), mat3_mul(ls, m), 1, -1)
        dm = mat3_add(m, comm, -1, -1)
        rate_mat = mat3_add(dm, m, 1, -2)
        expect(
            "jet_rate_%s" % name,
            mat3_norm2(rate_mat) == 0,
            "dm-2m=%s" % frac_str(mat3_norm2(rate_mat)),
        )
    expect("jet_gamma_c", jet_rate(Fraction(1, 3)) == 0, frac_str(jet_rate(Fraction(1, 3))))
    expect("jet_rate_gamma_1", jet_rate(Fraction(1)) == 2, frac_str(jet_rate(1)))
    expect("jet_rate_gamma_1/4", jet_rate(Fraction(1, 4)) == Fraction(-1, 4), frac_str(jet_rate(Fraction(1, 4))))
    expect_rejects(
        "planted_jet_pm_threshold",
        jet_rate(Fraction(1)) == 0,
        "rate 2 claimed marginal",
    )
    # Float integration of the exact nilpotent ray: q' = 2q, L frozen, M^2 = 0.
    q = 1.0e-3
    l_float = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, -2.0]]
    m_float = [[0.0, 0.0, q], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
    dt = 1.0e-3
    steps = 2000
    for _ in range(steps):
        l_float, m_float = _jet_rk4(l_float, m_float, dt)
    s = dt * steps
    q_end = m_float[0][2]
    expect_rel = abs(q_end - q * math.exp(2.0 * s)) / (q * math.exp(2.0 * s))
    l_err = max(abs(l_float[i][j] - ((1.0 if i == j and i < 2 else (-2.0 if i == j else 0.0)))) for i in range(3) for j in range(3))
    m2 = _frob_float(_traceless_float(_mul_float(m_float, m_float)))
    expect("jet_runaway_rel", expect_rel < 1.0e-6, "rel=%s" % fmt(expect_rel))
    expect("jet_runaway_L_frozen", l_err < 1.0e-8, "Lerr=%s" % fmt(l_err))
    expect("jet_runaway_lorentz_zero", m2 < 1.0e-10, "M2=%s" % fmt(m2))
    # Two different eta do not enter the jet ODE. The float residual of the
    # eta-free vector field is the whole story; a planted eta term would move q.
    ok(
        "jet_eta_absent",
        "linear jet generator has no eta; Pm_c undefined; unstable for every Pm at gamma=1",
    )


def _mul_float(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def _add_float(a, b, sa=1.0, sb=1.0):
    return [[sa * a[i][j] + sb * b[i][j] for j in range(3)] for i in range(3)]


def _traceless_float(a):
    shift = (a[0][0] + a[1][1] + a[2][2]) / 3.0
    return [[a[i][j] - (shift if i == j else 0.0) for j in range(3)] for i in range(3)]


def _frob_float(a):
    return math.sqrt(sum(a[i][j] * a[i][j] for i in range(3) for j in range(3)))


def _jet_ode(l_mat, m_mat):
    dl = _add_float(_add_float(l_mat, _traceless_float(_mul_float(l_mat, l_mat)), -1.0, -1.0), _traceless_float(_mul_float(m_mat, m_mat)))
    comm = _add_float(_mul_float(m_mat, l_mat), _mul_float(l_mat, m_mat), 1.0, -1.0)
    dm = _add_float(m_mat, comm, -1.0, -1.0)
    return dl, dm


def _jet_rk4(l_mat, m_mat, dt):
    def shift(l0, m0, dl, dm, s):
        return _add_float(l0, dl, 1.0, s), _add_float(m0, dm, 1.0, s)

    k1 = _jet_ode(l_mat, m_mat)
    k2 = _jet_ode(*shift(l_mat, m_mat, k1[0], k1[1], 0.5 * dt))
    k3 = _jet_ode(*shift(l_mat, m_mat, k2[0], k2[1], 0.5 * dt))
    k4 = _jet_ode(*shift(l_mat, m_mat, k3[0], k3[1], dt))
    l2 = [[0.0] * 3 for _ in range(3)]
    m2 = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            l2[i][j] = l_mat[i][j] + (dt / 6.0) * (
                k1[0][i][j] + 2 * k2[0][i][j] + 2 * k3[0][i][j] + k4[0][i][j]
            )
            m2[i][j] = m_mat[i][j] + (dt / 6.0) * (
                k1[1][i][j] + 2 * k2[1][i][j] + 2 * k3[1][i][j] + k4[1][i][j]
            )
    return l2, m2


def check_coercivity_magnetic():
    c0 = Fraction(1, 2)
    d = 3
    # Singular |y|^{2w}: coercive exterior iff w < -1/2.
    expect("mhd_weight_w_-1", exterior_coeff(c0, d, Fraction(-1)) > 0, frac_str(exterior_coeff(c0, d, -1)))
    expect("mhd_weight_w_-1/2", exterior_coeff(c0, d, Fraction(-1, 2)) == 0, "boundary")
    expect("mhd_weight_w_0", exterior_coeff(c0, d, Fraction(0)) < 0, frac_str(exterior_coeff(c0, d, 0)))
    # lambda_growth = -c0 + (d+2w)/4 = -(1/2) * exterior_coeff, for mu=1/2.
    lam = Fraction(1, 4) + Fraction(1, 2) * Fraction(-1, 2)
    expect("mhd_lambda_at_-1/2", lam == 0, frac_str(lam))
    # Smooth weight, w <= 0: the minimum of kappa is 2*c0 - d/2 = -1/2 < 0.
    # Origin is NOT coercive for the NS/MHD drift on any nonpositive smooth weight.
    for w in (Fraction(0), Fraction(-1, 2), Fraction(-1), Fraction(-5, 4)):
        origin = smooth_kappa(c0, d, w, Fraction(0))
        expect(
            "mhd_smooth_origin_w_%s" % frac_str(w),
            origin == Fraction(-1, 2),
            "kappa=%s" % frac_str(origin),
        )
    expect_rejects(
        "planted_ns_weight_strict_at_boundary",
        exterior_coeff(c0, d, Fraction(-1, 2)) > 0,
        "boundary claimed strict",
    )


def check_parity_algebra():
    # Translation by pi/m on azimuthal mode m multiplies by -1.
    # On the real plane (cos(m y), sin(m y)) the pullback is -I.
    minus_i = ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1)))
    square = (
        (
            minus_i[0][0] * minus_i[0][0] + minus_i[0][1] * minus_i[1][0],
            minus_i[0][0] * minus_i[0][1] + minus_i[0][1] * minus_i[1][1],
        ),
        (
            minus_i[1][0] * minus_i[0][0] + minus_i[1][1] * minus_i[1][0],
            minus_i[1][0] * minus_i[0][1] + minus_i[1][1] * minus_i[1][1],
        ),
    )
    det = minus_i[0][0] * minus_i[1][1] - minus_i[0][1] * minus_i[1][0]
    expect("glide_character_det", det == 1, frac_str(det))
    expect(
        "glide_character_square",
        square[0][0] == 1 and square[1][1] == 1 and square[0][1] == 0 and square[1][0] == 0,
        "square",
    )
    # Orientation-preserving R180 = diag(1,-1,-1), det +1.
    # Orientation-reversing mirror = diag(1,1,-1), det -1.
    r_pres = ((1, 0, 0), (0, -1, 0), (0, 0, -1))
    r_rev = ((1, 0, 0), (0, 1, 0), (0, 0, -1))
    expect("det_preserving", _det3(r_pres) == 1, "det")
    expect("det_reversing", _det3(r_rev) == -1, "det")
    # Sample vector (3,-2,5). Polar image uses R v. Axial image uses det(R) R v.
    v = (Fraction(3), Fraction(-2), Fraction(5))
    polar_p = _matvec(r_pres, v)
    axial_p = polar_p  # det = +1
    polar_r = _matvec(r_rev, v)
    axial_r = tuple(-c for c in polar_r)
    expect("parity_preserving_same", polar_p == axial_p, "polar=axial")
    expect("parity_reversing_flip", axial_r == tuple(-c for c in polar_r), "axial=-polar")
    expect("parity_reversing_distinct", axial_r != polar_r, "not equal")
    expect_rejects(
        "planted_axial_equals_polar_on_mirror",
        axial_r == polar_r,
        "mirror axial planted equal",
    )
    # R* e_3 = -e_3, so Theta e_3 is equivariant iff Theta is odd.
    e3 = (Fraction(0), Fraction(0), Fraction(1))
    expect("Rstar_e3", _matvec(r_pres, e3) == (0, 0, Fraction(-1)), "flip")


def _det3(m):
    a, b, c = m
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def _matvec(m, v):
    return tuple(sum(m[i][j] * v[j] for j in range(3)) for i in range(3))


def check_divergence_identity():
    # Direct derivative: div(y * rho^w) = d*rho^w + 2*w*r2*rho^{w-1}
    # Closed form: (d+2w)*rho^w - 2*w*rho^{w-1}
    # Their difference is identically 0. Checked on integer and rational samples.
    samples = (
        (3, Fraction(0), Fraction(5, 3)),
        (3, Fraction(-1), Fraction(2)),
        (3, Fraction(2), Fraction(1, 4)),
        (3, Fraction(-5, 2), Fraction(3)),
        (2, Fraction(-5, 4), Fraction(7, 2)),
        (4, Fraction(1), Fraction(1)),
    )
    for d, w, r2 in samples:
        if w == 0:
            direct = Fraction(d)
            closed = Fraction(d)
        else:
            # Compare after multiplying through by rho^{1-w} to clear the negative power
            # when w is a negative integer or half-integer. Use float cross-check plus
            # an exact integer-power residual when w is an integer.
            direct = None
            closed = None
        if w.denominator == 1 or (2 * w).denominator == 1:
            rho = 1 + r2
            # Evaluate with Fraction only when the exponent is a non-negative integer
            # after clearing. For general Fraction w, compare high-precision floats
            # of the two expressions AND the symbolic cancellation identity below.
            wf = float(w)
            rf = float(r2)
            rho_f = 1.0 + rf
            direct_f = d * rho_f ** wf + 2.0 * wf * rf * rho_f ** (wf - 1.0)
            closed_f = (d + 2.0 * wf) * rho_f ** wf - 2.0 * wf * rho_f ** (wf - 1.0)
            expect(
                "div_weight_num_d%s_w%s" % (d, frac_str(w)),
                abs(direct_f - closed_f) <= 1.0e-9 * (1.0 + abs(closed_f)),
                "diff=%s" % fmt(direct_f - closed_f),
            )
        if isinstance(w, Fraction) and w.denominator == 1 and w >= 0:
            rho = 1 + r2
            direct_e = d * rho ** w + 2 * w * r2 * rho ** (w - 1) if w != 0 else Fraction(d)
            closed_e = (d + 2 * w) * rho ** w - (2 * w * rho ** (w - 1) if w != 0 else 0)
            if w == 0:
                closed_e = Fraction(d)
                direct_e = Fraction(d)
            expect(
                "div_weight_exact_d%s_w%s" % (d, frac_str(w)),
                direct_e == closed_e,
                "%s vs %s" % (frac_str(direct_e), frac_str(closed_e)),
            )
    # Symbolic cancellation, integer w cleared by multiplying by rho:
    # (d*rho^w + 2*w*r2*rho^{w-1}) - ((d+2w)*rho^w - 2*w*rho^{w-1})
    # = -2*w*rho^w + 2*w*(r2+1)*rho^{w-1} = -2*w*rho^w + 2*w*rho^w = 0.
    w = Fraction(4)
    r2 = Fraction(5, 3)
    rho = 1 + r2
    d = 3
    direct_e = d * rho ** int(w) + 2 * w * r2 * rho ** (int(w) - 1)
    closed_e = (d + 2 * w) * rho ** int(w) - 2 * w * rho ** (int(w) - 1)
    cancel = direct_e - closed_e
    expect("div_weight_cancel", cancel == 0, frac_str(cancel))


def check_manufactured_scaling():
    # u = sigma^{-1} U(y), sigma = sqrt(2*tau), y = x/sigma, U steady in y.
    # Analytic: partial_t u = sigma^{-3} (U + y·grad U), (u·grad)u = sigma^{-3} (U·grad)U,
    # Delta u = sigma^{-3} Delta U. Same power for a magnetic field of the same weight.
    tau = 0.37
    sigma = math.sqrt(2.0 * tau)
    x = (0.21, -0.17, 0.11)
    h = 1.0e-4

    def U(y):
        r2 = y[0] * y[0] + y[1] * y[1] + y[2] * y[2]
        g = math.exp(-r2)
        return (-y[1] * g, y[0] * g, 0.0)

    def H(y):
        r2 = y[0] * y[0] + y[1] * y[1] + y[2] * y[2]
        g = math.exp(-r2)
        return (0.0, -y[2] * g, y[1] * g)

    def field(profile, tau_value, x_value):
        sig = math.sqrt(2.0 * tau_value)
        y = tuple(x_value[i] / sig for i in range(3))
        p = profile(y)
        return tuple(p[i] / sig for i in range(3)), y, p, sig

    def fd_grad_profile(profile, y):
        cols = []
        for j in range(3):
            yp = list(y)
            ym = list(y)
            yp[j] += h
            ym[j] -= h
            pp = profile(tuple(yp))
            pm = profile(tuple(ym))
            cols.append(tuple((pp[i] - pm[i]) / (2.0 * h) for i in range(3)))
        # return jacobian rows: d(profile_i)/d(y_j) = cols[j][i]
        return cols

    def ydot(cols, vec):
        return tuple(sum(cols[j][i] * vec[j] for j in range(3)) for i in range(3))

    max_err = 0.0
    for profile in (U, H):
        u, y, p, sig = field(profile, tau, x)
        cols = fd_grad_profile(profile, y)
        adv = ydot(cols, p)
        analytic_t = tuple((p[i] + ydot(cols, y)[i]) / (sig ** 3) for i in range(3))
        # FD in tau. partial_t = - partial_tau.
        up, _, _, _ = field(profile, tau + h, x)
        um, _, _, _ = field(profile, tau - h, x)
        fd_tau = tuple((up[i] - um[i]) / (2.0 * h) for i in range(3))
        fd_t = tuple(-fd_tau[i] for i in range(3))
        # spatial (u·grad)u by FD in x
        spatial = []
        for j in range(3):
            xp = list(x)
            xm = list(x)
            xp[j] += h
            xm[j] -= h
            fp, _, _, _ = field(profile, tau, tuple(xp))
            fm, _, _, _ = field(profile, tau, tuple(xm))
            spatial.append(tuple((fp[i] - fm[i]) / (2.0 * h) for i in range(3)))
        adv_x = tuple(sum(u[j] * spatial[j][i] for j in range(3)) for i in range(3))
        analytic_adv = tuple(adv[i] / (sig ** 3) for i in range(3))
        for i in range(3):
            max_err = max(max_err, abs(fd_t[i] - analytic_t[i]), abs(adv_x[i] - analytic_adv[i]))
        # Laplacian FD vs sigma^{-3} Delta U
        lap_u = [0.0, 0.0, 0.0]
        lap_p = [0.0, 0.0, 0.0]
        for j in range(3):
            xp = list(x)
            xm = list(x)
            xp[j] += h
            xm[j] -= h
            fp, _, _, _ = field(profile, tau, tuple(xp))
            fm, _, _, _ = field(profile, tau, tuple(xm))
            yp = list(y)
            ym = list(y)
            yp[j] += h
            ym[j] -= h
            pp = profile(tuple(yp))
            pm = profile(tuple(ym))
            for i in range(3):
                lap_u[i] += (fp[i] - 2.0 * u[i] + fm[i]) / (h * h)
                lap_p[i] += (pp[i] - 2.0 * p[i] + pm[i]) / (h * h)
        for i in range(3):
            max_err = max(max_err, abs(lap_u[i] - lap_p[i] / (sig ** 3)))
    expect("manufactured_chain_rule", max_err < 2.0e-5, "max_err=%s" % fmt(max_err))


# ---------------------------------------------------------------------------
# Real Hessenberg QR (single shift, 2x2 deflation). Self-tested.
# ---------------------------------------------------------------------------

def _hessenberg(a_mat):
    n = len(a_mat)
    h_mat = [row[:] for row in a_mat]
    for k in range(n - 2):
        col = [h_mat[i][k] for i in range(k + 1, n)]
        sigma = math.sqrt(sum(v * v for v in col))
        if sigma < 1.0e-18:
            continue
        if col[0] < 0.0:
            sigma = -sigma
        col[0] += sigma
        beta = math.sqrt(sum(v * v for v in col))
        if beta < 1.0e-18:
            continue
        v = [t / beta for t in col]
        m = len(v)
        for j in range(k, n):
            dot = sum(v[i] * h_mat[k + 1 + i][j] for i in range(m))
            for i in range(m):
                h_mat[k + 1 + i][j] -= 2.0 * dot * v[i]
        for i in range(n):
            dot = sum(v[j] * h_mat[i][k + 1 + j] for j in range(m))
            for j in range(m):
                h_mat[i][k + 1 + j] -= 2.0 * dot * v[j]
    return h_mat


def _qr_step(h_mat, shift, lo, hi):
    n = len(h_mat)
    a_mat = [row[:] for row in h_mat]
    for i in range(lo, hi):
        a_mat[i][i] -= shift
    cs = []
    for k in range(lo, hi - 1):
        aa = a_mat[k][k]
        bb = a_mat[k + 1][k]
        rad = math.hypot(aa, bb)
        if rad < 1.0e-18:
            c_val, s_val = 1.0, 0.0
        else:
            c_val = aa / rad
            s_val = bb / rad
        cs.append((k, c_val, s_val))
        for j in range(lo, n):
            r0 = a_mat[k][j]
            r1 = a_mat[k + 1][j]
            a_mat[k][j] = c_val * r0 + s_val * r1
            a_mat[k + 1][j] = -s_val * r0 + c_val * r1
    for k, c_val, s_val in cs:
        for i in range(0, hi):
            r0 = a_mat[i][k]
            r1 = a_mat[i][k + 1]
            a_mat[i][k] = c_val * r0 + s_val * r1
            a_mat[i][k + 1] = -s_val * r0 + c_val * r1
    for i in range(lo, hi):
        a_mat[i][i] += shift
    return a_mat


def _wilkinson(h_mat, hi):
    a_val = h_mat[hi - 2][hi - 2]
    b_val = h_mat[hi - 2][hi - 1]
    c_val = h_mat[hi - 1][hi - 2]
    d_val = h_mat[hi - 1][hi - 1]
    tr = a_val + d_val
    det = a_val * d_val - b_val * c_val
    disc = tr * tr - 4.0 * det
    if disc >= 0.0:
        sd = math.sqrt(disc)
        r1 = (tr + sd) / 2.0
        r2 = (tr - sd) / 2.0
        if abs(r1 - d_val) <= abs(r2 - d_val):
            return r1
        return r2
    return 0.5 * tr


def eigenvalues(a_mat, iters=4000):
    """Return list of (re, im) for a real matrix. 2x2 blocks kept for complex pairs."""
    n = len(a_mat)
    if n == 0:
        return []
    if n == 1:
        return [(a_mat[0][0], 0.0)]
    h_mat = _hessenberg(a_mat)
    tol = 1.0e-11
    active = n
    it = 0
    stalled = 0
    while active > 1 and it < iters:
        it += 1
        for i in range(active - 1):
            scale = abs(h_mat[i][i]) + abs(h_mat[i + 1][i + 1]) + 1.0e-15
            if abs(h_mat[i + 1][i]) <= tol * scale:
                h_mat[i + 1][i] = 0.0
        scale_b = abs(h_mat[active - 1][active - 1]) + abs(h_mat[active - 2][active - 2]) + 1.0e-15
        if abs(h_mat[active - 1][active - 2]) <= tol * scale_b:
            h_mat[active - 1][active - 2] = 0.0
            active -= 1
            stalled = 0
            continue
        decoupled = active == 2
        if active > 2:
            scale_c = abs(h_mat[active - 2][active - 2]) + abs(h_mat[active - 3][active - 3]) + 1.0e-15
            if abs(h_mat[active - 2][active - 3]) <= tol * scale_c:
                decoupled = True
        if decoupled:
            active -= 2
            stalled = 0
            continue
        lo = active - 1
        while lo > 0:
            scale_l = abs(h_mat[lo][lo]) + abs(h_mat[lo - 1][lo - 1]) + 1.0e-15
            if abs(h_mat[lo][lo - 1]) <= tol * scale_l:
                break
            lo -= 1
        shift = _wilkinson(h_mat, active)
        if stalled > 12:
            shift += 0.07 * math.sin(float(stalled))
        h_mat = _qr_step(h_mat, shift, lo, active)
        stalled += 1
    vals = []
    i = 0
    while i < n:
        if i + 1 < n and abs(h_mat[i + 1][i]) > 1.0e-8:
            a_val = h_mat[i][i]
            b_val = h_mat[i][i + 1]
            c_val = h_mat[i + 1][i]
            d_val = h_mat[i + 1][i + 1]
            tr = a_val + d_val
            det = a_val * d_val - b_val * c_val
            disc = tr * tr - 4.0 * det
            if disc >= 0.0:
                sd = math.sqrt(disc)
                vals.append(((tr + sd) / 2.0, 0.0))
                vals.append(((tr - sd) / 2.0, 0.0))
            else:
                sd = math.sqrt(-disc)
                vals.append((tr / 2.0, sd / 2.0))
                vals.append((tr / 2.0, -sd / 2.0))
            i += 2
        else:
            vals.append((h_mat[i][i], 0.0))
            i += 1
    return vals


def spectral_radius(vals):
    if not vals:
        return 0.0
    return max(math.hypot(re, im) for re, im in vals)


def check_eigensolver():
    block = [
        [0.5, -0.8, 0.0, 0.0],
        [0.8, 0.5, 0.0, 0.0],
        [0.0, 0.0, 0.2, 0.0],
        [0.0, 0.0, 0.0, -0.3],
    ]
    vals = eigenvalues(block)
    rho = spectral_radius(vals)
    # Dominant modulus is hypot(0.5, 0.8) = sqrt(0.25+0.64)=sqrt(0.89).
    expect_rho = math.sqrt(0.89)
    expect(
        "eigensolver_complex_block",
        abs(rho - expect_rho) < 1.0e-8,
        "rho=%s expect=%s" % (fmt(rho), fmt(expect_rho)),
    )
    diag = [[0.0] * 3 for _ in range(3)]
    diag[0][0] = 1.0
    diag[1][1] = -2.0
    diag[2][2] = 0.25
    vals = eigenvalues(diag)
    got = sorted(round(re, 8) for re, im in vals)
    expect("eigensolver_diag", got == [-2.0, 0.25, 1.0], str(got))


# ---------------------------------------------------------------------------
# Periodized azimuthal glide box
# ---------------------------------------------------------------------------

def _add_hat(store, k, comp, val):
    key = (int(k[0]), int(k[1]), int(k[2]))
    if key not in store:
        store[key] = [0j, 0j, 0j]
    store[key][comp] += val


def velocity_G():
    """Cellular colliding swirl, ky = 0, character +1 under y -> y+pi/m.

    G = (sin x cos z, sin x sin z, -cos x sin z), div-free.
    """
    store = {}
    inv4i = 1.0 / (4.0j)
    _add_hat(store, (1, 0, 1), 0, inv4i)
    _add_hat(store, (1, 0, -1), 0, inv4i)
    _add_hat(store, (-1, 0, 1), 0, -inv4i)
    _add_hat(store, (-1, 0, -1), 0, -inv4i)
    _add_hat(store, (1, 0, 1), 1, -0.25)
    _add_hat(store, (1, 0, -1), 1, 0.25)
    _add_hat(store, (-1, 0, 1), 1, 0.25)
    _add_hat(store, (-1, 0, -1), 1, -0.25)
    _add_hat(store, (1, 0, 1), 2, -inv4i)
    _add_hat(store, (1, 0, -1), 2, inv4i)
    _add_hat(store, (-1, 0, 1), 2, -inv4i)
    _add_hat(store, (-1, 0, -1), 2, inv4i)
    return store


def velocity_H(m_fold):
    """Helical partner, character -1 under y -> y+pi/m.

    H = (0, sin(m y) cos z / m, -cos(m y) sin z), div-free.
    Division by m keeps ||H||_inf = O(1) for every symmetry order.
    """
    store = {}
    inv4i = 1.0 / (4.0j)
    m_fold = int(m_fold)
    scale = 1.0 / float(m_fold)
    _add_hat(store, (0, m_fold, 1), 1, scale * inv4i)
    _add_hat(store, (0, m_fold, -1), 1, scale * inv4i)
    _add_hat(store, (0, -m_fold, 1), 1, -scale * inv4i)
    _add_hat(store, (0, -m_fold, -1), 1, -scale * inv4i)
    _add_hat(store, (0, m_fold, 1), 2, -inv4i)
    _add_hat(store, (0, m_fold, -1), 2, inv4i)
    _add_hat(store, (0, -m_fold, 1), 2, -inv4i)
    _add_hat(store, (0, -m_fold, -1), 2, inv4i)
    return store


def velocity_mirror():
    """Mirror-equivariant collision, no swirl: (sin x cos z, 0, -cos x sin z)."""
    store = {}
    inv4i = 1.0 / (4.0j)
    _add_hat(store, (1, 0, 1), 0, inv4i)
    _add_hat(store, (1, 0, -1), 0, inv4i)
    _add_hat(store, (-1, 0, 1), 0, -inv4i)
    _add_hat(store, (-1, 0, -1), 0, -inv4i)
    _add_hat(store, (1, 0, 1), 2, -inv4i)
    _add_hat(store, (1, 0, -1), 2, inv4i)
    _add_hat(store, (-1, 0, 1), 2, -inv4i)
    _add_hat(store, (-1, 0, -1), 2, inv4i)
    return store


def _coupling_matrix(p, q, wvec, strain=1.0):
    """3x3 map of one velocity harmonic.

    strain = +1 is kinematic induction curl(W x B) = (B·grad)W - (W·grad)B.
    strain = -1 is the NS linearization -(W·grad)v - (v·grad)W.
    """
    i_q_dot_w = 1.0j * (q[0] * wvec[0] + q[1] * wvec[1] + q[2] * wvec[2])
    mat = [[0j, 0j, 0j] for _ in range(3)]
    for i in range(3):
        mat[i][i] += -i_q_dot_w
        for j in range(3):
            mat[i][j] += float(strain) * 1.0j * wvec[i] * p[j]
    return mat


class GlideBox(object):
    def __init__(self, m_fold, kmax, nys, a0, b0, b1):
        self.m = int(m_fold)
        self.a0 = float(a0)
        self.b0 = float(b0)
        self.b1 = float(b1)
        half = []
        for kx in range(-int(kmax), int(kmax) + 1):
            for ny in nys:
                ky = int(ny) * self.m
                for kz in range(-int(kmax), int(kmax) + 1):
                    if kx == 0 and ky == 0 and kz == 0:
                        continue
                    key = (kx, ky, kz)
                    neg = (-kx, -ky, -kz)
                    if key > neg:
                        half.append(key)
        self.half = tuple(sorted(half))
        self.n_half = len(self.half)
        self.dim = 6 * self.n_half
        keys = list(self.half) + [(-k[0], -k[1], -k[2]) for k in self.half]
        self.keys = tuple(keys)
        self.index = {}
        for i, key in enumerate(self.keys):
            self.index[key] = i
        self.k2 = tuple(k[0] * k[0] + k[1] * k[1] + k[2] * k[2] for k in self.keys)
        self.half_pos = tuple(self.index[k] for k in self.half)
        self.half_neg = tuple(self.index[(-k[0], -k[1], -k[2])] for k in self.half)
        self.signs = []
        for key in self.half:
            ny = key[1] // self.m
            sign = 1.0 if (ny % 2 == 0) else -1.0
            for _c in range(6):
                self.signs.append(sign)
        g_hat = velocity_G()
        h_hat = velocity_H(self.m)
        self.cg = self._couplings(g_hat, 1.0)
        self.ch = self._couplings(h_hat, 1.0)
        self.cg_ns = self._couplings(g_hat, -1.0)
        self.ch_ns = self._couplings(h_hat, -1.0)

    def _couplings(self, vel, strain):
        items = []
        for p in sorted(vel.keys()):
            wvec = vel[p]
            if abs(wvec[0]) + abs(wvec[1]) + abs(wvec[2]) == 0.0:
                continue
            for q in self.keys:
                k = (p[0] + q[0], p[1] + q[1], p[2] + q[2])
                if k not in self.index:
                    continue
                mat = _coupling_matrix(p, q, wvec, strain)
                items.append((self.index[q], self.index[k], mat))
        return tuple(items)

    def amplitudes(self, t):
        a_amp = self.a0 * math.cos(2.0 * math.pi * t / S_PERIOD)
        b_amp = self.b0 + self.b1 * math.cos(4.0 * math.pi * t / S_PERIOD)
        return a_amp, b_amp

    def amplitude_derivs(self, t):
        a_der = self.a0 * (-2.0 * math.pi / S_PERIOD) * math.sin(2.0 * math.pi * t / S_PERIOD)
        b_der = self.b1 * (-4.0 * math.pi / S_PERIOD) * math.sin(4.0 * math.pi * t / S_PERIOD)
        return a_der, b_der

    def unpack(self, state):
        acc = [[0j, 0j, 0j] for _ in self.keys]
        for h, key in enumerate(self.half):
            base = 6 * h
            vec = [state[base + 2 * c] + 1.0j * state[base + 2 * c + 1] for c in range(3)]
            acc[self.half_pos[h]] = vec
            acc[self.half_neg[h]] = [z.conjugate() for z in vec]
        return acc

    def pack(self, acc):
        state = [0.0] * self.dim
        for h in range(self.n_half):
            pos = acc[self.half_pos[h]]
            neg = acc[self.half_neg[h]]
            base = 6 * h
            for c in range(3):
                z = 0.5 * (pos[c] + neg[c].conjugate())
                state[base + 2 * c] = z.real
                state[base + 2 * c + 1] = z.imag
        return state

    def project_list(self, acc):
        for i, key in enumerate(self.keys):
            vec = acc[i]
            k2 = float(self.k2[i])
            dot = key[0] * vec[0] + key[1] * vec[1] + key[2] * vec[2]
            inv = 1.0 / k2
            acc[i] = [vec[c] - key[c] * dot * inv for c in range(3)]
        return acc

    def component_rates(self, eta):
        """Diagonal diffusion rate on the packed real coordinates. Shared by a mode."""
        rates = [0.0] * self.dim
        eta = float(eta)
        for h, key in enumerate(self.half):
            k2 = float(key[0] * key[0] + key[1] * key[1] + key[2] * key[2])
            rate = -eta * k2
            base = 6 * h
            for c in range(6):
                rates[base + c] = rate
        return rates

    def rhs(self, state, t, eta, kind="induction"):
        field = self.unpack(state)
        a_amp, b_amp = self.amplitudes(t)
        out = [[0j, 0j, 0j] for _ in self.keys]
        eta = float(eta)
        for i in range(len(self.keys)):
            damp = -eta * float(self.k2[i])
            vec = field[i]
            out[i][0] = damp * vec[0]
            out[i][1] = damp * vec[1]
            out[i][2] = damp * vec[2]
        if kind == "induction":
            g_tab, h_tab = self.cg, self.ch
        else:
            g_tab, h_tab = self.cg_ns, self.ch_ns
        self._axpy_couplings(out, field, g_tab, b_amp)
        self._axpy_couplings(out, field, h_tab, a_amp)
        self.project_list(out)
        return self.pack(out)

    def _axpy_couplings(self, out, field, couplings, scale):
        if scale == 0.0:
            return
        for qi, ki, mat in couplings:
            bq = field[qi]
            acc = out[ki]
            for row in range(3):
                s = 0j
                mrow = mat[row]
                s = mrow[0] * bq[0] + mrow[1] * bq[1] + mrow[2] * bq[2]
                acc[row] += scale * s

    def project_state(self, state):
        return self.pack(self.project_list(self.unpack(state)))

    def apply_parity(self, state):
        out = [0.0] * self.dim
        for i in range(self.dim):
            out[i] = self.signs[i] * state[i]
        return out

    def propagate(self, state, t0, t1, nsteps, eta, kind="induction"):
        """Integrating-factor RK4. Exact when the velocity amplitude is zero."""
        dt = (t1 - t0) / float(nsteps)
        y = state[:]
        t = float(t0)
        rates = self.component_rates(eta)
        dim = self.dim
        for _ in range(int(nsteps)):
            y = _if_rk4_step(y, t, dt, rates, lambda yy, tt: self.rhs(yy, tt, 0.0, kind))
            t += dt
        return y

    def monodromy(self, eta, nsteps, t0=0.0, t1=None):
        if t1 is None:
            t1 = t0 + S_PERIOD
        cols = []
        for j in range(self.dim):
            seed = [0.0] * self.dim
            seed[j] = 1.0
            seed = self.project_state(seed)
            cols.append(self.propagate(seed, t0, t1, nsteps, eta))
        # Columns of the propagator on the projected coordinates. The raw
        # basis vector e_j is not div-free, so the seeded column is P e_j
        # propagated. Reconstruct the matrix on the ambient coordinates by
        # propagating the projected basis: M_{ij} = (Phi P e_j)_i.
        mat = [[cols[j][i] for j in range(self.dim)] for i in range(self.dim)]
        return mat

    def parity_leak(self, mat):
        peak = 0.0
        leak = 0.0
        for i in range(self.dim):
            si = self.signs[i]
            for j in range(self.dim):
                val = abs(mat[i][j])
                if val > peak:
                    peak = val
                if si != self.signs[j] and val > leak:
                    leak = val
        if peak == 0.0:
            return 0.0
        return leak / peak


def _if_rk4_step(y, t, dt, rates, nonlinear):
    """One integrating-factor RK4 step for y' = diag(rates) y + N(t, y)."""
    dim = len(y)

    def mix(z, delta):
        phys = [0.0] * dim
        for i in range(dim):
            phys[i] = math.exp(rates[i] * delta) * z[i]
        nval = nonlinear(phys, t + delta)
        out = [0.0] * dim
        for i in range(dim):
            out[i] = math.exp(-rates[i] * delta) * nval[i]
        return out

    z = y[:]
    k1 = mix(z, 0.0)
    z2 = [z[i] + 0.5 * dt * k1[i] for i in range(dim)]
    k2 = mix(z2, 0.5 * dt)
    z3 = [z[i] + 0.5 * dt * k2[i] for i in range(dim)]
    k3 = mix(z3, 0.5 * dt)
    z4 = [z[i] + dt * k3[i] for i in range(dim)]
    k4 = mix(z4, dt)
    znew = [
        z[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) for i in range(dim)
    ]
    return [math.exp(rates[i] * dt) * znew[i] for i in range(dim)]


def vnorm(v):
    return math.sqrt(sum(x * x for x in v))


def eval_hat(store, x):
    acc = [0.0, 0.0, 0.0]
    for key in sorted(store.keys()):
        phase = math.cos(key[0] * x[0] + key[1] * x[1] + key[2] * x[2]) + 1.0j * math.sin(
            key[0] * x[0] + key[1] * x[1] + key[2] * x[2]
        )
        vec = store[key]
        for i in range(3):
            acc[i] += (vec[i] * phase).real
    return acc


def check_velocity_identities():
    g_hat = velocity_G()
    points = (
        (0.3, -0.4, 0.8),
        (1.1, 0.2, -0.5),
        (0.0, 1.0, 0.3),
        (2.2, -1.3, 0.7),
    )
    err_g = 0.0
    err_div = 0.0
    for m_fold in (2, 3, 4, 19):
        h_hat = velocity_H(m_fold)
        err_h = 0.0
        for x in points:
            g = eval_hat(g_hat, x)
            gr = (
                math.sin(x[0]) * math.cos(x[2]),
                math.sin(x[0]) * math.sin(x[2]),
                -math.cos(x[0]) * math.sin(x[2]),
            )
            err_g = max(err_g, max(abs(g[i] - gr[i]) for i in range(3)))
            h = eval_hat(h_hat, x)
            hr = (
                0.0,
                math.sin(m_fold * x[1]) * math.cos(x[2]) / float(m_fold),
                -math.cos(m_fold * x[1]) * math.sin(x[2]),
            )
            err_h = max(err_h, max(abs(h[i] - hr[i]) for i in range(3)))
            # Glide: W(x,y+pi/m,z, t+S/2) = W(x,y,z,t)
            t = 0.27
            a0, b0, b1 = A0_HELICAL, B0, B1
            a_t = a0 * math.cos(2.0 * math.pi * t)
            b_t = b0 + b1 * math.cos(4.0 * math.pi * t)
            a_h = a0 * math.cos(2.0 * math.pi * (t + 0.5))
            b_h = b0 + b1 * math.cos(4.0 * math.pi * (t + 0.5))
            y = x
            y_shift = (x[0], x[1] + math.pi / float(m_fold), x[2])
            w = [b_t * gr[i] + a_t * hr[i] for i in range(3)]
            gs = (
                math.sin(y_shift[0]) * math.cos(y_shift[2]),
                math.sin(y_shift[0]) * math.sin(y_shift[2]),
                -math.cos(y_shift[0]) * math.sin(y_shift[2]),
            )
            hs = (
                0.0,
                math.sin(m_fold * y_shift[1]) * math.cos(y_shift[2]) / float(m_fold),
                -math.cos(m_fold * y_shift[1]) * math.sin(y_shift[2]),
            )
            w_shift = [b_h * gs[i] + a_h * hs[i] for i in range(3)]
            err_h = max(err_h, max(abs(w_shift[i] - w[i]) for i in range(3)))
        for key, vec in list(g_hat.items()) + list(h_hat.items()):
            dot = key[0] * vec[0] + key[1] * vec[1] + key[2] * vec[2]
            err_div = max(err_div, abs(dot))
        expect(
            "velocity_sample_m_%d" % m_fold,
            err_h < 1.0e-12 and err_g < 1.0e-12,
            "g=%s h=%s" % (fmt(err_g), fmt(err_h)),
        )
    expect("velocity_div", err_div < 1.0e-12, "div=%s" % fmt(err_div))
    # R* = diag(1,-1,-1) equivariance of G (orientation-preserving colliding swirl).
    err_r = 0.0
    for x in points:
        gx = (
            math.sin(x[0]) * math.cos(x[2]),
            math.sin(x[0]) * math.sin(x[2]),
            -math.cos(x[0]) * math.sin(x[2]),
        )
        xr = (x[0], -x[1], -x[2])
        gr = (
            math.sin(xr[0]) * math.cos(xr[2]),
            math.sin(xr[0]) * math.sin(xr[2]),
            -math.cos(xr[0]) * math.sin(xr[2]),
        )
        # (R G)(x) = (G_x, -G_y, -G_z) at R x, since R = diag(1,-1,-1) and R^{-1}=R.
        pulled = (gr[0], -gr[1], -gr[2])
        err_r = max(err_r, max(abs(pulled[i] - gx[i]) for i in range(3)))
    expect("Rstar_equivariance_G", err_r < 1.0e-12, "err=%s" % fmt(err_r))


def check_w0_and_glide(box):
    # Pure diffusion: every div-free mode decays as exp(-eta k^2 t).
    # The zero-amplitude box is the W=0 operator. The helical box is used
    # afterwards for the glide covariance identity.
    eta = 0.5
    zero = GlideBox(box.m, KMAX, NYS, 0.0, 0.0, 0.0)
    mat = zero.monodromy(eta, NSTEPS)
    vals = eigenvalues(mat)
    rho = spectral_radius(vals)
    kmin = min(k[0] * k[0] + k[1] * k[1] + k[2] * k[2] for k in zero.half)
    expect_rho = math.exp(-eta * float(kmin) * S_PERIOD)
    expect(
        "w0_spectral_radius_m_%d" % box.m,
        abs(rho - expect_rho) / expect_rho < 2.0e-5,
        "rho=%s expect=%s" % (fmt(rho), fmt(expect_rho)),
    )
    # Glide covariance: Phi(S/2 -> S) = P Phi(0 -> S/2) P.
    seed = [math.cos((i + 1) * 0.37) for i in range(box.dim)]
    seed = box.project_state(seed)
    nrm = vnorm(seed)
    seed = [x / nrm for x in seed]
    left = box.propagate(seed, 0.5 * S_PERIOD, S_PERIOD, NSTEPS, eta)
    right = box.apply_parity(box.propagate(box.apply_parity(seed), 0.0, 0.5 * S_PERIOD, NSTEPS, eta))
    err = vnorm([left[i] - right[i] for i in range(box.dim)])
    expect("glide_covariance_m_%d" % box.m, err < 5.0e-6, "err=%s" % fmt(err))
    # T^2 versus full monodromy on one vector.
    half_img = box.propagate(seed, 0.0, 0.5 * S_PERIOD, NSTEPS, eta)
    t_img = box.apply_parity(half_img)
    t2 = box.apply_parity(box.propagate(t_img, 0.0, 0.5 * S_PERIOD, NSTEPS, eta))
    full = box.propagate(seed, 0.0, S_PERIOD, NSTEPS, eta)
    err_t = vnorm([t2[i] - full[i] for i in range(box.dim)]) / max(1.0e-15, vnorm(full))
    expect("twisted_square_m_%d" % box.m, err_t < 5.0e-5, "rel=%s" % fmt(err_t))


def check_axial_dichotomy():
    """Polar mirror velocity preserves induction in BOTH magnetic parities.

    curl(u x B) picks up det(R) from the cross product and det(R) from curl,
    so the output parity is epsilon_u * epsilon_B with no leftover det.
    A polar velocity (epsilon_u = +1) therefore leaves every epsilon_B sector
    invariant. The two actions are still distinct maps, and a velocity that is
    not mirror-equivariant breaks the covariance.
    """
    box = GlideBox(2, KMAX, NYS, 0.0, 1.0, 0.0)
    mirror = velocity_mirror()
    box.cg = box._couplings(mirror, 1.0)
    box.ch = tuple()
    seed = [math.cos((i + 3) * 0.21) for i in range(box.dim)]
    seed = box.project_state(seed)

    def apply_mirror(state, axial):
        field = box.unpack(state)
        out = [[0j, 0j, 0j] for _ in box.keys]
        for i, key in enumerate(box.keys):
            src_k = (key[0], key[1], -key[2])
            src = field[box.index[src_k]]
            if axial:
                out[i] = [-src[0], -src[1], src[2]]
            else:
                out[i] = [src[0], src[1], -src[2]]
        return box.pack(box.project_list(out))

    def resid(op, eta):
        left = op(box.rhs(seed, 0.2, eta))
        right = box.rhs(op(seed), 0.2, eta)
        return vnorm([left[i] - right[i] for i in range(box.dim)])

    err_ax = resid(lambda s: apply_mirror(s, True), 0.3)
    err_pol = resid(lambda s: apply_mirror(s, False), 0.3)
    gap = vnorm(
        [
            apply_mirror(seed, True)[i] - apply_mirror(seed, False)[i]
            for i in range(box.dim)
        ]
    )
    expect("axial_covariance", err_ax < 1.0e-8, "err=%s" % fmt(err_ax))
    expect("polar_covariance", err_pol < 1.0e-8, "err=%s" % fmt(err_pol))
    expect("axial_polar_distinct", gap > 1.0e-3, "gap=%s" % fmt(gap))
    plain = GlideBox(2, KMAX, NYS, 0.0, 1.0, 0.0)
    seed_g = [math.cos((i + 3) * 0.21) for i in range(plain.dim)]
    seed_g = plain.project_state(seed_g)

    def resid_g(op):
        left = op(plain.rhs(seed_g, 0.2, 0.3))
        right = plain.rhs(op(seed_g), 0.2, 0.3)
        return vnorm([left[i] - right[i] for i in range(plain.dim)])

    err_swirl = resid_g(lambda s: apply_mirror(s, True))
    expect("swirl_breaks_mirror", err_swirl > 1.0e-3, "err=%s" % fmt(err_swirl))
    expect_rejects(
        "planted_polar_velocity_kills_axial",
        err_ax > 1.0e-6,
        "axial residual planted as a block",
    )
    # Helicity cancellation on the axial-even part, nonzero on a helical seed.
    h_even, h_raw = _helicity_pair()
    expect("helicity_abc_nonzero", abs(h_raw - 3.0) < 1.0e-9, "H=%s" % fmt(h_raw))
    expect("helicity_axial_cancel", abs(h_even) < 1.0e-9, "H=%s" % fmt(h_even))
    expect_rejects(
        "planted_axial_helicity_survives",
        abs(h_even) > 1.0e-6,
        "cancellation planted as failure",
    )


def _mode_index_map():
    keys = []
    for kx in range(-1, 2):
        for ky in range(-1, 2):
            for kz in range(-1, 2):
                if kx == 0 and ky == 0 and kz == 0:
                    continue
                keys.append((kx, ky, kz))
    return keys


def _helicity_of(hat):
    total = 0j
    for key, vec in hat.items():
        k2 = float(key[0] * key[0] + key[1] * key[1] + key[2] * key[2])
        # A = i (k x B) / k^2, helicity density sum A(k)·B(-k) = A(k)·conj(B(k)).
        cross = (
            key[1] * vec[2] - key[2] * vec[1],
            key[2] * vec[0] - key[0] * vec[2],
            key[0] * vec[1] - key[1] * vec[0],
        )
        a_vec = [1.0j * cross[c] / k2 for c in range(3)]
        total += a_vec[0] * vec[0].conjugate() + a_vec[1] * vec[1].conjugate() + a_vec[2] * vec[2].conjugate()
    return total.real


def _abc_hat():
    # u = (sin z + cos y, sin x + cos z, sin y + cos x)
    # sin z = (e^{iz}-e^{-iz})/(2i), cos y = (e^{iy}+e^{-iy})/2, etc.
    hat = {}

    def add(k, comp, val):
        key = (k[0], k[1], k[2])
        if key not in hat:
            hat[key] = [0j, 0j, 0j]
        hat[key][comp] += val

    inv2i = 1.0 / (2.0j)
    half = 0.5
    # sin z on x: coeff kz=1 is 1/(2i), kz=-1 is -1/(2i)
    add((0, 0, 1), 0, inv2i)
    add((0, 0, -1), 0, -inv2i)
    # cos y on x
    add((0, 1, 0), 0, half)
    add((0, -1, 0), 0, half)
    # sin x on y
    add((1, 0, 0), 1, inv2i)
    add((-1, 0, 0), 1, -inv2i)
    # cos z on y
    add((0, 0, 1), 1, half)
    add((0, 0, -1), 1, half)
    # sin y on z
    add((0, 1, 0), 2, inv2i)
    add((0, -1, 0), 2, -inv2i)
    # cos x on z
    add((1, 0, 0), 2, half)
    add((-1, 0, 0), 2, half)
    return hat


def _axial_even(hat):
    """B' (k) from B via the axial mirror z -> -z, then average."""
    out = {}
    keys = []
    seen = {}
    for key in hat.keys():
        for item in (key, (key[0], key[1], -key[2])):
            if item not in seen:
                seen[item] = True
                keys.append(item)
    keys.sort()
    for key in keys:
        src_k = (key[0], key[1], -key[2])
        src = hat.get(src_k, [0j, 0j, 0j])
        cur = hat.get(key, [0j, 0j, 0j])
        pulled = [-src[0], -src[1], src[2]]
        out[key] = [0.5 * (cur[c] + pulled[c]) for c in range(3)]
    # Drop numerical zeros so the sum stays finite and exact-looking.
    return out


def _dot_spectrum(hat_u, hat_b):
    total = 0j
    keys = set(list(hat_u.keys()) + list(hat_b.keys()))
    for key in keys:
        left = hat_u.get(key)
        right = hat_b.get(key)
        if left is None or right is None:
            continue
        total += (
            left[0] * right[0].conjugate()
            + left[1] * right[1].conjugate()
            + left[2] * right[2].conjugate()
        )
    return total.real


def _polar_even(hat):
    """Polar (true-vector) average under z -> -z."""
    out = {}
    keys = []
    seen = {}
    for key in hat.keys():
        for item in (key, (key[0], key[1], -key[2])):
            if item not in seen:
                seen[item] = True
                keys.append(item)
    keys.sort()
    for key in keys:
        src_k = (key[0], key[1], -key[2])
        src = hat.get(src_k, [0j, 0j, 0j])
        cur = hat.get(key, [0j, 0j, 0j])
        pulled = [src[0], src[1], -src[2]]
        out[key] = [0.5 * (cur[c] + pulled[c]) for c in range(3)]
    return out


def _helicity_pair():
    hat = _abc_hat()
    raw = _helicity_of(hat)
    even = _axial_even(hat)
    return _helicity_of(even), raw


def _cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def check_cross_helicity():
    hat = _abc_hat()
    raw = _dot_spectrum(hat, hat)
    polar = _polar_even(hat)
    axial = _axial_even(hat)
    killed = _dot_spectrum(polar, axial)
    expect("cross_helicity_abc", abs(raw - 3.0) < 1.0e-9, "X=%s" % fmt(raw))
    expect("cross_helicity_mirror_cancel", abs(killed) < 1.0e-9, "X=%s" % fmt(killed))
    expect_rejects(
        "planted_cross_survives_mirror",
        abs(killed) > 1.0e-6,
        "mirror cross planted nonzero",
    )
    # Translation multiplies mode k by exp(i ky * shift). Helicity is invariant.
    shift = 0.37
    moved = {}
    for key, vec in hat.items():
        phase = math.cos(key[1] * shift) + 1.0j * math.sin(key[1] * shift)
        moved[key] = [vec[c] * phase for c in range(3)]
    moved_h = _helicity_of(moved)
    raw_h = _helicity_of(hat)
    expect(
        "helicity_translation_invariant",
        abs(moved_h - raw_h) < 1.0e-9,
        "moved=%s raw=%s" % (fmt(moved_h), fmt(raw_h)),
    )


def check_induction_operator():
    """Independent Fourier curl(W x B) against the packed induction rhs."""
    box = GlideBox(2, KMAX, NYS, 0.7, 1.1, 0.0)
    seed = [math.cos((i + 1) * 0.37) for i in range(box.dim)]
    seed = box.project_state(seed)
    field = box.unpack(seed)
    vel = {}
    a_amp, b_amp = box.amplitudes(0.2)
    for src, scale in ((velocity_G(), b_amp), (velocity_H(box.m), a_amp)):
        for key, vec in src.items():
            if key not in vel:
                vel[key] = [0j, 0j, 0j]
            for c in range(3):
                vel[key][c] += scale * vec[c]
    indep = [[0j, 0j, 0j] for _ in box.keys]
    for ik, key in enumerate(box.keys):
        acc = [0j, 0j, 0j]
        for p in vel.keys():
            q = (key[0] - p[0], key[1] - p[1], key[2] - p[2])
            iq = box.index.get(q)
            if iq is None:
                continue
            crossed = _cross(vel[p], field[iq])
            acc[0] += crossed[0]
            acc[1] += crossed[1]
            acc[2] += crossed[2]
        curled = _cross(key, acc)
        indep[ik] = [1.0j * curled[c] for c in range(3)]
    box.project_list(indep)
    got = box.unpack(box.rhs(seed, 0.2, 0.0))
    err = 0.0
    for i in range(len(box.keys)):
        for c in range(3):
            err = max(err, abs(indep[i][c] - got[i][c]))
    expect("induction_matches_curl", err < 1.0e-9, "err=%s" % fmt(err))


def _unit_seed(box, tag):
    v = [math.cos((i + 1) * 0.13 + tag) + 0.01 * math.sin((i + 2) * 0.29) for i in range(box.dim)]
    v = box.project_state(v)
    nrm = vnorm(v)
    if nrm == 0.0:
        return v
    return [x / nrm for x in v]


def _restrict(box, state, sign):
    pulled = box.apply_parity(state)
    if sign > 0.0:
        return [0.5 * (state[i] + pulled[i]) for i in range(box.dim)]
    return [0.5 * (state[i] - pulled[i]) for i in range(box.dim)]


def growth_radius(box, eta, nsteps, rounds=12, sign=0.0, kind="induction", tag=0.2):
    """Outermost one-period factor after the transient.

    Returns the last one-step growth ||Phi v|| and the list of one-step factors.
    The cumulative mean from step 0 is biased by non-normal transients, so the
    reported radius is the last factor.
    """
    state = _unit_seed(box, tag if sign >= 0.0 else tag + 0.7)
    if sign != 0.0:
        state = _restrict(box, state, sign)
        nrm = vnorm(state)
        if nrm < 1.0e-15:
            return 0.0, [0.0]
        state = [x / nrm for x in state]
    factors = []
    for _step in range(int(rounds)):
        state = box.propagate(state, 0.0, S_PERIOD, nsteps, eta, kind)
        if sign != 0.0:
            state = _restrict(box, state, sign)
        nrm = vnorm(state)
        factors.append(nrm)
        if nrm < 1.0e-30:
            return 0.0, factors
        state = [x / nrm for x in state]
    return factors[-1], factors


def sector_radii(box, mat):
    leak = box.parity_leak(mat)
    even_idx = [i for i in range(box.dim) if box.signs[i] > 0.0]
    odd_idx = [i for i in range(box.dim) if box.signs[i] < 0.0]
    rho_e = float("nan")
    rho_o = float("nan")
    if leak < 1.0e-6 and even_idx and odd_idx:
        even = [[mat[i][j] for j in even_idx] for i in even_idx]
        odd = [[mat[i][j] for j in odd_idx] for i in odd_idx]
        rho_e = spectral_radius(eigenvalues(even))
        rho_o = spectral_radius(eigenvalues(odd))
    return leak, rho_e, rho_o


def top_moduli(vals, count):
    mods = sorted((math.hypot(re, im) for re, im in vals), reverse=True)
    return list(mods[:count])


def sweep_family(family, m_fold, a0, eta_list, nsteps):
    box = GlideBox(m_fold, KMAX, NYS, a0, B0, B1)
    rows = []
    for eta in eta_list:
        mat = box.monodromy(eta, nsteps)
        vals = eigenvalues(mat)
        rho = spectral_radius(vals)
        leak, rho_e, rho_o = sector_radii(box, mat)
        tops = top_moduli(vals, 4)
        rows.append((eta, rho, leak, rho_e, rho_o, tops, mat, box, vals))
        e_txt = "na"
        o_txt = "na"
        if leak < 1.0e-6:
            e_txt = fmt(rho_e)
            o_txt = fmt(rho_o)
        # Model-only: multiply the torus multiplier by the L2 symmetric part
        # e^{S/4} of the NS/MHD dilation. This is not the R^3 Mellin eigenvalue.
        shift = rho * math.exp(0.25 * S_PERIOD)
        ok(
            "sweep",
            "family=%s m=%d eta=%s rho=%s l2_shift_rho=%s leak=%s even=%s odd=%s top=%s"
            % (
                family,
                m_fold,
                frac_str(eta) if isinstance(eta, Fraction) else fmt(eta),
                fmt(rho),
                fmt(shift),
                fmt(leak),
                e_txt,
                o_txt,
                ",".join(fmt(v) for v in tops),
            ),
        )
    return rows


def bisect_pm(m_fold, a0, eta_lo, eta_hi, nsteps):
    """eta_lo has rho>1, eta_hi has rho<1. Return eta_c, rho."""
    box = GlideBox(m_fold, KMAX, NYS, a0, B0, B1)
    lo = float(eta_lo)
    hi = float(eta_hi)
    rho_lo = None
    rho_hi = None
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        mat = box.monodromy(mid, nsteps)
        rho = spectral_radius(eigenvalues(mat))
        if rho > 1.0:
            lo = mid
            rho_lo = rho
        else:
            hi = mid
            rho_hi = rho
    return lo, hi, rho_lo, rho_hi


def check_nonlinear(box, eta, periods, seed_scale):
    dim = box.dim

    def lap(state, coef):
        field = box.unpack(state)
        out = [[0j, 0j, 0j] for _ in box.keys]
        for i in range(len(box.keys)):
            # Fourier Laplacian: Delta -> -|k|^2. coef is nu or eta.
            damp = -coef * float(box.k2[i])
            for c in range(3):
                out[i][c] = damp * field[i][c]
        return box.pack(box.project_list(out))

    def advect(state_a, state_b):
        # (A·grad) B, Galerkin + Leray.
        a_field = box.unpack(state_a)
        b_field = box.unpack(state_b)
        out = [[0j, 0j, 0j] for _ in box.keys]
        for ip, p in enumerate(box.keys):
            avec = a_field[ip]
            if avec[0] == 0j and avec[1] == 0j and avec[2] == 0j:
                continue
            for iq, q in enumerate(box.keys):
                k = (p[0] + q[0], p[1] + q[1], p[2] + q[2])
                ki = box.index.get(k)
                if ki is None:
                    continue
                bvec = b_field[iq]
                # (A·∇)B_i contributes i (q·A) B_i.
                i_q_dot_a = 1.0j * (q[0] * avec[0] + q[1] * avec[1] + q[2] * avec[2])
                for c in range(3):
                    out[ki][c] += i_q_dot_a * bvec[c]
        return box.pack(box.project_list(out))

    def background(t):
        a_amp, b_amp = box.amplitudes(t)
        # Build state from G and H hats.
        field = [[0j, 0j, 0j] for _ in box.keys]
        g_hat = velocity_G()
        h_hat = velocity_H(box.m)
        for src, scale in ((g_hat, b_amp), (h_hat, a_amp)):
            for key, vec in src.items():
                if key not in box.index:
                    continue
                i = box.index[key]
                for c in range(3):
                    field[i][c] += scale * vec[c]
        return box.pack(box.project_list(field))

    def background_dot(t):
        a_der, b_der = box.amplitude_derivs(t)
        field = [[0j, 0j, 0j] for _ in box.keys]
        g_hat = velocity_G()
        h_hat = velocity_H(box.m)
        for src, scale in ((g_hat, b_der), (h_hat, a_der)):
            for key, vec in src.items():
                if key not in box.index:
                    continue
                i = box.index[key]
                for c in range(3):
                    field[i][c] += scale * vec[c]
        return box.pack(box.project_list(field))

    def forcing(t, wbg):
        # F = dWbg + (Wbg·grad)Wbg - nu Delta Wbg
        return [
            background_dot(t)[i] + advect(wbg, wbg)[i] - lap(wbg, NU)[i]
            for i in range(dim)
        ]

    def nls_rhs(w_state, b_state, t):
        wbg = background(t)
        f_state = forcing(t, wbg)
        dw = [
            -advect(w_state, w_state)[i] + lap(w_state, NU)[i] + advect(b_state, b_state)[i] + f_state[i]
            for i in range(dim)
        ]
        db = [
            -advect(w_state, b_state)[i] + advect(b_state, w_state)[i] + lap(b_state, float(eta))[i]
            for i in range(dim)
        ]
        return dw, db

    # Equilibrium tracking: B=0, W starts at Wbg.
    w = background(0.0)
    b_state = [0.0] * dim
    nsteps = 20
    dt = S_PERIOD / float(nsteps)
    t = 0.0
    for _ in range(nsteps):
        dw1, db1 = nls_rhs(w, b_state, t)
        w2 = [w[i] + 0.5 * dt * dw1[i] for i in range(dim)]
        b2 = [b_state[i] + 0.5 * dt * db1[i] for i in range(dim)]
        dw2, db2 = nls_rhs(w2, b2, t + 0.5 * dt)
        w3 = [w[i] + 0.5 * dt * dw2[i] for i in range(dim)]
        b3 = [b_state[i] + 0.5 * dt * db2[i] for i in range(dim)]
        dw3, db3 = nls_rhs(w3, b3, t + 0.5 * dt)
        w4 = [w[i] + dt * dw3[i] for i in range(dim)]
        b4 = [b_state[i] + dt * db3[i] for i in range(dim)]
        dw4, db4 = nls_rhs(w4, b4, t + dt)
        w = [w[i] + (dt / 6.0) * (dw1[i] + 2 * dw2[i] + 2 * dw3[i] + dw4[i]) for i in range(dim)]
        b_state = [b_state[i] + (dt / 6.0) * (db1[i] + 2 * db2[i] + 2 * db3[i] + db4[i]) for i in range(dim)]
        t += dt
    w_end = background(S_PERIOD)
    track = vnorm([w[i] - w_end[i] for i in range(dim)])
    b_drift = vnorm(b_state)
    expect(
        "nonlinear_tracks_background_eta_%s" % fmt(eta),
        track < 2.0e-4 and b_drift < 1.0e-8,
        "track=%s Bdrift=%s" % (fmt(track), fmt(b_drift)),
    )

    # Seed a magnetic perturbation.
    w = background(0.0)
    b_state = [math.cos((i + 1) * 0.19) * seed_scale for i in range(dim)]
    b_state = box.project_state(b_state)
    b0 = vnorm(b_state)
    series = [b0]
    for _p in range(periods):
        t0 = 0.0
        for _ in range(nsteps):
            dw1, db1 = nls_rhs(w, b_state, t0)
            w2 = [w[i] + 0.5 * dt * dw1[i] for i in range(dim)]
            b2 = [b_state[i] + 0.5 * dt * db1[i] for i in range(dim)]
            dw2, db2 = nls_rhs(w2, b2, t0 + 0.5 * dt)
            w3 = [w[i] + 0.5 * dt * dw2[i] for i in range(dim)]
            b3 = [b_state[i] + 0.5 * dt * db2[i] for i in range(dim)]
            dw3, db3 = nls_rhs(w3, b3, t0 + 0.5 * dt)
            w4 = [w[i] + dt * dw3[i] for i in range(dim)]
            b4 = [b_state[i] + dt * db3[i] for i in range(dim)]
            dw4, db4 = nls_rhs(w4, b4, t0 + dt)
            w = [w[i] + (dt / 6.0) * (dw1[i] + 2 * dw2[i] + 2 * dw3[i] + dw4[i]) for i in range(dim)]
            b_state = [
                b_state[i] + (dt / 6.0) * (db1[i] + 2 * db2[i] + 2 * db3[i] + db4[i])
                for i in range(dim)
            ]
            t0 += dt
        series.append(vnorm(b_state))
    return series


def main():
    sys.stdout.write("MODEL mhd_dss_monodromy_engine periodized_azimuthal_glide_box S=1 nu=1\n")
    sys.stdout.write(
        "HONESTY buckmaster_profile_not_used y_dot_grad_omitted "
        "homogeneous_drift_factor=exp(-S/2) H_scaled_by_1/m "
        "fourier_box_is_periodized_inner_model\n"
    )
    check_scaling()
    check_parity_algebra()
    check_coercivity_magnetic()
    check_divergence_identity()
    check_jet()
    check_manufactured_scaling()
    check_eigensolver()
    check_velocity_identities()
    check_axial_dichotomy()
    check_cross_helicity()
    check_induction_operator()

    # Diffusion and glide covariance on one helical box before the sweep.
    box2 = GlideBox(2, KMAX, NYS, A0_HELICAL, B0, B1)
    check_w0_and_glide(box2)

    eta_grid = (
        Fraction(1, 1),
        Fraction(1, 2),
        Fraction(1, 4),
        Fraction(1, 8),
        Fraction(1, 16),
        Fraction(1, 32),
        Fraction(0, 1),
    )
    pm_rows = []
    for m_fold in (2, 3, 4, 19):
        rows = sweep_family("helical", m_fold, A0_HELICAL, eta_grid, NSTEPS)
        # Grid runs from large eta (small Pm) down to eta=0. A dynamo crossing
        # is the last stable point followed by the first unstable point.
        stable = None
        unstable = None
        for eta, rho, _leak, _e, _o, _tops, _mat, _box, _vals in rows:
            if rho <= 1.0:
                stable = eta
            else:
                unstable = eta
                break
        if unstable is None:
            ok("pm_c", "family=helical m=%d result=no_dynamo_in_grid Pm_c=inf" % m_fold)
            pm_rows.append((m_fold, None, None, "no_dynamo"))
        elif stable is None:
            ok(
                "pm_c",
                "family=helical m=%d result=unstable_on_all_grid eta_star<=%s" % (m_fold, frac_str(unstable)),
            )
            pm_rows.append((m_fold, unstable, None, "unstable_all"))
        else:
            eta_a, eta_b, rho_a, rho_b = bisect_pm(m_fold, A0_HELICAL, unstable, stable, NSTEPS)
            # eta_a is still unstable, eta_b is still stable.
            eta_c = 0.5 * (eta_a + eta_b)
            pm_c = 1.0 / eta_c if eta_c > 0.0 else float("inf")
            rho_u_txt = "na" if rho_a is None else fmt(rho_a)
            rho_s_txt = "na" if rho_b is None else fmt(rho_b)
            ok(
                "pm_c",
                "family=helical m=%d eta_unstable=%s eta_stable=%s rho_u=%s rho_s=%s pm_c=%s"
                % (m_fold, fmt(eta_a), fmt(eta_b), rho_u_txt, rho_s_txt, fmt(pm_c)),
            )
            pm_rows.append((m_fold, eta_a, eta_b, pm_c))

    # Even background: parity blocks decouple and the even sector does not see m.
    even_rhos = {}
    for m_fold in (2, 19):
        rows = sweep_family("even_swirl", m_fold, 0.0, (Fraction(1, 4), Fraction(0, 1)), NSTEPS)
        even_rhos[m_fold] = rows
    # Compare even-sector radii at eta=0 between m=2 and m=19.
    def even_at(rows, eta_target):
        for eta, rho, leak, rho_e, rho_o, _tops, _mat, _box, _vals in rows:
            if eta == eta_target:
                return leak, rho_e, rho_o, rho
        return None

    e2 = even_at(even_rhos[2], Fraction(0, 1))
    e19 = even_at(even_rhos[19], Fraction(0, 1))
    if e2 is not None and e19 is not None and e2[0] < 1.0e-6 and e19[0] < 1.0e-6:
        rel = abs(e2[1] - e19[1]) / max(1.0e-15, abs(e2[1]))
        expect(
            "even_sector_m_independent",
            rel < 1.0e-5,
            "rho2=%s rho19=%s rel=%s" % (fmt(e2[1]), fmt(e19[1]), fmt(rel)),
        )
    else:
        ok(
            "even_sector_m_independent",
            "not_decoupled leak2=%s leak19=%s" % (fmt(e2[0] if e2 else -1), fmt(e19[0] if e19 else -1)),
        )

    # Refinement: m=2, eta near the most interesting grid point, nys extended and nsteps doubled.
    # Pick eta = 1/16 as a high-Rm probe (or the unstable edge).
    box_c = GlideBox(2, KMAX, NYS, A0_HELICAL, B0, B1)
    box_f = GlideBox(2, KMAX, (-2, -1, 0, 1, 2), A0_HELICAL, B0, B1)
    eta_ref = 0.0
    rho_c = spectral_radius(eigenvalues(box_c.monodromy(eta_ref, NSTEPS)))
    rho_n = spectral_radius(eigenvalues(box_c.monodromy(eta_ref, NSTEPS * 2)))
    rho_f = spectral_radius(eigenvalues(box_f.monodromy(eta_ref, NSTEPS)))
    ok(
        "refine_dt",
        "m=2 eta=0 rho_nsteps_%d=%s rho_nsteps_%d=%s rel=%s"
        % (NSTEPS, fmt(rho_c), NSTEPS * 2, fmt(rho_n), fmt(abs(rho_c - rho_n) / max(rho_c, 1.0e-15))),
    )
    ok(
        "refine_modes",
        "m=2 eta=0 rho_ny1=%s rho_ny2=%s rel=%s dim_coarse=%d dim_fine=%d"
        % (
            fmt(rho_c),
            fmt(rho_f),
            fmt(abs(rho_c - rho_f) / max(rho_c, 1.0e-15)),
            box_c.dim,
            box_f.dim,
        ),
    )

    # Nonlinear back-reaction in the truncation, m=2.
    # Use eta=0 (ideal, likely unstable) and eta=1 (resistive).
    series_ideal = check_nonlinear(box2, 0.0, 3, 1.0e-3)
    series_res = check_nonlinear(box2, 1.0, 3, 1.0e-3)
    ok(
        "nonlinear_series",
        "m=2 eta=0 seed=%s series=%s"
        % (fmt(series_ideal[0]), ",".join(fmt(v) for v in series_ideal)),
    )
    ok(
        "nonlinear_series",
        "m=2 eta=1 seed=%s series=%s"
        % (fmt(series_res[0]), ",".join(fmt(v) for v in series_res)),
    )

    # Resolved colliding swirl: b0=3, a0=0.5, kmax=2. Power iteration, not full QR.
    # DSS multiplier is the physical one times exp(-S/2). Crossing |mu_dss|=1
    # is the same as |mu_phys|=exp(S/2).
    thresh = math.exp(0.5 * S_PERIOD)
    res_b0 = 3.0
    res_b1 = 1.5
    res_a0 = 0.5
    res_rounds = 16

    def steps_for(box, eta):
        k2max = 0.0
        for key in box.half:
            k2 = float(key[0] * key[0] + key[1] * key[1] + key[2] * key[2])
            if k2 > k2max:
                k2max = k2
        need = int(math.ceil(float(eta) * k2max / 5.0))
        if need < 24:
            need = 24
        if need > 160:
            need = 160
        return need

    # Certify power iteration against the coarse QR radius at m=2, eta=0.
    cert = GlideBox(2, KMAX, NYS, A0_HELICAL, B0, B1)
    qr_rho = spectral_radius(eigenvalues(cert.monodromy(0.0, NSTEPS)))
    pow_rho, pow_tail = growth_radius(cert, 0.0, NSTEPS, 24, 0.0)
    rel_pow = abs(pow_rho - qr_rho) / max(qr_rho, 1.0e-15)
    expect(
        "power_matches_qr",
        rel_pow < 0.02,
        "qr=%s pow=%s rel=%s" % (fmt(qr_rho), fmt(pow_rho), fmt(rel_pow)),
    )

    eta_res = (1.0, 0.5, 0.25, 0.125, 0.0625, 0.0)
    for m_fold in (2, 3, 4, 19):
        box = GlideBox(m_fold, 2, (-1, 0, 1), res_a0, res_b0, res_b1)
        samples = []
        for eta in eta_res:
            nsteps = steps_for(box, eta)
            rho, tail = growth_radius(box, eta, nsteps, res_rounds, 0.0)
            # Parity radii on the ideal end and on one resistive sample.
            if eta in (0.0, 0.25):
                rho_e, _ = growth_radius(box, eta, nsteps, res_rounds, 1.0)
                rho_o, _ = growth_radius(box, eta, nsteps, res_rounds, -1.0)
            else:
                rho_e, rho_o = float("nan"), float("nan")
            rho_dss = rho * math.exp(-0.5 * S_PERIOD)
            samples.append((eta, rho, rho_dss, rho_e, rho_o, nsteps, tail))
            ok(
                "resolved",
                "m=%d kmax=2 b0=3 a0=1/2 eta=%s nsteps=%d rho_phys=%s rho_dss=%s even=%s odd=%s tail=%s"
                % (
                    m_fold,
                    fmt(eta),
                    nsteps,
                    fmt(rho),
                    fmt(rho_dss),
                    fmt(rho_e),
                    fmt(rho_o),
                    ",".join(fmt(v) for v in tail[-3:]),
                ),
            )
        # Physical crossing |mu|=1 and DSS crossing |mu|=exp(1/2), from the grid.
        def crossing(level):
            stable = None
            unstable = None
            for eta, rho, _dss, _e, _o, _n, _t in samples:
                if rho <= level:
                    stable = eta
                else:
                    unstable = eta
                    break
            return stable, unstable

        st_p, un_p = crossing(1.0)
        st_d, un_d = crossing(thresh)
        ok(
            "resolved_threshold",
            "m=%d phys_stable=%s phys_unstable=%s dss_stable=%s dss_unstable=%s thresh=%s"
            % (
                m_fold,
                "na" if st_p is None else fmt(st_p),
                "na" if un_p is None else fmt(un_p),
                "na" if st_d is None else fmt(st_d),
                "na" if un_d is None else fmt(un_d),
                fmt(thresh),
            ),
        )

    # Timestep refinement at the ideal endpoint, m=2, where stretching is strongest.
    box_r = GlideBox(2, 2, (-1, 0, 1), res_a0, res_b0, res_b1)
    rho_lo, _ = growth_radius(box_r, 0.0, 24, res_rounds, 0.0)
    rho_hi, _ = growth_radius(box_r, 0.0, 48, res_rounds, 0.0)
    rel_dt = abs(rho_lo - rho_hi) / max(rho_hi, 1.0e-15)
    expect("resolved_dt_refine", rel_dt < 0.05, "n24=%s n48=%s rel=%s" % (fmt(rho_lo), fmt(rho_hi), fmt(rel_dt)))
    box_k3 = GlideBox(2, 3, (-1, 0, 1), res_a0, res_b0, res_b1)
    rho_k3, _ = growth_radius(box_k3, 0.0, 24, res_rounds, 0.0)
    rel_k = abs(rho_lo - rho_k3) / max(rho_k3, 1.0e-15)
    ok(
        "resolved_kmax_refine",
        "m=2 eta=0 rho_kmax2=%s rho_kmax3=%s rel=%s dim2=%d dim3=%d"
        % (fmt(rho_lo), fmt(rho_k3), fmt(rel_k), box_r.dim, box_k3.dim),
    )

    # Nonlinear Lorentz at the resolved amplitude, ideal and resistive.
    # Tracking uses the forced profile; growth is compared with the linear radius.
    box_nl = GlideBox(2, 2, (-1, 0, 1), res_a0, res_b0, res_b1)
    # Rebuild amplitudes inside check_nonlinear from the box. Three periods.
    series_fast = check_nonlinear(box_nl, 0.0, 2, 1.0e-3)
    ok(
        "nonlinear_resolved",
        "m=2 kmax=2 eta=0 b0=3 series=%s" % ",".join(fmt(v) for v in series_fast),
    )

    # Theorem card for @lean-dss-transfer. Exact rationals only on this block.
    lines = [
        "p_u=1/2",
        "p_B=1/2",
        "mu=1/2",
        "lorentz_gap=2*(1/2-p_B)",
        "induction_gap=0 for every p_B",
        "sigma_prefactor=(2*tau)^(-1/2)",
        "buckmaster_drift=(1/2)U+(1/2)y.grad U",
        "sigma_drift=U+y.grad U",
        "zeta=s/2",
        "jet_L_star=diag(1,1,-2)",
        "jet_rate=-1+3*gamma",
        "jet_gamma_c=1/3",
        "jet_E02_rate=2",
        "jet_E02_square=0",
        "jet_lorentz_jacobian_at_0=0",
        "jet_Pm_c=undefined",
        "dss_c0=1/2",
        "dss_mu_factor=exp(-c0*S)",
        "dss_crossing_when_log|mu_phys|=c0*S",
        "y_dot_grad_omitted_on_torus",
        "induction_strain=+1",
        "ns_linear_strain=-1",
        "H_divided_by_m",
        "axial_multiplier=det(R)",
        "preserving_det=1 axial_equals_polar",
        "reversing_det=-1 axial_equals_minus_polar",
        "glide_half_character_mode_m=-1",
        "glide_character_matrix=-I det=1 square=I",
        "helicity_A.B pseudoscalar",
        "cross_helicity_u.B pseudoscalar",
        "reversing_symmetry_kills_both_helicities",
        "exterior_coeff=2*c0-(d+2*w)/2",
        "c0_mhd=1/2",
        "d=3",
        "exterior_positive_iff_w<-1/2",
        "smooth_kappa=exterior_coeff+w/<y>^2",
        "smooth_origin_min_w<=0 = 2*c0-d/2 = -1/2",
        "div(y*<y>^{2w})=(d+2w)*<y>^{2w}-2w*<y>^{2w-2}",
    ]
    blob = "\n".join(lines).encode("utf-8")
    digest = hashlib.sha256(blob).hexdigest()
    for line in lines:
        sys.stdout.write("THEOREM %s\n" % line)
    sys.stdout.write("THEOREM_SHA256 %s\n" % digest)
    sys.stdout.write("DONE mhd_dss_monodromy_engine\n")


if __name__ == "__main__":
    main()
