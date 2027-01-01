#!/usr/bin/env python3
"""Independent rerun of the open Q-IV claims.

Does not import peer labs. Stdlib exact arithmetic where the claim is
rational; numpy only as a BLAS for the rotary burst matrix, and only if
it imports. The burst geometry, YaRN ramp, and charts are re-derived here.
"""

from __future__ import annotations

import importlib.util
import math
import random
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------------------
# Exact cross-ratio, Schwarzian, Taylor remainder
# ---------------------------------------------------------------------------

def cross_ratio(z):
    z1, z2, z3, z4 = z
    return ((z3 - z1) / (z3 - z2)) / ((z4 - z1) / (z4 - z2))


def taylor_sqrt_pullback(k_max: int):
    """f(u)=u*sqrt(2-u^2)=sqrt(2)*sum_k C(1/2,k)*(-1/2)^k * u^{2k+1}."""
    coefs = []
    cbin = Fraction(1)
    for k in range(k_max + 1):
        if k:
            cbin *= Fraction(1, 2) - (k - 1)
            cbin /= k
        coefs.append(cbin * Fraction((-1) ** k, 2 ** k))
    return coefs  # multiply by sqrt(2) outside; power is 2k+1


def first_omitted(deg: int, u_max: Fraction):
    """|leading omitted odd term| at u_max. deg is the polynomial degree kept."""
    # kept powers 1,3,...,deg (deg odd). Next k = (deg+2-1)/2 = (deg+1)/2
    k = (deg + 1) // 2
    coefs = taylor_sqrt_pullback(k)
    # coef of u^{2k+1} is sqrt(2)*coefs[k]
    power = u_max ** (2 * k + 1)
    # return rational * sqrt(2), as a float via high split
    rat = abs(coefs[k]) * power
    return rat, float(rat) * math.sqrt(2.0)


def grid_taylor_err(deg: int, u_max: float, n: int = 4001) -> float:
    coefs = taylor_sqrt_pullback((deg + 1) // 2 + 4)
    worst = 0.0
    for i in range(n):
        u = u_max * i / (n - 1)
        exact = u * math.sqrt(2.0 - u * u)
        acc = 0.0
        up = u
        for k in range((deg + 1) // 2):
            acc += float(coefs[k]) * math.sqrt(2.0) * up
            up *= u * u
        worst = max(worst, abs(exact - acc))
    return worst


def chebyshev_minmax_proxy(f, a, b, deg: int, n_test: int = 4001) -> float:
    """Truncated Chebyshev interpolant on [a,b], degree <= deg. Linf on a grid."""
    N = deg
    zs = [math.cos(math.pi * j / N) for j in range(N + 1)]
    ys = []
    for z in zs:
        x = 0.5 * (a + b) + 0.5 * (b - a) * z
        ys.append(f(x))
    c = dct_cheb(ys)
    worst = 0.0
    for i in range(n_test):
        x = a + (b - a) * i / (n_test - 1)
        z = (2.0 * x - a - b) / (b - a)
        pred = clenshaw(c, z)
        worst = max(worst, abs(pred - f(x)))
    return worst


def dct_cheb(y):
    N = len(y) - 1
    c = [0.0] * (N + 1)
    for k in range(N + 1):
        s = 0.0
        for j in range(N + 1):
            w = 0.5 if (j == 0 or j == N) else 1.0
            s += w * y[j] * math.cos(math.pi * j * k / N)
        ck = s / N
        if k == 0 or k == N:
            ck *= 0.5
        # store so clenshaw uses standard a0, aN already halved: multiply back
        # The sum above / N with endpoint weights 1/2 equals
        #   c_k = (2/N) sum'' y cos / 2 for k=0,N and (2/N) sum'' for middle
        # numpy chebval wants the raw T coefficients where a0 includes the 1.
        # Reconstruction: f = c0 + sum_{k=1}^{N-1} c_k T_k + c_N T_N
        # with c_k = (2/N) sum'' y cos, and c0,cN further *1/2.
        # My ck = (1/N) sum'' = half of the (2/N) convention, then *1/2 again
        # on the ends would be wrong. Fix:
        c[k] = (2.0 * s / N)
    c[0] *= 0.5
    c[N] *= 0.5
    return c


def clenshaw(c, z):
    b1 = 0.0
    b2 = 0.0
    for a in reversed(c[1:]):
        b1, b2 = a + 2.0 * z * b1 - b2, b1
    return c[0] + z * b1 - b2


def enclosure_radius(h: float) -> float:
    return math.sqrt(2.0 * h - h * h) / 2.0


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    r = 1 << ((n.bit_length() + 1) // 2)
    while True:
        nxt = (r + n // r) // 2
        if nxt >= r:
            break
        r = nxt
    while r * r < n:
        r += 1
    while r > 0 and (r - 1) * (r - 1) >= n:
        r -= 1
    return r


def sqrt_upper(val: Fraction, bits: int = 80) -> Fraction:
    """sqrt(p/q) <= isqrt_ceil(p*q*2^{2bits}) / (q * 2^bits)."""
    root = isqrt_ceil(val.numerator * val.denominator << (2 * bits))
    return Fraction(root, val.denominator << bits)


def geom_remainder(delta: Fraction, order_k: int) -> Fraction:
    """Geometric majorant of the Taylor tail of u*sqrt(2-u^2) on [0, delta]."""
    k = order_k + 1
    stored = taylor_sqrt_pullback(k)[k]
    coeff = abs(stored) * (1 << k)
    t = delta * delta / 2
    geom = coeff * (t ** k) / (1 - t)
    return sqrt_upper(Fraction(2)) * delta * geom


# ---------------------------------------------------------------------------
# Charts on algebraic profiles
# ---------------------------------------------------------------------------

def linf_on_unit(f, N: int, n_test: int = 4001) -> float:
    """Chebyshev-Lobatto interpolant of f:[0,1]->R, degree N. Stable endpoints."""
    y = []
    for j in range(N + 1):
        z = math.cos(math.pi * j / N)
        t = 0.5 * (z + 1.0)
        y.append(f(t))
    c = dct_cheb(y)
    worst = 0.0
    for i in range(n_test):
        t = i / (n_test - 1)
        z = 2.0 * t - 1.0
        worst = max(worst, abs(clenshaw(c, z) - f(t)))
    return worst


def profiles():
    def ns_T(z):
        return math.cos(0.5 * math.pi * z)

    def ns_M(t):
        return (1.0 - t) / math.sqrt(1.0 - 2.0 * t + 2.0 * t * t)

    def clm_T(z):
        # -2 r/(1+r^2) with r=tan(pi z/2) = -sin(pi z)
        return -math.sin(math.pi * z)

    def clm_M(t):
        # r=t/(1-t), -2r/(1+r^2) = -2 t (1-t) / (t^2 + (1-t)^2)
        den = t * t + (1.0 - t) * (1.0 - t)
        return -2.0 * t * (1.0 - t) / den

    def q_T(z):
        return math.sqrt(max(0.0, math.cos(0.5 * math.pi * z)))

    def q_M(t):
        den = 1.0 - 2.0 * t + 2.0 * t * t
        return math.sqrt(max(0.0, 1.0 - t)) / den ** 0.25

    def q_MT(v):
        den = 1.0 - 2.0 * v * v + 2.0 * v ** 4
        return v / den ** 0.25

    def q_TT(v):
        return math.sqrt(max(0.0, math.sin(0.5 * math.pi * v * v)))

    return {
        "ns_T": ns_T,
        "ns_M": ns_M,
        "clm_T": clm_T,
        "clm_M": clm_M,
        "quarter_T": q_T,
        "quarter_M": q_M,
        "quarter_MT": q_MT,
        "quarter_TT": q_TT,
    }


# ---------------------------------------------------------------------------
# Takebe cusp + spectral spot check + Burgers identities
# ---------------------------------------------------------------------------

def romberg_corner(vals):
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4 ** k * T[i][k - 1] - T[i - 1][k - 1]) / (4 ** k - 1))
    return T[-1][-1]


def trap(f, a, b, N):
    h = (b - a) / N
    s = 0.5 * (f(a) + f(b))
    for i in range(1, N):
        s += f(a + i * h)
    return s * h


def cusp_exact(a, b, xs, eps):
    def ant(x):
        z = x - xs
        s = math.sqrt(z * z + eps * eps)
        return 0.5 * z * s + 0.5 * eps * eps * math.log(z + s)
    return ant(b) - ant(a)


def takebe_cusp(xs, eps):
    a, b = -1.0, 1.0
    exact = cusp_exact(a, b, xs, eps)
    Ns = (4, 8, 16, 32, 64)

    def f_unif(x):
        d = x - xs
        return math.sqrt(d * d + eps * eps)

    u_err = abs(romberg_corner([trap(f_unif, a, b, N) for N in Ns]) - exact)
    alpha = math.asinh((a - xs) / eps)
    beta = math.asinh((b - xs) / eps)

    def f_ar(z):
        u = alpha + (beta - alpha) * z
        ch = math.cosh(u)
        return (eps * eps) * (beta - alpha) * ch * ch

    ar_err = abs(romberg_corner([trap(f_ar, 0.0, 1.0, N) for N in Ns]) - exact)
    # dynamic quadratic, equal panel counts
    SL = math.sqrt(xs - a)
    SR = math.sqrt(b - xs)

    def dyn(N):
        nL = max(2, N // 2)
        nR = N - nL

        def left(u):
            return math.sqrt(u ** 4 + eps * eps) * (2.0 * u)

        def right(u):
            return math.sqrt(u ** 4 + eps * eps) * (2.0 * u)

        return trap(left, 0.0, SL, nL) + trap(right, 0.0, SR, nR)

    dq_err = abs(romberg_corner([dyn(N) for N in Ns]) - exact)
    return {
        "exact": exact,
        "uniform": u_err,
        "arcsinh_takebe": ar_err,
        "dynamic_quad": dq_err,
        "beta_minus_alpha": beta - alpha,
    }


def lobatto(N):
    return [math.cos(math.pi * j / N) for j in range(N + 1)]


def dx_min(xs):
    xs = sorted(xs)
    gaps = [xs[i + 1] - xs[i] for i in range(len(xs) - 1) if xs[i + 1] > xs[i]]
    return min(gaps)


def spectral_cusp(eps, xs=0.25, N=64, n_test=2001):
    a, b = -1.0, 1.0

    def f(x):
        if eps == 0.0:
            return math.sqrt(abs(x - xs))
        d = x - xs
        return math.sqrt(d * d + eps * eps)

    def f_aff(z):
        return f(0.5 * (a + b) + 0.5 * (b - a) * z)

    e_u = interp_linf(f_aff, N, n_test)
    zN = lobatto(N)
    dx_u = dx_min([0.5 * (a + b) + 0.5 * (b - a) * z for z in zN])

    n_per = N // 2
    left_span = xs - a
    right_span = b - xs

    def left_x(z):
        s = math.sqrt(left_span) * (z + 1.0) * 0.5
        return xs - s * s

    def right_x(z):
        s = math.sqrt(right_span) * (z + 1.0) * 0.5
        return xs + s * s

    e_q = max(interp_linf(lambda z: f(left_x(z)), n_per, n_test),
              interp_linf(lambda z: f(right_x(z)), n_per, n_test))
    dx_q = min(
        dx_min([left_x(z) for z in lobatto(n_per)]),
        dx_min([right_x(z) for z in lobatto(n_per)]),
    )
    if eps == 0.0:
        return {"eps": eps, "uniform": e_u, "quad": e_q, "dx_u": dx_u, "dx_q": dx_q}

    alpha = math.asinh((a - xs) / eps)
    beta = math.asinh((b - xs) / eps)

    def x_of(z):
        u = 0.5 * (alpha + beta) + 0.5 * (beta - alpha) * z
        return xs + eps * math.sinh(u)

    def xp_of(z):
        u = 0.5 * (alpha + beta) + 0.5 * (beta - alpha) * z
        return eps * math.cosh(u) * 0.5 * (beta - alpha)

    e_ar = interp_linf(lambda z: f(x_of(z)), N, n_test)
    xps = [abs(xp_of(z)) for z in zN]
    kappa = max(xps) / min(xps)
    return {
        "eps": eps,
        "uniform": e_u,
        "quad": e_q,
        "arcsinh": e_ar,
        "dx_u": dx_u,
        "dx_q": dx_q,
        "kappa": kappa,
        "penalty2": (dx_u / dx_q) ** 2,
        "diff_ratio": (e_u / e_q) / ((dx_u / dx_q) ** 2) if e_q > 0 else None,
    }


def interp_linf(f_of_z, N, n_test):
    y = [f_of_z(z) for z in lobatto(N)]
    c = dct_cheb(y)
    worst = 0.0
    for i in range(n_test):
        z = -1.0 + 2.0 * i / (n_test - 1)
        worst = max(worst, abs(clenshaw(c, z) - f_of_z(z)))
    return worst


def burgers_identities(t=0.999, n=20001):
    # u = -sin xi, x = xi - t sin xi, u_x = -cos(xi) / (1 - t cos xi)
    mx = 0.0
    for i in range(n):
        xi = -math.pi + 2.0 * math.pi * i / (n - 1)
        den = 1.0 - t * math.cos(xi)
        ux = -math.cos(xi) / den
        mx = max(mx, abs(ux))
    kappa = (1.0 + t) / (1.0 - t)
    return {
        "t": t,
        "max_abs_ux": mx,
        "one_over_1mt": 1.0 / (1.0 - t),
        "kappa_cond": kappa,
        "lagrangian_partial_t_u": 0.0,
    }


# ---------------------------------------------------------------------------
# Cayley SO(3,Q) one step
# ---------------------------------------------------------------------------

def cayley_matrix(u):
    x, y, z = u
    n2 = x * x + y * y + z * z
    den = 1 + n2
    # uu^T
    uu = (
        (x * x, x * y, x * z),
        (y * x, y * y, y * z),
        (z * x, z * y, z * z),
    )
    # [u]_x
    K = (
        (0, -z, y),
        (z, 0, -x),
        (-y, x, 0),
    )
    R = []
    for i in range(3):
        row = []
        for j in range(3):
            val = ((1 - n2) if i == j else 0) + 2 * uu[i][j] + 2 * K[i][j]
            row.append(val / den)
        R.append(tuple(row))
    return tuple(tuple(r) for r in R)


def mat_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def mat_T(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def det3(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def cayley_check():
    u = (Fraction(1, 5), Fraction(1, 7), Fraction(1, 11))
    R = cayley_matrix(u)
    I = mat_mul(mat_T(R), R)
    eye_err = max(abs(I[i][j] - (1 if i == j else 0)) for i in range(3) for j in range(3))
    # small step: angular parameter h/2 * omega with |omega|=1 along x, h=1/1000
    h = Fraction(1, 1000)
    w = (h / 2, Fraction(0), Fraction(0))
    Rw = cayley_matrix(w)
    # rotation angle from trace: 1+2cos
    tr = Rw[0][0] + Rw[1][1] + Rw[2][2]
    # exact cos(theta) = (tr-1)/2, theta ~ h
    return {
        "RtR_minus_I_maxabs": eye_err,
        "det": det3(R),
        "small_h": h,
        "small_trace": tr,
        "small_cos": (tr - 1) / 2,
        "den_bits_one_step": (1 + w[0] * w[0]).denominator.bit_length(),
    }


# ---------------------------------------------------------------------------
# Burst clocks
# ---------------------------------------------------------------------------

L0 = 512
BASE = 10000.0
DIM = 128
N_FREQ = DIM // 2
E_EQ = 0.55
BURST_NOISE = 0.05


def rope_omega():
    return [BASE ** (-(2.0 * j) / DIM) for j in range(N_FREQ)]


def ntk_omega(scale):
    base = BASE * scale ** (DIM / (DIM - 2.0))
    return [base ** (-(2.0 * j) / DIM) for j in range(N_FREQ)]


def yarn_omega(scale, orig=L0):
    if scale <= 1.0:
        return rope_omega()
    pos = [BASE ** ((2.0 * j) / DIM) for j in range(N_FREQ)]
    inv_ex = [1.0 / p for p in pos]
    inv_in = [1.0 / (scale * p) for p in pos]

    def find_dim(nrot):
        return (DIM * math.log(orig / (nrot * 2.0 * math.pi))) / (2.0 * math.log(BASE))

    low = max(math.floor(find_dim(32.0)), 0)
    high = min(math.ceil(find_dim(1.0)), DIM - 1)
    if low == high:
        high += 0.001
    out = []
    for j in range(N_FREQ):
        ramp = min(1.0, max(0.0, (j - low) / (high - low)))
        ext = 1.0 - ramp
        out.append(inv_in[j] * (1.0 - ext) + inv_ex[j] * ext)
    return out


def equant_theta_scalar(M, ecc, alpha, beta):
    """Planet on the unit circle. Equant (-q,0), observer (+p,0)."""
    p = alpha * ecc
    q = beta * ecc
    disc = 1.0 - (q * math.sin(M)) ** 2
    t = q * math.cos(M) + math.sqrt(max(disc, 0.0))
    y = t * math.sin(M)
    x = -q + t * math.cos(M) - p
    return math.atan2(y, x) % (2.0 * math.pi)


def g_loxo(ell, calib):
    s0 = calib / 4.0
    return calib * math.log1p(ell / s0) / math.log1p(calib / s0)


def g_mobius(ell, calib, ecc):
    lam = math.sqrt((1.0 + ecc) / (1.0 - ecc))
    return calib * math.atan(lam * ell / calib) / math.atan(lam)


def g_zoom(ell, calib, lam):
    return calib * math.atan(lam * ell / calib) / math.atan(lam)


def g_equant(ell, calib, ecc, alpha, beta, cache):
    key = (round(ell, 12), calib, ecc, alpha, beta)
    if key in cache:
        return cache[key]
    M = 2.0 * math.atan(ell / calib)
    th = equant_theta_scalar(M, ecc, alpha, beta)
    ref_key = ("ref", calib, ecc, alpha, beta)
    if ref_key not in cache:
        cache[ref_key] = equant_theta_scalar(0.5 * math.pi, ecc, alpha, beta)
    cache[key] = calib * th / cache[ref_key]
    return cache[key]


def burst_times():
    recent = [i * 0.04 for i in range(32)]
    older = [i * 6.0 for i in range(160)]
    gap = 40.0
    t_recent = [older[-1] + gap + r for r in recent]
    return older + t_recent


def g_of(kind, ell, calib, cache):
    if kind == "rope":
        return ell
    if kind == "loxo":
        return g_loxo(ell, calib)
    if kind == "mobius":
        return g_mobius(ell, calib, E_EQ)
    if kind == "zoom8":
        return g_zoom(ell, calib, 8.0)
    if kind == "zoom20":
        return g_zoom(ell, calib, 20.0)
    if kind == "equant":
        return g_equant(ell, calib, E_EQ, 1.25, 0.75, cache)
    if kind == "eq_bisect":
        return g_equant(ell, calib, E_EQ, 1.0, 1.0, cache)
    raise KeyError(kind)


def burst_once(times, omegas, kinds, noise, cache):
    """noise: list of lists (n, nfreq) or None. Returns top1 recent and older margin."""
    t_q = times[-1]
    lags = [t_q - t for t in times]
    n = len(times)
    recent = list(range(n - 32, n))
    older = list(range(160))
    out = {}
    # precompute g per kind
    gs = {}
    for kind, calib in kinds:
        gs[kind] = [g_of(kind[0] if False else kind, lag, calib, cache) for lag in lags]
    # The kinds tuple is (name, omega, kind, calib). Handle outside.
    return gs, recent, older


def run_burst_numpy(np, seeds):
    times = burst_times()
    t_q = times[-1]
    lags = np.array([t_q - t for t in times])
    n = len(times)
    recent_slice = slice(n - 32, n)
    older_idx = np.arange(160)
    cache = {}
    specs = []
    # name, omega, kind, calib
    specs.append(("rope", np.array(rope_omega()), "rope", float(L0)))
    specs.append(("ntk_s4", np.array(ntk_omega(4.0)), "rope", float(L0)))
    specs.append(("yarn_s4", np.array(yarn_omega(4.0)), "rope", float(L0)))
    for kind in ("loxo", "mobius", "equant", "eq_bisect", "zoom8", "zoom20"):
        specs.append((kind, np.array(rope_omega()), kind, float(L0)))

    # stretch of the first recent gap
    stretch = {}
    for name, om, kind, calib in specs:
        g004 = g_of(kind, 0.04, calib, cache)
        g0 = g_of(kind, 0.0, calib, cache)
        stretch[name] = (g004 - g0) / 0.04

    phases = {}
    for name, om, kind, calib in specs:
        g = np.array([g_of(kind, float(ell), calib, cache) for ell in lags])
        phases[name] = g[:, None] * om[None, :]

    acc = {name: [] for name, *_ in specs}
    margins_clean = {}
    # noiseless once
    for name, ph in phases.items():
        clean = np.exp(1j * ph)
        sim = np.real(clean @ clean.conj().T) / N_FREQ
        diag = np.diag(sim).copy()
        sim_m = sim.copy()
        np.fill_diagonal(sim_m, -np.inf)
        best = sim_m.max(axis=1)
        nn = np.argmax(sim, axis=1)
        idx = np.arange(n)
        recent = np.arange(n) >= (n - 32)
        older = np.arange(n) < 160
        margins_clean[name] = {
            "recent_top1": float(np.mean(nn[recent] == idx[recent])),
            "recent_margin": float(np.mean((diag - best)[recent])),
            "older_top1": float(np.mean(nn[older] == idx[older])),
            "older_margin": float(np.mean((diag - best)[older])),
        }

    for seed in seeds:
        rng = np.random.default_rng(seed)
        noise = rng.normal(0.0, BURST_NOISE, size=(n, N_FREQ))
        for name, ph in phases.items():
            clean = np.exp(1j * ph)
            query = np.exp(1j * (ph + noise))
            sim = np.real(query @ clean.conj().T) / N_FREQ
            nn = np.argmax(sim, axis=1)
            recent = np.arange(n) >= (n - 32)
            hit = float(np.mean(nn[recent] == np.arange(n)[recent]))
            acc[name].append(hit)
    summary = {}
    for name, hits in acc.items():
        mean = sum(hits) / len(hits)
        var = sum((h - mean) ** 2 for h in hits) / (len(hits) - 1)
        summary[name] = {"mean": mean, "std": math.sqrt(var), "hits_mean_count": mean * 32}
    return {"stretch_gprime": stretch, "noiseless": margins_clean, "noisy": summary, "n_seeds": len(seeds)}


def series_e3():
    spec = importlib.util.spec_from_file_location("v1eq", HERE / "v1_equant_series.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    eq = mod.observed_minus_M(Fraction(5, 4), Fraction(3, 4))
    kep = mod.kepler_equation_of_center()
    # residual nu - theta = kep - eq
    out = {}
    for n in (2, 3):
        terms = {}
        keys = set(kep[n]) | set(eq[n])
        for h in sorted(keys):
            kc, ks = kep[n].get(h, (Fraction(0), Fraction(0)))
            ec, es = eq[n].get(h, (Fraction(0), Fraction(0)))
            terms[h] = (kc - ec, ks - es)
        out[n] = {h: (str(c), str(s)) for h, (c, s) in terms.items() if c or s}
    # neon polynomial at alpha=5/4, e^5 sin M coefficient
    a = Fraction(5, 4)
    neon_e5_sinM = (
        Fraction(3, 2) - 5 * a + Fraction(33, 4) * a ** 2 - Fraction(21, 4) * a ** 3 + Fraction(35, 32) * a ** 4
    )
    got = eq[5].get(1, (Fraction(0), Fraction(0)))[1]
    return {
        "residual_nu_minus_theta": out,
        "equant_e5_sinM": str(got),
        "neon_poly_e5_sinM": str(neon_e5_sinM),
        "e5_match": got == neon_e5_sinM,
        "theta_minus_nu_e3_sin3": str(-Fraction(out[3][3][1])) if 3 in out[3] else None,
    }


def main():
    print("=== CR / SCHWARZIAN ===")
    us = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1))
    # Phi(0)=1 is a repeated image issue? CR uses ordered images of the four points.
    # 0 maps to 1, 1/4 to 15/16, 1/2 to 3/4, 1 to 0. All distinct.
    xs = tuple(1 - u * u for u in us)
    cr_u = cross_ratio(us)
    cr_x = cross_ratio(xs)
    print(f"CR(u)={cr_u} CR(Phi)={cr_x} defect={cr_x - cr_u}")
    # Schwarzian of 1-u^2: f'=-2u, f''=-2, f'''=0
    # S = -3/2 (f''/f')^2 = -3/(2 u^2)
    u = Fraction(1, 7)
    fp, fpp, fppp = -2 * u, Fraction(-2), Fraction(0)
    S = (fppp / fp) - Fraction(3, 2) * (fpp / fp) ** 2
    print(f"S[1-u^2] at 1/7 = {S} expected {-Fraction(3, 2) / (u * u)}")

    print("=== POLAR TAYLOR ===")
    h = 1e-4
    rad = enclosure_radius(h)
    print(f"interval radius h=1e-4: {rad:.6e}")
    for deg, umax in ((3, Fraction(1, 100)), (7, Fraction(1, 100)), (11, Fraction(1, 4))):
        rat, term = first_omitted(deg, umax)
        grid = grid_taylor_err(deg, float(umax))
        print(f"deg {deg} u_max={umax}: first_omitted={term:.6e} grid_max={grid:.6e} ratio_vs_radius={rad / term:.6e}")
    for label, delta, order in (("deg3", Fraction(1, 100), 1), ("deg7", Fraction(1, 100), 3), ("deg11_quarter", Fraction(1, 4), 5)):
        bound = geom_remainder(delta, order)
        print(f"geom {label} = {float(bound):.6e} exact={bound}")

    def sqrt_cell(x, h=h):
        return math.sqrt(max(0.0, 1.0 - x * x))

    for deg in (3, 7):
        err = chebyshev_minmax_proxy(sqrt_cell, 1.0 - h, 1.0, deg)
        print(f"same-degree Chebyshev of sqrt(1-x^2) on the x-cell, deg {deg}: {err:.6e}")

    print("=== CHARTS ===")
    prof = profiles()
    for N in (16, 32, 64):
        bits = []
        for name, fn in prof.items():
            if N == 32 and name not in ("quarter_T", "quarter_M", "quarter_MT", "quarter_TT"):
                continue
            err = linf_on_unit(fn, N)
            bits.append(f"{name}={err:.3e}")
        print(f"N={N} " + " ".join(bits))
    prof = profiles()
    for name in ("quarter_T", "quarter_M", "quarter_MT", "quarter_TT"):
        err = linf_on_unit(prof[name], 64, n_test=257)
        print(f"N=64 n_eval=257 {name}={err:.6e}")

    print("=== TAKEBE CUSP ===")
    for eps in (1e-1, 1e-2, 1e-6):
        row = takebe_cusp(0.6, eps)
        print(
            f"eps={eps:.0e} unif={row['uniform']:.3e} arTakebe={row['arcsinh_takebe']:.3e} "
            f"dynQ={row['dynamic_quad']:.3e} span={row['beta_minus_alpha']:.3f}"
        )

    print("=== SPECTRAL CUSP ===")
    for eps in (1e-1, 1e-3, 1e-6, 0.0):
        row = spectral_cusp(eps)
        print(row)

    print("=== BURGERS ===")
    print(burgers_identities(0.999))
    print(burgers_identities(0.9))

    print("=== CAYLEY ===")
    print(cayley_check())

    print("=== SERIES e3 ===")
    print(series_e3())

    print("=== DCT SELFTEST ===")
    # x^2 on [-1,1] via unit map: f(t)=(2t-1)^2 degree 2
    err = linf_on_unit(lambda t: (2 * t - 1) ** 2, 2)
    print(f"parabola interp err {err:.3e}")

    try:
        import numpy as np
    except ImportError:
        print("NUMPY_ABSENT")
        return

    print("=== BURST single seed 9162 ===")
    one = run_burst_numpy(np, [9155 + 7])
    print("stretch", {k: round(v, 6) for k, v in one["stretch_gprime"].items()})
    for name, row in one["noiseless"].items():
        ny = one["noisy"][name]["mean"]
        print(
            f"{name}: clean recent {row['recent_top1']:.4f} margin {row['recent_margin']:.6e} "
            f"older margin {row['older_margin']:.6e} | noisy recent {ny:.5f}"
        )

    print("=== BURST 40 seeds base 9155 ===")
    forty = run_burst_numpy(np, [9155 + i for i in range(40)])
    for name, row in forty["noisy"].items():
        print(f"{name}: mean={row['mean']:.6f} std={row['std']:.6f}")

    print("=== BURST 40 seeds base 0 ===")
    forty0 = run_burst_numpy(np, list(range(40)))
    for name, row in forty0["noisy"].items():
        print(f"{name}: mean={row['mean']:.6f} std={row['std']:.6f}")


if __name__ == "__main__":
    main()
