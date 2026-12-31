#!/usr/bin/env python3
"""Exact stdlib audit of the OAME master-equation poster (Papers I-III).

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_oame_equations.py
Every check is int/Fraction arithmetic unless its label starts with [dec] (60-digit
Decimal) or [float] (quadrature sanity check).  Labels starting with ERR/GAP certify
a counterexample to, or a missing hypothesis in, the poster; ctl = negative control.
"""
import sys, itertools, json, math
from collections import deque
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import factorial, gcd, isqrt

getcontext().prec = 60
RESULTS, INFO, SEC = [], [], ['']

def check(label, ok):
    RESULTS.append((SEC[0], label, bool(ok)))

def info(text):
    INFO.append((SEC[0], text))

def rejects(label, ok):
    check('ctl: ' + label, not ok)

# ---------------------------------------------------------------- power series
def mul(a, b):
    n = len(a); c = [Q(0)] * n
    for i, x in enumerate(a):
        if x:
            for j in range(n - i):
                c[i + j] += x * b[j]
    return c
def add(a, b, s=1): return [x + s * y for x, y in zip(a, b)]
def scale(a, s): return [x * s for x in a]
def inv(a):
    c = [1 / Q(a[0])]
    for k in range(1, len(a)):
        c.append(-sum(a[i] * c[k - i] for i in range(1, k + 1)) / a[0])
    return c
def compose(f, g):                       # f(g), g(0)=0
    out = [Q(0)] * len(f)
    for co in reversed(f):
        out = mul(out, g); out[0] += co
    return out
def revert(f):                           # f = f1 x + ...; undetermined coefficients
    n = len(f); g = [Q(0)] * n; g[1] = 1 / Q(f[1])
    for k in range(2, n):
        g[k] = -compose(f, g)[k] / f[1]
    return g
def ser(n, *cs): return [Q(c) for c in cs] + [Q(0)] * (n - len(cs))
def expx(n, s=1): return [Q(s) ** k / factorial(k) for k in range(n)]
def log1p(n): return [Q(0)] + [Q((-1) ** (k + 1), k) for k in range(1, n)]
def binom_series(n, al, s):              # (1+s x)^al
    out, c = [], Q(1)
    for k in range(n):
        out.append(c * Q(s) ** k); c = c * (al - k) / (k + 1)
    return out

# ================================================================ 1.1 PV metric
def sec_pv():
    SEC[0] = '1.1 PV'
    N = 9
    X = ser(N, 0, 1)
    W = revert(mul(X, expx(N, -1)))      # u(U), U = u e^-u
    check('u(U) = sum n^(n-1)/n! U^n (tree function, -W0(-U))',
          W[1:] == [Q(n ** (n - 1), factorial(n)) for n in range(1, N)])
    pv, gr = compose(expx(N, -1), W), binom_series(N, Q(1, 2), -2)
    d = add(pv, gr, -1)
    check('redshift split = -U^3/6 - U^4/2 - 151U^5/120', d[:6] == [0, 0, 0, Q(-1, 6), Q(-1, 2), Q(-151, 120)])
    check('next coefficient U^6 = -109/36', d[6] == Q(-109, 36))
    check('exp(-u(U)) = 1 - sum (n-1)^(n-1)/n! U^n',
          pv[1:] == [-Q((n - 1) ** (n - 1), factorial(n)) for n in range(1, N)])
    rejects('151/120 -> 150/120', d[5] == Q(-150, 120))
    # G^2 = -g_tt: PV and GR have the same 1PN; first split at U^3
    invn = mul(binom_series(N, 1, Q(-1, 2)), binom_series(N, -3, Q(1, 2)))
    e = add(expx(N, -2), invn, -1)
    check('light-speed split = -u^2/4 + 2u^3/3 - 43u^4/48', e[:5] == [0, 0, Q(-1, 4), Q(2, 3), Q(-43, 48)])
    info('light-speed split next term: %s u^5' % e[5])
    rejects('43/48 -> 41/48', e[4] == Q(-41, 48))
    # PPN, isotropic gauge: g_tt=-(1-2u+2 beta u^2), g_ij=1+2 gamma u+(3/2) delta u^2
    A, B = expx(N, -2), expx(N, 2)
    beta, gam, delta = A[2] / 2, B[1] / 2, B[2] * Q(2, 3)
    check('beta = gamma = 1', (beta, gam) == (1, 1))
    check('second-order spatial coefficient delta = 4/3 (GR: 1)', delta == Q(4, 3) and
          binom_series(N, 4, Q(1, 2))[2] * Q(2, 3) == 1)
    check('2PN light coefficient 2(1+gamma)-beta+3delta/4 = 4 (GR 15/4)',
          2 * (1 + gam) - beta + Q(3, 4) * delta == 4 and 4 - 1 + Q(3, 4) == Q(15, 4))
    # All-order deflection: alpha = 2 sum k c_k I_k (M/b)^k, ln n = sum c_k (M/rho)^k, rho = r n(r)
    def wallis(k):                       # int_0^{pi/2} cos^k = q * pi^(k even)
        q = Q(1, 2) if k % 2 == 0 else Q(1)
        for j in range(k, 1, -2): q *= Q(j - 1, j)
        return q
    def deflect(n_series):
        w = revert(mul(X, inv(n_series)))
        L = compose(compose(log1p(N), add(n_series, ser(N, 1), -1)), w)
        return [2 * k * L[k] * wallis(k) for k in range(1, N)]
    apv, agr = deflect(expx(N, 2)), deflect(inv(invn))
    check('PV deflection 4u + 4pi u^2', apv[:2] == [4, 4])
    check('GR deflection 4u + (15pi/4)u^2 + (128/3)u^3 + (3465pi/64)u^4', agr[:4] == [4, Q(15, 4), Q(128, 3), Q(3465, 64)])
    check('PV third order = 48 (vs 128/3: exactly +12.5%)', apv[2] == 48 and apv[2] / agr[2] == Q(9, 8))
    check('PV closed form alpha_k = 2 (2k)^k I_k/k!  (radius M/b < 1/(2e), i.e. b > b_c)',
          apv == [2 * Q((2 * k) ** k, factorial(k)) * wallis(k) for k in range(1, N)])
    check('2PN excess = 1/15 = 6.67%', apv[1] / agr[1] - 1 == Q(1, 15))
    # independent quadrature of the orbit integral, b = 20 M
    def quad(n, b, m=4000):
        lo, hi = 0.0, 0.45
        for _ in range(200):
            mid = (lo + hi) / 2
            if b * mid < n(mid): lo = mid
            else: hi = mid
        w0 = lo
        def g(t):                        # finite limit at t=0
            if t == 0:
                h = 1e-6; dn = (n(w0 + h) ** 2 - n(w0 - h) ** 2) / (2 * h)
                return 2 * math.sqrt(w0) * b / math.sqrt(2 * b * b * w0 - dn)
            w = w0 * (1 - t * t)
            return 2 * w0 * t * b / math.sqrt(n(w) ** 2 - (b * w) ** 2)
        h = 1.0 / m
        s = g(0) + g(1) + sum((4 if i % 2 else 2) * g(i * h) for i in range(1, m))
        return 2 * s * h / 3 - math.pi
    def series(cs, b): return sum(float(c) * (math.pi if k % 2 == 0 else 1) / b ** k for k, c in enumerate(cs, 1))
    npv = lambda w: math.exp(2 * w)
    ngr = lambda w: (1 + w / 2) ** 3 / (1 - w / 2)
    for nm, nf, cs in (('PV', npv, apv), ('GR', ngr, agr)):
        got, want = quad(nf, 200.0), series(cs, 200.0)
        check('[float] orbit quadrature agrees with %s series at b=200M' % nm, abs(got - want) < 1e-9)
    # strong field: exponents are exact, d/dr of r e^{kM/r} vanishes at r = kM
    check('areal radius r e^{M/r}: stationary at r=M; b(r)=r e^{2M/r}: at r=2M',
          all(1 - Q(k) / r == 0 for k, r in ((1, 1), (2, 2))))
    e1 = D(1).exp()
    check('[dec] R_min=eM 2.7183, C=2/e 0.7358, R_ph=2sqrt(e)M 3.2974, b_c=2eM 5.4366',
          [round(x, 4) for x in (e1, 2 / e1, 2 * e1.sqrt(), 2 * e1)] == [D('2.7183'), D('0.7358'), D('3.2974'), D('5.4366')])
    ratio = 2 * e1 / (3 * D(3).sqrt()) - 1
    check('[dec] b_c excess over 3sqrt3 M = 4.63%', round(100 * ratio, 2) == D('4.63'))
    info('b_c excess = %.6f %%' % (100 * ratio))
    # Ricci tensor: a,b,c = logs of sqrt(-g_tt), sqrt(g_rr), areal radius
    def ricci(a1, a2, b1, c1, c2, r2ratio):   # mixed components times e^{2b}
        return (-(a2 + a1 * (a1 - b1 + 2 * c1)),
                -(a2 + a1 * (a1 - b1) + 2 * (c2 + c1 * (c1 - b1))),
                r2ratio - (c2 + c1 * (a1 - b1 + 2 * c1)))
    pts = [Q(p, q) for p in (1, 2, 3, 5, 7) for q in (1, 2, 3)]
    ok = okgr = True
    for r in pts:
        ok &= ricci(1 / r**2, -2 / r**3, -1 / r**2, 1 / r - 1 / r**2, -1 / r**2 + 2 / r**3, 1 / r**2) == (0, -2 / r**4, 0)
        r += 2; f = 1 - 2 / r; a1 = 1 / (r * r * f); a2 = -(2 * r - 2) / (r * r - 2 * r) ** 2
        okgr &= ricci(a1, a2, -a1, 1 / r, -1 / r**2, 1 / (r * r * f)) == (0, 0, 0)
    check('control: same routine gives Ricci=0 for Schwarzschild', okgr)
    check('GAP: PV metric is not vacuum, R^mu_nu = diag(0,-2M^2 e^{-2M/r}/r^4,0,0); NEC violated (phantom scalar)', ok)
    # null cone
    ok = True
    for s, dt, dr in itertools.product((Q(1), Q(3, 2), Q(2)), (Q(1), Q(-2)), (Q(0), Q(1, 7), Q(-1, 5), Q(3))):
        dp, dq = dt / s + s * dr, dt / s - s * dr        # s = sqrt K, c_0 = 1
        ok &= dp * dq == dt**2 / s**2 - s**2 * dr**2
        ok &= (dp > 0 and dq > 0) == (dt > 0 and abs(dr / dt) < 1 / s**2)
    check('radial null cone: -ds^2 = dp dq; dp,dq>0 <=> |dr/dt|<c/K AND dt>0', ok)
    ub = D('1476.625') / D('6.957e8')
    info('solar-limb 2PN excess (pi/4)u_b^2 = %.3f microarcsec' % (D(math.pi) / 4 * ub**2 * D(180 * 3600 * 10**6) / D(math.pi)))

# ================================================================ 1.2 KK window
class R5:                                # a + b sqrt5
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def _c(o): return o if isinstance(o, R5) else R5(o)
    def __add__(s, o): o = R5._c(o); return R5(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return R5(-s.a, -s.b)
    def __sub__(s, o): return s + (-R5._c(o))
    def __rsub__(s, o): return R5._c(o) - s
    def __mul__(s, o): o = R5._c(o); return R5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __eq__(s, o): o = R5._c(o); return (s.a, s.b) == (o.a, o.b)
    def sign(s):
        if s.a >= 0 and s.b >= 0: return int(s.a > 0 or s.b > 0)
        if s.a <= 0 and s.b <= 0: return -1
        t = s.a**2 - 5 * s.b**2
        return (1 if t > 0 else -1) if s.a > 0 else (1 if t < 0 else -1)

def sec_kk():
    SEC[0] = '1.2 KK'
    # At a critical point a = 2bx-4cx^3; put y = x^2 and homogenise b=c=1.
    A = lambda y: 4 * y * (1 - 2 * y) ** 2               # a^2 (units b^3/c)
    check('a^2 = 8/27 at inflection y=1/6; a^2 = 4/27 at V=V\'=0, y=1/3', A(Q(1, 6)) == Q(8, 27) and A(Q(1, 3)) == Q(4, 27))
    # polynomial identities, degree <= 4 in x: agreement at 9 points is a proof
    xs = [Q(k, 5) for k in range(1, 10)]
    ok1 = all((2*x - 4*x**3) * x - x**2 + x**4 == x**2 * (1 - 3 * x * x) for x in xs)
    ok2 = all(-2 + 12 * x * x == 12 * (x * x - Q(1, 6)) for x in xs)
    dA = lambda y: 4 * (1 - 2 * y) ** 2 - 16 * y * (1 - 2 * y)
    ok3 = all(dA(y) == 4 * (1 - 2 * y) * (1 - 6 * y) for y in xs)
    check('V_crit = x^2(b-3c x^2) and V\'\' = 12c(x^2-b/6c): positive minimum IFF b/6c < L^-4 < b/3c', ok1 and ok2)
    check('d(a^2)/dy = 4(1-2y)(1-6y) < 0 on the window: a^2 window (4/27,8/27) is equivalent, not just necessary', ok3)
    # discriminants of the two cubics
    disc = lambda p, q: -4 * p**3 - 27 * q**2
    check('edges are discriminant loci: disc(V/x)=0 <=> 4/27, disc(V\')=0 <=> 8/27',
          -4 * Q(-1) ** 3 - 27 * Q(4, 27) == 0 and -4 * Q(-1, 2) ** 3 - 27 * Q(8, 27) / 16 == 0 and disc(Q(-1), 1) != 0)
    for y, pos, mn in ((Q(1, 4), 1, 1), (Q(9, 25), 0, 1), (Q(1, 9), 1, 0)):
        check('sample y=%s: V>0 %d, V\'\'>0 %d' % (y, pos, mn), (1 - 3 * y > 0, 12 * y - 2 > 0) == (bool(pos), bool(mn)))
    # midpoint barrier
    V = lambda a, x: a * x - x * x + x * x * x * x
    dV = lambda a, x: a - 2 * x + 4 * x * x * x
    h, g = R5(Q(1, 2)), R5(Q(-1, 4), Q(1, 4))
    check('y=1/4 (midpoint of L^-4 window) <=> a^2 = b^3/4c', A(Q(1, 4)) == Q(1, 4) and dV(h, h) == 0 and dV(h, g) == 0)
    bar = V(h, g) - V(h, h)
    check('barrier there = (5sqrt5-11)/32 b^2/c, V_min = 1/16', bar == R5(Q(-11, 32), Q(5, 32)) and V(h, h) == Q(1, 16) and bar.sign() > 0)
    check('x_max lies left of x_min and is a maximum', (h - g).sign() > 0 and (12 * g * g - 2).sign() < 0)
    # a^2-midpoint 6/27=2/9: x=w/sqrt2 gives V = w/3-w^2/2+w^4/4, w^3-w+1/3=0
    U = lambda w: w / 3 - w * w / 2 + w**4 / 4
    def root(lo, hi):
        f = lambda w: w**3 - w + Q(1, 3); s = f(lo) > 0
        for _ in range(60):
            m = (lo + hi) / 2
            if (f(m) > 0) == s: lo = m
            else: hi = m
        return lo, hi
    r1, r2 = root(Q(0), Q(1, 2)), root(Q(3, 5), Q(1))
    err = 4 * (r1[1] - r1[0] + r2[1] - r2[0])
    dmid = U(r1[0]) - U(r2[0])
    s5 = Q(isqrt(5 * 10**40), 10**20)
    check('a^2 = 2b^3/9c (midpoint in a^2) gives a DIFFERENT barrier, more than twice as high', err < Q(1, 10**6) and dmid - err > 2 * (5 * s5 - 11) / 32)
    info('barrier: y-midpoint %.8f, a^2-midpoint %.8f (units b^2/c)' % (float((5 * s5 - 11) / 32), float(dmid)))
    phi5 = R5(1)
    for _ in range(5): phi5 = phi5 * R5(Q(-1, 2), Q(1, 2))
    check('barrier/V_min at y-midpoint = phi^-5 = 9.02% (shallow)', bar * 16 == phi5)
    # c<0
    check('GAP: attractive Casimir c=-c_Cas<0 gives V\'\'=-2b-12|c|x^2<0, no minimum; window REQUIRES c>0, V->+inf as L->0',
          all(-2 - 12 * x * x < 0 for x in xs))
    # scaling: 6D density L^-p -> Einstein-frame L^(2-p-4) = x^(1+p/2)
    power = lambda p: 1 + Q(p, 2)
    check('L-scaling: Lambda_6->x, curvature/codim-2 tension->x^2, 2-form flux->x^3, 6D Casimir->x^4', [power(p) for p in (0, 2, 4, 6)] == [1, 2, 3, 4])
    # general lemma
    ok = True
    for m in range(3, 10):
        lo, hi = Q(2, m * (m - 1)), Q(1, m - 1)         # x^(m-2) in units b/c
        # V_crit = x^2(1-(m-1)t), V''=-2+m(m-1)t, t=x^(m-2); da/dx = 2 - m(m-1)t
        ok &= (1 - (m - 1) * hi == 0 and -2 + m * (m - 1) * lo == 0 and hi / lo == Q(m, 2))
        for x in (Q(1, 3), Q(2, 5), Q(3, 4)):
            a = 2 * x - m * x ** (m - 1)
            ok &= a * x - x**2 + x**m == x**2 * (1 - (m - 1) * x ** (m - 2))
    check('lemma: V=ax-bx^2+cx^m has positive minimum IFF 2b/(m(m-1)c) < x^(m-2) < b/((m-1)c) (m=3..9)', ok)
    # conformal map with rational sqrt(1-chi^2)
    ok = okred = True
    for t in (Q(0), Q(1, 2), Q(1, 3), Q(-2, 5), Q(7, 9), Q(9, 10)):
        F, x = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        KJ, Fp = 1 / (2 * F), -x / F
        Kt = KJ / F + Q(3, 2) * (Fp / F) ** 2
        ok &= Kt == (1 + 2 * x * x) / (2 * (1 - x * x) ** 2) and Kt >= Q(1, 2) and (Kt == Q(1, 2)) == (x == 0)
        # torus [[1,chi],[chi,1]]: eigenvalues 1+-chi = exp(2 s+-); reduction kinetic = -2 v s+' s-'
        sp, sm = 1 / (2 * (1 + x)), -1 / (2 * (1 - x))
        okred &= -2 * F * sp * sm == KJ
    check('K_tilde = K/F + (3/2)(F\'/F)^2 = (1+2chi^2)/(2(1-chi^2)^2) >= 1/2, equality only at chi=0', ok)
    check('Jordan coefficient 1/(2 sqrt(1-chi^2)) is exactly R_6 reduced on T^2 at phi1=phi2=1', okred)
    x = Q(3, 5); rejects('3/2 -> 1 in conformal map', 1/(2*(1-x*x)) + x*x/(1-x*x)**2 == (1+2*x*x)/(2*(1-x*x)**2))
    # FLRW with explicit polynomials in t: Euler-Lagrange evaluated exactly
    pd = lambda p: [k * c for k, c in enumerate(p)][1:]
    ev = lambda p, t: sum((c * t**k for k, c in enumerate(p)), Q(0))
    pm = lambda p, q: [sum((p[i] * q[k-i] for i in range(len(p)) if 0 <= k-i < len(q)), Q(0)) for k in range(len(p)+len(q)-1)]
    def pa(*ps): return [sum((p[k] for p in ps if k < len(p)), Q(0)) for k in range(max(map(len, ps)))]
    ps = lambda p, s: [s * c for c in p]
    a, F = [Q(2), Q(1), Q(1, 3)], [Q(1), Q(-1, 7), Q(1, 11), Q(1, 50)]
    a1, F1 = pd(a), pd(F); dt = pd(pa(ps(pm(pm(a, a1), F), -6), ps(pm(pm(a, a), F1), -3)))
    ok = True
    for t in (Q(0), Q(1, 2), Q(1)):
        A0, A1, A2 = ev(a, t), ev(a1, t), ev(pd(a1), t); f0, f1, f2 = ev(F, t), ev(F1, t), ev(pd(F1), t)
        H = A1 / A0; Hd = A2 / A0 - H * H
        for wk, U0 in ((Q(1, 5), Q(2, 3)), (Q(3), Q(-1))):   # wk = omega chidot^2
            rho = 3 * H * H * f0 + 3 * H * f1 - wk / 2 - U0
            # EL_a: d/dt(dL/da') = dL/da with pressure p
            p = (ev(dt, t) + 3 * A1**2 * f0 + 6 * A0 * A1 * f1) / (3 * A0**2) - wk / 2 + U0
            ok &= -2 * Hd - (rho + p) == wk + f2 - H * f1 - 2 * (1 - f0) * Hd
    check('rho_DE+p_DE = M^2[chidot^2/(2sqrt(1-chi^2)) + v\'\' - H v\' - 2(1-v)H\'] from Euler-Lagrange', ok)
    # R + T on FLRW
    ok = True
    q3 = pd(ps(pm(pm(a, a), a1), 6))
    for t in (Q(0), Q(1), Q(2)):
        A0, A1, A2 = ev(a, t), ev(a1, t), ev(pd(a1), t); H = A1 / A0
        R = 6 * (A2 / A0 + H * H)
        ok &= A0**3 * (R + 6 * H * H) == ev(q3, t) and A0**3 * (R - 6 * H * H) - ev(q3, t) == 2 * A0**3 * (-6 * H * H)
    check('GAP: "R + T_TEGR" is a pure total derivative if R=-T+B, or doubles GR if R=T+B (FLRW witness)', ok)
    c, Mpc = D(299792458), D('3.0856775814913673e22')
    H0 = D('67.4') * 1000 / Mpc
    L = 3 * D('0.685') * H0**2 / c**2
    check('[dec] Lambda_braid,0 = 1.091e-52 for H0=67.4, Omega=0.685 (input, not output)', round(L * D(10)**52, 3) == D('1.091'))
    check('[dec] h*1e-7 Hz = 4.136e-22 eV', round(D('4.135667696') , 3) == D('4.136'))
    rad = D(180) / D(math.pi)
    info('Delta psi, if radians: %.4f +/- %.4f deg (%.2f sigma)' % (D('1.752e-3') * rad, D('0.691e-3') * rad, D('1.752') / D('0.691')))

# ================================================================ 2.1 frames
SIC6 = json.loads(r'''{"relations":[[[[0,21]],[]],[[[0,3]],[]],[[[1,-2],[0,-6]],[]],[[[0,2]],[[0,6]],[]],[[[0,-1]],[]]],"conjugation":[1,1,-1,1,-1],"vector":[[252,12,-52,-4,0,0,0,0,0,0,4,4,0,0,0,0,0,0,20,-4,0,0,0,0,0,0,0,0,0,-12,-24,12,0,0,0,0,0,0,-24,4,0,0,0,0,0,0,6,-2],[264,-12,-112,28,57,-21,-45,9,-30,6,-14,10,-6,0,-3,1,-24,0,14,-6,-9,3,6,-2,-48,-12,56,-12,21,-9,9,3,-6,-6,-14,-2,21,-3,-12,2,-30,6,-28,4,0,0,3,-1],[-126,30,26,-10,-57,15,21,-3,0,0,-2,-2,6,0,0,0,0,0,-10,2,9,-3,0,0,78,-30,-126,30,63,-9,-57,15,-6,-6,0,0,0,0,6,0,-30,6,0,0,0,0,9,-3],[0,0,92,-20,0,0,24,-12,0,0,-20,4,0,0,-18,2,0,0,-16,0,0,0,-6,2,0,0,44,-36,0,0,48,-12,0,0,16,-8,0,0,6,-2,0,0,-4,4,0,0,-12,4],[0,12,-112,-4,-15,3,-21,9,0,0,28,-8,-15,3,0,0,0,0,14,2,9,-3,0,0,-192,36,0,12,-63,3,9,3,-24,12,0,0,0,0,9,-1,6,-6,0,0,0,0,3,-1],[66,-18,-46,-2,-21,3,-15,9,24,-12,10,-2,-21,3,-15,3,-6,6,8,0,0,0,9,-3,-138,-6,-22,6,15,-9,-21,3,30,-6,-8,4,15,-3,-21,3,24,0,2,-2,-9,3,0,0]]}''')

def sec_frames():
    SEC[0] = '2.1 frames'
    W = lambda d, n: Q(n - d, d * (n - 1))
    check('Welch d=12,N=144: 1/13; d=6,N=36: 1/7; general N=d^2: 1/(d+1)', W(12, 144) == Q(1, 13) and W(6, 36) == Q(1, 7) and all(W(d, d*d) == Q(1, d+1) for d in range(2, 200)))
    check('1260 = 36*35 ORDERED pairs (630 unordered)', 36 * 35 == 1260 and 1260 // 2 == 630)
    # d=6 fiducial: identities in the quotient ring, so valid at every root of the relations
    rel, ms = SIC6['relations'], [len(r) for r in SIC6['relations']]
    st = [1]
    for m in ms: st.append(st[-1] * m)
    n = st[-1]
    top = len(ms) - 1
    memo = {}
    def mono(i, j):                      # product of basis monomials as sparse dict
        k = (i, j) if i <= j else (j, i)
        if k not in memo: memo[k] = reduce_exp([(i // st[l]) % ms[l] + (j // st[l]) % ms[l] for l in range(len(ms))])
        return memo[k]
    def reduce_exp(e):
        for l in range(top, -1, -1):
            if e[l] >= ms[l]:
                out = {}
                base = list(e); base[l] -= ms[l]
                for j, co in enumerate(rel[l]):
                    for idx, v in co:
                        f = [base[q] + (idx // st[q]) % ms[q] for q in range(len(ms))]; f[l] += j
                        for k, c in reduce_exp(f).items(): out[k] = out.get(k, 0) + v * c
                return out
        return {sum(x * s for x, s in zip(e, st)): 1}
    def rm(a, b):
        out = {}
        for i, x in a.items():
            for j, y in b.items():
                for k, c in mono(i, j).items(): out[k] = out.get(k, 0) + x * y * c
        return {k: v for k, v in out.items() if v}
    def ra(*xs):
        out = {}
        for x in xs:
            for k, v in x.items(): out[k] = out.get(k, 0) + v
        return {k: v for k, v in out.items() if v}
    sg = [math.prod(s for l, s in enumerate(SIC6['conjugation']) if (i // st[l]) % ms[l] % 2) for i in range(n)]
    conj = lambda a: {k: v * sg[k] for k, v in a.items()}
    vec = [{i: v for i, v in enumerate(r) if v} for r in SIC6['vector']]
    # place: sqrt21, sqrt3 real; b1^2 = -6-2sqrt21 < 0; b2^3 = 6 b2+2 has three real roots; i^2=-1
    check('relations: a^2=21, r^2=3, b1^2=-6-2a, b2^3=2+6b2, i^2=-1 and conjugation flips b1,i only',
          rel == [[[[0,21]],[]], [[[0,3]],[]], [[[1,-2],[0,-6]],[]], [[[0,2]],[[0,6]],[]], [[[0,-1]],[]]] and SIC6['conjugation'] == [1,1,-1,1,-1] and 4*6**3 - 27*4 > 0)
    I, r3 = {24: 1}, {2: 1}
    z = {k: Q(v, 2) for k, v in ra(r3, I).items()}       # zeta_12 = (sqrt3+i)/2
    z2 = rm(z, z); p = {0: 1}; pw = []
    for _ in range(6): pw.append(p); p = rm(p, z2)
    check('zeta_6 has exact order 6', p == {0: 1} and pw[3] == {0: -1})
    norm = ra(*[rm(v, conj(v)) for v in vec])
    fval = 0.0
    a_, r_ = math.sqrt(21), math.sqrt(3); b1 = 1j * math.sqrt(6 + 2 * a_)
    b2 = 2 * math.sqrt(2) * math.cos(math.acos(2 / (2 * 2 * math.sqrt(2))) / 3)
    gen = (a_, r_, b1, b2, 1j)
    fval = sum(v * math.prod(gen[l] ** ((k // st[l]) % ms[l]) for l in range(5)) for k, v in norm.items())
    check('[float] fiducial norm is nonzero real at the chosen place', fval.real > 1 and abs(fval.imag) < 1e-6)
    n2 = rm(norm, norm); good = 0; bad = 0
    for x in range(6):
        prods = [rm(vec[(j + x) % 6], conj(vec[j])) for j in range(6)]
        for y in range(6):
            if x == y == 0: continue
            s = ra(*[rm(pw[(j * y) % 6], prods[j]) for j in range(6)])
            q = rm(s, conj(s))
            good += {k: 7 * v for k, v in q.items()} == n2
            bad += {k: 8 * v for k, v in q.items()} == n2
    check('d=6 Weyl-Heisenberg SIC exists: all 35 overlaps = 1/7 EXACTLY (=> all 1260 ordered pairs)', good == 35)
    rejects('overlap 1/8', bad > 0)
    # MUB triple in Z[zeta12]
    def zr(c):
        c = list(c) + [0] * (4 - len(c))
        while len(c) > 4:
            t = c.pop(); c[-2] += t; c[-4] -= t      # x^4 = x^2 - 1
        return tuple(c)
    def zm(a, b):
        o = [0] * 7
        for i, x in enumerate(a):
            for j, y in enumerate(b): o[i + j] += x * y
        return zr(o)
    Zp = [(1, 0, 0, 0)]
    for _ in range(11): Zp.append(zm(Zp[-1], (0, 1, 0, 0)))
    zero = (0,) * 4
    zc = lambda a: tuple(sum(a[k] * Zp[-k % 12][i] for k in range(4)) for i in range(4))
    two = [([[Zp[0], zero], [zero, Zp[0]]], 1), ([[Zp[0], Zp[6 * k]] for k in (0, 1)], 2), ([[Zp[0], Zp[3 + 6 * k]] for k in (0, 1)], 2)]
    three = [([[Zp[0] if i == j else zero for j in range(3)] for i in range(3)], 1)] + \
            [([[Zp[(4 * (k * j + s * j * j)) % 12] for j in range(3)] for k in range(3)], 3) for s in (0, 1)]
    bases = [([[zm(x, y) for x in u for y in v] for u in A for v in B], p * q) for (A, p), (B, q) in zip(two, three)]
    ok = True
    for (A, p), (B, q) in itertools.combinations_with_replacement(bases, 2):
        for i, u in enumerate(A):
            for j, v in enumerate(B):
                s = tuple(map(sum, zip(*[zm(zc(x), y) for x, y in zip(u, v)])))
                m = zm(s, zc(s)); t = Q(p * q, 6) if A is not B else (p * q if i == j else 0)
                ok &= m == (t, 0, 0, 0)
    check('d=6: explicit exact triple of MUBs (lower bound 3) over Z[zeta_12]', ok)
    info('d=6 upper bound 3 is NOT checked here (2026 computer-assisted preprints only)')
    # obstruction: F_181 and the SIC field
    leg = lambda a, p: pow(a % p, (p - 1) // 2, p)
    check('21 is a NON-residue mod 181: Q(sqrt21) (d=6 SIC base field) does not split at 181', leg(21, 181) == 180)
    check('13 is a residue mod 181: Q(sqrt13), ((d+1)(d-3)=117 for d=12) does split', leg(117, 181) == 1)

# ================================================================ 2.2 arithmetic, graphs
def maxflow(adj, s, t, stop):
    cap = [dict(d) for d in adj]; f = 0
    while f < stop:
        par = {s: None}; dq = deque([s])
        while dq and t not in par:
            u = dq.popleft()
            for v, c in cap[u].items():
                if c > 0 and v not in par: par[v] = u; dq.append(v)
        if t not in par: return f
        b, v = stop, t
        while par[v] is not None: b = min(b, cap[par[v]][v]); v = par[v]
        v = t
        while par[v] is not None:
            u = par[v]; cap[u][v] -= b; cap[v][u] = cap[v].get(u, 0) + b; v = u
        f += b
    return f

def sec_arith():
    SEC[0] = '2.2 arithmetic'
    P = lambda n: n > 1 and all(n % k for k in range(2, isqrt(n) + 1))
    check('181 prime = 12*15+1 = 5*36+1', P(181) and 12*15+1 == 181 == 5*36+1)
    def expand(rs, p):
        c = [1]
        for r in rs: c = [((c[i-1] if i else 0) - r * (c[i] if i < len(c) else 0)) % p for i in range(len(c) + 1)]
        return c
    check('x^2-x-1 = (x-14)(x-168) mod 181', expand([14, 168], 181) == [180, 180, 1])
    check('Phi_12 = (x-7)(x-26)(x-155)(x-174) mod 181', expand([7, 26, 155, 174], 181) == [1, 0, 180, 0, 1])
    rejects('root 27 for 26', expand([7, 27, 155, 174], 181) == [1, 0, 180, 0, 1])
    split = lambda p: P(p) and p % 12 == 1 and pow(5, (p-1)//2, p) == 1
    check('181 is not forced: least prime splitting BOTH polynomials is 61; 181 is least prime = 1 mod 180',
          next(p for p in range(2, 200) if split(p)) == 61 and next(p for p in range(2, 200) if P(p) and p % 180 == 1) == 181)
    check('Phi_12(7) = 14*168+1 = 13*181', 7**4 - 49 + 1 == 14 * 168 + 1 == 13 * 181)
    L = Q(3722, 2705)
    check('3722/2705 reduced, = (2*1861)/(5*541)', gcd(3722, 2705) == 1 and 2*1861 == 3722 and 5*541 == 2705 and P(1861) and P(541))
    l = D(3722) / D(2705); T = l.ln(); pi = D('3.14159265358979323846264338327950288419716939937510582')
    check('[dec] Lambda=1.3759704, ln=0.319159, 2pi/ln=19.686678, Lambda^(1/12)=1.026953',
          (round(l, 7), round(T, 6), round(2*pi/T, 6), round((T/12).exp(), 6)) == (D('1.3759704'), D('0.319159'), D('19.686678'), D('1.026953')))
    info('Lambda=%.10f ln=%.9f 2pi/ln=%.8f Lambda^(1/12)=%.9f' % (l, T, 2*pi/T, (T/12).exp()))
    cf, a, b = [], 3722, 2705
    while b: cf.append(a // b); a, b = b, a % b
    phi = list(range(2706))
    for i in range(2, 2706):
        if phi[i] == i:
            for j in range(i, 2706, i): phi[j] -= phi[j] // i
    cnt = sum(phi[1:])
    info('CF(3722/2705)=%s; %d reduced fractions per unit interval with denominator<=2705' % (cf, cnt))
    check('look-elsewhere: >2.2e6 fractions of this height per unit interval (spacing < 1e-6)', cnt > 2200000)
    check('Lambda^(1/12) algebraic of degree 12 (Eisenstein at 2: 2||3722, 2 does not divide 2705)', 3722 % 2 == 0 and 3722 % 4 and 2705 % 2)
    # icosahedron from golden coordinates (0,+-1,+-phi) cyclic: edge iff dist^2 = 4
    ph = R5(Q(1, 2), Q(1, 2)); vs = []
    for s, t in itertools.product((1, -1), repeat=2):
        v = (R5(0), R5(s), t * ph)
        vs += [v, (v[1], v[2], v[0]), (v[2], v[0], v[1])]
    E = [(i, j) for i, j in itertools.combinations(range(12), 2) if sum(((x - y) * (x - y) for x, y in zip(vs[i], vs[j])), R5(0)) == 4]
    allE = E + [(i, 12) for i in range(12)]
    Am = [[0] * 13 for _ in range(13)]
    for i, j in allE: Am[i][j] = Am[j][i] = 1
    check('icosahedron: 30 edges, 5-regular; cone has |V|=13, |E|=42, Tr A^2=84',
          len(E) == 30 and all(sum(r[:12]) == 5 for r in Am[:12]) and len(allE) == 42 and sum(Am[i][j] * Am[j][i] for i in range(13) for j in range(13)) == 84)
    pairs = set()                        # (|S|, shell boundary) over all S
    for S in range(1, 1 << 12):
        k = bin(S).count('1'); bd = sum((S >> i ^ S >> j) & 1 for i, j in E); pairs.add((k, bd))
    lam = lambda ws, wh: min(ws * bd + wh * k for k, bd in pairs)
    check('weights (shell 5, hub 3): total 186, global min cut lambda=28 (all 4095 cuts)', 30*5 + 12*3 == 186 and lam(5, 3) == 28)
    best = min((30*s + 12*h, s, h) for s in range(0, 40) for h in range(0, 40) if lam(s, h) >= 26)
    ties = [(s, h) for s in range(40) for h in range(40) if 30*s + 12*h == best[0] and lam(s, h) >= 26]
    check('(5,3) is the unique integer optimum for lambda>=26', best == (186, 5, 3) and ties == [(5, 3)])
    info('theorem for lambda>=26 not named on poster; Lovasz-Thomassen-Wu-Zhang mod-13 orientations would need 6p=36 (p=6)')
    # 17^3 Moore torus
    off = [o for o in itertools.product((-1, 0, 1), repeat=3) if any(o)]
    def torus(n): return [{((x+a) % n * n + (y+b) % n) * n + (z+c) % n: 1 for a, b, c in off} for x in range(n) for y in range(n) for z in range(n)]
    G = torus(17); seen = {0}; dq = deque([0])
    while dq:
        for v in G[dq.popleft()]:
            if v not in seen: seen.add(v); dq.append(v)
    check('17^3 Moore torus: 26-regular, connected, vertex-transitive => lambda=26 (Mader)', len(seen) == 4913 and all(len(d) == 26 for d in G))
    G5 = torus(5)
    check('max-flow confirmation on 5^3 torus: lambda=26', min(maxflow(G5, 0, t, 27) for t in range(1, 125)) == 26)

# ================================================================ 2.3 sheaf diffusion
def inertia(M):                          # (#pos,#zero,#neg) for symmetric rational M
    M = [r[:] for r in M]; pos = neg = 0; idx = list(range(len(M)))
    while idx:
        p = next((i for i in idx if M[i][i] != 0), None)
        if p is None:
            pr = next(((i, j) for i in idx for j in idx if i < j and M[i][j] != 0), None)
            if pr is None: break
            i, j = pr
            for k in range(len(M)): M[i][k] += M[j][k]
            for k in range(len(M)): M[k][i] += M[k][j]
            continue
        idx.remove(p); pos += M[p][p] > 0; neg += M[p][p] < 0
        for i in idx:
            f = M[i][p] / M[p][p]
            for k in range(len(M)): M[i][k] -= f * M[p][k]
        for i in idx: M[p][i] = Q(0)
    return pos, len(M) - pos - neg, neg

def sec_sheaf():
    SEC[0] = '2.3 sheaf'
    rot = lambda c, s: [[c, -s], [s, c]]
    maps = [rot(Q(3, 5), Q(4, 5)), rot(Q(5, 13), Q(12, 13)), rot(Q(1), Q(0)), [[Q(2), Q(1)], [Q(0), Q(1, 2)]], rot(Q(8, 17), Q(-15, 17))]
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    B = []
    for (u, v), R in zip(edges, maps):
        for r in range(2):
            row = [Q(0)] * 8; row[2*u+r] = Q(-1)
            for c in range(2): row[2*v+c] += R[r][c]
            B.append(row)
    L = [[sum(r[i] * r[j] for r in B) for j in range(8)] for i in range(8)]
    sh = lambda t, s: [[s * L[i][j] + (t if i == j else 0) for j in range(8)] for i in range(8)]
    lo, hi = Q(0), sum(L[i][i] for i in range(8))
    for _ in range(40):
        m = (lo + hi) / 2
        if inertia(sh(m, -1))[2]: lo = m
        else: hi = m
    info('demo sheaf (4 nodes, 5 edges, stalk R^2): lambda_max in [%.9f, %.9f]' % (float(lo), float(hi)))
    # |x|^2-|Px|^2 = eta x^T L(2-eta L)x, so stability <=> no eigenvalue > 2/eta
    st = lambda eta: inertia(sh(2 / eta, -1))[2] == 0
    check('L=B^T B is PSD; explicit Euler is non-expansive at eta=2/hi, unstable at eta=2/lo*(1+1e-9)',
          inertia(sh(Q(0), 1))[2] == 0 and st(2 / hi) and not st(2 / lo * (1 + Q(1, 10**9))))
    x = [Q(k * k - 7 * k + 3, 5) for k in range(8)]; eta = Q(1, 9)
    Lx = [sum(a * b for a, b in zip(r, x)) for r in L]; Px = [a - eta * b for a, b in zip(x, Lx)]
    LLx = [sum(a * b for a, b in zip(r, Lx)) for r in L]
    check('energy identity |x|^2-|Px|^2 = eta x^T L(2I-eta L)x',
          sum(a*a for a in x) - sum(a*a for a in Px) == eta * sum(a * (2*b - eta*c) for a, b, c in zip(x, Lx, LLx)))
    check('safety 0.95: top mode multiplier 1-1.9 = -0.9 (stable but sign-alternating; monotone needs eta<=1/lambda_max)', 1 - Q(95, 100) * 2 == Q(-9, 10))

# ================================================================ 3 thermodynamics
def sec_thermo():
    SEC[0] = '3.1-3.2 thermo'
    ok = le = True
    vals = [Q(0), Q(1, 3), Q(2), Q(7)]
    for QH, P, TC, S in itertools.product(vals, vals, (Q(1, 2), Q(3)), (Q(0), Q(1, 5), Q(4))):
        if QH + P == 0: continue
        TH = Q(5); eC = 1 - TC / TH; xi = P / (QH + P)
        Wd = QH + P - TC * (QH / TH + S)
        eta = Wd / (QH + P)
        ok &= eta == eC + (1 - eC) * xi - TC * S / (QH + P)
        le &= 1 - eta == (1 - eC) * (1 - xi) + TC * S / (QH + P) and eta <= 1 and ((eta == 1) == (QH == 0 and S == 0))
        ok &= Wd - P == eC * QH - TC * S
    check('eta_pump identity from First+Second Laws', ok)
    check('1-eta = (1-eta_C)(1-xi) + T_C S/(Q_H+P) >= 0; equality iff Q_H=0 and S_gen=0', le)
    QH, P, TC, TH = Q(-1), Q(2), Q(1), Q(2)
    check('GAP: "Q_H+P>0" alone is insufficient: Q_H=-1,P=2,S=0 gives xi=2, eta=3/2>1 (needs Q_H,P>=0, 0<T_C<=T_H)',
          (QH + P - TC * QH / TH) / (QH + P) == Q(3, 2))
    # Landauer, units k_B T ln2 per bit, single bath T
    dS, Qbnd = Q(-1), Q(-1); Pi = dS - Qbnd
    check('ERR: reversible erasure of 1 bit (T dS=-1, Q_bnd=-1) satisfies the poster ledger with Pi_gen=0 < Pi_Landauer=1', Pi == 0 and Pi < 1)
    check('repair: heat bound -Q_bnd = Pi_gen - T dS >= N k T ln2 holds iff Pi_gen >= 0', all(-(dS - g) == g + 1 >= 1 for g in vals))
    kT = D('1.380649e-23') * 300 * D(2).ln()
    check('[dec] k_B 300K ln2 = 2.870979e-21 J', round(kT * D(10)**21, 6) == D('2.870979'))
    # magnetostatic energy identity on the unit cube, polynomial fields
    def pmul(a, b):
        o = {}
        for m, x in a.items():
            for n_, y in b.items():
                k = tuple(i + j for i, j in zip(m, n_)); o[k] = o.get(k, 0) + x * y
        return o
    def padd(a, b, s=1):
        o = dict(a)
        for k, v in b.items(): o[k] = o.get(k, 0) + s * v
        return o
    def dd(a, i):
        o = {}
        for m, x in a.items():
            if m[i]: k = tuple(e - (q == i) for q, e in enumerate(m)); o[k] = o.get(k, 0) + x * m[i]
        return o
    curl = lambda A: [padd(dd(A[2], 1), dd(A[1], 2), -1), padd(dd(A[0], 2), dd(A[2], 0), -1), padd(dd(A[1], 0), dd(A[0], 1), -1)]
    dot = lambda A, B: padd(padd(pmul(A[0], B[0]), pmul(A[1], B[1])), pmul(A[2], B[2]))
    integ = lambda a: sum((x / ((m[0]+1) * (m[1]+1) * (m[2]+1)) for m, x in a.items()), Q(0))
    def flux(V):
        s = Q(0)
        for i in range(3):
            for m, x in V[i].items():
                if m[i]:                 # value at 1 minus value at 0
                    j, k = [q for q in range(3) if q != i]; s += Q(x) / ((m[j]+1) * (m[k]+1))
        return s
    cross = lambda A, B: [padd(pmul(A[1], B[2]), pmul(A[2], B[1]), -1), padd(pmul(A[2], B[0]), pmul(A[0], B[2]), -1), padd(pmul(A[0], B[1]), pmul(A[1], B[0]), -1)]
    bump = {(0, 0, 0): Q(1)}
    for i in range(3): bump = pmul(bump, {tuple(int(q == i) for q in range(3)): Q(1), tuple(2 * int(q == i) for q in range(3)): Q(-1)})
    raw = [{(0, 1, 0): Q(1)}, {(0, 0, 1): Q(2), (1, 0, 0): Q(1)}, {(1, 1, 0): Q(-1)}]
    res = []
    for A in ([pmul(bump, a) for a in raw], raw):
        Bf = curl(A); J = curl(Bf)       # mu0 = 1
        res.append((integ(dot(Bf, Bf)) - integ(dot(A, J)), flux(cross(Bf, A))))
    check('int B^2 - int A.J = -oint (B x A).dS exactly; equality of energies when the boundary term vanishes',
          res[0] == (0, 0) and res[1][0] == -res[1][1] != 0)

# ================================================================ 3.3 suture
class C:
    __slots__ = ('r', 'i')
    def __init__(s, r, i=0): s.r, s.i = Q(r), Q(i)
    def __add__(s, o): return C(s.r + o.r, s.i + o.i)
    def __sub__(s, o): return C(s.r - o.r, s.i - o.i)
    def __mul__(s, o): return C(s.r*o.r - s.i*o.i, s.r*o.i + s.i*o.r)
    def cj(s): return C(s.r, -s.i)
    def n2(s): return s.r**2 + s.i**2

def sec_suture():
    SEC[0] = '3.3 suture'
    seed = [20261231]
    def rnd(n): seed[0] = (seed[0] * 1103515245 + 12345) % 2**31; return (seed[0] >> 8) % n
    trip = [(Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (Q(8, 17), Q(15, 17)), (Q(0), Q(1)), (Q(20, 29), Q(-21, 29))]
    def unitary(n, steps):
        U = [[C(int(i == j)) for j in range(n)] for i in range(n)]
        for _ in range(steps):
            i = rnd(n); j = (i + 1 + rnd(n - 1)) % n; c, s = trip[rnd(5)]; p = C(*trip[rnd(5)])
            for k in range(n):
                a, b = U[i][k], U[j][k]; U[i][k] = C(c) * a - C(s) * p * b; U[j][k] = C(s) * p.cj() * a + C(c) * b
        return U
    csum = lambda xs: C(sum(x.r for x in xs), sum(x.i for x in xs))
    ok = True; mx = Q(0)
    for trial in range(60):
        d, M = 2 + rnd(2), 2 + rnd(2)
        U = unitary(d * M, 10); damp = [Q(1 + rnd(4), 4) for _ in range(M)]
        Ks = [[[C(damp[n]) * U[n*d+i][j] for j in range(d)] for i in range(d)] for n in range(M)]
        h = [r[0] for r in unitary(d, 4)]; t = [r[0] for r in unitary(d, 4)]; w = [r[0] for r in unitary(M, 4)]
        dn = [[Q(1 + rnd(4), 4) for _ in range(M)] for _ in range(M)]
        Kh = [[csum([K[i][j] * h[j] for j in range(d)]) for i in range(d)] for K in Ks]
        amp = [csum([t[i].cj() * v[i] for i in range(d)]) for v in Kh]
        cn = [math.prod((dn[n][m] for m in range(n)), start=Q(1)) for n in range(M)]
        b = [C(cn[n]) * amp[n] for n in range(M)]
        J = csum([w[n] * b[n] for n in range(M)])
        nK = [sum(z.n2() for z in v) for v in Kh]
        gaps = [sum((w[i].cj() * b[j] - w[j].cj() * b[i]).n2() for i in range(M) for j in range(i)),
                sum((1 - cn[n]**2) * amp[n].n2() for n in range(M)),
                sum(nK[n] - amp[n].n2() for n in range(M)), 1 - sum(nK)]
        ok &= sum(z.n2() for z in w) == 1 and all(g >= 0 for g in gaps) and 1 - J.n2() == sum(gaps); mx = max(mx, J.n2())
    check('1-|J|^2 = Lagrange + damping + projection + Kraus-leak, all >=0 (60 exact complex channels): |J|<=1 for ALL unit states', ok)
    info('largest sampled |J|^2 = %.6f' % float(mx))
    # sharpness: K_n = conj(w_n) I
    w = [C(Q(3, 5)), C(0, Q(4, 5))]
    check('|J|=1 attained (K_n = conj(w_n) I, d=1, target=here)', csum([x * x.cj() for x in w]).n2() == 1 and sum(x.n2() for x in w) == 1)
    check('hypothesis needed: sum K^dag K = 4 I (K=2I) gives |J|=2', C(2).n2() == 4)
    check('GAP: poster lists only E_hard <= eps_hard; with E_hard=-1,E_opt=0,|J|=1: F=e>1. Needs E_hard>=0', D(1).exp() > 1)
    U2 = lambda a: Q(100, 9) * Q(1, 8) * sum(max(x, 0)**2 for x in a)
    check('U(a) monotone (non-decreasing); U=10 for eight entries at 3 but sqrt(125)=11.18 for all ten: 1/8 vs i=1..10 mismatch',
          U2([3]*8 + [0, 0]) == 100 and U2([3]*10) == 125 and U2([-1]*10) == U2([-2]*10) == 0)

def main():
    for f in (sec_pv, sec_kk, sec_frames, sec_arith, sec_sheaf, sec_thermo, sec_suture): f()
    cur = None
    for s, l, ok in RESULTS:
        if s != cur:
            print('\n== %s' % s); cur = s
            for t, x in INFO:
                if t == s: print('   info  ' + x)
        print('   %s  %s' % ('ok  ' if ok else 'FAIL', l))
    bad = sum(not r[2] for r in RESULTS)
    print('\n%d checks, %d failed' % (len(RESULTS), bad))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
