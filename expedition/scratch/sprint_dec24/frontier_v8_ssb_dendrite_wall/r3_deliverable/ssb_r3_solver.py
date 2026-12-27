#!/usr/bin/env python3
"""Finite-thickness fracture, graded skins, pulses and stripping for a lithium-metal separator.

Standard library only.  Writes r3_certificates.json next to this file.  SI units unless a name says otherwise.

  kernel   edge crack of depth a in a strip of thickness h, dislocation-density integral equation.
           back='free'  : both faces traction free, plate may bend
           back='flat'  : far face pressed flat without friction (no normal displacement, no shear)
  design   graded compression that holds K <= limit for every depth up to 20 um, and a dual weight that
           bounds the current of every other profile with the same core-tension cap
  pulse    one-mode boundary between pulse and DC, and a field solver for the whole crack
  strip    void-free stripping law and what two measurements can and cannot fix

Floating point throughout.  verify_r3_certificates.py redoes the claims in exact rational arithmetic.
"""
import json
import math
import multiprocessing
import sys
from functools import lru_cache
from math import asinh, atan, atanh, cos, cosh, exp, expm1, log, pi, sinh, sqrt, tan, tanh
from pathlib import Path

HERE = Path(__file__).resolve().parent
F, R, V = 96485.33212, 8.314462618, 1.3e-5
C0 = sqrt(2/pi)                                   # leading weight coefficient at the crack tip
MAT = {'LLZO': dict(E=150e9, nu=.26, KIc=1.0e6, kappa=.05, asr=2e-4),
       'LPSCl': dict(E=22e9, nu=.33, KIc=.23e6, kappa=.25, asr=5e-4)}
EA, CONTACT = 33800., 1e-4                        # J/mol, ohm m2 (low-resistance contact at 25 C)
NCR = 6.6
DEEP = 20e-6                                      # deepest surface flaw covered, equal to the skin depth
PM = 1e-12                                        # certificates store lengths in picometres
EPS = 3e-4                                        # relative allowance for the tabulated kernel
MARGIN = .10                                      # K is held to (1 - MARGIN) K_Ic
DEG, KNOTS = 9, 100                               # kernel table: degree in 1-x/a, intervals in a/h up to 0.5


def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)


@lru_cache(None)
def gauss(n):
    out = []
    for i in range(n):
        x = cos(pi*(i + .75)/(n + .5))
        for _ in range(100):
            a, b = 1., x
            for k in range(2, n + 1):
                a, b = b, ((2*k - 1)*x*b - (k - 1)*a)/k
            d = n*(a - x*b)/(1 - x*x)
            x -= b/d
            if abs(b/d) < 1e-16:
                break
        out.append(((1 + x)/2, 1/((1 - x*x)*d*d)))
    return tuple(sorted(out))


def solve(A, B):
    """Gaussian elimination with partial pivoting, several right-hand sides."""
    n, m = len(A), len(B[0])
    M = [list(p) + list(q) for p, q in zip(A, B)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(M[i][k]))
        M[k], M[p] = M[p], M[k]
        top = M[k]
        need(top[k] != 0, 'singular matrix')
        for i in range(k + 1, n):
            f = M[i][k]/top[k]
            if f:
                M[i] = [u - f*v for u, v in zip(M[i], top)]
    X = [None]*n
    for k in reversed(range(n)):
        X[k] = [(M[k][n + j] - sum(M[k][i]*X[i][j] for i in range(k + 1, n)))/M[k][k] for j in range(m)]
    return X


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


# ------------------------------------------------------------------ strip kernel
KRULE = tuple((a + (b - a)*x, (b - a)*w) for a, b in ((0, 1), (1, 4), (4, 10), (10, 22), (22, 45)) for x, w in gauss(16))


def image(X, T, back, rule=KRULE, normal=None):
    """Stress at X from the far-face correction of a unit edge dislocation at T, strip width 1, crack plane.
    The Airy function of the dislocation is -(x-T) exp(-k|x-T|)/k per wave number.  The near face is
    already free.  A number for normal returns the stress across the far face at that distance along it."""
    s = 0.
    for k, w in rule:
        e0, e1, e = exp(-k*T), exp(-k*(1 - T)), exp(-k)
        c0, c1 = -T/k*e0, e0*(1 - 2*k*T)/k
        f = -(1 - T)/k*e1 + (c0 + c1)*e
        fp = -(1 - k*(1 - T))/k*e1 + (c1 - k*(c0 + c1))*e
        S, C = sinh(k), cosh(k)
        if back == 'free':
            a, b, r = S - k*C, k*S, -f
        else:
            a, b = k**3*(-2*C - k*S), k**3*(3*S + k*C)
            r = (3*k - k*k*(1 - T))*e1 - (3*k*k*c1 - k**3*(c0 + c1))*e
        c, d = -k*k*S, k*(S + k*C)
        det = a*d - b*c
        p, q = (r*d + fp*b)/det, (-a*fp - r*c)/det
        if normal is not None:
            s -= w*k*k*(f + p*(S - k*C) + q*k*S)*cos(k*normal)
        else:
            v = k*X
            s += w*k*k*(p*(-sinh(v) - v*cosh(v)) + q*(2*cosh(v) + v*sinh(v)))
    return s


def half_plane_row(xi, n):
    """Closed-form integrals of tau^(2k) times the half-plane dislocation kernel, 1-x = xi^2, 1-t = tau^2."""
    c, z = 2 - xi*xi, xi*xi
    L = log((1 - xi)/(1 + xi))/(2*xi)
    I = atanh(1/sqrt(c))/sqrt(c)
    I1 = -.5*(1/(c*(c - 1)) + I/c)
    I2 = -.5*(-(2*c - 1)/(c*c*(c - 1)**2) + I1/c - I/c/c)
    x, out = 1 - z, []
    for k in range(n):
        if k:
            I2, I1 = 2*I1 + c*I2, I + c*I1
            I, L = c*I - 1/(2*k - 1), 1/(2*k - 1) + z*L
        out.append(L + I + 6*x*I1 + 2*x*x*I2)
    return out


def opening(alpha, n, loads, back):
    """Half-opening u = (a/E') sum g_k tau^(2k+1) for face tractions given as functions of x/a."""
    xi = [2*x - 1 for x, _ in gauss(2*n) if x > .5]
    A = []
    for z in xi:
        row = half_plane_row(z, n)
        if alpha:
            for t, w in gauss(24):
                g = w*alpha*image(alpha*(1 - z*z), alpha*(1 - t*t), back)
                for k in range(n):
                    row[k] += g
                    g *= t*t
        A.append([-(2*k + 1)*v/(2*pi) for k, v in enumerate(row)])
    return solve(A, [[f(1 - z*z) for f in loads] for z in xi])


def moment(g):
    return g*sqrt(2*pi)/4                         # K / sqrt(a) from the leading opening coefficient


@lru_cache(None)
def spectral(back, n=14, m=16, top=.52):
    """Openings under uniform load at Chebyshev values of a/h, for differentiation with respect to a."""
    al = [top*(1 - cos(pi*(i + .5)/m))/2 for i in range(m)]
    g = [[r[0] for r in opening(a, n, [lambda s: 1.], back)] for a in al]
    w = [1/math.prod(al[i] - al[j] for j in range(m) if j != i) for i in range(m)]
    return al, g, w


def weight(alpha, back):
    """Weight function by Rice's derivative of the opening: coefficients of (1-x/a)^(k-1/2), and m0."""
    al, g, w = spectral(back)
    m, n = len(al), len(g[0])
    val = [w[i]*math.prod(alpha - al[j] for j in range(m) if j != i) for i in range(m)]
    der = [w[i]*sum(math.prod(alpha - al[j] for j in range(m) if j not in (i, q)) for q in range(m) if q != i)
           for i in range(m)]
    G = [dot(val, [r[k] for r in g]) for k in range(n)]
    D = [dot(der, [r[k] for r in g]) for k in range(n)]
    m0 = moment(G[0])
    M = [((k + .5)*G[k] if k < n else 0.) + (G[k - 1]*(1.5 - k) + alpha*D[k - 1] if k else 0.) for k in range(n + 1)]
    return [c/m0 for c in M], m0


@lru_cache(None)
def half_plane_weight(n=14):
    g = [r[0] for r in opening(0., n, [lambda s: 1.], 'free')]
    return [((k + .5)*g[k] if k < n else 0.) + (g[k - 1]*(1.5 - k) if k else 0.) for k in range(n + 1)], moment(g[0])


def compress(M):
    """Lower-degree polynomial with leading coefficient one, interpolated at Chebyshev points."""
    xs = [(1 - cos(pi*(i + .5)/DEG))/2 for i in range(DEG)]
    q = [sum(c/M[0]*x**k for k, c in enumerate(M[1:])) for x in xs]
    return [1.] + [r[0] for r in solve([[x**k for k in range(DEG)] for x in xs], [[v] for v in q])]


def kernel_table(back):
    return [[round(c*10**12) for c in compress(weight(i/200, back)[0])] for i in range(KNOTS + 1)]


class Kernel:
    """Piecewise-linear table in a/h.  All stress intensities below come from these rational numbers."""

    def __init__(self, table, h):
        self.t, self.h = table, h

    @lru_cache(None)
    def coef(self, a):
        z = a/self.h*200
        i = min(int(z), KNOTS - 1)
        return [(p + (z - i)*(q - p))/1e12 for p, q in zip(self.t[i], self.t[i + 1])]

    def A(self, a):                               # unit constant traction
        return C0*sqrt(a)*sum(c/(k + .5) for k, c in enumerate(self.coef(a)))

    def B(self, xi, a):                           # traction (x - xi) for x > xi
        if a <= xi:
            return 0.
        t = 1 - xi/a
        s = 0.
        for k in range(DEG, -1, -1):
            s = s*t + self.coef(a)[k]/((k + .5)*(k + 1.5))
        return C0*(a - xi)**1.5*s

    def H(self, x, a):
        t = 1 - x/a
        return C0/sqrt(a - x)*sum(c*t**k for k, c in enumerate(self.coef(a)))

    def W(self, x, a):                            # unit traction on [x, a]
        t = 1 - x/a
        return C0*sqrt(a)*sum(c*t**(k + .5)/(k + .5) for k, c in enumerate(self.coef(a))) if t > 0 else 0.


# ------------------------------------------------------------------ other fracture factors
def buried_factor(h, lo, hi, full, n=24):
    """Largest K/(T sqrt(pi c)) of a straight crack of full length 2c inside lo..hi, strip with free faces."""
    c, worst = full/2/h, 0.
    ti = [cos(pi*(i - .5)/n) for i in range(1, n + 1)]
    for q in range(5):
        x0 = (lo + full/2 + (hi - lo - full)*q/8)/h        # half the range, the rest follows by symmetry
        A = []
        for i in range(1, n):
            X = x0 + c*cos(pi*i/n)
            A.append([c/n*(1/(X - T) + 1/(X + T) - 6*X/(X + T)**2 + 4*X*X/(X + T)**3 + image(X, T, 'free'))
                      for T in (x0 + c*t for t in ti)])
        A.append([1/n]*n)
        g = [r[0] for r in solve(A, [[1.]]*(n - 1) + [[0.]])]
        co = [2/n*sum(g[i]*cos(k*pi*(i + .5)/n) for i in range(n)) for k in range(n)]
        co[0] /= 2
        worst = max(worst, abs(sum(co)), abs(sum(v*(-1)**k for k, v in enumerate(co))))
    return worst


def back_traction(alpha, load, n=14):
    """Largest pull (tension) across the far face needed to keep it flat, over distances up to 3 h."""
    g = [r[0] for r in opening(alpha, n, [load], 'flat')]
    slope = [(t, w*sum((2*k + 1)*c*t**(2*k) for k, c in enumerate(g))) for t, w in gauss(16)]
    return max(-sum(q*alpha*image(0., alpha*(1 - t*t), 'flat', normal=y) for t, q in slope)/(2*pi)
               for y in (0., .25, .5, .75, 1., 1.25, 1.5, 2., 3.))


# ------------------------------------------------------------------ stripping and load line
def creep(T, hard=1.):
    return exp(-37000/(R*T) - NCR*log(3e5*hard))


def diffusion(T):
    return 3.8e-6*exp(-50208/(R*T))


def strip_parts(T, s, D=1., alpha=.3, r=1e-6, L=30e-6, rho0=1e10, close=1.):
    """Diffusion and closure terms of the void-free stripping current, A/m2, stack pressure s in Pa."""
    drive = s + 1/r
    k = sqrt(rho0 + (s/(alpha*3.06*3.4e9*3.04e-10))**2)
    return (F/V*D*diffusion(T)*k*tanh(k*L)*expm1(drive*V/(R*T)),
            F/V*close*1e-3*r*creep(T)*(1.5*drive/NCR)**NCR)


def strip(T, s, **kw):
    return sum(strip_parts(T, s, **kw))


def bisect(f, lo, hi, n=70):
    """Point where an increasing function changes sign."""
    for _ in range(n):
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return hi


TREF = 293.15
CAL = 0.2/(strip(298.15, 3e6)/10)                 # multiplies the stripping law, fixed by the 3 MPa datum


def stack_for(j, cal=CAL, T=TREF):
    return bisect(lambda s: cal*strip(T, s) - j, 0., 1e8)


def line(se, contact, j, s, T=TREF):
    """Ceiling on lithium pressure: value at the mouth and gradient with depth."""
    m, a = MAT[se], exp(EA/R*(1/T - 1/298.15))
    asr = (CONTACT if contact else m['asr'])*a
    return s + 2*R*T/V*asinh(j*asr*F/(2*R*T)), F/V*j*a/m['kappa']


# ------------------------------------------------------------------ graded skins
CONFIG = {'mirrored': ('free', lambda h: h/2), 'mirrored, held flat': ('flat', lambda h: h/2),
          'one-sided, held flat': ('flat', lambda h: h)}


class Design:
    """Work arrays for one thickness and skin layout.  Nothing here depends on current or material."""

    def __init__(self, tables, h, config, fade=0., knots=36, cells=72):
        back, budget = CONFIG[config]
        self.h, self.config, self.back, self.half, self.fade = h, config, back, budget(h), fade
        self.sides = 2 if config.startswith('mirrored') else 1
        self.k = k = Kernel(tables[back], h)
        self.x = [round(DEEP/PM*(i/knots)**2) for i in range(knots + 1)]
        x = [v*PM for v in self.x]
        self.pts = sorted({x[1]*.2, x[1]*.5} | {u + (v - u)*q/8 for u, v in zip(x, x[1:]) for q in range(1, 9)})
        self.row = [[k.B(u, a) for u in x[:-1]] for a in self.pts]
        self.AA, self.BB = [k.A(a) for a in self.pts], [r[0] for r in self.row]
        self.at = [min(range(len(self.pts)), key=lambda i: abs(self.pts[i] - v)) for v in x]
        # hat-function matrix: K at each knot from nodal compressions
        self.hat = [self.nodal(i) for i in range(len(self.pts))]
        self.cells = cells

    def nodal(self, i):
        x, r, out = [v*PM for v in self.x], self.row[i], [0.]*len(self.x)
        out[0] += self.AA[i]
        for q in range(len(x) - 1):               # slope change at knot q enters through the ramp from q
            s = 1/(x[q + 1] - x[q])
            for ramp, sign in ((r[q], 1), (r[q + 1] if q + 1 < len(r) else 0., -1)):
                out[q + 1] += sign*s*ramp
                out[q] -= sign*s*ramp
        return out

    def impulse(self, c):
        return sum((v - u)*PM*(p + q)/2 for u, v, p, q in zip(self.x, self.x[1:], c, c[1:]))

    def skin(self, P, G, limit):
        """Compression with K at every sampled depth at most limit, by marching inwards."""
        m, loc = len(self.x), [limit]*len(self.x)
        for _ in range(6):
            c = [0.]*m
            for i in range(1, m):
                p = self.at[i]
                short = P*self.AA[p] + G*self.BB[p] - loc[i] - dot(self.hat[p][:i], c)
                c[i] = max(0., short/self.hat[p][i])
            net = [P*a + G*b - dot(h, c) for a, b, h in zip(self.AA, self.BB, self.hat)]
            over = [0.]*m
            for a, k in zip(self.pts, net):
                i = next(q for q in range(m) if self.x[q]*PM >= a*(1 - 1e-12))
                over[i] = max(over[i], k - limit)
            if max(over) < 2e-4*limit:
                break
            loc = [u - max(over[i], over[min(i + 1, m - 1)]) for i, u in enumerate(loc)]
        return c, max(net)

    def tension(self, c):
        """Core tension that balances the compression, which fades linearly to it over self.fade."""
        return (self.impulse(c) + c[-1]*self.fade/2)/(self.h/self.sides - DEEP - self.fade/2)

    def dual(self, onset):
        """Weight over crack depths whose shielding integral is one across the skin (transposed system)."""
        n, lo = self.cells, onset
        e = sorted({round((lo + (DEEP - lo)*(1 - (1 - i/n)**2))/PM) for i in range(n + 1)})
        n, E = len(e) - 1, [v*PM for v in e]
        m = [0.]*n
        for j in reversed(range(n)):              # one at the left edge of every cell, slightly less inside
            m[j] = max(0., (1 - sum(m[i]*self.strike(E[j], E[i], E[i + 1]) for i in range(j + 1, n)))/self.strike(E[j], E[j], E[j + 1]))
        psi = lambda x: sum(m[i]*self.strike(x, E[i], E[i + 1]) for i in range(n) if E[i + 1] > x)
        probe = sorted({u + (v - u)*q/4 for u, v in zip(E, E[1:]) for q in range(4)} | {E[0]*q/8 for q in range(9)})
        return e, m, max(map(psi, probe))

    def strike(self, x, a, b):
        """Integral over crack depth from a to b of the weight at x."""
        lo = max(a, x)
        return sum(w*2*(sqrt(b - x) - sqrt(lo - x))*sqrt(y - x)*self.k.H(x, y)
                   for t, w in gauss(4) for y in (x + (sqrt(lo - x) + (sqrt(b - x) - sqrt(lo - x))*t)**2,) if y > x)

    def dual_sums(self, e, m):
        """Lower sums of the two load moments and the total weight, four steps per cell."""
        a = b = tot = 0.
        for u, v, q in zip(e, e[1:], m):
            for i in range(4):
                z, w = (u + (v - u)*i/4)*PM, (v - u)*PM/4*q
                a, b, tot = a + w*self.k.A(z), b + w*self.k.B(0., z), tot + w
        return a, b, tot


def cap(se, h, config, buried):
    """Allowed core tension: a buried flaw as long as the deepest surface flaw (or the core, if thinner),
    and for one-sided skins an equally deep flaw on the unprotected far face, bending suppressed."""
    K = MAT[se]['KIc']*(1 - MARGIN)
    full = min(DEEP, h - 2*DEEP)
    T = K/(buried*sqrt(pi*full/2))
    if config.startswith('one'):
        T = min(T, K/(1.98785*sqrt(DEEP)))
    return math.floor(T/1e4)*1e4


def certify(job):
    """Best certified current and matching upper bounds for one membrane."""
    tables, h, config, buried, fade = job
    d, rows = Design(tables, h, config, fade), []
    duals = {}
    for se in MAT:
        for contact in (False, True):
            K, Tcap = MAT[se]['KIc'], cap(se, h, config, buried)
            lim = K*(1 - MARGIN)

            def aim(P, G):                        # room for interval widths and for the kernel allowance on load plus shielding
                return lim - 1.0e-3*K - EPS*max(8*K, 2*(P*d.k.A(DEEP) + G*d.k.B(0., DEEP)))

            def pull(q):
                P, G = line(se, contact, q, stack_for(q))
                return d.tension(d.skin(P, G, aim(P, G))[0]) - Tcap
            j = bisect(pull, .5, 600., 24)
            j = math.floor(j*.9985*100)/100       # A/m2
            s = math.ceil(stack_for(j)/100 + 1)*100
            P, G = line(se, contact, j, s)
            c, top = d.skin(P, G, aim(P, G))
            c = [round(v) for v in c]
            onset = next((u*PM for u, v in zip(d.x, c[1:]) if v > 0), DEEP/2)
            best = None
            for lo in sorted({max(round(onset*1e6, 1), 1.)*1e-6, 2.5e-6, 3e-6, 3.5e-6, 4.5e-6, 6e-6, 8e-6, 10e-6, 12e-6}):
                if lo not in duals:
                    e, m, psi = d.dual(lo)
                    scale = max(m)/1e9
                    w = [round(v/scale) for v in m]
                    duals[lo] = dict(edges=e, weight=w, sup=math.ceil(psi*1.002/scale)), d.dual_sums(e, w)
                q, (a, b, tot) = duals[lo]

                def violated(j, margin, s):
                    P, G = line(se, contact, j, s)
                    T = Tcap*(1 - margin)/(1 - MARGIN)
                    return (1 - EPS)*((P + T)*a + G*b) - K*(1 - margin)*tot - (1 + EPS)*q['sup']*T*d.half
                tight = bisect(lambda j: violated(j, MARGIN, stack_for(j)*(1 - 1e-6)), 0., 3000., 40)
                if best is None or tight < best[0]:
                    best = tight, bisect(lambda j: violated(j, 0., 0.), 0., 9000., 40), q
            tight, loose, q = best
            T = d.tension(c)
            back = None
            if d.back == 'flat':
                back = max(back_traction(z/h, lambda u, z=z: P + G*z*u - interp(u*z, d.x, c)) for z in (5e-6, 10e-6, 15e-6, 20e-6))
            rows.append(dict(material=se, contact='1 ohm cm2' if contact else 'bare', h_um=round(h*1e6), layout=config,
                             back=d.back, j_A_m2=round(j, 2), stack_Pa=s, knots_pm=d.x, compression_Pa=c, cap_Pa=round(Tcap),
                             upper_A_m2=math.ceil(tight*1.0002*100)/100, upper_no_margin_no_stack_A_m2=math.ceil(loose*1.0002*100)/100,
                             dual=q, tension_Pa=T, peak_Pa=max(c), impulse_N_m=d.impulse(c), top=top/K,
                             beyond_skin_nm=(reach(d, P, G, c, T, K) - DEEP)*1e9, far_face_pull_Pa=back, fade_pm=round(fade/PM), edge_lift_um=lift(d, c, T, s)))
    return rows


def lift(d, c, T, stack):
    """Width of the rim that the stack cannot press flat: moment of a one-sided skin about mid-plane."""
    if d.sides == 2:
        return 0.
    x = [v*PM for v in d.x] + [DEEP + d.fade, d.h]
    y = list(c) + [-T, -T]
    if not d.fade:
        x[-2:], y[-2:] = [DEEP, d.h], [-T, -T]
    M = sum((v - u)*w*(p + (q - p)*t)*(d.h/2 - u - (v - u)*t) for u, v, p, q in zip(x, x[1:], y, y[1:]) for t, w in gauss(3))
    return sqrt(2*M/stack)*1e6


def interp(x, knots, c):
    for u, v, p, q in zip(knots, knots[1:], c, c[1:]):
        if x <= v*PM:
            return p + (q - p)*(x/PM - u)/(v - u)
    return c[-1]


def reach(d, P, G, c, T, K):
    """Depth at which K meets the full toughness once a crack enters the core, which is in tension T."""
    def net(a):
        k, x = d.k, [v*PM for v in d.x]
        slope = [(q - p)/(v - u) for u, v, p, q in zip(x, x[1:], c, c[1:])]
        shield = c[0]*k.A(a) + sum((s - r)*k.B(u, a) for u, s, r in zip(x, slope, [0.] + slope))
        # below the skin: cancel the last slope, then fall to the core tension over the fade
        end, drop = x[-1], c[-1] + T
        fall = drop*k.W(end, a) if not d.fade else drop/d.fade*(k.B(end, a) - k.B(end + d.fade, a))
        return P*k.A(a) + G*k.B(0., a) - shield + slope[-1]*k.B(end, a) + fall
    return bisect(lambda a: net(a) - K, DEEP, min(2*DEEP, .5*d.h), 40)


# ------------------------------------------------------------------ pulses: one storage mode
def influx(x, y, z, z2):
    """Crack-wall current for applied current x and excess pressure y.  Currents in units of twice the
    exchange current, pressure in 2RT/V.  z is the ohmic drop to the working depth and z2 the series
    resistance of the crack itself, both over the kinetic resistance."""
    e = asinh(x) + z*x - y
    if not z2:
        return sinh(e)
    w = sinh(e/(1 + z2))
    for _ in range(60):
        dw = (asinh(w) + z2*w - e)/(1/sqrt(1 + w*w) + z2)
        w -= dw
        if abs(dw) < 1e-15*(1 + abs(w)):
            break
    return w


def one_mode(xb, D, r, share, n, z=0., z2=0., linear=False):
    """DC level, fast-pulse floor and critical period of a square wave.  share is the DC pressure over
    its blocked ceiling and fixes the drain y -> lam |y|^(n-1) y.  Period in units of the relaxation time."""
    x1, x2 = xb*(1 - (1 - D)*r)/D, xb*r
    f = (lambda x, y: ((1 + z)*x - y)/(1 + z2)) if linear else (lambda x, y: influx(x, y, z, z2))
    y0 = share*((1 + z)*xb if linear else asinh(xb) + z*xb)
    lam = f(xb, y0)/y0**n
    drain = lambda y: lam*abs(y)**(n - 1)*y
    on, off = (lambda y: f(x1, y) - drain(y)), (lambda y: f(x2, y) - drain(y))
    mean = lambda y: D*on(y) + (1 - D)*off(y)
    top = 5*abs(y0) + asinh(max(abs(x1), abs(x2))) + z*max(abs(x1), abs(x2))
    fast = bisect(lambda y: -mean(y), -top, top, 90)
    out = dict(x_mean=xb, duty=D, reverse=r, share=share, n=n, zeta=z, zeta_crack=z2, dc=y0, floor=fast, ratio=fast/y0,
               period=None)
    if mean(y0) >= -1e-13:
        return out                                # DC is at least as good at every period
    rest = bisect(lambda y: -off(y), -top, y0, 90)
    # integral over [m, y0] of mean/(on*off) vanishes at the critical orbit, substitution grades the lower end
    def area(m, g):
        a = m - rest
        L = log((y0 - rest)/a)
        return sum(w*L*(y - rest)*g(y) for i in range(6) for t, w in gauss(12)
                   for y in (rest + a*exp(L*(i + t)/6),))/6
    low = bisect(lambda v: area(rest + (fast - rest)*exp(-v), lambda y: -mean(y)/(on(y)*off(y))), 0., 40., 60)
    m = rest + (fast - rest)*exp(-low)
    out.update(low=m, period=area(m, lambda y: 1/on(y))/D)
    return out


def rule(zeta, D, r):
    """Small-signal sign rule for a blocked crack: a fast square wave lowers the peak when this is below 3."""
    return ((1 + zeta)**3 - 1)*(1 - r)*(1 - 2*D)/D


def moved(D, r):
    """Charge moved in both directions over charge stored."""
    return 1 - (1 - D)*r + (1 - D)*abs(r)


# ------------------------------------------------------------------ pulses: the whole crack
class Crack:
    """Pressure in n cells, currents on n wall cells and n+2 surface cells, half plane, 25 C, 5 MPa."""

    def __init__(self, se, n=12, um=10., hard=1., linear=False):
        self.n, m, mat, T = n, n + 2, MAT[se], 298.15
        self.lin, self.T, self.sig, self.asr = linear, T, 5., mat['asr']
        a = self.a = um*1e-6
        cE = a*1e6*(1 - mat['nu']**2)/mat['E']
        M, m0 = half_plane_weight()
        M = [c/m0 for c in M]
        W = lambda t: 2*sum(c*t**(2*k + 1)/(2*k + 1) for k, c in enumerate(M))
        H = lambda t: sum(c*t**(2*k - 1) for k, c in enumerate(M))
        s = self.s = [1 - (1 - (i/n)**2)**2 for i in range(n + 1)]
        self.mid, self.d = [(u + v)/2 for u, v in zip(s, s[1:])], [v - u for u, v in zip(s, s[1:])]

        def cells(z):
            w = [W(sqrt(max(0., 1 - min(x, z)/z))) for x in s]
            return [sqrt(z)*(p - q) for p, q in zip(w, w[1:])]
        self.k = cells(1.)
        self.face, self.store = [], [[0.]*n for _ in range(n)]
        for x in s[:-1]:                          # opening at the cell entrances
            row, lo = [0.]*n, x
            for hi in (c for c in s if c > x):
                for t, w in gauss(12):
                    z = lo + (hi - lo)*t*t
                    q = 2*t*w*(hi - lo)*H(sqrt(1 - x/z))/sqrt(z)*cE
                    row = [u + q*v for u, v in zip(row, cells(z))]
                lo = hi
            self.face.append(row)
        for u, v in zip(s, s[1:]):
            for t, w in gauss(12):
                q = cells(u + (v - u)*t*t)
                for i in range(n):
                    f = 2*t*w*(v - u)*q[i]*cE/self.d[i]
                    self.store[i] = [p + f*r for p, r in zip(self.store[i], q)]
        self.c1 = 3**((NCR + 1)/2)*creep(T, hard)/(NCR + 2)*F/(V*a)
        self.c2 = diffusion(T)*F/(R*T*a)
        f = [.06*expm1(i/m*log(1 + 2000/.06)) for i in range(m + 1)]
        g = lambda t: t*(log(abs(t)) - 1) if t else 0.
        same = lambda x, u, v: g(v - x) + g(v + x) - g(u - x) - g(u + x)
        p = lambda x, t: t*(log(x*x + t*t) - 2) + 2*x*atan(t/x)
        turn = lambda x, u, v: p(x, v) - p(x, u)
        c = a/(pi*mat['kappa'])
        self.ohm = a/mat['kappa']
        self.Z = [[c*(same if A == B else turn)(x, u, v) for B, e in ((0, s), (1, f)) for u, v in zip(e, e[1:])]
                  for A, pts in ((0, self.mid), (1, [(u + v)/2 for u, v in zip(f, f[1:])])) for x in pts]
        self.w = self.d + [v - u for u, v in zip(f, f[1:])]
        self.mem = {}

    def react(self, p, j, key):
        """Wall currents and their pressure derivative at applied current j."""
        n, N, vt = self.n, len(self.Z), 2*R*self.T/F
        x = self.mem.get(key) or [0.]*(N + 1)

        def eta(c):
            b = c*self.asr/vt
            return (self.asr*c, self.asr) if self.lin else (vt*asinh(b), self.asr/sqrt(1 + b*b))
        for it in range(60):
            A, r = [], []
            for i, z in enumerate(self.Z):
                e, de = eta(x[i] + (j if i >= n else 0.))
                drive = j*self.ohm*self.mid[i] - V*(p[i] - self.sig)*1e6/F if i < n else 0.
                r.append(x[N] + drive + dot(z, x) - e)
                q = list(z)
                q[i] -= de
                A.append(q + [1.])
            r.append(dot(self.w, x))
            A.append(self.w + [0.])
            if it and max(map(abs, r[:-1])) < 1e-13:
                break
            dx = solve(A, [[-v] for v in r])
            step = min(1., 3e3/max(1e-9, max(abs(v[0]) for v in dx[:-1])))
            x = [u + step*v[0] for u, v in zip(x, dx)]
        else:
            raise RuntimeError('wall currents did not converge')
        self.mem[key] = x
        return x[:n], solve(A, [[V*1e6/F if k == i else 0. for k in range(n)] for i in range(N + 1)])[:n]

    def drain(self, p):
        n, q, dq = self.n, [0.]*(self.n + 1), [[0.]*self.n for _ in range(self.n + 1)]
        for i in range(n):
            w = .01*self.a + dot(self.face[i], p)
            h = 1e6/self.a/(self.mid[i] - (self.mid[i - 1] if i else 0.))
            g = (p[i] - (p[i - 1] if i else self.sig))*h
            a, b = self.c1*abs(g)**(NCR - 1)*w**(NCR + 2), self.c2*w
            q[i] = (a + b)*g
            dq[i] = [((NCR + 2)*a + b)*g/w*v for v in self.face[i]]
            dq[i][i] += (NCR*a + b)*h
            if i:
                dq[i][i - 1] -= (NCR*a + b)*h
        return q, dq

    def settle(self, p, phases, dt=None):
        """Balance drain against the time-averaged influx of the given (fraction, current) phases with the
        pressure frozen: steady state for one phase, the zero-period limit for several.  dt adds storage."""
        n, old = self.n, p
        for _ in range(80):
            q, dq = self.drain(p)
            r = [u - v for u, v in zip(q, q[1:])]
            A = [[u - v for u, v in zip(s, t)] for s, t in zip(dq, dq[1:])]
            for key, (part, j) in enumerate(phases):
                c, J = self.react(p, j, (key, round(j, 9)))
                for i in range(n):
                    r[i] -= part*self.d[i]*c[i]
                    A[i] = [u - part*self.d[i]*v for u, v in zip(A[i], J[i])]
            if dt:
                for i in range(n):
                    z = F/(V*dt)*self.d[i]
                    r[i] += z*dot(self.store[i], [u - v for u, v in zip(p, old)])
                    A[i] = [u + z*v for u, v in zip(A[i], self.store[i])]
            dx = [v[0] for v in solve(A, [[-v] for v in r])]
            m = max(map(abs, dx))
            p = [u + min(1., 60/max(m, 1e-30))*v for u, v in zip(p, dx)]
            if m < 1e-9*max(map(abs, p)):
                return p
        raise RuntimeError('pressure did not converge')

    def K(self, p):
        return sqrt(self.a)*dot(self.k, p)        # MPa sqrt(m)

    def steady(self, j):
        return self.settle([self.sig + 1 + .1*i for i in range(self.n)], [(1., j)])

    def cycle(self, p, phases, period, steps):
        """Peak K and pressure in the periodic state, implicit Euler with Anderson mixing between cycles."""
        hist = []
        for _ in range(90):
            start, peak = p, -1e9
            for part, j in phases:
                for _ in range(steps):
                    p = self.settle(p, [(1., j)], part*period/steps)
                    peak = max(peak, self.K(p))
            gap = [u - v for u, v in zip(p, start)]
            if max(map(abs, gap)) < 1e-6*max(map(abs, p)):
                return peak, p
            end = p
            if hist:
                D = [[u - v for u, v in zip(g, gap)] for g, _ in hist]
                big = max(dot(v, v) for v in D)
                mix = solve([[dot(u, v) + (i == k)*big*1e-12 for k, v in enumerate(D)] for i, u in enumerate(D)],
                            [[-dot(v, gap)] for v in D])
                for (c,), (_, o) in zip(mix, hist):
                    p = [u + c*(v - w) for u, v, w in zip(p, o, end)]
            hist = (hist + [(gap, end)])[-6:]
        raise RuntimeError('no periodic state')


def phases(j, D, r):
    return [(D, j*(1 - (1 - D)*r)/D), (1 - D, j*r)]


SPECIMEN = {'LPSCl': (7.5, 1.), 'LLZO': (53.97, 10.)}      # mean current A/m2 and flow-stress multiplier
WAVES = ((.1, -.5), (.1, 0.), (.2, -1.), (.5, 0.), (.5, -1.), (.8, -3.), (.9, 0.), (.9, -1.), (.9, -3.), (.9, -5.), (.95, -4.), (.95, -10.))
DEPTH_WEIGHT = .60887                             # m1/m0, load-weighted depth over crack depth


def field_job(job):
    kind, se, arg = job
    j, hard = SPECIMEN[se]
    if kind == 'fast':                            # zero-period limit on two grids, both kinetic laws
        out = []
        cr = {(n, lin): Crack(se, n, hard=hard, linear=lin) for n in (10, 16) for lin in (False, True)}
        dc = {k: c.steady(j) for k, c in cr.items()}
        for D, r in arg:
            v = {k: c.K(c.settle(dc[k], phases(j, D, r)))/c.K(dc[k]) for k, c in cr.items()}
            zeta = DEPTH_WEIGHT*cr[16, False].ohm/cr[16, False].asr
            out.append(dict(material=se, duty=D, reverse=r, zeta=zeta, rule=rule(zeta, D, r), charge_moved=moved(D, r), K_dc=cr[16, False].K(dc[16, False]),
                            ratio_10=v[10, False], ratio=v[16, False], linear=v[16, True]))
        return out
    if kind == 'period':                          # finite period, implicit steps
        D, r, period, lin, n, steps = arg
        c = Crack(se, n, hard=hard, linear=lin)
        dc = c.steady(j)
        ph = phases(j, D, r)
        return dict(material=se, duty=D, reverse=r, period_s=period, linear=lin, cells=n, steps=steps,
                    peak=c.cycle(c.settle(dc, ph), ph, period, steps)[0]/c.K(dc))
    if kind == 'critical':                        # period at which the peak equals DC
        D, r = arg
        c = Crack(se, 10, hard=hard)
        dc = c.steady(j)
        ph = phases(j, D, r)
        p = c.settle(dc, ph)
        lo = 0., c.K(p)/c.K(dc) - 1               # false position from the zero-period limit
        t = .12
        for _ in range(8):
            peak, p = c.cycle(p, ph, t, 10)
            f = peak/c.K(dc) - 1
            if abs(f) < 1e-4:
                break
            if f < 0:
                lo, t = (t, f), (2*t if lo[0] == 0. else t - f*(t - lo[0])/(f - lo[1]))
            else:
                t = lo[0] - lo[1]*(t - lo[0])/(f - lo[1])
        need(abs(f) < 1e-3, 'critical period')
        xb = 7.5*5e-4*F/(2*R*298.15)
        return dict(material=se, duty=D, reverse=r, period_s=t, one_mode=one_mode(xb, D, r, .9, NCR)['period'])
    D, r = arg                                    # mean current that restores the DC intensity
    c = Crack(se, 12, hard=hard)
    dc = c.steady(j)
    want = c.K(dc)
    lift = bisect(lambda q: c.K(c.settle(dc, phases(j*q, D, r))) - want, .7, 1.6, 26)
    return dict(material=se, duty=D, reverse=r, current_gain=lift - 1, charge_moved=moved(D, r))


PERIODS = [('LPSCl', (.1, -.5, T, lin, 10, 12)) for T in (.01, .1, .3, 1.) for lin in (False, True)] + \
          [('LPSCl', (.1, -.5, .1, False, 16, 24))] + [('LLZO', (.9, -5., T, False, 10, 12)) for T in (.001, .01, .1)] + \
          [('LLZO', (.1, -.5, .001, False, 10, 12))]


CRITICAL = ((.1, -.5), (.1, 0.), (.2, -1.), (.9, -5.))


def one_mode_table():
    """Critical period against creep exponent, duty and reverse ratio for the LPSCl specimen."""
    xb = 7.5*5e-4*F/(2*R*298.15)
    out = [one_mode(xb, D, r, .9, n) for n in (1., 3., 6.6, 10.) for D, r in ((.1, -.5), (.1, 0.), (.5, -1.), (.9, -5.))]
    out += [one_mode(xb, .1, -.5, s, 6.6) for s in (.3, .6, .99)]
    return out + [one_mode(xb, .1, -.5, .9, n, linear=True) for n in (1., 6.6)]


def ceilings():
    """Largest pressure reduction of any waveform with a given ratio of charge moved to charge stored."""
    out = []
    for se, j in (('LPSCl', 7.5), ('LPSCl', 50.), ('LLZO', 50.)):
        x = j*MAT[se]['asr']*F/(2*R*298.15)
        for rho in (1., 1.5, 2., 3.):
            out.append(dict(material=se, j_mA_cm2=j/10, x_mean=x, charge_moved=rho, ceiling=1 - atanh(x/(1 + rho*x))/asinh(x)))
    return out


# ------------------------------------------------------------------ stripping diagnosis
def stripping():
    T, obs = 298.15, {3: .2, 7: 1.}
    j = {p: strip(T, p*1e6)/10 for p in obs}
    fac = {p: obs[p]/j[p] for p in obs}
    slope = lambda f: log(f(7e6)/f(3e6))/log(7/3)
    sens = {}
    for name, kw in (('diffusivity', 'D'), ('dislocation coefficient', 'alpha'), ('void radius', 'r'), ('lithium thickness', 'L'),
                     ('initial dislocation density', 'rho0'), ('creep closure', 'close')):
        base = dict(D=1., alpha=.3, r=1e-6, L=30e-6, rho0=1e10, close=1.)[kw]
        sens[name] = [(log(strip(T, p*1e6, **{kw: base*1.001})) - log(strip(T, p*1e6, **{kw: base*.999})))/log(1.001/.999) for p in obs]
    sens['contact area'] = [1., 1.]
    both = 1 + 250*exp(-16736/(R*T))
    return dict(calculated=j, measured=obs, excess={p: 1/v - 1 for p, v in fac.items()}, factor=fac,
                closure_share={p: strip_parts(T, p*1e6)[1]/strip(T, p*1e6) for p in obs},
                predict_7_from_3=fac[3]*j[7], predict_3_from_7=fac[7]*j[3],
                exponent=dict(measured=log(5)/log(7/3), diffusion_and_sinks=slope(lambda s: strip(T, s)),
                              creep_closure=slope(lambda s: strip_parts(T, s)[1]),
                              times_plastic_contact_area=slope(lambda s: strip(T, s)*s)),
                series_limit_needed={p: 1/(1/obs[p] - 1/j[p]) for p in obs},
                rounding={3: [.15/j[3], .25/j[3]], 7: [.95/j[7], 1.05/j[7]]},
                second_diffusion_term=both, factor_with_second_term={p: obs[p]/(strip(T, p*1e6, D=both)/10) for p in obs},
                sensitivity=sens, stack_MPa={str(q): [stack_for(10*q, 1.)/1e6, stack_for(10*q)/1e6] for q in (1, 2, 5, 10)},
                plating_check=plating_depth())


def plating_depth():
    """Half-plane flaw depth that reproduces the reported plating limit of 2.0 mA/cm2, and the pressure effect."""
    m0, m1 = (moment(v) for v in opening(0., 18, [lambda s: 1., lambda s: s], 'free')[0])
    def K(a, j, s):
        P, G = line('LPSCl', False, j, s, 298.15)
        return sqrt(a)*(m0*P + m1*G*a)
    a = bisect(lambda a: K(a, 20., 3e6) - .23e6, 1e-8, 1e-4)
    return dict(depth_um=a*1e6, current_at_7MPa=bisect(lambda j: K(a, j, 7e6) - .23e6, 0., 100.)/10)


# ------------------------------------------------------------------ thickness factors
def thickness():
    """Uniform and ramp factors against thickness, both far-face conditions, and the load-weighted factor."""
    ref = [moment(v) for v in opening(0., 18, [lambda s: 1., lambda s: s], 'free')[0]]
    rows = []
    for al in (.005, .01, .02, .05, .1, .15, .2, .25, .3, .35, .4, .45, .5):
        row = dict(a_over_h=al)
        for back in ('free', 'flat'):
            m = [moment(v) for v in opening(al, 18, [lambda s: 1., lambda s: s], back)[0]]
            row[back] = dict(Y=m[0]/sqrt(pi), uniform=m[0]/ref[0], ramp=m[1]/ref[1], Y_bend=(m[0] - 2*al*m[1])/sqrt(pi))
            for se in MAT:                        # 5 mA/cm2, 20 C, bare, h = 0.1 mm
                P, G = line(se, False, 50., stack_for(50.))
                a = al*1e-4
                row[back][se] = (m[0]*P + m[1]*G*a)/(ref[0]*P + ref[1]*G*a)
        t = pi*al/2
        row['tada'] = sqrt(tan(t)/t)*(.752 + 2.02*al + .37*(1 - sin1(t))**3)/cos(t)
        rows.append(row)
    return dict(m0=ref[0], m1=ref[1], rows=rows)


def sin1(t):
    return math.sin(t)


def bare_limits():
    """Current at which an unprotected 20 um flaw reaches full toughness, by thickness and far-face condition."""
    out = []
    for h in (50e-6, 100e-6, 200e-6, None):
        for back in ('free', 'flat') if h else ('free',):
            m = [moment(v) for v in opening(DEEP/h if h else 0., 14, [lambda s: 1., lambda s: s], back)[0]]
            for se in MAT:
                for contact in (False, True):
                    def f(j):
                        P, G = line(se, contact, j, stack_for(j))
                        return sqrt(DEEP)*(m[0]*P + m[1]*G*DEEP) - MAT[se]['KIc']
                    out.append(dict(h_um=round(h*1e6) if h else None, back=back, material=se,
                                    contact='1 ohm cm2' if contact else 'bare', j_mA_cm2=bisect(f, 0., 1000.)/10))
    return out


CASES = [(h, c, 0.) for h in (100e-6, 50e-6, 200e-6) for c in ('mirrored', 'one-sided, held flat')] + \
        [(100e-6, 'mirrored, held flat', 0.)] + [(100e-6, c, 5e-6) for c in CONFIG]


def task(job):
    kind, arg = job
    if kind == 'table':
        return kernel_table(arg)
    if kind == 'buried':
        h = arg
        full = min(DEEP, h - 2*DEEP)
        return math.ceil(buried_factor(h, DEEP, h - DEEP, full)*1.002*1e4)/1e4
    if kind == 'certify':
        return certify(arg)
    if kind == 'field':
        return field_job(arg)
    return dict(one_mode=one_mode_table, ceilings=ceilings, stripping=stripping, thickness=thickness, bare=bare_limits)[kind]()


def clean(v):
    """Floats to ten significant digits so the file does not depend on the last bit."""
    if isinstance(v, float):
        return float('%.10g' % v)
    if isinstance(v, dict):
        return {str(k): clean(w) for k, w in v.items()}
    if isinstance(v, (list, tuple)):
        return [clean(w) for w in v]
    return v


def main():
    ctx = multiprocessing.get_context('spawn')
    with ctx.Pool(4) as pool:
        first = [('table', 'free'), ('table', 'flat')] + [('buried', h) for h in (50e-6, 100e-6, 200e-6)]
        rest = [(k, None) for k in ('one_mode', 'ceilings', 'stripping', 'thickness', 'bare')]
        fields = [('fast', se, WAVES) for se in SPECIMEN] + [('period', se, a) for se, a in PERIODS] + \
                 [('gain', se, w) for se, w in (('LPSCl', (.1, -.5)), ('LPSCl', (.2, -1.)), ('LLZO', (.9, -5.)), ('LLZO', (.95, -4.)), ('LLZO', (.95, -10.)))] + \
                 [('critical', 'LPSCl', w) for w in CRITICAL]
        slow = pool.map_async(task, [('field', f) for f in fields] + rest, chunksize=1)
        head = pool.map(task, first, chunksize=1)
        tables, buried = dict(free=head[0], flat=head[1]), dict(zip((50, 100, 200), head[2:]))
        jobs = [('certify', (tables, h, c, buried[round(h*1e6)], fade)) for h, c, fade in CASES]
        designs = [r for rows in pool.map(task, jobs, chunksize=1) for r in rows]
        slow = slow.get()
    n = len(fields)
    field = slow[:n]
    out = dict(constants=dict(margin='1/10', kernel_allowance='3/10000', depth_pm=round(DEEP/PM), table_scale=10**12,
                              knots_per_unit=200, calibration=CAL),
               kernel=tables, buried_factor=buried, designs=designs,
               fast=field[0] + field[1], periods=field[2:2 + len(PERIODS)],
               current_gain=field[2 + len(PERIODS):-len(CRITICAL)], critical=field[-len(CRITICAL):],
               **dict(zip(('one_mode', 'ceilings', 'stripping', 'thickness', 'bare_limits'), slow[n:])))
    (HERE/'r3_certificates.json').write_text(json.dumps(clean(out), separators=(',', ':')) + '\n')
    for d in designs:
        print('%3d um %-21s fade %d %-5s %-9s  %6.2f .. %6.2f mA/cm2 (no margin, no stack %6.2f)  core %5.1f/%5.1f  peak %4.0f MPa' % (
            d['h_um'], d['layout'], d['fade_pm']/1e6, d['material'], d['contact'], d['j_A_m2']/10, d['upper_A_m2']/10,
            d['upper_no_margin_no_stack_A_m2']/10, d['tension_Pa']/1e6, d['cap_Pa']/1e6, d['peak_Pa']/1e6))
    return 0


if __name__ == '__main__':
    sys.exit(main())
