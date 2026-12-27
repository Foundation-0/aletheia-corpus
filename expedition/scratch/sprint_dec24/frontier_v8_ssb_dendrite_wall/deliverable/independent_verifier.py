#!/usr/bin/env python3
"""Second implementation of every check behind the results.  It reads results.json and profiles.json and
imports nothing from the solver.

Different methods are used wherever that was possible:
  elasticity   Gauss-Chebyshev quadrature of the edge-crack integral equation, and Rice's weight function from
               the opening under uniform load (the solver inverts a Legendre product rule)
  charge       potentials rebuilt by adaptive quadrature from splines of the reported currents
  flow         the flow law is inverted for dp/dx and integrated from the mouth (the solver never does this)
  skins        a linear program finds the least impulse (the solver uses an integral equation)
  stripping    closed form against a general boundary-value solver
Then 16 corrupted inputs are fed to the same checks, and each must be rejected by the check aimed at it.
"""
import argparse
import copy
import json
import math
import os
from pathlib import Path

for _k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_k, '1')

import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_bvp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, linprog

FARADAY, GAS, V_LI, N_CREEP = 96485.33212, 8.314462618, 1.30e-5, 6.6


class Rejected(RuntimeError):
    pass


def demand_that(ok, name, detail=''):
    if not ok:
        raise Rejected(f'{name}: {detail}')


# ------------------------------------------------------------------ inputs, retyped from README.md
SOLIDS = {'LLZO': (150e9, 0.26, 1.0e6, 0.05, 2.0e-4), 'LPSCl': (22e9, 0.33, 0.23e6, 0.25, 5.0e-4)}
EA = 33.8e3


def warm(T):
    return math.exp(EA/GAS*(1/T - 1/298.15))       # resistances scale up by this factor in the cold


def creep_rate(T, harden):
    return math.exp(-37e3/(GAS*T))/(3.0e5*harden)**N_CREEP


def diffusivity(T):
    return 3.8e-6*math.exp(-12*4184/(GAS*T))


def overpotential(j, i0, T):
    return 2*GAS*T/FARADAY*math.asinh(0.5*j/i0)


# ------------------------------------------------------------------ edge crack by Gauss-Chebyshev
class EdgeCrack:
    """Unit depth, unit modulus.  Slope of the full opening = g(r)/sqrt(1-r^2), x = (1+r)/2, g(-1) = 0."""

    def __init__(self, n=240):
        i, k = np.arange(1, n + 1), np.arange(1, n)
        self.th = (2*i - 1)*math.pi/(2*n)
        r, q = np.cos(self.th), np.cos(k*math.pi/n)
        t, x = (1 + r)/2, (1 + q)/2
        X, S = x[:, None], x[:, None] + t
        kern = 0.5*(1/(t - X) - 1/S + 6*X/S**2 - 4*X**2/S**3)
        M = np.vstack([kern/(4*n), self._end(n, i, -1)])
        self.x, self.n = x, n
        self.inv = np.linalg.inv(M)[:, :-1]          # minus face pressure at x -> g
        self.k = math.sqrt(2*math.pi)/8*(self._end(n, i, 1) @ self.inv)
        m = np.arange(n)
        self.coef = 2/n*np.cos(np.outer(m, self.th)) @ self.inv
        self.coef[0] *= 0.5
        self.m0, self.m1 = float(self.k.sum()), float(self.k @ x)
        t = 0.5*(1 + np.cos((np.arange(40) + 0.5)*math.pi/40))
        self.h = np.polynomial.Chebyshev.fit(t, self._rice(t), 39, domain=[0, 1])

    @staticmethod
    def _end(n, i, side):
        """Interpolation of g to r = side from the Chebyshev nodes."""
        ang = (2*i - 1)*math.pi/(4*n)
        if side > 0:
            return np.sin((2*n - 1)*ang)/np.sin(ang)/n
        return (np.sin((2*n - 1)*ang)/np.sin(ang)/n)[::-1]

    def _rice(self, t):
        """2 t h at s = 1-t^2 with h = (E'/K) du/da for uniform load, so that K = sqrt(a) int_0^1 (2 t h) load dt."""
        c, s = self.coef.sum(1), 1 - t*t
        th = np.arccos(2*s - 1)
        m = np.arange(1, self.n)
        u = 0.25*(c[0]*th + np.sin(np.outer(th, m)) @ (c[1:]/m))
        return 2/self.m0*(t*u + np.sqrt(s)*(np.cos(np.outer(th, np.arange(self.n))) @ c)/4)

    def K(self, a, load):
        return math.sqrt(a)*float(self.k @ load(a*self.x))

    def hat_row(self, a, knots):
        """K at depth a from a unit hat function on each knot (loads that are linear between knots)."""
        z, wz = np.polynomial.legendre.leggauss(8)
        cut = np.r_[knots[knots < a], a]
        t = np.sqrt(np.maximum(1 - cut/a, 0))
        mid, half = 0.5*(t[1:] + t[:-1])[:, None], 0.5*(t[:-1] - t[1:])[:, None]
        tt = mid + half*z
        y, w = a*(1 - tt*tt), half*wz*self.h(tt)*math.sqrt(a)
        out, i = np.zeros(len(knots)), np.arange(len(cut) - 1)
        full = np.r_[knots, 2*knots[-1]]
        lam = (y - full[i][:, None])/(full[i + 1] - full[i])[:, None]
        inside = i + 1 < len(knots)
        np.add.at(out, i, (w*np.where(inside[:, None], 1 - lam, 0)).sum(1))
        np.add.at(out, i[inside] + 1, (w*lam).sum(1)[inside])
        return out

    def half_opening(self, a, load, Ep, x):
        c = self.coef @ load(a*self.x)
        th = np.arccos(np.clip(2*np.asarray(x)/a - 1, -1, 1))
        m = np.arange(1, self.n)
        return 0.5*a/Ep*0.5*(c[0]*th + np.sin(np.outer(th, m)) @ (c[1:]/m))


CRACK, KINKED = EdgeCrack(), EdgeCrack(900)       # the finer one is only for openings under kinked skins


# ------------------------------------------------------------------ checks on one solved flaw
class Profile:
    def __init__(self, d):
        self.d, c = d, d['case']
        self.c, self.a, self.j = c, c['a'], d['j']
        o = np.argsort(d['x'])
        self.x = np.array(d['x'])[o]
        for k in ('p', 'w', 'jn', 'phiw'):
            setattr(self, k, np.array(d[k])[o])
        self.t = np.sqrt(1 - self.x/self.a)
        f = np.argsort(d['sf'])
        self.y, self.je, self.phif = (np.array(d[k])[f] for k in ('sf', 'je', 'phif'))
        self.L = 4*self.a
        self.v = self.y/(self.L + self.y)
        self.jn_t = CubicSpline(self.t[::-1], self.jn[::-1])
        self.je_v = CubicSpline(self.v, self.je/(1 - self.v)**2)      # finite at both ends
        self.p_t = CubicSpline(np.r_[self.t[::-1], 1.0], np.r_[self.p[::-1], c['sigma']])

    def skin(self, x):
        s = self.d['skin']
        return np.zeros_like(x) if s is None else np.interp(x, s[0], s[1])

    def skin_K(self):
        s = self.d['skin']
        return 0.0 if s is None else Skin(*s).K(self.a)

    def far(self):
        c = self.c
        return V_LI*c['sigma']/FARADAY + overpotential(self.j, c['i0'], c['T']) + c['R_surf']*self.j

    def currents(self):
        inside = quad(lambda t: self.jn_t(t)*2*self.a*t, 0, 1, limit=200, epsabs=0, epsrel=1e-9)[0]
        flat = quad(lambda v: self.je_v(v)*self.L, 0, 1, limit=200, epsabs=0, epsrel=1e-9)[0]
        return inside, flat

    def potential(self, x=0.0, y=0.0):
        """Far field plus the logarithmic field of every reported current, at one boundary point."""
        def wall(t):
            s = self.a*(1 - t*t)
            r2 = abs(x*x - s*s) if y == 0 else y*y + s*s
            return self.jn_t(t)*2*self.a*t*math.log(max(r2, 1e-40)/self.a**2)

        def flat(v):
            s = self.L*v/(1 - v)
            r2 = x*x + s*s if y == 0 else abs(y*y - s*s)
            return self.je_v(v)*self.L*math.log(max(r2, 1e-40)/self.a**2)
        tx = math.sqrt(1 - x/self.a)
        pw = [tx] if 0 < tx < 1 else None
        pf = [y/(self.L + y)] if y > 0 else None
        I = quad(wall, 0, 1, points=pw, limit=200, epsrel=1e-8, epsabs=0)[0]
        I += quad(flat, 0, 1 - 1e-12, points=pf, limit=200, epsrel=1e-8, epsabs=0)[0]
        return self.far() + self.j*x/self.c['kappa'] + I/(math.pi*self.c['kappa'])

    def outflow(self, x):
        """Volume flux towards the mouth, half width, from the plated charge below x."""
        S = CubicSpline(self.t[::-1], (self.jn*2*self.a*self.t)[::-1]).antiderivative()
        return V_LI/FARADAY*(S(np.sqrt(1 - x/self.a)) - S(0.0))

    def pressure_from_flow(self):
        c, n = self.c, N_CREEP
        w = CubicSpline(np.r_[self.t[::-1], 1.0], np.r_[self.w[::-1], self.w[0]])

        def gradient(x):
            q, ww = max(float(self.outflow(x)), 0.0), float(w(math.sqrt(1 - x/self.a)))
            c1 = 3**((n + 1)/2)*c['A']*ww**(n + 2)/(n + 2)
            c2 = ww*c['D']*V_LI/(GAS*c['T'])
            if q == 0:
                return 0.0
            hi = min((q/c1)**(1/n), q/c2)
            return brentq(lambda g: c1*g**n + c2*g - q, 0, hi*(1 + 1e-12), xtol=hi*1e-13)
        z, wz = np.polynomial.legendre.leggauss(6)
        edges = np.r_[0.0, self.x]
        out, tot = [], c['sigma']
        for lo, hi in zip(edges[:-1], edges[1:]):
            tot += sum(0.5*(hi - lo)*b*gradient(lo + 0.5*(hi - lo)*(1 + s)) for s, b in zip(z, wz))
            out.append(tot)
        return np.array(out)


def check_profile(d):
    """Runs every law on one solved flaw.  Returns the worst relative error of each."""
    P, out = Profile(d), {}
    c, a = P.c, P.a
    ohm = P.j*a/c['kappa'] + P.far()

    q = P.outflow(P.x)
    out['dissipation'] = float(np.sum(0.5*(q[1:] + q[:-1])*np.diff(P.p)))       # W per metre, half width
    demand_that(out['dissipation'] > 0, 'dissipation', out['dissipation'])

    inside, flat = P.currents()
    out['charge'] = abs(inside + flat)/abs(inside)
    demand_that(out['charge'] < 2e-3, 'charge', out['charge'])

    drive = P.phiw - V_LI*P.p/FARADAY - c['R_wall']*P.jn
    bv = 2*c['i0']*np.sinh(FARADAY*drive/(2*GAS*c['T']))
    out['kinetics'] = float(np.abs(bv - P.jn).max()/P.j)
    demand_that(out['kinetics'] < 1e-6, 'kinetics', out['kinetics'])

    idx = np.linspace(0, len(P.x) - 1, 9).astype(int)
    e = [abs(P.potential(x=P.x[i]) - P.phiw[i]) for i in idx]
    e += [abs(P.potential(y=P.y[i]) - P.phif[i]) for i in (4, 12, 20)]
    out['potential'] = float(max(e)/ohm)
    demand_that(out['potential'] < 2e-3, 'potential', out['potential'])

    out['mass'] = float(np.abs(P.pressure_from_flow() - P.p).max()/P.p.max())
    demand_that(out['mass'] < 5e-3, 'mass', out['mass'])

    K = CRACK.K(a, lambda x: P.p_t(np.sqrt(1 - x/a))) - P.skin_K()
    out['toughness'] = abs(K/c['KIc'] - 1)
    demand_that(out['toughness'] < 1e-3 and abs(K/d['K'] - 1) < 1e-3, 'toughness', K)

    net = lambda x: P.p_t(np.sqrt(1 - x/a)) - P.skin(x)
    u = (CRACK if d['skin'] is None else KINKED).half_opening(a, net, c['Ep'], P.x)
    out['opening'] = float(np.abs(c['w0'] + u - P.w).max()/P.w.max())
    demand_that(out['opening'] < 1e-3, 'opening', out['opening'])

    line = P.far() + P.j*P.x/c['kappa']
    out['ceiling'] = float((V_LI*P.p/FARADAY/line).max())
    demand_that(out['ceiling'] <= 1 and (P.phiw <= line*(1 + 1e-6)).all(), 'ceiling', out['ceiling'])
    return out


# ------------------------------------------------------------------ stripping and designs
def strip_limit(T_C, sigma, r_void=1e-6):
    T = T_C + 273.15
    b, G, alpha, taylor, rho0, gamma, f_void, L = 3.04e-10, 3.4e9, 0.3, 3.06, 1e10, 0.5, 1e-3, 30e-6
    push = sigma + 2*gamma/r_void
    k = math.sqrt(rho0 + (sigma/(alpha*taylor*G*b))**2)
    close = f_void*r_void*creep_rate(T, 1.0)*(1.5*push/N_CREEP)**N_CREEP
    excess = math.expm1(push*V_LI/(GAS*T))
    return dict(j=FARADAY/V_LI*(diffusivity(T)*k*math.tanh(k*L)*excess + close), k=k, L=L, excess=excess, close=close,
                D=diffusivity(T))


def strip_numeric(T_C, sigma):
    """Surface vacancy excess at the claimed limit from a general boundary-value solver."""
    s = strip_limit(T_C, sigma)
    kL = s['k']*s['L']
    flux = (V_LI*s['j']/FARADAY - s['close'])*s['L']/s['D']
    z = np.linspace(0, 1, 60)**2
    sol = solve_bvp(lambda x, y: np.vstack([y[1], kL**2*y[0]]), lambda p, q: np.array([p[1] + flux, q[1]]),
                    z, np.vstack([np.exp(-kL*z), -kL*np.exp(-kL*z)])*s['excess'], tol=1e-8, max_nodes=20000)
    demand_that(sol.success, 'stripping', 'solver')
    return sol.y[0, 0]/s['excess'] - 1


class Skin:
    def __init__(self, x, s):
        self.x, self.s = np.array(x), np.array(s)

    def __call__(self, y):
        return np.interp(y, self.x, self.s)

    def K(self, a):
        return float(CRACK.hat_row(a, self.x) @ self.s)


def flaw_case(name, se, T_C, a, skins):
    E, nu, KIc, kappa, asr = SOLIDS[se]
    T = T_C + 273.15
    up = warm(T)
    c = dict(T=T, a=a, KIc=KIc, kappa=kappa/up, asr=asr*up, R=0.0, skin=None)
    if name.startswith('cap'):
        c['asr'] = 1.0e-4*up
    if name == 'soft_interlayer':
        c['R'] = 5e-4*up
    if name.startswith('cap_load') or name == 'load_line_skin':
        c['skin'] = skins[se, name]
    if name == 'step_skin':
        s = skins[se, 'load_line_skin']
        level = float(np.sum(0.5*(s.s[1:] + s.s[:-1])*np.diff(s.x)))/s.x[-1]
        c['skin'] = Skin([0, s.x[-1]], [level, level])
    c['i0'] = GAS*T/(FARADAY*c['asr'])
    return c


def guaranteed(c, sigma):
    """Current whose load line just reaches K_Ic."""
    a = c['a']
    shield = 0.0 if c['skin'] is None else c['skin'].K(a)

    def f(j):
        head = sigma + FARADAY/V_LI*(overpotential(j, c['i0'], c['T']) + c['R']*j)
        return math.sqrt(a)*(CRACK.m0*head + CRACK.m1*FARADAY/V_LI*j*a/c['kappa']) - shield - c['KIc']
    return 0.0 if f(0) >= 0 else brentq(f, 0, 1e5, xtol=1e-10)


# ------------------------------------------------------------------ closed-form bounds
def lower_from_creep(c, sigma, w0, A):
    n, a = N_CREEP, c['a']
    x, g = CRACK.x, 0
    g = float(CRACK.k @ (n/(n + 1)*(1 - (1 - x)**((n + 1)/n))))
    room = c['KIc'] - CRACK.m0*math.sqrt(a)*sigma
    if room <= 0:
        return 0.0
    tip = 3**((n + 1)/2)*A*w0**(n + 2)*(room/(g*a**1.5))**n/((n + 2)*(V_LI/FARADAY)*a)
    f = lambda lj: 2*math.asinh(tip/(2*c['i0'])) - FARADAY/(GAS*c['T'])*(overpotential(math.exp(lj), c['i0'], c['T'])
                                                                       + math.exp(lj)*a/c['kappa'])
    return math.exp(brentq(f, -200, math.log(tip) + 1e-9, xtol=1e-12))


def fractures(c, sigma, w0, A, D, Ep, j):
    """True when a uniform wall potential must drive K past K_Ic at current j."""
    n, a, T = N_CREEP, c['a'], c['T']
    PR = c['KIc']/(CRACK.m0*math.sqrt(a))
    cap = sigma + FARADAY/V_LI*overpotential(j, c['i0'], T)
    if cap <= PR:
        return False
    wide = w0 + 2.92*cap*a/Ep + 2e-9
    m = min(2*c['i0']*math.sinh((cap - PR)*V_LI/(2*GAS*T))/j, 1.0)
    c1, c2 = 3**((n + 1)/2)*A*wide**(n + 2)/(n + 2), wide*D*V_LI/(GAS*T)

    def g(s):
        q = V_LI/FARADAY*j*a*(m - s)
        return 0.0 if q <= 0 else brentq(lambda y: c1*y**n + c2*y - q, 0, min((q/c1)**(1/n), q/c2)*(1 + 1e-12))
    z, w = np.polynomial.legendre.leggauss(30)
    y = 0.5*(z + 1)
    return sigma + a*sum(0.5*b*2*t*m*(1 - m*(1 - t*t))*g(m*(1 - t*t)) for t, b in zip(y, w)) > PR


def check_bounds(rows):
    worst, tight = 0.0, []
    for r in rows:
        E, nu, KIc, kappa, asr = SOLIDS[r['se']]
        T, a, w0, sigma = r['T'], r['a']*1e-6, r['w0']*1e-9, r['sigma']*1e6
        up = warm(T)
        c = dict(T=T, a=a, KIc=KIc, kappa=1e4 if r['uniform'] else kappa/up, asr=asr*up, R=0.0, skin=None)
        c['i0'] = GAS*T/(FARADAY*c['asr'])
        A = creep_rate(T, r['harden'])
        lo, cr = guaranteed(c, sigma)/10, lower_from_creep(c, sigma, w0, A)/10
        worst = max(worst, abs(lo/r['floor'] - 1), abs(cr/r['creep'] - 1))
        ccd = math.inf if r['ccd'] is None else r['ccd']
        demand_that(worst < 1e-4, 'bounds', f'recomputed bound differs {r}')
        demand_that(max(lo, cr) <= ccd*(1 + 1e-6), 'bounds', f'lower {r}')
        if r['uniform'] and r['upper'] is not None:
            up_j, args = r['upper']*10, (c, sigma, w0, A, diffusivity(T), E/(1 - nu**2))
            demand_that(fractures(*args, up_j*1.002) and not fractures(*args, up_j*0.998), 'bounds', f'upper {r}')
            demand_that(ccd <= r['upper']*(1 + 1e-6), 'bounds', f'above upper {r}')
            tight.append(r['upper']/max(lo, cr))
    return dict(recomputed=worst, flaws=len(rows), widest_bracket=max(tight), tightest_bracket=min(tight))


# ------------------------------------------------------------------ residual stress
def least_impulse(k, m=70):
    """Linear program: piecewise-linear compression, shielding required at 160 depths, least area."""
    E, nu, KIc, kappa, asr = SOLIDS[k['se']]
    T, d = 293.15, k['depth']*1e-6
    up = warm(T)
    asr = 1.0e-4*up if k['design'].startswith('cap') else asr*up
    i0, j, sigma = GAS*T/(FARADAY*asr), k['target']*10*1.002, k['sigma']*1e6

    def need(a):
        head = sigma + FARADAY/V_LI*overpotential(j, i0, T)
        return math.sqrt(a)*(CRACK.m0*head + CRACK.m1*FARADAY/V_LI*j*a/(kappa/up)) - KIc
    x0 = brentq(need, 1e-9, d)*0.98
    x = np.r_[0.0, x0 + (d - x0)*np.linspace(0, 1, m)**1.5]
    aa = np.linspace(x0, d, 161)[1:]
    G = np.array([CRACK.hat_row(a, x) for a in aa])
    area = np.r_[np.diff(x), 0]/2 + np.r_[0, np.diff(x)]/2
    b = np.array([need(a) for a in aa])
    # units: stress in MPa, area in um, stress intensity in kPa sqrt(m), so that the solver sees numbers near one
    lp = linprog(area*1e6, A_ub=-G*1e3, b_ub=-b/1e3, bounds=(0, None), method='highs')
    demand_that(lp.status == 0, 'skin', lp.message)
    return float(lp.fun), need


def check_skin(k):
    s = Skin(k['x'], k['s'])
    d, H = k['depth']*1e-6, 500e-6
    area = float(np.sum(0.5*(s.s[1:] + s.s[:-1])*np.diff(s.x)))
    balance = abs(2*area - k['tension_500um']*1e6*(H - 2*d))/area
    demand_that(balance < 1e-9, 'balance', f"plate carries a net force, {balance:.2e}")
    best, need = least_impulse(k)
    depths = np.linspace(0.02, 1, 60)*d
    short = max((need(a) - s.K(a))/SOLIDS[k['se']][2] for a in depths)
    demand_that(short < 1e-3, 'shielding', short)
    direct = abs(KINKED.K(d, s)/s.K(d) - 1)          # same number without the weight function
    demand_that(direct < 1e-3, 'shielding', f'two routes differ by {direct}')
    demand_that(abs(area/best - 1) < 1e-3, 'optimal', f'{area} against {best}')
    demand_that(k['uniform_impulse'] > area, 'optimal', 'uniform skin is cheaper')
    return dict(balance=balance, shortfall=short, impulse_over_linear_program=area/best)


# ------------------------------------------------------------------ tables
def check_tables(res):
    skins = {(k['se'], k['design']): Skin(k['x'], k['s']) for k in res['skins']}
    err = 0.0
    for r in res['joint']:
        void = 0.3e-6 if r['design'] == 'soft_interlayer' else 1e-6
        for sigma, row in ((r['sigma']*1e6, r), (5e6, r['at_5MPa'])):
            plate = min(guaranteed(flaw_case(r['design'], r['se'], r['T'], um*1e-6, skins), sigma)
                        for um in (0.5, 1, 2, 5, 10, 12, 14, 16, 18, 20))/10
            strip = strip_limit(r['T'], sigma, void)['j']/10
            err = max(err, abs(plate/row['plate_floor'] - 1), abs(strip/row['strip'] - 1),
                      abs(min(plate, strip)/row['joint'] - 1))
            demand_that(err < 1e-4, 'tables', f"{r['design']} {r['se']} {r['T']} {err}")
        for h in ('coupled_x10', 'coupled_x1'):
            demand_that(r[h]['ccd'] is None or r[h]['ccd'] >= r['joint']*(1 - 1e-6), 'tables', 'below the guarantee')
            demand_that(r[h]['ceiling'] <= 1, 'tables', 'ceiling')
    for r in res['flaw']:
        lo = guaranteed(flaw_case(r['design'], r['se'], 25, r['a']*1e-6, skins), 5e6)/10
        err = max(err, abs(lo/r['floor'] - 1))
        demand_that(err < 1e-4, 'tables', f"{r['design']} {r['se']} {r['a']} {lo} {r['floor']}")
        demand_that(r['ccd'] is None or lo <= r['ccd']*(1 + 1e-4), 'tables', 'floor above solution')
    return err


def check_grid(rows):
    half = len(rows)//2
    d = max(abs(c['ccd']/f['ccd'] - 1) for f, c in zip(rows[:half], rows[half:]))
    demand_that(all(tuple(2*q for q in (c['grid'][0], c['grid'][2])) == (f['grid'][0], f['grid'][2])
                    for f, c in zip(rows[:half], rows[half:])), 'grid', 'not a doubling')
    demand_that(d < 1e-4, 'grid', d)
    return d


def check_pulse(rows):
    for r in rows:
        demand_that(abs(r['duty']*r['jpeak'] + (1 - r['duty'])*r['off'] - r['jmean']) < 1e-9*r['jpeak'], 'pulse', 'charge')
        demand_that(r['K_mean'] <= r['K_dc'] <= r['K_peak'], 'pulse', f"{r['K_mean']} {r['K_dc']} {r['K_peak']}")
        roof = r['K_dc']*(r['jpeak']/r['jmean'])
        demand_that(r['K_peak'] <= roof, 'pulse', 'peak above the linear response')
    return [r['K_peak']/r['K_dc'] for r in rows], [r['K_mean']/r['K_dc'] for r in rows]


def check_strip(rows):
    worst = 0.0
    for r in rows:
        worst = max(worst, abs(strip_limit(r['T'], r['sigma']*1e6)['j']/10/r['limit'] - 1),
                    abs(strip_numeric(r['T'], r['sigma']*1e6)))
    demand_that(worst < 1e-5, 'stripping', worst)
    return worst


# ------------------------------------------------------------------ exact algebra
def check_algebra():
    y, w, g, A, V, F, a, j, kap, K, s0, T, H, d, S = sp.symbols('y w g A V F a j kappa K sigma T H d S', positive=True)
    n = sp.Rational(33, 5)
    done = []

    def same(name, lhs, rhs):
        demand_that(sp.simplify(lhs - rhs) == 0, 'algebra', name)
        done.append(name)
    # tension law e = A s^n turned into shear (tau = s/sqrt3, rate = sqrt3 e), then no-slip flow between walls
    shear = sp.sqrt(3)*A*(sp.sqrt(3)*g*y)**n
    speed = sp.integrate(shear, (y, y, w))
    same('channel flow factor', sp.powsimp(sp.integrate(speed, (y, 0, w)).expand(), force=True),
         sp.powsimp((3**((n + 1)/2)*A*g**n*w**(n + 2)/(n + 2)).expand(), force=True))
    # the undisturbed field carries exactly j and is linear
    x = sp.symbols('x')
    psi = V*s0/F + j*x/kap
    same('undisturbed field', kap*sp.diff(psi, x) - j + sp.diff(psi, x, 2), 0)
    # ohmic limit of the guarantee scales as depth^(-3/2)
    m1 = sp.symbols('m1', positive=True)
    jo = sp.solve(m1*a**sp.Rational(3, 2)*F*j/(V*kap) - K, j)[0]
    same('ohmic depth exponent', sp.simplify(a*sp.diff(jo, a)/jo), -sp.Rational(3, 2))
    # extrusion limit: exponents of width, toughness and depth
    c = sp.symbols('c', positive=True)
    je = 3**((n + 1)/2)*A*w**(n + 2)*(K/(c*a**sp.Rational(3, 2)))**n*F/((n + 2)*V*a)
    for v, e in ((w, n + 2), (K, n), (a, -1 - 3*n/2), (A, sp.Integer(1))):
        same(f'extrusion exponent of {v}', sp.simplify(v*sp.diff(je, v)/je), e)
    # lining a flaw with a film of thickness t: j ~ t (w-t)^(n+2) peaks at t = w/(n+3)
    t = sp.symbols('t', positive=True)
    same('best liner thickness', sp.solve(sp.together(sp.diff(sp.log(t) + (n + 2)*sp.log(w - t), t)), t)[0], w/(n + 3))
    # plate balance
    same('plate balance', 2*S - sp.solve(2*S - T*(H - 2*d), T)[0]*(H - 2*d), 0)
    # two sites that take turns: same time-averaged flux as steady flow, smaller summed gradient at every instant
    r2 = sp.sqrt(2)
    same('taking turns keeps the flux', (r2**2 + 0)/2, 1)
    demand_that(sp.simplify(2 - r2) > 0, 'algebra', 'turns')
    done.append('taking turns lowers the sum')
    return done


def check_power_mean(trials=4000):
    """Rigid flaw driven by one waveform: K ~ j^(1/n), so peak >= steady >= mean."""
    rng = np.random.default_rng(11)
    j, w = rng.gamma(0.7, size=(trials, 12)), rng.dirichlet(np.ones(12), size=trials)
    J = (w*j).sum(1)
    K = j**(1/N_CREEP)
    lo = float(((w*K).sum(1)/J**(1/N_CREEP)).max())
    hi = float((K.max(1)/J**(1/N_CREEP)).min())
    demand_that(lo <= 1 + 1e-12 and hi >= 1 - 1e-12, 'pulse', (lo, hi))
    return lo, hi


# ------------------------------------------------------------------ corrupted inputs
def controls(res, prof):
    bare = next(p for p in prof if p['tag'] == 'llzo_bulk')
    skinned = next(p for p in prof if p['tag'] == 'llzo_skin')
    skin = next(k for k in res['skins'] if k['se'] == 'LLZO' and k['design'] == 'load_line_skin')

    def edit(obj, f):
        q = copy.deepcopy(obj)
        f(q)
        return q

    def scale(key, by):
        return lambda q: q.update({key: [by*v for v in q[key]]})

    def set_case(key, by):
        return lambda q: q['case'].update({key: q['case'][key]*by})

    def flip_flow(q):
        s = q['case']['sigma']
        q['p'] = [2*s - v for v in q['p']]

    def rows(key, i, **kw):
        def f(q):
            q[key][i].update(kw)
        return f
    first = res['bounds'][0]['rows']
    trials = [
        ('wall current 2% too large', 'charge', check_profile, edit(bare, scale('jn', 1.02))),
        ('electrolyte twice as conductive', 'potential', check_profile, edit(bare, set_case('kappa', 2))),
        ('stress shift left out of the kinetics', 'kinetics', check_profile,
         edit(bare, lambda q: q.update(phiw=[v - 0.5*V_LI*(p - q['case']['sigma'])/FARADAY for v, p in zip(q['phiw'], q['p'])]))),
        ('lithium creeps twice as fast as claimed', 'mass', check_profile, edit(bare, set_case('A', 2))),
        ('lithium flows up the pressure gradient', 'dissipation', check_profile, edit(bare, flip_flow)),
        ('fracture toughness raised by 1%', 'toughness', check_profile, edit(bare, set_case('KIc', 1.01))),
        ('stress intensity with the wrong sign', 'toughness', check_profile, edit(bare, lambda q: q.update(K=-q['K']))),
        ('skin removed after the solve', 'toughness', check_profile, edit(skinned, lambda q: q.update(skin=None))),
        ('electrolyte 10% softer than the opening implies', 'opening', check_profile, edit(skinned, set_case('Ep', 0.9))),
        ('compression with no balancing tension', 'balance', check_skin, edit(skin, lambda q: q.update(tension_500um=0.0))),
        ('skin 5% too weak', 'shielding', check_skin, edit(skin, lambda q: q.update(
            s=[0.95*v for v in q['s']], tension_500um=0.95*q['tension_500um']))),
        ('skin 5% heavier but called optimal', 'optimal', check_skin, edit(skin, lambda q: q.update(
            s=[1.05*v for v in q['s']], tension_500um=1.05*q['tension_500um']))),
        ('pulsing said to lower the peak stress', 'pulse', check_pulse, edit(res['pulse'], lambda q: q[0].update(K_peak=0.95*q[0]['K_dc']))),
        ('critical current below the proven floor', 'bounds', check_bounds, edit(first, lambda q: q[0].update(ccd=0.9*q[0]['floor']))),
        ('stripping limit 10% too high', 'tables', check_tables, edit(res, lambda q: q['joint'][0].update(strip=1.1*q['joint'][0]['strip']))),
        ('unconverged grid', 'grid', check_grid, edit(res['grid'], lambda q: q[-1].update(ccd=1.001*q[-1]['ccd']))),
    ]
    out = []
    for what, want, f, data in trials:
        try:
            f(data)
        except Rejected as err:
            got = str(err).split(':')[0]
            demand_that(got == want, 'control', f'{what}: caught by {got}, expected {want}')
            out.append(dict(corruption=what, caught_by=got))
            continue
        raise Rejected(f'control: accepted {what}')
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    cli.add_argument('--data', type=Path, default=Path(__file__).resolve().parent)
    cli.add_argument('--out', type=Path, default=None)
    args = cli.parse_args()
    res = json.loads((args.data/'results.json').read_text())
    prof = json.loads((args.data/'profiles.json').read_text())
    out = {}
    Y = CRACK.m0/math.sqrt(math.pi), CRACK.m1/math.sqrt(math.pi)
    demand_that(abs(Y[0] - 1.1215222552) < 1e-4 and abs(Y[0]/res['constants']['Y0'] - 1) < 1e-4
                and abs(Y[1]/res['constants']['Y1'] - 1) < 1e-4, 'elasticity', Y)
    t, w = np.polynomial.legendre.leggauss(30)
    t, w = 0.5*(1 + t), 0.5*w
    rice = float(w @ CRACK.h(t))/CRACK.m0 - 1, float(w @ (CRACK.h(t)*(1 - t*t)))/CRACK.m1 - 1
    demand_that(max(map(abs, rice)) < 1e-4, 'elasticity', rice)
    out['edge_crack_factors'] = dict(uniform=Y[0], linear=Y[1], weight_function_error=rice)
    out['profiles'] = {p['tag']: check_profile(p) for p in prof}
    out['tables'] = check_tables(res)
    out['bounds'] = check_bounds([r for b in res['bounds'] for r in b['rows']])
    out['skins'] = {f"{k['se']} {k['design']}": check_skin(k) for k in res['skins']}
    out['grid'] = check_grid(res['grid'])
    peak, mean = check_pulse(res['pulse'])
    out['pulse'] = dict(peak_over_steady=peak, mean_over_steady=mean, rigid_flaw=check_power_mean())
    out['stripping'] = check_strip(res['stripping'])
    out['algebra'] = check_algebra()
    out['controls'] = controls(res, prof)
    text = json.dumps(out, indent=1, allow_nan=False)
    if args.out:
        (args.out/'verification.json').write_text(text + '\n')
    print(f"verifier: {len(prof)} solved flaws, {out['bounds']['flaws']} random flaws, {len(res['skins'])} skins, "
          f"{len(out['algebra'])} exact identities, {len(out['controls'])} corruptions rejected")


if __name__ == '__main__':
    main()
