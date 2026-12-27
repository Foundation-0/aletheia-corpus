#!/usr/bin/env python3
"""Coupled plating, lithium flow, crack opening and Mode-I fracture for one surface flaw,
plus vacancy-controlled void formation on the stripping side.  SI units throughout.

Geometry: plane strain half plane of electrolyte, thin flaw 0 < x < a normal to the electrode,
half-width w(x).  The flaw is filled with lithium at the electrode potential.

  charge    kappa * Laplacian(phi) = 0 in the electrolyte, solved exactly by image log kernels
  kinetics  phi - V p/F = (2RT/F) asinh(j/2 i0) + R_liner j         (stress-shifted Butler-Volmer)
  flow      q = B |dp/dx|^n w^(n+2)/(n+2) + w (D V/RT) dp/dx,  B = 3^((n+1)/2) A
            (no-slip power-law creep, plus pressure-driven vacancy self-diffusion)
  mass      dq/dx = -(V/F) j_n - dw/dt  (dw/dt = 0 when steady), q(a) = 0
  elastic   w = w0 + C[p + contact - sigma_c],  K_I = k[p + contact - sigma_c]  (edge crack)
  mouth     p(0) = stack pressure

All unknowns live on one Gauss-Legendre grid in tau = sqrt(1 - x/a), which resolves the square-root
tip behaviour.  Every singular integral is done by product integration.
"""
import argparse
import json
import math
import multiprocessing
import os
import time
from functools import lru_cache
from pathlib import Path

for _k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_k, '1')

import numpy as np
from numpy.polynomial import legendre as npleg

F = 96485.33212
RG = 8.314462618
VLI = 1.30e-5
NCR = 6.6
Y_UNIFORM = 1.1215222552        # exact uniform-load edge-crack factor, used only as a test target


class CheckError(RuntimeError):
    last = None          # last Newton iterate, when there is one


def need(ok, msg):
    if not ok:
        raise CheckError(msg)


# ----------------------------------------------------------------- materials
def arrh(v298, ea_kj, T):
    return v298*math.exp(-ea_kj*1e3/RG*(1/T - 1/298.15))


ELECTROLYTES = {
    # E, nu, K_Ic, kappa(298 K), Ea, interface resistance (298 K), Ea.  README.md says where each comes from.
    'LLZO': dict(E=150e9, nu=0.26, KIc=1.0e6, kappa=0.05, Ek=33.8, asr=2.0e-4, Er=33.8),
    'LPSCl': dict(E=22e9, nu=0.33, KIc=0.23e6, kappa=0.25, Ek=33.8, asr=5.0e-4, Er=33.8),
}


def creep_A(T, harden=1.0):
    """LePage 2019: strain rate = Ac exp(-Q/RT) s^6.6, Ac^(-1/m) = 3.0e5 Pa s^(1/m), Q = 37 kJ/mol.
    harden multiplies the flow stress (small lithium volumes are stronger than bulk)."""
    return (3.0e5*harden)**(-NCR)*math.exp(-37.0e3/(RG*T))


def self_diffusion(T):
    """Lithium self-diffusion, Messer and Noack 1975: 0.038 cm2/s, 12.0 kcal/mol."""
    return 3.8e-6*math.exp(-12.0*4184/(RG*T))


def make_case(se, T_C, a, w0, sigma, **kw):
    m = ELECTROLYTES[se]
    T = T_C + 273.15
    c = dict(se=se, T=T, a=a, w0=w0, sigma=sigma, Ep=m['E']/(1 - m['nu']**2), KIc=m['KIc'],
             kappa=arrh(m['kappa'], m['Ek'], T), asr=arrh(m['asr'], -m['Er'], T),
             R_surf=0.0, R_wall=0.0, harden=1.0, skin=None)
    for k, v in kw.items():
        need(k in c, 'unknown case key '+k)
        c[k] = v
    c['A'] = creep_A(T, c['harden'])
    c['i0'] = RG*T/(F*c['asr'])
    c['D'] = self_diffusion(T)
    return c


def eta_bv(j, c):
    return 2*RG*c['T']/F*math.asinh(j/(2*c['i0']))


# ----------------------------------------------------------------- quadrature and unit operators
def gl01(n):
    x, w = npleg.leggauss(n)
    return 0.5*(x + 1), 0.5*w


@lru_cache(None)
def _panel(n=14):
    return gl01(n)


def graded(points, levels=34):
    """Composite Gauss rule on [0,1], dyadically graded toward every point given."""
    pts = sorted({0.0, 1.0, *[float(p) for p in points if 0 < p < 1]})
    edges = []
    for lo, hi in zip(pts[:-1], pts[1:]):
        mid, half = 0.5*(lo + hi), 0.5*(hi - lo)
        d = half*0.5**np.arange(levels + 1)
        edges.append(np.concatenate([[lo], lo + d[::-1], (hi - d)[1:], [hi]]))
        need(edges[-1][0] <= mid <= edges[-1][-1], 'panel order')
    x, w = _panel()
    xs, ws = [], []
    for e in edges:
        h = np.diff(e)
        keep = h > 0
        xs.append((e[:-1][keep, None] + h[keep, None]*x).ravel())
        ws.append((h[keep, None]*w).ravel())
    return np.concatenate(xs), np.concatenate(ws)


def leg_vander(y, n):
    return npleg.legvander(2*np.asarray(y) - 1, n - 1)


def legq(n, x):
    """Legendre functions of the second kind for l < n.  On the cut: principal value."""
    x = float(x)
    if abs(x) < 1:
        q = np.empty(n)
        q[0] = 0.5*math.log((1 + x)/(1 - x))
        if n > 1:
            q[1] = x*q[0] - 1
        for k in range(1, n - 1):
            q[k + 1] = ((2*k + 1)*x*q[k] - k*q[k - 1])/(k + 1)
        return q
    y, w = graded([], 40)                         # off the cut the integrand is only nearly singular
    return 0.5*(leg_vander(y, n)*(2*w/(x - (2*y - 1)))[:, None]).sum(0)


def rule(edges, sing=(), levels=20):
    """Quadrature on [0,1] split at the panel edges and graded toward nearby singular points."""
    x, w = _panel()
    X, W = _panel(24)
    xs, ws = [], []
    for lo, hi in zip(edges[:-1], edges[1:]):
        h = hi - lo
        near = [q for q in sing if lo - h < q < hi + h]
        if near:
            y, v = graded([(q - lo)/h for q in near], levels)
        else:
            y, v = X, W
        xs.append(lo + h*y)
        ws.append(h*v)
    return np.concatenate(xs), np.concatenate(ws)


def gap(y, t):
    """|y - t|, kept off exact zero where a graded node rounds onto the singular point."""
    return np.maximum(np.abs(y - t), 1e-17)


class Panels:
    """Gauss-Legendre nodes on each panel, with the piecewise nodal (cardinal) basis."""

    def __init__(self, edges, n):
        self.edges, self.n = np.asarray(edges, float), n
        y, w = gl01(n)
        self.inv = np.linalg.inv(leg_vander(y, n))
        h = np.diff(self.edges)
        self.x = (self.edges[:-1, None] + h[:, None]*y).ravel()
        self.w = (h[:, None]*w).ravel()
        self.size = len(self.x)

    def card(self, y):
        y = np.atleast_1d(y)
        k = np.clip(np.searchsorted(self.edges, y, side='right') - 1, 0, len(self.edges) - 2)
        z = (y - self.edges[k])/(self.edges[k + 1] - self.edges[k])
        out = np.zeros((len(y), self.size))
        col = k[:, None]*self.n + np.arange(self.n)
        np.put_along_axis(out, col, leg_vander(z, self.n) @ self.inv, 1)
        return out


class Elastic:
    """Edge crack under face traction on one global Legendre grid in tau (unit length, unit modulus)."""

    def __init__(self, N):
        t, _ = gl01(N)
        self.N, self.tau, self.s = N, t, 1 - t*t
        y, w = graded([], 40)
        V, ty = leg_vander(y, N), 1 - y*y
        A = np.empty((N, N))
        for i, x in enumerate(self.s):
            cauchy = (legq(N, 2*t[i] - 1) - legq(N, -2*t[i] - 1))/t[i]
            k = -1/(ty + x) + 6*x/(ty + x)**2 - 4*x*x/(ty + x)**3
            A[i] = (cauchy + (V*(w*k)[:, None]).sum(0))/(2*math.pi)
        self.D = np.linalg.inv(A)                  # traction at nodes -> Legendre coefficients of du/dtau
        self.kvec = math.sqrt(2*math.pi)/4*((-1.0)**np.arange(N) @ self.D)     # K = sqrt(a) kvec.p

    def tip(self, tt):
        """int_0^tt P_m(2y-1) dy for each m, so that u(tt) = (a/E') tip(tt) D p."""
        z = 2*np.asarray(tt) - 1
        P = npleg.legvander(z, self.N)
        out = np.empty((len(z), self.N))
        out[:, 0] = 0.5*(z + 1)
        for m in range(1, self.N):
            out[:, m] = 0.5*(P[:, m + 1] - P[:, m - 1])/(2*m + 1)
        return out


@lru_cache(None)
def fine_elastic(N=128):
    return Elastic(N)


TIP = (0.0, 0.15*8.0**-3, 0.15*8.0**-2, 0.15/8, 0.15, 0.5, 0.8)


def wall_edges(depth):
    """Panel edges in tau: graded toward the mouth (tau = 1) down to 0.2*8^-depth."""
    return TIP + tuple(1 - 0.2*8.0**-k for k in range(1, depth + 1)) + (1.0,)


class Ops:
    """Dimensionless operators for a unit crack.  They depend on the grid only."""

    def __init__(self, n, depth, M, ell=4.0):
        g = Panels(wall_edges(depth), n)
        fl = Panels((0.0, 0.02, 0.15, 0.5, 1.0), max(M//4, 4))
        self.N, self.M, self.grid = g.size, fl.size, g
        t, v = g.x, fl.x
        self.tau, self.s = t, 1 - t*t
        self.sf = ell*v/(1 - v)
        jac = ell/(1 - v)**2
        self.wq, self.wf = g.w*2*t, fl.w*jac
        el = fine_elastic()
        to_fine = g.card(el.tau)
        self.kvec = el.kvec @ to_fine
        self.U = el.tip(t) @ el.D @ to_fine
        # flow: source -> flux, gradient -> pressure
        N, M = self.N, self.M
        I, P = np.empty((N, N)), np.empty((N, N))
        y, w = rule(g.edges, [0.0])
        full = (w*2*y**(1 + 2/NCR)) @ g.card(y)
        for i in range(N):
            e = np.r_[g.edges[g.edges < t[i]], t[i]]
            y, w = rule(e, [0.0])
            Cy = g.card(y)
            I[i] = (w*2*y) @ Cy
            P[i] = full - (w*2*y**(1 + 2/NCR)) @ Cy
        # gradient unknown is G = g/(1-s)^(1/n), so the tip power is carried by the weight
        self.P = P
        self.tlin = t**(2/NCR - 2)
        self.Ihat = I/(t*t)[:, None]                # source at nodes -> flux/(1-s) at nodes
        # logarithmic potentials
        self.WW, self.FW = np.empty((N, N)), np.empty((M, N))
        self.WF, self.FF = np.empty((N, M)), np.empty((M, M))
        for i in range(N):
            y, w = rule(g.edges, [t[i], 0.0, 1.0])
            self.WW[i] = (w*2*y*np.log(gap(y, t[i])*(y + t[i])*(2 - y*y - t[i]**2))) @ g.card(y)
        y, w = rule(g.edges, [1.0])
        Cy, sy = g.card(y), 1 - y*y
        for k in range(M):
            self.FW[k] = (w*2*y*np.log(sy**2 + self.sf[k]**2)) @ Cy
        y, w = rule(fl.edges, [0.0, 1.0])
        Cy, r = fl.card(y), ell*y/(1 - y)
        for i in range(N):
            self.WF[i] = (w*np.log((r*r + self.s[i]**2)/(r*r + 1))) @ Cy
        self.far = ((w*np.log(r*r + 1)) @ Cy)*jac
        for k in range(M):
            y, w = rule(fl.edges, [v[k], 0.0, 1.0])
            r = ell*y/(1 - y)
            self.FF[k] = (w*np.log(gap(r, self.sf[k])*(r + self.sf[k])/(r*r + 1))) @ fl.card(y)
        self.WF *= jac
        self.FF *= jac


GRID = (6, 4, 16)           # nodes per panel, mouth levels, flat-electrode nodes
FINE = (12, 4, 32)


@lru_cache(None)
def ops(grid=GRID):
    return Ops(*grid)


# ----------------------------------------------------------------- residual-stress skin
def skin_loads(c, op):
    """Closure and stress intensity of the skin alone, on the fine elastic grid (profiles may have kinks)."""
    if c['skin'] is None:
        return np.zeros(op.N), 0.0
    el = fine_elastic()
    prof = c['skin'](c['a']*el.s)
    return c['a']/c['Ep']*(el.tip(op.tau) @ (el.D @ prof)), c['skin'].K(c['a'])


# ----------------------------------------------------------------- coupled Newton solve
WMIN, DELTA = 1.0e-9, 2.0e-10        # contact gap and its smoothing length


def softplus(x):
    return np.logaddexp(0.0, x), 0.5*(1 + np.tanh(0.5*x))


def free_gradient(j, c):
    """Gradient scale for a rigid flaw that takes the full current density j on both walls."""
    B = 3**((NCR + 1)/2)*c['A']
    return math.exp((math.log((NCR + 2)*(VLI/F)*j*c['a']/B) - (NCR + 2)*math.log(c['w0']))/NCR)


def residual(z, j, c, op, sk, old=None, js=None, signed=False):
    """Unknowns: L = ln(G/G_free) with dp/dx = G (1-x/a)^(1/n), J = wall current / js, E = excess
    current on the flat electrode / js, W = half-width, and the far-field potential constant.
    js is the current scale (the applied j itself when steady, the mean current for pulses).
    With signed=True the first block holds G/G_free itself, so lithium may flow either way."""
    js = j if js is None else js
    N, M = op.N, op.M
    L, J, E, W, cc = z[:N], z[N:2*N], z[2*N:2*N + M], z[2*N + M:3*N + M], z[-1]
    a = c['a']
    RT, ws, fs = RG*c['T'], 1e-8, RG*c['T']/F
    w = W*ws
    X = L if signed else np.exp(L)
    grad = free_gradient(js, c)*X                 # grad is G
    sp, dsp = softplus((w - WMIN)/DELTA)
    we = WMIN + DELTA*sp
    # volume flux over (V/F) j a (1-s): creep plus self-diffusion
    e1 = np.sign(X)*np.abs(X)**NCR*(we/c['w0'])**(NCR + 2)
    e2 = c['D']*F/(RT*js*a)*grad*we*op.tlin
    p = c['sigma'] + a*(op.P @ grad)
    src, stor = J, 0.0
    if old is not None:
        stor = F/(VLI*js*old[1])
        src = J - stor*(w - old[0])
    g = js*a/(math.pi*c['kappa'])/fs
    phiw = cc + j*a*op.s/c['kappa']/fs + g*(op.WW @ J + op.WF @ E)
    phif = cc + g*(op.FW @ J + op.FF @ E)
    dw = 0.5*(phiw - VLI*p/RT - c['R_wall']*js*J/fs)
    df = 0.5*(phif - VLI*c['sigma']/RT - c['R_surf']*(j + js*E)/fs)
    k0 = 2*c['i0']/js
    kc = 40*c['Ep']/a
    tp, dtp = softplus((WMIN - w)/DELTA)
    tc = kc*DELTA*tp
    R = np.concatenate([op.Ihat @ src - e1 - e2, J - k0*np.sinh(dw), j/js + E - k0*np.sinh(df),
                        W - c['w0']/ws - (a/c['Ep']/ws)*(op.U @ (p + tc)) + sk[0]/ws,
                        [op.wq @ J + op.wf @ E]])
    aux = dict(phiw=phiw*fs, phif=phif*fs, we=we, qh=e1 + e2, tc=tc, p=p, w=w, J=J, E=E, cc=cc*fs)
    n = 3*N + M + 1
    A = np.zeros((n, n))
    iL, iJ, iE, iW = slice(0, N), slice(N, 2*N), slice(2*N, 2*N + M), slice(2*N + M, 3*N + M)
    eye = np.eye(N)
    A[iL, iJ] = op.Ihat
    chain = free_gradient(js, c)*np.ones(N) if signed else grad
    A[iL, iL] = -np.diag((NCR*np.abs(X)**(NCR - 1)*(we/c['w0'])**(NCR + 2)
                          + c['D']*F/(RT*js*a)*free_gradient(js, c)*we*op.tlin)*(1.0 if signed else X))
    A[iL, iW] = -np.diag(((NCR + 2)*e1 + e2)/we*dsp*ws) - stor*ws*op.Ihat
    hw, hf = 0.5*k0*np.cosh(dw), 0.5*k0*np.cosh(df)
    pL = a*op.P*chain
    A[iJ, iJ] = eye - hw[:, None]*(g*op.WW - c['R_wall']*js/fs*eye)
    A[iJ, iE] = -hw[:, None]*(g*op.WF)
    A[iJ, iL] = hw[:, None]*(VLI/RT*pL)
    A[iJ, -1] = -hw
    A[iE, iJ] = -hf[:, None]*(g*op.FW)
    A[iE, iE] = np.eye(M) - hf[:, None]*(g*op.FF - c['R_surf']*js/fs*np.eye(M))
    A[iE, -1] = -hf
    A[iW, iL] = -(a/c['Ep']/ws)*op.U @ pL
    A[iW, iW] = eye + (a/c['Ep'])*op.U*(kc*dtp)
    A[-1, iJ], A[-1, iE] = op.wq, op.wf
    return R, A, aux


def newton(z, j, c, op, sk, old=None, js=None, signed=False, itmax=40):
    """Newton with capped steps.  Blocked flaws need a non-monotone path, so the residual may rise."""
    N, M = op.N, op.M
    for it in range(itmax):
        R, A, aux = residual(z, j, c, op, sk, old, js, signed)
        nr = np.abs(R).max()
        if not np.isfinite(nr):
            break
        dz = np.linalg.solve(A, -R)
        size = max(np.abs(dz[:2*N]).max(), np.abs(dz[2*N + M:]).max())
        if nr < 1e-8 and size < 1e-8:
            R, _, aux = residual(z + dz, j, c, op, sk, old, js, signed)
            return z + dz, aux, np.abs(R).max()
        z = z + dz*min(1.0, 1.5/max(np.abs(dz[:N]).max(), 1e-30), 6.0/max(np.abs(dz[2*N + M:3*N + M]).max(), 1e-30))
    err = CheckError(f'Newton did not converge, residual {nr:.2e}')
    err.last = z
    raise err


def start(j, c, op):
    """Gradient guess: the smaller of the value that carries half the flux and the electrochemical ceiling."""
    N, M = op.N, op.M
    fg = free_gradient(j, c)
    lin = c['D']*F/(RG*c['T']*j*c['a'])*fg*c['w0']*op.tlin
    lo, hi = np.full(N, -80.0), np.zeros(N)
    for _ in range(60):
        mid = 0.5*(lo + hi)
        up = np.exp(NCR*mid) + lin*np.exp(mid) < 0.5
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa'])/fg)
    L = np.minimum(lo, cap)
    J = np.minimum(0.5, np.exp(NCR*L) + lin*np.exp(L))
    far = VLI*c['sigma']/F + eta_bv(j, c) + c['R_surf']*j
    return np.concatenate([L, J, np.full(M, -float(op.wq @ J)/op.wf.sum()), np.full(N, c['w0']/1e-8),
                           [far*F/(RG*c['T'])]])


def newton_any(z, j, c, op, sk):
    """Newton in ln(gradient), then in the signed gradient.  Where a flaw is blocked the wall current is
    zero to within discretisation error, and the tiny flow there may come out with either sign."""
    N = op.N
    try:
        return newton(z, j, c, op, sk)
    except CheckError as err:
        if err.last is None or not np.isfinite(err.last).all():
            raise
        z = err.last.copy()
    z[:N] = np.exp(np.clip(z[:N], -80, 3))
    z, aux, nr = newton(z, j, c, op, sk, signed=True)
    z[:N] = np.log(np.maximum(z[:N], 1e-30))       # kept only as a starting guess for the next current
    return z, aux, nr


def rescale(z0, j, c):
    """Carry the physical gradient of a previous solution (z, scale, N) over to the new scale."""
    z = z0[0].copy()
    z[:z0[2]] += math.log(z0[1]/free_gradient(j, c))
    return z


def solve(j, c, grid=GRID, z0=None):
    """Steady state.  Returns fields and K_I."""
    op = ops(grid)
    sk = skin_loads(c, op)
    if z0 is not None:
        try:
            return pack(*newton_any(rescale(z0, j, c), j, c, op, sk), j, c, op, sk)
        except CheckError:
            pass
    try:
        return pack(*newton_any(start(j, c, op), j, c, op, sk), j, c, op, sk)
    except CheckError:
        pass
    # continuation in the creep constant, from freely flowing lithium down to the real value
    base, z, prev = dict(c), None, None
    todo = [c['A']*1e4, c['A']]
    for _ in range(120):
        base['A'] = todo[0]
        guess = start(j, base, op) if z is None else rescale((z, free_gradient(j, dict(c, A=prev)), op.N), j, base)
        try:
            z, aux, nr = newton_any(guess, j, base, op, sk)
            prev = todo.pop(0)
            if not todo:
                return pack(z, aux, nr, j, c, op, sk)
        except CheckError:
            need(prev is not None or todo[0] < c['A']*1e40, 'no starting point')
            todo.insert(0, 1e3*todo[0] if prev is None else math.sqrt(prev*todo[0]))
    raise CheckError('continuation failed')


def pack(z, aux, nr, j, c, op, sk):
    a = c['a']
    K = math.sqrt(a)*float(op.kvec @ (aux['p'] + aux['tc'])) - sk[1]
    ctrue = aux['cc'] - j*a/(math.pi*c['kappa'])*float(op.far @ aux['E'])
    C0 = VLI*c['sigma']/F + eta_bv(j, c) + c['R_surf']*j
    return dict(z=(z, free_gradient(j, c), op.N), j=j, K=K, Kskin=sk[1], x=a*op.s, sf=a*op.sf, p=aux['p'], w=aux['w'], we=aux['we'],
                jn=j*aux['J'], je=j*aux['E'], phiw=aux['phiw'], phif=aux['phif'], contact=aux['tc'],
                qmouth=VLI/F*j*a*float(op.wq @ aux['J']), charge=float(op.wq @ aux['J'] + op.wf @ aux['E']),
                farfield=ctrue/C0 - 1, residual=nr, qh=aux['qh'])


JMAX = 1000.0       # A/m2 (100 mA/cm2): reported as "no fracture below 100"


def ccd(c, grid=GRID, KR=None, jmax=JMAX, rtol=1e-7):
    """Current at which K_I reaches K_Ic, found by safeguarded secant steps in log j."""
    KR = c['KIc'] if KR is None else KR
    if static_K(c) >= KR:
        return 0.0, None
    lo, hi = None, None
    z = None
    j = min(max(1.3*floor_ccd(c, KR), 0.05), jmax)
    for _ in range(80):
        r = solve(j, c, grid, z)
        z = r['z']
        f = r['K']/KR - 1
        if abs(f) < rtol*0.1:
            return j, r
        if f < 0:
            lo = (math.log(j), f)
        else:
            hi = (math.log(j), f)
        if lo and hi:
            if hi[0] - lo[0] < rtol:
                return j, r
            t = lo[0] - lo[1]*(hi[0] - lo[0])/(hi[1] - lo[1])
            w = hi[0] - lo[0]
            t = min(max(t, lo[0] + 0.02*w), hi[0] - 0.02*w)
            j = math.exp(t)
        elif lo:
            if j >= jmax:
                return math.inf, r
            j = min(j*1.6, jmax)
        else:
            j /= 1.6
            need(j > 1e-6, 'no lower bracket')
    raise CheckError('CCD search did not converge')


def static_K(c):
    """Stress intensity at zero current: lithium at stack pressure against the skin."""
    return moments()[0]*math.sqrt(c['a'])*c['sigma'] - (0.0 if c['skin'] is None else c['skin'].K(c['a']))


# ----------------------------------------------------------------- creep-independent floor
@lru_cache(None)
def moments():
    el = fine_elastic()
    return float(el.kvec.sum()), float(el.kvec @ el.s)


def floor_ccd(c, KR=None):
    """Largest j whose load line  p <= sigma + (F/V)(eta(j) + j x/kappa)  keeps K_I <= K_Ic.
    It uses no creep law and no flaw width."""
    KR = c['KIc'] if KR is None else KR
    if static_K(c) >= KR:
        return 0.0
    m0, m1 = moments()
    sq = math.sqrt(c['a'])

    base = static_K(c) - KR

    def g(j):
        return base + sq*(F/VLI)*(m0*(eta_bv(j, c) + c['R_surf']*j) + m1*j*c['a']/c['kappa'])
    lo, hi = 0.0, 1.0
    while g(hi) < 0:
        hi *= 2
    for _ in range(60):
        mid = 0.5*(lo + hi)
        lo, hi = (mid, hi) if g(mid) < 0 else (lo, mid)
    return lo


# ----------------------------------------------------------------- stripping side
STRIP = dict(b=3.04e-10, GLi=3.4e9, alpha=0.3, M=3.06, rho0=1e10,
             gamma=0.5, r_void=1.0e-6, f_void=1e-3, L=30e-6)


def strip_params(T_C, sigma, **kw):
    s = dict(STRIP)
    for k, v in kw.items():
        need(k in s, 'unknown strip key '+k)
        s[k] = v
    T = T_C + 273.15
    D = self_diffusion(T)
    drive = sigma + 2*s['gamma']/s['r_void']
    Sc = math.exp(drive*VLI/(RG*T))
    k = math.sqrt(s['rho0'] + (sigma/(s['alpha']*s['M']*s['GLi']*s['b']))**2)
    vclose = s['f_void']*s['r_void']*creep_A(T)*(1.5*drive/NCR)**NCR
    return dict(T=T, D=D, Sc=Sc, k=k, vclose=vclose, L=s['L'])


def strip_limit(T_C, sigma, **kw):
    """Void-free stripping limit: vacancies diffuse to climbing dislocations, incipient voids creep shut."""
    q = strip_params(T_C, sigma, **kw)
    return F/VLI*(q['D']*q['k']*math.tanh(q['k']*q['L'])*(q['Sc'] - 1) + q['vclose'])


def strip_bvp(T_C, sigma, j, n=48, **kw):
    """Chebyshev solution of  D S'' - D k^2 (S - 1) = 0,  -D S'(0) = V j/F - v_close,  S'(L) = 0."""
    q = strip_params(T_C, sigma, **kw)
    th = math.pi*np.arange(n + 1)/n
    y = np.cos(th)
    cc = np.r_[2, np.ones(n - 1), 2]*(-1.0)**np.arange(n + 1)
    X = y[:, None] - y[None, :]
    D1 = (cc[:, None]/cc[None, :])/(X + np.eye(n + 1))
    D1 -= np.diag(D1.sum(1))
    # node 0 is y=1 (z=0), node n is y=-1 (z=L); layer map z = L (1-y)/2 is adequate for kL below 200
    ell = min(q['L'], 12/q['k'])
    d = -2/ell*D1
    A = d @ d - q['k']**2*np.eye(n + 1)
    b = np.zeros(n + 1)
    A[0], b[0] = -q['D']*d[0], VLI*j/F - q['vclose']
    A[n], b[n] = d[n], 0
    # beyond ell the profile has decayed; use the exact decaying condition when the layer is cut
    if ell < q['L']:
        A[n] = d[n] + q['k']*np.eye(n + 1)[n]
    scale = np.abs(A).max(1)
    S = np.linalg.solve(A/scale[:, None], b/scale)
    return dict(S0=1 + S[0], Sc=q['Sc'], z=ell*(1 - y)/2, S=1 + S)


# ----------------------------------------------------------------- pulsed plating
def pulse(c, jmean, period, duty, off=0.0, grid=(6, 2, 12), cycles=60, nstep=20, tol=1e-4):
    """Square wave marched to its periodic state with implicit Euler.  The wall stores volume elastically."""
    op = ops(grid)
    sk = skin_loads(c, op)
    on = (jmean - (1 - duty)*off)/duty
    dc = solve(jmean, c, grid)
    z, w = dc['z'][0].copy(), dc['w'].copy()
    z[:op.N] = np.exp(z[:op.N])
    n1 = max(4, round(nstep*duty)) if duty < 0.9 else nstep
    plan = [(on, duty*period/n1)]*n1 + [(off, (1 - duty)*period/nstep)]*nstep
    kv = math.sqrt(c['a'])*op.kvec
    last = None
    for cyc in range(cycles):
        Ks, dep = [], 0.0
        for j, dt in plan:
            z, aux, _ = newton(z, j, c, op, sk, (w, dt), jmean, signed=True)
            w = aux['w']
            Ks.append(float(kv @ (aux['p'] + aux['tc'])) - sk[1])
            dep += jmean*float(op.wq @ aux['J'])*dt
        now = (max(Ks), float(np.dot(Ks, [d for _, d in plan]))/period)
        if last is not None and abs(now[0]/last[0] - 1) < tol and abs(now[1]/last[1] - 1) < tol:
            break
        last = now
    return dict(period=period, duty=duty, off=off/10, jmean=jmean/10, jpeak=on/10, K_dc=dc['K'],
                K_peak=now[0], K_mean=now[1], cycles=cyc + 1)


# ----------------------------------------------------------------- minimum-tension residual stress
@lru_cache(None)
def _hbar_poly():
    """Rice's weight function h = (E'/K) du/da from the opening u under uniform pressure, on tau in [0,1]."""
    el = fine_elastic()
    t, _ = gl01(40)
    c = el.D @ np.ones(el.N)
    U, slope = el.tip(t) @ c, leg_vander(t, el.N) @ c
    return np.linalg.solve(leg_vander(t, 40), (2*t*U + (1 - t*t)*slope)/moments()[0])


def hbar(tau):
    """2 tau h(s) for the unit edge crack, smooth in tau = sqrt(1-s):  K = sqrt(a) int_0^1 hbar sigma dtau."""
    return leg_vander(np.atleast_1d(tau), 40) @ _hbar_poly()


def demand(c, j, a, KR):
    """Shielding needed so that the pressure ceiling at current j cannot reach KR in a flaw of depth a."""
    m0, m1 = moments()
    head = c['sigma'] + F/VLI*(eta_bv(j, c) + c['R_surf']*j)
    return np.sqrt(a)*(m0*head + m1*F/VLI*j*a/c['kappa']) - KR


def load_line_skin(c, j, d, KR=None, m=80):
    """Least-impulse compression that keeps every flaw up to depth d below KR at current j.
    Solves  int_0^a h(x,a) s(x) dx = demand(a)  for a* <= a <= d with s = 0 above a*.
    Also returns the dual measure whose positivity certifies optimality."""
    KR = c['KIc'] if KR is None else KR
    if demand(c, j, d, KR) <= 0:
        return dict(skin=None, x=np.array([0.0, d]), s=np.zeros(2), impulse=0.0, onset=d, dual_min=0.0, dual_gap=0.0, d=d)
    lo, hi = 0.0, d
    for _ in range(100):
        mid = 0.5*(lo + hi)
        lo, hi = (mid, hi) if demand(c, j, mid, KR) < 0 else (lo, mid)
    x = lo + (d - lo)*(np.arange(m + 1)/m)**1.5
    A = shield_matrix(x)
    s = np.zeros(m + 1)
    b = demand(c, j, x[1:], KR)
    s[1:] = np.linalg.solve(A[:, 1:], b)
    W = np.zeros(m + 1)                            # trapezoid = exact impulse of the piecewise-linear skin
    W[1:] += 0.5*np.diff(x)
    W[:-1] += 0.5*np.diff(x)
    mu = np.linalg.solve(A[:, 1:].T, W[1:])
    S = float(W @ s)
    return dict(skin=Skin(x, s, HPLATE), x=x, s=s, impulse=S, onset=lo, dual_min=float(mu.min()/mu.max()), dual_gap=float(mu @ b/S - 1), d=d)


def shield_matrix(x):
    """K at crack depths x[1:] from hat functions on the knots x."""
    m = len(x) - 1
    q, w = gl01(8)
    A = np.zeros((m, m + 1))
    for i in range(1, m + 1):
        a = x[i]
        t = np.sqrt(np.maximum(1 - x[:i + 1]/a, 0))          # decreasing
        lo, hi = t[1:], t[:-1]
        tt = lo[:, None] + (hi - lo)[:, None]*q
        ww = (hi - lo)[:, None]*w*hbar(tt.ravel()).reshape(tt.shape)*math.sqrt(a)
        lam = (a*(1 - tt*tt) - x[:i, None])/np.diff(x[:i + 1])[:, None]
        A[i - 1, :i] += (ww*(1 - lam)).sum(1)
        A[i - 1, 1:i + 1] += (ww*lam).sum(1)
    return A


class Skin:
    """Piecewise-linear compression (positive = compressive) on knots x.  Below the last knot the stress
    is -tension, the interior pull that balances two such skins in a plate of thickness H."""

    def __init__(self, x, s, H=None):
        self.x, self.s = np.asarray(x, float), np.asarray(s, float)
        self.impulse = float(np.sum(0.5*(self.s[1:] + self.s[:-1])*np.diff(self.x)))
        self.tension = 0.0 if H is None else balance(self.impulse, self.x[-1], H)
        self._K = {}

    def __call__(self, y):
        return np.where(np.asarray(y) > self.x[-1], -self.tension, np.interp(y, self.x, self.s))

    def K(self, a):
        """Stress intensity of the skin on a crack of depth a (closing, so positive means shielding)."""
        if a not in self._K:
            self._K[a] = self._stress_intensity(a)
        return self._K[a]

    def _stress_intensity(self, a):
        cut = np.r_[self.x[self.x < a], a]
        t = np.sqrt(np.maximum(1 - cut/a, 0))
        q, w = gl01(8)
        lo, h = t[1:], t[:-1] - t[1:]
        tt = lo[:, None] + h[:, None]*q
        return math.sqrt(a)*float(np.sum(h[:, None]*w*hbar(tt.ravel()).reshape(tt.shape)*self(a*(1 - tt*tt))))


HPLATE = 500e-6             # plate thickness used for the balancing tension


def step_skin(level, d):
    return Skin([0.0, d], [level, level], HPLATE)


def balance(impulse, d, H):
    """Interior tension that balances two identical skins in a plate of thickness H."""
    return 2*impulse/(H - 2*d)


# ----------------------------------------------------------------- closed-form bounds
def creep_moment():
    """c_n = int_0^1 h(s) n/(n+1) [1 - (1-s)^((n+1)/n)] ds for the edge crack."""
    y, w = graded([], 34)
    return float(np.sum(w*hbar(y)*NCR/(NCR + 1)*(1 - y**(2*(NCR + 1)/NCR))))


def creep_floor(c):
    """Lower bound on the CCD from extrusion alone (no skin): deposition is at most J(a), width at least w0."""
    B, a = 3**((NCR + 1)/2)*c['A'], c['a']
    room = c['KIc'] - moments()[0]*math.sqrt(a)*c['sigma']
    if c['skin'] is not None or room <= 0:
        return 0.0
    g = room/(creep_moment()*a**1.5)
    Jtip = B*c['w0']**(NCR + 2)*g**NCR/((NCR + 2)*(VLI/F)*a)
    lo, hi = 0.0, Jtip                             # J(a) = BV(eta(j) + j a/kappa) >= j
    for _ in range(200):
        j = 0.5*(lo + hi)
        J = 2*c['i0']*math.sinh(min((eta_bv(j, c) + j*a/c['kappa'])*F/(2*RG*c['T']), 600))
        lo, hi = (j, hi) if J < Jtip else (lo, j)
    return lo


def kinetic_ceiling(c):
    """Upper bound on the CCD of a skin-free flaw whose wall sits at one potential (kappa -> infinity).
    Chebyshev bounds the mean pressure, Jensen bounds the influx, and the widest channel bounds the outflow."""
    a, n = c['a'], NCR
    PR = c['KIc']/(moments()[0]*math.sqrt(a))
    if PR <= c['sigma']:
        return 0.0
    umax = 2.92                                    # u/(p a/E') at the mouth under uniform pressure is 2.908

    def fractures(j):
        cap = c['sigma'] + F/VLI*eta_bv(j, c)
        if cap <= PR:
            return False
        wmax = c['w0'] + umax*cap*a/c['Ep'] + 2e-9
        JR = 2*c['i0']*math.sinh((cap - PR)*VLI/(2*RG*c['T']))
        m = min(JR/j, 1.0)
        # outflow law q = c1 g^n + c2 g at the widest channel, inverted pointwise
        c1 = 3**((n + 1)/2)*c['A']*wmax**(n + 2)/(n + 2)
        c2 = wmax*c['D']*VLI/(RG*c['T'])
        y, w = gl01(40)
        s = m*(1 - y**2)
        q = VLI/F*j*a*(m - s)
        lo, hi = np.zeros_like(q), np.minimum((q/c1)**(1/n), q/c2)
        for _ in range(80):
            g = 0.5*(lo + hi)
            up = c1*g**n + c2*g < q
            lo, hi = np.where(up, g, lo), np.where(up, hi, g)
        return c['sigma'] + a*float(np.sum(w*2*y*m*(1 - s)*lo)) > PR
    lo, hi = 0.0, 1.0
    while not fractures(hi):
        hi *= 2
        if hi > 1e9:
            return math.inf
    for _ in range(80):
        mid = 0.5*(lo + hi)
        lo, hi = (lo, mid) if fractures(mid) else (mid, hi)
    return hi


# ----------------------------------------------------------------- designs
FLAWS = (0.5, 1.0, 2.0, 5.0, 10.0, 20.0)      # um
TEMPS = (20, 40, 60)                          # C
DEPTH = 20e-6                                 # skin depth, equal to the deepest flaw covered
SPMAX = 20.0                                  # MPa, largest stack pressure searched
TREF = 20                                     # C, temperature at which skins are sized
CAP = 1.0e-4                                  # ohm m2, low-resistance contact layer at 298 K


def pressure_for_strip(T_C, j, **kw):
    lo, hi = 0.0, 200e6
    for _ in range(100):
        mid = 0.5*(lo + hi)
        lo, hi = (mid, hi) if strip_limit(T_C, mid, **kw) < j else (lo, mid)
    return hi


@lru_cache(None)
def sized_skin(se, jt, asr):
    """Skin sized at TREF for target jt (A/m2), at the stack pressure that keeps stripping void free there."""
    sg = pressure_for_strip(TREF, jt)
    kw = {} if asr is None else dict(asr=asr*math.exp(33.8e3/RG*(1/(TREF + 273.15) - 1/298.15)))
    return load_line_skin(make_case(se, TREF, DEPTH, 0.01*DEPTH, sg, **kw), jt*(1 + 2e-3), DEPTH)


def design(name, se, T_C, a, sigma):
    """Case dictionary for one named design and one flaw.  Flaw half-width is depth/100 before treatment."""
    w0, kw = 0.01*a, {}
    cap = CAP*math.exp(33.8e3/RG*(1/(T_C + 273.15) - 1/298.15))
    if name == 'soft_interlayer':              # conformal 5 ohm cm2 layer on the surface and inside flaws
        kw = dict(R_surf=5e-4*cap/CAP, R_wall=5e-4*cap/CAP)
    elif name == 'cap':
        kw = dict(asr=cap)
    elif name == 'step_skin':                  # same impulse and depth as load_line_skin
        kw = dict(skin=step_skin(sized_skin(se, 50.0, None)['impulse']/DEPTH, DEPTH))
    elif name == 'load_line_skin':
        kw = dict(skin=sized_skin(se, 50.0, None)['skin'])
    elif name == 'cap_load_line_5':
        kw = dict(asr=cap, skin=sized_skin(se, 50.0, CAP)['skin'])
    elif name == 'cap_load_line_10':
        kw = dict(asr=cap, skin=sized_skin(se, 100.0, CAP)['skin'])
    elif name == 'widened_flaw':               # isotropic etch opens each wall by 300 nm
        w0 += 300e-9
    elif name == 'lined_flaw':                 # 50 ohm cm2 film on flaw walls only, w0/(n+3) thick
        kw = dict(R_wall=50e-4*cap/CAP)
        w0 *= 1 - 1/(NCR + 3)
    else:
        need(name == 'bare', 'unknown design '+name)
    return make_case(se, T_C, a, w0, sigma, **kw)


DESIGNS = ('bare', 'soft_interlayer', 'cap', 'widened_flaw', 'lined_flaw', 'step_skin', 'load_line_skin',
           'cap_load_line_5', 'cap_load_line_10')
SKINNED = {'step_skin': (50.0, None), 'load_line_skin': (50.0, None), 'cap_load_line_5': (50.0, CAP),
           'cap_load_line_10': (100.0, CAP)}


def strip_kw(name):
    return dict(r_void=0.3e-6) if name == 'soft_interlayer' else {}     # soft layer assumed to fill contact gaps


def depths():
    return np.r_[np.array(FLAWS), 12.0, 14.0, 16.0, 18.0]*1e-6


def worst(name, se, T, sigma):
    fl = [(floor_ccd(design(name, se, T, a, sigma)), a) for a in depths()]
    return min(fl)


def joint(name, se, T):
    """Stack pressure at which the guaranteed plating limit meets the void-free stripping limit."""
    lo, hi = 0.0, SPMAX*1e6
    if worst(name, se, T, hi)[0] >= strip_limit(T, hi, **strip_kw(name)):
        lo = hi
    else:
        for _ in range(34):
            mid = 0.5*(lo + hi)
            ok = worst(name, se, T, mid)[0] >= strip_limit(T, mid, **strip_kw(name))
            lo, hi = (mid, hi) if ok else (lo, mid)
    j, a = worst(name, se, T, lo)
    js = strip_limit(T, lo, **strip_kw(name))
    return dict(sigma=lo/1e6, plate_floor=j/10, strip=js/10, joint=min(j, js)/10, worst_flaw=a*1e6)


def fin(v):
    return None if math.isinf(v) else v


def solved(c):
    """Coupled CCD with its own checks: charge, far field, and the pressure ceiling of the theorem."""
    j, r = ccd(c)
    if r is None:
        return dict(ccd=0.0)
    line = c['sigma'] + F/VLI*(eta_bv(r['j'], c) + c['R_surf']*r['j'] + r['j']*r['x']/c['kappa'])
    w = r['w'][np.argsort(r['x'])]                  # widening: largest rise of the width with depth, relative
    return dict(ccd=fin(j/10), charge=abs(r['charge']), farfield=float(abs(r['farfield'])), residual=float(r['residual']),
                ceiling=float((r['p']/line).max()), widening=float((w - np.minimum.accumulate(w)).max()/w.max()),
                touching=float(r['contact'].max()/1e6))


def task_joint(a):
    name, se, T = a
    out = joint(name, se, T)
    five = worst(name, se, T, 5e6)[0]/10
    out['at_5MPa'] = dict(plate_floor=five, strip=strip_limit(T, 5e6, **strip_kw(name))/10)
    out['at_5MPa']['joint'] = min(out['at_5MPa'].values())
    c = design(name, se, T, 20e-6, out['sigma']*1e6)
    for h in (10.0, 1.0):
        c['harden'], c['A'] = h, creep_A(c['T'], h)
        out[f'coupled_x{h:.0f}'] = solved(c)
    return dict(kind='joint', design=name, se=se, T=T, **out)


def task_flaw(a):
    name, se, um, h = a
    c = design(name, se, 25, um*1e-6, 5e6)
    c['harden'], c['A'] = h, creep_A(c['T'], h)
    return dict(kind='flaw', design=name, se=se, a=um, harden=h, floor=floor_ccd(c)/10, **solved(c))


def task_grid(a):
    se, h, um, skin, grid = a
    c = make_case(se, 25, um*1e-6, um*1e-8, 5e6, harden=h,
                  skin=sized_skin(se, 50.0, None)['skin'] if skin else None)
    j, r = ccd(c, tuple(grid))
    return dict(kind='grid', se=se, harden=h, a=um, skin=skin, grid=list(grid), ccd=j/10, charge=abs(r['charge']),
                farfield=abs(r['farfield']))


def task_pulse(a):
    h, period, duty, off = a
    c = make_case('LLZO', 25, 10e-6, 1e-7, 5e6, harden=h)
    j = 0.8*ccd(c, (6, 2, 12))[0]
    return dict(kind='pulse', harden=h, **pulse(c, j, period, duty, off*j))


def task_bounds(seed):
    """Random skin-free flaws: floor <= coupled CCD always, and <= ceiling when the wall potential is uniform."""
    rng = np.random.default_rng(seed)
    rows = []
    for k in range(3):
        se = ('LLZO', 'LPSCl')[int(rng.integers(2))]
        a = 10**rng.uniform(0.3, 1.4)*1e-6
        c = make_case(se, float(rng.uniform(20, 60)), a, a*10**rng.uniform(-2.6, -1.7), float(rng.uniform(1, 10))*1e6,
                      harden=10**float(rng.uniform(0, 1.3)))
        if k == 2:
            c['kappa'] = 1e4
        j, _ = ccd(c, jmax=1e5)
        rows.append(dict(se=se, uniform=k == 2, a=a*1e6, w0=c['w0']*1e9, harden=c['harden'], T=c['T'], sigma=c['sigma']/1e6, floor=floor_ccd(c)/10,
                         creep=creep_floor(c)/10, ccd=fin(j/10), upper=fin(kinetic_ceiling(c)/10) if k == 2 else None))
    return dict(kind='bounds', seed=seed, rows=rows)


def task_profile(a):
    tag, se, um, h, name = a
    c = design(name, se, 25, um*1e-6, 5e6)
    c['harden'], c['A'] = h, creep_A(c['T'], h)
    j, r = ccd(c, FINE)
    sk = c['skin']
    keep = {k: c[k] for k in ('a', 'w0', 'sigma', 'Ep', 'KIc', 'kappa', 'T', 'A', 'D', 'i0', 'R_surf', 'R_wall')}
    return dict(kind='profile', tag=tag, se=se, design=name, harden=h, case=keep, j=j, K=r['K'], Kskin=r['Kskin'],
                qmouth=r['qmouth'], skin=None if sk is None else [sk.x.tolist(), sk.s.tolist()],
                **{k: r[k].tolist() for k in ('x', 'p', 'w', 'jn', 'phiw', 'sf', 'je', 'phif')})


RUN = {f.__name__: f for f in (task_joint, task_flaw, task_grid, task_pulse, task_bounds, task_profile)}


def go(t):
    return RUN[t[0]](t[1])


def sensitivity():
    """How the guaranteed plating limit of the deepest flaw moves when one input is wrong.  LLZO, 25 C, 15 MPa."""
    rows = []
    for name in ('bare', 'step_skin', 'load_line_skin', 'cap_load_line_5'):
        def fl(a=20e-6, **kw):
            c = design(name, 'LLZO', 25, a, 15e6)
            c.update(kw)
            if 'asr' in kw:
                c['i0'] = RG*c['T']/(F*kw['asr'])
            return floor_ccd(c)/10
        base = design(name, 'LLZO', 25, 20e-6, 15e6)
        rows.append(dict(design=name, nominal=fl(), toughness_quarter=fl(KIc=0.25e6), kappa_half=fl(kappa=base['kappa']/2),
                         interface_x5=fl(asr=5*base['asr']), flaw_22um=fl(22e-6), flaw_30um=fl(30e-6)))
    return rows


def skins():
    out = []
    for se in ELECTROLYTES:
        for name, (jt, asr) in SKINNED.items():
            if name == 'step_skin':
                continue
            k = sized_skin(se, jt, asr)
            sg = pressure_for_strip(TREF, jt)
            kw = {} if asr is None else dict(asr=asr*math.exp(33.8e3/RG*(1/(TREF + 273.15) - 1/298.15)))
            c = make_case(se, TREF, DEPTH, 0.01*DEPTH, sg, **kw)
            aa = np.linspace(k['onset'] + 1e-9, DEPTH, 200)
            m0 = moments()[0]
            step = float(np.max(demand(c, jt*(1 + 2e-3), aa, c['KIc'])/(m0*np.sqrt(aa))))
            out.append(dict(se=se, design=name, target=jt/10, sigma=sg/1e6, onset=k['onset']*1e6, depth=DEPTH*1e6,
                            peak=k['s'].max()/1e6, impulse=k['impulse'], dual_gap=k['dual_gap'], dual_min=k['dual_min'],
                            lowest=k['s'].min()/1e6,
                            uniform_level=step/1e6, uniform_impulse=step*DEPTH,
                            tension_500um=k['skin'].tension/1e6,
                            tension_100um=balance(k['impulse'], DEPTH, 100e-6)/1e6,
                            x=k['x'].tolist(), s=k['s'].tolist()))
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    cli.add_argument('--out', type=Path, default=Path('.'))
    cli.add_argument('--workers', type=int, default=4)
    args = cli.parse_args()
    t0 = time.monotonic()
    ops(), ops(FINE)
    for se in ELECTROLYTES:                        # build shared operators once, before the workers fork
        for jt, asr in set(SKINNED.values()):
            sized_skin(se, jt, asr)
    g1, g2 = GRID, FINE
    tasks = [('task_grid', (se, h, a, sk, g)) for g in (g2, g1)
             for se, h, a, sk in (('LLZO', 1.0, 20.0, False), ('LLZO', 10.0, 20.0, False), ('LPSCl', 1.0, 20.0, False),
                                  ('LPSCl', 10.0, 2.0, False), ('LLZO', 10.0, 20.0, True))]
    tasks += [('task_pulse', q) for q in ((1.0, 0.1, 0.5, 0.0), (1.0, 3.0, 0.5, 0.0), (1.0, 100.0, 0.2, 0.0),
                                          (10.0, 3.0, 0.5, 0.0), (10.0, 100.0, 0.5, -0.25))]
    tasks += [('task_joint', (d, se, T)) for d in DESIGNS for se in ELECTROLYTES for T in TEMPS]
    tasks += [('task_flaw', (d, se, a, 10.0)) for d in DESIGNS for se in ELECTROLYTES for a in FLAWS]
    tasks += [('task_bounds', k) for k in range(8)]
    tasks += [('task_profile', q) for q in (('llzo_bulk', 'LLZO', 20.0, 1.0, 'bare'), ('llzo_strong', 'LLZO', 20.0, 10.0, 'bare'),
                                            ('lpscl_bulk', 'LPSCl', 5.0, 1.0, 'bare'),
                                            ('llzo_skin', 'LLZO', 20.0, 10.0, 'load_line_skin'))]
    with multiprocessing.get_context('fork').Pool(min(args.workers, 4)) as pool:
        rows = pool.map(go, tasks, chunksize=1)
    res = {k: [{a: b for a, b in r.items() if a != 'kind'} for r in rows if r['kind'] == k]
           for k in ('grid', 'joint', 'flaw', 'pulse', 'bounds')}
    m0, m1 = moments()
    res['constants'] = dict(m0=m0, m1=m1, creep=creep_moment(), Y0=m0/math.sqrt(math.pi), Y1=m1/math.sqrt(math.pi))
    res['skins'], res['sensitivity'] = skins(), sensitivity()
    res['stripping'] = []
    for T, sp in ((25, 3), (25, 7), (20, 5), (60, 5)):
        j = strip_limit(T, sp*1e6)
        res['stripping'].append(dict(T=T, sigma=sp, limit=j/10,
                                     bvp=[strip_bvp(T, sp*1e6, j, n)['S0']/strip_params(T, sp*1e6)['Sc'] - 1 for n in (24, 48)]))
    check(res)
    (args.out/'results.json').write_text(json.dumps(res, indent=1, allow_nan=False)+'\n')
    (args.out/'profiles.json').write_text(json.dumps([{a: b for a, b in r.items() if a != 'kind'}
                                                      for r in rows if r['kind'] == 'profile'], allow_nan=False)+'\n')
    print(f"solver: {len(tasks)} tasks, {time.monotonic() - t0:.1f} s")


def check(res):
    """Fail closed on anything the write-up relies on."""
    g = res['grid']
    n = len(g)//2
    for f, c in zip(g[:n], g[n:]):
        need(abs(c['ccd']/f['ccd'] - 1) < 1e-4, f"grid refinement {c}")
    need(abs(res['constants']['Y0'] - Y_UNIFORM) < 1e-8, 'edge-crack constant')
    for r in res['flaw'] + [dict(x[k], floor=x['joint']) for x in res['joint'] for k in ('coupled_x10', 'coupled_x1')]:
        if 'charge' in r:
            need(r['charge'] < 1e-12 and r['residual'] < 1e-9 and r['farfield'] < 2e-3, f'conservation {r}')
            need(r['ceiling'] < 1 + 1e-6, f'pressure above the ceiling {r}')
        need(r['ccd'] is None or r['ccd'] >= r['floor']*(1 - 1e-6), f'floor violated {r}')
    for b in res['bounds']:
        for r in b['rows']:
            j = math.inf if r['ccd'] is None else r['ccd']
            need(j >= max(r['floor'], r['creep'])*(1 - 1e-6), f'lower bound violated {r}')
            need(r['upper'] is None or j <= r['upper']*(1 + 1e-6), f'upper bound violated {r}')
    t = gl01(30)
    need(abs(float(t[1] @ hbar(t[0]))/res['constants']['m0'] - 1) < 1e-6 and
         abs(float(hbar(0.0)[0])/(2*math.sqrt(2/math.pi)) - 1) < 1e-5, 'weight function')
    for k in res['skins']:
        need(k['dual_min'] >= 0 and k['lowest'] >= 0 and abs(k['dual_gap']) < 1e-9, f"skin not optimal {k['se']} {k['design']}")
    for r in res['pulse']:
        need(r['K_peak'] > r['K_dc'], f'pulse beats direct current {r}')
    for r in res['stripping']:
        need(max(abs(v) for v in r['bvp']) < 1e-9, 'stripping profile')


if __name__ == '__main__':
    main()
