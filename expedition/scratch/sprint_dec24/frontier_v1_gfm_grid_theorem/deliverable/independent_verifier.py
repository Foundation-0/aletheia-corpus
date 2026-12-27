"""Independent verifier.  Shares no code with the package: it reads only certificates.json (raw branch data and claimed
constants) and the trajectory file, and re-derives everything by different methods:
  A  plant: numpy inverse + exact rational iterative refinement; KCL residual and equilibrium of the RAW vector field;
  B  decrease form: polarisation of a scalar function, positivity by exact rational LDL^T;
  C  falsification: exact rational evaluation of dW/dt of the RAW vector field at random certified states,
     including saturated currents with the limiter multiplier and the retraction active;
  D  trajectories of the C kernel: current ball, W(t_clear) <= c, exponential envelope;
  E  polar RK4 on a clamped terminal, compared with a rotating solution."""
import cmath
import json
import math
import os
import random
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np

# Gaussian rationals as plain tuples
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
cj = lambda a: (a[0], -a[1])
sc = lambda k, a: (k * a[0], k * a[1])
sq = lambda a: a[0] ** 2 + a[1] ** 2
inv = lambda a: (a[0] / sq(a), -a[1] / sq(a))
re_ip = lambda a, b: a[0] * b[0] + a[1] * b[1]
fl = lambda a: complex(float(a[0]), float(a[1]))
ZERO = (Fr(0), Fr(0))


def csum(L):
    a = b = Fr(0)
    for x, y in L:
        a += x
        b += y
    return a, b


def dy(x, bits=64):
    return Fr(round(x * 2 ** bits), 2 ** bits)


def root_up(x):
    """rational r with r^2 >= x, verified"""
    r = Fr(math.sqrt(float(x))) * (1 + Fr(1, 10 ** 12)) + Fr(1, 10 ** 30)
    if r*r < x:
        raise ArithmeticError("square root enclosure")
    return r


def refine(A, nz, B, want):
    """solve A X = B: float inverse, exact residuals"""
    n, m = len(A), len(B[0])
    P = np.linalg.inv(np.array([[fl(z) for z in r] for r in A]))
    X = [[ZERO] * m for _ in range(n)]
    for _ in range(12):
        res = [[sub(B[i][j], csum(mul(A[i][k], X[k][j]) for k in nz[i])) for j in range(m)] for i in range(n)]
        big = max(max(abs(z[0]), abs(z[1])) for r in res for z in r)
        if big < want:
            return X
        s = Fr(2) ** (-math.frexp(float(big))[1])
        d = P @ np.array([[fl(sc(s, z)) for z in r] for r in res])
        X = [[add(X[i][j], (dy(Fr(d[i][j].real) / s, 220), dy(Fr(d[i][j].imag) / s, 220))) for j in range(m)] for i in range(n)]

    raise ArithmeticError("refinement failed")

def reduced(net, trip):
    n = net['nbus']
    Y = [[ZERO] * n for _ in range(n)]
    for k, (a, b, r, x, t) in enumerate(net['branch']):
        if k not in trip:
            y, t = inv((Fr(r), Fr(x))), Fr(t)
            for i, j, f in ((a, a, 1 / t ** 2), (b, b, Fr(1)), (a, b, -1 / t), (b, a, -1 / t)):
                Y[i][j] = add(Y[i][j], sc(f, y))
    for k, (g, b) in enumerate(net['shunt']):
        Y[k][k] = add(Y[k][k], (Fr(g), Fr(b)))
    G = net['gen']
    X = refine(Y, [[j for j in range(n) if Y[i][j] != ZERO] for i in range(n)],
               [[(Fr(int(i == g)), Fr(0)) for g in G] for i in range(n)], Fr(1, 10 ** 45))
    X = [[(dy(a), dy(b)) for a,b in row] for row in X]
    for i in range(n):
        nz = [j for j in range(n) if Y[i][j] != ZERO]
        for k,g in enumerate(G):
            residual = sub(csum(mul(Y[i][j],X[j][k]) for j in nz), (int(i==g),0))
            if sq(residual) >= Fr(1,10**30):
                raise ValueError("rounded KCL residual")
    return [X[g] for g in G]


class Model:
    def __init__(s, cert, trip, iota, Om, ref=None):
        net = cert['net']
        s.n = n = len(iota)
        s.I = [Fr(x) for x in net['Imax']]
        s.S = [x * 5 / 6 for x in s.I]
        s.tau = [Fr(1, 5) / x / 377 for x in s.S]
        s.eta = [Fr(3, 1000) * 377 / x for x in s.S]
        s.gam, s.Om = Fr(cert['gamma']), Om
        s.Z = reduced(net, trip)
        if [[ [int(a*2**64),int(b*2**64)] for a,b in row] for row in s.Z] != cert['Z_post' if trip else 'Z_pre']:
            raise ValueError("terminal map does not match branch data")
        s.rot = (Fr(11, 61), Fr(60, 61))
        s.io = [(Fr(a), Fr(b)) for a, b in iota]
        s.D = [[add(mul(cj(s.rot), s.Z[a][b]), (Fr(1, 5) / s.S[a], Om * s.tau[a]) if a == b else ZERO) for b in range(n)] for a in range(n)]
        s.E = [csum(mul(s.D[a][b], s.io[b]) for b in range(n)) for a in range(n)]
        s.rs = ref.rs if ref else [sq(e) for e in s.E]
        s.nominal = [mul(s.io[k], inv(s.E[k])) for k in range(n)]
        # The proposed coefficients are input data. Do not solve for them here.
        s.c = [(Fr(a), Fr(b)) for a,b in cert['setpoints']]
        s.Y = refine(s.D, [range(n)] * n, [[(Fr(int(i == j)), Fr(0)) for j in range(n)] for i in range(n)], Fr(1, 10 ** 40))
        s.Y = [[(dy(z[0]), dy(z[1])) for z in r] for r in s.Y]

    def field(s, E, io):
        """raw closed loop in the frame rotating at Om, currents pre-rotated by phi.  Returns E', iota', |nu|"""
        dE, dI, nus = [], [], []
        for k in range(s.n):
            v = mul(cj(s.rot), csum(mul(s.Z[k][j], io[j]) for j in range(s.n)))
            W = sub(sub(E[k], v), sc(Fr(1, 5) / s.S[k], io[k]))
            nu = ZERO
            if sq(io[k]) == s.I[k] ** 2 and re_ip(io[k], W) > 0:
                nu = sc(re_ip(io[k], W) / s.I[k] ** 2, io[k])
            nn = re_ip(io[k], nu) / s.I[k]
            nus.append(nn)
            dI.append(sub(sc(1 / s.tau[k], sub(W, nu)), mul((Fr(0), s.Om), io[k])))
            c = (s.c[k][0], s.c[k][1] / (1 + s.gam * max(Fr(0), nn - Fr(1, 10))))
            g = add(mul(c, E[k]), sc(10 * s.S[k] * (1 - sq(E[k]) / s.rs[k]), E[k]))
            dE.append(sub(sc(s.eta[k], sub(g, io[k])), mul((Fr(0), s.Om), E[k])))
        return dE, dI, nus

    def B(s, kap, a, b):
        """bilinear storage form: W(z) = B(z,z)"""
        (e, d), (f, g) = a, b
        t = sum(re_ip(e[k], f[k]) / s.eta[k] / 2 + (1 - kap) * s.tau[k] * re_ip(d[k], g[k]) / 2 for k in range(s.n))
        for p, q in ((e, g), (f, d)):
            for k in range(s.n):
                if p[k] != ZERO:
                    t -= kap / 2 * re_ip(p[k], csum(mul(s.Y[k][j], sc(s.tau[j], q[j])) for j in range(s.n) if q[j] != ZERO))
        return t


def ldl_positive(M):
    """exact LDL^T of a 2^-60 rounding minus its Gershgorin error"""
    n = len(M)
    if any(M[i][j] != M[j][i] for i in range(n) for j in range(i)):
        return False
    A = [[Fr(round(M[i][j] * 2 ** 60), 2 ** 60) - (Fr(n, 2 ** 60) if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            g = A[i][k] / A[k][k]
            for j in range(k + 1, i + 1):
                A[i][j] -= g * A[j][k]
                A[j][i] = A[i][j]
    return True


def validate(cert):
    net = cert['net']
    if set(net) != {'name','nbus','load','gen','Imax','shunt','branch'}:
        raise ValueError("network schema")
    expected = {'net','iota_pre','trip','Omega','gamma','c','kappa','lam','eps','zeta','theta','t_clear',
                'Z_pre','Z_post','controller','setpoints'}
    if cert['trip']:
        expected.add('iota')
    elif Fr(cert['Omega']) != 0 or cert['Z_pre'] != cert['Z_post']:
        raise ValueError("no-trip witness")
    if set(cert) != expected or cert['controller'] != dict(law="spro",wf="0",mp="3/1000",alpha="10",R="1/5",
                                                            kc="377",n0="1/10",rotation=["11/61","60/61"]):
        raise ValueError("unsupported law or parameters")
    if not (all(0 < Fr(cert[k]) < 1 for k in ('kappa','eps','zeta')) and
            all(Fr(cert[k]) > 0 for k in ('c','theta','lam')) and
            all(Fr(cert[k]) >= 0 for k in ('gamma','t_clear'))):
        raise ValueError("scalar domain")
    N, gen = net['nbus'], net['gen']
    n = len(gen)
    if type(N) != int or N < 1 or n < 1 or len(set(gen)) != n or len(net['shunt']) != N:
        raise ValueError("dimensions")
    if any(type(g) != int or not 0 <= g < N for g in gen):
        raise ValueError("terminal index")
    if any(len(a) != n for a in (net['Imax'],cert['iota_pre'],cert.get('iota',gen),cert['setpoints'])):
        raise ValueError("incomplete vectors")
    if min(map(Fr, net['Imax'])) <= 0 or Fr(net['load']) <= 0 or any(Fr(g)<0 for g,b in net['shunt']):
        raise ValueError("invalid rating or load")
    for a,b,r,x,t in net['branch']:
        if not (type(a)==type(b)==int and 0<=a<N and 0<=b<N and a!=b and min(Fr(r),Fr(x),Fr(t))>0):
            raise ValueError("invalid line")
    trip = cert['trip']
    if len(set(trip)) != len(trip) or any(type(k)!=int or not 0<=k<len(net['branch']) for k in trip):
        raise ValueError("trip indices")


def verify(cert):
    validate(cert)
    kap, c, eps, th, lam, zeta, gam = (Fr(cert[k]) for k in ('kappa', 'c', 'eps', 'theta', 'lam', 'zeta', 'gamma'))
    pre = Model(cert, (), cert['iota_pre'], Fr(0))
    m = Model(cert, tuple(cert['trip']), cert['iota'], Fr(cert['Omega']), pre) if cert['trip'] else pre
    n, N, out = m.n, range(m.n), {}
    dE, dI, _ = m.field(m.E, m.io)
    out['A_exact_equilibrium_of_raw_law'] = all(z == ZERO for z in dE + dI) and all(sq(m.io[k]) < m.I[k] ** 2 for k in N)
    out['A_pre_interior'] = all(sq(a) < i*i for a,i in zip(pre.io,pre.I))
    dif = [sq(sub(a,b)) for a,b in zip(pre.nominal,m.c)]
    out['A_setpoint_mismatch_below_1e_8'] = max(dif) < Fr(1,10**16)
    if not all(out.values()):
        return out, 0, None
    # constants, from scratch
    r = [root_up(sq(e)) for e in m.E]
    ai = [root_up(sq(z)) for z in m.io]
    aY = [[root_up(sq(z)) for z in row] for row in m.Y]
    # coercivity through norms: kap^2/(1-kap) Y T Y^H <= zeta/eta follows from an exact LDL^T
    H = [[sub((zeta / m.eta[i] if i == j else Fr(0), Fr(0)), sc(kap ** 2 / (1 - kap), csum(sc(m.tau[l], mul(m.Y[i][l], cj(m.Y[j][l]))) for l in N))) for j in N] for i in N]
    out['B_coercive'] = ldl_positive([[H[i][j][0] for j in N] + [-H[i][j][1] for j in N] for i in N] + [[H[i][j][1] for j in N] + [H[i][j][0] for j in N] for i in N])
    cap = [2 * c * x / (1 - zeta) for x in m.eta]                      # |e_k|^2 <= cap_k on {W <= c}
    rho = [root_up(cap[k] / sq(m.E[k])) for k in N]
    u = [root_up(sum(aY[j][k] ** 2 * cap[j] for j in N)) for k in N]
    yt = [sum(aY[k][j] * m.tau[j] * (m.I[j] + ai[j]) for j in N) for k in N]
    rt = Fr(math.isqrt(int(gam / 10 * 10 ** 24)), 10 ** 12)
    mb = gam / (1 + rt) ** 2
    q = [abs(z[1]) for z in m.c]
    out['B_saturation_slack'] = all((1 - kap) * (m.I[k] - ai[k]) > kap * u[k] + mb * q[k] * r[k] * (rho[k] * r[k] + kap * m.eta[k] * (1 + rho[k]) * yt[k]) for k in N)
    supply = sum(root_up(dif[k]) * r[k]*(1+rho[k]) * (rho[k]*r[k]+kap*m.eta[k]*yt[k]) for k in N if dif[k])
    out['B_held_setpoint_tube'] = supply < lam*c
    a = [10 * m.S[k] * sq(m.E[k]) / m.rs[k] for k in N]
    sig = [mul(m.io[k], inv(m.E[k])) for k in N]
    D1 = [[sub(csum(mul(m.Y[i][l], m.D[l][j]) for l in N), (Fr(int(i == j)), Fr(0))) for j in N] for i in N]
    cf = [kap * m.eta[k] * a[k] * r[k] * rho[k] * (3 + rho[k]) / 2 for k in N]
    beta = 9 / (8 * eps) - 1

    def form(e, d):
        """lower bound of -dW/dt with no multiplier terms, evaluated as a scalar"""
        ne, nd = [k for k in N if e[k] != ZERO], [k for k in N if d[k] != ZERO]
        YTd = [csum(mul(m.Y[k][j], sc(m.tau[j], d[j])) for j in nd) if nd else ZERO for k in N]
        t = Fr(0)
        for k in ne:
            w = mul(e[k], inv(m.E[k]))
            t += kap * re_ip(e[k], csum(mul(m.Y[k][j], e[j]) for j in ne)) - sig[k][0] * sq(e[k])
            t += a[k] * sq(m.E[k]) * (2 * (1 - eps) * w[0] ** 2 - beta * rho[k] ** 2 * sq(w)) - cf[k] * th * m.S[k] * sq(w)
            lin = sc(m.eta[k], sub(mul(sig[k], e[k]), sc(2 * a[k] * w[0], m.E[k])))
            t += kap * re_ip(lin, YTd[k])
            if nd:
                t -= kap * re_ip(e[k], csum(mul(D1[k][j], d[j]) for j in nd))
        if nd:
            for k in N:
                t -= cf[k] / (th * m.S[k]) * sq(YTd[k])
        for k in nd:
            t += (1 - kap) * re_ip(d[k], csum(mul(m.D[k][j], d[j]) for j in nd)) - kap * m.eta[k] * re_ip(d[k], YTd[k])
        return t
    if not all(out.values()):
        return out, 0, None
    nx, basis = 4 * n, []
    scale = [Fr(1 / math.sqrt(float(m.S[k]))).limit_denominator(100) for k in N]
    if min(scale) <= 0:
        raise ArithmeticError("singular scaling")
    for t in range(nx):
        k, e, d = t % n, [ZERO] * n, [ZERO] * n
        val = (scale[k], Fr(0)) if (t // n) % 2 == 0 else (Fr(0), scale[k])
        if t < 2 * n:
            e[k] = mul(val, m.E[k])
        else:
            d[k] = sc(m.S[k], val)
        basis.append((e, d))
    gen = ([mul((Fr(0), Fr(1)), z) for z in m.E], [mul((Fr(0), Fr(1)), z) for z in m.io])
    ell = [m.B(kap, b, gen) for b in basis]
    K = Fr(round(300 / sum(x * x for x in ell)))
    dg = [form(*b) for b in basis]
    plus = lambda x, y: ([add(p, q_) for p, q_ in zip(x[0], y[0])], [add(p, q_) for p, q_ in zip(x[1], y[1])])
    M = [[Fr(0)] * nx for _ in range(nx)]
    for i in range(nx):
        for j in range(i + 1):
            f = dg[i] if i == j else (form(*plus(basis[i], basis[j])) - dg[i] - dg[j]) / 2
            M[i][j] = M[j][i] = f - lam * m.B(kap, basis[i], basis[j]) + K * ell[i] * ell[j]
    out['B_decrease_form_positive'] = ldl_positive(M)
    # C: random states of the certified set, raw vector field, exact arithmetic
    rnd, bad, tried, satd = random.Random(5), 0, 0, 0
    xs = (m.E, m.io)
    tested = active = 0
    while tried < 12:
        size = rnd.choice((.2, .6, .95))
        e = [sc(Fr(size * rnd.uniform(-1, 1)) * rho[k], mul((Fr(rnd.uniform(-.3, .3)), Fr(rnd.uniform(-1, 1))), m.E[k])) for k in N]
        io = []
        for k in N:
            if rnd.random() < .5:                         # rational point ON the current limit
                w = Fr(math.tan(cmath.phase(fl(m.io[k])) / 2 + rnd.uniform(-.4, .4))).limit_denominator(10 ** 6)
                io.append(sc(m.I[k] / (1 + w * w), (1 - w * w, 2 * w)))
            else:
                io.append(add(m.io[k], sc((m.I[k] - ai[k]) * Fr(rnd.uniform(0, .7)), (Fr(rnd.uniform(-1, 1)), Fr(rnd.uniform(-1, 1))))))
        E = [add(x, y) for x, y in zip(m.E, e)]
        z = (E, io)
        # gauge: rational unit rotation close to the minimiser of the phase-dependent storage
        b0, b1 = m.B(kap, z, xs), m.B(kap, z, gen)
        t = Fr(math.tan(math.atan2(float(b1), float(b0)) / 2)).limit_denominator(10 ** 15)
        rt_ = ((1 - t * t) / (1 + t * t), -2 * t / (1 + t * t))
        z = ([mul(rt_, p) for p in E], [mul(rt_, p) for p in io])
        dz = ([sub(p, q_) for p, q_ in zip(z[0], xs[0])], [sub(p, q_) for p, q_ in zip(z[1], xs[1])])
        W = m.B(kap, dz, dz)
        if W > c:
            shrink = Fr(1, 2)                             # pull the voltage in; keep the currents
            z = ([add(x, sc(shrink ** 6, sub(p, x))) for p, x in zip(z[0], m.E)], z[1])
            dz = ([sub(p, q_) for p, q_ in zip(z[0], xs[0])], dz[1])
            W = m.B(kap, dz, dz)
            if W > c:
                tried += 1
                continue
        f0, f1, nus = m.field(*z)
        tried += 1
        satd += any(x > 0 for x in nus)
        active += gam > 0 and any(x > Fr(1,10) for x in nus)
        tested += 1
        # Test the EXACT minimum over phase even after changing the trial voltage.
        # A sqrt(h) <= B is decided by signs and rational squares.
        f = f0,f1
        ip = lambda u,v: m.B(kap,u,v)
        b0,b1 = ip(z,xs),ip(z,gen)
        h = b0*b0+b1*b1
        A = 2*ip(z,f) + lam*(ip(z,z)+ip(xs,xs))
        B = 2*(b0*ip(f,xs)+b1*ip(f,gen)+lam*h)
        good = (A <= 0 or A*A*h <= B*B) if B >= 0 else (A < 0 and A*A*h >= B*B)
        bad += not (h>0 and good and all(sq(z[1][k])<=m.I[k]**2 for k in N))
    out['C_no_counterexample'] = bad == 0
    # fault-agnostic clearing time
    tc = Fr(cert['t_clear'])
    if tc:
        ee = [root_up(sq(sub(x, y))) + tc * m.eta[k] * (max(sig[k][0], 0) * rho[k] * r[k] + m.I[k] + ai[k] + (q[k] + root_up(dif[k])) * r[k] * (1 + rho[k]) + a[k] * r[k] * rho[k] ** 3 / 8)
              for k, (x, y) in enumerate(zip(pre.E, m.E))]
        W = sum(ee[k] ** 2 / m.eta[k] / 2 + (1 - kap) * m.tau[k] * (m.I[k] + ai[k]) ** 2 / 2 + kap * ee[k] * yt[k] for k in N)
        out['B_clearing_time'] = W <= c and all(ee[k]**2 < rho[k]**2 * sq(m.E[k]) for k in N)
    fm = dict(I=[float(z) for z in m.I], tc=float(tc), tested=tested, active=active, tube=float(supply/(lam*c)), E=[fl(z) for z in m.E], io=[fl(z) for z in m.io], tau=[float(x) for x in m.tau], eta=[float(x) for x in m.eta],
              Y=[[fl(z) for z in row] for row in m.Y], c=float(c), kap=float(kap), lam=float(lam))
    return out, satd, fm


def trajectory(a):
    fm, T = a
    kap, eta, tau, Y = fm['kap'], np.array(fm['eta']), np.array(fm['tau']), np.array(fm['Y'])
    n = len(eta)

    def herm(x, y):
        return (np.vdot(x[0] / eta, y[0]) + (1 - kap) * np.vdot(tau * x[1], y[1]) - kap * (np.vdot(x[0], Y @ (tau * y[1])) + np.vdot(Y @ (tau * x[1]), y[0]))) / 2
    xs, I = (np.array(fm['E']), np.array(fm['io'])), np.array(fm['I'])
    w0 = herm(xs, xs).real
    Wc = None
    if not T['rows'] or not 0 <= T['peak'] <= 1+1e-9:
        return False, 0.
    # Fixed 1 ms output, plus the exact event sample. No skipped first sample.
    times = [round(fm['tc'],6)]
    for k in range(1,601):
        if k%5 == 0 and k<=40 or k%50 == 0:
            times.append(round(fm['tc']+k*.001,6))
    if [r[0] for r in T['rows']] != times:
        return False, 0.
    for r in T['rows']:
        q = np.array(r[1:]).reshape(n, 4)
        if not (np.isfinite(q).all() and (q[:,0]>0).all() and (q[:,2]>=0).all() and
                (q[:,2] <= T['peak']+1e-10).all()):
            return False, 0.
        z = (q[:,0]*np.exp(1j*q[:,1]), q[:,2]*I*np.exp(1j*(q[:,3]+math.atan2(60,11))))
        W = herm(z,z).real+w0-2*abs(herm(z,xs))
        if Wc is None:
            Wc = W
        if not (-1e-12 <= W <= fm['c'] and W <= Wc*math.exp(-fm['lam']*(r[0]-times[0]))*(1+1e-6)+1e-8*fm['c']):
            return False, Wc/fm['c']
    return True, Wc/fm['c']


def drift_law():
    """Independent polar RK4 while saturated. Compare to a steady rotating pair."""
    I, r2, q, eta, R, tau = 1.2, 1.1, -.8, .003*377, .2, .2/377
    out = {}
    for gam in (0.,5.):
        def f(a,d):
            normal = a*math.cos(d) - R*I
            if normal <= 0:
                raise ValueError("left the active circle")
            w = eta*(q/(1+gam*max(0.,normal-.1)) + I*math.sin(d)/a)
            return eta*((.75+10*(1-a*a/r2))*a-I*math.cos(d)), w-a*math.sin(d)/(tau*I), w
        # Solve both steady equations, including the finite current lag.
        a,d = math.sqrt(r2),0.
        for _ in range(40):
            a = math.sqrt(r2*(1+(.75-I*math.cos(d)/a)/10))
            d = math.asin(tau*I*f(a,d)[2]/a)
        target = f(a,d)[2]
        residual = max(map(abs,f(a,d)[:2]))
        y = np.array([math.sqrt(r2),0.,0.])
        h = .0002
        F = lambda z: np.array(f(z[0],z[1]))
        for k in range(5000):
            u=F(y)
            v=F(y+h*u/2)
            w=F(y+h*v/2)
            z=F(y+h*w)
            y += h/6*(u+2*v+2*w+z)
            if k == 3999:
                phase = y[2]
        slope = (y[2]-phase)/.2
        out[gam] = residual < 1e-12 and abs(slope-target)<1e-7, slope
    return out


def coverage(certs,traj):
    expected = [(i,b) for i,c in enumerate(certs) if Fr(c['t_clear'])>0 for b in range(c['net']['nbus'])]
    actual = [(t['certificate'],t['bus']) for t in traj]
    return bool(certs and expected) and sorted(actual)==expected and all(type(i)==type(b)==int for i,b in actual)


def read(path):
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError("duplicate key")
        return dict(pairs)
    with open(path) as fp:
        return json.load(fp,object_pairs_hook=unique)


def check_settings(settings):
    """Bind reported comparison settings to the tested gains. No stability inference."""
    expected = {
        'droop':dict(ctrl=0, mp=.003, mq=.1, wc=31.4),
        'dvoc':dict(ctrl=1, mp=.01, alpha=2., phi=math.pi/2),
        'dvoc_stiff':dict(ctrl=1, mp=.003, alpha=10., phi=math.pi/2),
        'spro':dict(ctrl=2, mp=.003, alpha=10., phi=math.atan2(60,11),gam=5.,n0=.1)}
    expected['spro_nofilter'] = dict(expected['spro'],wf=0.)
    expected['spro_noretract'] = dict(expected['spro'],gam=0.)
    return settings == expected


def main():
    certs, traj = read(sys.argv[1])['certificates'], read(sys.argv[2])
    if len(sys.argv)>3 and not check_settings(read(sys.argv[3])["settings"]):
        raise ValueError("changed comparison gains")
    if not coverage(certs,traj):
        raise ValueError("incomplete certificate or trajectory coverage")
    with Pool(min(14,os.cpu_count() or 1)) as P:
        V = P.map(verify,certs,chunksize=1)
        failed = [(k,[a for a,b in v[0].items() if not b]) for k,v in enumerate(V) if not all(v[0].values())]
        if failed:
            raise ValueError(f"invalid certificates {failed}")
        T = P.map(trajectory,[(V[t['certificate']][2],t) for t in traj],chunksize=4)
    dl = drift_law()
    rep = dict(certificates=len(V), cleared=sum(bool(v[2]['tc']) for v in V),
               raw_states=sum(v[2]['tested'] for v in V), saturated=sum(v[1] for v in V),
               retracting=sum(v[2]['active'] for v in V), max_tube_fraction=max(v[2]['tube'] for v in V),
               trajectories=len(T), trajectories_verified=sum(bool(t[0]) for t in T),
               max_W_at_clearing_over_c=round(max(t[1] for t in T),6),
               drift_law_verified=all(v[0] for v in dl.values()), drift_speeds=[v[1] for v in dl.values()])
    print(json.dumps(rep))
    return 0 if len(T)==rep['trajectories_verified'] and rep['drift_law_verified'] and rep['retracting'] else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ArithmeticError,ValueError,TypeError,KeyError,IndexError,np.linalg.LinAlgError) as exc:
        sys.exit(f"rejected: {exc}")
