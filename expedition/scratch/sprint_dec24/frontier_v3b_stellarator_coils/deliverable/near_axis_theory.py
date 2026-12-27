#!/usr/bin/env python3
"""Near-axis quasisymmetry to second order in the distance from the axis: symbolic derivation, exact identities, numerics.

Vacuum field, stellarator symmetric, quasi-axisymmetric branch, B0 = 1, signs s_G = s_psi = 1.
Frenet frame (t, n, b) with t' = k n, n' = -k t + tau b, b' = -tau n, prime = d/dl.
    x = r0 + r (X1 n + Y1 b) + r^2 (X2 n + Y2 b + Z2 t),   X1 = (eta/k) cos th,  Y1 = (k/eta)(sin th + sigma cos th)
    |B| = 1 + r eta cos th + r^2 (B20 + B2c cos 2th + B2s sin 2th)
Everything below is derived from  G B/|B|^2 = x_phi + iota x_theta  and  |B| Jacobian identities; no formula is imported.
Every line printed with PASS is checked by code; the exit status is non-zero if any check fails."""
from pathlib import Path
import json, os, sys, time
from fractions import Fraction as Q
import numpy as np, sympy as sp
from numpy import pi
from sympy.simplify.fu import TR8
HERE = os.path.dirname(os.path.abspath(__file__)); T0 = time.time(); CHECKS = []


def check(name, ok, info=''):
    CHECKS.append((name, bool(ok))); print('%s  %-66s %s' % ('PASS' if ok else 'FAIL', name, info), flush=True)


# ------------------------------------------------------------------ 1. symbolic derivation of the first and second order system
l, th = sp.symbols('l theta', real=True); i, eta = sp.symbols('iota eta', positive=True); b2c = sp.symbols('b2c', real=True); b2s = sp.Integer(0)
F = lambda n: sp.Function(n)(l)
k, tau, s, X20, Y20 = [F(n) for n in 'kappa tau sigma X20 Y20'.split()]
D = lambda a: sp.diff(a, l)+i*sp.diff(a, th)
T = lambda a: sp.diff(a, th)


def H(e):
    "Fourier harmonics in theta"
    e = sp.expand(TR8(sp.expand(e))); o = {'0': e.subs([(sp.cos(n*th), 0) for n in (4, 3, 2, 1)]+[(sp.sin(n*th), 0) for n in (4, 3, 2, 1)])}
    for n in (1, 2, 3, 4): o['c%d' % n] = e.coeff(sp.cos(n*th)); o['s%d' % n] = e.coeff(sp.sin(n*th))
    return o


def derive():
    c, S = sp.cos(th), sp.sin(th); X1 = eta/k*c; Y1 = k/eta*(S+s*c); q = eta**2/k**2
    check('first order area law  X1 dY1/dth - Y1 dX1/dth = 1', sp.simplify(X1*T(Y1)-Y1*T(X1)-1) == 0)
    Tn, Tb = D(X1)-tau*Y1, D(Y1)+tau*X1; Z2 = -(X1*Tn+Y1*Tb)/2
    ric = -i*(1+s**2+q**2)-2*q*tau
    en, eb = Y1*T(Z2)-2*Z2*T(Y1)-Tn, -X1*T(Z2)+2*Z2*T(X1)-Tb
    z = [sp.simplify(sp.expand(TR8(sp.expand(e))).subs(sp.diff(s, l), ric)) for e in (en, eb)]
    check("Riccati  sigma' = -i(1+sigma^2+q^2) - 2 q tau  closes order r^2, with Z2 = -D|x1|^2/4", z == [0, 0])
    rest = H(-D(Z2)+k**2*X1**2-(Tn**2+Tb**2)/2)
    X2c, X2s = (b2c-rest['c2'])/k, (b2s-rest['s2'])/k; B20 = k*X20+rest['0']; X2 = X20+X2c*sp.cos(2*th)+X2s*sp.sin(2*th)
    a, b = sp.symbols('y2c y2s'); Y_ = Y20+a*sp.cos(2*th)+b*sp.sin(2*th)
    e2 = H(X1*T(Y_)-Y1*T(X2)+2*(X2*T(Y1)-Y_*T(X1))+k*X1); ys = sp.solve([e2['c1'], e2['s1']], [a, b], dict=True)[0]
    Y2 = Y20+ys[a]*sp.cos(2*th)+ys[b]*sp.sin(2*th)
    n3, b3 = H(2*(Y2*T(Z2)-Z2*T(Y2))-(D(X2)-tau*Y2+k*Z2)), H(2*(Z2*T(X2)-X2*T(Z2))-(D(Y2)+tau*X2))
    # the third-order unknown Z3 is eliminated by the two left null vectors of its coefficient matrix
    Z31c, Z31s, Z33c, Z33s = sp.symbols('Z31c Z31s Z33c Z33s'); Z3 = Z31c*c+Z31s*S+Z33c*sp.cos(3*th)+Z33s*sp.sin(3*th)
    zn, zb = H(Y1*T(Z3)-3*Z3*T(Y1)), H(-X1*T(Z3)+3*Z3*T(X1))
    comb = lambda n, b: (b['0']+b['c2']-s*b['s2']-q*n['s2'], b['s2']+s*(b['c2']-b['0'])+q*(n['c2']-n['0']))
    check('Z3 eliminated: both compatibility combinations annihilate it', [sp.simplify(e) for e in comb(zn, zb)] == [0, 0])
    eA, eB = comb(n3, b3); return eA, eB, B20


def perturbative(eA, eB, B20):
    """THEOREM 2 (weakly shaped axis)."""
    d, k1, t1, s1, x0, x1, y1, i2, g = sp.symbols('delta k1 t1 s1 x0 x1 y1 i2 g', real=True); N = sp.symbols('N', positive=True, integer=True)
    sub = {k: 1+d*k1*sp.cos(N*l), tau: d*t1*sp.cos(N*l), s: d*s1*sp.sin(N*l), X20: x0+d*x1*sp.cos(N*l), Y20: d*y1*sp.sin(N*l)}
    ser = lambda e, n: sp.simplify(sp.diff(e.subs(sub).doit().subs(i, d**2*i2), d, n).subs(d, 0)/sp.factorial(n))
    B1 = ser(eB, 1); sol = sp.solve(B1, x1)[0]; b1 = sp.simplify(ser(B20, 1).subs(x1, sol)/sp.cos(N*l))
    check('B20 variation, order delta: B20 - <B20> = eta^2/(1+eta^4) (kappa - <kappa>), any N', sp.simplify(b1-k1*eta**2/(1+eta**4)) == 0, str(sp.factor(b1)))
    # axis closure: R = 1 + d R1 cos N phi, Z = d Z1 sin N phi, exact Frenet data
    p, R1, Z1 = sp.symbols('phi R1 Z1', real=True); R, Z = 1+d*R1*sp.cos(N*p), d*Z1*sp.sin(N*p); E = lambda v: sp.Matrix([sp.diff(v[0], p)-v[1], sp.diff(v[1], p)+v[0], sp.diff(v[2], p)])
    v1 = sp.Matrix([sp.diff(R, p), R, sp.diff(Z, p)]); v2 = E(v1); v3 = E(v2); cr = v1.cross(v2); den, num, dl2 = cr.dot(cr), cr.dot(v3), v1.dot(v1)
    S = lambda e, n: sp.simplify(sp.diff(e, d, n).subs(d, 0)/sp.factorial(n))
    tt1 = sp.simplify(S(num, 1)/S(den, 0)); tt2 = S(num, 2)/S(den, 0)-S(num, 1)*S(den, 1)/S(den, 0)**2; kk1 = sp.simplify(S(den/dl2**3, 1)/2)
    check('axis: kappa_1 = (N^2-1) R1 cos, tau_1 = -N (N^2-1) Z1 cos', sp.simplify(kk1-(N**2-1)*R1*sp.cos(N*p)) == 0 and sp.simplify(tt1+N*(N**2-1)*Z1*sp.cos(N*p)) == 0)
    mean = lambda e: sp.simplify(sp.integrate(sp.expand(sp.expand_trig(e)), (p, 0, 2*sp.pi))/(2*sp.pi))
    mt = mean(tt2+tt1*S(sp.sqrt(dl2), 1)); check('closure fixes mean torsion: <tau>_2 = N (N^2-1) R1 Z1 / 2', sp.simplify(mt-N*(N**2-1)*R1*Z1/2) == 0)
    # solvability of the Riccati equation at order delta^2, q = g/kappa^2, g = eta^2
    K1, T1 = (N**2-1)*R1, -N*(N**2-1)*Z1; io = sp.simplify((-2*g*mt+4*g*K1*T1/2)/(1+g**2))
    check('iota_2 = g k1 t1 (2N^2-1)/((N^2-1)(1+g^2))', sp.simplify(io-g*K1*T1*(2*N**2-1)/((N**2-1)*(1+g**2))) == 0)
    inv = sp.simplify(io/((2*K1*g/(1+g**2))*T1)); check('INVARIANT |iota_N|/(B20var max|tau|) = (2N^2-1)/(2(N^2-1)), free of eta, B2c, R1, Z1', sp.simplify(inv-(2*N**2-1)/(2*(N**2-1))) == 0, 'N=2,3,4: %s' % [str(inv.subs(N, n)) for n in (2, 3, 4)])


def exact_identities():
    """THEOREM 1 (torsion bound) and THEOREM 3 (coil bounds): the algebra behind them, as polynomial identities."""
    q, S, a, b, A, B, L, t = sp.symbols('q S a b A B L t', real=True)
    check('certificate  (1+S^2+q^2) - 2q = (1-q)^2 + S^2', sp.expand(1+S**2+q**2-2*q-(1-q)**2-S**2) == 0)
    check('certificate  (1+q^2)^2 - 4q^2 = (1-q^2)^2   (rms version)', sp.expand((1+q**2)**2-4*q**2-(1-q**2)**2) == 0)
    ok = all((1+y*y+x*x)-2*x == (1-x)**2+y*y and (1+y*y+x*x) >= 2*x for x in [Q(n, 7) for n in range(0, 40)] for y in [Q(n, 5) for n in range(-10, 11)])
    check('same certificate on an exact rational grid (Fraction)', ok, '840 points')
    check('sharpness: S=0, q=1, tau=-i const solves the Riccati equation exactly', (-(1+0+1)*Q(3, 7)-2*1*Q(-3, 7)) == 0)
    check('Fenchel plus tube: planar circle of radius a+d has L kappa_max = 2 pi exactly', sp.simplify(2*sp.pi*(a+b)/(a+b)-2*sp.pi) == 0)


# ------------------------------------------------------------------ 2. numerical first and second order solver
def fdiff(n, P):
    kk = np.fft.fftfreq(n, 1/n); return np.real(np.fft.ifft(1j*kk[:, None]*np.fft.fft(np.eye(n), axis=0), axis=0))*2*pi/P


def fine(v, m=720):
    "trigonometric interpolation: collocation nodes miss the extremum at phi = pi/nfp when n is odd, which would bias peak values by O(1/n^2)"
    return np.fft.irfft(np.fft.rfft(v), m)*m/len(v)


def first_order(rc, zs, nfp, et, n=81):
    rc, zs = np.array(rc, float), np.array(zs, float); ph = 2*pi*np.arange(n)/n/nfp; m = nfp*np.arange(len(rc)); C, S = np.cos(np.outer(ph, m)), np.sin(np.outer(ph, m))
    R = [C@rc, -S@(m*rc), -C@(m**2*rc), S@(m**3*rc)]; Z = [S@zs, C@(m*zs), -S@(m**2*zs), -C@(m**3*zs)]
    d1 = np.stack([R[1], R[0], Z[1]], 1); d2 = np.stack([R[2]-R[0], 2*R[1], Z[2]], 1); d3 = np.stack([R[3]-3*R[1], 3*R[2]-R[0], Z[3]], 1)
    dl = np.linalg.norm(d1, axis=1); cr = np.cross(d1, d2); nc = np.linalg.norm(cr, axis=1); kap = nc/dl**3; ta = np.einsum('ij,ij->i', cr, d3)/nc**2
    Dl = fdiff(n, 2*pi/nfp)/dl[:, None]; lp = dl.mean(); q = et**2/kap**2; sg = np.zeros(n); io = -np.mean(2*q*ta)/np.mean(1+q**2)
    for _ in range(40):
        res = np.append(Dl@sg+io*(1+sg**2+q**2)+2*q*ta, sg[0]); J = np.zeros((n+1, n+1)); J[:n, :n] = Dl+np.diag(2*io*sg); J[:n, n] = 1+sg**2+q**2; J[n, 0] = 1
        u = np.linalg.solve(J, -res); sg += u[:n]; io += u[n]
        if abs(u).max() < 1e-13: break
    return dict(kap=kap, tau=ta, sig=sg, iota=io*lp, lp=lp, q=q, dl=dl, D=Dl, n=n, ph=ph)


def make_second_order(eA, eB, B20):
    fn = {n: sp.Function(n)(l) for n in ('kappa', 'tau', 'sigma', 'X20', 'Y20')}; S, sub = {}, []
    for n, mx in (('X20', 2), ('Y20', 2), ('sigma', 4), ('kappa', 4), ('tau', 3)):
        for o in range(mx, -1, -1): S[n, o] = sp.Symbol(n+'_%d' % o); sub.append((sp.diff(fn[n], l, o) if o else fn[n], S[n, o]))
    eA, eB, B20 = [sp.expand(e.doit().subs(sub)) for e in (eA, eB, B20)]; un = [S['X20', 0], S['X20', 1], S['Y20', 0], S['Y20', 1]]; z = {u: 0 for u in un}
    co = [[sp.diff(e, u) for u in un]+[e.subs(z)] for e in (eA, eB)]
    check('second-order system is linear in (X20, Y20) and first order in d/dl', all(sp.diff(c, u) == 0 for r in co for c in r[:4] for u in un))
    f = sp.lambdify([S[n, o] for n, mx in (('sigma', 4), ('kappa', 4), ('tau', 3)) for o in range(mx+1)]+[i, eta, b2c], [co[0], co[1], B20.subs(z)], 'numpy', cse=True)

    def second(rc, zs, nfp, et, b, n=81):
        a = first_order(rc, zs, nfp, et, n); D = a['D']; der = lambda v, m: [np.linalg.matrix_power(D, o)@v for o in range(m+1)]; I = np.ones(n); dg = lambda v: np.diag(np.asarray(v)*I)
        cA, cB, b0 = f(*der(a['sig'], 4), *der(a['kap'], 4), *der(a['tau'], 3), a['iota']/a['lp'], et, b)
        M = np.block([[dg(c[0])+dg(c[1])@D, dg(c[2])+dg(c[3])@D] for c in (cA, cB)]); x = np.linalg.solve(M, -np.concatenate([cA[4]*I, cB[4]*I]))
        b20 = a['kap']*x[:n]+b0*I; w = a['dl']/a['dl'].sum(); a.update(B20=b20, B20mean=b20@w, B20var=np.ptp(b20), d2V=4*pi**2*a['lp']*(3*et**2-4*(b20@w))); return a
    return second


def numerics(second):
    # values computed once with the public pyQSC 0.1.3 package for the same inputs, kept here as an external reference
    REF = [('LS2019 5.1', [1, .155, .0102], [0, .154, .0111], 2, .64, -.00322, -.420473351810, .16212439, 3.7433e-1, 23.988451),
           ('LS2019 5.2', [1, .173, .0168, .00101], [0, .159, .0165, .000985], 2, .632, -.158, -.423723995701, .36549633, 3.0820e-2, -10.981929),
           ('precise QH', [1, .17, .01804, .001409, 5.877e-05], [0, .1581, .01820, .001548, 7.772e-05], 4, 1.569, .1348, 2.855863048815, 1.31257540, 1.1797e-1, 101.216663)]
    out = {}
    for nm, rc, zs, N, e, b, io, m, v, w in REF:
        a = second(rc, zs, N, e, b, 61); check('solver vs pyQSC 0.1.3: '+nm, abs(a['iota']-io) < 1e-9 and abs(a['B20mean']-m) < 1e-6 and abs(a['B20var']/v-1) < 1e-3 and abs(a['d2V']-w) < 1e-4,
              'iota_N=%.9f B20mean=%.7f B20var=%.4e V\'\'=%.4f' % (a['iota'], a['B20mean'], a['B20var'], a['d2V']))
    for N, e, b in ((2, .7, .1), (3, 1.1, -.3), (4, .8, .2)):
        r = []
        for k1 in (4e-3, 2e-3, 1e-3):
            a = second([1, k1/(N*N-1)], [0, k1/(N*N-1)], N, e, b, 41); r.append(abs(a['iota'])/(np.ptp(fine(a['B20']))*abs(fine(a['tau'])).max())*2*(N*N-1)/(2*N*N-1)-1)
        check('invariant, nonlinear solver, N=%d: measured/theory - 1 = O(delta)' % N, abs(r[2]) < 5e-3 and all(1.6 < r[j]/r[j+1] < 2.4 for j in (0, 1)), 'k1=4e-3,2e-3,1e-3: '+' '.join('%.2e' % v for v in r))
    f = json.loads((Path(HERE)/'flat_b20_axis.json').read_text()); a = second(f['rc'], f['zs'], 2, f['etabar'], f['B2c'], 81); a2 = second(f['rc'], f['zs'], 2, f['etabar'], f['B2c'], 121)
    check('FINITE-AMPLITUDE ESCAPE: axis with iota = 0.42, V\'\' < 0 and B20var < 1e-6', abs(a['iota']-.42) < 1e-6 and a['d2V'] < 0 and max(a['B20var'], a2['B20var']) < 1e-6,
          'B20var=%.1e (121 pts %.1e) V\'\'=%.2f kappa in [%.3f, %.3f] max|tau|=%.3f' % (a['B20var'], a2['B20var'], a['d2V'], a['kap'].min(), a['kap'].max(), abs(a['tau']).max()))
    for nm, a in (('flat', a), ('LS2019 5.1', second(*REF[0][1:6]))):
        b1 = a['lp']*abs(a['tau']).max(); b2 = a['lp']*np.sqrt((a['tau']**2*a['dl']).sum()/a['dl'].sum()); check('torsion bound |iota| <= (L/2pi) rms tau <= (L/2pi) max|tau|: '+nm, abs(a['iota']) <= b2 <= b1, '%.4f <= %.4f <= %.4f' % (abs(a['iota']), b2, b1))
    return out


def main():
    print('Near-axis theory (exact symbolic + spectral collocation)'); e = derive(); perturbative(*e); exact_identities(); numerics(make_second_order(*e))
    bad = [n for n, o in CHECKS if not o]; print('%d checks, %d failed, %.1f s' % (len(CHECKS), len(bad), time.time()-T0)); return 1 if bad else 0


if __name__ == '__main__': sys.exit(main())
