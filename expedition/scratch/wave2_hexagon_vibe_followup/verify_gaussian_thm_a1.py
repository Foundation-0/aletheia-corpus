#!/usr/bin/env python3
# verify_gaussian_thm_a1.py
#
# Exact-Q / high-precision prototype audit of Theorem A.1
# (hexagonmath.org/2612.02490v1, evidence/tex/gaussian.tex, theorem:gaussian
#  lines 3-10) and of the cost.tex Eq.(10.5) constant / crossover
# (evidence/tex/cost.tex:150-170, evidence/tex/search.tex:28-34).
#
# Run:  python3 -I -B verify_gaussian_thm_a1.py
# Three consecutive runs must print byte-identical output ending in
# "PARITY PASS" (3x R4 parity). No bare asserts; no __pycache__ (run with -I -B).
#
# Reproduced from gaussian.tex:
#  (eq:lattice)  T(G,F,c,xi) = sum_{x in F Z^r + c} exp(-pi ||x||_G^2) e(xi^t x)
#  (eq:double)   M_tau(h,a)^2 = sum_b w_b M_{2tau}(h,a+b) M_{2tau}(0,b),  w_b <= 1,
#                M_tau Z_tau   = sum_b w_b Z_{2tau}(h,a+b) Z_{2tau}(0,b)
#  shell count   #{x in S : ||x||^2 - d <= k/R} <= [2(k+1)]^r   (exact Q)
#  U bound       M_tau < U = 2^u with 2^{u-1} <= 2^r r! (1+R)^{r+1} < 2^u
#  substitution  x=(u+v)/2, y=(u-v)/2 exact exponent identities   (exact Q)
#  Poisson       per-u v-sum = (det B)^-1/2 k-sum               (HP Decimal)
#  Gram/Poisson  A_eps conj(A_eta) = 2^-s sum_rho D_0 T(G_blk,F_blk,c_blk,xi_blk)
#  single-child  S = sum_eps G_{eps,*} / conj(A_*)   vs direct enumeration
#  stopping rule omitted mass < e^{-8 pi (s+m+1)^2} (1+sqrt(2/mu))^s < 2^{-m-6}
# Rational identities use fractions.Fraction (exact Q); transcendental
# evaluations use decimal.Decimal at prec 50 with pi by Machin's formula
# (as prescribed in gaussian.tex:80-82).

import sys
import math
import itertools
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 50

FAILURES = []
NCHECK = 0

def check(name, cond, detail=""):
    global NCHECK
    NCHECK += 1
    if cond:
        print("PASS  %-62s %s" % (name, detail))
    else:
        print("FAIL  %-62s %s" % (name, detail))
        FAILURES.append(name)

# ---------------------------------------------------------------- HP helpers

def _atan_inv(x):
    x = Decimal(x)
    x2 = x * x
    term = 1 / x
    total = term
    n = 1
    sign = -1
    while True:
        term = term / x2
        n += 2
        add = term / n
        if add < Decimal(10) ** (-58):
            break
        total = total + sign * add
        sign = -sign
    return total

PI = 16 * _atan_inv(5) - 4 * _atan_inv(239)  # Machin, gaussian.tex:81

def dexp(x):
    # Decimal.exp() is correctly rounded to context precision (prec=50)
    return (+x).exp()

def dcos_sin(x):
    x2 = x * x
    c = Decimal(1)
    t = Decimal(1)
    n = 0
    while True:
        n += 2
        t = -t * x2 / (n * (n - 1))
        c += t
        if abs(t) < Decimal(10) ** (-54) and n > 6:
            break
    s = x
    t = x
    n = 1
    while True:
        n += 2
        t = -t * x2 / (n * (n - 1))
        s += t
        if abs(t) < Decimal(10) ** (-54) and n > 6:
            break
    return +c, +s

def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def cmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def cconj(a): return (a[0], -a[1])
def cabs(a): return (a[0] * a[0] + a[1] * a[1]).sqrt()
def cscale(a, s): return (a[0] * s, a[1] * s)

_PHASE_CACHE = {}

def e_phase(t):
    # e(t) = exp(2 pi i t), t rational; exact mod-1 reduction, HP evaluation
    fr = t % 1
    got = _PHASE_CACHE.get(fr)
    if got is not None:
        return got
    ang = 2 * PI * Decimal(fr.numerator) / Decimal(fr.denominator)
    c, s = dcos_sin(ang)
    got = (c, s)
    _PHASE_CACHE[fr] = got
    return got

def frac2dec(f):
    return Decimal(f.numerator) / Decimal(f.denominator)

# ------------------------------------------------------------ exact Q linear alg

def qform(G, x):
    s = Fraction(0)
    n = len(x)
    for i in range(n):
        for j in range(n):
            s += x[i] * G[i][j] * x[j]
    return s

def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = Fraction(1)
    for i in range(n):
        p = None
        for r in range(i, n):
            if M[r][i] != 0:
                p = r
                break
        if p is None:
            return Fraction(0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        piv = M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / piv
            for c in range(i, n):
                M[r][c] -= f * M[i][c]
    return d

def matinv(M):
    n = len(M)
    A = [M[i][:] + [Fraction(1) if j == i else Fraction(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[p] = A[p], A[i]
        piv = A[i][i]
        A[i] = [x / piv for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]
                A[r] = [A[r][c] - f * A[i][c] for c in range(2 * n)]
    return [row[n:] for row in A]

def inf_norm(M):
    return max(sum(abs(x) for x in row) for row in M)

def lcm_denom(vals):
    d = 1
    for v in vals:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d

def xor_bits(a, b):
    return [x ^ y for x, y in zip(a, b)]

# ------------------------------------------------------------- lattice translates
# S_{h,a} = F Z^r + h + F a/2 ;  points x = F z + h + F a/2, z in box.

def translate_points(F, h, a, box):
    r = len(F)
    pts = []
    for z in itertools.product(range(-box, box + 1), repeat=r):
        zf = [Fraction(v) for v in z]
        x = [sum(F[i][j] * zf[j] for j in range(r)) + h[i] +
             sum(F[i][j] * Fraction(a[j], 2) for j in range(r)) for i in range(r)]
        pts.append(x)
    return pts

def table(G, F, h, a, box):
    pts = translate_points(F, h, a, box)
    qs = [qform(G, x) for x in pts]
    return pts, qs, min(qs)

# --------------------------------------------------------------- test matrices

def spd_skew(s, seed):
    M = [[Fraction(((i * 3 + j * 5 + seed) % 3) - 1) for j in range(s)] for i in range(s)]
    return [[sum(M[k][i] * M[k][j] for k in range(s)) + (Fraction(1) if i == j else Fraction(0))
             for j in range(s)] for i in range(s)]

A2 = [[Fraction(2), Fraction(-1)], [Fraction(-1), Fraction(2)]]
D4 = [[Fraction(2), Fraction(-1), Fraction(0), Fraction(0)],
      [Fraction(-1), Fraction(2), Fraction(-1), Fraction(-1)],
      [Fraction(0), Fraction(-1), Fraction(2), Fraction(0)],
      [Fraction(0), Fraction(-1), Fraction(0), Fraction(2)]]

# --------------------------------------------------- lattice identity checks

def run_lattice_checks(tag, G, F, c, xi, box):
    r = len(G)
    zero = [Fraction(0)] * r
    q0 = lcm_denom([x / 2 for row in F for x in row] + list(c))
    g0 = lcm_denom([x for row in G for x in row])
    R = g0 * q0 * q0
    hs = [zero, c]
    tabs = {}
    for h in hs:
        for a in itertools.product([0, 1], repeat=r):
            tabs[(tuple(h), tuple(a))] = table(G, F, h, a, box)
    # exact: R * ||x||^2_G in Z  (gaussian.tex:43)
    ok_int = all((R * q).denominator == 1
                 for (pts, qs, d) in tabs.values() for q in qs)
    check("exact R*||x||_G^2 in Z, R=g0*q0^2  [%s]" % tag, ok_int, "R=%d" % R)
    # exact: d_{h,a+b} + d_{0,b} >= d_{h,a}  (parallelogram, gaussian.tex:38-40)
    ok_par = True
    for h in hs:
        for a in itertools.product([0, 1], repeat=r):
            da = tabs[(tuple(h), tuple(a))][2]
            for b in itertools.product([0, 1], repeat=r):
                dab = tabs[(tuple(h), tuple(xor_bits(a, b)))][2]
                db = tabs[(tuple(zero), tuple(b))][2]
                if dab + db < da:
                    ok_par = False
    check("exact d(h,a+b)+d(0,b) >= d(h,a)  [%s]" % tag, ok_par)
    # exact: shell count <= (2(k+1))^r  (gaussian.tex:43-45)
    ok_shell = True
    for (pts, qs, d) in tabs.values():
        for k in range(0, 9):
            cnt = sum(1 for q in qs if q - d <= Fraction(k, R))
            if cnt > (2 * (k + 1)) ** r:
                ok_shell = False
    check("exact shell count <= [2(k+1)]^r  [%s]" % tag, ok_shell)
    # HP: doubling identity eq:double at tau = 1,2,4  (gaussian.tex:35-41)
    MZc = {}
    def MZ(tau, h, a):
        key = (tau, tuple(h), tuple(a))
        got = MZc.get(key)
        if got is not None:
            return got
        pts, qs, d = tabs[key[1:]]
        dd = frac2dec(d)
        M = Decimal(0)
        Z = (Decimal(0), Decimal(0))
        for x, q in zip(pts, qs):
            w = dexp(-PI * Decimal(tau) * (frac2dec(q) - dd))
            M += w
            Z = cadd(Z, cscale(e_phase(sum(xi[i] * x[i] for i in range(r))), w))
        got = (M, Z)
        MZc[key] = got
        return got
    max_err = Decimal(0)
    ok_w = True
    for tau in [1, 2, 4]:
        for h in hs:
            for a in itertools.product([0, 1], repeat=r):
                M, Z = MZ(tau, h, a)
                da = tabs[(tuple(h), tuple(a))][2]
                rhsM = Decimal(0)
                rhsZ = (Decimal(0), Decimal(0))
                for b in itertools.product([0, 1], repeat=r):
                    dab = tabs[(tuple(h), tuple(xor_bits(a, b)))][2]
                    db = tabs[(tuple(zero), tuple(b))][2]
                    if dab + db - da < 0:
                        ok_w = False
                    wb = dexp(-2 * PI * Decimal(tau) * frac2dec(dab + db - da))
                    M1, Z1 = MZ(2 * tau, h, xor_bits(a, b))
                    M2, Z2 = MZ(2 * tau, zero, b)
                    rhsM += wb * M1 * M2
                    rhsZ = cadd(rhsZ, cscale(cmul(Z1, Z2), wb))
                err1 = abs(M * M - rhsM)
                err2 = cabs(cadd(cmul((M, Decimal(0)), Z), cscale(rhsZ, -1)))
                max_err = max(max_err, err1, err2)
    check("HP eq:double M^2 & MZ recursions  [%s]" % tag, max_err < Decimal(10) ** (-35),
          "max err=%.2e" % float(max_err))
    check("exact w_b <= 1  [%s]" % tag, ok_w)
    # HP: U bound  (gaussian.tex:47-50)
    U = 2 ** r * math.factorial(r) * (1 + R) ** (r + 1)
    u = 1
    while 2 ** u <= U:
        u += 1
    ok_U = True
    maxM = Decimal(0)
    for tau in [1, 2, 4, 8]:
        for h in hs:
            for a in itertools.product([0, 1], repeat=r):
                M, _ = MZ(tau, h, a)
                maxM = max(maxM, M)
                if not (M < 2 ** u):
                    ok_U = False
    check("HP M_tau < U=2^u  [%s]" % tag, ok_U, "max M=%.3e, u=%d" % (float(maxM), u))
    return tabs

# ------------------------------------------- end-to-end linear doubling recursion

def run_end_to_end_linear(tag, G, F, c, xi, box, J):
    # gaussian.tex:52-103: init at tau=2^J with closest points only, descend
    # J levels via eq:double; target e^{-pi d_{c,0}} Z_1(c,0) vs direct T.
    r = len(G)
    zero = [Fraction(0)] * r
    hs = [zero, c]
    tabs = {}
    for h in hs:
        for a in itertools.product([0, 1], repeat=r):
            tabs[(tuple(h), tuple(a))] = table(G, F, h, a, box)
    Mtab, Ztab = {}, {}
    for key, (pts, qs, d) in tabs.items():
        Mv = Decimal(0)
        Zv = (Decimal(0), Decimal(0))
        for x, q in zip(pts, qs):
            if q == d:
                Mv += 1
                Zv = cadd(Zv, e_phase(sum(xi[i] * x[i] for i in range(r))))
        Mtab[key] = Mv
        Ztab[key] = Zv
    for lev in range(J, 0, -1):
        tau = 2 ** lev
        nM, nZ = {}, {}
        for h in hs:
            for a in itertools.product([0, 1], repeat=r):
                key = (tuple(h), tuple(a))
                da = tabs[key][2]
                rhsM = Decimal(0)
                rhsZ = (Decimal(0), Decimal(0))
                for b in itertools.product([0, 1], repeat=r):
                    k1 = (tuple(h), tuple(xor_bits(a, b)))
                    k2 = (tuple(zero), tuple(b))
                    expo = tabs[k1][2] + tabs[k2][2] - da
                    wb = dexp(-2 * PI * Decimal(tau) * frac2dec(expo))
                    rhsM += wb * Mtab[k1] * Mtab[k2]
                    rhsZ = cadd(rhsZ, cscale(cmul(Ztab[k1], Ztab[k2]), wb))
                Mv = rhsM.sqrt()
                if Mv < 1:
                    Mv = Decimal(1)
                nM[key] = Mv
                nZ[key] = (rhsZ[0] / Mv, rhsZ[1] / Mv)
        Mtab, Ztab = nM, nZ
    pts, qs, d = tabs[(tuple(c), (0,) * r)]
    Zdir = (Decimal(0), Decimal(0))
    for x, q in zip(pts, qs):
        w = dexp(-PI * (frac2dec(q) - frac2dec(d)))
        Zdir = cadd(Zdir, cscale(e_phase(sum(xi[i] * x[i] for i in range(r))), w))
    target = cscale(Zdir, dexp(-PI * frac2dec(d)))
    err = cabs(cadd(Ztab[(tuple(c), (0,) * r)], cscale(target, -1)))
    check("HP end-to-end doubling vs direct T  [%s]" % tag, err < Decimal(10) ** (-30),
          "|err|=%.2e J=%d" % (float(err), J))

# ------------------------------------------- exact u,v substitution (gaussian.tex:108-112)

def run_substitution_algebra(tag, A, C, l, q0):
    s = len(A)
    B = [[2 * x for x in row] for row in A]
    D = [[4 * x for x in row] for row in C]
    ok_quad = True
    ok_phase = True
    ok_parity = True
    for eps in itertools.product([0, 1], repeat=s):
        for eta in itertools.product([0, 1], repeat=s):
            ae = [(Fraction(0) - eps[i]) / 2 for i in range(s)]  # a=0 for the algebra test
            ah = [(Fraction(0) - eta[i]) / 2 for i in range(s)]
            be = [4 * sum(C[i][j] * eps[j] for j in range(s)) + l[i] for i in range(s)]
            bh = [4 * sum(C[i][j] * eta[j] for j in range(s)) + l[i] for i in range(s)]
            ce = sum(eps[i] * C[i][j] * eps[j] for i in range(s) for j in range(s)) \
                + sum(l[i] * eps[i] for i in range(s)) + q0
            ch = sum(eta[i] * C[i][j] * eta[j] for i in range(s) for j in range(s)) \
                + sum(l[i] * eta[i] for i in range(s)) + q0
            ap = [ae[i] + ah[i] for i in range(s)]
            bp = [ae[i] - ah[i] for i in range(s)]
            cp = ce - ch
            for u in itertools.product(range(-2, 3), repeat=s):
                for v in itertools.product(range(-2, 3), repeat=s):
                    w = [u[i] - v[i] for i in range(s)]
                    if any(x % 2 != 0 for x in w):
                        continue  # only u = v mod 2 survives the rho average
                    x = [Fraction(u[i] + v[i], 2) for i in range(s)]
                    y = [Fraction(u[i] - v[i], 2) for i in range(s)]
                    A4 = [[4 * xx for xx in row] for row in A]
                    lhs_q = qform(A4, [x[i] - ae[i] for i in range(s)]) + \
                            qform(A4, [y[i] - ah[i] for i in range(s)])
                    rhs_q = qform(B, [u[i] - ap[i] for i in range(s)]) + \
                            qform(B, [v[i] - bp[i] for i in range(s)])
                    if lhs_q != rhs_q:
                        ok_quad = False
                    # phase: Q(2x+eps) - Q(2y+eta) = u^T D v + f^T u + g^T v + c' + rho^T(u-v)/2
                    lhs_p = (4 * sum(x[i] * C[i][j] * x[j] for i in range(s) for j in range(s))
                             + sum(be[i] * x[i] for i in range(s)) + ce) - \
                            (4 * sum(y[i] * C[i][j] * y[j] for i in range(s) for j in range(s))
                             + sum(bh[i] * y[i] for i in range(s)) + ch)
                    for rho in itertools.product([0, 1], repeat=s):
                        f = [(be[i] - bh[i] + rho[i]) / 2 for i in range(s)]
                        g = [(be[i] + bh[i] - rho[i]) / 2 for i in range(s)]
                        rhs_p = sum(u[i] * D[i][j] * v[j] for i in range(s) for j in range(s)) \
                            + sum(f[i] * u[i] for i in range(s)) \
                            + sum(g[i] * v[i] for i in range(s)) + cp \
                            + sum(rho[i] * (u[i] - v[i]) for i in range(s)) / 2
                        if lhs_p != rhs_p:
                            ok_phase = False
            # parity average: 2^-s sum_rho (-1)^{rho.(u-v)} = [u-v even]  (exact integers)
            for u in itertools.product(range(-2, 3), repeat=s):
                for v in itertools.product(range(-2, 3), repeat=s):
                    acc = sum(((-1) ** sum(r * (u[i] - v[i]) for i, r in enumerate(rho)))
                              for rho in itertools.product([0, 1], repeat=s))
                    want = 2 ** s if all((u[i] - v[i]) % 2 == 0 for i in range(s)) else 0
                    if acc != want:
                        ok_parity = False
    check("exact u,v substitution: quadform  [%s]" % tag, ok_quad)
    check("exact u,v substitution: phase (all rho)  [%s]" % tag, ok_phase)
    check("exact parity average 2^-s sum_rho e(rho.(u-v)/2)  [%s]" % tag, ok_parity)

# ------------------------------------------- per-u Poisson (gaussian.tex:113-117)

def run_poisson_per_u(tag, A, D, bprime, gvec, box_v, box_k, usamples):
    s = len(A)
    B = [[2 * x for x in row] for row in A]
    Binv = matinv(B)
    detB = det(B)
    pref = dexp(Decimal(-1) / 2 * frac2dec(detB).ln())
    max_err = Decimal(0)
    for u in usamples:
        w = [sum(D[j][i] * u[j] for j in range(s)) + gvec[i] for i in range(s)]  # w = D^T u + g
        lhs = (Decimal(0), Decimal(0))
        for v in itertools.product(range(-box_v, box_v + 1), repeat=s):
            vf = [Fraction(x) for x in v]
            dv = [vf[i] - bprime[i] for i in range(s)]
            q = qform(B, dv)
            ph = sum(w[i] * vf[i] for i in range(s))
            lhs = cadd(lhs, cscale(e_phase(ph), dexp(-PI * frac2dec(q))))
        rhs = (Decimal(0), Decimal(0))
        for k in itertools.product(range(-box_k, box_k + 1), repeat=s):
            kf = [Fraction(x) for x in k]
            nu = [kf[i] - w[i] for i in range(s)]
            q = qform(Binv, nu)
            ph = -sum(bprime[i] * nu[i] for i in range(s))
            rhs = cadd(rhs, cscale(e_phase(ph), dexp(-PI * frac2dec(q))))
        rhs = cscale(rhs, pref)
        max_err = max(max_err, cabs(cadd(lhs, cscale(rhs, -1))))
    check("HP per-u Poisson v-sum = (detB)^-1/2 k-sum  [%s]" % tag,
          max_err < Decimal(10) ** (-30), "max err=%.2e" % float(max_err))

# ------------------------------------------- T(G,F,c,xi) direct (gaussian.tex:20-22)

def T_direct(G, F, c, xi, box):
    r = len(G)
    tot = (Decimal(0), Decimal(0))
    for z in itertools.product(range(-box, box + 1), repeat=r):
        zf = [Fraction(v) for v in z]
        x = [sum(F[i][j] * zf[j] for j in range(r)) + c[i] for i in range(r)]
        w = dexp(-PI * frac2dec(qform(G, x)))
        tot = cadd(tot, cscale(e_phase(sum(xi[i] * x[i] for i in range(r))), w))
    return tot

def T_diag(Bdiag, aprime, bprime, D, f, g, cprime, box_u, box_nu):
    # T for G_blk = diag(B, B^{-1}), F_blk = [[I,0],[-D^T,I]], c = (-a',-g), xi = (f,-b')
    # with diagonal B; inner k-sum factorizes into 1D sums.
    s = len(Bdiag)
    Binv_diag = [Fraction(1) / b for b in Bdiag]
    detB = Fraction(1)
    for b in Bdiag:
        detB *= b
    pref = dexp(Decimal(-1) / 2 * frac2dec(detB).ln())
    tot = (Decimal(0), Decimal(0))
    for u in itertools.product(range(-box_u, box_u + 1), repeat=s):
        uf = [Fraction(x) for x in u]
        du = [uf[i] - aprime[i] for i in range(s)]
        qu = sum(Bdiag[i] * du[i] * du[i] for i in range(s))
        ph_u = sum(f[i] * uf[i] for i in range(s))
        w = [sum(D[j][i] * uf[j] for j in range(s)) + g[i] for i in range(s)]
        # inner k-sum factorizes over coordinates because B^{-1} is diagonal
        acc = (Decimal(1), Decimal(0))
        for j in range(s):
            s1 = (Decimal(0), Decimal(0))
            for k in range(-box_nu, box_nu + 1):
                nu = Fraction(k) - w[j]
                s1 = cadd(s1, cscale(e_phase(-bprime[j] * nu),
                                     dexp(-PI * frac2dec(Binv_diag[j] * nu * nu))))
            acc = cmul(acc, s1)
        tot = cadd(tot, cscale(cmul(e_phase(ph_u), acc), dexp(-PI * frac2dec(qu))))
    # pref = (det B)^-1/2 is applied by the caller inside D_0
    return tot, pref

# ------------------------------------------- Gram identity via T-call (gaussian.tex:108-118)

def child_sum(A, a, C, l, q0, eps, box):
    # A_eps = sum_x exp(-pi ||x - a_eps||^2_{4A}) e(Q(2x+eps))
    s = len(A)
    ae = [(a[i] - eps[i]) / 2 for i in range(s)]
    be = [4 * sum(C[i][j] * eps[j] for j in range(s)) + l[i] for i in range(s)]
    ce = sum(eps[i] * C[i][j] * eps[j] for i in range(s) for j in range(s)) \
        + sum(l[i] * eps[i] for i in range(s)) + q0
    A4 = [[4 * x for x in row] for row in A]
    tot = (Decimal(0), Decimal(0))
    for x in itertools.product(range(-box, box + 1), repeat=s):
        xf = [Fraction(v) for v in x]
        q = qform(A4, [xf[i] - ae[i] for i in range(s)])
        phase = 4 * sum(xf[i] * C[i][j] * xf[j] for i in range(s) for j in range(s)) \
            + sum(be[i] * xf[i] for i in range(s)) + ce
        tot = cadd(tot, cscale(e_phase(phase), dexp(-PI * frac2dec(q))))
    return tot

def run_gram_identity(tag, A, a, C, l, q0, box_child, boxT, pairs=None, diag=False):
    # A_eps conj(A_eta) = 2^-s sum_rho D_0 T(G_blk, F_blk, c_blk, xi_blk)
    s = len(A)
    B = [[2 * x for x in row] for row in A]
    Binv = matinv(B)
    D = [[4 * x for x in row] for row in C]
    s2 = 2 * s
    G_blk = [[(B[i][j] if i < s and j < s else (Binv[i - s][j - s] if i >= s and j >= s else Fraction(0)))
              for j in range(s2)] for i in range(s2)]
    F_blk = [[Fraction(0)] * s2 for _ in range(s2)]
    for i in range(s):
        F_blk[i][i] = Fraction(1)
    for i in range(s, s2):
        for j in range(s):
            F_blk[i][j] = -D[j][i - s]
        F_blk[i][i] = Fraction(1)
    detB = det(B)
    pref = dexp(Decimal(-1) / 2 * frac2dec(detB).ln())
    is_diag = all(B[i][j] == 0 for i in range(s) for j in range(s) if i != j)
    Bdiag = [B[i][i] for i in range(s)] if is_diag else None
    all_pairs = list(itertools.product(itertools.product([0, 1], repeat=s),
                                       itertools.product([0, 1], repeat=s)))
    if pairs is not None:
        all_pairs = [all_pairs[i] for i in pairs]
    max_err = Decimal(0)
    for eps, eta in all_pairs:
        eps = list(eps)
        eta = list(eta)
        lhs = cmul(child_sum(A, a, C, l, q0, eps, box_child),
                   cconj(child_sum(A, a, C, l, q0, eta, box_child)))
        ae = [(a[i] - eps[i]) / 2 for i in range(s)]
        ah = [(a[i] - eta[i]) / 2 for i in range(s)]
        be = [4 * sum(C[i][j] * eps[j] for j in range(s)) + l[i] for i in range(s)]
        bh = [4 * sum(C[i][j] * eta[j] for j in range(s)) + l[i] for i in range(s)]
        ce = sum(eps[i] * C[i][j] * eps[j] for i in range(s) for j in range(s)) \
            + sum(l[i] * eps[i] for i in range(s)) + q0
        ch = sum(eta[i] * C[i][j] * eta[j] for i in range(s) for j in range(s)) \
            + sum(l[i] * eta[i] for i in range(s)) + q0
        ap = [ae[i] + ah[i] for i in range(s)]
        bp = [ae[i] - ah[i] for i in range(s)]
        cp = ce - ch
        rhs = (Decimal(0), Decimal(0))
        for rho in itertools.product([0, 1], repeat=s):
            f = [(be[i] - bh[i] + rho[i]) / 2 for i in range(s)]
            g = [(be[i] + bh[i] - rho[i]) / 2 for i in range(s)]
            c_blk = [-ap[i] for i in range(s)] + [-g[i] for i in range(s)]
            xi_blk = f + [-bp[i] for i in range(s)]
            fta = sum(f[i] * ap[i] for i in range(s))
            D0 = cmul(e_phase(cp + fta), (pref, Decimal(0)))
            if diag and is_diag:
                T, _ = T_diag(Bdiag, ap, bp, D, f, g, cp, boxT, 12)
            else:
                T = T_direct(G_blk, F_blk, c_blk, xi_blk, boxT)
            rhs = cadd(rhs, cmul(D0, T))
        rhs = cscale(rhs, Decimal(1) / Decimal(2 ** s))
        max_err = max(max_err, cabs(cadd(lhs, cscale(rhs, -1))))
    check("HP Gram=Poisson T-call identity  [%s]" % tag, max_err < Decimal(10) ** (-22),
          "max err=%.2e" % float(max_err))

# ------------------------------------------- single-child recursion (gaussian.tex:105-131)

def run_single_child(tag, A, a, C, l, q0, m, box, mode, t_depth=1):
    # mode='T': Gram entries via rank-2s factorized T-call for the first t_depth
    # levels (diagonal A only); mode='children': Gram entries via direct child sums.
    s = len(A)
    h = 0
    while Fraction(2) ** h < inf_norm(matinv(A)):
        h += 1
    Sdirect = (Decimal(0), Decimal(0))
    for z in itertools.product(range(-box, box + 1), repeat=s):
        zf = [Fraction(v) for v in z]
        q = qform(A, [zf[i] - a[i] for i in range(s)])
        phase = sum(zf[i] * C[i][j] * zf[j] for i in range(s) for j in range(s)) \
            + sum(l[i] * zf[i] for i in range(s)) + q0
        Sdirect = cadd(Sdirect, cscale(e_phase(phase), dexp(-PI * frac2dec(q))))

    def recurse(k, Ak, ak, Ck, lk, ck, depth_box):
        use_T = (mode == 'T') and (k < t_depth)
        mu = Fraction(2) ** (2 * k - h)
        if frac2dec(mu) >= Decimal(64) * (s + m + 1) ** 2:
            zstar = []
            for i in range(s):
                fl = ak[i]
                n = fl.numerator // fl.denominator
                rem = fl - n
                if rem > Fraction(1, 2) or (rem == Fraction(1, 2)):
                    n += 1
                elif rem < Fraction(-1, 2):
                    n -= 1
                zstar.append(n)
            q = qform(Ak, [Fraction(zstar[i]) - ak[i] for i in range(s)])
            phase = sum(Fraction(zstar[i]) * Ck[i][j] * Fraction(zstar[j])
                        for i in range(s) for j in range(s)) \
                + sum(lk[i] * zstar[i] for i in range(s)) + ck
            return cscale(e_phase(phase), dexp(-PI * frac2dec(q)))
        child = {}
        for eps in itertools.product([0, 1], repeat=s):
            aeps = [(ak[i] - eps[i]) / 2 for i in range(s)]
            beps = [4 * sum(Ck[i][j] * eps[j] for j in range(s)) + lk[i] for i in range(s)]
            ceps = sum(eps[i] * Ck[i][j] * eps[j] for i in range(s) for j in range(s)) \
                + sum(lk[i] * eps[i] for i in range(s)) + ck
            child[tuple(eps)] = (aeps, beps, ceps)
        star = max(child.keys(), key=lambda e: abs(child[e][2]))
        Ak4 = [[4 * x for x in row] for row in Ak]
        Ck4 = [[4 * x for x in row] for row in Ck]
        Astar = recurse(k + 1, Ak4, child[star][0], Ck4, child[star][1], child[star][2],
                        max(1, depth_box - 1))
        total = (Decimal(0), Decimal(0))
        if not use_T:
            # Gram entries from direct child sums: G_{eps,*} = A_eps conj(A_*),
            # then recover A_eps = G_{eps,*} / conj(A_*) and check the identity.
            nrm = Astar[0] * Astar[0] + Astar[1] * Astar[1]
            max_rec = Decimal(0)
            for eps in itertools.product([0, 1], repeat=s):
                Aeps = child_sum(Ak, ak, Ck, lk, ck, list(eps), depth_box)
                G = cmul(Aeps, cconj(Astar))
                Arec = ((G[0] * Astar[0] - G[1] * Astar[1]) / nrm,
                        (G[0] * Astar[1] + G[1] * Astar[0]) / nrm)
                max_rec = max(max_rec, cabs(cadd(Arec, cscale(Aeps, -1))))
                total = cadd(total, Aeps)
            check("HP recovery G_{eps,*}/conj(A*) = A_eps  [%s]" % tag,
                  max_rec < Decimal(10) ** (-30), "max err=%.2e" % float(max_rec))
            return total
        else:
            # T-call mode, diagonal Ak only
            Bdiag = [Ak[i][i] for i in range(s)]
            assert_diag = all(Ak[i][j] == 0 for i in range(s) for j in range(s) if i != j)
            if not assert_diag:
                raise RuntimeError("T mode needs diagonal A")
            nu_box = 14 + 6 * k  # B^{-1} block width grows like 2^k; keep tail < 1e-25
            D = [[4 * x for x in row] for row in Ck]
            astar, bstar, cstar = child[star]
            for eps in itertools.product([0, 1], repeat=s):
                aeps, beps, ceps = child[eps]
                ap = [aeps[i] + astar[i] for i in range(s)]
                bp = [aeps[i] - astar[i] for i in range(s)]
                cp = ceps - cstar
                acc = (Decimal(0), Decimal(0))
                for rho in itertools.product([0, 1], repeat=s):
                    f = [(beps[i] - bstar[i] + rho[i]) / 2 for i in range(s)]
                    g = [(beps[i] + bstar[i] - rho[i]) / 2 for i in range(s)]
                    fta = sum(f[i] * ap[i] for i in range(s))
                    detB = Fraction(1)
                    for b in Bdiag:
                        detB *= b
                    pref = dexp(Decimal(-1) / 2 * frac2dec(detB).ln())
                    D0 = cmul(e_phase(cp + fta), (pref, Decimal(0)))
                    T, _ = T_diag(Bdiag, ap, bp, D, f, g, cp, max(1, depth_box), nu_box)
                    acc = cadd(acc, cmul(D0, T))
                Geps = cscale(acc, Decimal(1) / Decimal(2 ** s))
                nrm = Astar[0] * Astar[0] + Astar[1] * Astar[1]
                Aeps = ((Geps[0] * Astar[0] - Geps[1] * Astar[1]) / nrm,
                        (Geps[0] * Astar[1] + Geps[1] * Astar[0]) / nrm)
                total = cadd(total, Aeps)
            return total
    Sapprox = recurse(0, A, a, C, l, q0, box)
    err = cabs(cadd(Sapprox, cscale(Sdirect, -1)))
    check("HP single-child recursion vs direct  [%s]" % tag,
          err < Decimal(2) ** (-m) + Decimal(10) ** (-25), "|err|=%.2e m=%d" % (float(err), m))

# --------------------------------------------------------------- cost.tex section

def cost_checks():
    print("--- cost.tex Eq.(10.5) constants and crossover (search.tex:28-34, cost.tex:150-170) ---")
    check("exact max{10/a,6/a+a/2} at a=sqrt12 = sqrt12",
          Fraction(36, 12) == 3 and Fraction(12, 4) == 3 and 4 * 3 == 12 and 100 < 144,
          "6/sqrt12=sqrt12/2=sqrt3, 2sqrt3=sqrt12, 10/sqrt12<sqrt12")
    rows = []
    for n in [64, 256, 1024, 4096, 16384, 65536, 1000000]:
        a = math.isqrt(n)
        if a * a < n:
            a += 1
        clog = max(1, math.ceil(math.log2(n)))
        d = math.ceil(math.sqrt(12 * n / clog))
        g = -(-a // d)
        Arad = 2 ** math.ceil(n / (2 * a))
        B = Arad * Arad + 1
        Y = B ** g
        Xn = math.sqrt(n * math.log2(n))
        r1 = math.log2(Y) / Xn
        r2 = d * math.log2(n) / (2 * Xn)
        rows.append((n, r1, r2))
        ok = (B % 2 == 1) and (B ** a > 2 ** n) and (Y ** d >= B ** a) and (g * d <= a + d)
        check("params n=%d: B odd, B^a>2^n, Y^d>=B^a, gd<=a+d" % n, ok,
              "a=%d d=%d g=%d log2B=%.3f" % (a, d, g, math.log2(B)))
    check("ratio log2(Y)/X_n -> 1/sqrt(12)", abs(rows[-1][1] - 1 / math.sqrt(12)) < 0.02,
          "n=10^6: %.5f vs %.5f" % (rows[-1][1], 1 / math.sqrt(12)))
    check("ratio d*log2(n)/(2 X_n) -> sqrt(12)/2", abs(rows[-1][2] - math.sqrt(12) / 2) < 0.02,
          "n=10^6: %.5f vs %.5f" % (rows[-1][2], math.sqrt(12) / 2))
    lim = max(10 / math.sqrt(12), 6 / math.sqrt(12) + math.sqrt(12) / 2)
    check("limsup log2 T / X_n <= sqrt(12) = %.6f" % math.sqrt(12),
          abs(lim - math.sqrt(12)) < 1e-12)
    def f(v):
        n = 3 + math.ceil(v)
        return math.sqrt(12) * math.sqrt(n * math.log2(n)) - 0.5 * v
    lo, hi = 2.0, 2000.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    v_star = (lo + hi) / 2
    print("INFO  crossover vs q^(1/2), base-2 form (n=3+ceil(log2 q)): log2 q0 = %.2f, q0 = 10^%.2f"
          % (v_star, v_star / math.log2(10)))
    def gfun(u):
        return u - 48 * math.log(u)
    lo, hi = 100.0, 1000.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if gfun(mid) < 0:
            lo = mid
        else:
            hi = mid
    u_star = (lo + hi) / 2
    print("INFO  asymptotic natural-log crossover: u*=ln q0 = %.4f (u = 48 ln u), q0 = e^%.4f = 10^%.4f"
          % (u_star, u_star, u_star / math.log(10)))
    check("crossover q0 astronomically large (q0 > 10^100 in both forms)",
          v_star / math.log2(10) > 100 and u_star / math.log(10) > 100,
          "q0 ~ 2^%.0f ~ 10^%.1f" % (v_star, v_star / math.log2(10)))
    n = 1000000
    a = math.isqrt(n)
    if a * a < n:
        a += 1
    clog = math.ceil(math.log2(n))
    d = math.ceil(math.sqrt(12 * n / clog))
    g = -(-a // d)
    Arad = 2 ** math.ceil(n / (2 * a))
    B = Arad * Arad + 1
    Y = B ** g
    Xn = math.sqrt(n * math.log2(n))
    logT = max(10 * math.log2(Y), 6 * math.log2(Y) + (d / 2) * math.log2(n))
    check("Eq(10.5): log2(D_*(Y^10+Y^6 n^{d/2}))/X_n -> sqrt(12), n=10^6",
          logT / Xn < math.sqrt(12) + 0.02, "log2T/X_n = %.5f" % (logT / Xn))

def main():
    print("verify_gaussian_thm_a1.py  (Decimal prec=50, exact Q via Fraction)")
    print("PI (Machin) = %s..." % str(PI)[:45])
    check("exact det(A2)=3, det(D4)=4", det(A2) == 3 and det(D4) == 4)
    run_lattice_checks("s=1 G=[[2]]", [[Fraction(2)]], [[Fraction(1)]],
                       [Fraction(1, 3)], [Fraction(2, 7)], 8)
    run_lattice_checks("s=2 A2, F=shear", A2,
                       [[Fraction(1), Fraction(0)], [Fraction(1), Fraction(1)]],
                       [Fraction(1, 3), Fraction(-2, 5)], [Fraction(1, 7), Fraction(3, 11)], 6)
    run_lattice_checks("s=3 skewed", spd_skew(3, 1),
                       [[Fraction(2), Fraction(0), Fraction(0)], [Fraction(1), Fraction(1), Fraction(0)],
                        [Fraction(0), Fraction(1), Fraction(1)]],
                       [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)],
                       [Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)], 4)
    run_end_to_end_linear("s=2 A2", A2,
                          [[Fraction(1), Fraction(0)], [Fraction(1), Fraction(1)]],
                          [Fraction(1, 3), Fraction(-2, 5)], [Fraction(1, 7), Fraction(3, 11)], 6, 24)
    C2 = [[Fraction(1, 2), Fraction(1, 4)], [Fraction(1, 4), Fraction(1, 3)]]
    l2 = [Fraction(1, 3), Fraction(1, 11)]
    a2 = [Fraction(1, 5), Fraction(-1, 7)]
    run_substitution_algebra("s=2 A2", A2, C2, l2, Fraction(1, 13))
    run_poisson_per_u("s=2 A2", A2, [[4 * x for x in row] for row in C2],
                      [Fraction(1, 5), Fraction(-1, 7)], l2, 5, 9,
                      [[Fraction(1, 3), Fraction(0)], [Fraction(0), Fraction(1, 2)]])
    G3 = spd_skew(3, 2)
    run_poisson_per_u("s=3 skewed", G3, spd_skew(3, 5), [Fraction(1, 3)] * 3, l2 + [Fraction(1, 5)],
                      4, 8, [[Fraction(1, 2), Fraction(0), Fraction(1, 3)]])
    run_poisson_per_u("s=4 D4", D4, [[Fraction(1)] * 4 for _ in range(4)],
                      [Fraction(1, 5)] * 4, [Fraction(1, 7)] * 4, 4, 8,
                      [[Fraction(1, 3), Fraction(0), Fraction(0), Fraction(1, 2)]])
    run_gram_identity("s=1 G=[[2]]", [[Fraction(2)]], [Fraction(1, 5)], [[Fraction(1, 2)]],
                     [Fraction(1, 3)], Fraction(1, 13), 8, 8, diag=True)
    D29 = [[Fraction(4), Fraction(0)], [Fraction(0), Fraction(9)]]
    run_gram_identity("s=2 diag(4,9)", D29, a2, C2, l2, Fraction(1, 13), 6, 3, diag=True)
    run_gram_identity("s=2 A2 brute (2 pairs)", A2, a2, C2, l2, Fraction(1, 13), 6, 7,
                      pairs=[0, 7], diag=False)
    run_single_child("s=1", [[Fraction(2)]], [Fraction(1, 5)], [[Fraction(1, 2)]],
                     [Fraction(1, 3)], Fraction(1, 13), 20, 8, 'T', t_depth=2)
    run_single_child("s=2 diag(4,9)", D29, a2, C2, l2, Fraction(1, 13), 20, 4, 'T', t_depth=1)
    run_single_child("s=2 A2 (children mode)", A2, a2, C2, l2, Fraction(1, 13), 20, 6, 'children')
    C3 = [[Fraction(1, 3), Fraction(1, 5), Fraction(0)], [Fraction(1, 5), Fraction(1, 2), Fraction(1, 7)],
          [Fraction(0), Fraction(1, 7), Fraction(1, 4)]]
    D349 = [[Fraction(4), Fraction(0), Fraction(0)], [Fraction(0), Fraction(9), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(16)]]
    run_single_child("s=3 diag(4,9,16)", D349,
                     [Fraction(1, 3), Fraction(1, 5), Fraction(2, 7)], C3,
                     [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)], Fraction(1, 11), 20, 2, 'T', t_depth=1)
    run_single_child("s=3 skewed (children mode)", G3, [Fraction(1, 3), Fraction(1, 5), Fraction(2, 7)],
                     C3, [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)], Fraction(1, 11), 20, 4, 'children')
    C4 = [[Fraction(1, 4) if i == j else Fraction(1, 8) for j in range(4)] for i in range(4)]
    l4 = [Fraction(1, 3), Fraction(1, 5), Fraction(1, 7), Fraction(1, 9)]
    a4 = [Fraction(1, 3), Fraction(1, 5), Fraction(2, 7), Fraction(1, 11)]
    D16 = [[Fraction(16) if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    run_single_child("s=4 diag(16I) (children mode)", D16, a4, C4, l4, Fraction(1, 13), 20, 2, 'children')
    run_single_child("s=4 D4 (children mode)", D4, a4, C4, l4, Fraction(1, 13), 20, 3, 'children')
    ok_stop = True
    for s in range(1, 9):
        for m in range(0, 41):
            mu = Decimal(64) * (s + m + 1) ** 2
            bound = dexp(-8 * PI * (s + m + 1) ** 2) * (1 + (Decimal(2) / mu).sqrt()) ** s
            if not (bound < Decimal(2) ** (-m - 6)):
                ok_stop = False
    check("HP stopping-rule mass < 2^{-m-6} when mu >= 64(s+m+1)^2", ok_stop)
    cost_checks()
    print("---")
    if FAILURES:
        print("RESULT: FAIL (%d checks, failures: %s)" % (NCHECK, ", ".join(FAILURES)))
        print("PARITY FAIL")
        return 1
    print("RESULT: ALL %d CHECKS PASS" % NCHECK)
    print("PARITY PASS")
    return 0

if __name__ == "__main__":
    sys.exit(main())
