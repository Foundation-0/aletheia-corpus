#!/usr/bin/env python3
"""Exact-arithmetic check of r3_certificates.json.  Standard library only; imports nothing from the solver.

Inputs are read as exact fractions.Fraction values.  Inner loops use integers over 2**96 with outward rounding,
so every interval below is a pair of exact dyadic rationals that encloses the true value.  Writes r3_receipt.json.
"""
import copy
import json
import multiprocessing
import sys
from fractions import Fraction as Fr
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = 96
ONE = 1 << Q
UNIT = 1 << 24                                     # lengths are whole picometres, held in units of 2**24 pm
F, R, V = Fr('96485.33212'), Fr('8.314462618'), Fr('1.3e-5')
MAT = {'LLZO': dict(K=Fr(10**6), kappa=Fr('.05'), asr=Fr('2e-4')),
       'LPSCl': dict(K=Fr(230000), kappa=Fr('.25'), asr=Fr('5e-4'))}
EA, CONTACT, TREF, T25 = Fr(33800), Fr('1e-4'), Fr('293.15'), Fr('298.15')
NCR = Fr('6.6')
DEEP = 20000000
MARGIN, EPS = Fr(1, 10), Fr(3, 10000)
BURIED = {'50': Fr('1.0267'), '100': Fr('1.0653'), '200': Fr('1.0521')}
CAL = Fr('.6604204291')
SPECIMEN_X = 'LPSCl', Fr(15, 2)
# K/(stress sqrt(pi a)) of an edge crack in a strip, uniform tension and bending: Joseph and Erdogan,
# NASA CR-178328 (1987), Table C.2, plus the half-plane value.
PUBLISHED = {Fr(1, 4): ('1.4975', '1.0822'), Fr(7, 20): ('1.8612', '1.1826'), Fr(2, 5): ('2.1114', '1.2606'), Fr(1, 2): ('2.8246', '1.4972')}


class Reject(Exception):
    """A certificate failed the named check."""


def need(ok, name):
    if not ok:
        raise Reject(name)


# ---------------------------------------------------------------- intervals
def dn(n):
    return n >> Q


def up(n):
    return -((-n) >> Q)


def iv(x):
    x = Fr(x)
    n = x.numerator << Q
    return n//x.denominator, -(-n//x.denominator)


def add(*v):
    return sum(a[0] for a in v), sum(a[1] for a in v)


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    p = a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]
    return dn(min(p)), up(max(p))


def inv(a):
    if a[0] <= 0:
        raise Reject('division by an interval that reaches zero')
    n = 1 << 2*Q
    return n//a[1], -(-n//a[0])


def root(a):
    return isqrt(max(a[0], 0) << Q), isqrt(max(a[1], 0) << Q) + 1


def exp_point(n):
    """Enclosure of exp(n/2**Q) for n >= 0: Taylor on n/2**(Q+k), then k squarings, extra guard bits."""
    g, k = Q + 80, 0
    while n >> (Q + k) or (k < 4 and n):
        k += 1
    r = n << (80 - k) if k <= 80 else n >> (k - 80)
    lo = hi = tl = th = 1 << g
    for i in range(1, 60):
        tl, th = (tl*r >> g)//i, -((-(th*(r + 1)) >> g)//i)
        lo, hi = lo + tl, hi + th
    hi += 2*th + 2
    for _ in range(k):
        lo, hi = lo*lo >> g, -((-hi*hi) >> g)
    return lo >> 80, -((-hi) >> 80)


def exp(a):
    lo = exp_point(a[0])[0] if a[0] >= 0 else inv(exp_point(-a[0]))[0]
    hi = exp_point(a[1])[1] if a[1] >= 0 else inv(exp_point(-a[1]))[1]
    return lo, hi


def atanh_series(z):
    """2 atanh of an interval 0 <= z < 0.35."""
    z2, p, s = mul(z, z), z, (0, 0)
    for k in range(40):
        s = add(s, (p[0]//(2*k + 1), -(-p[1]//(2*k + 1))))
        p = mul(p, z2)
    return 2*s[0], 2*(s[1] + 2*p[1] + 1)


LN2 = atanh_series(iv(Fr(1, 3)))


def log_point(n):
    need(n > 0, 'logarithm of a nonpositive number')
    e = n.bit_length() - Q - 1
    m = (n, n) if e == 0 else ((n << -e,)*2 if e < 0 else (n >> e, (n >> e) + 1))
    if m[1] > ONE*4//3:
        e, m = e + 1, (m[0] >> 1, (m[1] >> 1) + 1)
    if m[0] >= ONE:
        s = atanh_series(mul(add(m, (-ONE, -ONE)), inv(add(m, (ONE, ONE)))))
    else:
        s = neg(atanh_series(mul(add((ONE, ONE), neg(m)), inv(add(m, (ONE, ONE))))))
    return add(s, (min(e*LN2[0], e*LN2[1]), max(e*LN2[0], e*LN2[1])))


def log(a):
    return log_point(a[0])[0], log_point(a[1])[1]


def asinh(a):
    return log(add(a, root(add(mul(a, a), (ONE, ONE)))))


def power(a, n):
    return exp(mul(iv(n), log(a)))


PI = iv(Fr(31415926535897932384626433832795028841, 10**37))
PI = PI[0] - 1, PI[1] + 1
C0 = root(mul(iv(2), inv(PI)))                     # sqrt(2/pi)
UM = root(iv(Fr(UNIT, 10**12)))                    # sqrt of the length unit in metres


def show(x, digits=6, upward=True):
    """Outward-rounded decimal string."""
    s = 10**digits
    x = Fr(x)*s
    n = -((-x.numerator)//x.denominator) if upward else x.numerator//x.denominator
    return '%s%d.%0*d' % ('-' if n < 0 else '', abs(n)//s, digits, abs(n) % s)


def hi(a):
    return Fr(a[1], ONE)


def lo(a):
    return Fr(a[0], ONE)


# ---------------------------------------------------------------- kernel table
def nonneg(c):
    """Integer polynomial c is >= 0 on [0,1]: nonnegative Bernstein coefficients after bisection."""
    return bern(bernstein(c), 0)


def bernstein(c):
    n = len(c) - 1
    return [sum(Fr(comb(i, k), comb(n, k))*c[k] for k in range(i + 1)) for i in range(n + 1)]


def comb(n, k):
    v = 1
    for i in range(k):
        v = v*(n - i)//(i + 1)
    return v


def bern(B, depth):
    if min(B) >= 0:
        return True
    if B[0] < 0 or B[-1] < 0 or depth > 7:
        return False
    left, right, row = [B[0]], [B[-1]], B
    while len(row) > 1:
        row = [(p + q)/2 for p, q in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return bern(left, depth + 1) and bern(right[::-1], depth + 1)


def check_kernel(t):
    """Weight positive, increasing towards the mouth, and for a free back face increasing with a/h."""
    for back in ('free', 'flat'):
        rows = t[back]
        need(len(rows) == 101 and all(len(r) == 10 and all(type(c) is int for c in r) for r in rows), 'kernel shape')
        need(all(r[0] == 10**12 for r in rows), 'kernel tip coefficient')
        need(all(nonneg([k*c for k, c in enumerate(r)][1:]) for r in rows), 'kernel monotone in depth')
    need(all(abs(p - q) < 10**6 for p, q in zip(t['free'][0], t['flat'][0])), 'kernel half-plane limit')
    # rounding of the table is one part in 1e12, so growth is tested with that allowance
    need(all(nonneg([q - p + 20*(k == 0) for k, (p, q) in enumerate(zip(a, b))]) for a, b in zip(t['free'], t['free'][1:])),
         'kernel monotone in thickness ratio')


def moments(row):
    """K over sqrt(a) for unit uniform load and for load x/a, as intervals."""
    s0 = sum(Fr(c, 10**12)/(k + Fr(1, 2)) for k, c in enumerate(row))
    s1 = sum(Fr(c, 10**12)/((k + Fr(1, 2))*(k + Fr(3, 2))) for k, c in enumerate(row))
    return mul(C0, iv(s0)), mul(C0, iv(s1))


def check_thickness(t, th):
    rp = root(PI)
    base = moments(t['free'][0])
    y = mul(base[0], inv(rp))
    need(abs(lo(y) - Fr('1.12152')) < Fr('2e-5'), 'half-plane limit 1.1215')
    seen, worst = {}, Fr(0)
    for r in th['rows']:
        al = Fr(r['a_over_h'])
        i = al*200
        need(i.denominator == 1 and 0 <= i <= 100, 'thickness row position')
        for back in ('free', 'flat'):
            m = moments(t[back][int(i)])
            for name, val in (('uniform', mul(m[0], inv(base[0]))), ('ramp', mul(m[1], inv(base[1]))),
                              ('Y', mul(m[0], inv(rp))), ('Y_bend', mul(add(m[0], mul(iv(-2*al), m[1])), inv(rp)))):
                gap = abs(Fr(r[back][name]) - lo(val))/lo(val)
                worst = max(worst, gap)
                need(gap < EPS, 'thickness factor')
        seen[al] = r
    pub = Fr(0)
    for al, (y0, y1) in PUBLISHED.items():
        for name, v in (('Y', y0), ('Y_bend', y1)):
            gap = abs(seen[al]['free'][name]/Fr(v) - 1)
            pub = max(pub, gap)
            need(gap < Fr('1e-4'), 'published strip factors')
    free = [seen[a]['free']['uniform'] for a in sorted(seen)]
    need(all(p < q for p, q in zip(free, free[1:])) and free[0] > 1, 'thickness factor increases')
    return dict(rows=len(seen), worst_table_gap=show(worst, 7), worst_published_gap=show(pub, 7))


# ---------------------------------------------------------------- loads
def arrhenius(T):
    return exp(iv(EA/R*(1/T - 1/T25)))


ARR = arrhenius(TREF)


def line(se, contact, j, s):
    """Enclosures of the pressure ceiling at the mouth (Pa) and of its gradient (Pa/m)."""
    m = MAT[se]
    asr = CONTACT if contact == '1 ohm cm2' else m['asr']
    x = mul(iv(j*asr*F/(2*R*TREF)), ARR)
    return add(iv(s), mul(iv(2*R*TREF/V), asinh(x))), mul(iv(F/V*j/m['kappa']), ARR)


def strip(T, s):
    """Void-free stripping current (A/m2) at stack pressure s: diffusion to dislocation sinks plus creep closure."""
    drive = s + 10**6
    k = root(iv(Fr(10**10) + (s/(Fr('.3')*Fr('3.06')*Fr('3.4e9')*Fr('3.04e-10')))**2))
    e = exp(neg(mul(iv(Fr('6e-5')), k)))
    th = mul(add((ONE, ONE), neg(e)), inv(add((ONE, ONE), e)))
    diff = exp(iv(-50208/(R*T)))
    a = mul(mul(iv(F/V*Fr('3.8e-6')), diff), mul(mul(k, th), add(exp(iv(drive*V/(R*T))), (-ONE, -ONE))))
    lnb = add(iv(-37000/(R*T)), mul(iv(NCR), add(log(iv(drive*3/2/NCR)), neg(log(iv(300000))))))
    return a, mul(iv(F/V*Fr('1e-9')), exp(lnb))


def strip_total(T, s):
    return add(*strip(T, s))


def stack_below(j):
    """A stack pressure (whole Pa) at which stripping still falls short of j; the law increases with pressure."""
    a, b = 0, 10**8
    while b - a > 1:
        m = (a + b)//2
        if hi(mul(iv(CAL), strip_total(TREF, Fr(m)))) < j:
            a = m
        else:
            b = m
    return Fr(a)


# ---------------------------------------------------------------- designs: continuous depth
HALF = [(1 << Q + 1)//(2*k + 1) for k in range(11)]


class Table:
    """Coefficients c_k(a) of the weight, linear in a between table knots, as integer intervals."""

    def __init__(self, rows, h_um):
        self.step, self.memo = h_um*5000, {}       # picometres per table interval
        self.a = [[c*ONE//10**12 for c in r] for r in rows]
        self.d = [[(q - p)*ONE*UNIT//(10**12*self.step) for p, q in zip(r, s)] for r, s in zip(rows, rows[1:])]

    def swing(self, i):
        """Bound of |sum d_k t^k| on [0,1] per length unit in table interval i, from Bernstein coefficients."""
        if i not in self.memo:
            self.memo[i] = int(max(map(abs, bernstein(self.d[i])))) + 12
        return self.memo[i]

    def at(self, i, n):
        """Enclosure at n pm inside table interval i."""
        x = (n - i*self.step << Q)//UNIT
        out = []
        for c, d in zip(self.a[i], self.d[i]):
            p = d*x
            out.append((c + (p >> Q) - 2, c + (p >> Q) + 4))
        return out


def horner(cl, ch, t1, t2):
    """Interval Horner for 0 <= t1 <= t2."""
    l = h = 0
    for a, b in zip(cl, ch):
        l = ((l*(t1 if l >= 0 else t2)) >> Q) + a
        h = -((-(h*(t2 if h >= 0 else t1))) >> Q) + b
    return l, h


class Net:
    """Net intensity over C0 sqrt(unit) K_Ic, loads enlarged and shielding reduced by the kernel allowance."""

    def __init__(self, tab, h_um, d, P, G, K):
        self.tab, self.x = tab, d['knots_pm']
        c = [Fr(v)/K for v in d['compression_Pa']]
        u = Fr(UNIT, 10**12)
        slope = [(q - p)*10**12/(v - w) for p, q, w, v in zip(c, c[1:], self.x, self.x[1:])]
        up_, dn_ = 1 + EPS, 1 - EPS
        self.w = add(mul(P, iv(up_/K)), iv(-dn_*c[0]))
        g = [add(mul(G, iv(up_*u/K)), iv(-dn_*slope[0]*u))] + [iv(-dn_*(q - p)*u) for p, q in zip(slope, slope[1:])]
        self.g = g
        self.P, self.G = mul(P, iv(up_/K)), mul(G, iv(up_*u/K))

    def bound(self, i, n1, n2):
        """Upper bound of the net intensity on [n1, n2] pm inside table interval i, mean-value form."""
        m = (n1 + n2) >> 1
        v = self.eval(i, m, m, False)
        s = self.eval(i, n1, n2, True)
        r = (max(m - n1, n2 - m) << Q)//UNIT + 1
        return v[1] - ((-r*max(abs(s[0]), abs(s[1]))) >> Q)

    def eval(self, i, n1, n2, slope):
        p, q = self.tab.at(i, n1), self.tab.at(i, n2)
        cl, ch = [min(a[0], b[0]) for a, b in zip(p, q)], [max(a[1], b[1]) for a, b in zip(p, q)]
        a = (n1 << Q)//UNIT, (n2 << Q)//UNIT       # exact: n is a whole number and UNIT a power of two
        ra = root(a)
        al = [(c*HALF[k] >> Q) - abs(c >> Q) - 2 for k, c in enumerate(cl)]
        ah = [(c*HALF[k] >> Q) + abs(c >> Q) + 3 for k, c in enumerate(ch)]
        A = sum(al), sum(ah)
        D = self.tab.d[i]
        if slope:
            dA = sum((c*HALF[k] >> Q) for k, c in enumerate(D))
            dA = dA - 40, dA + 40
            val = mul(self.w, add(mul(A, inv((2*ra[0], 2*ra[1]))), mul(ra, dA)))
        else:
            val = mul(self.w, mul(ra, A))
        # coefficients of the ramp integral, high power first
        bl = [(c*HALF[k + 1] >> Q) - abs(c >> Q) - 2 for k, c in enumerate(al)][::-1]
        bh = [(c*HALF[k + 1] >> Q) + abs(c >> Q) + 3 for k, c in enumerate(ah)][::-1]
        if slope:
            n = len(bl) - 1
            sl, sh = [(n - k)*c for k, c in enumerate(bl[:-1])], [(n - k)*c for k, c in enumerate(bh[:-1])]
            dd = [((c*HALF[k] >> Q)*HALF[k + 1] >> Q) for k, c in enumerate(D)][::-1]
            el, eh = [c - 9 - abs(c >> Q) for c in dd], [c + 9 + abs(c >> Q) for c in dd]
            ia2 = inv(mul(a, a))
        L = H = 0
        for x, g in zip(self.x, self.g):
            if x >= n2:
                break
            t = ((n1 - x << Q)//n1 if n1 > x else 0), -(-(n2 - x << Q)//n2)
            y = (max(0, n1 - x) << Q)//UNIT, (n2 - x << Q)//UNIT
            ry = root(y)
            S = horner(bl, bh, *t)
            y3 = mul(y, ry)
            if slope:
                xi = (x << Q)//UNIT
                St = horner(sl, sh, *t)
                Sc = horner(el, eh, *t)
                z = mul(ry, S)
                z = add(((3*z[0]) >> 1, -((-3*z[1]) >> 1)), mul(y3, add(mul(mul(St, (xi, xi)), ia2), Sc)))
            else:
                z = mul(y3, S)
            z = mul(g, z)
            L, H = L + z[0], H + z[1]
        return val[0] + L, val[1] + H


def check_design(tab, d, K):
    """Every depth from 0 to 20 um: K_net <= (1 - margin) K_Ic, by adaptive mean-value enclosures."""
    P, G = line(d['material'], d['contact'], d['j_A_m2'], d['stack_Pa'])
    need(lo(mul(iv(CAL), strip_total(TREF, d['stack_Pa']))) >= d['j_A_m2'], 'stack pressure for stripping')
    x, c = d['knots_pm'], d['compression_Pa']
    need(len(x) == len(c) and x[0] == 0 and x[-1] == DEEP and all(p < q for p, q in zip(x, x[1:])), 'skin knots')
    need(min(c) >= 0, 'compression sign')
    net = Net(tab, d['h_um'], d, P, G, K)
    limit = lo(mul(iv(1 - MARGIN), inv(mul(C0, UM))))
    limit = limit.numerator*ONE//limit.denominator
    first = x[1]//4
    # shallowest flaws: load alone, increasing with depth, shielding ignored
    cut = net.tab.at(0, 0), net.tab.at(0, first)
    a = (first << Q)//UNIT
    top = [sum((v[1]*HALF[k] >> Q) + 4 for k, v in enumerate(w)) for w in cut]
    ra = root((a, a))[1]
    need(up(up(net.P[1]*ra)*max(top)) + up(up(net.G[1]*up(a*ra))*max(top)) <= limit, 'shallow flaws')
    cuts = sorted({first, DEEP} | {v for v in x if v > first} | {i*tab.step for i in range(101) if first < i*tab.step < DEEP})
    todo, worst, count = list(zip(cuts, cuts[1:]))[::-1], 0, 0
    while todo:
        n1, n2 = todo.pop()
        i = n1//tab.step
        b = net.bound(i, n1, n2) if (n2 - n1)*4 < n1 else limit + 1
        if b <= limit:
            worst, count = max(worst, b), count + 1
        else:
            m = (n1 + n2) >> 1
            if n2 - n1 < 400:
                raise Reject('continuous-depth envelope')
            todo += [(m, n2), (n1, m)]
    return Fr(worst, limit)*(1 - MARGIN), count


def check_tension(d, K):
    """Force balance across the plate and the cap set by buried flaws (and by the bare far face if one-sided)."""
    h, sides = d['h_um']*10**6, 2 if d['layout'].startswith('mirrored') else 1
    c, x, fade = d['compression_Pa'], d['knots_pm'], d['fade_pm']
    imp = sum((v - u)*(p + q)/Fr(2) for u, v, p, q in zip(x, x[1:], c, c[1:])) + Fr(c[-1]*fade, 2)
    T = imp/(Fr(h, sides) - DEEP - Fr(fade, 2))
    need(T <= d['cap_Pa'], 'core tension')
    full = min(DEEP, h - 2*DEEP)
    k = mul(iv(BURIED[str(d['h_um'])]*d['cap_Pa']/K), root(mul(PI, iv(Fr(full, 2*10**12)))))
    need(hi(k) <= 1 - MARGIN, 'buried flaw at the cap')
    if sides == 1:
        need(hi(mul(iv(Fr('1.98785')*d['cap_Pa']/K), root(iv(Fr(DEEP, 10**12))))) <= 1 - MARGIN, 'far-face flaw at the cap')
    return T


# ---------------------------------------------------------------- designs: upper bound
def check_dual(tab, dual):
    """sup >= integral of weight times kernel at every position; returns exact-side bounds of the load sums."""
    e, w, sup = dual['edges'], dual['weight'], dual['sup']
    need(len(e) == len(w) + 1 and e[0] > 0 and e[-1] == DEEP and all(p < q for p, q in zip(e, e[1:])), 'weight edges')
    need(min(w) >= 0, 'weight sign')
    cells, a_sum, b_sum = [], 0, 0
    for u, v, m in zip(e, e[1:], w):
        cut = sorted({u, v} | {i*tab.step for i in range(u//tab.step + 1, v//tab.step + 1) if u < i*tab.step < v})
        for p, q in zip(cut, cut[1:]):
            for fine in (False, True):             # coarser pieces for the supremum, finer ones for the load sums
                n = max(6, -(-(q - p)*1500//p)) if fine else max(1, -(-(q - p)*700//p))
                for s in range(n):
                    a1, a2 = p + (q - p)*s//n, p + (q - p)*(s + 1)//n
                    c1, c2 = tab.at(a1//tab.step, a1), tab.at(a1//tab.step, a2)
                    if not fine:
                        # one polynomial for the piece: end-point mean plus half the largest change across it
                        half = tab.swing(a1//tab.step)*(a2 - a1)//(2*UNIT) + 1
                        cells.append((a1, a2, m, [(y[1] + z[1])//2 + 1 for y, z in zip(c1, c2)], half + 24))
                        continue
                    width, r1 = (a2 - a1 << Q)//UNIT, root(((a1 << Q)//UNIT,)*2)[0]
                    f = [sum((z[0]*HALF[k] >> Q) - 2 for k, z in enumerate(c)) for c in (c1, c2)]
                    g = [sum(((z[0]*HALF[k] >> Q)*HALF[k + 1] >> Q) - 4 for k, z in enumerate(c)) for c in (c1, c2)]
                    a_sum += m*(width*(r1*min(f) >> Q) >> Q)
                    b_sum += m*(width*(((a1 << Q)//UNIT)*(r1*min(g) >> Q) >> Q) >> Q)
    limit = lo(mul(iv(sup), inv(mul(C0, UM))))
    limit = limit.numerator*ONE//limit.denominator
    memo, back = {}, cells[::-1]

    def rt(n):
        if n not in memo:
            memo[n] = isqrt((n << 2*Q)//UNIT)
        return memo[n]

    def psi(x1, x2):
        s, ahead = 0, None
        shifted = x1 << Q
        for a1, a2, m, (k0, k1, k2, k3, k4, k5, k6, k7, k8, k9), pad in back:
            if a2 <= x1:
                break
            t = ONE - shifted//a2                  # largest 1 - x/a in the piece; the weight increases with it
            M = m*(((((((((((((((((((k9*t >> Q) + k8)*t >> Q) + k7)*t >> Q) + k6)*t >> Q) + k5)*t >> Q) + k4)*t >> Q) + k3)*t >> Q) + k2)*t >> Q) + k1)*t >> Q) + k0) + pad)
            J = 2*(rt(a2 - x2) + 1 - rt(a1 - x2)) if a1 >= x2 else 2*(rt(a2 - max(x1, a1)) + 1)
            term = (M*J >> Q) + 2
            if a1 <= x1 and ahead and M < ahead[0]:   # cell holding x: join it to the next one, the roots at a2 cancel
                M1, b, last = ahead
                joint = up(2*(M - M1)*max(0, rt(a2 - x2) - 1)) + up(2*M1*(rt(b - x1) + 1)) + 2
                s = min(s + term, s - last + joint)
            else:
                s += term
            ahead = M, a2, term
        return s
    pts = sorted({0} | {c[0] for c in cells} | {DEEP})
    todo, count = list(zip(pts, pts[1:])), 0
    while todo:
        x1, x2 = todo.pop()
        if psi(x1, x2) <= limit:
            count += 1
            continue
        if x2 - x1 < 3 or count > 60000:
            raise Reject('weight supremum')
        m = (x1 + x2) >> 1
        todo += [(x1, m), (m, x2)]
        memo.clear() if len(memo) > 200000 else None
    scale = mul(C0, UM)
    cube = mul(UM, mul(UM, UM))
    u = Fr(UNIT, 10**12)
    return dict(a=lo(mul(mul(scale, (a_sum, a_sum)), iv(u))), b=lo(mul(mul(C0, cube), mul((b_sum, b_sum), iv(u)))),
                total=sum(m*(v - p) for p, v, m in zip(e, e[1:], w))*Fr(1, 10**12), sup=Fr(sup), pieces=count)


def check_upper(d, s, K):
    """No profile with core tension at most the cap survives at the stated current, or at any larger one."""
    half = Fr(d['h_um'], 10**6)/(2 if d['layout'].startswith('mirrored') else 1)
    for name, margin, j in (('upper bound', MARGIN, d['upper_A_m2']), ('upper bound without margin or stack', Fr(0), d['upper_no_margin_no_stack_A_m2'])):
        stack = stack_below(j) if margin else Fr(0)
        P, G = line(d['material'], d['contact'], j, stack)
        T = d['cap_Pa']*(1 - margin)/(1 - MARGIN)
        need((1 - EPS)*s['a'] <= (1 + EPS)*s['sup']*half, 'upper bound: tension must not help the bound')
        need((1 - EPS)*((lo(P) + T)*s['a'] + lo(G)*s['b']) - (1 - margin)*K*s['total'] > (1 + EPS)*s['sup']*T*half, name)
    need(d['j_A_m2'] <= d['upper_A_m2'] <= d['upper_no_margin_no_stack_A_m2'], 'bound order')


# ---------------------------------------------------------------- pulses
def specimen_x(se, j):
    return iv(j*MAT[se]['asr']*F/(2*R*T25))


def check_fast(rows):
    """Sign rule ((1+zeta)^3-1)(1-r)(1-2D)/D < 3 against the field solver's zero-period limit."""
    zeta = {'LPSCl': (Fr(10, 10**6)/MAT['LPSCl']['kappa'])/MAT['LPSCl']['asr'], 'LLZO': (Fr(10, 10**6)/MAT['LLZO']['kappa'])/MAT['LLZO']['asr']}
    low = high = 0
    for r in rows:
        D, q = r['duty'], r['reverse']
        z = Fr('.60887')*zeta[r['material']]
        need(abs(z - r['zeta']) < Fr('1e-8'), 'ohmic ratio')
        v = ((1 + z)**3 - 1)*(1 - q)*(1 - 2*D)/D
        # third-order identity: sum of w u^3 = var (1-r)(1-2D)/D for the two-level wave of unit mean
        u1, u2 = (1 - D)*(1 - q)/D, q - 1
        var, cub = D*u1**2 + (1 - D)*u2**2, D*u1**3 + (1 - D)*u2**3
        need(D*u1 + (1 - D)*u2 == 0 and cub == var*(1 - q)*(1 - 2*D)/D, 'two-level moments')
        need(abs(v - r['rule']) < Fr('1e-6'), 'rule value')
        need((v < 3) == (r['ratio'] < 1) and (r['ratio'] < 1) == (r['ratio_10'] < 1), 'pulse sign rule')
        need(abs(r['linear'] - 1) < Fr('1e-7'), 'linear kinetics give no gain')
        need(abs(r['charge_moved'] - (1 - (1 - D)*q + (1 - D)*abs(q))) < Fr('1e-9'), 'charge moved')
        if r['ratio'] < 1:
            low += 1
            x = specimen_x(r['material'], Fr(15, 2) if r['material'] == 'LPSCl' else Fr('53.97'))
            need(1 - r['ratio'] < lo(ceiling(x, r['charge_moved'])) or r['material'] == 'LLZO', 'pulse gain below ceiling')
        else:
            high += 1
    return low, high


def ceiling(x, rho):
    """1 - atanh(x/(1+rho x))/asinh(x)."""
    y = mul(x, inv(add((ONE, ONE), mul(iv(rho), x))))
    at = log(mul(add((ONE, ONE), y), inv(add((ONE, ONE), neg(y)))))
    return add((ONE, ONE), neg(mul((at[0] >> 1, (at[1] >> 1) + 1), inv(asinh(x)))))


def check_ceilings(rows):
    for r in rows:
        v = ceiling(specimen_x(r['material'], 10*Fr(r['j_mA_cm2'])), r['charge_moved'])
        need(abs(lo(v) - r['ceiling']) < Fr('1e-8') and hi(v) - lo(v) < Fr('1e-15'), 'pulse ceiling')
    return len(rows)


def check_one_mode(rows, cells=160):
    """Critical orbit from low to the DC level: enclose both phase times by monotone Riemann sums."""
    x = specimen_x(*SPECIMEN_X)
    n_ok, worst = 0, Fr(0)
    root1 = lambda v: root(add(mul(v, v), (ONE, ONE)))
    for r in rows:
        D, q, n, share = r['duty'], Fr(r['reverse']), Fr(r['n']), r['share']
        need(abs(lo(x) - r['x_mean']) < Fr('1e-9'), 'mean current')
        if r['period'] is None:
            need(abs(r['ratio'] - 1) < Fr('1e-9'), 'linear kinetics have no boundary')
            continue
        y0 = mul(iv(share), asinh(x))
        x1, x2 = mul(x, iv((1 - (1 - D)*q)/D)), mul(x, iv(q))
        need(abs(lo(y0) - r['dc']) < Fr('1e-9'), 'DC level')

        def flux(z, rz, ey):                       # z cosh y - sqrt(1+z^2) sinh y
            m = inv(ey)
            ch, sh = add(ey, m), add(ey, neg(m))
            v = add(mul(z, ch), neg(mul(rz, sh)))
            return v[0] >> 1, (v[1] >> 1) + 1
        r0, r1, r2 = root1(x), root1(x1), root1(x2)
        lam = mul(flux(x, r0, exp(y0)), exp(neg(mul(iv(n), log(y0)))))
        m = iv(r['low'])
        need(0 < m[0] and m[1] < y0[0], 'orbit order')
        on = off = (0, 0)
        w = add(y0, neg(m))
        prev = None
        for i in range(cells + 1):
            y = add(m, (w[0]*i//cells, -(-w[1]*i//cells)))
            ey, dr = exp(y), mul(lam, power(y, n))
            a, b = inv(add(flux(x1, r1, ey), neg(dr))), inv(add(dr, neg(flux(x2, r2, ey))))
            if prev:
                on, off = add(on, (prev[0][0], a[1])), add(off, (b[0], prev[1][1]))
            prev = a, b
        on, off = [mul(v, (w[0]//cells, -(-w[1]//cells))) for v in (on, off)]
        p = Fr(r['period'])
        for t, part in ((on, D), (off, 1 - D)):
            gap = max(abs(lo(t)/part/p - 1), abs(hi(t)/part/p - 1))
            worst = max(worst, gap)
            need(gap < Fr('2e-3'), 'critical period')
        # the fast floor: tanh-free form, zero mean influx minus drain at the stated level
        f = iv(r['floor'])
        ey = exp(f)
        bal = add(mul(iv(D), flux(x1, r1, ey)), mul(iv(1 - D), flux(x2, r2, ey)), neg(mul(lam, power(f, n))))
        need(max(abs(bal[0]), abs(bal[1])) < ONE//10**9, 'fast-pulse floor')
        n_ok += 1
    return n_ok, worst


# ---------------------------------------------------------------- stripping
def check_stripping(s):
    obs, fac, j = {'3': Fr('.2'), '7': Fr(1)}, {}, {}
    for p, o in obs.items():
        v = strip_total(T25, Fr(int(p)*10**6))
        j[p] = lo(v)/10
        need(Fr(s['measured'][p]) == o, 'measured stripping current')
        need(abs(j[p] - s['calculated'][p]) < Fr('1e-8'), 'calculated stripping current')
        fac[p] = o/j[p]
        need(abs(fac[p] - s['factor'][p]) < Fr('1e-8') and abs(1/fac[p] - 1 - s['excess'][p]) < Fr('1e-7'), 'stripping excess')
        a, b = strip(T25, Fr(int(p)*10**6))
        need(abs(lo(b)/(lo(a) + lo(b)) - s['closure_share'][p]) < Fr('1e-8'), 'creep share')
    need(abs(fac['3']*j['7'] - s['predict_7_from_3']) < Fr('1e-7') and abs(fac['7']*j['3'] - s['predict_3_from_7']) < Fr('1e-7'), 'cross prediction')
    lr = inv(log(iv(Fr(7, 3))))
    for name, ratio in (('measured', Fr(5)), ('diffusion_and_sinks', j['7']/j['3']), ('times_plastic_contact_area', j['7']/j['3']*Fr(7, 3))):
        need(abs(lo(mul(log(iv(ratio)), lr)) - s['exponent'][name]) < Fr('1e-7'), 'pressure exponent')
    band = [(Fr('.15'), Fr('.25')), (Fr('.95'), Fr('1.05'))]
    span = [[a/j[p] for a in b] for p, b in zip(('3', '7'), band)]
    need(max(v[0] for v in span) < min(v[1] for v in span), 'one factor fits both data')
    need(abs(CAL - fac['3']) < Fr('1e-9'), 'calibration')
    return [show(1/fac[p] - 1, 5) for p in ('3', '7')]


# ---------------------------------------------------------------- driver
def settings(c):
    need(Fr(c['margin']) == MARGIN and Fr(c['kernel_allowance']) == EPS and c['depth_pm'] == DEEP and c['table_scale'] == 10**12
         and c['knots_per_unit'] == 200 and Fr(c['calibration']) == CAL, 'declared constants')


def label(d):
    return '%d um | %s | fade %d um | %s | %s' % (d['h_um'], d['layout'], d['fade_pm']//10**6, d['material'], d['contact'])


def back_of(d):
    return 'free' if d['layout'] == 'mirrored' else 'flat'


def primal_job(job):
    rows, d = job
    K = MAT[d['material']]['K']
    try:
        T = check_tension(d, K)
        top, n = check_design(Table(rows, d['h_um']), d, K)
        return dict(name=label(d), current=show(Fr(d['j_A_m2'])/10, 3, False), upper=show(Fr(d['upper_A_m2'])/10, 3),
                    upper_full_toughness_no_stack=show(Fr(d['upper_no_margin_no_stack_A_m2'])/10, 3),
                    core_tension_MPa=show(T/10**6, 3), max_K_over_KIc=show(top), depth_intervals=n)
    except Reject as e:
        return str(e)


def dual_job(job):
    rows, h, dual = job
    try:
        return check_dual(Table(rows, h), dual)
    except Reject as e:
        return str(e)


def key(d):
    return d['h_um'], back_of(d), tuple(d['dual']['edges']), tuple(d['dual']['weight']), d['dual']['sup']


def run(call, *a):
    """Name of the failed check, or None if everything passed."""
    try:
        out = call(*a)
    except Reject as e:
        return str(e)
    return out if isinstance(out, str) else None


def controls(doc, sums):
    """Tampered certificates with the check that has to catch each one."""
    ker = doc['kernel']
    by = {label(d): d for d in doc['designs']}
    llzo, lps = by['100 um | mirrored | fade 0 um | LLZO | bare'], by['100 um | mirrored | fade 0 um | LPSCl | 1 ohm cm2']
    side = by['100 um | one-sided, held flat | fade 0 um | LPSCl | 1 ohm cm2']

    def bent(d, **kw):
        d = copy.deepcopy(d)
        for k, v in kw.items():
            v(d[k]) if callable(v) else d.__setitem__(k, v)
        return d
    primal = lambda d, back=None: primal_job((ker[back or back_of(d)], d))
    dual = lambda d: dual_job((ker[back_of(d)], d['h_um'], d['dual']))
    upper = lambda d: check_upper(d, sums[key(d)], MAT[d['material']]['K'])

    def with_kernel(f):
        t = copy.deepcopy(ker)
        f(t)
        return t
    rows = lambda name, i, **kw: [dict(r, **kw) if k == i else r for k, r in enumerate(doc[name])]
    th = copy.deepcopy(doc['thickness'])
    th['rows'][6]['free']['uniform'] = Fr(1)
    st = copy.deepcopy(doc['stripping'])
    st['excess'] = {'3': Fr(0), '7': Fr(0)}
    return [
        ('current raised 2% with the stack that it needs', 'continuous-depth envelope', lambda: primal(bent(llzo, j_A_m2=llzo['j_A_m2']*Fr(51, 50), stack_Pa=llzo['stack_Pa'] + 200000))),
        ('10 mA/cm2 claimed for bare LLZO at 0.1 mm', 'continuous-depth envelope', lambda: primal(bent(llzo, j_A_m2=Fr(100), stack_Pa=19000000))),
        ('one interior compression value lowered 5%', 'continuous-depth envelope', lambda: primal(bent(lps, compression_Pa=lambda c: c.__setitem__(26, c[26]*19//20)))),
        ('stack pressure cut by 3%', 'stack pressure for stripping', lambda: primal(bent(llzo, stack_Pa=llzo['stack_Pa']*97//100))),
        ('compression made 1% stronger than the core can balance', 'core tension', lambda: primal(bent(llzo, compression_Pa=[c*101//100 for c in llzo['compression_Pa']]))),
        ('core-tension cap raised 2%', 'buried flaw at the cap', lambda: primal(bent(llzo, cap_Pa=llzo['cap_Pa']*102//100))),
        ('far-face flaw ignored in a one-sided cap', 'far-face flaw at the cap', lambda: primal(bent(side, cap_Pa=lps['cap_Pa']))),
        ('half-plane weight swapped for a finite-thickness one', 'kernel monotone in thickness ratio', lambda: check_kernel(with_kernel(lambda t: t['free'].__setitem__(40, t['free'][0])))),
        ('design made for a flat far face used with free bending', 'continuous-depth envelope', lambda: primal(by['100 um | mirrored, held flat | fade 0 um | LPSCl | 1 ohm cm2'], 'free')),
        ('kernel tip coefficient changed', 'kernel tip coefficient', lambda: check_kernel(with_kernel(lambda t: t['free'][7].__setitem__(0, 10**12 + 10**9)))),
        ('upper bound tightened 1%', 'upper bound', lambda: upper(bent(llzo, upper_A_m2=llzo['upper_A_m2']*Fr(99, 100)))),
        ('weight supremum understated 1%', 'weight supremum', lambda: dual(bent(llzo, dual=lambda q: q.__setitem__('sup', q['sup']*99//100)))),
        ('negative weight inserted', 'weight sign', lambda: dual(bent(llzo, dual=lambda q: q['weight'].__setitem__(3, -1)))),
        ('LLZO short-duty pulse reported as a gain', 'pulse sign rule', lambda: check_fast(rows('fast', 12, ratio=Fr('.95'), ratio_10=Fr('.95')))),
        ('critical period doubled', 'critical period', lambda: check_one_mode(rows('one_mode', 8, period=2*doc['one_mode'][8]['period'])[8:9])),
        ('pulse ceiling inflated', 'pulse ceiling', lambda: check_ceilings(rows('ceilings', 2, ceiling=Fr('.15')))),
        ('thickness penalty removed at a/h = 0.2', 'thickness factor', lambda: check_thickness(ker, th)),
        ('stripping overshoot reported as zero', 'stripping excess', lambda: check_stripping(st)),
    ]


def main():
    doc = json.loads((HERE/'r3_certificates.json').read_text(), parse_float=Fr)
    settings(doc['constants'])
    need(doc['buried_factor'] == BURIED, 'buried factor')
    check_kernel(doc['kernel'])
    thick = check_thickness(doc['kernel'], doc['thickness'])
    designs = doc['designs']
    need(len(designs) == 40 and len({label(d) for d in designs}) == 40, 'design list')
    need(all(d['back'] == back_of(d) for d in designs), 'far-face condition')
    unique = {}
    for d in designs:
        unique.setdefault(key(d), (doc['kernel'][back_of(d)], d['h_um'], d['dual']))
    with multiprocessing.get_context('spawn').Pool(4) as pool:
        slow = pool.map_async(dual_job, list(unique.values()), chunksize=1)
        primal = pool.map(primal_job, [(doc['kernel'][back_of(d)], d) for d in designs], chunksize=1)
        sums = dict(zip(unique, slow.get()))
    for r in list(primal) + list(sums.values()):
        need(isinstance(r, dict), r if isinstance(r, str) else '')
    for d in designs:
        check_upper(d, sums[key(d)], MAT[d['material']]['K'])
    by = {label(d): d for d in designs}
    wall = []
    for d in designs:                              # where 10 mA/cm2 is excluded on a 0.1 mm membrane
        if d['h_um'] == 100 and d['fade_pm'] == 0:
            wall.append(dict(name=label(d), excluded_with_margin_and_stack=d['upper_A_m2'] < 100,
                             excluded_at_full_toughness_without_stack=d['upper_no_margin_no_stack_A_m2'] < 100, reached=d['j_A_m2'] >= 100))
    low, high = check_fast(doc['fast'])
    ceil = check_ceilings(doc['ceilings'])
    orbits, worst = check_one_mode(doc['one_mode'])
    excess = check_stripping(doc['stripping'])
    tests = []
    for name, want, call in controls(doc, sums):
        got = run(call)
        need(got is not None, 'control accepted: ' + name)
        need(got == want, 'control %s rejected for another reason: %s' % (name, got))
        tests.append(dict(tamper=name, rejected_by=got))
    receipt = dict(status='all checks passed', arithmetic='exact rational intervals, outward rounding, denominator 2^%d' % Q,
                   thickness=thick, designs=primal, weights_checked=len(sums), position_intervals=sum(s['pieces'] for s in sums.values()),
                   ten_mA_cm2_at_100_um=wall, pulse_sign_rule=dict(lower_than_DC=low, higher_than_DC=high), pulse_ceilings=ceil,
                   critical_orbits=dict(count=orbits, worst_relative_gap=show(worst)), stripping_excess=excess,
                   controls=tests, controls_rejected=len(tests))
    (HERE/'r3_receipt.json').write_text(json.dumps(receipt, indent=1) + '\n')
    print('%d designs, %d depth intervals, %d upper-bound weights, %d critical orbits, %d controls rejected' % (
        len(primal), sum(r['depth_intervals'] for r in primal), len(sums), orbits, len(tests)))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Reject as e:
        print('REJECTED: %s' % e)
        sys.exit(1)
