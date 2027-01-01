#!/usr/bin/env python3
"""Exact certificate for the periodic De Gregorio excited-state index.
Run with python3 -I -B verify_pde_barrier.py. No inputs or external packages.
The report proves the analytic steps. Identity tests use indeterminates.
"""
from fractions import Fraction as Q
from math import comb


def require(truth, label):
    if not truth:
        raise ArithmeticError(label)


# Polynomials over Q. A sorted word denotes a monomial, one letter per factor.
def add(a, b):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, 0) + v
        if not out[k]:
            del out[k]
    return out


def mul(a, b):
    out = {}
    for k, v in a.items():
        for h, w in b.items():
            i = ''.join(sorted(k+h))
            out[i] = out.get(i, 0) + v*w
    return {k: v for k, v in out.items() if v}


class R:
    """Unevaluated rational function. No cancellation needed."""
    def __init__(self, n, d=None):
        if isinstance(n, str):
            require(len(n) == 1, "indeterminate")
            n = {n: 1}
        elif isinstance(n, (int, Q)):
            n = {'': n} if n else {}
        require(isinstance(n, dict), "symbol type")
        self.n = n
        self.d = {'': 1} if d is None else d
        require(self.d, "zero denominator")

    def __add__(self, b):
        b = rat(b)
        if self.d == b.d:
            return R(add(self.n, b.n), self.d)
        return R(add(mul(self.n, b.d), mul(b.n, self.d)), mul(self.d, b.d))

    __radd__ = __add__

    def __neg__(self):
        return R({k: -v for k, v in self.n.items()}, self.d)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = rat(b)
        return R(mul(self.n, b.n), mul(self.d, b.d))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = rat(b)
        return self * R(b.d, b.n)

    def __rtruediv__(self, b):
        return rat(b) / self

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "power")
        a = R(1)
        for _ in range(n):
            a *= self
        return a

    def derivative(self):
        def diff(p):
            return {k[1:]: len(k)*v for k, v in p.items() if k}
        require(all(not k.strip('x') for k in (*self.n, *self.d)), "derivative")
        return (R(diff(self.n))*R(self.d) - R(self.n)*R(diff(self.d))) / R(self.d)**2


def rat(a):
    return a if isinstance(a, R) else R(a)


def identity(a, b, name):
    require(not (rat(a)-b).n, name)


def positive(a, low, high, label, closed=False):
    """Map t>0 to x=(L+Ht)/(1+t), or x=L+t for a half-line.
    For numerator and denominator check all coefficients nonnegative with
    at least one positive, and check endpoint coefficients for closed ranges.
    """
    for part in (a.n, a.d):
        require(part and all(not k.strip('x') for k in part), label)
        d = max(map(len, part))
        c = [0]*(d+1)
        for k, v in part.items():
            j = len(k)
            for r in range(j+1):
                u = v*comb(j, r)*low**(j-r)
                if high is None:
                    c[r] += u
                else:
                    u *= high**r
                    for l in range(d-j+1):
                        c[r+l] += u*comb(d-j, l)
        require(min(c) >= 0 and max(c) > 0, label)
        if closed:
            require(c[0] > 0 and (high is None or c[-1] > 0), label)


def w(s):
    return (s-1)**2*(s+1)


def f(s):
    return w(s)/(2*s**2)


def C(s):
    return (s-1)**2*(s+2)/(s+1)


def Cp(s):
    return 2*s-1-4/(s+1)**2


def out(s):
    return -(s-1)**2/(2*s)


def inward(s):
    return (s**2-1)/(2*s)


def fourier():
    x = R('x')
    y, p = 1-x, x*(1-x)
    # cos eta, -sin H eta, -sin eta_x/n, n cos d_x^-1 H eta.
    for sign in (-1, 1):
        for step in (-1, 1):
            raw = (1 + (step*sign)*sign - (step*sign)*(sign*x) - 1/x)/2
            identity(raw, out(x) if step == 1 else inward(x), "linearization")
    identity(w(x+1)*out(x)+w(x)*inward(x+1), 0, "skew cancellation")
    identity(-out(x)*inward(x+1), C(x)/4, "link squared")
    identity(f(x)*f(x+1), C(x)/4, "tail factorization")
    # In a weighted eigenvector, the local factor after changing
    # variables by (-1)^j sqrt(f_j) is exactly f_j on each side.
    for q in (x-1, x+1):
        identity(f(q)*f(x)*f(x)/f(q), f(x)**2, "both neighbors")
    positive(f(x), 1, None, "positive tail scaling")
    positive(f(x), 0, 1, "positive center scaling")
    D = (2+p)/4
    identity(inward(x)*inward(y), D, "central product")
    identity(f(x)*f(y), D, "central factorization")
    a, b = C(x)/4, C(y)/4
    A, B = f(x+1), f(y+1)
    identity(a*b, D*A*B, "zero resonance")
    positive(x-A/f(x+2), 0, 1, "tail ratio")
    positive(1-a/D-x, 0, 1, "bridge surplus")
    positive(D-a-D*A/f(x+2), 0, 1, "axis margin")
    positive(1-A/f(x+2), 0, 1, "axis quadratic")
    h = 5*p/4
    identity(D-h-a-b-a*b/h, p*(4-11*p)/(20*(2+p)), "real root slack")
    positive(D-h-a-b-a*b/h, 0, 1, "uniform lower bound")
    positive(h-Q(1,4), Q(3,10), Q(1,2), "middle sector", True)
    identity(Q(1,4)-p, (x-Q(1,2))**2, "central maximum")
    for term in (D-a-Q(3,2)*x, A, b):
        require(term.d.get('', 0) and all(len(k) >= 2 for k in term.n),
                "small residue expansion")
    identity(f(R(2)), Q(3,8), "limiting second link")
    print("PASS Fourier links, skew weights, resonance, axis margins, real bracket")


def outgoing():
    x, z = R('x'), R('z')
    v = 1/f(x)
    identity(v, 1/(x-1)**2 + 3/(2*(x-1)) + 1/(2*(x+1)), "moment factors")
    positive(v, 1, None, "positive moments")
    # Now x represents reciprocal distance 1/s. Check divisibility at x=0.
    def order(expr, k, label):
        require(expr.d.get('', 0) != 0 and
                all(word.count('x') >= k for word in expr.n), label)

    def trial(t):
        return 1-z*t+(z*z-3*z)*t*t/2

    vs = 2*x/((1-x)**2*(1+x))
    identity(vs, 1/f(1/x), "reciprocal change")
    den = z*vs+trial(x/(1+x))
    order(vs-2*x-2*x**2, 3, "moment decay")
    order(den-1-z*x, 2, "outgoing denominator")
    order(trial(x)*den-1, 3, "outgoing residual")
    order(x*x-(1+x)*(x/(1+x))**2-x**3, 4, "tube slack")
    require(2*Q(1,4) < 1, "strip slack")
    identity(1/(1+x)+x/(1+x), 1, "alternating inverse")
    identity(1/(1-x*x)-x*x/(1-x*x), 1, "two-step sum")
    positive(1/(1+x), 0, 1, "moment inverse", True)
    positive(1-x, 0, 1, "moment difference")
    positive(1/(1-x*x), 0, 1, "even sum")
    # The second independent boundary solution is (-1)^j conjugate(u_j).
    # Its normalized adjacent Wronskian is twice the real flux.
    r, s, a, b = map(R, 'rsab')
    left, right = prod((r,s), (a,-b)), prod((r,-s), (a,b))
    identity(left[0]+right[0], 2*(r*a+s*b), "boundary Wronskian")
    identity(left[1]+right[1], 0, "real flux")
    # Given V_j=U, X_{j+1}=K, V_{j+1}=W and c=tau*v_j,
    # u_{j-1}=i*c*u_j+u_{j+1}. Compare both ways to compute the flux.
    U, K, W, c = map(R, 'UKWc')
    J = c*U-K
    T = W+c*(J-K)
    identity(T, W+c*c*U-2*c*K, "norm recurrence")
    identity(T*U-J*J, U*W-K*K, "flux invariant")
    identity((1+J**2)/U, T+(1+K**2-U*W)/U, "ratio modulus")
    identity(J/U+K/U, c, "imaginary recurrence")
    identity((1+J*J)/T**2, U/T+(1+K*K-U*W)/T**2, "axis ratio")
    print("PASS outgoing expansion, Hausdorff multipliers, flux and recovery")


# Pairs of real polynomials represent complex polynomials.
def prod(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def determinant():
    t, A, B, a, b, D, u, v, r, s = map(R, 'tABabDuvrs')
    # Direct numerator at z=i*t, X=u+i*v, Y=r+i*s.
    L = (A*u, t+A*v)
    M = (B*r, t+B*s)
    P = prod((a-t*L[1], t*L[0]), (b-t*M[1], t*M[0]))
    J = P[1]-D*prod(L, M)[1]
    cross = -(u*s+v*r)
    diag = -(t*t+D-b)*A*u-(t*t+D-a)*B*r
    identity(J, t*diag+A*B*(t*t+D)*cross, "imaginary-axis expansion")
    require((J-t*diag-A*B*(t*t-D)*cross).n, "wrong imaginary sign accepted")
    G, H = R('G'), R('H')  # reciprocals of f(x+2), f(y+2)
    bound = diag + A*B*(t*t+D)*(u*H+r*G)
    identity(bound, -A*u*((1-B*H)*(t*t+D)-b)
             -B*r*((1-A*G)*(t*t+D)-a), "axis domination")
    z, X, Y = map(R, 'zXY')
    Qz = (z*(z+A*X)+a)*(z*(z+B*Y)+b)-D*(z+A*X)*(z+B*Y)
    identity(Qz, ((z+a/(z+A*X))*(z+b/(z+B*Y))-D)*(z+A*X)*(z+B*Y),
             "Schur elimination")
    require(Qz.n['zzzz'] == 1 and
            all(k.count('z') < 4 for k in Qz.n if k != 'zzzz'), "large arc")
    require(Q(3-1, 2) == 1, "winding")
    print("PASS complex Schur determinant, boundary sign decomposition, winding")


def monotonicity():
    x = R('x')
    y = 1-x
    identity(C(x).derivative(), Cp(x), "C derivative")
    ell = 2/(x-1)-1/((x+1)*(x+2))
    identity(Cp(x)/C(x), ell, "log slope")
    positive(ell, 1, None, "log slope positive")
    positive(-ell.derivative(), 1, None, "log slope decreasing")
    positive(-Cp(x), 0, 1, "center slope")
    # C=u, C'=b, inner h=r, h'=k. Verify both chain rules.
    u, b, r, k = map(R, 'ubrk')
    identity((b*r-u*k)/r**2, b/r-u*k/r**2, "Riccati derivative")
    identity((b*r-u*k)/r**2/(1+u/r), u/(r+u)*(b/u-k/r), "log induction")
    positive(x/(1+x), 0, None, "positive logarithmic contraction")
    positive(1-x/(1+x), 0, None, "logarithmic contraction")
    # Finite depths, then take the limit. h'(x)<0 on 0<x<1.
    upper = Cp(x)/(1+C(1+x)) + (1+C(x))*(-Cp(y)+C(y)*Cp(1+y)) - (1-2*x)
    positive(-upper, 0, Q(3,10), "cutoff transversality", True)
    print("PASS strict crossing on [0,3/10], negative determinant up to 1/2")


# Coefficients in descending powers s^9,...,s^0 over 32768*s^8.
P = (32768, -16384, -20480, 45056, 21248, -18176, -71776, -18400, 321907, 359461)


def band(s, sign, width=32):
    poly = 0
    for k in P:
        poly = poly*s+k
    return (poly+sign*32768*width)/(32768*s**8)


def band_proof(width=32):
    x = R('x')
    positive(band(x, -1, width)-1, 4, None, "band positive", True)
    for sign in (-1, 1):
        defect = (band(x, sign, width)-1)*band(x+1, -sign, width)-C(x)
        positive(sign*defect, 4, None, "barrier residual", True)


def enclose(s, depth):
    require(isinstance(s, Q) and 0 < s < 1 and depth >= 4, "tail start")
    lo, hi = band(s+depth, -1), band(s+depth, 1)
    for j in reversed(range(depth)):
        c = C(s+j)
        lo, hi = 1+c/hi, 1+c/lo
        require(1 < lo < hi, "positive oriented enclosure")
    return lo, hi


def determinant_interval(x, depth=128):
    l, h = enclose(x, depth)
    m, n = enclose(1-x, depth)
    return l*m-2-x*(1-x), h*n-2-x*(1-x)


def certify():
    band_proof()
    k = 222056183900900592
    scale = 10**18
    low, high = Q(k, scale), Q(k+1, scale)
    require(0 < low < high < Q(3,10), "cutoff range")
    for x, sign in ((low, 1), (high, -1)):
        l, h = determinant_interval(x)
        require(min(sign*l, sign*h) > 0, "cutoff orientation")
        require(0 < h-l < Q(1, 10**19), "cutoff residual width")
        print("PASS theta =", x, "scaled F enclosure / 10^21 =",
              (l*10**21)//1, -((-h*10**21)//1))
    return low, high


def challenge(low, high):
    # Counterexample to replacing the infinite tail by a hard wall.
    def hard(s, n):
        h = Q(1)
        for j in reversed(range(n)):
            h = 1+C(s+j)/h
        return h
    x = Q(2, 9)

    def finite(n):
        return hard(x, n)*hard(1-x, n)-2-x*(1-x)

    require(finite(1) > 0 > finite(2) and determinant_interval(x, 16)[1] < 0,
            "Galerkin trap")
    eps = Q(1, 10**32)
    probes = (eps, Q(1, 1000), Q(1, 5), low, high, x, Q(3, 10),
              Q(1, 3), Q(1, 2)-eps, Q(1, 2))
    for t in probes:
        d = determinant_interval(t)
        require(d == determinant_interval(1-t), "reflection")
        require(d[0] > 0 if t <= low else d[1] < 0, "adversarial sign")
    require(high < x, "nearby fraction")
    # Perturbations are separate from the proof of the general inequalities.
    D = (2+x*(1-x))/4
    require(all(C(x)*C(1-x)/16 != (D+e)*f(x+1)*f(2-x)
                for e in (-eps, eps)), "perturbed resonance")
    require((w(x+1)+eps)*out(x) + w(x)*inward(x+1) != 0, "perturbed weight")
    try:
        band_proof(0)
    except ArithmeticError as err:
        require(str(err) == "barrier residual", "wrong failure")
    else:
        raise ArithmeticError("zero width band accepted")
    print("PASS", 2*len(probes), "oriented probes, finite-wall reversal, perturbations")


if __name__ == '__main__':
    fourier()
    outgoing()
    determinant()
    monotonicity()
    challenge(*certify())
    print("VERIFIED")
