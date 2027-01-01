#!/usr/bin/env python3
"""Independent algebra and stress checks for PROOF.md, using only the standard library."""
import cmath
from fractions import Fraction as F
import math
import random

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

rng = random.Random(20261231)


class Poly(dict):
    """Sparse polynomials over Q, with sorted strings of one-letter variables."""

    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((k, v) for k, v in value.items() if v)
        elif isinstance(value, str):
            super().__init__({value: F(1)})
        else:
            super().__init__({"": F(value)} if value else {})

    def __add__(self, other):
        out = self.copy()
        for k, v in Poly(other).items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = {}
        for k, a in self.items():
            for j, b in Poly(other).items():
                key = "".join(sorted(k + j))
                out[key] = out.get(key, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        result = Poly(1)
        for _ in range(n):
            result = result * self
        return result


def symbolic():
    d, g, t, u, v, s, x, y, j, b, z, k, n = map(Poly, "dgtuvsxyjbzkn")
    # Lemma 1. Multiply by 1+g to eliminate p=2/(1+g).
    assert not ((1-g)*(1+g)**2 + (1+g)*(1-g)**2 - 2*(1-g)*(1+g))
    assert not ((x+g*y)**2 + (x-g*y)**2 - 2*(x*x+g*g*y*y))
    # A missing conjugate perturbation would leave p/2 instead of 1-g.
    assert Poly(1) - (1-g)*(1+g) == g*g
    # Mobius transformations, resolvent reduction and circle identities.
    a = 1+t
    assert (a*u-1)*(a-v)-(a*v-1)*(a-u) == t*(2+t)*(u-v)
    assert a*u-1 == (2+t)*t-a*(a-u)
    assert (a-u)+(a*u-1) == t*(1+u)
    assert (a*u-1)*(a-u) == (a*a+1)*u-a*(u*u+1)
    assert (a-u)*(a*u-1)-t*t*u == -a*(u-1)**2
    assert ((1+s)*u-v) - (u-v) == s*u
    # Reflected resolvent, exponents, Young inequality, and remaining margin.
    assert (1+d)*(x*x+y*y-2*d*x*y)-(1-d)*(x*x+y*y+2*d*x*y) == 2*d*(x-y)**2
    assert (2-b)**2-4*(1-b) == b*b
    assert (1+d)-2*d == 1-d
    assert (1+d)*(1-g) == 1-d-(g*(1+d)-2*d)
    assert (2-t)**2 - 4*(1-t) == t**2
    # Ground state, with r and inverse r eliminated by their sum and difference.
    R = 1+s
    assert (2*R+d*d*s*s)**2-4*R*R == d*d*s*s*(4*R+d*d*s*s)
    assert 4*R+d*d*s*s-(2+d*d*s)**2 == (1-d*d)*(4*s+d*d*s*s)
    assert (j-1+b) == j-(1-b)
    # Twice the numerator in (11), modulo (2-b)d=b. z denotes the radical.
    raw = 2*b-b*(2*R+d*d*s*s)+(2-b)*d*s*z
    assert raw-b*s*(z-2-d*d*s) == ((2-b)*d-b)*s*z
    # Ground state sum of squares on one edge, after multiplying by h_j*h_{j+1}.
    assert (v*x-u*y)**2 == v*v*x*x+u*u*y*y-2*u*v*x*y
    # Localisation cancellation after multiplication by N+5K.
    assert (1+s)*(n+5*k)-n-5*k == s*(n+5*k)
    assert 2*F(22, 7)**2 < 25
    print("PASS  polynomial identities over Q, including the two exponent thresholds")


def weights2(n, b, rho=F(1), mode="joined"):
    values = []
    for j in range(1, n):
        i = min(j, n-j) if mode == "joined" else j
        special = mode == "one" or i <= n//4
        values.append(rho*rho*(1 + b/i if special else F(1)))
    return values


def positive_pivots(w2, s, inv_k2):
    """LDL* of ((1+s)I-T)*((1+s)I-T)-s^2/K^2. The last edge is absent."""
    r2 = (1+s)**2
    pivot = r2 + (w2[0] if w2 else 0) - inv_k2*s*s
    if pivot <= 0:
        assert pivot < 0, "zero pivot alone is inconclusive"
        return False
    for i, wi in enumerate(w2):
        next_w = w2[i+1] if i+1 < len(w2) else 0
        pivot = r2 + next_w - inv_k2*s*s - r2*wi/pivot
        if pivot <= 0:
            assert pivot < 0, "zero pivot alone is inconclusive"
            return False
    return True


def exact_all_radii():
    """Positive leading minors certify the lower singular value at every s >= 0."""
    s = Poly("s")
    count = 0
    noncontractive = 0
    for d, k in ((F(3,5), F(5,4)), (F(4,5), F(5,3))):
        b = 2*d/(1+d)
        for n in (4, 8, 12, 16, 24, 32):
            w = weights2(n, b, n/(n+5*k))
            noncontractive += max(w) > 1
            prev, cur = Poly(0), Poly(1)
            for i, wi in enumerate(w+[0]):
                # Leading principal minors of the tridiagonal matrix in Section 5.
                diag = 1+wi+2*s+d*d*s*s
                off2 = (w[i-1] if i else 0)*(1+s)**2
                prev, cur = cur, diag*cur-off2*prev
                assert cur[""] > 0 and min(cur.values()) >= 0
                assert cur["s"*(2*i+2)] == d**(2*i+2)
                count += 1
            assert cur[""] == 1
    assert noncontractive >= 2
    print(f"PASS  {count} polynomial minors certifying all radii for 12 matrices")


def exact_shifts():
    count = 0
    for m in (F(1,100), F(1,5), F(1,3), F(1,2), F(2,3), F(9,10)):
        d, k = 2*m/(1+m*m), (1+m*m)/(1-m*m)
        b = 2*d/(1+d)
        assert k*k*(1-d*d) == 1 and (2-b)*d == b
        assert (1-b)*(k*(1+d))**2 == 1
        for n in (1, 2, 5, 8, 17, 40, 73, 128):
            rho = n/(n+5*k)
            assert 1-rho == 5*k*rho/n
            joined = weights2(n, b, rho)
            lhs = math.prod(joined)
            rhs = rho**(2*(n-1))*math.prod((1+b/j)**2 for j in range(1,n//4+1))
            assert lhs == rhs
            for w in (weights2(n, b, mode="one"), weights2(n, b, mode="flat"), joined):
                for s in (F(1,1000*n), F(1,n), F(7,n), F(1,4), F(1), F(17), F(1000)):
                    assert positive_pivots(w, s, 1-d*d)
                    count += 1
    # Negative controls are exact failures, independent of any tolerance.
    assert not positive_pivots([F(9)], F(2), F(1))
    assert not positive_pivots(weights2(256, F(99,100)), F(12,256), F(16,25))
    assert not positive_pivots(weights2(128, F(3,4), mode="one"), F(1), F(1))
    print(f"PASS  {count} rational tridiagonal certificates and 3 rejected false bounds")


def close(a, b, tol=2e-10):
    assert abs(a-b) <= tol*(1+abs(a)+abs(b)), (a, b)


def norm(x):
    return math.sqrt(sum(abs(a)**2 for a in x))


def inner(x, y):
    return sum(a*b.conjugate() for a, b in zip(x, y))


def add(x, y, c=1):
    return [a+c*b for a, b in zip(x, y)]


def scale(c, x):
    return [c*a for a in x]


def unit(x):
    return scale(1/norm(x), x)


def sample(n):
    return unit([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)])


def apply_shift(w, x):
    return [0]+[a*b for a, b in zip(w, x)]


def solve_shift(w, z, x):
    y = [x[0]/z]
    for a, b in zip(w, x[1:]):
        y.append((b+a*y[-1])/z)
    return y


def shift_stress():
    checks = 0
    for d in (.001, .1, .5, .8, .97, .999):
        k, b = 1/math.sqrt(1-d*d), 2*d/(1+d)
        for n in (2, 3, 5, 16, 33, 128, 513):
            rho = n/(n+5*k)
            w = [math.sqrt(v) for v in weights2(n, b, rho)]
            assert math.prod(w) >= math.exp(-5*k)*(n/4)**b
            phi = [math.pi*max(0, min(.5, j/n-.25)) for j in range(1,n+1)]
            e = [[fn(t) for t in phi] for fn in (math.cos, math.sin)]
            left = [math.sqrt(v) for v in weights2(n, b, rho, "flat")]
            for s in (1e-4/n, 1/n, 10/n, .2, 1, 10, 100):
                z = (1+s)*cmath.exp(2j*math.pi*rng.random())
                x = sample(n)
                y = solve_shift(w, z, x)
                close(norm(add(scale(z, y), apply_shift(w, y), -1)), 1)
                assert s*norm(y) <= k+1e-9
                assert positive_pivots([a*a for a in w], s, 1-d*d)
                comm = 0
                for diag, side in zip(e, (left, left[::-1])):
                    dx = [a*v for a, v in zip(diag,x)]
                    wdx = apply_shift(w, dx)
                    close(norm(add(wdx, apply_shift(side, dx), -1)), 0)
                    dwx = [a*v for a, v in zip(diag,apply_shift(w,x))]
                    comm += norm(add(wdx, dwx, -1))**2
                assert comm <= (5*rho/n)**2+1e-14
                checks += 1
        for s in (.05, .2, 1, 5, 10):
            # Stable smaller root of r+1/r=2+d^2*s^2/R.
            R = 1+s
            c = d*d*s*s/R
            r = 2/(2+c+math.sqrt(c*(4+c)))
            for j in (1, 2, 10, 87):
                back = (1-(1-b)/j)/r if j > 1 else 0
                val = 2*R+c*R+b/j-R*(r*(1+1/j)+back)
                radical = math.sqrt(4*R+d*d*s*s)
                expected = b*s*(radical-2-d*d*s)/(2*j)
                close(val, expected+(R*b/r if j == 1 else 0))
                assert val > -1e-11
            n = 20
            x = sample(n)+[0]
            w = [math.sqrt(1+b/j) for j in range(1,n+1)]
            h = [1.]
            for j, v in enumerate(w, 1):
                h.append(h[-1]*r*(1+1/j)/v)
            lhs = norm(add(scale(R, x), apply_shift(w, x), -1))**2-(1-d*d)*s*s
            rhs = 0
            for i, v in enumerate(w):
                rhs += R*v*h[i]*h[i+1]*abs(x[i]/h[i]-x[i+1]/h[i+1])**2
                hh = (2*R+d*d*s*s+b/(i+1))*h[i]-R*v*h[i+1]
                if i:
                    hh -= R*w[i-1]*h[i-1]
                rhs += hh/h[i]*abs(x[i])**2
            close(lhs, rhs)
    print(f"PASS  {checks} complex shifted systems, localisation and ground state squares")


def perturbation():
    for m in (2, 3, 5, 10, 32):
        p = 2*m/(2*m-1)
        g = 2/p-1
        size = 2*m+1
        lam = [cmath.exp(2j*math.pi*j/size) for j in range(size)]
        close(sum(lam), 0)
        close(sum(v*v for v in lam), 0)
        close(1/m, 1-g)
        for j in range(m+1):
            assert math.comb(m,j)**2 <= math.comb(m,j)*m**j
        for _ in range(20):
            x, y = sample(2)
            moment = sum(abs(x+z*y/math.sqrt(m))**(2*m) for z in lam)/size
            assert moment <= 1+1e-10
            angle = cmath.exp(2j*math.pi*rng.random())
            t = .0002
            estimate = 0
            for phase in (angle, 1j*angle):
                h = [phase*z+g*(phase*z).conjugate() for z in lam]
                for sign in (-1, 1):
                    f = [1+sign*t*z for z in h]
                    val = (sum(abs(z)**p for z in f)/size)**(2/p)
                    estimate += (val-1)/(4*t*t)
            close(estimate, 1-g, 2e-6)
        # Replacing the balanced phases by the constant 1 violates the gain.
        unbalanced = [1]*size
        assert abs(sum(unbalanced)/size)**2 > 1-g+1e-4
        assert p/2 > 1-g  # Loss when the conjugate term is omitted.
    print("PASS  sharp extremizers, second differences and unbalanced negative control")


def mobius(t, z):
    return ((1+t)*z-1)/(1+t-z)


def resolvent_stress():
    """2 by 2 Jordan matrices with independent resolvent formulas."""
    checks = 0
    for theta in (0., .33, 2.2, 5.3):
        centre = cmath.exp(1j*theta)
        for t in (.0001, .003, .009):
            for count in (5, 9, 17):
                values = [cmath.exp(2j*math.pi*(j+.21)/count) for j in range(count)]
                points = [centre*(1+(1+t)*v)/(1+t+v) for v in values]
                angles = [cmath.phase(z/centre) for z in points]
                ell = max(angles)-min(angles)
                assert ell < .25 and t <= 3*ell
                s = .99*min(abs(a-b) for i,a in enumerate(points) for b in points[:i])
                assert s <= 4*math.pi*t
                lam = [mobius(t,z/centre).conjugate() for z in points]
                close(sum(lam), 0)
                assert norm([s/abs(1+t-u/centre) for u in points]) < 20
                for a in (.0, .7, .999):
                    # R(z) = I/(z-lambda) + B/(z-lambda)^2 for B^2=0.
                    eig = a*centre
                    edge = (1-a)*(1+2j)
                    k = 1+abs(edge)/(4*(1-a))
                    d = math.sqrt(1-1/k**2)
                    D = k*(1+d)

                    def solve(z, x):
                        e = z-eig
                        return [x[0]/e+edge*x[1]/e**2, x[1]/e]

                    def P(x):
                        return scale(t*centre,solve((1+t)*centre,x))

                    def Q(x):
                        return add(scale(2+t,P(x)),x,-(1+t))

                    x = sample(2)
                    assert norm(add(scale(2,P(x)),x,-1)) <= D+1e-10
                    assert norm(Q(x)) <= D+t*(1+k)+1e-10
                    for u, phase in zip(points,lam):
                        y = sample(2)
                        z = (1+s)*u
                        v = scale(s,solve(z,y))
                        assert norm(v) <= k+1e-10
                        lhs = add(Q(v),v,-phase.conjugate())
                        rhs = scale((2+t)*s/(1+t-u/centre),
                                    P(add(scale(u/centre,v), y, -1/centre)))
                        close(norm(add(lhs,rhs,-1)), 0, 1e-8)
                        diff = scale(-1,solve(z,solve(z,x)))
                        h = 1e-5*abs(z-eig)
                        numeric = scale(.5/h,add(solve(z+h,x),solve(z-h,x),-1))
                        assert norm(add(diff,numeric,-1)) < 1e-5*(1+norm(diff))
                        checks += 1
    print(f"PASS  {checks} balanced samples, Mobius errors and complex derivatives")


def fourier_stress():
    cases = 0
    for size in (2, 4, 8, 15):
        w = [rng.uniform(.5,1.3) for _ in range(size-1)]
        x, y = sample(size), sample(size)
        true = x
        for n in range(size+3):
            s = 1/(n+1)
            radius = 1+s
            steps = 128
            samples = [cmath.exp(2j*math.pi*j/steps) for j in range(steps)]
            powers = []
            derivatives = []
            for u in samples:
                z = radius*u
                v = solve_shift(w,z,x)
                vp = scale(-1j*z, solve_shift(w,z,v))
                powers.append(inner(v,y)*u**(n+1))
                derivatives.append(inner(vp,y)*u**(n+1))
                adj = solve_shift(w[::-1],z.conjugate(),y[::-1])[::-1]
                close(inner(vp,y),-1j*z*inner(v,adj))
            exact = inner(true,y)
            close(sum(powers)*radius**(n+1)/steps,exact)
            close(sum(derivatives)*radius**(n+1)/(-1j*(n+1)*steps),exact)
            assert abs(exact) <= math.e*s*sum(map(abs,derivatives))/steps+1e-10
            true = apply_shift(w,true)
            cases += 1
    print(f"PASS  {cases} Fourier extractions, derivative products and variation bounds")


def growing_example():
    n = 65536
    d = .5
    k = 1/math.sqrt(1-d*d)
    b = 2*d/(1+d)
    rho = n/(n+5*k)
    vals = weights2(n,b,rho)
    power = math.exp(.5*math.fsum(math.log(x) for x in vals))
    assert power > 2 and power >= math.exp(-5*k)*(n/4)**b
    for s in (1/n, .001, .01, .1, 1, 10, 100):
        assert positive_pivots(vals, s, 1-d*d)
    print(f"PASS  N={n}, K<={k:.8f} by proof, norm at N-1 = {power:.8f}")


if __name__ == "__main__":
    symbolic()
    exact_shifts()
    exact_all_radii()
    perturbation()
    resolvent_stress()
    shift_stress()
    fourier_stress()
    growing_example()
    print("All checks passed. Finite tests do not prove the theorem.")
