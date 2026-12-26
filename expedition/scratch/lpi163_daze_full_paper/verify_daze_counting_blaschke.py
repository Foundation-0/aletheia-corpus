"""LPI-167. Standard library, outward integer intervals and exact fractions only."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from functools import cache
from pathlib import Path
from hashlib import sha256


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


# Every endpoint is an integer in units 2^-144.
D = 1 << 144


def point(q):
    q = Q(q) * D
    return q.numerator // q.denominator, -((-q.numerator) // q.denominator)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def mul(x, y):
    p = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(p)//D, -((-max(p))//D)


def divide(x, n):
    check(n > 0, "positive divisor required")
    return x[0]//n, -((-x[1])//n)


def root(x):
    return isqrt(x[0]*D), isqrt(x[1]*D) + 1


def recip(x):
    check(x[0] > 0, "inversion crosses zero")
    return D*D//x[1], -((-D*D)//x[0])


def magnitude(x):
    return Q(max(abs(x[0]), abs(x[1])), D)


def cadd(x, y):
    return add(x[0], y[0]), add(x[1], y[1])


def cmul(x, y):
    a, b = x
    c, d = y
    return add(mul(a, c), neg(mul(b, d))), add(mul(a, d), mul(b, c))


def log_ratio(n, m):
    # log(n/m) = 2 atanh(y), 0 <= y <= 1/3. Geometric tail.
    y = Q(n-m, n+m)
    check(0 <= y <= Q(1, 3), "log reduction")
    z = point(y*y)
    r = point(0)
    for j in reversed(range(48)):
        r = add(point(Q(2, 2*j+1)), mul(z, r))
    return add(mul(point(y), r), (0, point(3*y**97)[1]))


LOG2 = log_ratio(2, 1)


@cache
def log_n(n):
    k = n.bit_length()-1
    return add(mul(point(k), LOG2), log_ratio(n, 1 << k))


def term(n, s):
    # exp(-s log n / 2048), degree 32, then square eleven times.
    z = tuple(divide(neg(mul(v, log_n(n))), 2048) for v in s)
    check(sum(map(magnitude, z)) <= Q(1, 2), "exp reduction")
    one = (point(1), point(0))
    w = one
    for j in range(32, 0, -1):
        w = cadd(one, tuple(divide(v, j) for v in cmul(z, w)))
    e = point(Q(2, 2**33 * factorial(33)))[1]
    w = tuple(add(v, (-e, e)) for v in w)
    for _ in range(11):
        w = cmul(w, w)
    return w


N, K = 1024, 22


def primitive(a):
    # Mean-zero periodic A(n)-A(n-1)=a(n). Its oscillation is at
    # most 2 max|a| by taking the shorter arc of a five-cycle.
    check(len(a) == 5 and sum(a) == 0, "periodic primitive")
    b = [sum(a[:i+1]) for i in range(5)]
    return [v - Q(sum(b), 5) for v in b]


def weights(a):
    # K summations by parts starting at N. Boundary at step j is
    # -A_(j+1)(N-1) (1-shift)^j f(N) for f(n)=n^-s.
    w = [Q(a[n % 5]) if n < N else Q(0) for n in range(N+K)]
    for j in range(K):
        a = primitive(a)
        for i in range(j+1):
            w[N+i] -= a[(N-1) % 5] * (-1)**i * comb(j, i)
    return w


def dh_certificate():
    sqrt5 = root(point(5))
    kappa = mul(add(root(add(point(10), mul(point(-2), sqrt5))), point(-2)),
                recip(add(sqrt5, point(-1))))
    check(0 < kappa[0] < kappa[1] < D, "DH coefficient")
    a, b = weights([0, 1, 0, 0, -1]), weights([0, 0, 1, -1, 0])
    coeff = [add(point(x), mul(kappa, point(y))) for x, y in zip(a, b)]
    x, y = Q("0.80851718"), Q("85.69934849")
    h, radius, big = Q(1, 10**6), Q(1, 10**6), Q(1, 4)
    check(x-big > Q(1, 2) and x+radius < 1 and y > radius and
          x+y+2*big+K < 110, "DH disk conditions")
    # Throughout the big disk, |(1-shift)^j f(n)| <= 110^j n^(-1/2-j)
    # by integrating the j-th derivative on a unit cube. Hence each
    # boundary term <= 2*(220/N)^j/sqrt(N), and the remaining series
    # after K steps is bounded by the first term plus an integral.
    ratio = Q(220, N)
    check(isqrt(N)**2 == N, "N square")
    tail = ratio**K * (1 + Q(2*N, 2*K-1)) / isqrt(N)
    M = 65
    check(2*isqrt(N) + Q(2, isqrt(N))/(1-ratio) + tail < M, "Cauchy M")

    def evaluate(real):
        s = point(real), point(y)
        value = point(0), point(0)
        for n in range(1, N+K):
            if coeff[n] != (0, 0):
                value = cadd(value, tuple(mul(coeff[n], u) for u in term(n, s)))
        e = point(tail)[1]
        return tuple(add(u, (-e, e)) for u in value)

    v, w = evaluate(x), evaluate(x+h)
    base = sum(map(magnitude, v))
    diff = cadd(w, tuple(map(neg, v)))
    slope = max(max(u[0], -u[1], 0) for u in diff) * Q(1, D) / h
    # Cauchy coefficient bounds control both the slope and linear remainder.
    remainder = M*(radius/big)**2 / (1-radius/big)
    lower = slope - remainder/h
    check(h == radius and base+remainder < lower*radius, "DH Rouche")
    check(base < Q(1, 10**7) and lower > 1, "DH output bounds")
    print("DH: |f(c)| < 1e-7, |f'(c)| > 1, exactly one right zero in r=1e-6")


# The exact derivatives are cross products divided by squared lengths.
def quotient(a, b):
    x, y = a
    v, w = b
    norm = v*v+w*w
    return (x*v+y*w)/norm, (y*v-x*w)/norm


def angular(z, dz):
    return quotient(dz, z)[1]


def atan_bounds(x, n=40):
    check(0 <= x <= 1 and n % 2 == 0, "alternating enclosure")
    lo = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+x**(2*n+1)/(2*n+1)


def phase_test():
    # Machin: tan(4 atan(1/5)-atan(1/239))=1 in the first quadrant.
    t = Q(1, 5)
    for _ in range(2):
        check(0 < t < 1, "double angle")
        t = 2*t/(1-t*t)
    check((t-Q(1,239))/(1+t/239) == 1, "Machin identity")
    a, b = atan_bounds(Q(1,5))
    c, d = atan_bounds(Q(1,239))
    lo, hi = 16*a-4*d, 16*b-4*c
    check(Q(333,106) < lo < hi < Q(355,113), "pi bounds")
    for k in (2, 10, 100, 10**6):
        # Full negative turn plus the two omitted tails 4 atan(1/k).
        left, right = atan_bounds(Q(1,k))
        check(0 < 4*left < 4*right < Q(4,k), "integral tails")
        lower, upper = -2*hi+4*left, -2*lo+4*right
        check(-2*lo < lower < upper < 0 < -upper < -lower < 2*lo,
              "opposite turns, finite windows")
        if k == 2:
            l2, h2 = atan_bounds(Q(1,3))
            # atan(2) = pi/4 + atan(1/3)
            check(max(lower, -hi-4*h2) < min(upper, -lo-4*l2), "direct primitive")
    cases = 0
    for delta in (Q(1,10**6), Q(1,16), Q(1,5), Q(49,100)):
        for j in range(-101,102):
            u = Q(j,13)
            a, b = (-delta,u), (delta,u)
            B = quotient(a,b)
            event = quotient((-u,delta),(-u,-delta))  # PDF (12.26)
            check(event == (B[0],-B[1]) and sum(z*z for z in B) == 1,
                  "reciprocal event factor")
            velocity = angular(a,(0,1))-angular(b,(0,1))
            ev = angular((-u,delta),(-1,0))-angular((-u,-delta),(-1,0))
            check(velocity == -2*delta/(delta**2+u**2) == -ev < 0, "sign")
            check(angular(a,(0,1))+angular(b,(0,1)) == 0, "product invisible")
            # Disk kernel of 1/B on the right half-plane has negative diagonal.
            x = 2*delta
            inv = quotient((x+delta,u),(x-delta,u))
            check((1-sum(z*z for z in inv))/(2*x) == -2*delta/((x-delta)**2+u*u),
                  "one negative square")
            cases += 1
    print(f"phase: {cases} cases, exact lifted turns -2pi and +2pi, 4 tail enclosures")


def selberg_test():
    # Pin the theorem used as input. This is a source check, not a Lean replay.
    src = Path(__file__).resolve().parents[1]/"lpi161_strike2_and_portals/selberg_audit/SelbergZerosFull.lean"
    data = src.read_bytes()
    check(sha256(data).hexdigest() ==
          "e854f49f707b6edfaab3c37f1e7f7ce6b4bed36bcde0a14106fd9dd6fc3ffc96",
          "re-audit Selberg source")
    witness = data.decode().split("theorem expanded :",1)[1].split(":= by",1)[0]
    for phrase in ("1/2 < z.re", "z.re < 1", "0 < z.im", "F z = 0", "F (conj z) = 0",
                   "‖α p j‖ = 1", "2 * ∑ j, lambda j = 25", "Λ (1-conj s)"):
        check(phrase in witness, "missing Selberg premise")
    for t in (-1, Q(-3,7), 0, Q(2,5), 1, Q(21,20), Q(25,23), Q(12,11)):
        p = [1,-t]+[0]*22+[t,-1]
        q = [1]+[1-t]*23+[1]
        check([x-y for x,y in zip(q+[0],[0]+q)] == p, "P=(1-X)Q")
        check(sum(q) == 25-23*t and list(reversed(p)) == [-x for x in p], "reciprocal")
        if t > 1:
            check(t.denominator != 1 and 1 < t < 2, "nonintegral pole order")
        if t == Q(12,11):
            check(sum(q) == Q(-1,11), "root inside disk by IVT")
    print("Henriksson: expanded source pinned, P_t algebra passed, constant-t premise rejected")


def raw_return_test():
    # At p=2 take z=-i. The right trace (z-r)/(1-rz) has real part
    # -2r/(1+r^2), separated from the line branch Re z=0.
    r = root(point(Q(1,2)))
    check(mul(mul(point(-2), r), point(Q(2,3)))[1] < 0, "seam mismatch")
    # Each p>2^10 has spacing <1 by 10 log 2 > 2 pi.
    check(10*LOG2[0]*113 > 710*D, "spacing")
    primes = [p for p in range(1025,2049) if all(p%i for i in range(2,isqrt(p)+1))]
    check(len(primes) == 137, "prime count")
    for p in primes:
        check(log_n(p)[0]*113 > 710*D, "one crossing per unit interval")
        check(4*p+(p-1)**2 == (p+1)**2, "unimodular prime phase")
    print("raw diagonal: >=137 crossings per open unit interval from (1024,2048], seam mismatch")


def count_test():
    # Multiplicity bookkeeping, including strict right + reflected left.
    for line in range(12):
        for right in range(12):
            total = line+2*right
            turns = -right
            check(total-line == -2*turns, "finite divisor identity")
            for out in range(line+1):
                check(total-out == 2*right+(line-out), "registered loss")
                check(total-out >= 2 or total == line, "cofinal squeeze")
            if right:
                check(line < total and total-line >= 2, "both witnessed cases")
    print("counts: 144 divisors, 936 registrations, each witnessed pair costs >=2")


if __name__ == "__main__":
    phase_test()
    dh_certificate()
    selberg_test()
    raw_return_test()
    count_test()
    print("PASS")
