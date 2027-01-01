#!/usr/bin/env python3
"""Law-5 break attempts against neon_classical_lab.py claims. Round 1.

Every block tries to falsify a promoted N2 before accepting it.
Prints PASS only for statements that survived the attack.
"""
from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 80

def ext_gcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = ext_gcd(b, a % b)
    return g, y, x - (a // b) * y


def qin_pairwise(residues, moduli):
    r, m = residues[0] % moduli[0], moduli[0]
    for ri, mi in zip(residues[1:], moduli[1:]):
        g, u, _ = ext_gcd(m, mi)
        if (ri - r) % g != 0:
            return None
        lcm = (m // g) * mi
        step = ((ri - r) // g) * u % (mi // g)
        r = (r + m * step) % lcm
        m = lcm
    return r, m


def garner(residues, moduli):
    """Returns (x, status). status FAIL_NOT_COPRIME if any pair shares a factor."""
    v = []
    for i, p in enumerate(moduli):
        cur = residues[i] % p
        for j in range(i):
            g, inv, _ = ext_gcd(moduli[j] % p, p)
            if g != 1:
                return None, f"FAIL_NOT_COPRIME gcd({moduli[j]},{p})={g}"
            inv %= p
            cur = ((cur - v[j]) * inv) % p
        v.append(cur)
    x = 0
    for i in range(len(moduli) - 1, -1, -1):
        x = x * moduli[i] + v[i]
    return x, "OK"


def explicit_crt_peak_bits(residues, moduli):
    M = 1
    for p in moduli:
        M *= p
    terms = []
    peak_term = 0
    acc = 0
    peak_acc = 0
    for ri, p in zip(residues, moduli):
        Mi = M // p
        g, inv, _ = ext_gcd(Mi % p, p)
        assert g == 1
        inv %= p
        term = ri * Mi * inv  # before reduction
        terms.append(term)
        peak_term = max(peak_term, abs(term).bit_length())
        acc += term
        peak_acc = max(peak_acc, abs(acc).bit_length())
    x = acc % M
    return x, M, peak_term, peak_acc, M.bit_length()


print("=" * 72)
print("B1  non-coprime CRT vs Garner  (do not fuse the two operators)")
mods = [256, 192, 240, 251, 257]
comment_lcm = 247_699_200  # stale product printed in neon_classical_lab.py
true_prod = 256 * 3 * 5 * 251 * 257
x_true = 123456789
res = [x_true % m for m in mods]
rec = qin_pairwise(res, mods)
assert rec is not None and rec[0] == x_true % rec[1]
print(f"  pairwise LCM reconstruction: LCM={rec[1]}  comment_in_lab={comment_lcm}  256*3*5*251*257={true_prod}")
print(f"  comment matches executed LCM? {comment_lcm == rec[1]}")
gx, gst = garner(res, mods)
print(f"  Garner on the SAME non-coprime pool: {gst}")
bad = qin_pairwise([1, 2], [256, 192])
print(f"  incompatible 1 mod 256, 2 mod 192 (gcd=64): {bad}")

print("\n" + "=" * 72)
print("B2  explicit-CRT overshoot is real arithmetic, not a kernels#128 measurement")
primes = [65521, 65519, 65497, 65479, 65449, 65447, 65437, 65423]
for label, pool in (
    ("L=9 representative", [256] + primes),
    ("L=4 representative", [256] + primes[:3]),
):
    Mprobe = 1
    for p in pool:
        Mprobe *= p
    xt = (1 << (Mprobe.bit_length() - 6)) + 123456789
    rems = [xt % p for p in pool]
    x, M, peak_term, peak_acc, mbits = explicit_crt_peak_bits(rems, pool)
    assert x == xt % M
    gx, gst = garner(rems, pool)
    assert gst == "OK" and gx == xt % M
    # neon's proxy: bit_length(len * max(p) * M) - bit_length(M)
    proxy = (len(pool) * max(pool) * M).bit_length() - mbits
    print(
        f"  {label}: M_bits={mbits}  measured_term_peak={peak_term} "
        f"(+{peak_term - mbits})  acc_peak={peak_acc} (+{peak_acc - mbits})  "
        f"neon_proxy_overshoot=+{proxy}"
    )

print("\n" + "=" * 72)
print("B3  Möbius certificate vs the slogan 'Delta>0 => |z|=1', and vs Zengcheng")


def poly_mul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_pow(p, e):
    r = [Fraction(1)]
    base = p
    while e:
        if e & 1:
            r = poly_mul(r, base)
        base = poly_mul(base, base)
        e >>= 1
    return r


def mobius_Q(coeffs_deg_desc):
    """Q(w)=(1-w)^n P((1+w)/(1-w)), coeffs of P from degree n down to 0."""
    n = len(coeffs_deg_desc) - 1
    Q = [Fraction(0)] * (n + 1)
    for k, ck in enumerate(coeffs_deg_desc):
        term = poly_mul(poly_pow([Fraction(1), Fraction(1)], n - k), poly_pow([Fraction(1), Fraction(-1)], k))
        for i in range(n + 1):
            Q[i] += ck * term[i]
    return Q  # low degree to high? term is built low-to-high. Return low-to-high.


def unit_circle_certificate(coeffs_deg_desc):
    """For a reciprocal quartic, both t-roots of C t^2 + B t + A must be real and <= 0.
    Delta>0 alone is not sufficient. Odd vanishing is reciprocity, not Lee-Yang."""
    Q = mobius_Q(coeffs_deg_desc)  # index = power of w
    assert all(Q[i] == 0 for i in range(1, len(Q), 2)), Q
    A, B, C = Q[0], Q[2], Q[4]
    disc = B * B - 4 * A * C
    # t = [-B ± sqrt(disc)] / (2C); need both <= 0
    on_circle = False
    reason = ""
    if disc < 0:
        reason = "disc<0"
    elif C == 0:
        reason = "C=0"
    else:
        # sum of t-roots = -B/C, product = A/C
        sum_t = -B / C
        prod_t = A / C
        on_circle = disc >= 0 and sum_t <= 0 and prod_t >= 0 and A * C > 0
        # if A,C same sign and B,C same sign then both t <= 0 when disc>=0
        reason = f"A={A} B={B} C={C} disc={disc} sum_t={sum_t} prod_t={prod_t}"
    return on_circle, disc, reason


u = Fraction(1, 2)
Pk4 = [Fraction(1), 4 * u**3, 6 * u**4, 4 * u**3, Fraction(1)]
ok, disc, reason = unit_circle_certificate(Pk4)
print(f"  K4 u=1/2: on_circle={ok} disc={disc}")
print(f"    {reason}")
# brute Ising weights: z^{n_minus} u^{n_disagree} on K4
from itertools import combinations
edges = list(combinations(range(4), 2))
# compare coefficient of z^k as polynomial in u, by enumeration over subsets of minus-spins
def ising_coeff(k):
    total = 0
    # choose k vertices to be minus
    for minus in combinations(range(4), k):
        ms = set(minus)
        disagree = 0
        for i, j in edges:
            if (i in ms) != (j in ms):
                disagree += 1
        total += u**disagree
    return total
brute = [ising_coeff(k) for k in range(5)]
print(f"  brute K4 coeffs z^0..z^4 at u=1/2: {brute}")
print(f"  matches stated P (reversed to low-to-high): {list(reversed(Pk4)) == brute}")

# Counterexample: reciprocal, four real roots off the circle: 2, 1/2, 3, 1/3
# P = (z-2)(z-1/2)(z-3)(z-1/3)
a = poly_mul(poly_mul([Fraction(-2), 1], [Fraction(-1, 2), 1]),
             poly_mul([Fraction(-3), 1], [Fraction(-1, 3), 1]))
# a is low-to-high
P_off = list(reversed(a))
ok2, disc2, reason2 = unit_circle_certificate(P_off)
print(f"  OFF-CIRCLE reciprocal (roots 2,1/2,3,1/3): on_circle={ok2} disc={disc2}")
print(f"    Delta>0? {disc2 > 0}   slogan would say ON the circle. Actual: OFF.")
print(f"    {reason2}")

u2 = 2
Pk4_af = [Fraction(1), 4 * u2**3, 6 * u2**4, 4 * u2**3, Fraction(1)]
ok3, disc3, reason3 = unit_circle_certificate([Fraction(c) for c in Pk4_af])
print(f"  same shape at u=2 (not ferromagnetic): on_circle={ok3} disc={disc3}")
print(f"    {reason3}")

print("\n" + "=" * 72)
print("B4  cubic discriminant sign already separates the two cubics; Hermite is needed at deg>=4")


def inertia_rational(H):
    """Exact inertia of a symmetric rational matrix via diagonal-pivoting congruence."""
    n = len(H)
    A = [[Fraction(x) for x in row] for row in H]
    pos = neg = 0
    k = 0
    while k < n:
        piv = next((i for i in range(k, n) if A[i][i] != 0), None)
        if piv is None:
            break
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        pivv = A[k][k]
        pos += pivv > 0
        neg += pivv < 0
        for i in range(k + 1, n):
            factor = A[i][k] / pivv
            for j in range(k, n):
                A[i][j] -= factor * A[k][j]
        k += 1
    return pos, neg


def hermite_from_roots(roots):
    """roots are (re, im) integer pairs. Power sums of these examples are integers."""
    n = len(roots)
    s = []
    for k in range(2 * n - 1):
        acc = 0j
        for re, im in roots:
            acc += complex(re, im) ** k
        if abs(acc.imag) > 1e-8 or abs(acc.real - round(acc.real)) > 1e-8:
            raise RuntimeError(f"non-integral power sum at k={k}: {acc}")
        s.append(Fraction(round(acc.real)))
    H = [[s[i + j] for j in range(n)] for i in range(n)]
    return H, inertia_rational(H)


def sylvester_det(coeffs):
    # monic, disc = (-1)^{n(n-1)/2} / leading * Res(f, f')
    n = len(coeffs) - 1
    # f' 
    dp = [Fraction(n - i) * Fraction(coeffs[i]) for i in range(n)]
    # dp[0] is coeff of x^{n-1}, length n
    m = 2 * n - 1
    S = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    for r in range(n - 1):
        for c, val in enumerate(coeffs):
            S[r][r + c] = Fraction(val)
    for r in range(n):
        for c, val in enumerate(dp):
            S[n - 1 + r][r + c] = Fraction(val)
    # determinant
    A = [row[:] for row in S]
    det = Fraction(1)
    for k in range(m):
        piv = None
        for i in range(k, m):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, m):
            f = A[i][k] / A[k][k]
            for j in range(k, m):
                A[i][j] -= f * A[k][j]
    sign = 1 if (n * (n - 1) // 2) % 2 == 0 else -1
    return sign * det


for label, roots in (
    ("4 real", [(1, 0), (2, 0), (3, 0), (4, 0)]),
    ("0 real", [(0, 1), (0, -1), (0, 2), (0, -2)]),
    ("2 real", [(1, 0), (2, 0), (0, 1), (0, -1)]),
    ("3 real cubic", [(1, 0), (2, 0), (3, 0)]),
    ("1 real cubic", [(1, 0), (1, 1), (1, -1)]),
):
    _H, iner = hermite_from_roots(roots)
    print(f"  Hermite inertia {label}: {iner}")

for name, coef in (
    ("4 real", [1, -10, 35, -50, 24]),
    ("0 real", [1, 0, 5, 0, 4]),
    ("2 real", [1, -3, 3, -3, 2]),
    ("3 real cubic", [1, -6, 11, -6]),
    ("1 real cubic", [1, -3, 4, -2]),
):
    D = sylvester_det(coef)
    print(f"  Disc({name}) = {D}")

print("\n" + "=" * 72)
print("B5  4^k stall does NOT make Wada/Markov irreplaceable — kill the wrong ratio")


def trap_dec(N):
    h = Decimal(1) / Decimal(N)
    s = Decimal(1) / 2  # f(0)=1, f(1)=0
    for k in range(1, N):
        x = Decimal(k) / Decimal(N)
        s += (Decimal(1) - x * x).sqrt()
    return s * h


pi = Decimal(1)
# Machin-free: use a high-precision pi from atan series of 1/5, 1/239? simpler: math is not enough.
# Use Gauss integral value computed from the smooth substitution at huge N as reference? 
# Better: pi = 4 * sum, or decimal atan.
def atan_dec(x):
    x = Decimal(x)
    # series for |x|<=1
    term = x
    acc = x
    xx = x * x
    k = 1
    while True:
        term *= -xx
        k += 2
        nxt = acc + term / Decimal(k)
        if nxt == acc:
            return acc
        acc = nxt

pi_d = 16 * atan_dec(Decimal(1) / 5) - 4 * atan_dec(Decimal(1) / 239)
pi4 = pi_d / 4
print(f"  pi/4 reference {pi4}")

Ns = [4, 8, 16, 32, 64, 128]
traps = [trap_dec(N) for N in Ns]
print("  plain trap errors:")
for N, t in zip(Ns, traps):
    print(f"    N={N:4d}  err={abs(t - pi4):.6e}")

# one-step generalized Richardson with ratio 2^{3/2}, eliminating h^{3/2}
r = Decimal(2) ** (Decimal(3) / Decimal(2))  # 2*sqrt(2)


def elim(fine, coarse, ratio):
    return (ratio * fine - coarse) / (ratio - 1)

print("  eliminate ONLY h^{3/2} (ratio 2^(3/2), not 4):")
for i in range(1, len(Ns)):
    acc = elim(traps[i], traps[i - 1], r)
    print(f"    N={Ns[i]:4d}  err={abs(acc - pi4):.6e}")

# second column: after h^{3/2} is gone, leading remainder ~ h^2, ratio (2)^2=4 on the accelerated column
# Also try eliminating h^{3/2} then h^2 then h^{5/2}
print("  two-step: h^{3/2} then h^2:")
col1 = [elim(traps[i], traps[i - 1], r) for i in range(1, len(Ns))]
# step doubles, h -> h/2, h^2 ratio is 4
for i in range(1, len(col1)):
    acc = elim(col1[i], col1[i - 1], Decimal(4))
    print(f"    N={Ns[i+1]:4d}  err={abs(acc - pi4):.6e}")

# Wada substitution: x=sin theta, integrand cos^2 theta on [0, pi/2]
half_pi = pi_d / 2

def trap_wada(N):
    h = half_pi / Decimal(N)
    # f(theta)=cos^2 = (1+cos 2theta)/2
    def f(th):
        return (Decimal(1) + (Decimal(2) * th).cos()) / 2 if False else None
    s = Decimal(0)
    for k in range(N + 1):
        th = h * Decimal(k)
        val = (Decimal(1) + decimal_cos(2 * th)) / 2
        w = Decimal(1) / 2 if k in (0, N) else Decimal(1)
        s += w * val
    return s * h

def decimal_cos(x):
    # Taylor around 0 with reduction mod 2pi
    two_pi = pi_d * 2
    x = x % two_pi
    if x > pi_d:
        x -= two_pi
    term = Decimal(1)
    acc = Decimal(1)
    x2 = x * x
    k = 0
    while True:
        k += 2
        term *= -x2 / Decimal((k - 1) * k)
        nxt = acc + term
        if nxt == acc:
            return acc
        acc = nxt

print("  Wada substitution x=sin t, trap on cos^2 (analytic):")
for N in (4, 8, 16, 32):
    val = trap_wada(N)
    print(f"    N={N:4d}  err={abs(val - pi4):.6e}")

# smooth Liu Hui control, float, 4^k, to confirm neon's 1e-13 regime still holds
def romberg(vals):
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4**k * T[i][k - 1] - T[i - 1][k - 1]) / (4**k - 1))
    return T

lh = [(n / 2.0) * math.sin(2.0 * math.pi / n) for n in (6, 12, 24, 48, 96)]
Tlh = romberg(lh)
print(f"  smooth Liu Hui final accelerated err={abs(Tlh[-1][-1] - math.pi):.3e}")
tr_f = []
for N in (4, 8, 16, 32, 64):
    h = 1.0 / N
    s = 0.5
    for k in range(1, N):
        x = k * h
        s += math.sqrt(max(0.0, 1 - x * x))
    tr_f.append(s * h)
Tf = romberg(tr_f)
print(f"  float 4^k singular final err={abs(Tf[-1][-1] - math.pi/4):.3e} (stall reproduced)")

print("\n" + "=" * 72)
print("B6  Descartes form is O(Q) signature (1,3); Hurwitz units cannot host the orbit")


def Qd(k):
    return sum(k) ** 2 - 2 * sum(x * x for x in k)


def reflect(k, i):
    kn = list(k)
    kn[i] = 2 * (sum(k) - k[i]) - k[i]
    return tuple(kn)

root = (-1, 2, 2, 3)
assert Qd(root) == 0
orbit = {root}
frontier = [root]
for _ in range(4):
    nxt = []
    for k in frontier:
        for i in range(4):
            kn = reflect(k, i)
            assert Qd(kn) == 0
            if kn not in orbit and max(abs(x) for x in kn) <= 200:
                orbit.add(kn)
                nxt.append(kn)
    frontier = nxt
print(f"  orbit size under neon's cutoff = {len(orbit)}  (Hurwitz unit group has order 24)")
print(f"  infinite? reflections generate more than 24 elements: {len(orbit) > 24}")

# characteristic polynomial of A = J-2I on Z^4: eigenvalues 2 once, -2 thrice
# signature (n+, n-) = (1, 3). Cl(1,3) !~ Cl(3,1). Spin(3,1) ~= SL(2,C) is the
# double cover of SO+(3,1) ~= SO+(1,3), but that isomorphism is not a map into
# the 24-element Hurwitz unit group.
# Explicit rational isometry to diag(1,-1,-1,-1):
# v+ = (1,1,1,1), Q(v+)=8 so u0 = v+/sqrt(8) not rational.
# Over Q the forms are equivalent, but not by an integer change of basis that
# lands in Hurwitz units. Record Q on the eigenbasis:
A_on = {
    "v+": (1, 1, 1, 1),
    "v1": (1, -1, 0, 0),
    "v2": (1, 1, -2, 0),
    "v3": (1, 1, 1, -3),
}
for name, v in A_on.items():
    print(f"  Q{name}{v} = {Qd(v)}")

k3 = (-1, 2, 2, 3, 3)
Qs = sum(k3) ** 2 - 3 * sum(x * x for x in k3)
print(f"  Soddy Q={Qs} (0 expected). Eigs of J5-3I: +2 once, -3 four times => signature (1,4), group O(1,4) not O(4,1) under the (p,q)=(n+,n-) convention.")

print("\n" + "=" * 72)
print("B7  Japanese theorem: float 2e-16 is ulp smoke; Carnot cancellation is the identity")


def signed_origin_dist(p, q):
    cross = p[0] * q[1] - p[1] * q[0]
    norm = math.hypot(q[0] - p[0], q[1] - p[1])
    return cross / norm


def inradius(p, q, r):
    a = math.hypot(q[0] - r[0], q[1] - r[1])
    b = math.hypot(r[0] - p[0], r[1] - p[1])
    c = math.hypot(p[0] - q[0], p[1] - q[1])
    s = 0.5 * (a + b + c)
    area = 0.5 * abs((q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]))
    return area / s


def carnot_r(p, q, r, R=1.0):
    # orient triangle ccw
    area2 = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    if area2 < 0:
        q, r = r, q
    return signed_origin_dist(p, q) + signed_origin_dist(q, r) + signed_origin_dist(r, p) - R

# equilateral
eq = [(math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3)) for k in range(3)]
print(f"  equilateral inradius={inradius(*eq):.6f} carnot={carnot_r(*eq):.6f}")
# off-center triangle on the unit circle
off = [(1.0, 0.0), (0.0, 1.0), (-0.6, math.sqrt(1 - 0.36))]
print(f"  off-center inradius={inradius(*off):.8f} carnot={carnot_r(*off):.8f} diff={inradius(*off)-carnot_r(*off):.3e}")

angles = [0.0, 0.7, 1.9, 3.4, 5.1]
pts = [(math.cos(t), math.sin(t)) for t in angles]
tris = [
    [(0, 1, 2), (0, 2, 3), (0, 3, 4)],
    [(1, 2, 3), (1, 3, 4), (1, 4, 0)],
    [(2, 3, 4), (2, 4, 0), (2, 0, 1)],
    [(3, 4, 0), (3, 0, 1), (3, 1, 2)],
    [(4, 0, 1), (4, 1, 2), (4, 2, 3)],
]
sums = [sum(inradius(pts[i], pts[j], pts[k]) for i, j, k in T) for T in tris]
print(f"  neon pentagon spread={max(sums)-min(sums):.3e}")
# break cyclicity
pts_b = pts[:]
pts_b[2] = (pts[2][0] * 1.000001, pts[2][1] * 1.000001)
sums_b = [sum(inradius(pts_b[i], pts_b[j], pts_b[k]) for i, j, k in T) for T in tris]
print(f"  radial nudge 1e-6 spread={max(sums_b)-min(sums_b):.3e} (invariance dies off the circle)")
# boundary-only prediction
def boundary_sum(pts):
    n = len(pts)
    acc = 0.0
    for i in range(n):
        p, q = pts[i], pts[(i + 1) % n]
        # orient polygon ccw; our angles are increasing so edges i->i+1 are ccw
        acc += signed_origin_dist(p, q)
    return acc - (n - 2) * 1.0
print(f"  Carnot boundary prediction={boundary_sum(pts):.12f} triangulation mean={sum(sums)/len(sums):.12f}")
print(f"  |prediction - mean|={abs(boundary_sum(pts) - sum(sums)/len(sums)):.3e}")

print("\n" + "=" * 72)
print("B8  Somos-4 integrality is real and is not the inradius coboundary")
a = [1, 1, 1, 1]
for n in range(4, 16):
    num = a[n - 1] * a[n - 3] + a[n - 2] * a[n - 2]
    assert num % a[n - 4] == 0
    a.append(num // a[n - 4])
print(f"  Somos-4 a0..a15 integers: {a}")
# different invariant: a diagonal flip changes chord lengths (Ptolemy) while
# the Carnot sum of inradii stays fixed. They are two functionals on one move.
print("  Ptolemy exchange moves chord lengths; Carnot sum does not move. Same flip, two invariants.")
# non-unit initial data can exit Z
b = [Fraction(1), Fraction(1), Fraction(1), Fraction(2)]
left_Z = False
for n in range(4, 10):
    nxt = (b[n - 1] * b[n - 3] + b[n - 2] ** 2) / b[n - 4]
    b.append(nxt)
    if nxt.denominator != 1:
        left_Z = True
        break
print(f"  Somos-4 from (1,1,1,2) stays in Z through the terms computed? left_Z={left_Z} seq={[str(x) for x in b]}")
