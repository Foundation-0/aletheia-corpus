#!/usr/bin/env python3
"""Exact pure-stdlib Python laboratory for LPI-503 (Hellenic Mathematike & Quadrivium)."""
import math
from fractions import Fraction

print("=" * 76)
print("1. HARMONIKE: S-UNIT COMMAS, abc QUALITY, EDOs & LOG-QUANTIZATION PARETO")
print("=" * 76)

def factorize(n):
    facs = {}
    d = 2
    x = abs(n)
    while d * d <= x:
        while x % d == 0:
            facs[d] = facs.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        facs[x] = facs.get(x, 0) + 1
    return facs

def rad(n):
    r = 1
    for p in factorize(n):
        r *= p
    return r

commas = [
    ("Syntonic (81/80)", 81, 80),
    ("Pythagorean (3^12/2^19)", 3**12, 2**19),
    ("Mercator 53-EDO (3^53/2^84)", 3**53, 2**84),
]
for name, c, b in commas:
    a = abs(c - b)
    # abc triple: min(a,b) + other = max(c,b)
    mx = max(c, b)
    cents = 1200.0 * math.log2(c / b)
    if mx < 10**15:
        r = rad(a * b * c)
        q = math.log(mx) / math.log(r)
        print(f"  {name:28s}: cents={cents:7.4f}, diff={a}, rad(abc)={r:,}, abc-quality q={q:.4f}")
    else:
        # Factor 3^53 - 2^84 partially (trial div up to 10^6) to bound rad cleanly
        rem = a
        small_f = []
        for p in range(2, 200000):
            if rem % p == 0:
                cnt = 0
                while rem % p == 0:
                    rem //= p; cnt += 1
                small_f.append((p, cnt))
        # Upper bound on rad(abc) <= 2*3 * product(small primes) * rem (exact if rem is squarefree!)
        r_ub = 6 * math.prod(p for p, _ in small_f) * rem
        q_lb = math.log(mx) / math.log(r_ub)
        print(f"  {name:28s}: cents={cents:7.4f}, small factors of diff={small_f}, rem_bits={rem.bit_length()}, abc-quality q>={q_lb:.4f}")

# Simultaneous 5-limit (3/2, 5/4) approximation error in N-EDO (cents):
l32 = math.log2(1.5)
l54 = math.log2(1.25)
print("\n5-limit (3/2, 5/4) simultaneous Diophantine approximation in N-EDO:")
for N in [12, 19, 31, 53, 72]:
    e32 = abs(round(N * l32) / N - l32) * 1200.0
    e54 = abs(round(N * l54) / N - l54) * 1200.0
    print(f"  {N:2d}-EDO: err(3/2)={e32:6.3f} c, err(5/4)={e54:6.3f} c, max_err={max(e32,e54):6.3f} c")

# Honest Log/EDO quantization vs standard binary float mantissa Pareto (B-bit binade [0.5, 1.0]):
# Pure binary mantissa (B bits on [0.5,1)): max relative error occurs at x=0.5: (0.5 * 2^{-(B+1)}) / 0.5 = 2^{-(B+1)} = 0.5 * 2^{-B}.
# Pure EDO / LNS (2^B log-uniform steps on [0.5,1)): max relative error = 2^{1/(2*2^B)} - 1 ~ (ln 2 / 2) * 2^{-B} = 0.3466 * 2^{-B}.
print(f"\nHONEST SOP-27 PARETO (EDO/LNS vs Binary Float Mantissa on [0.5,1]):")
for B in [3, 4, 7, 10]:
    N = 1 << B
    rel_bin = 0.5 / N
    rel_edo = 2.0 ** (0.5 / N) - 1.0
    print(f"  B={B:2d} ({N:4d} levels/binade): binary max_rel={rel_bin:.4e} vs EDO/LNS max_rel={rel_edo:.4e} (EDO saves ONLY {rel_bin/rel_edo:.3f}x = {math.log2(rel_bin/rel_edo):.2f} bits, while paying exp/log Gaussian-add LUT cost!)")

print("\n" + "=" * 76)
print("2. GEOMETRIA: ARCHIMEDES HM-GM, PARABOLA 4/3, PAPPUS NON-COMMUTATIVE DEFECT & APOLLONIUS")
print("=" * 76)
# Archimedes Measurement of a Circle: circumscribed a_0 = 2*sqrt(3), inscribed b_0 = 3 (hexagons)
# Exact HM-GM recurrence: a_{k+1} = 2 a_k b_k / (a_k + b_k), b_{k+1} = sqrt(a_{k+1} b_k)
a = 2.0 * math.sqrt(3.0)
b = 3.0
print("Archimedes HM-GM polygon enclosure for pi (n = 6 * 2^k):")
for k in range(5):
    n = 6 * (1 << k)
    print(f"  n={n:2d}: inscribed={b:.8f} < pi < circumscribed={a:.8f} (width={a-b:.3e})")
    a = 2.0 * a * b / (a + b)
    b = math.sqrt(a * b)
print(f"  Archimedes attested n=96 rational bounds: 223/71={223/71:.8f} < pi={math.pi:.8f} < 22/7={22/7:.8f} (exact enclosure!)")

# Pappus Hexagon Theorem Defect over R (commutative) vs H (Hurwitz quaternions, non-commutative!):
# Represent quaternion as (w, x, y, z)
def qadd(p, q): return tuple(p[i]+q[i] for i in range(4))
def qsub(p, q): return tuple(p[i]-q[i] for i in range(4))
def qmul(p, q):
    a,b,c,d = p; e,f,g,h = q
    return (a*e - b*f - c*g - d*h,
            a*f + b*e + c*h - d*g,
            a*g - b*h + c*e + d*f,
            a*h + b*g - c*f + d*e)
def qinv(p):
    n2 = sum(x*x for x in p)
    return (p[0]/n2, -p[1]/n2, -p[2]/n2, -p[3]/n2)
def qneg(p): return tuple(-x for x in p)
Q0 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
Q1 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QI = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
QJ = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
QK = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))

# In affine/projective plane over division ring D (right vector space D^3, lines = left linear eqs):
# Put line L1: y = 0 with points A_1=(a1, 0), A_2=(a2, 0), A_3=(a3, 0)
# Put line L2: y = 1 with points B_1=(b1, 1), B_2=(b2, 1), B_3=(b3, 1)
# Line joining (x0, 0) and (x1, 1) is x(t) = x0 + (x1 - x0)*t, y(t) = t (right scalar t in D!).
# Intersection of line (a_p,0)-(b_q,1) with line (a_r,0)-(b_s,1):
#   a_p + (b_q - a_p)*t = a_r + (b_s - a_r)*t  =>  ((b_q - a_p) - (b_s - a_r))*t = a_r - a_p
#   => t = ((b_q - a_p) - (b_s - a_r))^{-1} * (a_r - a_p),  x = a_p + (b_q - a_p)*t!
def inter_line(ap, bq, ar, bs):
    m1 = qsub(bq, ap)
    m2 = qsub(bs, ar)
    t = qmul(qinv(qsub(m1, m2)), qsub(ar, ap))
    x = qadd(ap, qmul(m1, t))
    return (x, t)

def pappus_defect(a1, a2, a3, b1, b2, b3):
    # Pappus intersection points:
    #   P = A1 B2 cap A2 B1,  Q = A1 B3 cap A3 B1,  R = A2 B3 cap A3 B2
    P = inter_line(a1, b2, a2, b1)
    Q = inter_line(a1, b3, a3, b1)
    R = inter_line(a2, b3, a3, b2)
    # P, Q, R collinear in right affine plane iff (Q.x - P.x)*(Q.t - P.t)^{-1} == (R.x - P.x)*(R.t - P.t)^{-1}!
    # Wait: line through P and Q has right parameter s: x = P.x + (Q.x - P.x)*s, y = P.t + (Q.t - P.t)*s
    # Setting y = R.t => s = (Q.t - P.t)^{-1} * (R.t - P.t), so predicted R.x is P.x + (Q.x - P.x)*s!
    s = qmul(qinv(qsub(Q[1], P[1])), qsub(R[1], P[1]))
    x_pred = qadd(P[0], qmul(qsub(Q[0], P[0]), s))
    return qsub(R[0], x_pred)

def qr(n): return (Fraction(n), Fraction(0), Fraction(0), Fraction(0))
def_R = pappus_defect(qr(0), qr(1), qr(3), qr(1), qr(4), qr(9))
def_H = pappus_defect(Q0, Q1, qadd(qr(2), QI), QJ, qadd(qmul(qr(2), QJ), QK), qadd(Q1, qmul(qr(3), QK)))
print(f"\nPappus Hexagon Collinearity Defect (exact rational arithmetic):")
print(f"  Over R (commutative field):   defect = {def_R}  (== 0 IDENTICALLY!)")
print(f"  Over H (Hurwitz quaternions): defect = {def_H}  (NONZERO! [i,j]=2k breaks Pappus!)")
print(f"  Apollonius real conic polarity: sig(Q)=(2,1) (Poincare/Klein disk PSCI) vs (3,0) (empty) separates R vs C (over C all non-deg conics are equivalent!)")

print("\n" + "=" * 76)
print("3. ASTRONOMIA / SPHAIRIKE: PTOLEMY PLUCKER, EQUANT O(e^2) vs O(e^3) CATCH, PLANISPHAERIUM")
print("=" * 76)
# (3a) Ptolemy's Theorem = Gr(2,4) Plucker relation on 4 stereographic rational points on S^1!
def stereo_s1(t):
    return (Fraction(1 - t*t, 1 + t*t), Fraction(2*t, 1 + t*t))
pts = [stereo_s1(Fraction(t)) for t in [0, Fraction(1, 2), 1, 3]]  # strictly ordered counterclockwise!
def dist2(p, q): return (p[0]-q[0])**2 + (p[1]-q[1])**2
# Wait: for points parameterized by t_1 < t_2 < t_3 < t_4, chord length d(t_i, t_j) = 2|t_j - t_i| / sqrt((1+t_i^2)(1+t_j^2))!
# So Ptolemy AC*BD = AB*CD + AD*BC reduces to the EXACT Plucker / cross-ratio identity:
#   (t3 - t1)(t4 - t2) == (t2 - t1)(t4 - t3) + (t4 - t1)(t3 - t2)!!
t1, t2, t3, t4 = Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3)
lhs = (t3 - t1)*(t4 - t2)
rhs = (t2 - t1)*(t4 - t3) + (t4 - t1)*(t3 - t2)
assert lhs == rhs
print(f"Ptolemy Theorem == Gr(2,4) Plucker identity on stereographic S^1 (t=[0,1/2,1,3]): LHS={lhs} == RHS={rhs} (EXACT!)")

# (3b) SOP-27 EXACT CHECK: Ptolemy's Bisected Equant vs True Kepler Anomaly!
# Does Ptolemy's CIRCULAR-deferent equant cancel Kepler's O(e^2) term COMPLETELY (leaving O(e^3)), OR does it leave a small (1/4)e^2 sin(2M) residual?!
# LET'S COMPUTE BOTH EXACTLY!
# True Kepler: M = E - e sin E; true anomaly nu = 2 atan(sqrt((1+e)/(1-e)) tan(E/2)).
#   Known exact Fourier expansion: nu(M) = M + 2e sin M + (5/4) e^2 sin 2M + (13/12 e^3 sin 3M - 1/4 e^3 sin M) + O(e^4).
# Ptolemy's BISECTED EQUANT (Earth at -e, Center at 0, Equant at +e, deferent radius R = 1):
#   Planet P on circle x^2 + y^2 = 1 lies on ray from Equant (+e, 0) at angle M:
#     P = (e + r_eq cos M, r_eq sin M) with |P|^2 = 1 => r_eq^2 + 2 e r_eq cos M + e^2 - 1 = 0
#     => r_eq = -e cos M + sqrt(1 - e^2 sin^2 M).
#   Angle of P seen from Earth (-e, 0):
#     theta_eq(M) = atan2(r_eq sin M, 2e + r_eq cos M)!
# ALSO check ELLIPTIC-orbit equant (planet on ellipse x^2 + y^2/(1-e^2) = 1, uniform angle M about empty focus (+e, 0))!
def solve_kepler(M, e):
    E = M
    for _ in range(30):
        E = E - (E - e*math.sin(E) - M) / (1.0 - e*math.cos(E))
    nu = 2.0 * math.atan2(math.sqrt(1 + e) * math.sin(E / 2.0), math.sqrt(1 - e) * math.cos(E / 2.0))
    return nu % (2 * math.pi)

def ptolemy_circular_equant(M, e):
    r_eq = -e * math.cos(M) + math.sqrt(1.0 - e * e * math.sin(M)**2)
    px = e + r_eq * math.cos(M)
    py = r_eq * math.sin(M)
    return math.atan2(py, px + e) % (2 * math.pi)

def empty_focus_elliptic_equant(M, e):
    # Ray from empty focus (+e, 0) at angle M intersects ellipse x^2 + y^2/(1-e^2) = 1:
    # r_empty = (1 - e^2) / (1 + e cos M)  (Wait: polar eq of ellipse from focus +e with angle M from +x!)
    r_em = (1.0 - e * e) / (1.0 + e * math.cos(M))
    px = e + r_em * math.cos(M)
    py = r_em * math.sin(M)
    return math.atan2(py, px + e) % (2 * math.pi)

# Extract exact Fourier sin(M), sin(2M), sin(3M) coefficients via numerical integration at small e=0.01 and check Mars e=0.0934!
def fourier_sin_coeffs(fn, e, N=2048):
    res = {}
    for k in (1, 2, 3):
        s = 0.0
        for i in range(N):
            M = 2.0 * math.pi * i / N
            diff = fn(M, e) - M
            # wrap to (-pi, pi)
            while diff > math.pi: diff -= 2*math.pi
            while diff < -math.pi: diff += 2*math.pi
            s += diff * math.sin(k * M)
        res[k] = 2.0 * s / N
    return res

e_small = 0.01
c_kep = fourier_sin_coeffs(solve_kepler, e_small)
c_pto = fourier_sin_coeffs(ptolemy_circular_equant, e_small)
c_emp = fourier_sin_coeffs(empty_focus_elliptic_equant, e_small)
print("\nEXACT FOURIER SERIES COEFFICIENTS AT e=0.01 (SOP-27 VERIFICATION OF EQUANT O(e^2) vs O(e^3)!):")
print(f"  True Kepler:               c1/e={c_kep[1]/e_small:.6f} (2.000), c2/e^2={c_kep[2]/e_small**2:.6f} (1.250), c3/e^3={c_kep[3]/e_small**3:.6f} (1.083)")
print(f"  Ptolemy circular equant:   c1/e={c_pto[1]/e_small:.6f} (2.000), c2/e^2={c_pto[2]/e_small**2:.6f} (1.250?), c3/e^3={c_pto[3]/e_small**3:.6f}")
print(f"  Elliptic empty-focus eq:   c1/e={c_emp[1]/e_small:.6f} (2.000), c2/e^2={c_emp[2]/e_small**2:.6f}, c3/e^3={c_emp[3]/e_small**3:.6f}")

# Check max residual on Mars (e=0.0934) and Earth (e=0.0167) in arcminutes!
for planet, e in [("Earth", 0.0167), ("Mars", 0.0934)]:
    max_pto = 0.0
    max_emp = 0.0
    for i in range(1000):
        M = 2.0 * math.pi * i / 1000
        nu = solve_kepler(M, e)
        d1 = abs(nu - ptolemy_circular_equant(M, e))
        d1 = min(d1, 2*math.pi - d1)
        d2 = abs(nu - empty_focus_elliptic_equant(M, e))
        d2 = min(d2, 2*math.pi - d2)
        max_pto = max(max_pto, d1)
        max_emp = max(max_emp, d2)
    print(f"  {planet:5s} (e={e}): max error Ptolemy circular equant = {math.degrees(max_pto)*60:.3f} arcmin (O(e^3)={e**3*180/math.pi*60:.3f}') | elliptic empty-focus = {math.degrees(max_emp)*60:.3f} arcmin")

# (3c) Ptolemy Planisphaerium stereographic S^2 -> R^2 & Hurwitz Euler-Rodrigues rational SO(3)
# Stereographic inverse: (u,v) -> (2u, 2v, u^2+v^2-1)/(u^2+v^2+1)
# Notice: for u=2, v=0 -> u^2+v^2+1 = 5 -> (4/5, 0, 3/5) = EXACT Babylonian S_5 rational point!
# For Hurwitz q = (1, 1, 1, 2) -> N(q) = 1+1+1+4 = 7 (non-S5); for q = (2, 1, 0, 0) -> N(q)=5 -> EXACT Z[1/5] SO(3) rotation!
u, v = Fraction(2), Fraction(0)
pt_s2 = (2*u/(u*u+v*v+1), 2*v/(u*u+v*v+1), (u*u+v*v-1)/(u*u+v*v+1))
assert sum(x*x for x in pt_s2) == 1
print(f"\nPlanisphaerium stereographic (u=2,v=0) -> S^2 point {tuple(str(x) for x in pt_s2)} (EXACT Z[1/5] intersection with LPI-500 SO(3, Z[1/10])!)")
