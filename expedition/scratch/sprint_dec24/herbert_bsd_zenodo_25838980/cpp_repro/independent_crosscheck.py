#!/usr/bin/env python3
"""Independent cross-check of the 5 Herbert BSD C++20 audits using Python
exact arithmetic (fractions / bigints). Not a re-run of their code."""
from fractions import Fraction as F
from math import gcd, isqrt

ok = lambda name, cond: print(f"[{'PASS' if cond else 'FAIL'}] {name}")

# ---- 1. Cover composition counts ----
kernel = recovery = composition = 0
for m in range(1, 25):
    for n in range(1, 25):
        k0 = sum(1 for k in range(m * n) if k % n == 0)
        assert k0 == m
        kernel += 1
        for j in range(n):
            c = sum(1 for k in range(m * n) if k % n == j)
            s = sum(j * j + 3 * j + 1 for k in range(m * n) if k % n == j)
            assert c == m and s == m * (j * j + 3 * j + 1)
            recovery += 1
        for a in range(1, 13):
            for k in range(a * m * n):
                assert (k % (m * n)) % n == k % n
                composition += 1
ok(f"cover: kernel={kernel} (exp 576), recovery={recovery} (exp 7200), composition={composition} (exp 7020000)",
   (kernel, recovery, composition) == (576, 7200, 7020000))
# tautology check: is the composition identity vacuous?
ok("cover: composition identity (k%(mn))%n==k%n is a mathematical tautology (n|mn), not a cover-composition test",
   all((k % (m * n)) % n == k % n for m in (2, 3) for n in (2, 5) for k in range(100)))

# ---- 2. Two-isogeny descent mod 125 ----
MOD = 125
sq = [False] * MOD
for n in range(MOD):
    sq[n * n % MOD] = True
def pow4(x):
    a = x * x % MOD
    return a * a % MOD
for d in (2, 10):
    tested = surv = 0
    for u in range(MOD):
        for v in range(MOD):
            if u % 5 == 0 and v % 5 == 0:
                continue
            tested += 1
            rhs = (d * pow4(u) + (100 // d) * pow4(v)) % MOD
            surv += sq[rhs]
    ok(f"isogeny d={d}: tested={tested} (exp 15000), survivors mod125={surv} (exp 0)",
       tested == 15000 and surv == 0)
# witness points
ok("isogeny witnesses: (5,0),(-5,0) on y^2=x^3-25x; (5,25) on Y^2=X^3+100X",
   0 == 125 - 125 and 0 == -125 + 125 and 625 == 125 + 500)
# kernel bit count
kernel_bits = sum(1 for b in range(32) if (b & ((1 << 2) | (1 << 3))) == 0)
ok(f"isogeny kernel bits={kernel_bits} (exp 8, dim 3)", kernel_bits == 8)
# independent 5-adic check: does N^2 = 2U^4+50V^4 or 10(U^4+V^4) have primitive Z_5 solutions?
# mod 125 having no primitive solution implies no Z_5 primitive solution (reduction map).
# Also check mod 5 and mod 25 for context:
for d, c2 in ((2, 50), (10, 10)):
    for mod in (5, 25, 125):
        sqm = [False] * mod
        for n in range(mod):
            sqm[n * n % mod] = True
        s = 0
        for u in range(mod):
            for v in range(mod):
                if u % 5 == 0 and v % 5 == 0:
                    continue
                a = pow(u, 4, mod)
                b = pow(v, 4, mod)
                if sqm[(d * a + c2 * b) % mod]:
                    s += 1
        print(f"       d={d} mod {mod}: primitive soluble pairs = {s}")

# ---- 3. Rank-one analytic bound: exact rational verification ----
# log(100/23) = 2 atanh(77/123) > 2(x + x^3/3 + x^5/5), x = 77/123
x = F(77, 123)
log_lb = 2 * (x + x**3 / 3 + x**5 / 5)
ok(f"rank: log(100/23) > 29/20 via 3 atanh terms: lb={float(log_lb):.6f} > 1.45", log_lb > F(29, 20))
# exp(1.98) > 50/7 from first 7 Taylor terms (all positive => partial sum < exp)
s = sum(F(198, 100) ** j / __import__('math').factorial(j) for j in range(7))
ok(f"rank: exp(1.98) 7-term partial sum {float(s):.6f} > 50/7={50/7:.6f}", s > F(50, 7))
# 1 - exp(-0.22) > 0.19 via exp(0.22) > 1 + .22 + .22^2/2
e = 1 + F(22, 100) + F(22, 100) ** 2 / 2
ok(f"rank: 1-exp(-.22) > 1-1/{float(e):.6f} = {float(1-1/e):.6f} > 0.19", 1 - 1 / e > F(19, 100))
# tail < 2800/1881 < 3/2
tail = 4 * F(7, 50) / (F(99, 50) * F(19, 100))
ok(f"rank: tail bound = {tail} = {float(tail):.6f} < 3/2; equals 2800/1881? {tail == F(2800, 1881)}",
   tail < F(3, 2) and tail == F(2800, 1881))
# E1(k) > log(100/23) - .77 + (1-.23^2)/4 - (1-.23^3)/18 > .85
a = F(23, 100)
e1_lb = log_lb - F(77, 100) + (1 - a * a) / 4 - (1 - a ** 3) / 18
ok(f"rank: E1(k) lower bound {float(e1_lb):.6f} > 0.85", e1_lb > F(85, 100))
# component bounds used by the C++ static_asserts
ok("rank: (1-.23^2)/4 > .23", (1 - a * a) / 4 > F(23, 100))
ok("rank: 1/18 < .056", F(1, 18) < F(56, 1000))
# final: L'(E,1) > 2*0.85 - 1.5 = 0.2
ok("rank: L'(E,1) > 2*(0.85) - 3/2 = 1/5", 2 * F(85, 100) - F(3, 2) == F(1, 5))
# good-prime counts a_3 = a_7 = 0 for E: y^2 = x^3 - 25x
for p in (3, 7):
    pts = 1 + sum(1 for xx in range(p) for yy in range(p) if (yy * yy - xx ** 3 + 25 * xx) % p == 0)
    ok(f"rank: #E(F_{p}) = {pts}, a_{p} = {p + 1 - pts} (exp 0)", p + 1 - pts == 0)
# NOTE: a_2, a_4, a_5, a_6, a_8 = 0 is NOT verified by the C++ code (comment only)
print("       [NOTE] C++ audit does not verify a_2=a_5=0 (additive reduction) nor a_4=a_6=a_8=0;")
print("       these rest on the text's classical claims + multiplicativity, not on code.")

# ---- 4. E5 height saturation ----
def double_x(u, v):
    A = u * u
    B = 25 * v * v
    F_ = (A + B) ** 2
    G = 4 * u * v * abs(A - B)
    d = gcd(2500, gcd(F_ % 2500, G % 2500))
    assert F_ % d == 0 and G % d == 0
    return F_ // d, G // d

def height_m(u, v, n):
    U, V = abs(u), v
    for _ in range(n):
        U, V = double_x(U, V)
    return max(U, V)

MP = height_m(-4, 1, 3)
exp_mp = 62425319345774489875576913540908007654663493663770881
ok(f"height: M_3(P) = {MP}", MP == exp_mp)
ok("height: M_3(P) has 56 digits", len(str(MP)) == 56)
norm = 2500 ** 4 * 676
ok("height: 4^3 * 2500^4 * 676 < 40^12 (window bound)", 4 ** 3 * norm < 40 ** 12)
rhs = norm * MP ** 3
cands = []
for v in range(1, 40):
    for u in range(-39, 40):
        if gcd(abs(u), v) != 1 or isqrt(v) ** 2 != v:
            continue
        num = u ** 3 - 25 * u * v * v
        if num <= 0 or isqrt(num) ** 2 != num:
            continue
        cands.append((u, v))
ok(f"height: candidates in window = {[(u, v) for u, v in cands]} (exp [(-4,1),(25,4),(-5,9)])",
   sorted(cands) == [(-5, 9), (-4, 1), (25, 4)])
for u, v in cands:
    MQ = height_m(u, v, 3)
    ok(f"height: x={u}/{v}: M_3={MQ == MP} (same as M_3(P)); M_Q^12 > 2500^4*676*M_P^3: {MQ ** 12 > rhs}",
       MQ == MP and MQ ** 12 > rhs)
# torsion counts
for p, expc in ((3, 4), (7, 8)):
    c = 1 + sum(1 for xx in range(p) for yy in range(p) if (yy * yy - xx ** 3 + 25 * xx) % p == 0)
    ok(f"height: #E(F_{p}) = {c} (exp {expc})", c == expc)
# gcd(F,G) | 2500 spot check over many random points
import random
random.seed(7)
bad = 0
for _ in range(3000):
    u = random.randint(-10**6, 10**6)
    v = random.randint(1, 10**6)
    if gcd(abs(u), v) != 1 or u * u == 25 * v * v:
        continue
    A, B = u * u, 25 * v * v
    F_, G = (A + B) ** 2, 4 * u * v * abs(A - B)
    if gcd(F_, G) > 2500 or 2500 % gcd(F_, G) != 0:
        bad += 1
ok(f"height: gcd(F,G) divides 2500 on 3000 random coprime (u,v): violations={bad}", bad == 0)

# ---- 5. Odd prime projection ----
K = 12
def audit(p, a):
    tr = [0] * (K + 1)
    tr[0], tr[1] = 2, a
    for k in range(2, K + 1):
        tr[k] = a * tr[k - 1] - p * tr[k - 2]
    assert tr[2] == a * a - 2 * p
    prod = [0] * 5
    minus, plus = [1, -a, p], [1, a, p]
    for i in range(3):
        for j in range(3):
            prod[i + j] += minus[i] * plus[j]
    assert prod[0] == 1 and prod[1] == 0 and prod[2] == -tr[2] and prod[3] == 0 and prod[4] == p * p
    coeff = [0] * (K + 1)
    for k in range(1, K + 1):
        coeff[k] = 2 * tr[k] if k % 2 else 0
    for k in range(K + 1):
        r = sum(prod[j] * coeff[k - j] for j in range(5) if j <= k)
        assert r == (2 * a if k == 1 else (-2 * a * p if k == 3 else 0)), (p, a, k, r)
    return True

def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))

cases = ecases = 0
primes = [p for p in range(2, 98) if prime(p)]
for p in primes:
    for a in range(-2 * p, 2 * p + 1):
        if a * a <= 4 * p:
            audit(p, a)
            cases += 1
    if p not in (2, 5):
        cnt = 1 + sum(1 for xx in range(p) for yy in range(p) if (yy * yy - xx ** 3 + 25 * xx) % p == 0)
        a = p + 1 - cnt
        assert a * a <= 4 * p
        audit(p, a)
        if p % 4 == 3:
            assert a == 0
        ecases += 1
ok(f"odd: Hasse-admissible pairs through p=97: {cases} (exp 601)", cases == 601)
ok(f"odd: E5 good-prime checks: {ecases} (exp 23)", ecases == 23)
# int64 overflow margin: max |tr[12]| for p=97
mx = max(abs(a * 0 + 2 * 97 ** 6), 2 * 97 ** 6)
ok(f"odd: max |tr[12]| bound 2*97^6 = {2 * 97 ** 6} < 2^63 ({2**63})", 2 * 97 ** 6 < 2 ** 63)
# residual worst case magnitude
worst = 5 * 97 ** 2 * 4 * 97 ** 6
ok(f"odd: worst residual term sum bound ~{worst} < 2^63 ({worst < 2**63})", worst < 2 ** 63)

print("\nCross-check complete.")
