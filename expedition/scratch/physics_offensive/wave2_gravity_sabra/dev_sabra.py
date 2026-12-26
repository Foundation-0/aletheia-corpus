#!/usr/bin/env python3
"""Dev cross-checks for the Sabra 2-adic valuation study. Exact Q only."""
from fractions import Fraction as Q
from itertools import product

def v2(x):
    if x == 0:
        return None  # +infinity
    x = Q(x)
    e = 0
    n, d = x.numerator, x.denominator
    while n % 2 == 0:
        n //= 2
        e += 1
    while d % 2 == 0:
        d //= 2
        e -= 1
    return e

def vp(x, p):
    if x == 0:
        return None
    x = Q(x)
    e = 0
    n, d = x.numerator, x.denominator
    while n % p == 0:
        n //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e

def s2(n):
    return bin(n).count("1")

def sigma(eps, delta, n, lam=Q(2), k0=Q(1)):
    return (eps - delta * Q(-1, 2) ** n) / (3 * k0 * lam ** n)

def odd_part(x):
    x = Q(x)
    e = v2(x)
    return x / Q(2) ** e

# ---- Theorem 1+2: full valuation law on a grid ----
checks = 0
fails = []
eps_list = [Q(1), Q(3), Q(1, 4), Q(-2, 3), Q(5, 8)]
delta_list = [Q(1), Q(2), Q(3, 2), Q(-1, 8), Q(9, 16), Q(1, 3)]
for eps, delta in product(eps_list, delta_list):
    a, b = v2(eps), v2(delta)
    rho = eps / delta
    c = v2(rho)
    s = odd_part(rho)
    nstar = -c
    for n in range(0, 14):
        S = sigma(eps, delta, n)
        got = v2(S)
        if a + n != b:
            want = min(a + n, b) - 2 * n
        else:
            j = v2(s - (-1) ** n)
            want = None if j is None else b - 2 * n + j
        checks += 1
        if got != want:
            fails.append((eps, delta, n, got, want))
print("valuation law checks:", checks, "fails:", len(fails), fails[:5])

# ---- zero-flux characterization: eps/delta = (-1/2)^n ----
for n in range(0, 8):
    eps = Q(-1, 2) ** n
    S = sigma(eps, Q(1), n)
    if S != 0:
        print("ZERO-FLUX FAIL", n, S)
print("zero-flux witnesses n=0..7: all Sigma_n == 0 OK")

# ---- jump magnitude construction: s = (-1)^n* + 2^j * odd ----
for nstar in (0, 1, 2, 3):
    for j in (1, 2, 5):
        s = Q((-1) ** nstar) + Q(2 ** j) * 3
        rho = s / Q(2) ** nstar
        eps, delta = rho, Q(1)
        S = sigma(eps, delta, nstar)
        got = v2(S)
        want = 0 - 2 * nstar + j
        if got != want:
            print("JUMP FAIL", nstar, j, got, want)
print("constructed jump magnitudes j=1,2,5 at n*=0..3 OK")

# ---- eps=delta baseline: v2 = v2(delta) - 2n (n>=1), Sigma_0 = 0 ----
for delta in (Q(1), Q(3, 2), Q(1, 8)):
    for n in range(1, 12):
        S = sigma(delta, delta, n)
        if v2(S) != v2(delta) - 2 * n:
            print("BASELINE FAIL", delta, n)
    if sigma(delta, delta, 0) != 0:
        print("SIGMA0 FAIL", delta)
print("eps=delta baseline OK")

# ---- Legendre v2(d!) = d - s2(d), Kummer v2(C(m,j)) = s2(j)+s2(m-j)-s2(m) ----
from math import comb, factorial
leg_ok = all(v2(factorial(d)) == d - s2(d) for d in range(0, 129))
kum_ok = all(v2(comb(m, j)) == s2(j) + s2(m - j) - s2(m)
             for m in range(0, 25) for j in range(0, m + 1))
print("Legendre d<=128:", leg_ok, " Kummer m<=24:", kum_ok)

# ---- moment valuation law: v2(N_n^m) = min_j [v2(C(m,j)) + j a + (m-j) b + n j] (generic n) ----
mom_checks = 0
mom_fails = []
for eps, delta in product([Q(1), Q(3), Q(1, 4)], [Q(2), Q(1, 8), Q(9, 16)]):
    a, b = v2(eps), v2(delta)
    for m in range(1, 7):
        for n in range(0, 10):
            N = eps * Q(2) ** n - delta * (-1) ** n
            got = v2(N ** m)
            terms = [(v2(comb(m, j)) + j * a + (m - j) * b + n * j, j) for j in range(m + 1)]
            mn = min(t[0] for t in terms)
            # unique minimum => exact; ties need unit-sum check
            winners = [j for t, j in terms if t == mn]
            if len(winners) == 1:
                mom_checks += 1
                if got != mn:
                    mom_fails.append((eps, delta, m, n, got, mn))
            else:
                unit_sum = sum(Q(comb(m, j)) * odd_part(eps) ** j * (-odd_part(delta)) ** (m - j)
                               * (-1) ** (n * (m - j)) for j in winners)
                # each winner term = 2^mn * unit_j; sum units
                want = mn + (v2(unit_sum) if unit_sum != 0 else 0)
                mom_checks += 1
                if got != want:
                    mom_fails.append((eps, delta, m, n, got, want, "tie"))
print("moment checks:", mom_checks, "fails:", len(mom_fails), mom_fails[:5])

# ---- partial sums closed form ----
ps_ok = True
for eps, delta in product([Q(1), Q(2, 3)], [Q(1), Q(5, 4)]):
    for N in range(0, 12):
        direct = sum((sigma(eps, delta, n) for n in range(N + 1)), Q(0))
        closed = (eps / 3) * (2 - Q(2) ** (-N)) - (4 * delta / 15) * (1 - Q(-1, 4) ** (N + 1))
        if direct != closed:
            ps_ok = False
            print("PARTIAL SUM FAIL", eps, delta, N, direct, closed)
print("partial-sum closed form:", ps_ok)

# ---- integer backbone: sum (-1)^n 2^(N-n) = (2^(N+1)+(-1)^N)/3, odd ----
bb_ok = True
for N in range(0, 40):
    lhs = sum((-1) ** n * 2 ** (N - n) for n in range(N + 1))
    rhs = (2 ** (N + 1) + (-1) ** N) // 3
    if lhs != rhs or rhs % 2 == 0 or (2 ** (N + 1) + (-1) ** N) % 3 != 0:
        bb_ok = False
print("integer backbone odd + div3:", bb_ok)

# ---- prime-selection switch: lam=3, eps=delta=1 ----
# v2(Sigma_n) = -n (slope -1, not -2); v3(Sigma_n) = v3(n) - n (LTE)
sw_ok = True
for n in range(1, 60):
    S = sigma(Q(1), Q(1), n, lam=Q(3))
    if v2(S) != -n:
        sw_ok = False
        print("V2 SWITCH FAIL", n, v2(S))
    if vp(S, 3) != vp(n, 3) - n:
        sw_ok = False
        print("V3 LTE FAIL", n, vp(S, 3), vp(n, 3) - n)
print("lam=3 switch (v2 slope -1, v3 LTE v3(n)-n):", sw_ok)

# ---- LTE lemma v3(2^n - (-1)^n) = 1 + v3(n) ----
lte_ok = all(vp(Q(2) ** n - (-1) ** n, 3) == 1 + vp(n, 3) for n in range(1, 200))
print("LTE v3(2^n-(-1)^n)=1+v3(n), n<200:", lte_ok)

# ---- lam=3/2 control: v2 slope 0, v3 same LTE ----
c32_ok = True
for n in range(1, 40):
    S = sigma(Q(1), Q(1), n, lam=Q(3, 2))
    if v2(S) != 0 or vp(S, 3) != vp(n, 3) - n:
        c32_ok = False
        print("LAM32 FAIL", n, v2(S), vp(S, 3))
print("lam=3/2 control (v2=0, v3=v3(n)-n):", c32_ok)

# ---- general slope: v2(Sigma_n) = min(a+n,b) - (1+v2(lam)) n off tie ----
gen_ok = True
for lam in (Q(2), Q(4), Q(3), Q(3, 2), Q(1, 2)):
    vl = v2(lam)
    for n in range(2, 12):
        S = sigma(Q(1), Q(1), n, lam=lam)
        want = -(1 + vl) * n  # eps=delta=1: a=b=0, a+n>b for n>=1, numerator odd
        if v2(S) != want:
            gen_ok = False
            print("GEN SLOPE FAIL", lam, n, v2(S), want)
print("general v2 slope -(1+v2(lam))n:", gen_ok)

# ---- flux consistency: Pi_n = 2[a k_{n+1} Sig_{n+1} - c k_n Sig_n] == eps ----
flux_ok = True
for eps, delta in product([Q(1), Q(2, 3)], [Q(1), Q(7, 5)]):
    for n in range(0, 12):
        kn = Q(2) ** n
        S_n = sigma(eps, delta, n)
        S_n1 = sigma(eps, delta, n + 1)
        Pi = 2 * (1 * 2 * kn * S_n1 - Q(-1, 2) * kn * S_n)
        if Pi != eps:
            flux_ok = False
            print("FLUX FAIL", eps, delta, n, Pi)
print("Pi_n == eps identically:", flux_ok)
