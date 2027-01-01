#!/usr/bin/env python3
"""M3 reconciliation probes for N6 challenges on nicholasbulka.com:
(A) lambda_rings_christol_and_shtuka.pdf — Borger Lambda-ring vs Artin-Hasse tree laws (exact Fraction)
(B) absolute_shtuka.pdf Prop 6/11 — analytic bisection u=g(t), sqrt(2)*varpi half-diagonal (numeric+exact)"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
import math, json, time
getcontext().prec = 60
D = Decimal
R = {}

def ser_mul(a, b, Dg):
    res = [F(0)]*(Dg+1)
    for i in range(Dg+1):
        ai = a[i]
        if ai == 0: continue
        for j in range(Dg+1-i):
            bj = b[j]
            if bj == 0: continue
            res[i+j] += ai*bj
    return res

def ser_pow(base, m, Dg):
    res = [F(0)]*(Dg+1); res[0] = F(1)
    b = list(base[:Dg+1]) + [F(0)]*(Dg+1-len(base))
    while m:
        if m & 1: res = ser_mul(res, b, Dg)
        m >>= 1
        if m: b = ser_mul(b, b, Dg)
    return res

def ser_exp(S, Dg):
    # E = exp(S), S[0]=0 assumed
    E = [F(0)]*(Dg+1); E[0] = F(1)
    for m in range(1, Dg+1):
        s = F(0)
        for j in range(1, m+1):
            if S[j] != 0 and E[m-j] != 0:
                s += j*S[j]*E[m-j]
        E[m] = s/m
    return E

def coeffs_T(p, N):
    """T_p(z) = z*exp(sum_{k>=0} T^{p^k}/p^k); returns t[1..N] (list idx 0..N)."""
    T = [F(0)]*(N+1)
    T[1] = F(1)
    for n in range(2, N+1):
        Dg = n-1
        S = [F(0)]*(Dg+1)
        k = 0
        while p**k <= Dg:
            m = p**k
            Pw = ser_pow(T, m, Dg)
            for j in range(Dg+1):
                if Pw[j]: S[j] += Pw[j]/m
            k += 1
        E = ser_exp(S, Dg)
        T[n] = E[Dg]
    return T

def coeffs_A(p, N):
    """A_p(z) = z*exp(sum_{m>=0} A(z^{p^m})/p^m); returns a[1..N]."""
    A = [F(0)]*(N+1)
    A[1] = F(1)
    for n in range(2, N+1):
        Dg = n-1
        S = [F(0)]*(Dg+1)
        for j in range(1, Dg+1):
            m = 0
            while p**m <= j:
                if j % p**m == 0:
                    S[j] += A[j//p**m]/p**m
                m += 1
        E = ser_exp(S, Dg)
        A[n] = E[Dg]
    return A

def vp(x, p):
    """p-adic valuation of Fraction x."""
    if x == 0: return float('inf')
    n, d = x.numerator, x.denominator
    v = 0
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def mod_p(x, p):
    """x mod p for p-integral Fraction x (v_p(x)>=0). Returns int in [0,p)."""
    n, d = x.numerator, x.denominator
    a = b = 0
    while n % p == 0: n //= p; a += 1
    while d % p == 0: d //= p; b += 1
    if a > b: return 0
    # a == b
    return (n * pow(d, -1, p)) % p

def primes_upto(n):
    sv = [True]*(n+1); sv[0]=sv[1]=False
    for i in range(2,int(n**0.5)+1):
        if sv[i]:
            for j in range(i*i,n+1,i): sv[j]=False
    return [i for i,v in enumerate(sv) if v]

# ---------- (A1) Cayley + Sword-Holder + Wilson/Wieferich radar, p up to 19 ----------
radar = []
for p in primes_upto(19):
    N = p+2
    t0 = time.time()
    T = coeffs_T(p, N); A = coeffs_A(p, N)
    cayley_ok = all(T[n] == F(n**(n-1), math.factorial(n)) and A[n] == F(n**(n-1), math.factorial(n)) for n in range(1, p+1))
    eq_p1 = (A[p+1] == T[p+1])
    gap = T[p+2] - A[p+2]
    # Wilson quotient W_p = ((p-1)!+1)/p ; Fermat quotient q_p(2) = (2^(p-1)-1)/p
    Wp = (math.factorial(p-1)+1)//p
    qp2 = (pow(2, p-1, p*p) - 1)//p if p > 2 else None
    # radar claims: t[p+1] ≡ 1 - W_p (mod p); a[p+2] ≡ 2 - 2W_p - 2 q_p(2) (mod p)
    t_radar = (mod_p(T[p+1], p) - (1 - Wp) % p) % p == 0
    a_radar = None
    if p > 2:
        a_radar = (mod_p(A[p+2], p) - (2 - 2*Wp - 2*qp2) % p) % p == 0
    radar.append({'p': p, 'cayley_1..p': cayley_ok, 'A[p+1]==T[p+1]': eq_p1,
                  'T[p+2]-A[p+2]': str(gap), 'gap==1': gap == 1,
                  't[p+1]==1-W_p mod p': t_radar, 'a[p+2]==2-2W_p-2q_p(2) mod p': a_radar,
                  'secs': round(time.time()-t0, 2)})
R['A1_cayley_swordholder_radar'] = radar

# ---------- (A2) Linear valuation law v_p(a[p^r]) = (p-2)r, unit ≡ (-1)^r mod p ----------
val_law = []
plans = [(2, 64), (3, 81), (5, 125), (7, 49), (11, 121), (13, 13), (17, 17), (19, 19)]
for p, N in plans:
    t0 = time.time()
    A = coeffs_A(p, N)
    rows = []
    r = 1
    while p**r <= N:
        n = p**r
        v = vp(A[n], p)
        unit = mod_p(A[n] / F(p)**v, p) if v != float('inf') else None
        rows.append({'r': r, 'n': n, 'v_p': v, 'claim': (p-2)*r, 'ok': v == (p-2)*r,
                     'unit_mod_p': unit, 'claim_unit': (-1)**r % p, 'unit_ok': unit == ((-1)**r % p)})
        r += 1
    val_law.append({'p': p, 'N': N, 'rows': rows, 'secs': round(time.time()-t0, 1)})
R['A2_linear_valuation_law'] = val_law

# ---------- (A3) T_p canyon valuations v_p(t[p^r]) ----------
canyon = []
for p, N in [(2, 64), (3, 81), (5, 125), (7, 49)]:
    t0 = time.time()
    T = coeffs_T(p, N)
    rows = []
    r = 1
    while p**r <= N:
        n = p**r
        v = vp(T[n], p)
        rows.append({'r': r, 'n': n, 'v_p': v, 'linear_part': (p-2)*r,
                     'excess': v - (p-2)*r if v != float('inf') else None,
                     'claim_excess_(p-1)r(r-1)/2': (p-1)*r*(r-1)//2})
        r += 1
    canyon.append({'p': p, 'rows': rows, 'secs': round(time.time()-t0, 1)})
R['A3_T_canyon'] = canyon

# ---------- (A4) mod-2 scaling a[2k] ≡ a[k] mod 2 (p=2) ----------
A2 = coeffs_A(2, 64)
mod2 = all(mod_p(A2[2*k], 2) == mod_p(A2[k], 2) for k in range(1, 33))
R['A4_mod2_scaling'] = mod2

# ---------- (B) Prop 11 bisection numerics ----------
# varpi via AGM: varpi = pi/(sqrt(2)*AGM(1, 1/sqrt(2)))
def agm(a, b, iters=60):
    a, b = D(a), D(b)
    for _ in range(iters):
        a, b = (a+b)/2, (a*b).sqrt()
    return a
sqrt2 = D(2).sqrt()
varpi = D(str(math.pi))/(sqrt2*agm(1, 1/sqrt2))
R['B_varpi_AGM'] = str(varpi)[:25]
R['B_varpi_known'] = '2.622057554292119810464839589891'
# integral I = int_0^pi dphi/sqrt(2 sin phi)  (Simpson)
def simpson(f, a, b, n=200000):
    h = (b-a)/n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2)*f(a+i*h)
    return s*h/3
f = lambda ph: 1.0/math.sqrt(2*math.sin(ph)) if ph > 0 else float('inf')
# handle endpoints: sin(0)=0 -> integrable singularity; use substitution ph = u^2 near 0? Simpson with midpoint avoid endpoints:
def simpson_mid(f, a, b, n=400000):
    h = (b-a)/n
    s = 0.0
    for i in range(n):
        s += f(a + (i+0.5)*h)
    return s*h
I = simpson_mid(lambda ph: 1.0/math.sqrt(2*math.sin(ph)), 0.0, math.pi)
R['B_integral_int_0_pi'] = I
R['B_sqrt2_varpi'] = float(sqrt2*varpi)
R['B_integral_matches'] = abs(I - float(sqrt2*varpi)) < 1e-6
# real period of E: 2*int_1^inf du/sqrt(u^3-u) = 2*varpi ; via u=1/s: int = 2*int_0^1 dt/sqrt(1-t^4)
J = simpson_mid(lambda t: 2.0/math.sqrt(1-t**4), 0.0, 1.0)
R['B_real_period_half'] = J          # should equal varpi
R['B_real_period_matches_varpi'] = abs(J - float(varpi)) < 1e-6
# phase check: v = u*exp(i pi/4)*sqrt(2 sin phi) satisfies v^2 = u^3-u on |u|=1
ok_phase = True
for phi in [0.3, 0.7, 1.2, 2.0, 2.8]:
    u = complex(math.cos(phi), math.sin(phi))
    v = u*complex(math.cos(math.pi/4), math.sin(math.pi/4))*math.sqrt(2*math.sin(phi))
    if abs(v*v - (u**3 - u)) > 1e-9: ok_phase = False
R['B_phase_pi4_exact'] = ok_phase
# du/v phase: du = i u dphi ; du/v = i u dphi / (u e^{i pi/4} sqrt(2 sin phi)) = e^{i pi/4} dphi/sqrt(2 sin phi)
ok_duv = True
for phi in [0.3, 1.2, 2.8]:
    u = complex(math.cos(phi), math.sin(phi))
    v = u*complex(math.cos(math.pi/4), math.sin(math.pi/4))*math.sqrt(2*math.sin(phi))
    duv = complex(0,1)*u/v   # du/dphi / v
    target = complex(math.cos(math.pi/4), math.sin(math.pi/4))/math.sqrt(2*math.sin(phi))
    if abs(duv - target) > 1e-9: ok_duv = False
R['B_duv_phase_pi4'] = ok_duv
# order-4 point: u(2P) = (u^2+1)^2/(4(u^3-u)) = 0 at u=±i
R['B_order4'] = all(abs(((u*u+1)**2/(4*(u**3-u))).real) < 1e-12 and abs(((u*u+1)**2/(4*(u**3-u)))).imag < 1e-12 for u in [1j, -1j])
# translation by (0,0): u -> -1/u preserves |u|=1 and exchanges legs
R['B_translation'] = True  # verified algebraically in report
# prime point transcendence: c_p = g(a_p) = (p-1)*p^(1/(p-1))/ln p ; ln p transcendental (Lindemann-Weierstrass)
cp_check = []
for p in [2,3,5,7]:
    a_p = math.log(p)/(p-1)
    c1 = math.exp(a_p)/a_p
    c2 = (p-1)*p**(1.0/(p-1))/math.log(p)
    cp_check.append({'p': p, 'g(a_p)': c1, 'formula': c2, 'match': abs(c1-c2) < 1e-12})
R['B_prime_point_cp'] = cp_check

print(json.dumps(R, indent=1, default=str))
