#!/usr/bin/env python3
"""mistral-bench physics FUZZ: composite moduli, non-dyadic bases p=3,5,10,
20 random (a,b,sigma,nu) for nu*K and nu*off_* scaling, plus astra seq-5 claim checks."""
import math, random
from fractions import Fraction as F
import numpy as np

rng = random.Random(20270101)
NP = np.random.default_rng(20270101)
ok = fail = 0
def check(name, cond, detail=""):
    global ok, fail
    if cond: ok += 1
    else:
        fail += 1
        print(f"  FAIL {name} {detail}")

# ---- A. p-adic image-bit law across bases p in {2,3,5,10} and (composite) m ----
def v_p(n, p, cap):
    if n % (p**cap) == 0: return cap
    v = 0
    while n % p == 0:
        n //= p; v += 1
        if v >= cap: return cap
    return v

def image_bits_enum(m, s, r, steps, p):
    mod = p**m
    C = (s*steps) % mod
    step = p**r
    imgs = {(C*((i*step) % mod)) % mod for i in range(p**(m-r))}
    return len(imgs)

def image_bits_formula(m, s, r, steps, p):
    """log_p |image| for PRIME p: (m - r - v_p(C))_+."""
    C = (s*steps) % (p**m)
    return max(0, m - r - v_p(C, p, m))

def image_size_formula_crt(m, s, r, steps, p):
    """General base p (prime or composite): |image| = prod_{q^e||p} q^{(e*m - v_q(C) - e*r)_+}."""
    C = (s*steps) % (p**m)
    n = p; fac = {}
    d = 2
    while d*d <= n:
        while n % d == 0: fac[d] = fac.get(d,0)+1; n //= d
        d += 1
    if n > 1: fac[n] = fac.get(n,0)+1
    size = 1
    for q, e in fac.items():
        size *= q ** max(0, e*m - v_p(C, q, e*m) - e*r)
    return size

print("== A. valuation law fuzz: PRIME bases p in {2,3,5,7} (incl. composite m) ==")
trials = 0
for p in (2,3,5,7):
    for m in (2,3,4,5,6,7,8,9,10,12,15):   # composite m: 4,6,8,9,10,12,15
        if p**m > 10**7: continue
        for _ in range(40):
            s = rng.randrange(1, p**m)
            r = rng.randrange(0, m+1)
            steps = rng.choice((1,2,3,5,7))
            trials += 1
            n_enum = image_bits_enum(m, s, r, steps, p)
            # enum size must be p^formula
            f = image_bits_formula(m, s, r, steps, p)
            check(f"prime p={p},m={m},s={s},r={r},st={steps}", n_enum == p**f, f"enum={n_enum} p^f={p**f}")
print(f"  prime-base trials: {trials}, ok={ok} fail={fail}")

print("== A'. COMPOSITE bases p in {4,6,10,12}: single-valuation law vs CRT law ==")
comp_single_fail = 0; comp_crt_fail = 0; comp_trials = 0
for p in (4,6,10,12):
    for m in (2,3,4,5,6):
        if p**m > 10**6: continue
        for _ in range(40):
            s = rng.randrange(1, p**m)
            r = rng.randrange(0, m+1)
            steps = rng.choice((1,2,3,5))
            comp_trials += 1
            n_enum = image_bits_enum(m, s, r, steps, p)
            # single-valuation formula (log_p, rounded) — expected to FAIL in general
            f_single = image_bits_formula(m, s, r, steps, p)
            if n_enum != p**f_single: comp_single_fail += 1
            # CRT-decomposed formula — expected to ALWAYS hold
            if n_enum != image_size_formula_crt(m, s, r, steps, p):
                comp_crt_fail += 1
                print(f"  CRT FAIL p={p} m={m} s={s} r={r} st={steps} enum={n_enum}")
print(f"  composite-base trials: {comp_trials}; single-valuation law failures: {comp_single_fail}; CRT law failures: {comp_crt_fail}")
check("composite_single_law_fails_sometimes", comp_single_fail > 0)
check("composite_CRT_law_always_holds", comp_crt_fail == 0)

# horizon law: image stays a single point for all future steps iff r >= m - v_p(s) (prime p);
# composite p: iff r >= m - v_q(s)/e for every q^e || p.
print("== A2. horizon dichotomy (prime + composite bases) ==")
def prime_facs(p):
    n = p; fac = {}; d = 2
    while d*d <= n:
        while n % d == 0: fac[d] = fac.get(d,0)+1; n //= d
        d += 1
    if n > 1: fac[n] = fac.get(n,0)+1
    return fac
hz_ok = hz_bad = 0
for p in (2,3,5,7,4,6,10,12):
    for m in (3,4,5,6,8):
        if p**m > 10**6: continue
        fac = prime_facs(p)
        for _ in range(30):
            s = rng.randrange(1, p**m)
            r = rng.randrange(0, m+1)
            allzero = all(image_bits_enum(m, s, r, t, p) == 1 for t in range(1, 10))
            predicted = all(e*r >= e*m - v_p(s, q, e*m) for q, e in fac.items())
            if allzero == predicted: hz_ok += 1
            else:
                hz_bad += 1
                print(f"  HORIZON MISMATCH p={p} m={m} s={s} r={r} allzero={allzero} pred={predicted}")
print(f"  horizon dichotomy (general base): ok={hz_ok} bad={hz_bad}")
check("horizon_dichotomy_general", hz_bad == 0)

# ---- B. nu*K and nu*off_* across 20 random (a,b,sigma,nu) ----
print("== B. 20 random shear/dissipation params: nu*K_entry and nu*off_* ==")
def Lgen(al, be, sg): return np.array([[-al, sg],[0.0,-be]])
def num_abscissa(al, be, sg): return 0.5*(-(al+be)+math.sqrt((al-be)**2+sg**2))
def off_peak(sg, al, be):
    if be < al: al, be = be, al
    ts = math.log(be/al)/(be-al)
    return ts, (sg/be)*(al/be)**(al/(be-al))

print(f"  {'a':>7} {'b':>7} {'sig':>7} {'nu':>8} | {'nu*K':>22} {'law sig/(sqrt a+sqrt b)^2':>26} | {'nu*off*':>22} {'law':>22} | growth iff")
B_ok = 0
for i in range(20):
    a = 10**rng.uniform(-1, 1.5)
    b = 10**rng.uniform(-1, 1.5)
    if abs(a-b) < 1e-6: b *= 1.7
    sg = 10**rng.uniform(-1, 1)
    nu = 10**rng.uniform(-4, 0)
    al, be = nu*a, nu*b
    z = math.sqrt(al*be)
    Rm = np.linalg.inv(z*np.eye(2) - Lgen(al,be,sg))
    K = z*abs(Rm[0,1])
    lawK = sg/(math.sqrt(a)+math.sqrt(b))**2
    ts, peak = off_peak(sg, al, be)
    lawOff = (sg/max(a,b))*(min(a,b)/max(a,b))**(min(a,b)/abs(b-a))
    w = num_abscissa(al,be,sg)
    growth_iff = (w > 0) == (sg**2 > 4*al*be)
    good = abs(nu*K - lawK) < 1e-9*max(1,lawK) and abs(nu*peak - lawOff) < 1e-9*max(1,lawOff) and growth_iff
    B_ok += good
    print(f"  {a:7.3f} {b:7.3f} {sg:7.3f} {nu:8.1e} | {nu*K:22.15f} {lawK:26.15f} | {nu*peak:22.15f} {lawOff:22.15f} | {growth_iff}")
    check(f"rand{i}", good)
print(f"  random-param laws hold: {B_ok}/20")

# ---- C. astra seq-5 claim 1: ||Q^T K||_* != ||Q K^T||_* (G3 lines 125,275) ----
print("== C. astra bug claim: nuclear-of-product identity ==")
def nuc(M): return float(np.linalg.svd(M, compute_uv=False).sum())
# astra's counterexample
Q = np.zeros((4,1)); Q[0,0] = 1.0
K = np.zeros((4,1)); K[1,0] = 1.0
print(f"  Q=e1,K=e2: ||QK^T||_*={nuc(Q@K.T)}  ||Q^T K||_*={nuc(Q.T@K)}")
check("astra_counterexample", abs(nuc(Q@K.T) - 1.0) < 1e-12 and abs(nuc(Q.T@K)) < 1e-12)
# random matrices: how different are they?
worst = 0.0
for _ in range(200):
    N, d = NP.integers(8, 64), NP.integers(2, 16)
    Q = NP.standard_normal((N,d)); K = NP.standard_normal((N,d))
    a_, b_ = nuc(Q@K.T), nuc(Q.T@K)
    worst = max(worst, abs(a_-b_)/max(a_,1e-30))
print(f"  random N x d: max rel diff ||QK^T||_* vs ||Q^T K||_* over 200 draws = {worst:.4f}")
check("random_diff_material", worst > 0.01)
# correct recompute via thin QR: ||Q K^T||_* = ||Rq Rk^T||_*
qr_ok = True
for _ in range(50):
    N, d = int(NP.integers(8,64)), int(NP.integers(2,16))
    Q = NP.standard_normal((N,d)); K = NP.standard_normal((N,d))
    Qq, Rq = np.linalg.qr(Q); Qk, Rk = np.linalg.qr(K)
    if abs(nuc(Q@K.T) - nuc(Rq@Rk.T)) > 1e-8*max(1,nuc(Q@K.T)): qr_ok = False
print(f"  thin-QR recompute ||Rq Rk^T||_* == ||Q K^T||_*: {qr_ok}")
check("thinQR_recompute", qr_ok)

# ---- D. astra seq-5 claim 3: D=diag(1/2,1/4) undefined mod 2^m ----
print("== D. D=diag(1/2,1/4) mod 2^m ==")
def inv_mod(a, m):
    a %= m
    for x in range(1, m):
        if (a*x) % m == 1: return x
    return None
m = 10; mod = 2**m
print(f"  inverse of 2 mod 2^{m}: {inv_mod(2, mod)} (None => 1/2 undefined)")
print(f"  inverse of 4 mod 2^{m}: {inv_mod(4, mod)} (None => 1/4 undefined)")
check("half_undefined", inv_mod(2, mod) is None and inv_mod(4, mod) is None)
# repair: odd denominators are units
r_inv, t_inv = inv_mod(3, mod), inv_mod(5, mod)
print(f"  repair D=diag(1/3,1/5): 3^-1={r_inv}, 5^-1={t_inv} mod 2^{m} (both exist)")
check("odd_denominator_repair", r_inv is not None and t_inv is not None)
# exact rational Q_R for the repaired D (real-valued analog), as Fraction
rr, tt = F(1,3), F(1,5)
qR_rep = (1-rr*rr)*(1-tt*tt)/(rr-tt)**2
print(f"  repaired Q_R(1/3,1/5) = {qR_rep} = {float(qR_rep):.6f}")

print(f"\nFUZZ SUMMARY: ok={ok} fail={fail}")
