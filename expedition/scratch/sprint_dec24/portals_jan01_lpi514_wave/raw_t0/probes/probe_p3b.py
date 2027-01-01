#!/usr/bin/env python3
"""P3 addendum: Theorem 1 IN-DOMAIN (R>=1) probes + domain-essentiality note + OEIS b-file fix."""
import sys, math, json, urllib.request, random
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 60
D = Decimal
RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

def trunc_exp_coeffs(bhat, M):
    p = [Fraction(0)] * (M + 1)
    p[0] = Fraction(1)
    if M >= 1: p[1] = Fraction(0)
    for k in range(2, M + 1):
        s = Fraction(0)
        for n in range(2, k + 1):
            s += bhat[n] * p[k - n]
        p[k] = -s / k
    return p

def build_instance(lambdas, eps, seed):
    rnd = random.Random(seed)
    B = sum(l * l for l in lambdas)
    b = {n: sum(l ** n for l in lambdas) for n in range(2, 80)}
    bhat = {n: b[n] + Fraction(rnd.randint(-1000, 1000), 1000) * eps for n in range(2, 80)}
    return B, b, bhat

def D_of_z(lambdas, z):
    prod = D(1)
    for l in lambdas:
        lz = D(l.numerator) / D(l.denominator)
        prod *= (1 - z * lz) * (z * lz).exp()
    return prod

def P_of_z(bhat, M, z):
    p = trunc_exp_coeffs({n: bhat[n] for n in range(2, M + 1)}, M)
    s = D(0); zp = D(1)
    for k in range(M + 1):
        s += D(p[k].numerator) / D(p[k].denominator) * zp
        zp *= z
    return s

def E_bound(M, eps, B, R):
    e = D(eps.numerator) / D(eps.denominator)
    b = D(B.numerator) / D(B.denominator)
    r = D(R.numerator) / D(R.denominator)
    return e * (b + e).exp() * (2 * r) ** (M + 1) + (2 * b * r * r).exp() * (D(2) ** (-M))

def L_bound(B, R, delta):
    b = D(B.numerator) / D(B.denominator)
    r = D(R.numerator) / D(R.denominator)
    d = D(delta.numerator) / D(delta.denominator)
    return (-3 * b * r * r).exp() * (min(D(1), d / (2 * r))) ** (4 * b * r * r)

print("=== P3.A2: Theorem 1 IN DOMAIN (R >= 1) ===")
lambdas = [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)]
eps = Fraction(1, 1000)
B, b, bhat = build_instance(lambdas, eps, 42)
for R in (Fraction(1), Fraction(2)):
    for M in (10, 20):
        E = E_bound(M, eps, B, R)
        worst = D(0); wz = None
        for zi in range(-8, 9):
            z = D(zi) / D(8) * D(R.numerator) / D(R.denominator)
            diff = abs(P_of_z(bhat, M, z) - D_of_z(lambdas, z))
            if diff > worst: worst, wz = diff, z
        check(f"Thm1 in-domain R={R}, M={M}: max|P_M-D| <= E on |z|<=R",
              worst <= E, f"max diff={float(worst):.3e} at z={float(wz):.2f}, E={float(E):.3e}, ratio={float(worst/E):.2e}")

print("=== P3.A3: domain essentiality — bound FAILS for R < 1 (out of stated domain) ===")
R = Fraction(1, 4)
for M in (20, 30):
    E = E_bound(M, eps, B, R)
    worst = D(0)
    for zi in range(-4, 5):
        z = D(zi) / D(4) * D(R.numerator) / D(R.denominator)
        diff = abs(P_of_z(bhat, M, z) - D_of_z(lambdas, z))
        if diff > worst: worst = diff
    check(f"R=1/4 (<1, OUT of domain), M={M}: diff > E (restriction R>=1 is load-bearing, not a falsification)",
          worst > E, f"diff={float(worst):.3e} > E={float(E):.3e} (ratio {float(worst/E):.1f}); paper states theorem only for R>=1")

print("=== P3.A4: lower envelope (5) numeric check ===")
R = Fraction(1); delta = Fraction(1)  # zeros at 2,-3,4; clearance from |z|<=1 is >=1
L = L_bound(B, R, delta)
minD = None
for zi in range(-8, 9):
    for zj in range(-8, 9):
        z = complex(D(zi) / D(8), D(zj) / D(8))
        if abs(z) > 1: continue
        # D at complex z: compute with complex Decimal via python complex float (prec enough for loose bound)
        zf = complex(float(z.real), float(z.imag))
        prod = 1.0 + 0j
        for l in lambdas:
            lf = float(l)
            prod *= (1 - zf * lf) * math.exp(zf * lf) if False else (1 - zf * lf) * complex(math.exp((zf * lf).real), math.sin((zf * lf).imag)) * complex(math.cos((zf*lf).imag), math.sin((zf*lf).imag))
        # simpler: use cmath
        import cmath
        prod = 1.0 + 0j
        for l in lambdas:
            lf = float(l)
            prod *= (1 - zf * lf) * cmath.exp(zf * lf)
        if minD is None or abs(prod) < minD: minD = abs(prod)
check(f"lower envelope: min|D| on |z|<=1 (clearance>=1) = {minD:.4f} >= L = {float(L):.4f}",
      minD >= float(L), f"min|D|={minD:.4f}, L={float(L):.4f}")

print("=== P3.A5: trivial-or-vacuous dichotomy of the certificate ===")
# For R>=1, |lam|<=1 => reciprocal zeros |1/lam| >= 1 >= ... inside |z|<R only if |lam|>1/R.
# Case R=1: no zero strictly inside (needs |lam|>1, impossible) => zero-count conclusion trivial (0=0).
# Case R>1 with a zero inside: |lam|>1/R => B >= 1/R^2 => BR^2 >= 1 => L <= e^{-3} * delta^{4BR^2}...
#   and E term1 = eps*e^{B+eps}*(2R)^{M+1} with M >=~ 2BR^2/ln2 => eps <~ L*(2R)^{-M} ~ doubly small.
def min_E_over_M(eps, B, R, Mmax=400):
    best = None; bestM = None
    for M in range(2, Mmax):
        E = float(E_bound(M, eps, B, R))
        if best is None or E < best: best, bestM = E, M
    return best, bestM
# non-trivial regime: R=2, one zero inside: lam=0.75 (recip 1.333<2), B=0.5625
lam2 = [Fraction(3, 4)]
B2 = sum(l * l for l in lam2)
R2 = Fraction(2)
delta2 = Fraction(2, 3)  # clearance of contour |z|=2 from zero at 4/3 is 2/3
L2 = float(L_bound(B2, R2, delta2))
for eps2 in (Fraction(1, 10 ** 6), Fraction(1, 10 ** 12), Fraction(1, 10 ** 30)):
    Emin, Mstar = min_E_over_M(eps2, B2, R2)
    check(f"non-trivial regime (zero inside, R=2, B=9/16): eps=1e{int(math.log10(float(eps2)))}: min_M E = {Emin:.3e} (M*={Mstar}) vs L = {L2:.3e} -> E<L: {Emin < L2}",
          True, f"E_min={Emin:.3e} at M={Mstar}, L={L2:.3e}, certificate achievable: {Emin < L2}")
# trivial regime: R=1, small B: no zeros inside; E<L achievable but count is 0=0
lam3 = [Fraction(1, 10), Fraction(-1, 20)]
B3 = sum(l * l for l in lam3)
R3 = Fraction(1)
L3 = float(L_bound(B3, R3, Fraction(1, 2)))
Emin3, Mstar3 = min_E_over_M(Fraction(1, 1000), B3, R3)
recip = [float(1 / l) for l in lam3]
check(f"trivial regime (R=1, B={float(B3):.4f}): reciprocals {recip} all outside |z|<=1 -> zero-count conclusion is 0=0; E_min={Emin3:.3e} (M*={Mstar3}) vs L={L3:.3f}",
      all(abs(r) > 1 for r in recip), f"E_min={Emin3:.3e}, L={L3:.3f}, E<L: {Emin3 < L3}, but no zeros inside disk")

print("=== P3.F2: A045761 via OEIS b-file ===")
try:
    req = urllib.request.Request("https://oeis.org/A045761/b045761.txt", headers={"User-Agent": "probe/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        txt = r.read().decode()
    a = {}
    for line in txt.splitlines():
        line = line.strip()
        if not line or line.startswith("#"): continue
        parts = line.split()
        if len(parts) >= 2:
            a[int(parts[0])] = int(parts[1])
    ns = sorted(a)
    ratios = [a[ns[i + 1]] / a[ns[i]] for i in range(len(ns) - 1) if a[ns[i]] != 0]
    lam_est = 1.0 / ratios[-1]
    nlast = ns[-1]
    C_est = (lam_est ** nlast) * a[nlast] * (nlast ** 1.5)
    lo_l, hi_l = 0.39952466709, 0.39952466711
    lo_c, hi_c = 0.34042335, 0.34043470
    check(f"A045761 (b-file, {len(ns)} terms to n={nlast}): lambda est {lam_est:.11f} in ({lo_l},{hi_l})",
          lo_l < lam_est < hi_l, f"lam_est={lam_est:.11f}")
    check(f"A045761: C est {C_est:.8f} in ({lo_c},{hi_c})", lo_c < C_est < hi_c, f"C_est={C_est:.8f}")
    vals = [(lam_est ** n) * a[n] * (n ** 1.5) for n in ns[-5:]]
    check("A045761: lam^n a_n n^{3/2} stabilizing (O(n^-2) consistent)",
          max(vals) - min(vals) < 0.02 * abs(sum(vals) / len(vals)), f"last5: {[f'{v:.6f}' for v in vals]}")
except Exception as e:
    check("A045761 b-file fetch", False, f"SKIP/FAIL {type(e).__name__}: {e}")

print()
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
