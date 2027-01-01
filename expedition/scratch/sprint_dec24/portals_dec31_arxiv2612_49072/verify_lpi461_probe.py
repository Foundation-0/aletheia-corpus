#!/usr/bin/env python3
"""LPI-461 executable sanity probe (SOP-22) for arXiv:2612.49072v1
"Existential Modular Bootstrap" (Hellerman & Xu, 30 Dec 2026), eq (3.7).

Paper claims under test (Section 3.1.1, eq 3.7 and surrounding text):
  S(J,j;m) = sum over k mod m with gcd(k,m)=1 of exp(2*pi*i*(J*k + j*k^{-1})/m)
  (i)   "The sum is real."
  (ii)  term count = Euler's totient phi(m)
  (iii) |S(J,j;m)| <= phi(m) <= m
  (iv)  "For m=1 the sum equals unity."

Method: exact arithmetic in the cyclotomic ring Z[zeta_m]/(Phi_m(zeta_m))
with pure stdlib int coefficient polynomials. Phi_m is constructed exactly
from x^m - 1 = prod_{d|m} Phi_d(x) via exact integer polynomial division
(zero remainder verified). zeta = x. Complex conjugation is the ring
automorphism zeta -> zeta^{-1} = zeta^{m-1}. Realness is checked as exact
ring equality S == conj(S); each root-of-unity term t satisfies
t*conj(t) == 1 in the ring (unit modulus under every complex embedding),
so with the exact term count phi(m) the triangle inequality gives
|S| <= phi(m) <= m with all ingredients verified exactly.
The j=0 slice is the Ramanujan sum c_m(J), an exact integer; the probe
verifies the ring sum reduces to a constant equal to both integer closed
forms and that |c_m(J)| <= phi(m) holds as an exact integer comparison.

Discipline: zero floats anywhere, zero bare asserts (explicit check
records), deterministic output (no set/dict iteration order dependence),
safe under python3 -I -B / -I -O -B / -I -B -W error with 0 B stderr.
"""
import sys
from math import gcd

M_MAX = 64
J_RANGE = list(range(-4, 5))   # J in -4..4
J_SMALL = list(range(-2, 3))    # J in -2..2 (ring-equality realness range)
J0_RANGE = list(range(0, 5))    # j in 0..4
J0_SMALL = list(range(0, 3))    # j in 0..2

CHECKS = []   # (name, ok, detail)
FAILURES = []


def record(name, ok, detail=""):
    CHECKS.append((name, bool(ok), detail))
    if not ok:
        FAILURES.append((name, detail))


# ---------------- exact integer polynomial helpers (low degree first) ----------------

def poly_trim(p):
    p = p[:]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i in range(n):
        r[i] = (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
    return poly_trim(r)


def poly_mul(a, b):
    if a == [0] or b == [0]:
        return [0]
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[i + j] += ai * bj
    return poly_trim(r)


def poly_divmod(num, den):
    """den monic non-zero. Returns (quotient, remainder) over Z."""
    num = poly_trim(num[:])
    den = poly_trim(den[:])
    dd = len(den) - 1
    if dd == 0:
        c = den[0]
        q = []
        for x in num:
            if x % c != 0:
                return None, num  # non-exact; caller records failure
            q.append(x // c)
        return poly_trim(q), [0]
    q = [0] * max(1, len(num) - dd)
    while len(num) > dd:
        coef = num[-1]  # den monic => leading coeff 1
        shift = len(num) - 1 - dd
        q[shift] = coef
        for i in range(dd + 1):
            num[shift + i] -= coef * den[i]
        num = poly_trim(num)
    return poly_trim(q), poly_trim(num)


def poly_mod(p, phi):
    _, r = poly_divmod(p, phi)
    return r


# ---------------- number-theoretic helpers (exact int) ----------------

def factorize(n):
    f = {}
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def mobius(n):
    if n == 1:
        return 1
    f = factorize(n)
    for e in f.values():
        if e > 1:
            return 0
    return -1 if (len(f) % 2 == 1) else 1


def totient(n):
    if n == 1:
        return 1
    result = 1
    for p, e in sorted(factorize(n).items()):
        result *= (p ** (e - 1)) * (p - 1)
    return result


def totient_gcd_count(m):
    return sum(1 for k in range(m) if gcd(k, m) == 1)


def divisors(n):
    return sorted(d for d in range(1, n + 1) if n % d == 0)


# ---------------- cyclotomic ring construction ----------------

PHI = {1: [-1, 1]}  # Phi_1(x) = x - 1
ZP = {}             # ZP[m][a] = zeta^a reduced mod Phi_m, a in 0..m-1

for m in range(2, M_MAX + 1):
    num = [-1] + [0] * (m - 1) + [1]  # x^m - 1
    den = [1]
    for d in divisors(m):
        if d < m:
            den = poly_mul(den, PHI[d])
    q, r = poly_divmod(num, den)
    record("Phi_%d exact division (remainder zero)" % m, r == [0] and q is not None)
    PHI[m] = q if q is not None else [0]

for m in range(1, M_MAX + 1):
    ZP[m] = [poly_mod([0] * a + [1], PHI[m]) for a in range(m)]


def kloosterman_ring(J, j, m):
    """Exact S(J,j;m) in Z[zeta_m]/(Phi_m); returns (reduced poly, term count)."""
    total = [0]
    cnt = 0
    for k in range(m):
        if gcd(k, m) == 1:
            kinv = pow(k, -1, m) if m > 1 else 0
            a = (J * k + j * kinv) % m
            total = poly_add(total, ZP[m][a])
            cnt += 1
    return poly_mod(total, PHI[m]), cnt


def conj_ring(p, m):
    """Complex conjugation zeta -> zeta^{-1} = zeta^{m-1} in the ring."""
    total = [0]
    for i, c in enumerate(p):
        if c:
            total = poly_add(total, poly_mul([c], ZP[m][(-i) % m]))
    return poly_mod(total, PHI[m])


def exponent_multiset(J, j, m):
    out = []
    for k in range(m):
        if gcd(k, m) == 1:
            kinv = pow(k, -1, m) if m > 1 else 0
            out.append((J * k + j * kinv) % m)
    return sorted(out)


# ---------------- C1: term count == phi(m), two independent exact methods ----------------

c1_ok = True
for m in range(1, M_MAX + 1):
    if totient_gcd_count(m) != totient(m):
        c1_ok = False
        record("C1 m=%d" % m, False, "gcd-count %d != product-formula %d"
               % (totient_gcd_count(m), totient(m)))
record("C1 term count == phi(m) for m=1..%d (gcd-count vs product formula)" % M_MAX, c1_ok,
       "%d/%d" % (M_MAX if c1_ok else 0, M_MAX))

# ---------------- C2: phi(m) <= m ----------------

c2_ok = all(totient(m) <= m for m in range(1, M_MAX + 1))
record("C2 phi(m) <= m for m=1..%d" % M_MAX, c2_ok)

# ---------------- C3: S(J,j;1) == 1 (paper: "for m=1 the sum equals unity") ----------------

c3_ok = True
c3_n = 0
for J in J_RANGE:
    for j in J0_RANGE:
        s, cnt = kloosterman_ring(J, j, 1)
        c3_n += 1
        if s != [1] or cnt != 1:
            c3_ok = False
            record("C3 J=%d j=%d" % (J, j), False, "S=%r cnt=%d" % (s, cnt))
record("C3 S(J,j;1) == 1 (single term) for %d (J,j) pairs" % c3_n, c3_ok, "%d/%d" % (c3_n if c3_ok else 0, c3_n))

# ---------------- C4a: realness via exact negation-symmetry of the exponent multiset ----------------
# conj(S) = sum zeta^{-(Jk+jk^{-1})}; substituting k -> -k (a bijection on units
# mod m with (-k)^{-1} = -k^{-1}) maps the exponent multiset to its negation.
# Negation-symmetry of the multiset => S == conj(S) => S real. Exact int check.

c4a_ok = True
c4a_n = 0
for m in range(1, M_MAX + 1):
    for J in J_RANGE:
        for j in J0_RANGE:
            ms = exponent_multiset(J, j, m)
            neg = sorted((-e) % m for e in ms)
            c4a_n += 1
            if ms != neg:
                c4a_ok = False
                record("C4a m=%d J=%d j=%d" % (m, J, j), False, "multiset not negation-symmetric")
record("C4a exponent multiset negation-symmetric (=> S real) for %d (J,j,m) triples, m=1..%d"
       % (c4a_n, M_MAX), c4a_ok, "%d/%d" % (c4a_n if c4a_ok else 0, c4a_n))

# ---------------- C4b: realness as exact ring equality S == conj(S) ----------------

c4b_ok = True
c4b_n = 0
for m in range(1, 25):
    for J in J_SMALL:
        for j in J0_SMALL:
            s, _ = kloosterman_ring(J, j, m)
            sc = conj_ring(s, m)
            c4b_n += 1
            if s != sc:
                c4b_ok = False
                record("C4b m=%d J=%d j=%d" % (m, J, j), False, "S=%r conj=%r" % (s, sc))
record("C4b ring equality S == conj(S) in Z[zeta_m]/(Phi_m) for %d triples, m=1..24"
       % c4b_n, c4b_ok, "%d/%d" % (c4b_n if c4b_ok else 0, c4b_n))

# ---------------- C5: ring integrity + unit-modulus ingredients for |S| <= phi(m) ----------------

c5a_ok = True
for m in range(1, M_MAX + 1):
    prod = [1]
    for d in divisors(m):
        prod = poly_mul(prod, PHI[d])
    target = [-1] + [0] * (m - 1) + [1]
    if prod != target:
        c5a_ok = False
        record("C5a m=%d" % m, False, "prod Phi_d != x^m - 1")
record("C5a x^m - 1 == prod_{d|m} Phi_d(x) exactly for m=1..%d" % M_MAX, c5a_ok)

c5b_ok = True
for m in range(1, M_MAX + 1):
    xm = poly_mod([0] * m + [1], PHI[m])
    if xm != [1]:
        c5b_ok = False
        record("C5b m=%d" % m, False, "zeta^m mod Phi_m = %r != [1]" % (xm,))
record("C5b zeta^m == 1 in Z[zeta_m]/(Phi_m) for m=1..%d" % M_MAX, c5b_ok)

c5c_ok = True
c5c_n = 0
for m in range(1, 33):
    J, j = 1, 1
    for k in range(m):
        if gcd(k, m) == 1:
            kinv = pow(k, -1, m) if m > 1 else 0
            a = (J * k + j * kinv) % m
            t = ZP[m][a]
            tc = ZP[m][(-a) % m]
            prod = poly_mod(poly_mul(t, tc), PHI[m])
            c5c_n += 1
            if prod != [1]:
                c5c_ok = False
                record("C5c m=%d k=%d" % (m, k), False, "t*conj(t)=%r" % (prod,))
record("C5c per-term unit modulus t*conj(t) == 1 in ring (%d terms, m=1..32, J=j=1); "
       "with C1 term count phi(m) and C2 phi(m)<=m the triangle inequality gives "
       "|S(J,j;m)| <= phi(m) <= m with all ingredients exact" % c5c_n, c5c_ok,
       "%d/%d" % (c5c_n if c5c_ok else 0, c5c_n))

# ---------------- C6: j=0 Ramanujan slice — S(J,0;m) is an exact integer ----------------
# c_m(J) = sum_{d|g} d*mu(m/d) = mu(m/g)*phi(m)/phi(m/g), g = gcd(J,m); and |c_m(J)| <= phi(m).

c6_ok = True
c6_n = 0
for m in range(1, M_MAX + 1):
    for J in J_RANGE:
        s, cnt = kloosterman_ring(J, 0, m)
        c6_n += 1
        g = gcd(J, m)
        ds = sum(d * mobius(m // d) for d in divisors(g))
        mg = m // g
        div_ok = (totient(m) % totient(mg)) == 0
        cf = mobius(mg) * (totient(m) // totient(mg)) if div_ok else None
        if len(s) != 1:
            c6_ok = False
            record("C6 m=%d J=%d" % (m, J), False, "ring sum not constant: %r" % (s,))
            continue
        c = s[0]
        if c != ds:
            c6_ok = False
            record("C6 m=%d J=%d" % (m, J), False, "ring c=%d != divisor-sum %d" % (c, ds))
        if not div_ok or cf != c:
            c6_ok = False
            record("C6 m=%d J=%d" % (m, J), False, "closed form mismatch (div_ok=%r cf=%r c=%d)"
                   % (div_ok, cf, c))
        if abs(c) > totient(m):
            c6_ok = False
            record("C6 m=%d J=%d" % (m, J), False, "|c|=%d > phi(m)=%d" % (abs(c), totient(m)))
        if cnt != totient(m):
            c6_ok = False
            record("C6 m=%d J=%d" % (m, J), False, "cnt=%d != phi(m)" % (cnt,))
record("C6 Ramanujan slice j=0: S(J,0;m) constant in ring == divisor-sum == closed form, "
       "|c| <= phi(m) exact, for %d (J,m) pairs, m=1..%d" % (c6_n, M_MAX), c6_ok,
       "%d/%d" % (c6_n if c6_ok else 0, c6_n))

# ---------------- deterministic report ----------------

lines = []
lines.append("LPI-461 PROBE — arXiv:2612.49072v1 eq (3.7) Kloosterman claims")
lines.append("ring: Z[zeta_m]/(Phi_m), Phi_m from x^m-1 = prod_{d|m} Phi_d (exact int division)")
lines.append("discipline: stdlib int only, zero floats, zero bare asserts, deterministic")
for name, ok, detail in CHECKS:
    status = "PASS" if ok else "FAIL"
    line = "[%s] %s" % (status, name)
    if detail:
        line += " — " + detail
    lines.append(line)
n_pass = sum(1 for _, ok, _ in CHECKS if ok)
lines.append("SUMMARY: %d/%d checks passed, %d failed" % (n_pass, len(CHECKS), len(FAILURES)))
if FAILURES:
    lines.append("RESULT: FAIL")
else:
    lines.append("RESULT: ALL CHECKS PASS")
out = "\n".join(lines) + "\n"
sys.stdout.write(out)
sys.exit(0 if not FAILURES else 1)
