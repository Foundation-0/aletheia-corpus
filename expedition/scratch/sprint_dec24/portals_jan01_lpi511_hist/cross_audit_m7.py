#!/usr/bin/env python3
"""
M7 flash-hist-math-cross — independent cross-family exact oracle.
ZERO shared code with probes/probe_quadrivium_riyaziyat.py and with all
portal-ring labs: every routine below is written from scratch for this audit.
Stdlib only: int / Fraction / math.  NO bare asserts: identities go through
check() (exit nonzero on failure); adversarial mission claims go through
claim() and are reported as CONFIRMED / BROKEN without affecting exit status.

Audit targets (coordinator seq 22):
  A. Base-B circle group rank  rank S^1(Z[1/B]) = #{p | B : p = 1 mod 4}
     + Diophantus angle-doubling extinction of smooth tangent pairs
     (Mersenne claim l = 2^r - 1, "die by step 2 at l = 7") + hidden-survivor hunt.
  B. Omar Khayyam conic pencil det(2M(lam)) = 2 R(lam),
     disc(R) = c^2 disc(f); edge cases c=0, a=0, repeated roots, char p.
  C. Thabit power grid t_k=(k/n)^m vs Haytham uniform sums:
     L_Th + U_Ha = 1 (Young/Legendre), midpoint error expansion, B_4 at m=4.
  D. New N2 hunts: Rhind 2/n divisor-pair theorem, YBC 7289 regular-denominator
     optimality, Horus-eye dyadic identities, Vietnamese yingbufu exactness,
     Tchoukaillon exact enumeration.
"""
from __future__ import annotations
from fractions import Fraction
from math import gcd, isqrt
import sys

FAIL = 0
PASS = 0
def check(name: str, ok: bool, detail: str = "") -> None:
    global FAIL, PASS
    if ok:
        PASS += 1
        print(f"  PASS  {name} {detail}", flush=True)
    else:
        FAIL += 1
        print(f"  FAIL  {name} {detail}", flush=True)

def claim(name: str, holds: bool, detail: str = "") -> None:
    tag = "CONFIRMED" if holds else "BROKEN"
    print(f"  CLAIM {tag}: {name} {detail}", flush=True)

# ---------------------------------------------------------------- helpers
import random as _random
_RNG = _random.Random(20270101)

def _small_primes(limit: int) -> list:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]

SMALL_PRIMES = _small_primes(10 ** 4)
_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

def _rho(n: int, cap: int):
    if n % 2 == 0:
        return 2
    while True:
        c = _RNG.randrange(1, n - 1)
        x = _RNG.randrange(0, n - 1)
        y = x
        d = 1
        it = 0
        while d == 1 and it < cap:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
            it += 1
        if 1 < d < n:
            return d

def factorize(n: int, cap: int = 60000) -> dict:
    """Trial division to 10^4, then Miller-Rabin + Pollard rho with work cap.
    Unfactored composite cofactors are returned under their own (composite) key."""
    n = abs(n)
    out = {}
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            out[m] = out.get(m, 0) + 1
            continue
        d = _rho(m, cap)
        if d is None or d == m:
            out[m] = out.get(m, 0) + 1  # unfactored composite cofactor
            continue
        stack.append(d)
        stack.append(m // d)
    return out

def is_smooth(n: int, primes) -> bool:
    if n == 0:
        return False
    x = abs(n)
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1

def smooth_numbers(limit: int, primes: tuple) -> list:
    vals = {1}
    changed = True
    while changed:
        changed = False
        for v in list(vals):
            for p in primes:
                x = v * p
                if x <= limit and x not in vals:
                    vals.add(x)
                    changed = True
    return sorted(vals)

def is_mersenne_prime(p: int) -> bool:
    if p < 3:
        return False
    r = (p + 1).bit_length() - 1
    if (1 << r) - 1 != p:
        return False
    if r == 2:
        return True
    return all(r % d for d in range(2, isqrt(r) + 1))

def bernoulli(n: int) -> Fraction:
    """B_n via Akiyama-Tanigawa, B_1 = +1/2 convention."""
    A = [Fraction(0) * 1 for _ in range(n + 1)]
    for m in range(n + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
    return A[0]

def head(s: str) -> None:
    print("\n" + "=" * 78, flush=True)
    print(s, flush=True)
    print("=" * 78, flush=True)

# ============================================================ PART A1
head("PART A1: Base-B circle group S^1(Z[1/B]) — rank formula audit")

P_BOUNDS = 450
prim_pairs = [(p, q) for p in range(2, P_BOUNDS + 1) for q in range(1, p)
              if gcd(p, q) == 1 and (p - q) % 2 == 1]
# precompute hypotenuse factorizations once
facs = []
bad_inert = []
bad2 = []
for (p, q) in prim_pairs:
    c = p * p + q * q
    f = factorize(c)
    facs.append(f)
    for r in f:
        if r != 2 and r % 4 == 3:
            bad_inert.append((p, q, c, r))
    if c % 4 == 0:
        bad2.append((p, q))
check("A1.1 no primitive hypotenuse divisible by an inert prime (3 mod 4)",
      len(bad_inert) == 0, f"(pairs={len(prim_pairs)}, violations={len(bad_inert)})")
check("A1.2 primitive hypotenuse never divisible by 4 (prime 2 = torsion only)",
      len(bad2) == 0, f"(violations={len(bad2)})")

def rank_of_vectors(vecs: list, primes: list) -> int:
    idx = {r: i for i, r in enumerate(primes)}
    rows = []
    for vec in vecs:
        row = [Fraction(0)] * len(primes)
        ok = True
        for r, e in vec.items():
            if r in idx:
                row[idx[r]] = Fraction(e)
            else:
                ok = False
                break
        if ok:
            rows.append(row)
    mat = rows
    rank = 0
    col = 0
    r = 0
    while r < len(mat) and col < len(primes):
        piv = next((i for i in range(r, len(mat)) if mat[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][col]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                f = mat[i][col]
                mat[i] = [a - f * b for a, b in zip(mat[i], mat[r])]
        r += 1
        rank += 1
        col += 1
    return rank

def audit_base(B: int) -> None:
    Bpr = set(factorize(B))
    splitB = sorted(r for r in Bpr if r % 4 == 1)
    pred = len(splitB)
    vecs = []
    npts = 0
    for (p, q), f in zip(prim_pairs, facs):
        if all(r in Bpr for r in f):
            npts += 1
            vecs.append({r: e for r, e in f.items() if r % 4 == 1})
    rank = rank_of_vectors(vecs, splitB) if splitB else 0
    gen_ok = True
    for p in splitB:
        found = any(a * a + b * b == p and gcd(a, b) == 1
                    for a in range(1, isqrt(p) + 1)
                    for b in [isqrt(p - a * a)] if b * b == p - a * a and b > 0)
        if not found:
            gen_ok = False
    maxsplit = max(splitB) if splitB else 0
    if maxsplit <= P_BOUNDS and gen_ok:
        check(f"A1.3 rank formula B={B}", rank == pred,
              f"(predicted={pred}, enumerated_rank={rank}, smooth_pts={npts})")
    else:
        check(f"A1.3 rank formula B={B} (generator realizability)", gen_ok,
              f"(predicted={pred}, realizable={gen_ok})")

for B in [2, 3, 6, 5, 10, 12, 15, 30, 60, 35, 65, 90, 210, 390, 2310, 30030,
          5 * 13 * 17 * 29, 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19]:
    audit_base(B)

for B in (2, 4, 8, 6, 12, 24, 42, 2 * 3 * 7 * 11 * 19, 3 * 7 * 11, 21, 33):
    Bpr = set(factorize(B))
    pts = [(p, q) for (p, q), f in zip(prim_pairs, facs)
           if all(r in Bpr for r in f)]
    check(f"A1.4 S^1(Z[1/{B}]) = C4 only (no non-torsion points, p<={P_BOUNDS})",
          len(pts) == 0, f"(found={len(pts)})")

for B in (60, 210, 2310):
    Bpr = set(factorize(B))
    npts = sum(1 for f in facs if all(r in Bpr for r in f))
    check(f"A1.5 B={B}: smooth-denominator points exist (rank support nonempty)",
          npts > 0, f"(smooth_pts={npts})")

# ============================================================ PART A2
head("PART A2: Diophantus angle doubling — extinction audit")

def doubling_orbit(p: int, q: int, K: int, smooth: set):
    t = Fraction(q, p)
    if not (is_smooth(t.numerator, smooth) and is_smooth(t.denominator, smooth)):
        return 0, set(), [t]
    orbit = [t]
    for k in range(1, K + 1):
        t = 2 * t / (1 - t * t)
        orbit.append(t)
        if not (is_smooth(t.numerator, smooth) and is_smooth(t.denominator, smooth)):
            killers = set()
            for r in factorize(t.numerator):
                if r not in smooth:
                    killers.add(r)
            for r in factorize(t.denominator):
                if r not in smooth:
                    killers.add(r)
            return k, killers, orbit
    return K + 1, set(), orbit

S5 = {2, 3, 5}
K = 10
sm = smooth_numbers(5000, (2, 3, 5))
pairs5 = [(p, q) for p in sm for q in sm if q < p and gcd(p, q) == 1]
death_hist = {}
killer_freq = {}
mers_k = nonmers_k = inert_k = split_k = 0
composite_cofactors = 0
survivors = []
dead_by2 = 0
seven_by2 = 0
for (p, q) in pairs5:
    d, killers, _ = doubling_orbit(p, q, K, S5)
    death_hist[d] = death_hist.get(d, 0) + 1
    if d <= K:
        if d <= 2:
            dead_by2 += 1
            if 7 in killers:
                seven_by2 += 1
        for r in killers:
            if not is_prime(r):
                composite_cofactors += 1
                continue
            killer_freq[r] = killer_freq.get(r, 0) + 1
            if is_mersenne_prime(r):
                mers_k += 1
            else:
                nonmers_k += 1
            if r % 4 == 3:
                inert_k += 1
            else:
                split_k += 1
    else:
        survivors.append((p, q))
print(f"  5-smooth coprime pairs q<p<=5000: {len(pairs5)}", flush=True)
print(f"  death-step histogram: {dict(sorted(death_hist.items()))}", flush=True)
print(f"  top killers: {sorted(killer_freq.items(), key=lambda kv: -kv[1])[:12]}", flush=True)
print(f"  killer instances: mersenne={mers_k} nonmersenne={nonmers_k} "
      f"inert(3mod4)={inert_k} split(1mod4)={split_k} composite_cofactors={composite_cofactors}", flush=True)
print(f"  dead by step<=2: {dead_by2}/{len(pairs5)}; of those 7 among killers: {seven_by2}", flush=True)
claim("A2.1 every 5-smooth pair dies under repeated doubling (K=10)",
      len(survivors) == 0, f"(survivors={survivors[:5]})")
maxdeath = max(d for d in death_hist if d <= K)
claim("A2.2 'all 5-smooth pairs die by step 2'", maxdeath <= 2,
      f"(max death step={maxdeath})")
claim("A2.3 'the killer is always a Mersenne prime l=2^r-1'", nonmers_k == 0,
      f"(non-Mersenne killer instances={nonmers_k}; e.g. {sorted(r for r in killer_freq if not is_mersenne_prime(r))[:8]})")
claim("A2.4 'the killer is always an inert prime 3 mod 4'", split_k == 0,
      f"(split 1mod4 killer instances={split_k}; e.g. {sorted(r for r in killer_freq if r % 4 == 1)[:8]})")
claim("A2.5 '7 is among the killers of every pair dead by step 2'",
      seven_by2 == dead_by2, f"({seven_by2}/{dead_by2})")

# A2.6: exhaustive step-1 survivor classification via coprime-factor membership.
# opposite parity: gcd(p-q,p+q)=1, g=gcd(2pq,p^2-q^2)=1, survival <=> p^2-q^2 smooth
#               <=> (p-q) smooth AND (p+q) smooth.
# both odd:      g=2, survival <=> (p^2-q^2)/2 = 2uv smooth with u=(p-q)/2, v=(p+q)/2
#               coprime <=> u smooth AND v smooth.
LIM = 10 ** 9
smL = smooth_numbers(LIM, (2, 3, 5))
smL2 = set(smooth_numbers(2 * LIM, (2, 3, 5)))
setL = set(smL)
print(f"  5-smooth numbers <= 10^9: {len(smL)}", flush=True)
step1_opp = []
step1_odd = []
for p in smL:
    for q in smL:
        if q >= p:
            break
        if gcd(p, q) != 1:
            continue
        if (p - q) % 2 == 1:
            if (p - q) in smL2 and (p + q) in smL2:
                step1_opp.append((p, q))
        else:
            if p % 2 == 1 and q % 2 == 1:
                u = (p - q) // 2
                v = (p + q) // 2
                if u in setL and v in setL:
                    step1_odd.append((p, q))
print(f"  opposite-parity step-1 survivors (p<=10^9): {step1_opp}", flush=True)
print(f"  both-odd step-1 survivors (p<=10^9): {step1_odd}", flush=True)
check("A2.6 opposite-parity step-1 survivor set is exactly {(2,1),(3,2),(4,1),(5,4)} "
      "up to 10^9", sorted(step1_opp) == [(2, 1), (3, 2), (4, 1), (5, 4)],
      f"(found={sorted(step1_opp)})")

# A2.7/A2.8: every step-1 survivor dies at step 2 with 7 among the killers
all_s1 = step1_opp + step1_odd
rows = []
for (p, q) in all_s1:
    d, killers, orb = doubling_orbit(p, q, 4, S5)
    rows.append((p, q, d, sorted(killers),
                 str(orb[1]) if len(orb) > 1 else None,
                 str(orb[2]) if len(orb) > 2 else None))
for r in rows:
    print(f"  survivor (p,q)={r[0]}: death={r[2]} killers={r[3]} t1={r[4]} t2={r[5]}", flush=True)
check("A2.7 every step-1 survivor dies exactly at step 2",
      all(r[2] == 2 for r in rows) and len(rows) > 0, f"(n={len(rows)})")
check("A2.8 7 = 2^3-1 is among the step-2 killers of every step-1 survivor",
      all(7 in r[3] for r in rows), f"(n={len(rows)})")

# A2.9/A2.10: dyadic subfamily (2^a, 1) — Mersenne factor structure
dyadic = []
for a in range(1, 61):
    p = 1 << a
    d, killers, orb = doubling_orbit(p, 1, 4, S5)
    m = (1 << a) - 1
    den1 = orb[1].denominator if len(orb) > 1 else None
    dyadic.append((a, d, sorted(killers), m, den1))
surv_a = [r[0] for r in dyadic if r[1] > 1]
print(f"  dyadic (2^a,1) a=1..60: step-1 survivors a={surv_a}", flush=True)
for r in dyadic[:6]:
    print(f"    a={r[0]}: death={r[1]} killers={r[2]} 2^a-1={r[3]} t1_den={r[4]}", flush=True)
claim("A2.9 dyadic step-1 survivors are exactly a in {1,2}", sorted(surv_a) == [1, 2],
      f"(found={surv_a})")
claim("A2.10 Mersenne number 2^a-1 always divides the step-1 denominator",
      all(r[4] is not None and (r[3] == 1 or r[4] % r[3] == 0) for r in dyadic),
      "(a=1..60)")

# A2.11: order-theoretic criterion: death step at l = v2(ord(P mod l)) - 1
def circle_point_mod(p, q, l):
    c = p * p + q * q
    if c % l == 0:
        return None
    cinv = pow(c, -1, l)
    return (((p * p - q * q) % l) * cinv % l, (2 * p * q % l) * cinv % l)

def mul_mod(P, Q, l):
    return ((P[0] * Q[0] - P[1] * Q[1]) % l, (P[0] * Q[1] + P[1] * Q[0]) % l)

def pow_mod(P, e, l):
    R = (1, 0)
    B = P
    while e:
        if e & 1:
            R = mul_mod(R, B, l)
        B = mul_mod(B, B, l)
        e >>= 1
    return R

def order_mod(P, l):
    N = l - 1 if l % 4 == 1 else l + 1
    o = N
    for r in factorize(N):
        while o % r == 0 and pow_mod(P, o // r, l) == (1, 0):
            o //= r
    return o

crit_ok = 0
crit_bad = []
tested = 0
skipped_large = 0
for (p, q) in pairs5[:600]:
    d, killers, orb = doubling_orbit(p, q, 6, S5)
    if d > 6:
        continue
    c = p * p + q * q
    for l in killers:
        if l == 2 or c % l == 0 or not is_prime(l):
            continue
        if l >= 2 ** 32:
            skipped_large += 1
            continue
        P = circle_point_mod(p, q, l)
        if P is None:
            continue
        o = order_mod(P, l)
        tested += 1
        s = 0
        while (1 << s) < o:
            s += 1
        if (1 << s) == o and s - 1 == d:
            crit_ok += 1
        else:
            crit_bad.append((p, q, l, d, o))
print(f"  order criterion: tested={tested} ok={crit_ok} bad={len(crit_bad)} skipped_large={skipped_large}", flush=True)
for b in crit_bad[:8]:
    print(f"    MISMATCH (p,q,l,death,ord)={b}", flush=True)
check("A2.11 death step at l equals v2(ord(P mod l)) - 1 (2-power-order criterion)",
      len(crit_bad) == 0 and tested > 50, f"(tested={tested}, bad={len(crit_bad)})")

# A2.12: hidden-survivor hunt across smooth bases
head("PART A2.12: hidden-survivor hunt across smooth base-B variants")
for (Bname, Bprimes, lim) in [("B=60 (5-smooth)", (2, 3, 5), 100000),
                              ("B=210 (7-smooth)", (2, 3, 5, 7), 100000),
                              ("B=2310 (11-smooth)", (2, 3, 5, 7, 11), 30000),
                              ("B=30030 (13-smooth)", (2, 3, 5, 7, 11, 13), 10000)]:
    S = set(Bprimes)
    sms = smooth_numbers(lim, Bprimes)
    best = 0
    bestpair = None
    npairs = 0
    for p in sms:
        for q in sms:
            if q >= p:
                break
            if gcd(p, q) != 1:
                continue
            npairs += 1
            d, killers, _ = doubling_orbit(p, q, 6, S)
            if d > best:
                best = d
                bestpair = (p, q)
    print(f"  {Bname}: pairs={npairs}, max survival step={best} at {bestpair}", flush=True)
    claim(f"A2.12 {Bname}: no hidden survivor beyond step 6", best <= 6,
          f"(best={best} at {bestpair})")

# ============================================================ PART B
head("PART B: Omar Khayyam conic pencil — symbolic + edge-case + char-p audit")

class Poly:
    __slots__ = ("t",)
    def __init__(self, terms=None):
        self.t = dict(terms) if terms else {}
    @staticmethod
    def const(c):
        return Poly({(0, 0, 0, 0): c}) if c else Poly()
    @staticmethod
    def var(i):
        e = [0, 0, 0, 0]
        e[i] = 1
        return Poly({tuple(e): 1})
    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
            if r[k] == 0:
                del r[k]
        return Poly(r)
    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})
    def __sub__(self, o):
        return self + (-o)
    def __mul__(self, o):
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                r[k] = r.get(k, 0) + v1 * v2
                if r[k] == 0:
                    del r[k]
        return Poly(r)
    def scale(self, c):
        return Poly({k: v * c for k, v in self.t.items() if v * c != 0})
    def pow(self, n):
        r = Poly.const(1)
        for _ in range(n):
            r = r * self
        return r
    def is_zero(self):
        return len(self.t) == 0

A, Bv, C, LAM = Poly.var(0), Poly.var(1), Poly.var(2), Poly.var(3)

def det2M_poly():
    m00 = LAM.scale(-2)
    m01, m02 = A, C
    m10, m11, m12 = A, Poly.const(2), Bv + LAM
    m20, m21, m22 = C, Bv + LAM, Poly.const(0)
    return (m00 * (m11 * m22 - m12 * m21)
            - m01 * (m10 * m22 - m12 * m20)
            + m02 * (m10 * m21 - m11 * m20))

def R_poly():
    return (LAM.pow(3) + Bv.scale(2) * LAM.pow(2)
            + (Bv * Bv + A * C) * LAM + (A * Bv * C - C * C))

def disc_cubic_poly(Aq, Bq, Cq):
    return (Aq * Aq * Bq * Bq - Bq.pow(3).scale(4) - Aq.pow(3) * Cq.scale(4)
            - (Cq * Cq).scale(27) + (Aq * Bq * Cq).scale(18))

detP = det2M_poly()
RP = R_poly()
lhs = detP - RP.scale(2)
check("B1 symbolic det(2M(lam)) - 2*R(lam) == 0 in Z[a,b,c,lam]",
      lhs.is_zero(), f"(det terms={len(detP.t)}, residual={len(lhs.t)})")

A_R = Bv.scale(2)
B_R = Bv * Bv + A * C
C_R = A * Bv * C - C * C
discR = disc_cubic_poly(A_R, B_R, C_R)
discf = disc_cubic_poly(A, Bv, C)
resid = discR - discf * (C * C)
check("B2 symbolic disc(R) - c^2*disc(f) == 0 in Z[a,b,c]",
      resid.is_zero(), f"(residual terms={len(resid.t)})")

def det2M_frac(a, b, c, lam):
    m = [[-2 * lam, Fraction(a), Fraction(c)],
         [Fraction(a), Fraction(2), b + lam],
         [Fraction(c), b + lam, Fraction(0)]]
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

def R_frac(a, b, c, lam):
    return lam ** 3 + 2 * b * lam ** 2 + (b * b + a * c) * lam + (a * b * c - c * c)

def disc_frac(Aq, Bq, Cq):
    return (Aq * Aq * Bq * Bq - 4 * Bq ** 3 - 4 * Aq ** 3 * Cq
            - 27 * Cq * Cq + 18 * Aq * Bq * Cq)

mism = 0
for a in range(-5, 6):
    for b in range(-5, 6):
        for c in range(-5, 6):
            for lam in range(-4, 5):
                if det2M_frac(a, b, c, Fraction(lam)) != 2 * R_frac(a, b, c, Fraction(lam)):
                    mism += 1
            if disc_frac(2 * b, b * b + a * c, a * b * c - c * c) != c * c * disc_frac(a, b, c):
                mism += 1
check("B3 grid det=2R, disc(R)=c^2 disc(f) on [-5,5]^3 x [-4,4]", mism == 0,
      f"(mismatches={mism})")

ok_roots = True
for r1 in range(-4, 5):
    for r2 in range(-4, 5):
        for r3 in range(-4, 5):
            a = -(r1 + r2 + r3)
            b = r1 * r2 + r1 * r3 + r2 * r3
            c = -r1 * r2 * r3
            for lam in range(-6, 7):
                prod = 1
                for (x, y) in ((r1, r2), (r1, r3), (r2, r3)):
                    prod *= (lam + b - x * y)
                if prod != R_frac(a, b, c, Fraction(lam)):
                    ok_roots = False
check("B4 R(lam) = prod_{j<k}(lam + b - r_j r_k) on integer-root grid [-4,4]^3",
      ok_roots)

ok_c0 = True
for a in range(-6, 7):
    for b in range(-6, 7):
        if R_frac(a, b, 0, Fraction(1)) != 1 + 2 * b + b * b:
            ok_c0 = False
        if disc_frac(2 * b, b * b, 0) != 0:
            ok_c0 = False
        if R_frac(a, b, 0, Fraction(-b)) != 0:
            ok_c0 = False
check("B5.1 c=0: R=lam(lam+b)^2, disc(R)=0=c^2 disc(f), double root at lam=-b", ok_c0)

ok_a0 = all(disc_frac(2 * b, b * b, -c * c) == c * c * disc_frac(0, b, c)
            for b in range(-6, 7) for c in range(-6, 7))
check("B5.2 a=0 edge: disc identity holds", ok_a0)

ok_rep = True
for r in range(-5, 6):
    for s in range(-5, 6):
        a = -(2 * r + s)
        b = r * r + 2 * r * s
        c = -r * r * s
        if disc_frac(a, b, c) != 0:
            ok_rep = False
        if disc_frac(2 * b, b * b + a * c, a * b * c - c * c) != 0:
            ok_rep = False
check("B5.3 repeated roots of f: disc(f)=0 => disc(R)=0 (r,s in [-5,5])", ok_rep)

for p in (2, 3, 5, 7, 11):
    mism_p = 0
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for lam in range(p):
                    m = [[(-2 * lam) % p, a % p, c % p],
                         [a % p, 2 % p, (b + lam) % p],
                         [c % p, (b + lam) % p, 0]]
                    det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                           - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                           + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) % p
                    R = (lam ** 3 + 2 * b * lam ** 2 + (b * b + a * c) * lam
                         + (a * b * c - c * c)) % p
                    if det != (2 * R) % p:
                        mism_p += 1
                dR = disc_frac(2 * b, b * b + a * c, a * b * c - c * c) % p
                df = disc_frac(a, b, c) % p
                if dR != (c * c * df) % p:
                    mism_p += 1
    check(f"B6 char {p}: det(2M)=2R and disc(R)=c^2 disc(f) mod {p} (exhaustive F_{p}^4)",
          mism_p == 0, f"(mismatches={mism_p})")

det2_always0 = True
for a in range(2):
    for b in range(2):
        for c in range(2):
            for lam in range(2):
                m = [[0, a, c], [a, 0, (b + lam) % 2], [c, (b + lam) % 2, 0]]
                det = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                       - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                       + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) % 2
                if det != 0:
                    det2_always0 = False
claim("B7 char 2: det(2M) == 0 identically mod 2 — the identity 0=0 is VACUOUS in char 2",
      det2_always0)

def singular_exists(a, b, c, lam, p):
    inv2 = pow(2, -1, p)
    M = [[(-lam) % p, a * inv2 % p, c * inv2 % p],
         [a * inv2 % p, 1, (b + lam) * inv2 % p],
         [c * inv2 % p, (b + lam) * inv2 % p, 0]]
    for x in range(p):
        for y in range(p):
            for z in range(p):
                if x == 0 and y == 0 and z == 0:
                    continue
                if all((M[i][0] * x + M[i][1] * y + M[i][2] * z) % p == 0
                       for i in range(3)):
                    return True
    return False

for p in (3, 5, 7):
    mism_g = 0
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for lam in range(p):
                    R = (lam ** 3 + 2 * b * lam ** 2 + (b * b + a * c) * lam
                         + (a * b * c - c * c)) % p
                    if singular_exists(a, b, c, lam, p) != (R == 0):
                        mism_g += 1
    check(f"B8 char {p}: Q_lam singular over F_{p} <=> R(lam)=0 (exhaustive)",
          mism_g == 0, f"(mismatches={mism_g})")

def singular_exists_char2(a, b, c, lam):
    for x in range(2):
        for y in range(2):
            for z in range(2):
                if x == 0 and y == 0 and z == 0:
                    continue
                Q = (lam * x * x + a * x * y + y * y + c * x * z
                     + (b + lam) * y * z) % 2
                gx = (a * y + c * z) % 2
                gy = (a * x + (b + lam) * z) % 2
                gz = (c * x + (b + lam) * y) % 2
                if Q == 0 and gx == 0 and gy == 0 and gz == 0:
                    return True
    return False

mism_c2 = 0
tot_c2 = 0
for a in range(2):
    for b in range(2):
        for c in range(2):
            for lam in range(2):
                R = (lam ** 3 + 2 * b * lam ** 2 + (b * b + a * c) * lam
                     + (a * b * c - c * c)) % 2
                tot_c2 += 1
                if singular_exists_char2(a, b, c, lam) != (R == 0):
                    mism_c2 += 1
claim(f"B9 char 2: geometric correspondence (Q_lam has F_2-rational singular point "
      f"<=> R(lam)=0 mod 2) holds on F_2", mism_c2 == 0,
      f"(mismatches={mism_c2}/{tot_c2} exhaustive over F_2^4; note det(2M)=2R is "
      f"vacuous in char 2 per B7, yet the point-level correspondence survives on F_2)")

# ============================================================ PART C
head("PART C: Thabit power grid vs Ibn al-Haytham uniform sums")

def thabit_sums(m: int, n: int):
    L = Fraction(0)
    U = Fraction(0)
    for k in range(1, n + 1):
        w = Fraction(k ** m - (k - 1) ** m, n ** m)
        L += w * Fraction(k - 1, n)
        U += w * Fraction(k, n)
    return L, U

def haytham_sums(m: int, n: int):
    L = Fraction(0)
    U = Fraction(0)
    for k in range(1, n + 1):
        L += Fraction((k - 1) ** m, n ** m) * Fraction(1, n)
        U += Fraction(k ** m, n ** m) * Fraction(1, n)
    return L, U

ok_comp = ok_comp2 = ok_gap = True
for m in range(1, 9):
    for n in range(1, 41):
        Lt, Ut = thabit_sums(m, n)
        Lh, Uh = haytham_sums(m, n)
        if Lt + Uh != 1:
            ok_comp = False
        if Ut + Lh != 1:
            ok_comp2 = False
        if Ut - Lt != Fraction(1, n):
            ok_gap = False
check("C1 L_Th + U_Ha = 1 (Young/Legendre complementarity), m=1..8, n=1..40", ok_comp)
check("C2 U_Th + L_Ha = 1 (dual complementarity), m=1..8, n=1..40", ok_comp2)
check("C3 U_Th - L_Th = 1/n identically, m=1..8, n=1..40", ok_gap)

ok_tel = True
for m in range(1, 9):
    for n in range(1, 31):
        s = sum((k ** m - (k - 1) ** m) * (k - 1) for k in range(1, n + 1))
        s += sum(k ** m for k in range(1, n + 1))
        if s != n ** (m + 1):
            ok_tel = False
check("C4 integer telescoping: sum (k^m-(k-1)^m)(k-1) + sum k^m = n^(m+1)", ok_tel)

def midpoint_closed(m: int, n: int) -> Fraction:
    T = sum(k * (k - 1) * (k ** (m - 1) - (k - 1) ** (m - 1)) for k in range(1, n + 1))
    return Fraction(1, 2) * (1 + Fraction(T, n ** (m + 1)))

ok_mid = True
for m in range(1, 9):
    for n in range(1, 61):
        L, U = thabit_sums(m, n)
        if (L + U) / 2 != midpoint_closed(m, n):
            ok_mid = False
check("C5 M_n = (1/2)(1 + T_n/n^(m+1)), T_n = sum k(k-1)(k^(m-1)-(k-1)^(m-1)) "
      "(m=1..8, n=1..60)", ok_mid)

ok_m2 = ok_rich = True
for n in range(1, 61):
    L, U = thabit_sums(2, n)
    M = (L + U) / 2
    if M != Fraction(2, 3) - Fraction(1, 6 * n * n):
        ok_m2 = False
    L2, U2 = thabit_sums(2, 2 * n)
    if (4 * ((L2 + U2) / 2) - M) / 3 != Fraction(2, 3):
        ok_rich = False
check("C6.1 m=2: M_n = 2/3 - 1/(6n^2) exactly (n=1..60)", ok_m2)
check("C6.2 m=2: Richardson (4M_{2n}-M_n)/3 = 2/3 exactly (n=1..60)", ok_rich)

B2 = bernoulli(2)
B4 = bernoulli(4)
B6 = bernoulli(6)
B8 = bernoulli(8)
check("C0 Bernoulli numbers: B2=1/6, B4=-1/30, B6=1/42, B8=-1/30",
      (B2, B4, B6, B8) == (Fraction(1, 6), Fraction(-1, 30), Fraction(1, 42), Fraction(-1, 30)),
      f"(got {B2},{B4},{B6},{B8})")

ok_m4 = ok_rich4 = True
for n in range(1, 61):
    L, U = thabit_sums(4, n)
    M = (L + U) / 2
    if M != Fraction(4, 5) - Fraction(1, 3 * n * n) + Fraction(1, 30 * n ** 4):
        ok_m4 = False
    L2, U2 = thabit_sums(4, 2 * n)
    M2 = (L2 + U2) / 2
    if (4 * M2 - M) / 3 != Fraction(4, 5) - Fraction(1, 120 * n ** 4):
        ok_rich4 = False
    L4, U4 = thabit_sums(4, 4 * n)
    M4 = (L4 + U4) / 2
    if (64 * M4 - 20 * M2 + M) / 45 != Fraction(4, 5):
        ok_rich4 = False
check("C7.1 m=4: M_n = 4/5 - 1/(3n^2) + 1/(30n^4) exactly (n=1..60)", ok_m4)
check("C7.2 m=4: c_4 = 1/30 = -B_4 (the B_4 entry at m=4)",
      Fraction(1, 30) == -B4)
check("C7.3 m=4: Richardson L1 leaves -1/(120n^4), L2 gives exact 4/5", ok_rich4)

def fit_expansion(m: int, nmax: int = 120):
    deg = m + 1
    xs = [Fraction(1, n) for n in range(1, deg + 2)]
    ys = []
    for n in range(1, deg + 2):
        L, U = thabit_sums(m, n)
        ys.append((L + U) / 2 - Fraction(m, m + 1))
    A_ = [[xs[i] ** j for j in range(deg + 1)] for i in range(deg + 1)]
    b_ = list(ys)
    n_ = deg + 1
    for col in range(n_):
        piv = next(i for i in range(col, n_) if A_[i][col] != 0)
        A_[col], A_[piv] = A_[piv], A_[col]
        b_[col], b_[piv] = b_[piv], b_[col]
        pv = A_[col][col]
        A_[col] = [x / pv for x in A_[col]]
        b_[col] /= pv
        for i in range(n_):
            if i != col and A_[i][col] != 0:
                f = A_[i][col]
                A_[i] = [a - f * bb for a, bb in zip(A_[i], A_[col])]
                b_[i] -= f * b_[col]
    coeffs = b_
    ok = True
    for n in range(1, nmax + 1):
        L, U = thabit_sums(m, n)
        err = (L + U) / 2 - Fraction(m, m + 1)
        pred = sum(coeffs[j] * Fraction(1, n) ** j for j in range(deg + 1))
        if err != pred:
            ok = False
            break
    return coeffs, ok

print("  error expansion err_n = sum c_j n^-j (exact polynomial in 1/n):", flush=True)
expansions = {}
for m in range(1, 9):
    coeffs, ok = fit_expansion(m)
    expansions[m] = coeffs
    nz = [(j, str(c)) for j, c in enumerate(coeffs) if c != 0]
    print(f"    m={m}: verified n<=120: {ok}; nonzero: {nz}", flush=True)
    check(f"C8 m={m}: err_n exactly polynomial in 1/n (fit + verify n<=120)", ok)
    odd_nz = [j for j in range(1, len(coeffs)) if j % 2 == 1 and coeffs[j] != 0]
    check(f"C8 m={m}: only even powers of 1/n (symmetry)", len(odd_nz) == 0,
          f"(odd nonzero={odd_nz})")
    check(f"C8 m={m}: constant term c_0 = 0", coeffs[0] == 0)

print("  Bernoulli structure of coefficients:", flush=True)
from math import comb
bern = {2: B2, 4: B4, 6: B6, 8: B8}
ok_c2 = True
ok_conj = True
for m in range(2, 9):
    c = expansions[m]
    c2 = c[2] if len(c) > 2 else Fraction(0)
    if c2 != Fraction(-m, 12):
        ok_c2 = False
    line = f"    m={m}: c_2={c2}"
    for k in (2, 3, 4):
        j = 2 * k
        if j < len(c) and c[j] != 0:
            pred = -bern[j] * Fraction(comb(m, 2 * k - 1), 2 * k)
            line += f"  c_{j}={c[j]} (conj -B_{j}*C(m,{2*k-1})/{2*k}={pred}, match={c[j] == pred})"
            if c[j] != pred:
                ok_conj = False
    print(line, flush=True)
check("C9.1 c_2 = -m/12 = -(m/2)*B_2 for m=2..8", ok_c2)
claim("C9.2 general conjecture c_{2k} = -B_{2k}*C(m,2k-1)/(2k)", ok_conj,
      "(see table above)")

ok_fermat = True
for m in (2, 3, 4, 5):
    for (qn, qd) in ((1, 2), (2, 3), (9, 10), (99, 100)):
        q = Fraction(qn, qd)
        Uf = (1 - q ** m) / (1 - q ** (m + 1))
        Lf = q * Uf
        if not (Lf < Fraction(m, m + 1) < Uf):
            ok_fermat = False
check("C10 Fermat geometric grid: L(q) < m/(m+1) < U(q) exactly (m=2..5)", ok_fermat)

# ============================================================ PART D1
head("PART D1: Rhind 2/n table — divisor-pair bijection theorem (N2 hunt)")

RMP_ATTESTED = {
    3: (2, 6), 5: (3, 15), 7: (4, 28), 9: (6, 18), 11: (6, 66),
    13: (8, 52, 104), 15: (10, 30), 17: (12, 51, 68), 19: (12, 76, 114),
    21: (14, 42), 23: (12, 276), 25: (15, 75), 27: (18, 54),
    29: (24, 58, 174, 232), 31: (20, 124, 155), 33: (22, 66), 35: (30, 42),
    37: (24, 111, 296), 39: (26, 78), 41: (24, 246, 328),
    43: (42, 86, 129, 301), 45: (30, 90), 47: (30, 141, 470), 49: (28, 196),
    51: (34, 102), 53: (30, 318, 795), 55: (30, 330), 57: (38, 114),
    59: (36, 236, 531), 61: (40, 244, 488, 610), 63: (42, 126), 65: (39, 195),
    67: (40, 335, 536), 69: (46, 138), 71: (40, 568, 710),
    73: (60, 219, 292, 365), 75: (50, 150), 77: (44, 308),
    79: (60, 237, 316, 790), 81: (54, 162), 83: (60, 332, 415, 498),
    85: (51, 255), 87: (58, 174), 89: (60, 356, 534, 890), 91: (70, 130),
    93: (62, 186), 95: (60, 380, 570), 97: (56, 679, 776), 99: (66, 198),
    101: (101, 202, 303, 606),
}

ok_rows = True
for n, ds in RMP_ATTESTED.items():
    if sum(Fraction(1, d) for d in ds) != Fraction(2, n) or len(set(ds)) != len(ds):
        ok_rows = False
        print(f"    ROW FAIL n={n}: {ds}", flush=True)
check("D1.1 all 50 attested RMP rows sum to 2/n exactly, distinct denominators", ok_rows)

def lcm_list(xs):
    r = 1
    for x in xs:
        r = r * x // gcd(r, x)
    return r

ok_cert = True
ms = {}
for n, ds in RMP_ATTESTED.items():
    L = lcm_list(ds)
    if L % n:
        ok_cert = False
        continue
    m = L // n
    parts = [L // d for d in ds]
    if sum(parts) != 2 * m or any(L % p for p in parts):
        ok_cert = False
    ms[n] = m
check("D1.2 red-auxiliary certificate (L=lcm, m=L/n, parts sum 2m, parts|L) on 50 rows",
      ok_cert)
check("D1.3 every recovered auxiliary m is {2,3,5,7}-smooth",
      all(is_smooth(m, {2, 3, 5, 7}) for m in ms.values()),
      f"(max m={max(ms.values())} at n={max(ms, key=ms.get)})")

def two_term_decomps(n: int) -> list:
    out = []
    n2 = n * n
    for u in range(1, isqrt(n2) + 1):
        if n2 % u:
            continue
        v = n2 // u
        if u >= v or (u - n) % 2 or (v - n) % 2:
            continue
        a = (n + u) // 2
        b = (n + v) // 2
        if a >= 1 and a != b:
            out.append((a, b, u, v))
    return out

ok_bij = True
for n in range(3, 502, 2):
    for (a, b, u, v) in two_term_decomps(n):
        if Fraction(1, a) + Fraction(1, b) != Fraction(2, n) or (2 * a - n) * (2 * b - n) != n * n:
            ok_bij = False
check("D1.4 divisor-pair bijection: (u,v)|n^2 gives exact 2-term decomposition "
      "(odd n=3..501)", ok_bij)

ok_prime = True
nprime = 0
for n in range(3, 502):
    fac = factorize(n)
    if n % 2 == 1 and len(fac) == 1 and list(fac.values()) == [1]:
        nprime += 1
        dec = two_term_decomps(n)
        greedy = ((n + 1) // 2, n * (n + 1) // 2)
        if len(dec) != 1 or (dec[0][0], dec[0][1]) != greedy:
            ok_prime = False
check("D1.5 PRIME FORCEDNESS: odd prime n has exactly ONE distinct 2-term "
      "decomposition = greedy closed form (primes<502)", ok_prime, f"(primes={nprime})")

ok_att2 = True
greedy_rows = []
for n, ds in RMP_ATTESTED.items():
    if len(ds) == 2:
        decs = [(a, b) for (a, b, u, v) in two_term_decomps(n)]
        if tuple(ds) not in decs:
            ok_att2 = False
            print(f"    attested 2-term n={n} {ds} not in divisor-pair set", flush=True)
        if tuple(ds) == ((n + 1) // 2, n * (n + 1) // 2):
            greedy_rows.append(n)
check("D1.6 every attested 2-term row is a divisor-pair decomposition", ok_att2)
check("D1.7 attested=greedy rows are exactly n in {3,5,7,11,23} (all prime)",
      sorted(greedy_rows) == [3, 5, 7, 11, 23], f"(found={sorted(greedy_rows)})")

ok_opt = True
notes_61B = []
for n, ds in RMP_ATTESTED.items():
    if len(ds) != 2:
        continue
    decs = two_term_decomps(n)
    best = min(decs, key=lambda t: t[1])
    if max(ds) < best[1]:
        ok_opt = False
    if n % 3 == 0:
        k = n // 3
        notes_61B.append((n, tuple(ds) == (2 * k, 6 * k), best[1], max(ds)))
check("D1.8 no attested 2-term row beats the divisor-pair optimum", ok_opt)
notmin = [r[0] for r in notes_61B if r[1] and r[3] > r[2]]
print(f"  RMP 61B rows (3|n): {len(notes_61B)}; not minimal-max on n={notmin}", flush=True)
check("D1.9 RMP 61B identity 2/(3k)=1/(2k)+1/(6k) on all 17 rows with 3|n",
      len(notes_61B) == 17 and all(r[1] for r in notes_61B))
check("D1.10 61B not minimal-max exactly on {15,21,45,63,75,99}",
      sorted(notmin) == [15, 21, 45, 63, 75, 99], f"(found={sorted(notmin)})")

ok_pair = True
for (p, q) in ((5, 7), (7, 13), (3, 5), (5, 11), (7, 11)):
    n = p * q
    k = (p + q) // 2
    if Fraction(1, p * k) + Fraction(1, q * k) != Fraction(2, n):
        ok_pair = False
    decs = two_term_decomps(n)
    if not any(u == p * p and v == q * q for (a, b, u, v) in decs):
        ok_pair = False
check("D1.11 pair identity 2/(pq)=1/(pk)+1/(qk), k=(p+q)/2 = divisor pair (p^2,q^2)",
      ok_pair)

for n in (35, 91):
    decs = two_term_decomps(n)
    best = min(decs, key=lambda t: t[1])
    att = RMP_ATTESTED[n]
    check(f"D1.12 n={n}: attested {att} is minimal-max 2-term row",
          max(att) == best[1], f"(optimal={best[1]}, attested={max(att)})")

# ============================================================ PART D2
head("PART D2: YBC 7289 — best regular-denominator approximation (N2 hunt)")

def dist_cmp(p1, q1, p2, q2) -> int:
    """Compare distances to sqrt(2): returns sign of d(p1/q1) - d(p2/q2)."""
    e1 = abs(p1 * p1 - 2 * q1 * q1)
    e2 = abs(p2 * p2 - 2 * q2 * q2)
    # d1 < d2  <=>  e1*q2*(p2+q2*s) < e2*q1*(p1+q1*s), s=sqrt2
    A = e1 * q2 * p2 - e2 * q1 * p1
    B = e1 * q2 * q2 - e2 * q1 * q1
    if B == 0:
        return (A > 0) - (A < 0)
    if B > 0:
        if A >= 0:
            return 1
        return -1 if A * A > 2 * B * B else 1
    else:
        B = -B
        if A < 0:
            return -1
        if A * A < 2 * B * B:
            return -1
        if A * A > 2 * B * B:
            return 1
        return 0

check("D2.0 dist_cmp sanity: 3/2 farther than 7/5", dist_cmp(3, 2, 7, 5) > 0)
check("D2.0b dist_cmp sanity: 17/12 closer than 7/5", dist_cmp(17, 12, 7, 5) < 0)

TABLET_P, TABLET_Q = 30547, 21600
check("D2.1 tablet 1;24,51,10 = 30547/21600 = 3-place truncation of 577/408",
      (577 * 216000) // 408 == 305470
      and Fraction(305470, 216000) == Fraction(TABLET_P, TABLET_Q))
check("D2.2 tablet inside Heron bracket [816/577, 577/408], width 1/235416",
      Fraction(816, 577) < Fraction(TABLET_P, TABLET_Q) < Fraction(577, 408)
      and Fraction(577, 408) - Fraction(816, 577) == Fraction(1, 235416))

def best_regular(Qmax: int):
    best = None
    for q in smooth_numbers(Qmax, (2, 3, 5)):
        if q == 1:
            continue
        r = isqrt(2 * q * q)
        for p in (r, r + 1):
            if p <= 0:
                continue
            if best is None or dist_cmp(p, q, best[0], best[1]) < 0:
                best = (p, q)
    return best

b = best_regular(21600)
check("D2.3 30547/21600 is BEST approx to sqrt2 among regular denominators q<=21600",
      b == (TABLET_P, TABLET_Q), f"(best={b})")
b2 = best_regular(60 ** 3)
print(f"  best regular approx with q<=216000: {b2} (tablet still champion: {b2 == (TABLET_P, TABLET_Q)})", flush=True)

champ_q = None
for q in smooth_numbers(3 * 10 ** 6, (2, 3, 5)):
    if q <= 21600:
        continue
    r = isqrt(2 * q * q)
    for p in (r, r + 1):
        if dist_cmp(p, q, TABLET_P, TABLET_Q) < 0:
            champ_q = (p, q)
            break
    if champ_q:
        break
print(f"  first regular denominator beating the tablet value: {champ_q}", flush=True)
claim("D2.4 tablet value is champion for all regular q in (21600, first beater)",
      champ_q is not None, f"(first beater={champ_q})")

def cf_convergents_sqrt2(nterms: int):
    convs = []
    h0, h1 = 0, 1
    k0, k1 = 1, 0
    for i in range(nterms):
        a = 1 if i == 0 else 2
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        convs.append((h1, k1))
    return convs

convs = cf_convergents_sqrt2(12)
check("D2.5 577/408 is a sqrt2 convergent; 30547/21600 is not",
      (577, 408) in convs and (TABLET_P, TABLET_Q) not in convs)
reg_convs = [(h, k) for (h, k) in convs if k > 1 and is_smooth(k, {2, 3, 5})]
check("D2.6 only 3/2, 7/5, 17/12 among first 12 convergents have regular denominators",
      reg_convs == [(3, 2), (7, 5), (17, 12)], f"(found={reg_convs})")

ok_igi = True
for n in smooth_numbers(3600, (2, 3, 5)):
    if n == 1:
        continue
    fac = factorize(n)
    k = max((fac.get(2, 0) + 1) // 2, fac.get(3, 0), fac.get(5, 0))
    if 60 ** k % n != 0:
        ok_igi = False
    if k > 1 and 60 ** (k - 1) % n == 0:
        ok_igi = False
check("D2.7 igi reciprocal length k=max(ceil(a2/2),a3,a5) minimal on regular n<=3600",
      ok_igi)

# ============================================================ PART D3
head("PART D3: Horus-eye / hekat dyadic identities (N2 hunt)")

bins6 = [Fraction(1, 2 ** k) for k in range(1, 7)]
check("D3.1 hekat bins 1/2..1/64 sum to 63/64", sum(bins6) == Fraction(63, 64))
check("D3.2 1/64 hekat = 5 ro exactly (320 ro = 1 hekat)", Fraction(1, 64) * 320 == 5)
peel = Fraction(1, 4) + Fraction(1, 16) + Fraction(1, 64)
check("D3.3 RMP 47: 1/3 - (1/4+1/16+1/64) = 1/192 hekat = 5/3 ro exactly",
      Fraction(1, 3) - peel == Fraction(1, 192) and Fraction(1, 192) * 320 == Fraction(5, 3))
ok_geo = all(sum(Fraction(1, 4 ** j) for j in range(1, J + 1))
             == (1 - Fraction(1, 4 ** J)) / 3 for J in range(1, 12))
check("D3.4 1/3 = sum 4^-j; partial sums exactly (1-4^-J)/3", ok_geo)

def greedy_dyadic(r: Fraction, k: int):
    bits = []
    for i in range(1, k + 1):
        if r >= Fraction(1, 2 ** i):
            bits.append(i)
            r -= Fraction(1, 2 ** i)
    return bits, r

bits, rem = greedy_dyadic(Fraction(1, 3), 12)
check("D3.5 greedy dyadic expansion of 1/3 uses exactly even positions 2,4,...,12",
      bits == [2, 4, 6, 8, 10, 12], f"(bits={bits}, rem={rem})")
representable = set()
for mask in range(64):
    representable.add(sum(bins6[i] for i in range(6) if mask >> i & 1))
check("D3.6 six hekat bins represent exactly {k/64: k=0..63}, not 1 (injured eye)",
      len(representable) == 64
      and all(Fraction(k, 64) in representable for k in range(64))
      and Fraction(1) not in representable)

# ============================================================ PART D4
head("PART D4: Vietnamese yingbufu (double false position) exactness (N2 hunt)")

AHA = [
    (24, lambda x: x + x / 7, 19, 7, Fraction(133, 8)),
    (25, lambda x: x + x / 2, 16, 2, Fraction(32, 3)),
    (26, lambda x: x + x / 4, 15, 4, Fraction(12)),
    (27, lambda x: x + x / 5, 21, 5, Fraction(35, 2)),
    (29, lambda x: x * Fraction(20, 27), 10, 27, Fraction(27, 2)),
]
ok_aha = True
for (prob, L, b, trial, expected) in AHA:
    x = Fraction(trial) * Fraction(b) / L(Fraction(trial))
    if x != expected or L(x) != b:
        ok_aha = False
        print(f"    aha {prob} FAIL x={x} expected={expected}", flush=True)
check("D4.1 single false position exact on 5 attested homogeneous aha problems", ok_aha)

def secant_root(f, x1, x2):
    f1, f2 = f(x1), f(x2)
    return x1 - f1 * (x2 - x1) / (f2 - f1)

ok_aff = True
for (c0, c1) in ((3, 2), (-1, 5), (7, -3)):
    f = lambda x, c0=c0, c1=c1: c0 + c1 * x
    for (x1, x2) in ((1, 4), (-2, 3), (0, 7)):
        if f(secant_root(f, Fraction(x1), Fraction(x2))) != 0:
            ok_aff = False
check("D4.2 yingbufu exact on affine data", ok_aff)

ok_quad = True
for (a2, a1, a0) in ((1, 0, -2), (1, 0, -3), (2, 1, -5), (1, -3, 2)):
    f = lambda x, a2=a2, a1=a1, a0=a0: a2 * x * x + a1 * x + a0
    fpp = 2 * a2
    for (x1, x2) in ((1, 2), (0, 3), (-1, 4), (2, 5)):
        X1, X2 = Fraction(x1), Fraction(x2)
        f1, f2 = f(X1), f(X2)
        if f1 == f2:
            continue
        xs = secant_root(f, X1, X2)
        predicted = Fraction(fpp, 2) * f1 * f2 * (X2 - X1) ** 2 / (f2 - f1) ** 2
        if f(xs) != predicted:
            ok_quad = False
        if (f(xs) == 0) != (fpp == 0 or f1 == 0 or f2 == 0):
            ok_quad = False
check("D4.3 quadratic yingbufu: f(x*) = (f''/2) f1 f2 (x2-x1)^2/(f2-f1)^2 exactly; "
      "exact iff affine or trial hits root", ok_quad)

f = lambda x: x * x - 2
xs = secant_root(f, Fraction(1), Fraction(2))
check("D4.4 witness: yingbufu on x^2-2, trials (1,2) -> 4/3, residual -2/9 (not a root)",
      xs == Fraction(4, 3) and f(xs) == Fraction(-2, 9))

# ============================================================ PART D5
head("PART D5: Tchoukaillon exact enumeration (N2 hunt)")

# Rules (Broline-Loeb / OEIS A002491): pits 1..n, store at the left.
# Pit i is harvestable iff it holds EXACTLY i seeds; harvesting sows one seed
# into each of pits i-1..1 and the last seed into the store (board total -1).
# Reverse move from P at pit i: legal iff P[i]==0 and P[j]>=1 for all j<i;
# result Q[i]=i, Q[j]=P[j]-1 (j<i), Q[j]=P[j] (j>i). Board total +1.
# Every winnable position is reverse-reachable from the empty board, and reverse
# moves preserve 0<=a_i<=i, so the winnable set is FINITE (<= prod(i+1)).
# s(n) (OEIS A002491) = minimal total seeds of a winnable position on n pits
# in which pit n is non-empty ("the n-th hole is used").

def reverse_step(pos, i):
    pos = list(pos)
    if pos[i - 1] != 0:
        return None
    if any(pos[j] <= 0 for j in range(i - 1)):
        return None
    for j in range(i - 1):
        pos[j] -= 1
    pos[i - 1] = i
    return tuple(pos)

def winnable_positions(n: int):
    seen = {tuple([0] * n)}
    frontier = [tuple([0] * n)]
    while frontier:
        new = []
        for pos in frontier:
            for i in range(1, n + 1):
                nxt = reverse_step(pos, i)
                if nxt is not None and nxt not in seen:
                    seen.add(nxt)
                    new.append(nxt)
        frontier = new
    return seen

def is_winnable_forward(pos):
    """Exact memoized DFS over harvest orders (greedy order is NOT confluent)."""
    n = len(pos)
    memo = {}
    def solve(p):
        p = tuple(p)
        if all(x == 0 for x in p):
            return True
        if p in memo:
            return memo[p]
        memo[p] = False
        for i in range(1, n + 1):
            if p[i - 1] == i:
                q = list(p)
                q[i - 1] = 0
                for j in range(i - 1):
                    q[j] += 1
                if solve(tuple(q)):
                    memo[p] = True
                    return True
        return False
    return solve(tuple(pos))

s_seq = []
counts = []
ok_tch = True
for n in range(1, 10):
    W = winnable_positions(n)
    counts.append(len(W))
    sample = list(W)[:200]
    if not all(is_winnable_forward(p) for p in sample):
        ok_tch = False
    bound_ok = all(all(0 <= p[i] <= i + 1 for i in range(n)) for p in W)
    if not bound_ok:
        ok_tch = False
    using_n = [p for p in W if p[n - 1] > 0]
    s = min(sum(p) for p in using_n) if using_n else None
    s_seq.append(s)
    print(f"  n={n}: winnable={len(W)}, s(n)=min total using hole {n} = {s}", flush=True)
check("D5.1 exact DFS forward-verifies reverse construction on samples; all winnable "
      "positions satisfy 0<=a_i<=i (finite set)", ok_tch)
print(f"  s(n) n=1..9: {s_seq}", flush=True)
check("D5.2 s(n) matches OEIS A002491 first 7 terms (1,2,4,6,10,12,18)",
      s_seq[:7] == [1, 2, 4, 6, 10, 12, 18], f"(found={s_seq[:7]})")
print(f"  computed beyond checksum: s(8)={s_seq[7]}, s(9)={s_seq[8]}", flush=True)
check("D5.4 bijection identity: |winnable positions on n pits| = s(n+1) for n=1..8",
      counts[:8] == s_seq[1:9], f"(counts={counts[:8]}, s(2..9)={s_seq[1:9]})")

# recurrence candidates tested against the computed table
diffs = [s_seq[i] - s_seq[i - 1] for i in range(1, len(s_seq))]
print(f"  differences s(n)-s(n-1): {diffs}", flush=True)
candA = all(s_seq[i - 1] + (i + 1) - (s_seq[i - 1] % (i + 1)) == s_seq[i]
            for i in range(1, len(s_seq)))
candB = all(s_seq[i - 1] + ((i + 1) - s_seq[i - 1]) % (i + 1) == s_seq[i]
            for i in range(1, len(s_seq)))
print(f"  candidate recurrence A: s(n)=s(n-1)+n-(s(n-1) mod n): {candA}", flush=True)
print(f"  candidate recurrence B: s(n)=s(n-1)+((n-s(n-1)) mod n): {candB}", flush=True)
claim("D5.3 some simple recurrence generates s(n)", candA or candB,
      f"(A={candA}, B={candB})")

# ============================================================ summary
head("SUMMARY")
print(f"  identity checks passed: {PASS}, failed: {FAIL}", flush=True)
print(f"  VERDICT: {'ALL IDENTITY CHECKS PASS' if FAIL == 0 else 'FAILURES PRESENT'}", flush=True)
sys.exit(1 if FAIL else 0)
