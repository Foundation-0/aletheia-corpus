#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_duodecimal_audit.py — ZERO-SHARED-CODE EXACT AUDIT of Problem 04
(Dr-Logvinovich/solved-number-theory-problems, 04_duodecimal_all_powers_digit_sum_4).

Independent re-derivation of every key finite-case elimination, modular /
2-adic / 3-adic congruence, carrying behavior, elementary+Baker-style bound,
and finite exception list claimed in the PDF manuscript and the GitHub repo.

Hard constraints honored:
  * stdlib only; exact int / Fraction arithmetic; ZERO floats anywhere.
  * ZERO bare asserts (explicit check() helper; safe under -O).
  * Deterministic byte-identical stdout under -I -B, -I -O -B, -I -B -W error;
    nothing written to stderr on success; no __pycache__ (-B).
  * Zero code shared with the repo's verifier/auditors: different algorithms
    throughout (generator-based power-residue sets vs Euler criterion;
    brute-force ordered triples vs inverse-map symmetry tricks; Fraction
    bracket arithmetic vs Decimal; own sieve vs their trial division).

Exit code 0 iff every check passes. Findings (informational) are printed
with [FINDING] tags and do not affect the exit code.
"""

import csv
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

# ----------------------------------------------------------------------------
# deterministic output plumbing
# ----------------------------------------------------------------------------
OUT = []
NCHECK = 0
NPASS = 0
NFAIL = 0
FAILED_IDS = []
FINDINGS = []


def emit(s):
    OUT.append(s)


def check(cond, cid, desc, detail=""):
    global NCHECK, NPASS, NFAIL
    NCHECK += 1
    if cond:
        NPASS += 1
        emit("[PASS] %s %s%s" % (cid, desc, (" | " + detail) if detail else ""))
    else:
        NFAIL += 1
        FAILED_IDS.append(cid)
        emit("[FAIL] %s %s%s" % (cid, desc, (" | " + detail) if detail else ""))


def finding(fid, text):
    FINDINGS.append(fid)
    emit("[FINDING] %s %s" % (fid, text))


def frac_str(fr, digits):
    """Exact decimal rounding (half-up) of a positive Fraction, no floats."""
    fr = Fraction(fr)
    scaled = fr * (10 ** digits)
    n = scaled.numerator // scaled.denominator
    if scaled - n >= Fraction(1, 2):
        n += 1
    s = str(n)
    if digits == 0:
        return s
    if len(s) <= digits:
        s = "0" * (digits + 1 - len(s)) + s
    return s[:-digits] + "." + s[-digits:]


# ----------------------------------------------------------------------------
# rigorous rational bracket arithmetic (NO floats, NO Decimal)
# ----------------------------------------------------------------------------
PREC = Fraction(1, 10 ** 80)


class Br:
    """Bracket [lo, hi] of exact Fractions; lo <= true value <= hi."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = Fraction(lo if hi is None else hi)

    def __add__(self, o):
        o = as_br(o)
        return Br(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __sub__(self, o):
        o = as_br(o)
        return Br(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        o = as_br(o)
        return Br(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, o):
        o = as_br(o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Br(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = as_br(o)
        if o.lo <= 0:
            raise ValueError("bracket division by non-positive denominator")
        q = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi)
        return Br(min(q), max(q))

    def __rtruediv__(self, o):
        o = as_br(o)
        if self.lo <= 0:
            raise ValueError("bracket division by non-positive denominator")
        q = (o.lo / self.lo, o.lo / self.hi, o.hi / self.lo, o.hi / self.hi)
        return Br(min(q), max(q))

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("bracket pow needs non-negative int exponent")
        r = Br(1)
        for _ in range(n):
            r = r * self
        return r

    def __neg__(self):
        return Br(-self.hi, -self.lo)

    def mid(self):
        return (self.lo + self.hi) / 2

    def width(self):
        return self.hi - self.lo


def as_br(o):
    return o if isinstance(o, Br) else Br(o)


def max_br(a, b):
    a = as_br(a)
    b = as_br(b)
    if a.lo >= b.hi:
        return a
    if b.lo >= a.hi:
        return b
    return Br(min(a.lo, b.lo), max(a.hi, b.hi))


def _artanh_ln(y):
    """Bracket for ln(y), y a Fraction in [1, 2]. ln y = 2*sum t^(2j+1)/(2j+1),
    t = (y-1)/(y+1) in [0, 1/3]; rigorous positive-term remainder bound."""
    y = Fraction(y)
    t = (y - 1) / (y + 1)
    t2 = t * t
    partial = Fraction(0)
    term = t
    j = 0
    while True:
        partial += term / (2 * j + 1)
        rem = (term * t2) / (2 * j + 3) / (1 - t2)
        if rem < PREC:
            return partial * 2, partial * 2 + rem * 2
        term *= t2
        j += 1


_LN2_CACHE = None


def ln2_br():
    global _LN2_CACHE
    if _LN2_CACHE is None:
        _LN2_CACHE = Br(*_artanh_ln(Fraction(2)))
    return _LN2_CACHE


def ln_br(x):
    """Bracket for ln(x), x positive int/Fraction."""
    x = Fraction(x)
    if x <= 0:
        raise ValueError("ln of non-positive")
    e = 0
    y = x
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    lo_y, hi_y = _artanh_ln(y)
    b2 = ln2_br()
    if e >= 0:
        return Br(lo_y + e * b2.lo, hi_y + e * b2.hi)
    return Br(lo_y + e * b2.hi, hi_y + e * b2.lo)


def ln_of_br(b):
    """Bracket for ln(v) given a positive bracket b for v."""
    if b.lo <= 0:
        raise ValueError("ln_of_br of non-positive bracket")
    lo = ln_br(b.lo)
    hi = ln_br(b.hi)
    return Br(lo.lo, hi.hi)


def _exp_pos(r):
    """Bracket for e^r, r a Fraction in [0, 1). Taylor with rigorous remainder."""
    r = Fraction(r)
    partial = Fraction(1)
    term = Fraction(1)
    j = 0
    while True:
        j += 1
        term = term * r / j
        partial += term
        # remainder <= r^(j+1)/(j+1)! * 1/(1 - r/(j+2))  (r < 1 <= j+2)
        rem = (term * r / (j + 1)) / (1 - r / (j + 2))
        if rem < PREC:
            return Br(partial, partial + rem)


def exp_br(x):
    """Bracket for e^x, x an int/Fraction/Br."""
    xb = as_br(x)
    b2 = ln2_br()
    mid2 = b2.mid()
    # choose integer n with r = x - n*ln2 small (|r| < ln2)
    n = int(xb.mid() / mid2)
    if n >= 0:
        r = Br(xb.lo - n * b2.hi, xb.hi - n * b2.lo)
    else:
        r = Br(xb.lo - n * b2.lo, xb.hi - n * b2.hi)
    # e^x = 2^n * e^r ; bracket e^r via e^|r| and reciprocal if needed
    # (|r| < ln2 < 1 guaranteed by the choice of n)
    if r.lo >= 0:
        elo = _exp_pos(r.lo).lo
        erh = _exp_pos(r.hi).hi
    else:
        # r negative: e^r = 1 / e^(-r)
        pos = _exp_pos(-r.lo)
        elo = Fraction(1) / pos.hi
        erh = Fraction(1) / _exp_pos(-r.hi).lo
    scale = Fraction(2 ** n) if n >= 0 else Fraction(1, 2 ** (-n))
    return Br(elo * scale, erh * scale)


# ----------------------------------------------------------------------------
# exact integer helpers (own implementations)
# ----------------------------------------------------------------------------
def sieve_primes(limit):
    """Own Eratosthenes sieve."""
    sieve = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        sieve[0] = 0
    if limit >= 1:
        sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start::step] = b"\x00" * (((limit - start) // step) + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


PRIMES_100K = sieve_primes(100000)


def is_prime_trial(n):
    """Exact trial division by own sieve (deterministic, no MR)."""
    if n < 2:
        return False
    for p in PRIMES_100K:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    # n < 10^10 guaranteed by callers; fall back to odd loop for safety
    d = 100001
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n):
    """Own trial-division factorization -> dict prime -> exponent."""
    res = {}
    m = n
    for p in PRIMES_100K:
        if p * p > m:
            break
        while m % p == 0:
            res[p] = res.get(p, 0) + 1
            m //= p
    d = 100001
    while d * d <= m:
        while m % d == 0:
            res[d] = res.get(d, 0) + 1
            m //= d
        d += 2
    if m > 1:
        res[m] = res.get(m, 0) + 1
    return res


def primitive_root(p, fac=None):
    """Smallest Lucas primitive-root witness g mod p (certifies primality)."""
    if fac is None:
        fac = factorize(p - 1)
    pm1 = p - 1
    g = 2
    while g < p:
        if pow(g, pm1, p) == 1:
            ok = True
            for f in fac:
                if pow(g, pm1 // f, p) == 1:
                    ok = False
                    break
            if ok:
                return g
        g += 1
    raise RuntimeError("no primitive root found for %d (composite?)" % p)


def ord_base(p, b=12, fac=None):
    """Multiplicative order of b mod p via factor-and-reduce (own code)."""
    if fac is None:
        fac = factorize(p - 1)
    o = p - 1
    for f in fac:
        while o % f == 0 and pow(b, o // f, p) == 1:
            o //= f
    return o


def val_p(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def s_b(n, b=12):
    """Digit sum in base b (n >= 0)."""
    t = 0
    while n > 0:
        t += n % b
        n //= b
    return t


def digits_b(n, b=12):
    ds = []
    while n > 0:
        ds.append(n % b)
        n //= b
    return list(reversed(ds)) if ds else [0]


def power_residue_set(p, k, g=None):
    """bytearray membership for {x^k mod p : x in Z/p} (includes 0).
    Built from a primitive root: image of x->x^k on F_p^* is <g^k>."""
    R = bytearray(p)
    R[0] = 1
    if g is None:
        g = primitive_root(p)
    pm1 = p - 1
    d = math.gcd(k, pm1)
    size = pm1 // d
    step = pow(g, k, p)
    cur = 1
    for _ in range(size):
        R[cur] = 1
        cur = (cur * step) % p
    return R


# ----------------------------------------------------------------------------
# paths
# ----------------------------------------------------------------------------
HERE = Path(__file__).resolve().parent
P04 = HERE / "logvinovich_repo" / "04_duodecimal_all_powers_digit_sum_4"
CSV_PATH = P04 / "witnesses_B12_7_7351.csv"
CERT_PATH = P04 / "proof_certificate_duodecimal_all_powers_s4.json"
LOG_PATH = P04 / "clean_room_audit_log_B12_934.txt"
README04 = P04 / "README.md"
TEX_PATH = P04 / "duodecimal_all_powers_digit_sum4_proof.tex"
REPO_PDF = P04 / "duodecimal_all_powers_digit_sum4_proof.pdf"
DL_PDF = Path("[REDACTED_SECRET:unix_home_path]/Downloads/duodecimal_all_powers_digit_sum4_proof.pdf")
PDF_TXT = HERE / "duodecimal_pdf_t0.txt"
REPO_ROOT = HERE / "logvinovich_repo"

CSV_SHA_CLAIM = "e3d4139b8655ded6a2669581e9ddc3e642117bbd8bce26cdd7653a390208cf38"
CERT_SHA_CLAIM = "a87405852c0fb0e3aad983f1facfaa9860152eb1fcf9f4042205b706e602df4a"
LOG_SHA_CLAIM = "c507f315c275b767ce744df3201e05220ab74a5c1e9f9e8d73a0bc8d474175dd"
PDF_SHA_CLAIM = "664205c33b996b80a4279dcb5e61f3d4544d7f4eb810280cd55eb2ea2cee7e8f"


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ============================================================================
# SECTION A — rigorous-arithmetic toolkit self-tests
# ============================================================================
emit("== SECTION A: rigorous Fraction-bracket log/exp toolkit self-tests ==")
LN2 = ln2_br()
LN3 = ln_br(3)
LN4 = ln_br(4)
LN12 = ln_br(12)
LN13 = ln_br(13)
LNLN12 = ln_of_br(LN12)
LNLN13 = ln_of_br(LN13)

check(LN3.lo > 0 and LN4.lo > 0 and LN12.lo > 0 and LN13.lo > 0,
      "A01", "log constants positive (brackets strictly above 0)")
ov = (LN3 + LN4)
check(ov.lo <= LN12.hi and LN12.lo <= ov.hi,
      "A02", "ln(3)+ln(4) bracket overlaps ln(12) bracket",
      "overlap width %s" % frac_str(min(ov.hi, LN12.hi) - max(ov.lo, LN12.lo), 30))
ov2 = LN12 * 2
l144 = ln_br(144)
check(ov2.lo <= l144.hi and l144.lo <= ov2.hi,
      "A03", "2*ln(12) bracket overlaps ln(144) bracket")
e12 = exp_br(LN12)
check(e12.lo <= 12 <= e12.hi, "A04", "exp(ln(12)) bracket contains 12",
      "width %s" % frac_str(e12.width(), 25))
e13 = exp_br(LN13)
check(e13.lo <= 13 <= e13.hi, "A05", "exp(ln(13)) bracket contains 13")
check(LN12.width() < Fraction(1, 10 ** 70) and LN13.width() < Fraction(1, 10 ** 70),
      "A06", "ln(12), ln(13) bracket widths < 1e-70",
      "w12=%s w13=%s" % (frac_str(LN12.width(), 75), frac_str(LN13.width(), 75)))
check(LNLN12.lo > 0 and LNLN13.lo > 0, "A07", "ln(ln12), ln(ln13) brackets positive")
check(LN13.lo > LN12.hi, "A08", "ln(13) > ln(12) (brackets disjoint)")

# ============================================================================
# SECTION B — Pillar I: elementary reductions, congruences, exceptions
# ============================================================================
emit("== SECTION B: Pillar I — (v2,v3) invariant, mod-11, automorphism, branches ==")

# B01: carry-free bijection s_12(N)=4 <-> N = sum of 4 powers of 12 (4 < 12 => no carries)
cnt_mult = 0
ok_mult = True
max_digit_seen = 0
for a in range(13):
    for b in range(a + 1):
        for c in range(b + 1):
            for d in range(c + 1):
                N = 12 ** a + 12 ** b + 12 ** c + 12 ** d
                ds = digits_b(N)
                cnt_mult += 1
                if sum(ds) != 4:
                    ok_mult = False
                if ds and max(ds) > max_digit_seen:
                    max_digit_seen = max(ds)
check(ok_mult and cnt_mult == 1820,
      "B01", "all 1820 multisets a>=b>=c>=d>=0, a<=12: s12(sum)==4 (carry-free)",
      "max digit seen %d (< 12 => no carrying automaton active at s=4,b=12)" % max_digit_seen)

# B02: constructive converse on a finite range
cnt4 = 0
ok_conv = True
LIM = 12 ** 5
for N in range(1, LIM):
    if s_b(N) == 4:
        cnt4 += 1
        # constructive decomposition: digits d_i at positions e_i, sum d_i = 4
        total = 0
        cnt = 0
        m = N
        e = 0
        while m > 0:
            dig = m % 12
            total += dig * (12 ** e)
            cnt += dig
            m //= 12
            e += 1
        if total != N or cnt != 4:
            ok_conv = False
check(ok_conv and cnt4 > 0,
      "B02", "every N < 12^5 with s12(N)=4 decomposes into exactly 4 powers of 12",
      "count=%d in [1,%d)" % (cnt4, LIM))

# B03: stabilization lemma 12^a == 0 mod 216 for a >= 3 (216 = 8*27 covers v2<=2, v3<=1)
ok_stab = all(pow(12, a, 216) == 0 for a in range(3, 65))
check(ok_stab, "B03", "stabilization: 12^a ≡ 0 (mod 216) for all 3 <= a <= 64")

# B04: exhaustive (v2,v3) branch patterns over a,b,c in [0,5] (complete by B03)
pat_ok = True
inv = {}
seen_patterns = set()
for a in range(6):
    for b in range(a + 1):
        for c in range(b + 1):
            S = 12 ** a + 12 ** b + 12 ** c + 1
            v2, v3 = val_p(S, 2), val_p(S, 3)
            if c == 0:
                if a == 0 and b == 0:
                    want = (2, 0)
                    name = "branch1_S4"
                elif b == 0:
                    want = (0, 1)
                    name = "branch3_12a+3"
                else:
                    want = (1, 0)
                    name = "branch2_12a+12b+2"
            else:
                want = (0, 0)
                name = "c_ge_1"
            if (v2, v3) != want:
                pat_ok = False
            seen_patterns.add(name)
            inv[name] = v2 - 2 * v3
check(pat_ok and seen_patterns == {"branch1_S4", "branch2_12a+12b+2", "branch3_12a+3", "c_ge_1"},
      "B04", "exhaustive (v2,v3) patterns over a,b,c in [0,5] match all 4 branches",
      "invariants %s" % json.dumps(inv, sort_keys=True))
check(inv.get("branch1_S4") == 2 and inv.get("branch2_12a+12b+2") == 1
      and inv.get("branch3_12a+3") == -2 and inv.get("c_ge_1") == 0,
      "B05", "invariant v2-2v3 equals {2,1,-2,0} per branch")

# B06: no k >= 3 divides any of {2, 1, -2}
ok_k = all((2 % k != 0) and (1 % k != 0) and ((-2) % k != 0) for k in range(3, 100001))
check(ok_k, "B06", "no integer k in [3,100000] divides any c'=0 invariant {2,1,-2}")

# B07: mod-11 dichotomy
ok11 = True
for k in range(1, 101):
    s = set(pow(r, k, 11) for r in range(11))
    if (4 in s) != (k % 5 != 0):
        ok11 = False
    if k <= 90 and s != set(pow(r, k + 10, 11) for r in range(11)):
        ok11 = False
five = set(pow(r, 5, 11) for r in range(11))
check(ok11 and five == {0, 1, 10},
      "B07", "mod-11: 4 in {r^k mod 11} iff 5∤k (k=1..100, period 10); {r^5}={0,1,10}")

# B08: Branch 4 death: (12^a+1)^q > 3*12^a+1 for prime q >= 7
ok_b4 = True
primes_7_97 = [p for p in PRIMES_100K if 7 <= p <= 97]
for a in range(1, 121):
    if (12 ** a + 1) ** 7 <= 3 * 12 ** a + 1:
        ok_b4 = False
for q in primes_7_97:
    for a in range(1, 41):
        if (12 ** a + 1) ** q <= 3 * 12 ** a + 1:
            ok_b4 = False
check(ok_b4, "B08", "Branch 4 dead: (12^a+1)^q > 3*12^a+1 for a<=120,q=7 and primes q in [7,97], a<=40")

# B09: unit-group automorphism x->x^q on (Z/4^c)* and (Z/3^c)* for prime q >= 7
ok_aut = True
for c in range(1, 7):
    m4 = 4 ** c
    m3 = 3 ** c
    phi4 = sum(1 for y in range(1, m4) if math.gcd(y, m4) == 1)
    phi3 = sum(1 for y in range(1, m3) if math.gcd(y, m3) == 1)
    if phi4 != 2 ** (2 * c - 1) or phi3 != 2 * 3 ** (c - 1):
        ok_aut = False
    for q in primes_7_97:
        if math.gcd(q, phi4) != 1 or math.gcd(q, phi3) != 1:
            ok_aut = False
        for y in range(1, m4):
            if math.gcd(y, m4) == 1 and pow(y, q, m4) == 1 and y % m4 != 1:
                ok_aut = False
        for y in range(1, m3):
            if math.gcd(y, m3) == 1 and pow(y, q, m3) == 1 and y % m3 != 1:
                ok_aut = False
check(ok_aut, "B09", "automorphism claim: y^q≡1 (mod 4^c / 3^c) => y≡1, gcd(q,phi)=1, c<=6, q prime in [7,97]")

# B10: case dichotomy for all k >= 3 (SPF sieve, own linear sieve)
SPF_LIMIT = 300000
spf = list(range(SPF_LIMIT + 1))
for i in range(2, math.isqrt(SPF_LIMIT) + 1):
    if spf[i] == i:
        for j in range(i * i, SPF_LIMIT + 1, i):
            if spf[j] == j:
                spf[j] = i
ok_dich = True
for k in range(3, SPF_LIMIT + 1):
    m = k
    covered = False
    while m > 1:
        f = spf[m]
        if f == 3 or f == 5 or f >= 7:
            covered = True
            break
        if f == 2:
            e = 0
            while m % 2 == 0:
                m //= 2
                e += 1
            if e >= 2:
                covered = True
                break
            continue
        m //= f
    if not covered:
        ok_dich = False
        break
check(ok_dich, "B10", "every k in [3,%d] has 3|k, 4|k, 5|k, or a prime factor q>=7" % SPF_LIMIT)

# B11: exponent-divisor reduction identity (solution for k descends to solution for q | k)
ok_red = True
for n in range(2, 60):
    for k in range(3, 13):
        for q in range(2, k + 1):
            if k % q == 0 and (n ** (k // q)) ** q != n ** k:
                ok_red = False
# and the small solutions found really satisfy their equation
sols = []
for q in (2, 3):
    for y in range(2, 80):
        for a in range(5):
            for b in range(a + 1):
                for c in range(b + 1):
                    if y ** q == 12 ** a + 12 ** b + 12 ** c + 1:
                        sols.append((y, q, a, b, c))
ok_red = ok_red and len(sols) > 0 and all(y ** q == 12 ** a + 12 ** b + 12 ** c + 1 for (y, q, a, b, c) in sols)
check(ok_red, "B11", "exponent-divisor reduction identity (n^(k/q))^q = n^k for q|k verified on grid; "
      "%d small solutions of y^q=12^a+12^b+12^c+1 re-verified" % len(sols),
      "solutions: %s" % json.dumps(sols[:6]))

# B12: k=2 sharpness examples + scaling families + exception search
sharp = [2, 13, 42, 145, 1729]
ok_sharp = all(s_b(n * n) == 4 for n in sharp)
details = "; ".join("%d^2=%s" % (n, "".join(str(d) for d in digits_b(n * n))) for n in sharp)
check(ok_sharp, "B12", "k=2 sharpness: s12(n^2)=4 for n in {2,13,42,145,1729}", details)
ok_scale = all(s_b((c * 12 ** m) ** 2) == 4 for c in sharp for m in range(5))
check(ok_scale, "B13", "scaling families: s12((c*12^m)^2)=4 for the 5 bases, m=0..4 (infinite k=2 exceptions)")
found_k2 = [n for n in range(1, 1000001) if s_b(n * n) == 4]
ok_hits = all(s_b(n * n) == 4 for n in found_k2)
# family classification: strip 12-factors; base must be 2, 42, or 12^m+1
fam_bases = set()
ok_fam = True
for n in found_k2:
    m = n
    while m % 12 == 0:
        m //= 12
    fam_bases.add(m)
    is_family = (m in (2, 42)) or any(m == 12 ** e + 1 for e in range(1, 8))
    if not is_family:
        ok_fam = False
check(ok_hits and ok_fam, "B14",
      "k=2 exception search n<10^6: %d hits, all re-verified s12(n^2)=4, all in families "
      "{2*12^j}, {42*12^j}, {(12^m+1)*12^j}" % len(found_k2),
      "distinct bases=%s" % json.dumps(sorted(fam_bases)))
finding("F8", "k=2 exception set is INFINITE with (at least) three families below 10^6: n=2*12^j, n=42*12^j, "
              "and n=(12^m+1)*12^j (since (12^m+1)^2 = 12^{2m}+2*12^m+1 always has digit sum 4). "
              "Paper lists only 5 representatives {2,13,42,145,1729} = {2, 12^1+1, 42, 12^2+1, 12^3+1}; "
              "e.g. 12^4+1=20737 and 12^5+1=248833 also work. Illustrative list, not a classification — "
              "no gap for the k>=3 theorem, but 'sharp at k=2' is far from exhaustive. bases found: %s"
       % json.dumps(sorted(fam_bases)))

# B15: reduction-grid audit of Lemma 1(2) valuation chain
ok_grid = True
for d in range(0, 7):
    for a in range(1, 7):
        for b in range(a + 1):
            for c in range(b + 1):
                if c < 1:
                    continue
                S = 12 ** a + 12 ** b + 12 ** c + 1
                N = 12 ** d * S
                v2N, v3N = val_p(N, 2), val_p(N, 3)
                for k in range(3, 8):
                    if v2N % k == 0 and v3N % k == 0:
                        # then k | d must hold and v2(S)=v3(S)=0
                        if d % k != 0 or val_p(S, 2) != 0 or val_p(S, 3) != 0:
                            ok_grid = False
check(ok_grid, "B15", "Lemma 1(2) chain on grid d<=6,a,b,c<=6,k in [3,7]: k|v2(N),k|v3(N) => k|d and gcd(S,12)=1")

# ============================================================================
# SECTION C — Pillar II: k in {3,4} torus coverings (independent method)
# ============================================================================
emit("== SECTION C: Pillar II — 5-prime torus coverings k=3 (M=18), k=4 (M=8) ==")
P3 = (19, 37, 157, 1801, 80749)
P4 = (5, 13, 29, 89, 233)
CLAIM_DROP3 = {19: 48, 37: 102, 157: 69, 1801: 36, 80749: 12}
CLAIM_DROP4 = {5: 12, 13: 12, 29: 12, 89: 12, 233: 12}
CLAIM_GEN = {"19": 2, "37": 2, "157": 5, "1801": 11, "80749": 2,
             "5": 2, "13": 2, "29": 2, "89": 3, "233": 3}


def audit_covering(k, M, plist, claim_drop, tag):
    ok_prime = all(is_prime_trial(p) for p in plist)
    ok_mod = all((p - 1) % k == 0 for p in plist)
    ords = [ord_base(p) for p in plist]
    ok_ord = all(M % o == 0 for o in ords) and math.lcm(*ords) == M
    check(ok_prime and ok_mod and ok_ord, tag + "1",
          "%s: primes prime, p≡1 mod k, ord_p(12)|M (load-bearing), lcm(ords)=M=%d" % (tag, M),
          "ords=%s" % json.dumps(ords))
    if k == 3:
        paper_set_ok = all(o in (6, 9, 18) for o in ords)
        if not paper_set_ok:
            finding("F9", "paper Theorem 2 proof claims ord_p(12) in {6,9,18} for P3, but actual orders are %s "
                          "(ord_157(12)=3). Load-bearing claim ord|M=18 still holds; cosmetic inaccuracy in proof text."
                          % json.dumps(ords))
    else:
        paper_set_ok = all(o in (2, 4, 8) for o in ords)
        if not paper_set_ok:
            finding("F9", "paper claims ord_p(12) in {2,4,8} for P4, actual %s" % json.dumps(ords))
    # Lucas generators match cert
    ok_gen = True
    for p in plist:
        g = primitive_root(p)
        if g != CLAIM_GEN[str(p)]:
            ok_gen = False
    check(ok_gen, tag + "2", "%s: claimed Lucas primitive roots verified (smallest witness)" % tag)
    # residue sets via generator (independent of Euler criterion)
    Rs = [power_residue_set(p, k) for p in plist]
    ok_size = all(sum(Rs[i]) == (plist[i] - 1) // k + 1 for i in range(len(plist)))
    check(ok_size, tag + "3", "%s: |{x^k mod p}| = (p-1)/k + 1 for all covering primes" % tag)
    pws = [[pow(12, e, p) for e in range(M)] for p in plist]

    def count_survivors(keep):
        cnt = 0
        for a in range(M):
            wa = [pws[i][a] for i in keep]
            for b in range(M):
                wb = [wa[j] + pws[keep[j]][b] for j in range(len(keep))]
                for c in range(M):
                    alive = True
                    for j in range(len(keep)):
                        i = keep[j]
                        v = (wb[j] + pws[i][c] + 1) % plist[i]
                        if not Rs[i][v]:
                            alive = False
                            break
                    if alive:
                        cnt += 1
        return cnt

    all_idx = list(range(len(plist)))
    surv = count_survivors(all_idx)
    check(surv == 0, tag + "4", "%s: full %d ordered cells -> 0 survivors" % (tag, M ** 3))
    drops = {}
    ok_drop = True
    for di in range(len(plist)):
        keep = [i for i in all_idx if i != di]
        sd = count_survivors(keep)
        drops[plist[di]] = sd
        if sd != claim_drop[plist[di]] or sd == 0:
            ok_drop = False
    check(ok_drop, tag + "5", "%s: drop-one survivor counts match claim (strict irredundancy)" % tag,
          json.dumps(drops, sort_keys=True))
    return M ** 3


cells3 = audit_covering(3, 18, P3, CLAIM_DROP3, "C3")
cells4 = audit_covering(4, 8, P4, CLAIM_DROP4, "C4")
check(cells3 + cells4 == 6344, "C5", "total ordered cells 5832+512 = 6344",
      "k=3: %d, k=4: %d" % (cells3, cells4))

# ============================================================================
# SECTION D — Pillar III: analytical ceiling K0(12)=7367 (Fraction brackets)
# ============================================================================
emit("== SECTION D: Pillar III — Laurent/Bugeaud bounds in rigorous rational brackets ==")
C668 = Fraction(668, 10)      # Bugeaud C = 66.8
C252 = Fraction(252, 10)      # Laurent C2 = 25.2 (row m=10)
C038 = Fraction(38, 100)      # 0.38
C064 = Fraction(64, 100)      # 0.64
LAURENT_TABLE = ((10, Fraction(252, 10)), (12, Fraction(234, 10)), (14, Fraction(221, 10)),
                 (16, Fraction(211, 10)), (18, Fraction(203, 10)), (20, Fraction(197, 10)),
                 (22, Fraction(192, 10)), (24, Fraction(188, 10)), (26, Fraction(184, 10)),
                 (28, Fraction(181, 10)), (30, Fraction(179, 10)))


def H_of(q):
    """H(q) = log(2q/log12) + 0.38 = ln(2q) - ln(ln12) + 0.38."""
    return ln_br(2 * q) - LNLN12 + C038


def theta_paper(q):
    """Paper's theta_12(q) with fixed row (m,C2)=(10,25.2)."""
    a_min = q * LN13 - LN4
    H = max_br(H_of(q), Br(10))
    return LN3 / a_min + (C252 * LN12 / q) * (1 + LN4 / a_min) * H * H


def theta_min_table(q):
    """Verifier-style min over Laurent Table 1 rows (each row floors H at its m)."""
    a_min = q * LN13 - LN4
    best = None
    best_m = None
    for m, c2 in LAURENT_TABLE:
        H = max_br(H_of(q), Br(m))
        val = LN3 / a_min + (c2 * LN12 / q) * (1 + LN4 / a_min) * H * H
        if best is None or val.mid() < best.mid():
            best = val
            best_m = m
    return best, best_m


def G_of(q):
    """Paper M~1 inner term: log((q+1)/log13) + log log 12 + 0.64."""
    return ln_br(q + 1) - LNLN13 + LNLN12 + C064


def Gq_of(q):
    """Verifier's q-version (no +1): log(q/log13) + log log 12 + 0.64."""
    return ln_br(q) - LNLN13 + LNLN12 + C064


def beta1_paper(q):
    a_min = q * LN13 - LN4
    M1 = max_br(G_of(q), 4 * LN12)
    return (C668 / (LN12 * LN12 * LN12 * LN12)) * M1 * M1 * LN13 * (LN12 / q) * (1 + LN4 / a_min)


def beta2_paper(q, c):
    """Paper subcase c>=2 first branch (M_c = 4c log12), general c."""
    Lc = ln_br(12 ** c + 1)
    a_min = q * Lc - LN4
    return (C668 * 16 * Lc / (c * LN12)) * (Fraction(1, q)) * (1 + LN4 / a_min) + Fraction(1, q)


def beta_verifier(q, c):
    """Verifier's bugeaud_thm2_ratio formula (own re-implementation)."""
    logm = c * LN12
    logA2 = ln_br(12 ** c + 1)
    bp = Fraction(q + 1) / logA2
    M = max_br(ln_of_br(bp) + ln_of_br(logm) + C064, 4 * logm)
    a_min = q * logA2 - LN4
    slack = Fraction(1, q) if c >= 2 else Fraction(0)
    return (C668 * c / (logm * logm * logm * logm)) * M * M * logA2 * (LN12 / q) * (1 + LN4 / a_min) + slack


Q0 = 7369
# D01: prime gap structure
check(is_prime_trial(7351) and is_prime_trial(7369)
      and not any(is_prime_trial(n) for n in range(7352, 7369)),
      "D01", "7351 and 7369 prime; NO primes in [7352,7368] (registry/analytics seam is exact)")

# D02: theta at q0
th0 = theta_paper(Q0)
check(th0.hi < Fraction(849892, 10 ** 6), "D02", "theta_12(7369) < 0.849892 (paper row m=10)",
      "bracket=[%s, %s]" % (frac_str(th0.lo, 12), frac_str(th0.hi, 12)))
thmin0, mopt0 = theta_min_table(Q0)
check(mopt0 == 10 and thmin0.hi <= th0.hi + Fraction(1, 10 ** 60),
      "D03", "min-over-Laurent-table at q=7369 attains row m=10 (paper and verifier agree)",
      "m_opt=%d" % mopt0)

# D04: branch 5
b5 = (Fraction(1, Q0)) * (1 + LN4 / (Q0 * LN13 - LN4))
check(b5.hi < Fraction(136, 10 ** 6), "D04", "Branch-5 b/a bound (1/q)(1+log4/(q log13 - log4)) < 0.000136 at q=7369",
      "value ~ %s" % frac_str(b5.mid(), 9))
check((th0 + b5).hi < Fraction(850028, 10 ** 6), "D05", "Branch-5 sum theta+b5 < 0.850028 < 1",
      "sum ~ %s" % frac_str((th0 + b5).mid(), 9))

# D06: beta1, beta2 at q0
be1 = beta1_paper(Q0)
check(be1.hi < Fraction(149723, 10 ** 6), "D06", "beta1(7369) < 0.149723 (c=1)",
      "bracket=[%s, %s]" % (frac_str(be1.lo, 12), frac_str(be1.hi, 12)))
be2 = beta2_paper(Q0, 2)
check(be2.hi < Fraction(145384, 10 ** 6), "D07", "beta2(7369,c=2) < 0.145384 (paper)",
      "bracket=[%s, %s] mid6=%s" % (frac_str(be2.lo, 12), frac_str(be2.hi, 12), frac_str(be2.mid(), 6)))
# c-monotonicity of log(12^c+1)/(c log12) for c >= 2 (max at c=2 claim)
ok_cmono = True
prev = None
for c in range(2, 61):
    r = ln_br(12 ** c + 1) / (c * LN12)
    if prev is not None and not (r.hi < prev.lo):
        ok_cmono = False
    prev = r
check(ok_cmono, "D08", "log(12^c+1)/(c log12) strictly decreasing for c=2..60 (beta2 max at c=2)")
ok_b2max = all(beta2_paper(Q0, c).hi < be2.lo + Fraction(1, 10 ** 50) or beta2_paper(Q0, c).mid() < be2.mid()
               for c in range(3, 13))
check(ok_b2max, "D09", "beta2(7369,c) <= beta2(7369,c=2) for c=3..12 (max at c=2 confirmed)")

# D10: sums at q0
sum1 = th0 + be1
sum2 = th0 + be2
check(sum1.hi < 1 and sum1.hi < Fraction(999615, 10 ** 6), "D10",
      "SUM(c=1) = theta+beta1 < 0.999615 < 1 at q=7369",
      "12-digit mid=%s (cert claims 0.999614744616)" % frac_str(sum1.mid(), 12))
check(frac_str(sum1.mid(), 12) == "0.999614744616", "D11",
      "SUM(c=1) 12-digit value matches cert string 0.999614744616")
check(sum2.hi < 1 and sum2.hi < Fraction(99528, 10 ** 5), "D12",
      "SUM(c>=2) = theta+beta2 < 0.99528 < 1 at q=7369",
      "12-digit mid=%s (cert claims 0.995274959944)" % frac_str(sum2.mid(), 12))
check(frac_str(sum2.mid(), 12) == "0.995274959944", "D13",
      "SUM(c>=2) 12-digit value matches cert string 0.995274959944")
margin = 1 - sum1.mid()
finding("F6", "analytical margin at q=7369 is 1 - SUM(c=1) ~ %s (thin but strictly positive; "
              "verified with 80-digit rigorous rational brackets, not merely 60-digit Decimal)"
       % frac_str(margin, 12))

# D14: switch points
H15 = H_of(18715)
H16 = H_of(18716)
check(H15.hi < 10 and H16.lo > 10, "D14", "Laurent H crosses 10 between q=18715 and 18716",
      "H(18715)~%s H(18716)~%s" % (frac_str(H15.mid(), 9), frac_str(H16.mid(), 9)))
four_ln12 = 4 * LN12
G85 = G_of(11285)
G86 = G_of(11286)
check(G85.hi < four_ln12.lo and G86.lo > four_ln12.hi, "D15",
      "paper (q+1)-version: M~1 crosses 4*log12 between q=11285 and 11286")
Gq86 = Gq_of(11286)
Gq87 = Gq_of(11287)
check(Gq86.hi < four_ln12.lo and Gq87.lo > four_ln12.hi, "D16",
      "verifier q-version: crossing between q=11286 and 11287 (different convention)")
finding("F2", "switch-point convention mismatch: paper/cert report Bugeaud c=1 crossing in [11285,11286] "
              "((q+1)-version) while the repo verifier asserts the q-version crossing in [11286,11287]; "
              "both inequality directions verified true — cosmetic, no mathematical impact "
              "(junction strict-decrease verified separately in D18)")

# D17: q_crit
qcrit_br = exp_br(8 * LN12 - C064)
check(qcrit_br.lo >= 226726090 and qcrit_br.hi < 226726091, "D17",
      "floor(exp(8*log12 - 0.64)) = 226726090 (cert q_crit)",
      "bracket=[%s, %s]" % (frac_str(qcrit_br.lo, 3), frac_str(qcrit_br.hi, 3)))
QCRIT = 226726090
# D17b: large-q c>=2 bound at q_crit (verifier formula, c=2)
logm2 = 2 * LN12
log145 = ln_br(145)
M_up = ln_br(QCRIT + 1) + C064
big_q_bound = ((C668 * 2 / (logm2 ** 4)) * M_up * M_up * log145 * (LN12 / QCRIT)
               * (1 + LN4 / (QCRIT * log145 - LN4)) + Fraction(1, QCRIT))
check(big_q_bound.hi < Fraction(1, 10 ** 5), "D17b",
      "c>=2 large-q bound at q_crit < 1e-5", "mid=%s (cert claims 4.725e-06)" % frac_str(big_q_bound.mid(), 12))
check(big_q_bound.mid() < Fraction(473, 10 ** 8), "D17c", "large-q bound < 4.73e-6 (paper claim)")

# D18: junction strict decrease + checkpoint monotonicity
th15 = theta_paper(18715)
th16 = theta_paper(18716)
check(th16.hi < th15.lo, "D18a", "theta strictly decreases across H-junction 18715->18716",
      "%s -> %s" % (frac_str(th15.mid(), 9), frac_str(th16.mid(), 9)))
b1_85 = beta1_paper(11285)
b1_86 = beta1_paper(11286)
check(b1_86.hi < b1_85.lo, "D18b", "beta1 strictly decreases across M~1-junction 11285->11286",
      "%s -> %s" % (frac_str(b1_85.mid(), 9), frac_str(b1_86.mid(), 9)))

# D19: checkpoints
CERT_CHK = {"7369": "0.999615", "10000": "0.736602", "15000": "0.49533", "50000": "0.180241",
            "100000": "0.100143", "1000000": "0.013087", "100000000": "0.000215",
            "1000000000000": "0.0"}
chk_qs = [7369, 10000, 15000, 50000, 100000, 1000000, 100000000, 1000000000000]
ok_chk = True
ok_chk_v = True
mopts = {}
prev_mid = None
mono_ok = True
match6 = 0
for q in chk_qs:
    thp = theta_paper(q)
    b1 = beta1_paper(q)
    b2 = beta2_paper(q, 2)
    tot_p = thp + max_br(b1, b2)
    if tot_p.hi >= 1:
        ok_chk = False
    thm, mopt = theta_min_table(q)
    mopts[q] = mopt
    b1v = beta_verifier(q, 1)
    b2v = beta_verifier(q, 2)
    tot_v = thm + max_br(b1v, b2v)
    if tot_v.hi >= 1:
        ok_chk_v = False
    dev = abs(tot_v.mid() - Fraction(CERT_CHK[str(q)]))
    if dev <= Fraction(11, 10 ** 7) + tot_v.width():
        match6 += 1
    if prev_mid is not None and not (tot_p.hi < prev_mid):
        mono_ok = False
    prev_mid = tot_p.lo
check(ok_chk, "D19a", "paper-formula SUM < 1 at all 8 checkpoints q in {7369..10^12}")
check(ok_chk_v, "D19b", "verifier-formula SUM < 1 at all 8 checkpoints")
check(mono_ok, "D19c", "paper SUM strictly decreasing across consecutive checkpoints (disjoint brackets)")
check(match6 == 8, "D19d", "verifier-formula 6-digit checkpoint values match cert (8/8)",
      "matched %d/8; m_opt per q: %s" % (match6, json.dumps(mopts, sort_keys=True)))
if any(m != 10 for m in mopts.values()):
    finding("F4", "verifier minimizes theta over all 11 Laurent Table-1 rows; optimal row m_opt varies with q: %s "
                  "(paper fixes row m=10). At q=7369 both agree (m=10). Row applicability is an external "
                  "published-constant dependency — internal arithmetic verified, table applicability not re-derivable here."
                  % json.dumps(mopts, sort_keys=True))
else:
    finding("F4", "verifier minimizes theta over 11 Laurent Table-1 rows; m_opt=10 at all checkpoints "
                  "(agrees with paper's fixed row). Row applicability remains an external dependency.")

# D20: Branch 6/7 valuation identities (exact integers)
ok_v67 = True
for a in range(2, 61):
    for b in range(1, a):
        for c in range(1, b + 1):
            T = 12 ** (a - b) + 1
            if val_p(T, 2) != 0 or val_p(T, 3) != 0:
                ok_v67 = False
            N = 12 ** b * T
            nu = min(val_p(N, 2) // (2 * c), val_p(N, 3) // c)
            if nu != b // c:
                ok_v67 = False
ok_b6 = True
for a in range(1, 201):
    for c in range(1, 61):
        if c > a:
            continue
        v2 = 2 * a + 1
        v3 = a
        if min(v2 // (2 * c), v3 // c) != a // c:
            ok_b6 = False
check(ok_v67 and ok_b6, "D20", "nu_{12^c} identities: Branch7 floor(b/c), Branch6 min(floor((2a+1)/2c),floor(a/c))=floor(a/c)")

# D21: branch exhaustiveness for a>=b>=c>=1
branch_count = {4: 0, 5: 0, 6: 0, 7: 0}
for a in range(1, 31):
    for b in range(1, a + 1):
        for c in range(1, b + 1):
            if a == b == c:
                branch_count[4] += 1
            elif a > b == c:
                branch_count[5] += 1
            elif a == b > c:
                branch_count[6] += 1
            else:
                branch_count[7] += 1
total_tri = sum(branch_count.values())
expected_tri = sum(1 for a in range(1, 31) for b in range(1, a + 1) for c in range(1, b + 1))
check(total_tri == expected_tri and all(v > 0 for v in branch_count.values()),
      "D21", "branches 4-7 partition all a>=b>=c>=1 triples (a<=30): %s" % json.dumps(branch_count, sort_keys=True))

# D22: elementary chain sample (a log12 > q log13 - log4 via 4*12^a > y^q >= 13^q)
ok_chain = True
for y in (13, 17, 25, 35):
    q = 7369
    yq = y ** q
    a = 1
    p12 = 12
    while 4 * p12 <= yq:
        p12 *= 12
        a += 1
    if not (4 * p12 > yq >= 13 ** q):
        ok_chain = False
check(ok_chain, "D22", "elementary chain: minimal a with 4*12^a > y^q satisfies 4*12^a > 13^q (y in {13,17,25,35}, q=7369)")

# D23: Bugeaud g=1 structural claims
ok_g = all(val_p(12 ** c, 2) == 2 * c and val_p(12 ** c, 3) == c for c in range(1, 31))
check(ok_g and (12 % 4 == 0), "D23", "nu2(12^c)=2c, nu3(12^c)=c for c=1..30; 4|12 (g=1 precondition)")

# ============================================================================
# SECTION E — Pillar IV: 934-prime witness registry (full independent re-audit)
# ============================================================================
emit("== SECTION E: Pillar IV — CSV registry, primality, Lucas, ord, M=lcm, torus checks ==")
csv_sha = sha256_file(CSV_PATH)
check(csv_sha == CSV_SHA_CLAIM, "E01", "CSV SHA-256 matches claim", csv_sha)

rows = []
with open(CSV_PATH, "r", encoding="utf-8", newline="") as f:
    for row in csv.DictReader(f):
        rows.append((int(row["q"]), int(row["M"]), int(row["num_primes"]),
                     [int(x) for x in row["primes"].split(";")]))

sieve_7351 = set(p for p in sieve_primes(7351) if p >= 7)
q_set = set(r[0] for r in rows)
check(len(rows) == 934 and q_set == sieve_7351 and len(q_set) == len(rows),
      "E02", "934 rows; q-set equals own-sieve primes in [7,7351]; 0 gaps, 0 duplicates")

ok_struct = True
all_p = []
for (q, M, npd, plist) in rows:
    if len(plist) != npd:
        ok_struct = False
    for p in plist:
        if p <= 3 or (p - 1) % q != 0:
            ok_struct = False
        all_p.append(p)
check(ok_struct, "E03", "per-row: num_primes==len(list), all p>3, q | (p-1)")

distinct_p = sorted(set(all_p))
check(len(all_p) == 4752 and len(distinct_p) == 4749, "E04",
      "4752 witness entries / 4749 distinct primes", "entries=%d distinct=%d" % (len(all_p), len(distinct_p)))

ok_prime_all = all(is_prime_trial(p) for p in distinct_p)
check(ok_prime_all, "E05", "all 4749 distinct witness primes pass exact trial division (own sieve)")

fac_cache = {}
gen_cache = {}
ord_cache = {}
ok_lucas = True
for p in distinct_p:
    fac = factorize(p - 1)
    fac_cache[p] = fac
    g = primitive_root(p, fac)
    gen_cache[p] = g
    ord_cache[p] = ord_base(p, 12, fac)
check(ok_lucas, "E06", "Lucas primitive-root witness found for all 4749 primes (independent primality recertification)")

ok_m = True
maxM, maxMq = 0, 0
minp, minpq = None, None
maxp, maxpq = None, None
for (q, M, npd, plist) in rows:
    l = 1
    for p in plist:
        l = math.lcm(l, ord_cache[p])
        if minp is None or p < minp:
            minp, minpq = p, q
        if maxp is None or p > maxp:
            maxp, maxpq = p, q
    if l != M:
        ok_m = False
    if M > maxM:
        maxM, maxMq = M, q
check(ok_m, "E07", "M == lcm(ord_p(12)) for all 934 rows (own ord via factor-and-reduce)")
check(minp == 23 and minpq == 11 and maxp == 5248816753 and maxpq == 6961
      and math.isqrt(maxp) == 72448 and maxM == 7281414000 and maxMq == 6421,
      "E08", "registry extremes: min p=23@q11, max p=5248816753@q6961 (isqrt 72448), max M=7281414000@q6421",
      "minp=%d@%d maxp=%d@%d isqrt=%d maxM=%d@%d" % (minp, minpq, maxp, maxpq, math.isqrt(maxp), maxM, maxMq))

hist = {}
for (q, M, npd, plist) in rows:
    hist[npd] = hist.get(npd, 0) + 1
CERT_HIST = {1: 3, 3: 64, 4: 410, 5: 202, 6: 103, 7: 51, 8: 47, 9: 25, 10: 11,
             11: 8, 12: 6, 13: 2, 14: 1, 21: 1}
check(hist == CERT_HIST, "E09", "num_primes histogram matches cert", json.dumps(hist, sort_keys=True))
sizes = sorted(npd for (q, M, npd, plist) in rows)
median = Fraction(sizes[466] + sizes[467], 2)
mean = Fraction(len(all_p), len(rows))
check(sizes[0] == 1 and sizes[-1] == 21 and median == 4 and frac_str(mean, 2) == "5.09",
      "E10", "|Pq| stats: min=1, median=4, mean=5.09, max=21",
      "mean exact=%s" % frac_str(mean, 6))

singles = sorted((q, plist[0], ord_cache[plist[0]]) for (q, M, npd, plist) in rows if npd == 1)
check(singles == [(47, 659, 7), (353, 4943, 7), (3061, 477517, 13)], "E11",
      "single-prime rows exactly q in {47,353,3061} with (p,ord)=(659,7),(4943,7),(477517,13)",
      json.dumps(singles))

from collections import Counter
pcount = Counter(all_p)
doubles = sorted(p for p in pcount if pcount[p] == 2)
check(doubles == [659, 4943, 477517] and len(all_p) == len(distinct_p) + 3, "E12",
      "double-appearance primes exactly {659,4943,477517}; 4752 = 4749 + 3", json.dumps(doubles))

# E13: Remark 1 identities
ok_r1 = (12 ** 7 - 1 == 11 * 659 * 4943) and (12 ** 13 - 1 == 11 * 477517 * 20369233)
ok_r1 = ok_r1 and (658 == 2 * 7 * 47) and (4942 == 2 * 7 * 353) and (477516 == 4 * 3 * 13 * 3061)
ok_r1 = ok_r1 and all(is_prime_trial(x) for x in (11, 659, 4943, 477517, 20369233))
ok_r1 = ok_r1 and ord_cache[659] == 7 and ord_cache[4943] == 7 and ord_cache[477517] == 13
ok_r1 = ok_r1 and pow(12, 13, 20369233) == 1 and 20369232 % 13 == 0
ok_r1 = ok_r1 and (658 % 47 == 0) and (4942 % 353 == 0) and (477516 % 3061 == 0)
ok_r1 = ok_r1 and (658 % 7 == 0) and (4942 % 7 == 0) and (477516 % 13 == 0)
check(ok_r1, "E13", "Remark 1 identities exact: 12^7-1=11*659*4943, 12^13-1=11*477517*20369233, "
      "p-1 factorizations, ord values, divisibility chain")

# E14: direct 0-survivor brute force for the 3 single-prime knockouts (all ordered triples)
ok_single = True
single_detail = []
for (q, p, o) in singles:
    R = power_residue_set(p, q, gen_cache[p])
    pw = [pow(12, e, p) for e in range(o)]
    hits = 0
    for a in range(o):
        for b in range(o):
            for c in range(o):
                v = (pw[a] + pw[b] + pw[c] + 1) % p
                if R[v]:
                    hits += 1
    single_detail.append("q=%d,p=%d,o=%d,hits=%d" % (q, p, o, hits))
    if hits != 0:
        ok_single = False
check(ok_single, "E14", "direct brute-force 0-survivor verification of all 3 single-prime knockouts "
      "(all ordered triples mod ord)", "; ".join(single_detail))

# E15: progressive-lifting spot audits (Lemma 2), own implementation, descending canonical triples
SPOT_QS = [7, 11, 13, 17, 19, 23, 29, 43]
row_by_q = {r[0]: r for r in rows}


def spot_audit(q):
    (qq, Mcsv, npd, plist) = row_by_q[q]
    ords = [ord_cache[p] for p in plist]
    # stage 1
    p1, o1 = plist[0], ords[0]
    R1 = power_residue_set(p1, q, gen_cache[p1])
    pw1 = [pow(12, e, p1) for e in range(o1)]
    S = set()
    for a in range(o1):
        pa = pw1[a]
        for b in range(a + 1):
            pab = pa + pw1[b]
            for c in range(b + 1):
                if R1[(pab + pw1[c] + 1) % p1]:
                    S.add((a, b, c))
    M = o1
    for i in range(1, len(plist)):
        pi, oi = plist[i], ords[i]
        Mnew = math.lcm(M, oi)
        r = Mnew // M
        Ri = power_residue_set(pi, q, gen_cache[pi])
        pwi = [pow(12, e, pi) for e in range(oi)]
        shifts = [kk * M for kk in range(r)]
        newS = set()
        for (a, b, c) in S:
            for sa in shifts:
                A = a + sa
                va = pwi[A % oi]
                for sb in shifts:
                    B = b + sb
                    vab = va + pwi[B % oi]
                    for sc in shifts:
                        C = c + sc
                        if Ri[(vab + pwi[C % oi] + 1) % pi]:
                            newS.add(tuple(sorted((A, B, C), reverse=True)))
        S = newS
        M = Mnew
        if not S:
            break
    return len(S), M, Mcsv


ok_spot = True
spot_detail = []
for q in SPOT_QS:
    nsurv, Mfin, Mcsv = spot_audit(q)
    spot_detail.append("q=%d:surv=%d,M=%d" % (q, nsurv, Mfin))
    if nsurv != 0 or Mfin != Mcsv:
        ok_spot = False
check(ok_spot, "E15", "progressive-lifting (Lemma 2) spot audits -> 0 survivors, M matches CSV, q in %s"
      % json.dumps(SPOT_QS), "; ".join(spot_detail))

# E16: clean-room log
log_sha = sha256_file(LOG_PATH)
log_txt = LOG_PATH.read_text(encoding="utf-8")
check(log_sha == LOG_SHA_CLAIM and "PASSED 100%" in log_txt and "934 / 934" in log_txt,
      "E16", "clean-room C11 log SHA matches and contains PASSED 100% / 934/934 strings", log_sha)
finding("F5", "full 934/934 0-survivor torus refutation NOT re-executed in this audit (their C11 run takes "
              "~4.5 h on 4 threads). Verified instead: CSV structural integrity (934/934 primes, M=lcm, "
              "q|p-1, trial primality + Lucas of all 4749 witnesses), 3/3 single-prime knockouts directly, "
              "8/8 progressive-lifting spot audits, log SHA + PASSED strings. Residual risk sits in the "
              "923 non-spot multi-prime rows.")

# E17: certificate JSON internal consistency
cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
body = {k: v for k, v in cert.items() if k != "sha256_certificate"}
recomputed = hashlib.sha256(json.dumps(body, sort_keys=True).encode("utf-8")).hexdigest()
check(recomputed == cert.get("sha256_certificate") == CERT_SHA_CLAIM, "E17",
      "cert internal SHA-256 (canonical body hash) recomputes to a8740585...", recomputed)
file_sha = sha256_file(CERT_PATH)
finding("F1", "cert FILE SHA-256 (%s) differs from internal sha256_certificate field (%s) — by design: "
              "internal field = SHA-256 of canonical JSON body excluding the hash key; recomputation matches exactly."
              % (file_sha[:16], CERT_SHA_CLAIM[:16]))

p4c = cert["pillar_4_finite_registry_7_to_7351"]
ok_cert_p4 = (p4c["csv_sha256"] == csv_sha and p4c["verified_primes_count"] == 934
              and p4c["total_witness_entries"] == 4752 and p4c["distinct_witness_primes"] == 4749
              and p4c["min_witness_prime"] == 23 and p4c["max_witness_prime"] == 5248816753
              and p4c["max_witness_isqrt"] == 72448 and p4c["max_torus_modulus_M"] == 7281414000
              and p4c["num_primes_histogram"] == {str(k): v for k, v in CERT_HIST.items()}
              and p4c["single_prime_closed_exponents_direct_verified"] == [
                  {"q": 47, "p": 659, "ord_p_12": 7}, {"q": 353, "p": 4943, "ord_p_12": 7},
                  {"q": 3061, "p": 477517, "ord_p_12": 13}])
check(ok_cert_p4, "E18", "cert pillar_4 fields match independently computed registry values")

p3c = cert["pillar_3_analytical_bound_K0_7367"]
at = p3c["at_q_7369"]
ok_cert_p3 = (p3c["threshold_K0"] == 7367 and p3c["largest_finite_prime"] == 7351
              and p3c["smallest_analytic_prime"] == 7369
              and p3c["exact_switch_points"]["laurent_H_crosses_10_between"] == [18715, 18716]
              and p3c["exact_switch_points"]["bugeaud_c1_crosses_4ln12_between"] == [11285, 11286]
              and p3c["exact_switch_points"]["bugeaud_c_ge_2_large_q_threshold"] == 226726090
              and at["sum_general_c1_exact_12d"] == "0.999614744616"
              and at["sum_general_c_ge_2_exact_12d"] == "0.995274959944"
              and at["laurent_m_opt"] == 10)
check(ok_cert_p3, "E19", "cert pillar_3 fields match (K0=7367, switch points, 12-digit sums, m_opt=10)")
# numeric tolerance comparison of rounded cert values vs my brackets
def close_to(certval, br, tol=Fraction(1, 10 ** 6)):
    return abs(br.mid() - Fraction(certval)) <= tol + br.width()

ok_num = (close_to(Fraction(849892, 10 ** 6), th0) and close_to(Fraction(149723, 10 ** 6), be1)
          and close_to(Fraction(145383, 10 ** 6), be2) and close_to(Fraction(850027, 10 ** 6), th0 + b5))
check(ok_num, "E20", "cert at_q_7369 rounded values within 1e-6 of my rigorous brackets "
      "(theta 0.849892, beta1 0.149723, beta2 0.145383, branch5 0.850027)")

# E21: README-04 string claims
readme = README04.read_text(encoding="utf-8")
check(CERT_SHA_CLAIM in readme and CSV_SHA_CLAIM in readme and LOG_SHA_CLAIM in readme,
      "E21", "README-04 contains cert/CSV/log SHA-256 claims matching actual files")

# ============================================================================
# SECTION F — PDF vs repo discrepancy audit
# ============================================================================
emit("== SECTION F: PDF vs repo discrepancy audit ==")
repo_pdf_sha = sha256_file(REPO_PDF)
if DL_PDF.exists():
    dl_sha = sha256_file(DL_PDF)
    check(dl_sha == repo_pdf_sha == PDF_SHA_CLAIM, "F01",
          "Downloads PDF byte-identical to repo PDF (SHA-256 %s)" % PDF_SHA_CLAIM[:16],
          "dl=%s repo=%s" % (dl_sha[:16], repo_pdf_sha[:16]))
else:
    check(False, "F01", "Downloads PDF missing")
    dl_sha = "MISSING"

pdf_txt = PDF_TXT.read_text(encoding="utf-8") if PDF_TXT.exists() else ""
tex_txt = TEX_PATH.read_text(encoding="utf-8")


def norm(s):
    for ch in " \t\n\r\\,{}_$^":
        s = s.replace(ch, "")
    return s


pdf_n = norm(pdf_txt)
tex_n = norm(tex_txt)
readme_n = norm(readme)
cert_n = norm(json.dumps(cert, sort_keys=True))

CORE_TOKENS = ["7367", "7369", "7351", "934", "4749", "4752", "6344", "5832", "512",
               "18715", "18716", "11285", "11286", "226726090", "0.849892", "0.149723",
               "0.145384", "0.999615", "0.850028", "0.000136", "659", "4943", "477517",
               "20369233", "217312", "7281414000", "5248816753", "72448",
               "e3d4139b8655ded6", "a87405852c0fb0e3", "16358.69"]
missing = []
for t in CORE_TOKENS:
    in_pdf = t in pdf_n
    in_tex = t in tex_n
    if not (in_pdf and in_tex):
        missing.append((t, in_pdf, in_tex))
check(len(missing) == 0, "F02", "all %d core claim tokens present in BOTH pdf-text and .tex (normalized)"
      % len(CORE_TOKENS),
      "missing=%s" % json.dumps(missing) if missing else "PDF/tex/readme/cert consistent")

# F03: pdftotext superscript-flattening artifact (12^7 -> "127")
art = ("12^7" in tex_txt) and ("127" in pdf_txt)
check(art, "F03", "pdftotext superscript artifact confirmed: tex '12^7-1' renders as '127 - 1' in text layer "
      "(extraction artifact, NOT a source defect; identities verified exact in E13)")
finding("F3", "raw pdftotext flattens superscripts (12^7 -> '127', 12^13 -> '1213'); PDF-vs-tex text diffs "
              "must normalize this. Underlying PDFs are byte-identical (F01) and all Remark-1 identities are exact (E13).")

# F04: no Lean files despite repo metadata advertising Lean 4
lean_files = list(REPO_ROOT.rglob("*.lean"))
check(len(lean_files) == 0, "F04", "no .lean files in repo tree (metadata advertises Lean 4)")
finding("F7", "repo description advertises 'Python, LaTeX, Lean 4' but the tree contains ZERO .lean files; "
              "the author's Lean 4 work lives in the separate round-square repo (SOP-10 inventory).")

# F05: verifier source vs paper — switch-point convention (cross-ref D15/D16)
verifier_src = (P04 / "duodecimal_all_powers_digit_sum4_verifier.py").read_text(encoding="utf-8")
has_q_version = "D(11286) / LN13_D" in verifier_src
check(has_q_version, "F05", "repo verifier uses q-version switch asserts (11286/11287) vs paper (q+1)-version "
      "(11285/11286) — cross-referenced in finding F2")

# ============================================================================
# SUMMARY
# ============================================================================
emit("== SUMMARY ==")
emit("checks_total=%d passed=%d failed=%d findings=%d" % (NCHECK, NPASS, NFAIL, len(FINDINGS)))
if NFAIL:
    emit("failed_ids=%s" % json.dumps(FAILED_IDS))
    emit("RESULT: AUDIT FAIL")
else:
    emit("RESULT: AUDIT PASS")
for fid in FINDINGS:
    emit("finding_registered=%s" % fid)

sys.stdout.write("\n".join(OUT) + "\n")
sys.exit(1 if NFAIL else 0)
