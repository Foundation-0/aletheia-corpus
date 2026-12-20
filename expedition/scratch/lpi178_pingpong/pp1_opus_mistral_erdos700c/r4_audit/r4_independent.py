"""Round-4 independent audit verifier (Model B).

Deliberately shares NO code with verify_binomial_gcd.py:
- exact binomials via math.comb and an incremental recurrence (no Legendre
  digit-sum valuations anywhere);
- gcd taken directly on the big integers;
- six-prime products enumerated with itertools.combinations.

Every staged claim is re-derived here from scratch.
"""
import sys
from math import comb, gcd, isqrt
from itertools import combinations

FAILS = []


def check(name, ok, detail):
    print(("PASS " if ok else "FAIL ") + name + ": " + detail)
    if not ok:
        FAILS.append(name)


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def primes_upto(m):
    sieve = bytearray([1]) * (m + 1)
    if m >= 0:
        sieve[0] = 0
    if m >= 1:
        sieve[1] = 0
    for i in range(2, isqrt(m) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(m + 1) if sieve[i]]


def divides(d, x):
    """Nat-style divisibility: 0 divides only 0."""
    if d == 0:
        return x == 0
    return x % d == 0


# ---------------------------------------------------------------- kicker
N1 = 1500
cnt = bad = 0
for n in range(4, N1 + 1):
    fac = factor(n)
    if len(fac) < 2:
        continue
    for p, a in fac.items():
        q = p ** a
        cnt += 1
        if gcd(n, comb(n, q)) != n // q or not (1 < q <= n // 2):
            bad += 1
check("kicker_unitary", bad == 0 and cnt == 3013,
      "n<=%d, %d unitary prime powers (expect 3013), %d failures" % (N1, cnt, bad))

neg = []
for n in range(4, 200):
    fac = factor(n)
    us = [p ** a for p, a in fac.items()]
    for i in range(len(us)):
        for j in range(i + 1, len(us)):
            q = us[i] * us[j]
            if q < n and gcd(n, comb(n, q)) != n // q:
                neg.append((n, q))
check("kicker_needs_prime_power_index", len(neg) == 76 and neg[0] == (30, 6),
      "first exception (n,q)=%s, total %d below 200 (expect (30,6), 76)"
      % (neg[0] if neg else None, len(neg)))

# ------------------------------------------------- lemma brute force (Lean statements)
bad = 0
tot = 0
for n in range(0, 301):
    for k in range(1, n + 6):
        tot += 1
        d = n // gcd(n, k) if n or k else 0
        if n == 0:
            d = 0
        if not divides(d, comb(n, k)):
            bad += 1
check("lean_div_gcd_dvd_choose", bad == 0, "%d (n,k) incl n=0 and k>n, %d failures" % (tot, bad))

bad = 0
tot = 0
for n in range(1, 301):
    for k in range(1, n + 6):
        tot += 1
        c = comb(n, k)
        s = n // gcd(n, c)
        if s < 1 or gcd(n, k) % s != 0:
            bad += 1
check("lean_saving_dvd_gcd", bad == 0, "%d pairs incl k>n, %d failures" % (tot, bad))

bad = 0
tot = 0
for n in range(1, 201):
    fac = factor(n)
    for k in range(1, n + 1):
        c = comb(n, k)
        for p, a in fac.items():
            tot += 1
            if c % p != 0 and k % p ** a != 0:
                bad += 1
check("lean_pow_dvd_of_not_dvd_choose", bad == 0, "%d triples, %d failures" % (tot, bad))

bad = 0
tot = 0
for p in primes_upto(31):
    for a in range(0, 5):
        pa = p ** a
        for m in range(0, 60):
            if pa * m > 20000 or pa * m < pa:
                continue
            tot += 1
            if comb(pa * m, pa) % p != m % p:
                bad += 1
check("lean_choose_pow_mul_modEq", bad == 0, "%d (p,a,m) with p^a*m<=20000, %d failures" % (tot, bad))

bad = 0
tot = 0
for p in primes_upto(31):
    for a in range(0, 5):
        pa = p ** a
        for m in range(1, 60):
            if pa * m > 5000 or p and m % p == 0:
                continue
            tot += 1
            if gcd(pa * m, comb(pa * m, pa)) != m:
                bad += 1
check("lean_gcd_choose_unitary", bad == 0, "%d (p,a,m), %d failures" % (tot, bad))

bad = 0
tot = 0
for n in range(2, 301):
    fac = factor(n)
    ps = list(fac)
    for k in range(1, n + 1):
        c = comb(n, k)
        g = gcd(n, c)
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                p, q = ps[i], ps[j]
                tot += 1
                if c % p != 0 and c % q != 0 and (n // g) % (p * q) != 0:
                    bad += 1
check("lean_saving_of_absent_pair", bad == 0, "%d quadruples, %d failures" % (tot, bad))

# ------------------------------------- saving lemmas on all pairs n<=400 (direct comb)
N2 = 400
pairs = bad2 = bad3 = 0
for n in range(2, N2 + 1):
    fac = factor(n)
    for k in range(1, n + 1):
        c = comb(n, k)
        pairs += 1
        if gcd(n, k) % (n // gcd(n, c)) != 0:
            bad2 += 1
        for p, a in fac.items():
            if c % p != 0 and k % p ** a != 0:
                bad3 += 1
check("saving_dvd_gcd", bad2 == 0 and pairs == 80199,
      "%d pairs (expect 80199), %d failures" % (pairs, bad2))
check("absent_prime_power_divides_k", bad3 == 0, "%d pairs, %d failures" % (pairs, bad3))

# ------------------------------------------------- f(4r) = 4, direct gcd scan
bad4 = 0
rs = [r for r in primes_upto(399) if r >= 5]
for r in rs:
    n = 4 * r
    f = min(gcd(n, comb(n, k)) for k in range(2, n // 2 + 1))
    if f != 4:
        bad4 += 1
check("f_4r_equals_4", bad4 == 0 and len(rs) == 76,
      "%d primes r in [5,400) (expect 76), %d failures" % (len(rs), bad4))

# ------------------------------------- prime powers: f(p^a) = p (README claim, direct scan)
pps = []
for n in range(4, N1 + 1):
    fac = factor(n)
    if len(fac) == 1:
        p, a = next(iter(fac.items()))
        if a >= 2:
            pps.append((n, p, a))
badpp = 0
for n, p, a in pps:
    f = min(gcd(n, comb(n, k)) for k in range(2, n // 2 + 1))
    if f != p or n // f != p ** (a - 1) or p ** (a - 1) < isqrt(n):
        badpp += 1
check("prime_powers_f_equals_p", badpp == 0,
      "%d prime powers <= %d (a>=2), f=p and n/f=p^(a-1)>=sqrt(n), %d failures"
      % (len(pps), N1, badpp))

# ------------------------------------- incremental-recurrence engine (no Legendre, no Kummer)
def min_gcd_scan(n, stop_below=None):
    """Scan k=2..n//2 with the recurrence C(n,k+1)=C(n,k)*(n-k)//(k+1).

    Returns (min gcd, argmin, max saving, argmax). If stop_below is given,
    returns early as soon as gcd < stop_below (saving > n/stop_below)."""
    c = comb(n, 2)
    best_g, arg_g = gcd(n, c), 2
    best_s, arg_s = n // best_g, 2
    if stop_below is not None and best_g < stop_below:
        return best_g, arg_g, best_s, arg_s
    for k in range(3, n // 2 + 1):
        c = c * (n - k + 1) // k
        g = gcd(n, c)
        if g < best_g:
            best_g, arg_g = g, k
        s = n // g
        if s > best_s:
            best_s, arg_s = s, k
        if stop_below is not None and g < stop_below:
            return best_g, arg_g, best_s, arg_s
    return best_g, arg_g, best_s, arg_s


# six-prime products <= 275730, enumerated independently
PR = primes_upto(113)
six = [pr for pr in combinations(PR, 6) if __import__("math").prod(pr) <= 275730]
six.sort(key=lambda pr: __import__("math").prod(pr))
check("six_prime_count", len(six) == 147, "%d products of six distinct primes <= 275730 (expect 147)" % len(six))

hits = []
scanned = 0
for pr in six:
    n = __import__("math").prod(pr)
    P = pr[-1]
    g, ag, s, as_ = min_gcd_scan(n, stop_below=n // P)
    scanned += 1
    if s == P and g == n // P:
        hits.append(n)
check("six_prime_least_hit", hits == [275730],
      "%d products scanned with early exit; hits %s (expect [275730])" % (scanned, hits))

# full scan of 275730 with the incremental recurrence
g, ag, s, as_ = min_gcd_scan(275730)
check("f_275730", g == 2730 and s == 101 and as_ == 101,
      "f=%d (expect 2730), n/f=%d (expect 101), first maximising k=%d (expect 101)" % (g, s, as_))

# control: 30030 is not a hit; explicit witness k=14 by direct comb
c = comb(30030, 14)
check("control_30030_not_hit", gcd(30030, c) == 30030 // 14 and 30030 // gcd(30030, c) > 13,
      "k=14 saves %d > 13 (gcd=%d)" % (30030 // gcd(30030, c), gcd(30030, c)))

# spot check: five-prime minimum from the earlier wave
g, ag, s, as_ = min_gcd_scan(21630)
check("spot_f_21630", g == 210 and s == 103,
      "f(21630)=%d (expect 210), n/f=%d (expect 103)" % (g, s))

print("SUMMARY %d checks failed" % len(FAILS))
sys.exit(1 if FAILS else 0)
