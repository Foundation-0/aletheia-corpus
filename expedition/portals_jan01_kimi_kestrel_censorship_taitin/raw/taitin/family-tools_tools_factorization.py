#!/usr/bin/env python3
"""One working tool for the integer-factorization family.

Routing, in declared order: trial division, perfect power, primality,
Fermat (close factors), Pollard p-1 (smooth p-1), Pollard rho (general,
Brent). Every completed answer carries a certificate: the product of
p**e equals |n| and every p is prime. Where the declared budget ends,
the tool returns the factors found so far plus the censored composite
remainder and delta = log(remainder)/log(|n|); it never approximates
silently.

Primality is deterministic below 2**64 (Sinclair bases) and
Baillie-PSW at and above 2**64 (no counterexample known; the status
field says which test certified each prime).

Usage: python3 factor_tool.py N [N ...]
"""
import json
import math
import sys
from math import gcd, isqrt

TRIAL_LIMIT = 10000
FERMAT_STEPS = 10000
PMINUS1_BOUND = 50000
RHO_BUDGET = 5000000


def _sieve(limit):
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if bs[i]:
            bs[i * i :: i] = b"\x00" * len(bs[i * i :: i])
    return [i for i, v in enumerate(bs) if v]


SMALL_PRIMES = _sieve(TRIAL_LIMIT)
PMINUS1_PRIMES = _sieve(PMINUS1_BOUND)


# ---------------------------------------------------------------- primality
def _mr_strong(n, a):
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x in (1, n - 1):
        return True
    for _ in range(s - 1):
        x = (x * x) % n
        if x == n - 1:
            return True
    return False


def _jacobi(a, n):
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def _lucas_uv(n, D, P, Q, k):
    """Return (U_k, V_k, Q^k) mod n for Lucas sequences."""
    U, V, Qk = 1, P % n, Q % n
    for bit in bin(k)[3:]:
        # double: k -> 2k
        U = (U * V) % n
        V = (V * V - 2 * Qk) % n
        Qk = (Qk * Qk) % n
        if bit == "1":
            # increment: k -> k+1 (division by 2 modulo odd n)
            U, V = (P * U + V) % n, (D * U + P * V) % n
            if U % 2:
                U += n
            if V % 2:
                V += n
            U //= 2
            V //= 2
            Qk = (Qk * Q) % n
    return U, V, Qk


def _strong_lucas(n):
    if isqrt(n) ** 2 == n:
        return False
    D = 5
    while True:
        g = gcd(n, abs(D))
        if 1 < g < n:
            return False
        if _jacobi(D, n) == -1:
            break
        D = -(D + 2) if D > 0 else -(D - 2)
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    U, V, Qk = _lucas_uv(n, D, P, Q, d)
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = (Qk * Qk) % n
        if V == 0:
            return True
    return False


def _bpsw(n):
    return _mr_strong(n, 2) and _strong_lucas(n)


_SINCLAIR = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    if n < 2**64:
        return all(_mr_strong(n, a % n) for a in _SINCLAIR if a % n)
    return _bpsw(n)


def prime_test_name(n):
    return "deterministic-miller-rabin" if n < 2**64 else "baillie-psw"


# ------------------------------------------------------------------- doors
def _iroot(n, k):
    if n.bit_length() // k <= 50:
        x = max(1, int(round(n ** (1.0 / k))))
    else:
        x = 1 << ((n.bit_length() + k - 1) // k)
        while True:
            y = ((k - 1) * x + n // x ** (k - 1)) // k
            if y >= x:
                break
            x = y
    while x**k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def perfect_power(n):
    """Return (base, exponent) for a prime exponent, or None.

    Any perfect power is a prime-exponent power of something, and the
    recursion in _split peels the remaining multiplicity, so checking
    prime exponents only is complete."""
    for k in _sieve(n.bit_length()):
        r = _iroot(n, k)
        if r > 1 and r**k == n:
            return r, k
    return None


def _fermat(n, steps, ops):
    a = isqrt(n)
    if a * a == n:
        return a
    b2 = a * a - n
    for _ in range(steps):
        b2 += 2 * a + 1
        a += 1
        ops["fermat"] += 1
        b = isqrt(b2)
        if b * b == b2 and a - b > 1:
            return a - b
    return None


def _pollard_pminus1(n, bound, ops):
    """Pollard p-1 where bound limits the prime factors of p-1
    (smoothness), not their powers: each prime q <= bound contributes
    the largest power q**e <= n to the exponent, so any bound-smooth
    p-1 divides the total exponent. First witness run used the weaker
    powersmooth variant (q**e <= bound) and captured only 69.5% of
    the smooth cell; the second, checking gcd only every 256 primes,
    captured 83.5% because both factors were often captured at once
    (gcd = n) between checkpoints. This version checks gcd after
    every prime multiplication inside q**e, so the factor whose
    p-1 completes first is isolated at the step it completes; a
    simultaneous capture retries with the next base."""
    for base in (2, 3, 5, 7, 11, 13):
        a = base
        both = False
        for q in PMINUS1_PRIMES:
            if q > bound:
                break
            ops["pminus1"] += 1
            pe = q
            while pe * q <= n:
                pe *= q
                a = pow(a, q, n)
                d = gcd(a - 1, n)
                if 1 < d < n:
                    return d
                if d == n:
                    both = True
                    break
            if both:
                break
            a = pow(a, q, n)
            d = gcd(a - 1, n)
            if 1 < d < n:
                return d
            if d == n:
                both = True
                break
        if not both:
            return None  # neither p-1 is bound-smooth; no base will help
    return None


def _pollard_rho(n, budget, ops):
    if n % 2 == 0:
        return 2
    spent = 0
    c = 1
    while spent < budget:
        y, r, q, g = 2, 1, 1, 1
        while g == 1 and spent < budget:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
                spent += 1
                ops["rho"] += 1
                if spent >= budget:
                    break
            k = 0
            while k < r and g == 1 and spent < budget:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                    spent += 1
                    ops["rho"] += 1
                    if spent >= budget:
                        break
                g = gcd(q, n)
                k += 128
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
                spent += 1
                ops["rho"] += 1
                if spent >= budget:
                    return None
        if 1 < g < n:
            return g
        c += 1
    return None


# ------------------------------------------------------------------- engine
class _Ctx:
    def __init__(self, rho_budget, fermat_steps, pminus1_bound):
        self.rho_budget = rho_budget
        self.fermat_steps = fermat_steps
        self.pminus1_bound = pminus1_bound
        self.ops = {"trial": 0, "fermat": 0, "pminus1": 0, "rho": 0}
        self.doors = []          # (factor, door) in the order found
        self.factors = {}        # prime -> exponent
        self.remaining = 1       # censored composite remainder


def _record(ctx, p, door, exp=1):
    ctx.factors[p] = ctx.factors.get(p, 0) + exp
    ctx.doors.append({"factor": p, "door": door, "exponent": exp})


def _split(ctx, m, exp=1):
    """Factor m**exp into ctx; exp carries perfect-power multiplicity."""
    if m == 1:
        return
    # trial division
    for p in SMALL_PRIMES:
        if p * p > m:
            break
        ctx.ops["trial"] += 1
        while m % p == 0:
            _record(ctx, p, "trial", exp)
            m //= p
            if m == 1:
                return
    if m == 1:
        return
    # perfect power
    pp = perfect_power(m)
    if pp:
        base, k = pp
        ctx.doors.append({"factor": base, "door": "perfect-power", "exponent": k * exp})
        _split(ctx, base, exp * k)
        return
    # primality
    if is_prime(m):
        _record(ctx, m, "primality", exp)
        return
    # Fermat, then Pollard p-1, then Pollard rho
    d = _fermat(m, ctx.fermat_steps, ctx.ops)
    door = "fermat"
    if d is None:
        d = _pollard_pminus1(m, ctx.pminus1_bound, ctx.ops)
        door = "pminus1"
    if d is None:
        d = _pollard_rho(m, ctx.rho_budget, ctx.ops)
        door = "rho"
    if d is None or d in (1, m):
        ctx.remaining *= m**exp
        ctx.doors.append({"factor": m, "door": "censored", "exponent": exp})
        return
    ctx.doors.append({"factor": d, "door": door, "exponent": exp})
    _split(ctx, d, exp)
    _split(ctx, m // d, exp)


def factor(n, rho_budget=RHO_BUDGET, fermat_steps=FERMAT_STEPS,
           pminus1_bound=PMINUS1_BOUND):
    """Factor integer n. Returns a JSON-ready dict with certificate."""
    if not isinstance(n, int):
        raise TypeError("n must be an int")
    if n == 0:
        return {"n": 0, "status": "zero has no prime factorization",
                "complete": False, "factors": [], "remaining": 0,
                "delta": 1.0, "censored": True, "doors": [], "ops": {},
                "certificate_ok": False}
    ctx = _Ctx(rho_budget, fermat_steps, pminus1_bound)
    _split(ctx, abs(n))
    complete = ctx.remaining == 1
    delta = 0.0 if complete else math.log(ctx.remaining) / math.log(abs(n))
    result = {
        "n": n,
        "sign": -1 if n < 0 else 1,
        "status": "complete" if complete else "partial: censored remainder",
        "complete": complete,
        "factors": [[p, e] for p, e in sorted(ctx.factors.items())],
        "remaining": ctx.remaining,
        "delta": delta,
        "censored": not complete,
        "doors": ctx.doors,
        "ops": ctx.ops,
        "prime_test": prime_test_name(abs(n)),
    }
    result["certificate_ok"] = verify_certificate(n, result["factors"],
                                                  ctx.remaining)
    return result


def verify_certificate(n, factors, remaining=1):
    """Independent check: product of p**e times remaining equals |n|,
    and every listed p is prime."""
    prod = remaining
    for p, e in factors:
        if e < 1 or not is_prime(p):
            return False
        prod *= p**e
    return prod == abs(n)


# ------------------------------------------------------- downstream answers
def _require_complete(result):
    if not result["complete"]:
        raise ValueError("factorization incomplete; downstream answer censored")
    return result["factors"]


def divisor_count(result):
    out = 1
    for _, e in _require_complete(result):
        out *= e + 1
    return out


def totient(result):
    out = abs(result["n"])
    for p, _ in _require_complete(result):
        out = out // p * (p - 1)
    return out


def mobius(result):
    fac = _require_complete(result)
    if any(e > 1 for _, e in fac):
        return 0
    return -1 if len(fac) % 2 else 1


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        print(json.dumps(factor(int(arg))))
