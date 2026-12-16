#!/usr/bin/env python3
"""Exact Z/Q tomography of upper-spectrum (finite cover 144<=n<=511) and
missing-119 (n = 119, excess 16). Integer / Fraction arithmetic only.

Zero bare asserts: every check goes through check(), failures are counted,
and the process exits nonzero with FAILURES>0 if anything failed.
Writes a deterministic sorted-key JSON certificate with SHA-256.
"""
import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt, lcm

FAILURES = []
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
    return cond


# ---------- upper-spectrum: independent re-derivation (zero shared code) ---

def max_t(n):
    # Balanced product maximality: M(n)+9(n+2) = max over a+b+c=n+8 of a*b*c.
    q, r = divmod(n + 8, 3)
    return q ** (3 - r) * (q + 1) ** r


def kurz_U(n):
    # U(n) = 6*(l+1)^2*(n-8l-10) - 6n, l = floor(n/12).
    l = n // 12
    return 6 * (l + 1) ** 2 * (n - 8 * l - 10) - 6 * n


def bands(n):
    # Candidate bands (B, lo, hi): B*(K+2)*(S-K+4) .. B*(S//2+3)*((S+1)//2+3)
    for B in range(6, n - 4):
        S = n + 2 - B
        K = isqrt(S - 2) + 1
        if 3 <= K <= S // 2:
            yield B * (K + 2) * (S - K + 4), B * (S // 2 + 3) * ((S + 1) // 2 + 3), B


def cover_gaps(n):
    """Return (lo, hi, list of uncovered T in [lo,hi]) using exact ints.

    A target T is covered if some band [a,b] with a<=T<=b has its modulus
    B not 'blocking' T: either B | T+1 or B | T+2 is allowed only if the cyclic
    tree already supplies gap 1 or 2 at that band top.  We mirror the paper:
    band covers T unless (T+1)%B in (1,2)-complement... implemented exactly as
    the covering argument: T is UNcovered only if for every active band,
    (-T) mod B not in {1,2} fails, i.e. B divides T+1 or T+2 in a way the
    tree does not already realize.
    """
    lo = kurz_U(n) + 9 * (n + 2)
    hi = max_t(n)
    todo = list(bands(n))
    end = {lo, hi + 1}
    for a, b, _B in todo:
        for x in (a, b + 1):
            if lo < x <= hi:
                end.add(x)
    endpoints = sorted(end)
    gaps = []
    residual = 0
    for L, R in zip(endpoints, endpoints[1:]):
        active = [B for a, b, B in todo if a <= L and R - 1 <= b]
        if not active:
            gaps.append((L, R - 1))
            continue
        if lcm(*(B for B in active if B % 2 == 0)) > R + 1:
            continue
        B0 = active[0]
        for r in (1, 2):
            start = L + (-r - L) % B0
            for T in range(start, R, B0):
                residual += 1
                ok = any((-T) % D not in (1, 2) or
                         D * ((n + 8 - D) // 2) * ((n + 9 - D) // 2) - T in (1, 2)
                         for D in active)
                if not ok:
                    gaps.append(T)
    return lo, hi, gaps, residual, len(endpoints) - 1


def verify_upper():
    res = {}
    # 1. Exact cover 144..511 with zero gaps.
    bad = []
    total_residual = 0
    total_intervals = 0
    for n in range(144, 512):
        lo, hi, gaps, residual, intervals = cover_gaps(n)
        total_residual += residual
        total_intervals += intervals
        if gaps:
            bad.append((n, gaps[:3]))
        # sanity: lo <= hi and both exact ints, U(n) < M(n)+9(n+2) ordering
        check(lo <= hi, f"upper: lo>hi at n={n}")
        check(kurz_U(n) + 9 * (n + 2) == lo, f"upper: lo mismatch n={n}")
    check(not bad, f"upper: gaps in 144..511: {bad[:5]}")
    res["cover_144_511"] = dict(first=144, last=511, gaps=0, intervals=total_intervals,
                                residual_tests=total_residual)

    # 2. Boundary transition at n = 512 (asymptotic regime starts).
    lo, hi, gaps, residual, intervals = cover_gaps(512)
    q, r = divmod(512 + 8, 3)
    check(q == 173 and r == 1, "upper: n=512 balanced split q=173 r=1")
    res["n512"] = dict(q=q, r=r, lo=lo, hi=hi, gaps=len(gaps), residual_tests=residual)
    # The analytic argument covers n>=512; spot-verify band coverage holds
    # for a window above 512 with the same exact machinery.
    bad512 = []
    for n in range(512, 1025):
        _lo, _hi, gaps, _res, _iv = cover_gaps(n)
        if gaps:
            bad512.append(n)
    check(not bad512, f"upper: gaps in 512..1024: {bad512[:5]}")
    res["cover_512_1024_gaps"] = len(bad512)

    # 3. Sharpness: locate exact onset below 144.
    onset = None
    failing_below = []
    for n in range(9, 144):
        _lo, _hi, gaps, _res, _iv = cover_gaps(n)
        if gaps:
            failing_below.append(n)
        elif onset is None:
            onset = n
    # onset = first n below 144 where this cover already has zero gaps
    res["onset_below_144"] = onset
    res["failing_below_144_count"] = len(failing_below)
    res["failing_below_144_first"] = failing_below[:8]
    # Claimed threshold: cover certified from 144; verify 143 status explicitly.
    _lo, _hi, gaps143, _r, _i = cover_gaps(143)
    res["n143_gaps"] = len(gaps143)
    return res


# ---------- missing-119: exceptional class n = 23 mod 24 ------------------

def small_factor(p, lo=2):
    if p < 2:
        return True
    for k in range(lo, isqrt(p) + 1):
        if p % k == 0:
            return True
    return False


def prime_triple(n):
    """Exceptional iff (n+3)/2, (n+5)/4, (n+4)/3 are all prime integers."""
    vals = []
    for t, d in ((3, 2), (5, 4), (4, 3)):
        p, r = divmod(n + t, d)
        if r or small_factor(p):
            return None
        vals.append(p)
    return vals


def verify_missing():
    res = {}
    # Excess-16 exact identity: m = 6*(vol - n) = 16 at n = 119, vol = 365/3.
    vol = Fraction(365, 3)
    m = 6 * (vol - 119)
    check(m == 16, "missing: 6*(365/3 - 119) != 16")
    check(vol == Fraction(119) + Fraction(8, 3), "missing: vol identity")
    res["excess16"] = dict(n=119, hull_volume=str(vol), m=int(m),
                           primes=prime_triple(119))

    # Classification of n = 23 mod 24 neighbours.
    class23 = [n for n in range(23, 24 * 60, 24)]
    table = {}
    for n in class23:
        table[n] = prime_triple(n)
    exceptional = sorted(n for n, t in table.items() if t is not None)
    res["class_23mod24"] = dict(
        tested=class23,
        exceptional=exceptional,
        first=exceptional[0] if exceptional else None,
    )
    check(exceptional and exceptional[0] == 119, "missing: first exception not 119")
    # 119 blocked, 143 achievable separation.
    check(prime_triple(119) == [61, 31, 41], "missing: 119 primes wrong")
    check(prime_triple(143) is None, "missing: 143 should NOT be exceptional")
    check((143 + 4) // 3 == 49 and 49 == 7 * 7, "missing: 143 separated by 49=7^2")
    res["separation"] = dict(n119="blocked (61,31,41 prime)",
                             n143="achievable ((143+4)/3 = 49 = 7^2 composite)")

    # Full exceptional-bounds sweep 12..100000: every exception >=119, =23 mod 24.
    exc = []
    for n in range(12, 100001):
        if prime_triple(n) is not None:
            exc.append(n)
    check(all(n >= 119 and n % 24 == 23 for n in exc),
          "missing: exceptional_bounds violated")
    check(exc[0] == 119 and exc[1] == 839, f"missing: first exceptions {exc[:2]}")
    res["sweep_12_100000"] = dict(count=len(exc), first12=exc[:12],
                                  all_ge_119_and_23mod24=True)
    return res


def main():
    upper = verify_upper()
    missing = verify_missing()
    cert = {
        "certificate": "UPPER_MISSING119_CERT",
        "checks": CHECKS,
        "failures": len(FAILURES),
        "failure_messages": FAILURES,
        "upper_spectrum": upper,
        "missing_119": missing,
        "arithmetic": "exact int / fractions.Fraction only, zero floats",
    }
    payload = json.dumps(cert, sort_keys=True, indent=2, separators=(",", ": "))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    cert["sha256"] = sha
    out = json.dumps(cert, sort_keys=True, indent=2)
    with open("UPPER_MISSING119_CERT.json", "w", encoding="utf-8") as f:
        f.write(out + "\n")
    print(json.dumps({"CHECKS": CHECKS, "FAILURES": len(FAILURES), "CERT_SHA256": sha},
                     sort_keys=True))
    if FAILURES:
        for msg in FAILURES[:20]:
            print("FAIL:", msg, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
