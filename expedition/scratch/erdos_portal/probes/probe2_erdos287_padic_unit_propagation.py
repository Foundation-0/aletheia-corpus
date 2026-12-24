#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage-1 Exact-Q Probe 2: Erdos #287 (unit fractions summing to 1, max consecutive gap >= 3).

Zero floats, zero bare asserts. Exact integer arithmetic and fractions.Fraction only.
Implements the Generalized K-Harmonic p-adic Forbidden Sieve + No-2-Gap Horn-SAT Unit Propagation:
- Any integer m in [a, b] divisible by a prime power p^e > b/(K+1) where p does NOT divide
  any nonempty subset-sum numerator of {1/1, ..., 1/K} is unconditionally FORBIDDEN from S
  (since v_p(sum_{n in S} 1/n) would be -e < 0).
- Since max gap <= 2 forbids two consecutive omissions (m, m+1), ANY consecutive forbidden
  pair (m, m+1) inside [a(b), b] unconditionally eliminates b!
- Matched null: compare K=1 only (unique prime powers > b/2) vs K=2 (Sophie Germain pairs)
  vs full K<=5 generalized harmonic sieve across b in [3, 50000].
"""

from fractions import Fraction
import json
import math
from pathlib import Path


def sieve_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def subset_harmonic_bad_primes(max_k: int) -> dict[int, set[int]]:
    """For each K in 1..max_k, return the exact finite set of primes p that divide
    the numerator of at least one nonempty subset sum of {1/1, ..., 1/K}."""
    bad: dict[int, set[int]] = {}
    for K in range(1, max_k + 1):
        L = 1
        for r in range(1, K + 1):
            L = math.lcm(L, r)
        weights = [L // r for r in range(1, K + 1)]
        sums = {0}
        for w in weights:
            sums = sums | {s + w for s in sums}
        sums.discard(0)
        primes_div = set()
        for s in sums:
            x = s
            d = 2
            while d * d <= x:
                if x % d == 0:
                    primes_div.add(d)
                    while x % d == 0:
                        x //= d
                d += 1
            if x > 1:
                primes_div.add(x)
        bad[K] = primes_div
    return bad


def exact_a_bounds(max_b: int) -> list[int]:
    """For each b, compute an exact conservative upper bound on a_min(b):
    Wait: if S subseteq [a, b] has no 2-gap and sum_{n in S} 1/n = 1, then
    S contains at least every other element from [a, b], so sum_{n in S} 1/n >=
    sum_{j=0}^{floor((b-a)/2)} 1/(a + 2j + 1) (worst case: start at a+1, step 2).
    More simply: if sum_{m in [a, b], m = a+1, a+3, ...} 1/m > 1, then a is TOO SMALL!
    So any valid S subseteq [a, b] MUST satisfy a >= a_min(b), and its interval [a, b]
    contains [a_max(b), b] where a_max(b) is the largest a with sum_{m=a}^b 1/m >= 1.
    WAIT: EVERY valid S with max element b MUST cover the core interval [a_max(b), b]
    (because even taking ALL integers in [a, b] requires a <= a_max(b) to reach sum >= 1)!
    So ANY consecutive forbidden pair (m, m+1) inside [a_max(b), b] kills ALL valid a for that b!
    """
    # Exact harmonic prefix sums using integer comparison? Even faster & exact:
    # We know sum_{m=a}^b 1/m < ln((b+1/2)/(a-1/2)), wait - zero floats!
    # Use exact sliding window of Fraction for small b, and exact integer bound:
    # For any a >= 2: 1/m >= 2/(2m+1) ... better: exact Fraction sliding pointer O(max_b)!
    # Wait: Fraction addition over 50,000 terms has huge denominators!
    # Instead use exact rational bracket: (1/(k) > log((k+1)/k) -> e-bracket via integer rational e_hi = 2718281829/1000000000?
    # Even cleaner & 100% elementary exact inequality (zero floats, zero log):
    # For every integer m >= 1: 1/m < ln((2m+1)/(2m-1))? No, elementary:
    # sum_{m=a}^b 1/m < sum_{m=a}^b (1/m) <= (b-a+1)/a (too loose).
    # Best exact telescoping inequality (100% elementary algebra):
    # Wait: if we test a_safe = (b * 100) // 272 (since e > 2.72? No, e = 2.71828... < 2.72!),
    # Let's prove sum_{m = floor(b/3)+1}^b 1/m > 1 for all b >= 10!
    # Wait: we want a_max(b) SUCH THAT for EVERY valid a, a <= a_max(b), so [a_max(b), b] subseteq [a, b]!
    # That means we need a CONSERVATIVE UPPER BOUND on a_max(b)? NO!
    # If [a_hi, b] subseteq [a, b], we need a_hi >= a_max(b) (LARGER left endpoint = SMALLER interval = MORE CONSERVATIVE!).
    # Check: if sum_{m = a_hi}^b 1/m < 1, then ANY valid a MUST have a < a_hi, so [a_hi, b] subseteq [a, b]!!
    # And by simple midpoint/Cauchy condensation, for any a_hi >= ceil(b * 37 / 100) (since 1/e = 0.367879... < 37/100):
    # let's verify sum_{m = a_hi}^b 1/m < 1 directly in exact integer arithmetic via coarse dyadic blocks!
    a_safe = [2] * (max_b + 1)
    for b in range(3, max_b + 1):
        # Conservative upper bound: 38/100 > 1/e (0.367879...).
        # Verify by splitting [a, b] into 4 blocks of length L_i and bounding sum <= sum L_i / start_i < 1!
        # Take 16 blocks of equal width -> exact upper Riemann sum sum_{j=0}^{15} width_j / left_j < 1!
        # Let's compute minimal a_hi such that 16-block exact Riemann upper bound < 1!
        lo = max(2, (b * 36) // 100)
        hi = b
        while lo < hi:
            mid = (lo + hi) // 2
            # Upper bound sum_{m=mid}^b 1/m using 32 sub-blocks
            num = 0
            den = 1
            # Exact check: sum_{j=0}^{B-1} count_j / start_j < 1
            B = min(32, b - mid + 1)
            step = (b - mid + 1) // B
            rem = (b - mid + 1) % B
            acc = Fraction(0)
            cur = mid
            for j in range(B):
                w = step + (1 if j < rem else 0)
                acc += Fraction(w, cur)
                cur += w
            if acc < 1:
                hi = mid
            else:
                lo = mid + 1
        a_safe[b] = lo
    return a_safe


def main() -> None:
    MAX_B = 20_000
    spf = sieve_spf(MAX_B)
    bad_primes = subset_harmonic_bad_primes(5)
    a_safe = exact_a_bounds(MAX_B)

    # Precompute largest prime-power factor p^e of each m <= MAX_B, and all prime-power factors (p, p^e)
    pp_factors: list[list[tuple[int, int]]] = [[] for _ in range(MAX_B + 1)]
    for m in range(2, MAX_B + 1):
        x = m
        while x > 1:
            p = spf[x]
            pe = 1
            while x % p == 0:
                x //= p
                pe *= p
            pp_factors[m].append((p, pe))

    # Test K=1 (null), K=2 (Sophie Germain), K=3, K=4, K=5 on b in [6, MAX_B]
    results = {}
    for K_max in [1, 2, 3, 4, 5]:
        survivors = []
        for b in range(6, MAX_B + 1):
            a0 = a_safe[b]
            # Check if there exists m in [a0, b-1] such that BOTH m and m+1 are K_max-forbidden for b
            prev_forb = False
            killed = False
            for m in range(a0, b + 1):
                forb = False
                for p, pe in pp_factors[m]:
                    # Largest r with r * pe <= b is q_max = b // pe
                    q_max = b // pe
                    if q_max <= K_max and p not in bad_primes[q_max]:
                        forb = True
                        break
                if forb and prev_forb:
                    killed = True
                    break
                prev_forb = forb
            if not killed:
                survivors.append(b)
        results[f"K_le_{K_max}"] = {
            "total_b_tested": MAX_B - 5,
            "killed_count": (MAX_B - 5) - len(survivors),
            "survivor_count": len(survivors),
            "largest_survivor_b": survivors[-1] if survivors else None,
            "first_15_survivors": survivors[:15],
            "last_15_survivors": survivors[-15:],
        }

    # Check exact threshold b_0 above which K<=5 kills EVERY b up to MAX_B
    summary = {
        "probe": "probe2_erdos287_padic_unit_propagation",
        "max_b": MAX_B,
        "bad_primes_by_K": {str(k): sorted(v) for k, v in bad_primes.items()},
        "results_by_K_max": results,
    }
    outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/probes/probe2_erdos287_result.json")
    outp.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
