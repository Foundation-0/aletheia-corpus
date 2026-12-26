"""SOP-27 Why-Peel test: Track 1A carry-harmonic uniform-lift primes.

Exact integer / Fraction / modular arithmetic only. No floats anywhere.

Definitions used here:
  t_k = C(2k, k) / (k * 4^(k-1)) as an exact rational number.
  B_v(s, p) = sum of t_k over 1 <= k <= (p-1)/2 with floor(s*k/p) = v.
  V(N, m, s) = sum_k C(N, k) (-4)^(N-k) C(2k, k) C(m*N + s*k, s*k),
    where the last binomial for a negative upper argument -L uses
    (-1)^(s*k) C(L-1, s*k), and is zero when s*k > L-1.
  Delta_1(s, p, m) = V(p, m, s) - V(1, m, s), an exact integer.
  P_{s,p}(m) = (Delta_1(s, p, m) / p) mod p, for integer m read mod p.
  Why-Peel identity tested on a sample grid:
    P_{s,p}(m) = sum_{v>=1} B_v(s, p) * (C_poly(m+v, v) - 1)  (mod p),
    where C_poly(m+v, v) = (m+1)(m+2)...(m+v)/v! as a polynomial in m.

Uniform-lift criterion: for s in {3, 4} and prime p >= 5 the only active
bucket is v = 1, so P_{s,p} is identically 0 mod p iff B_1(s, p) = 0 mod p.
"""
import hashlib
import json
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

CHECKS = [0]
FAILURES = [0]
HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "B1_CARRY_PRIMES_CERT.json"
M_VALUES = [-2, -1, 0, 1, 2]
FEATURE_NAMES = ["q_p(2)", "q_p(3)", "legendre(-1/p)*E_{p-3}",
                 "legendre(-3/p)*B_{p-2}(chi_{-3})",
                 "H_{floor(p/4)}", "H_{floor(p/3)}"]


def require(ok, evidence):
    CHECKS[0] += 1
    if not ok:
        FAILURES[0] += 1
        raise ValueError("FAILED: " + str(evidence))


def primes_upto(hi, lo=5):
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[0:2] = b"\x00\x00"
    n = 2
    while n * n <= hi:
        if sieve[n]:
            step = n
            start = n * n
            sieve[start:hi + 1:step] = b"\x00" * (((hi - start) // step) + 1)
        n += 1
    return [i for i in range(lo, hi + 1) if sieve[i]]


def frac_mod(x, mod):
    require(x.denominator % mod != 0, ("frac_mod_denominator", str(x), mod))
    return (x.numerator % mod) * pow(x.denominator % mod, -1, mod) % mod


def t_values(p, mod):
    """t_k mod mod for k = 1..(p-1)/2 via the exact ratio recurrence.

    t_1 = 2 and t_{k+1} / t_k = k(2k+1) / (2 (k+1)^2); every denominator
    is coprime to p (and to p^2) in the range used, so the recurrence is
    valid modulo p and modulo p^2.
    """
    top = (p - 1) // 2
    vals = []
    t = 2 % mod
    for k in range(1, top + 1):
        if k > 1:
            kk = k - 1
            t = t * (2 * kk + 1) % mod * kk % mod
            t = t * pow(2 * (kk + 1) * (kk + 1), -1, mod) % mod
        vals.append(t)
    return vals


def t_fraction(k):
    return Fraction(comb(2 * k, k), k * 4 ** (k - 1))


def buckets_mod(s, p, mod):
    """Dict v -> B_v(s, p) mod mod for active buckets v >= 1, plus counts."""
    sums = {}
    counts = {}
    vals = t_values(p, mod)
    for k in range(1, (p - 1) // 2 + 1):
        v = (s * k) // p
        if v >= 1:
            sums[v] = (sums.get(v, 0) + vals[k - 1]) % mod
            counts[v] = counts.get(v, 0) + 1
    return sums, counts


def buckets_fraction(s, p):
    sums = {}
    for k in range(1, (p - 1) // 2 + 1):
        v = (s * k) // p
        if v >= 1:
            sums[v] = sums.get(v, Fraction(0)) + t_fraction(k)
    return sums


def harmonic_mod(n, p):
    total = 0
    for k in range(1, n + 1):
        total = (total + pow(k, -1, p)) % p
    return total


def fermat_quotient(a, p):
    num = pow(a, p - 1, p * p) - 1
    require(num % p == 0, ("fermat_quotient_not_divisible", a, p))
    return (num // p) % p


def legendre(a, p):
    v = pow(a % p, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v


def factorials_mod(p):
    fact = [1] * (p + 1)
    for i in range(1, p + 1):
        fact[i] = fact[i - 1] * i % p
    invfact = [1] * (p + 1)
    invfact[p] = pow(fact[p], -1, p) if fact[p] % p else 1
    # fact[p] = 0 mod p; seed from fact[p-1] instead.
    invfact[p - 1] = pow(fact[p - 1], -1, p)
    for i in range(p - 1, 0, -1):
        invfact[i - 1] = invfact[i] * i % p
    return fact, invfact


def binom_mod(n, k, p, fact, invfact):
    if k < 0 or k > n:
        return 0
    return fact[n] * invfact[k] % p * invfact[n - k] % p


def euler_number_mod(p):
    """E_{p-3} mod p via sum_k C(2m, 2k) E_{2k} = 0 (m >= 1), E_0 = 1."""
    m_top = (p - 3) // 2
    fact, invfact = factorials_mod(p)
    evens = [0] * (m_top + 1)
    evens[0] = 1 % p
    for m in range(1, m_top + 1):
        total = 0
        for k in range(m):
            total = (total + binom_mod(2 * m, 2 * k, p, fact, invfact)
                     * evens[k]) % p
        evens[m] = (-total) % p
    return evens[m_top]


def euler_numbers_exact(upto_even_index):
    evens = [1]
    for m in range(1, upto_even_index + 1):
        total = 0
        for k in range(m):
            total += comb(2 * m, 2 * k) * evens[k]
        evens.append(-total)
    return evens


def bernoulli_mod_list(p, n_top):
    """Ordinary Bernoulli numbers B_0..B_{n_top} modulo prime p (p-integral
    range: denominators are coprime to p for indices <= p-2)."""
    fact, invfact = factorials_mod(p)
    bern = [0] * (n_top + 1)
    bern[0] = 1 % p
    for m in range(1, n_top + 1):
        total = 0
        for k in range(m):
            total = (total + binom_mod(m + 1, k, p, fact, invfact)
                     * bern[k]) % p
        bern[m] = (-total) * pow(m + 1, -1, p) % p
    return bern, fact, invfact


def generalized_bernoulli_chi_neg3_mod(p):
    """B_{p-2}(chi_{-3}) mod p, chi_{-3} the odd character modulo 3."""
    n = p - 2
    bern, fact, invfact = bernoulli_mod_list(p, n)
    inv3 = pow(3, -1, p)

    def bern_poly(x):
        total = 0
        for k in range(n + 1):
            total = (total + binom_mod(n, k, p, fact, invfact) * bern[k] % p
                     * pow(x, n - k, p)) % p
        return total

    val = (bern_poly(inv3) - bern_poly(2 * inv3 % p)) % p
    return val * pow(3, n - 1, p) % p


def bernoulli_fraction_list(n_top):
    bern = [Fraction(0)] * (n_top + 1)
    bern[0] = Fraction(1)
    for m in range(1, n_top + 1):
        total = Fraction(0)
        for k in range(m):
            total += comb(m + 1, k) * bern[k]
        bern[m] = -total / (m + 1)
    return bern


def generalized_bernoulli_chi_neg3_fraction(p):
    n = p - 2
    bern = bernoulli_fraction_list(n)

    def bern_poly(x):
        total = Fraction(0)
        for k in range(n + 1):
            total += comb(n, k) * bern[k] * x ** (n - k)
        return total

    return 3 ** (n - 1) * (bern_poly(Fraction(1, 3))
                            - bern_poly(Fraction(2, 3)))


def eval_exact_int(N, m, s):
    M = m * N
    total = 0
    for k in range(N + 1):
        t = s * k
        if M >= 0:
            bn = comb(M + t, t)
        else:
            L = -M
            if t > L - 1:
                bn = 0
            else:
                bn = (-1 if (t & 1) else 1) * comb(L - 1, t)
        total += comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) * bn
    return total


def vp_int(x, p):
    if x == 0:
        return 999
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count


def delta1_exact(s, p, m):
    return eval_exact_int(p, m, s) - eval_exact_int(1, m, s)


def gen_binom_poly(m, v):
    """Polynomial binomial (m+v choose v) at integer m, exact Fraction."""
    num = 1
    for i in range(1, v + 1):
        num *= (m + i)
    den = 1
    for i in range(1, v + 1):
        den *= i
    return Fraction(num, den)


def peel_value_fraction(s, p, m):
    total = Fraction(0)
    for v, bv in buckets_fraction(s, p).items():
        total += bv * (gen_binom_poly(m, v) - 1)
    return total


def coeff_residue(c, p):
    return (c.numerator % p) * pow(c.denominator % p, -1, p) % p


def mitm_identity_search(rows, target_key, coeff_values):
    """Bounded exact search: target = sum_j c_j * feature_j (mod p) for
    every row prime p, with each c_j in coeff_values. Meet-in-the-middle
    over the first half / second half of features, keyed by CRT of the
    residues modulo the first seven row primes. Returns a list of
    coefficient tuples (as Fractions) verified against every row."""
    test = rows[:7]
    moduli = [r["p"] for r in test]
    big_m = 1
    for mod_i in moduli:
        big_m *= mod_i
    basis = []
    for mod_i in moduli:
        mi = big_m // mod_i
        basis.append(mi * pow(mi % mod_i, -1, mod_i) % big_m)

    def encode(residues):
        total = 0
        for res, bas in zip(residues, basis):
            total = (total + res * bas) % big_m
        return total

    n_feat = len(FEATURE_NAMES)
    half = n_feat // 2
    contrib = []
    for j in range(n_feat):
        per_coeff = []
        for c in coeff_values:
            residues = []
            for r in test:
                residues.append(coeff_residue(c, r["p"]) * r["features"][j]
                                % r["p"])
            per_coeff.append(encode(residues))
        contrib.append(per_coeff)

    def generate(positions):
        entries = [(0, ())]
        for pos in positions:
            nxt = []
            for key, chosen in entries:
                row = contrib[pos]
                for ci, ckey in enumerate(row):
                    nxt.append(((key + ckey) % big_m, chosen + (ci,)))
            entries = nxt
        return entries

    table = {}
    for key, chosen in generate(list(range(half))):
        table.setdefault(key, []).append(chosen)
    target_key_crt = encode([r[target_key] % r["p"] for r in test])
    solutions = []
    for key, chosen_b in generate(list(range(half, n_feat))):
        need = (target_key_crt - key) % big_m
        if need in table:
            for chosen_a in table[need]:
                coeffs = [coeff_values[i] for i in chosen_a + chosen_b]
                ok_all = True
                for r in rows:
                    p = r["p"]
                    total = 0
                    for c, fv in zip(coeffs, r["features"]):
                        if c:
                            total = (total + coeff_residue(c, p) * fv) % p
                    if total != r[target_key] % p:
                        ok_all = False
                        break
                if ok_all:
                    solutions.append(tuple(coeffs))
    return solutions


def main():
    primes_5000 = primes_upto(5000)
    primes_1000 = primes_upto(1000)
    primes_500 = primes_upto(500)
    primes_61 = primes_upto(61)
    require(len(primes_5000) == 667, ("prime_count_5000", len(primes_5000)))
    require(len(primes_1000) == 166, ("prime_count_1000", len(primes_1000)))
    require(len(primes_500) == 93, ("prime_count_500", len(primes_500)))

    # Independent route 1: ratio recurrence vs exact Fraction t_k and B_v.
    for p in primes_61:
        vals = t_values(p, p)
        vals2 = t_values(p, p * p) if p <= 31 else None
        for k in range(1, (p - 1) // 2 + 1):
            tf = t_fraction(k)
            require(vals[k - 1] == frac_mod(tf, p), ("t_frac_mod_p", p, k))
            if vals2 is not None:
                require(vals2[k - 1] == frac_mod(tf, p * p),
                        ("t_frac_mod_p2", p, k))
        for s in (3, 4):
            sums, _counts = buckets_mod(s, p, p)
            for v, bv in buckets_fraction(s, p).items():
                require(sums.get(v, 0) == frac_mod(bv, p),
                        ("bucket_frac_vs_recurrence", s, p, v))

    # Independent route 2: Why-Peel identity vs exact integer Delta_1.
    peel_sample_checks = 0
    for p in primes_61:
        for s in (3, 4, 5, 6, 7, 8):
            for m in M_VALUES:
                d = delta1_exact(s, p, m)
                require(d % p == 0, ("delta1_not_divisible", s, p, m))
                exact_p = (d // p) % p
                peel_p = frac_mod(peel_value_fraction(s, p, m), p)
                require(peel_p == exact_p, ("why_peel_identity", s, p, m))
                peel_sample_checks += 1

    # Task 1: hunt B_1(s, p) = 0 mod p for s = 3, 4, primes 5 <= p <= 5000.
    hits = {3: [], 4: []}
    hit_mod_p2 = {}
    for s in (3, 4):
        for p in primes_5000:
            sums, counts = buckets_mod(s, p, p)
            require(sorted(sums.keys()) == [1], ("single_bucket_s34", s, p))
            require(counts[1] >= 1, ("bucket1_nonempty", s, p))
            if sums[1] % p == 0:
                hits[s].append(p)
                sums2, _counts2 = buckets_mod(s, p, p * p)
                b1_p2 = sums2[1] % (p * p)
                require(b1_p2 % p == 0, ("mod_p2_reduces_to_mod_p", s, p))
                hit_mod_p2[str(s) + ":" + str(p)] = b1_p2
    wieferich_double = []
    for s in (3, 4):
        for p in hits[s]:
            if hit_mod_p2[str(s) + ":" + str(p)] == 0:
                wieferich_double.append({"s": s, "p": p})

    # Task 2a: classical invariants per prime 5 <= p <= 500.
    exact_eulers = euler_numbers_exact(5)
    for p in (5, 7, 11, 13):
        idx = (p - 3) // 2
        require(euler_number_mod(p) == exact_eulers[idx] % p,
                ("euler_exact_vs_mod", p))
    for p in primes_61:
        if p <= 31:
            exact_gb = generalized_bernoulli_chi_neg3_fraction(p)
            require(frac_mod(exact_gb, p)
                    == generalized_bernoulli_chi_neg3_mod(p),
                    ("generalized_bernoulli_exact_vs_mod", p))

    rows = []
    for p in primes_500:
        q2 = fermat_quotient(2, p)
        q3 = fermat_quotient(3, p)
        h_half = harmonic_mod(p // 2, p)
        require(h_half == (-2 * q2) % p, ("h_half_eq_minus_2q2", p))
        h_third = harmonic_mod(p // 3, p)
        h_quarter = harmonic_mod(p // 4, p)
        euler_term = (legendre(-1, p) * euler_number_mod(p)) % p
        bern_term = (legendre(-3, p)
                     * generalized_bernoulli_chi_neg3_mod(p)) % p
        sums3, _c3 = buckets_mod(3, p, p)
        sums4, _c4 = buckets_mod(4, p, p)
        central_half = sum(t_values(p, p)) % p * pow(4, -1, p) % p
        rows.append({
            "p": p,
            "b3": sums3[1] % p,
            "b4": sums4[1] % p,
            "central_half_sum_mod_p": central_half,
            "features": [q2, q3, euler_term, bern_term, h_quarter, h_third],
        })

    # Task 2b: bounded exact linear-combination search (meet-in-the-middle).
    coeff_set = set()
    for den in (1, 2, 3, 4, 6):
        for num in range(-12, 13):
            coeff_set.add(Fraction(num, den))
    coeff_values = sorted(coeff_set)
    solutions = {}
    for s, target_key in ((3, "b3"), (4, "b4")):
        found = mitm_identity_search(rows, target_key, coeff_values)
        solutions[str(s)] = [[str(c) for c in sol] for sol in found]
        for sol in found:
            for r in rows:
                p = r["p"]
                total = 0
                for c, fv in zip(sol, r["features"]):
                    if c:
                        total = (total + coeff_residue(c, p) * fv) % p
                require(total == r[target_key] % p,
                        ("identity_solution_recheck", s, p))
    identity_found = []
    for s in (3, 4):
        for sol in solutions[str(s)]:
            identity_found.append({"s": s, "coeffs": sol})

    # Task 2c: every hit with p <= 200 lifts Delta_1 to valuation >= 2
    # for every m in {-2, -1, 0, 1, 2}, by exact integer evaluation.
    delta_lift_entries = []
    for s in (3, 4):
        for p in hits[s]:
            if p > 200:
                continue
            for m in M_VALUES:
                d = delta1_exact(s, p, m)
                vp = vp_int(d, p)
                require(vp >= 2, ("delta1_lift_vp_ge_2", s, p, m, vp))
                require((d // p) % p == 0, ("delta1_lift_p_zero", s, p, m))
                peel_p = frac_mod(peel_value_fraction(s, p, m), p)
                require(peel_p == 0, ("delta1_lift_peel_zero", s, p, m))
                delta_lift_entries.append(
                    {"s": s, "p": p, "m": m, "vp_delta1": vp})

    # Task 3: simultaneous multi-bucket hunt, s in {5,6,7,8}, p <= 1000.
    multi = {}
    for s in (5, 6, 7, 8):
        simultaneous = []
        any_zero = []
        for p in primes_1000:
            sums, counts = buckets_mod(s, p, p)
            require(len(counts) >= 1, ("multi_bucket_active", s, p))
            require(sorted(sums.keys()) == sorted(counts.keys()),
                    ("multi_bucket_keys", s, p))
            zero_vs = sorted(v for v, val in sums.items() if val % p == 0)
            if len(zero_vs) == len(sums):
                simultaneous.append(p)
            elif zero_vs:
                any_zero.append({"p": p, "zero_buckets": zero_vs})
        multi[str(s)] = {
            "simultaneous_all_zero_primes": simultaneous,
            "any_single_bucket_zero": any_zero,
        }

    require(FAILURES[0] == 0, ("failures_zero_before_cert", FAILURES[0]))
    cert = {
        "artifact": "B1_CARRY_PRIMES_CERT_v1",
        "checks": CHECKS[0],
        "failures": FAILURES[0],
        "definitions": {
            "t_k": "C(2k,k)/(k*4^(k-1)) exact Fraction",
            "B_v": "sum of t_k over 1<=k<=(p-1)/2 with floor(s*k/p)=v",
            "delta_1": "V(p,m,s)-V(1,m,s) exact integer, V as in docstring",
            "prime_range_task1": "5<=p<=5000, count 667",
        },
        "why_peel_sample": {
            "statement": "P_{s,p}(m) equals sum_v B_v*(C(m+v,v)-1) mod p",
            "grid": "primes 5<=p<=61, s in 3..8, m in {-2,-1,0,1,2}",
            "comparisons": peel_sample_checks,
        },
        "task1_s3_s4_uniform_primes_le_5000": {
            "s3_hits": hits[3],
            "s4_hits": hits[4],
            "B1_mod_p2_at_hits": hit_mod_p2,
            "wieferich_double_hits_B1_mod_p2_eq_0": wieferich_double,
        },
        "task2_closed_form": {
            "prime_range": "5<=p<=500, count 93",
            "features_in_order": FEATURE_NAMES,
            "also_computed_per_prime": [
                "H_{floor(p/2)} (verified equal to -2*q_p(2) mod p)",
                "central_half_sum sum_{k=1}^{(p-1)/2} C(2k,k)/(k*4^k) mod p",
            ],
            "search": {
                "method": "meet-in-the-middle exact modular search",
                "coeff_denominators": [1, 2, 3, 4, 6],
                "coeff_numerators": "-12..12",
                "coeff_value_count": len(coeff_values),
                "solutions_s3": solutions["3"],
                "solutions_s4": solutions["4"],
                "identity_found": identity_found,
            },
            "euler_exact_validation_primes": [5, 7, 11, 13],
            "generalized_bernoulli_exact_validation": "primes 5<=p<=31",
        },
        "task2_delta1_lift_hits_le_200": {
            "m_values": M_VALUES,
            "entries": delta_lift_entries,
            "all_vp_ge_2": all(e["vp_delta1"] >= 2
                                 for e in delta_lift_entries),
        },
        "task3_multi_bucket_s5_to_s8_le_1000": multi,
    }
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    CERT_PATH.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    print("CHECKS=" + str(CHECKS[0]))
    print("FAILURES=" + str(FAILURES[0]))
    print("CERT_SHA256=" + digest)
    print("S3_UNIFORM_PRIMES_LE_5000=" + str(hits[3]))
    print("S4_UNIFORM_PRIMES_LE_5000=" + str(hits[4]))
    print("WIEFERICH_DOUBLE_HITS=" + str(wieferich_double))
    print("MULTI_BUCKET_SIMULTANEOUS=" +
          str({s: multi[str(s)]["simultaneous_all_zero_primes"]
               for s in (5, 6, 7, 8)}))
    print("IDENTITY_SOLUTIONS=" + str(identity_found))
    print("DELTA1_LIFT_ENTRIES=" + str(delta_lift_entries))


if __name__ == "__main__":
    main()

