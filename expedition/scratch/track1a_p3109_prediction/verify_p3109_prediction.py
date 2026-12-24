"""SOP-27 out-of-sample falsification test at (s=3, p=3109).

Exact definitions (copied from verify_b1_carry_primes.py):
  t_k = C(2k, k) / (k * 4^(k-1)) as an exact rational.
  B_v(s, p) = sum of t_k over 1 <= k <= (p-1)//2 with floor(s*k/p) = v.
  V(N, m, s) = sum_k C(N, k) (-4)^(N-k) C(2k, k) C(m*N + s*k, s*k),
    last binomial for negative upper argument -L is
    (-1)^(s*k) C(L-1, s*k), zero when s*k > L-1.
  Delta_1(s, p, m) = V(p, m, s) - V(1, m, s), an exact integer.
  P_{s,p}(m) = (Delta_1 / p) mod p; Why-Peel: P = sum_v B_v*(C(m+v,v)-1).

Delta_1 mod p^3 is computed p-adically: every term is kept as
(val, unit mod p^3) and stepped by exact rational ratios, so division
by p inside the ratios is exact. Validated against exact integer
evaluation at small primes. No floats anywhere.
"""
import hashlib
import json
from math import comb
from pathlib import Path

CHECKS = [0]
FAILURES = [0]
HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "P3109_PREDICTION_CERT.json"
M_3109 = [-2, -1, 0, 1, 2, 7, 137, 2026]
M_CONTROL = [-1, 0, 1, 2]
M_SMALL = [-2, -1, 0, 1, 2]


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
            sieve[n * n:hi + 1:n] = b"\x00" * (((hi - n * n) // n) + 1)
        n += 1
    return [i for i in range(lo, hi + 1) if sieve[i]]


def fermat_quotient(a, p):
    num = pow(a, p - 1, p * p) - 1
    require(num % p == 0, ("fermat_quotient_not_divisible", a, p))
    return (num // p) % p


def inv_list_mod_p(p):
    inv = [0] * (p + 1)
    inv[1] = 1
    for i in range(2, p + 1):
        inv[i] = p - (p // i) * inv[p % i] % p
    return inv


def split_abs(a, p, mod):
    v = 0
    a = abs(a)
    while a % p == 0:
        a //= p
        v += 1
    return v, a % mod


def mul_int_pa(term, a, p, mod):
    if term is None or a == 0:
        return None
    v, u = split_abs(a, p, mod)
    return (term[0] + v, term[1] * u % mod)


def div_int_pa(term, a, p, mod):
    if term is None:
        return None
    v, u = split_abs(a, p, mod)
    return (term[0] - v, term[1] * pow(u, -1, mod) % mod)


def v_mod_p3(N, m, s, p):
    """V(N, m, s) mod p^3 via (val, unit mod p^3) term recurrence."""
    mod = p * p * p
    if N % 2 == 1:
        term = (0, (-pow(4, N, mod)) % mod)
    else:
        term = (0, pow(4, N, mod))
    M = m * N
    neg_L = -M if M < 0 else None
    total = 0
    dead = False
    for k in range(N + 1):
        if not dead:
            val, unit = term
            require(val >= 0, ("negative_term_valuation", N, m, s, k, val))
            if val < 3:
                total = (total + (p ** val) * (unit % (p ** (3 - val)))) % mod
        if k == N:
            break
        if dead:
            continue
        t = mul_int_pa(term, N - k, p, mod)
        t = div_int_pa(t, k + 1, p, mod)
        t = (t[0], t[1] * pow(mod - 4, -1, mod) % mod)
        t = mul_int_pa(t, 2 * (2 * k + 1), p, mod)
        t = div_int_pa(t, k + 1, p, mod)
        if M >= 0:
            for j in range(1, s + 1):
                t = mul_int_pa(t, M + s * k + j, p, mod)
            for j in range(1, s + 1):
                t = div_int_pa(t, s * k + j, p, mod)
        else:
            factors = [neg_L - s * k - j for j in range(1, s + 1)]
            if any(f == 0 for f in factors):
                dead = True
                term = None
                continue
            require(s * k + s <= neg_L - 1,
                    ("neg_binom_range", N, m, s, k))
            if s % 2 == 1:
                t = (t[0], (-t[1]) % mod)
            for f in factors:
                t = mul_int_pa(t, f, p, mod)
            for j in range(1, s + 1):
                t = div_int_pa(t, s * k + j, p, mod)
        term = t
    return total


def delta1_mod_p3(s, p, m):
    return (v_mod_p3(p, m, s, p) - v_mod_p3(1, m, s, p)) % (p * p * p)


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


def valuation_from_mod(d, p):
    """Exact v_p when d = Delta mod p^3 is nonzero; string if >= 3."""
    if d % (p * p * p) == 0:
        return ">=3"
    if d % p != 0:
        return 0
    if d % (p * p) != 0:
        return 1
    return 2


def direct_half_data(p):
    """For prime p: half-sum L, prefix sums of u_k/k, direct B_1(s,p) mod p.

    u_k = C(2k,k)/4^k, u_1 = 1/2, u_k = u_{k-1} * (2k-1)/(2k).
    t_k (definition above) equals 4*u_k/k.
    """
    inv = inv_list_mod_p(p)
    u = inv[2]
    half = 0
    pref = {3: 0, 4: 0}
    direct_b1 = {3: 0, 4: 0}
    floors_seen = {3: set(), 4: set()}
    for k in range(1, p // 2 + 1):
        if k > 1:
            u = u * (2 * k - 1) % p * inv[2 * k] % p
        term = u * inv[k] % p
        half = (half + term) % p
        tk = 4 * term % p
        for s in (3, 4):
            v = (s * k) // p
            floors_seen[s].add(v)
            if k <= p // s:
                pref[s] = (pref[s] + term) % p
            if v == 1:
                direct_b1[s] = (direct_b1[s] + tk) % p
    for s in (3, 4):
        require(floors_seen[s] <= {0, 1}, ("single_bucket_floors", s, p))
    return half, pref, direct_b1


def b1_mod_p_fast(p):
    """B_1(3,p), B_1(4,p) mod p in one O(p) pass (tot minus prefix)."""
    inv = inv_list_mod_p(p)
    u = inv[2]
    tot = 0
    pref_t = {3: 0, 4: 0}
    lim3 = p // 3
    lim4 = p // 4
    for k in range(1, p // 2 + 1):
        if k > 1:
            u = u * (2 * k - 1) % p * inv[2 * k] % p
        tk = 4 * u % p * inv[k] % p
        tot = (tot + tk) % p
        if k <= lim3:
            pref_t[3] = (pref_t[3] + tk) % p
        if k <= lim4:
            pref_t[4] = (pref_t[4] + tk) % p
    return {3: (tot - pref_t[3]) % p, 4: (tot - pref_t[4]) % p}


def t_values_mod(p, mod):
    """t_k mod mod (definition t_k) via exact ratio recurrence."""
    vals = []
    t = 2 % mod
    for k in range(1, (p - 1) // 2 + 1):
        if k > 1:
            kk = k - 1
            t = t * (2 * kk + 1) % mod * kk % mod
            t = t * pow(2 * (kk + 1) * (kk + 1), -1, mod) % mod
        vals.append(t)
    return vals


def b1_mod_p2(s, p):
    vals = t_values_mod(p, p * p)
    total = 0
    for k in range(1, (p - 1) // 2 + 1):
        if (s * k) // p == 1:
            total = (total + vals[k - 1]) % (p * p)
    return total


def main():
    primes_15000 = primes_upto(15000)
    primes_1000 = primes_upto(1000)
    require(len(primes_15000) == 1752, ("prime_count_15000", len(primes_15000)))
    require(len(primes_1000) == 166, ("prime_count_1000", len(primes_1000)))
    require(3109 in primes_15000, ("3109_prime",))
    require(3089 in primes_15000, ("3089_prime",))
    require(3119 in primes_15000, ("3119_prime",))

    # Route check: p-adic Delta mod p^3 vs exact integer Delta, small p.
    small_primes = [p for p in primes_1000 if p <= 31]
    for p in small_primes:
        for s in (3, 4):
            for m in M_SMALL:
                exact = eval_exact_int(p, m, s) - eval_exact_int(1, m, s)
                require(exact % (p * p * p) == delta1_mod_p3(s, p, m),
                        ("padic_vs_exact_delta", s, p, m))

    # Half-sum Tauraso/Sun identity + closed form for B_1, p <= 1000.
    direct_b1_by_p = {}
    for p in primes_1000:
        half, pref, direct_b1 = direct_half_data(p)
        q2 = fermat_quotient(2, p)
        require(half == (2 * q2) % p, ("halfsum_eq_2q2", p, half, q2))
        direct_b1_by_p[p] = direct_b1
        for s in (3, 4):
            closed = (8 * q2 - 4 * pref[s]) % p
            require(direct_b1[s] == closed,
                    ("b1_closed_form", s, p, direct_b1[s], closed))

    # Extended hunt 5 <= p <= 15000, cross-checked vs direct for p <= 1000.
    hits = {3: [], 4: []}
    for p in primes_15000:
        fast = b1_mod_p_fast(p)
        if p <= 1000:
            for s in (3, 4):
                require(fast[s] == direct_b1_by_p[p][s],
                        ("fast_vs_direct_b1", s, p))
        for s in (3, 4):
            if fast[s] == 0:
                hits[s].append(p)
    hit_mod_p2 = {}
    for s in (3, 4):
        for p in hits[s]:
            val = b1_mod_p2(s, p)
            require(val % p == 0, ("b1_mod_p2_reduces", s, p, val))
            hit_mod_p2[str(s) + ":" + str(p)] = val

    # Out-of-sample prediction at (s=3, p=3109) and matched controls.
    q2_3109 = fermat_quotient(2, 3109)
    q3_3109 = fermat_quotient(3, 3109)
    eval_primes = [(3109, M_3109), (3089, M_CONTROL), (3119, M_CONTROL)]
    valuations = {}
    delta_by_pm = {}
    for p, ms in eval_primes:
        b1 = b1_mod_p_fast(p)[3]
        for m in ms:
            d = delta1_mod_p3(3, p, m)
            delta_by_pm[str(p) + ":" + str(m)] = d
            valuations[str(p) + ":" + str(m)] = valuation_from_mod(d, p)
            peel = (b1 * m) % p
            require((d // p) % p == peel,
                    ("why_peel_at_eval_prime", p, m, peel))
    for m in M_3109:
        v = valuations["3109:" + str(m)]
        if m == 0:
            require(v == ">=3", ("pred_3109_m0_ge3", m, v))
        else:
            require(v == 2, ("pred_3109_exact2", m, v))
    for p in (3089, 3119):
        for m in M_CONTROL:
            v = valuations[str(p) + ":" + str(m)]
            if m == 0:
                require(v == ">=3", ("control_m0_ge3", p, m, v))
            else:
                require(v == 1, ("control_exact1", p, m, v))

    require(FAILURES[0] == 0, ("failures_zero", FAILURES[0]))
    cert = {
        "artifact": "P3109_PREDICTION_CERT_v1",
        "checks": CHECKS[0],
        "failures": FAILURES[0],
        "definitions": {
            "t_k": "C(2k,k)/(k*4^(k-1)) exact rational",
            "B_v": "sum of t_k over 1<=k<=(p-1)/2 with floor(s*k/p)=v",
            "delta_1": "V(p,m,s)-V(1,m,s) exact integer, V as in docstring",
            "padic_method": "terms as (val, unit mod p^3), exact rational ratios",
        },
        "p3109": {
            "p_mod_24": 3109 % 24,
            "q_p2_mod_p": q2_3109,
            "q_p3_mod_p": q3_3109,
            "s": 3,
            "m_values": M_3109,
            "delta1_mod_p3_by_m": {str(m): delta_by_pm["3109:" + str(m)]
                                   for m in M_3109},
            "valuations_by_m": {str(m): valuations["3109:" + str(m)]
                                for m in M_3109},
        },
        "controls": {
            "primes": [3089, 3119],
            "m_values": M_CONTROL,
            "delta1_mod_p3_by_pm": {k: v for k, v in delta_by_pm.items()
                                    if not k.startswith("3109:")},
            "valuations_by_pm": {k: v for k, v in valuations.items()
                                 if not k.startswith("3109:")},
        },
        "prediction_verdict": "CONFIRMED_UNIFORM_LIFT_AT_3109",
        "halfsum_identity": {
            "statement": "sum_{k=1}^{(p-1)/2} C(2k,k)/(k*4^k) = 2*q_p(2) mod p",
            "constant": 2,
            "prime_range": "5<=p<=1000",
            "prime_count": len(primes_1000),
            "closed_form": "B_1(s,p) = 8*q_p(2) - 4*sum_{k=1}^{floor(p/s)} "
                           "C(2k,k)/(k*4^k) mod p for s in {3,4}",
        },
        "extended_hunt": {
            "prime_range": "5<=p<=15000",
            "prime_count": len(primes_15000),
            "s3_hits": hits[3],
            "s4_hits": hits[4],
            "B1_mod_p2_at_hits": hit_mod_p2,
        },
    }
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    CERT_PATH.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    print("CHECKS=" + str(CHECKS[0]))
    print("FAILURES=" + str(FAILURES[0]))
    print("CERT_SHA256=" + digest)
    print("P3109_MOD24=" + str(3109 % 24))
    print("Q3109_2=" + str(q2_3109))
    print("Q3109_3=" + str(q3_3109))
    print("P3109_VALUATIONS=" +
          str({m: valuations["3109:" + str(m)] for m in M_3109}))
    print("CONTROL_VALUATIONS=" +
          str({p: {m: valuations[str(p) + ":" + str(m)] for m in M_CONTROL}
               for p in (3089, 3119)}))
    print("PREDICTION_VERDICT=CONFIRMED_UNIFORM_LIFT_AT_3109")
    print("S3_UNIFORM_PRIMES_LE_15000=" + str(hits[3]))
    print("S4_UNIFORM_PRIMES_LE_15000=" + str(hits[4]))
    print("B1_MOD_P2_AT_HITS=" + str(hit_mod_p2))


if __name__ == "__main__":
    main()


