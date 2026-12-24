"""Certified verifier: Track 1A weighted harmonic prime lifts.

Exact integer and Fraction arithmetic only.

Definitions, with c = -4:
  V(N, m, s) = sum_k C(N, k) (-4)^(N-k) C(2k, k) C(mN + sk, sk)
  where the last binomial for a negative upper argument -L uses
  (-1)^(sk) C(L-1, sk), and is zero when sk > L-1.
  Delta_1(s, p, m) = V(p, m, s) - V(1, m, s)
  P_{s,p}(m) = (Delta_1(s, p, m) / p) mod p, for m read in F_p.
  W(s, p) = sum_{k=1}^{floor(p/2)} floor(sk/p) * (-C(2k,k) / (k 4^k))

Certified law on the grid s in 3..12, primes 5 <= p <= 61:
  P_{s,p} is given by a polynomial over F_p of degree at most
  floor((s-1)/2) with zero constant coefficient, and
  P_{s,p}(1) = -4 W(s, p) mod p.
Two independent routes compute its coefficients: exact integer
evaluation at small integer m (including negative m) with degree
interpolation, and ratio-recurrence evaluation modulo p^2 at every
residue m in F_p. The binomial carry sum gives P_{s,p}(1) directly.
"""
import hashlib
import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path

CHECKS = [0]
FAILURES = [0]


def require(ok, evidence):
    CHECKS[0] += 1
    if not ok:
        FAILURES[0] += 1
        raise ValueError("FAILED: " + str(evidence))


def vp_int(x, p):
    if x == 0:
        return 999
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_fraction(x, p):
    if x == 0:
        return 999
    num = x.numerator
    den = x.denominator
    c = 0
    while num % p == 0:
        num //= p
        c += 1
    while den % p == 0:
        den //= p
        c -= 1
    return c


def vp_residue(x, p, cap):
    if x % (p ** cap) == 0:
        return cap
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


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


def eval_mod(N, m, s, p, E):
    q = p ** E
    M = m * N
    inv_m4 = pow(-4, -1, q)
    ppow = [p ** i for i in range(E)]
    if M >= 0:
        kmax = N
    else:
        kmax = min(N, (-M - 1) // s)
    total = pow(-4, N, q)
    e = 0
    U = total % q
    B = 512
    k = 0
    while k < kmax:
        kend = min(k + B, kmax)
        alist = []
        denlist = []
        exps = []
        A = 1
        ee = e
        for kk in range(k, kend):
            num = 1
            d = 0
            f = N - kk
            while f % p == 0:
                f //= p
                d += 1
            num = f
            f = 2 * (2 * kk + 1)
            while f % p == 0:
                f //= p
                d += 1
            num = num * f % q
            base = M + s * kk
            for i in range(1, s + 1):
                f = base + i
                while f % p == 0:
                    f //= p
                    d += 1
                num = num * f % q
            f = kk + 1
            vd = 0
            while f % p == 0:
                f //= p
                vd += 1
            d -= 2 * vd
            den = f * f % q
            for i in range(1, s + 1):
                f = s * kk + i
                while f % p == 0:
                    f //= p
                    d -= 1
                den = den * f % q
            A = A * num % q
            ee += d
            alist.append(A)
            denlist.append(den)
            exps.append(ee)
        dd = 1
        for den in denlist:
            dd = dd * den % q
        inv_dd = pow(dd, -1, q)
        suffix = 1
        pow_inv = pow(inv_m4, len(alist), q)
        UA = U * inv_dd % q
        for j in range(len(alist) - 1, -1, -1):
            if exps[j] < E:
                total = (total + UA * alist[j] % q * pow_inv % q * suffix % q * ppow[exps[j]]) % q
            suffix = suffix * denlist[j] % q
            pow_inv = pow_inv * (-4) % q
        U = U * alist[-1] % q * pow(inv_m4, len(alist), q) % q * inv_dd % q
        e = exps[-1]
        k = kend
    return total


def primes_upto(hi):
    out = []
    for n in range(5, hi + 1):
        ok = True
        for d in range(2, isqrt(n) + 1):
            if n % d == 0:
                ok = False
                break
        if ok:
            out.append(n)
    return out


def W_fraction(s, p):
    w = Fraction(0)
    for k in range(1, p // 2 + 1):
        c = (s * k) // p
        if c:
            w += c * Fraction(-comb(2 * k, k), k * 4 ** k)
    return w


def w_mod_p(w, p):
    require(w.denominator % p != 0, ("W_denominator_divisible_by_p", p, str(w)))
    return (w.numerator * pow(w.denominator, -1, p)) % p


def p_value_exact(s, p, m):
    d = eval_exact_int(p, m, s) - eval_exact_int(1, m, s)
    require(d % p == 0, ("Delta1_not_divisible_by_p_exact", s, p, m))
    return (d // p) % p


def p_value_mod(s, p, m):
    q = p * p
    vp_ = eval_mod(p, m, s, p, 2)
    v1 = eval_mod(1, m, s, p, 2)
    d = (vp_ - v1) % q
    require(d % p == 0, ("Delta1_not_divisible_by_p_mod", s, p, m))
    return (d // p) % p


def interp_coeffs(xs, ys, p):
    n = len(xs)
    A = [[pow(xs[i] % p, j, p) for j in range(n)] + [ys[i] % p] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p:
                piv = r
                break
        require(piv is not None, ("singular_interpolation", xs, p))
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], -1, p)
        A[col] = [(v * inv) % p for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] % p:
                f = A[r][col]
                A[r] = [(a - f * b) % p for a, b in zip(A[r], A[col])]
    return [A[i][n] % p for i in range(n)]


def polyval(coeffs, x, p):
    total = 0
    for j, c in enumerate(coeffs):
        total = (total + c * pow(x % p, j, p)) % p
    return total


def trimmed(coeffs):
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


EXPECTED_DEPTH = {
    (4, 7): {-2: [2, 3, 6, 6], -1: [3, 3, 5, 6], 0: [3, 6, 9, 12], 1: [2, 3, 5, 6], 2: [2, 3, 5, 6]},
    (5, 23): {-2: [1, 2, 4, 6], -1: [1, 3, 4, 6], 0: [3, 6, 9, 12], 1: [2, 2, 4, 6], 2: [1, 2, 4, 6]},
    (6, 13): {-2: [1, 2, 3, 4], -1: [1, 2, 3, 4], 0: [3, 6, 9, 12], 1: [2, 3, 4, 5], 2: [1, 2, 3, 4]},
    (9, 11): {-2: [1, 2, 3, 5], -1: [1, 2, 3, 5], 0: [3, 6, 9, 12], 1: [2, 2, 3, 6], 2: [1, 2, 3, 5]},
    (10, 11): {-2: [1, 2, 3, 5], -1: [1, 2, 3, 4], 0: [3, 6, 9, 12], 1: [2, 2, 3, 4], 2: [1, 2, 3, 4]},
}
NAMED = [(4, 7), (5, 23), (6, 13), (9, 11), (10, 11), (12, 19)]
EXPECTED_ROOTS_NONZERO = {
    (4, 7): [1, 2, 3, 4, 5, 6],
    (5, 23): [1],
    (6, 13): [1],
    (9, 11): [1, 7],
    (10, 11): [1, 7],
    (12, 19): [1, 5],
}


def main():
    grid_primes = primes_upto(61)
    uniform = []
    at_one = []
    root_pairs = []
    named = {}
    pair_count = 0
    w_match_count = 0
    for s in range(3, 13):
        deg_bound = (s - 1) // 2
        for p in grid_primes:
            pair_count += 1
            if deg_bound < p:
                xs = list(range(deg_bound + 1))
            else:
                xs = list(range(p))
            ys = [p_value_exact(s, p, x) for x in xs]
            coeffs = interp_coeffs(xs, ys, p)
            require(all(c == 0 for c in coeffs[deg_bound + 1:]),
                    ("degree_above_bound", s, p, coeffs, deg_bound))
            vals = []
            for m in range(p):
                v = p_value_mod(s, p, m)
                vals.append(v)
                require(v == polyval(coeffs, m, p),
                        ("poly_mismatch_all_residues", s, p, m, v, coeffs))
            require(vals[0] == 0, ("P_at_0_not_zero", s, p, vals[0]))
            require(coeffs[0] == 0, ("constant_coeff_not_zero", s, p, coeffs))
            for m in (-2, -1, 1, 2):
                ve = p_value_exact(s, p, m)
                require(ve == polyval(coeffs, m, p),
                        ("exact_small_m_mismatch", s, p, m, ve, coeffs))
            w = W_fraction(s, p)
            wm = w_mod_p(w, p)
            require(polyval(coeffs, 1, p) == (-4 * wm) % p,
                    ("P1_ne_minus4W", s, p, polyval(coeffs, 1, p), wm))
            w_match_count += 1
            roots_nz = [m for m in range(1, p) if vals[m] == 0]
            if roots_nz == list(range(1, p)):
                uniform.append([s, p])
            if vals[1] == 0:
                at_one.append([s, p])
            if roots_nz:
                root_pairs.append({"s": s, "p": p, "roots_nonzero": roots_nz})
            if (s, p) in NAMED:
                named[str(s) + "," + str(p)] = {
                    "s": s, "p": p,
                    "coeffs_monomial_trimmed": trimmed(coeffs),
                    "roots_nonzero": roots_nz,
                    "W_fraction": str(w.numerator) + "/" + str(w.denominator),
                    "P_at_1_mod_p": polyval(coeffs, 1, p),
                    "minus4W_mod_p": (-4 * wm) % p,
                }
    require(uniform == [[4, 7]], ("uniform_lifts", uniform))
    require(at_one == [[4, 7], [5, 23], [6, 13], [9, 11], [10, 11], [12, 19]],
            ("pointwise_at_one", at_one))
    for sp in NAMED:
        got = named[str(sp[0]) + "," + str(sp[1])]["roots_nonzero"]
        require(got == EXPECTED_ROOTS_NONZERO[sp], ("named_roots", sp, got))

    w47 = W_fraction(4, 7)
    require(w47 == Fraction(-7, 24), ("W_4_7", str(w47)))
    require(vp_fraction(w47, 7) == 1, ("v7_W_4_7", vp_fraction(w47, 7)))

    hunt_primes = primes_upto(97)
    double_hits = []
    max_v = 0
    hunt_count = 0
    for s in range(3, 25):
        for p in hunt_primes:
            hunt_count += 1
            v = vp_fraction(W_fraction(s, p), p)
            if v > max_v:
                max_v = v
            if v >= 2:
                double_hits.append([s, p, v])
            require(v < 2, ("wieferich_double_lift", s, p, v))
    require(double_hits == [], ("wieferich_hits", double_hits))

    higher = {}
    for s, p in [(4, 7), (5, 23), (6, 13), (9, 11), (10, 11)]:
        rows = {}
        for m in (-2, -1, 0, 1, 2):
            E = 18
            vs = [eval_mod(p ** r, m, s, p, E) for r in range(5)]
            vals = [vp_residue((b - a) % (p ** E), p, E) for a, b in zip(vs, vs[1:])]
            require(max(vals) < E, ("higher_depth_precision", s, p, m, vals))
            require(vals == EXPECTED_DEPTH[(s, p)][m],
                    ("higher_depth_table", s, p, m, vals, EXPECTED_DEPTH[(s, p)][m]))
            rows[str(m)] = vals
        higher[str(s) + "," + str(p)] = rows

    parity_count = 0
    for s, p in [(4, 7), (5, 23), (6, 13), (9, 11), (10, 11)]:
        for m in (-1, 1):
            for r in (1, 2):
                vm = eval_mod(p ** r, m, s, p, 14)
                vi = eval_exact_int(p ** r, m, s) % (p ** 14)
                parity_count += 1
                require(vm == vi, ("mod_exact_parity", s, p, m, r))

    cert = {
        "checks": CHECKS[0],
        "failures": FAILURES[0],
        "grid": {"s_values": list(range(3, 13)), "primes_5_to_61": grid_primes,
                 "pairs": pair_count, "P1_equals_minus4W_pairs": w_match_count},
        "polynomial_law": {
            "statement": "P_{s,p}(m)=(Delta_1/p) mod p equals sum_{j>=1} c_j m^j over F_p with deg at most floor((s-1)/2), c_0=0, and P_{s,p}(1)=-4*W(s,p) mod p",
            "degree_bound": "floor((s-1)/2)",
            "routes": "exact integer small-m interpolation and ratio-recurrence mod p^2 at every residue; carry sum W for m=1",
            "verified_pairs": pair_count,
        },
        "uniform_lifts": uniform,
        "pointwise_at_m1": at_one,
        "named_pairs": named,
        "root_pairs_grid": root_pairs,
        "wieferich_hunt": {"s_values": list(range(3, 25)), "primes_5_to_97": hunt_primes,
                            "pairs_checked": hunt_count, "max_vp_W": max_v,
                            "double_lift_hits_v_ge_2": double_hits},
        "higher_depth_vp_Delta_r1_to_r4": higher,
        "mod_exact_parity_spot_checks": parity_count,
        "W_4_7_fraction": "-7/24",
        "v7_W_4_7": 1,
    }
    path = Path(__file__).with_name("TRACK1A_WEIGHTED_HARMONIC_CERT.json")
    data = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    print("CHECKS=" + str(CHECKS[0]))
    print("FAILURES=" + str(FAILURES[0]))
    print("CERT_SHA256=" + digest)
    print("UNIFORM_LIFTS=" + json.dumps(uniform))
    print("POINTWISE_AT_M1=" + json.dumps(at_one))
    print("WIEFERICH_DOUBLE_HITS=" + json.dumps(double_hits))
    print("GRID_PAIRS=" + str(pair_count))


if __name__ == "__main__":
    main()

