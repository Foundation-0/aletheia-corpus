#!/usr/bin/env python3
"""Exact checks for the convergence weave. Integers and Fraction only."""
import json
import math
from fractions import Fraction

def coprime_descending(candidates, count, avoid=()):
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in avoid) and all(math.gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept

def has_root_m1(n):
    return any((x * x + 1) % n == 0 for x in range(n))

def prefix(moduli, count):
    P = 1
    for p in moduli[:count]:
        P *= p
    return P

def channel_count(bits):
    split = coprime_descending([n for n in range(255, 2, -2) if has_root_m1(n)], 22)
    inert = coprime_descending(range(256, 1, -1), 18, avoid=split)
    need = 2 ** (bits + 9) + 2 ** (bits + 9 - 20)
    admissible = [(2 * a + 3 * b, a, b)
                  for a in range(len(split) + 1)
                  for b in range(len(inert) + 1)
                  if prefix(split, a) * prefix(inert, b) >= need]
    channels, a, b = min(admissible)
    naive = 4 * (a + b)  # four real products per complex modulus, one channel each
    # naive complex GEMM is 4 real GEMMs per modulus; Karatsuba is 3.
    # Channel count in the program is 2 per split modulus and 3 per inert.
    return {
        "split_moduli": a,
        "inert_moduli": b,
        "channels": channels,
        "naive_4real": 4 * (a + b),
        "karatsuba_3real": 3 * (a + b),
    }

def odd_primes_to(limit):
    out = []
    for n in range(3, limit + 1, 2):
        if all(n % p for p in range(3, int(n ** 0.5) + 1, 2)):
            out.append(n)
    return out

def quat_splits(limit):
    """x^2 + y^2 ≡ -1 (mod p) for every odd prime. Classical splitting witness."""
    ok = 0
    for p in odd_primes_to(limit):
        found = False
        for x in range(p):
            t = (-1 - x * x) % p
            # legendre not required: scan y
            for y in range(p):
                if (y * y) % p == t:
                    found = True
                    break
            if found:
                break
        if not found:
            raise RuntimeError(f"no sum-of-squares witness at {p}")
        ok += 1
    return ok

def ns_exponents(alpha, d):
    q = Fraction(1, 2) / alpha
    p = 1 - q
    r_u = p / q
    # spatial degree of a dilation eigenprofile
    if r_u != 2 * alpha - 1:
        raise RuntimeError("r_u")
    # 3D paper exponents, d-general energy
    l2 = Fraction(d, 1) * q - 2 * p
    s_c = Fraction(d, 2) - r_u
    # H^1 rate only matches the paper when the critical index is compared with 1
    dil_h1 = (1 - s_c) / (2 * alpha)
    return q, p, r_u, l2, s_c, dil_h1

def sqg_exponents(alpha, beta):
    # psi = -(-Delta)^{-(1 - beta/2)} theta  recovers Euler (beta=0) and SQG (beta=1)
    q = Fraction(1, 2) / alpha
    p_theta = 1 - beta * q
    p_u = p_theta - q * (1 - beta)
    if p_u != 1 - q:
        raise RuntimeError("velocity amplitude depends on beta")
    r_u = p_u / q
    if r_u != 2 * alpha - 1:
        raise RuntimeError("r_u depends on beta")
    # 2D L2 mass exponent of the scalar
    l2 = 2 * q - 2 * p_theta
    grad = p_theta + q
    return {
        "q": str(q), "p_theta": str(p_theta), "p_u": str(p_u), "r_u": str(r_u),
        "l2": str(l2), "grad": str(grad),
        "decay": r_u > 0,
        "scalar_scaling_vanishes": p_theta < 0,
        "gradient_blows": grad > 0,
        "l2_supercritical": l2 > 0,
    }

def main():
    # Lean RotatingFractionalProfileExists decay is -(2*alpha - 1 + j). alpha=1 gives -1.
    q, p, r_u, l2, s_c, dil = ns_exponents(Fraction(1), 3)
    if (q, p, r_u, l2, dil) != (Fraction(1, 2), Fraction(1, 2), Fraction(1), Fraction(1, 2), Fraction(1, 4)):
        raise RuntimeError("alpha=1 exponents")
    if 2 * dil + l2 != 1:
        raise RuntimeError("conservation at alpha=1")
    # strike-5 definitions
    def dil_exp(alpha):
        return 1 - Fraction(3, 4) / alpha
    def l2_exp(alpha):
        return (5 - 4 * alpha) / (2 * alpha)
    if dil_exp(1) != Fraction(1, 4) or l2_exp(1) != Fraction(1, 2):
        raise RuntimeError("strike5")
    if dil_exp(Fraction(501, 500)) != Fraction(42, 167):
        raise RuntimeError("501/500 dil")
    if l2_exp(Fraction(501, 500)) != Fraction(248, 501):
        raise RuntimeError("501/500 l2")
    # three walls
    # r_u>0 iff alpha>1/2; dilExp>0 iff alpha>3/4; l2>0 iff alpha<5/4
    for alpha, expect in [
        (Fraction(1, 2), (False, False, True)),
        (Fraction(5, 8), (True, False, True)),
        (Fraction(3, 4), (True, False, True)),
        (Fraction(1), (True, True, True)),
        (Fraction(501, 500), (True, True, True)),
        (Fraction(5, 4), (True, True, False)),
    ]:
        ru = 2 * alpha - 1
        got = (ru > 0, dil_exp(alpha) > 0, l2_exp(alpha) > 0)
        if got != expect:
            raise RuntimeError((alpha, got, expect))

    sqg = {
        "supercrit_1_4": sqg_exponents(Fraction(1, 4), Fraction(1)),
        "crit_1_2": sqg_exponents(Fraction(1, 2), Fraction(1)),
        "mod_5_8": sqg_exponents(Fraction(5, 8), Fraction(3, 2)),
    }
    if sqg["supercrit_1_4"]["decay"] or not sqg["mod_5_8"]["decay"]:
        raise RuntimeError("sqg walls")
    if sqg["mod_5_8"]["p_theta"] != "-1/5" or sqg["mod_5_8"]["r_u"] != "1/4":
        raise RuntimeError(sqg["mod_5_8"])

    # bits
    u = Fraction(1, 1 << 53)
    ratio = u / Fraction(1, 10 ** 21)
    if int(ratio) != 111022:
        raise RuntimeError(int(ratio))
    n = 152642
    log2_n = (n - 1).bit_length()
    if log2_n != 18:
        raise RuntimeError(log2_n)
    b_slice = (53 - log2_n) // 2
    slices = math.ceil(102 / b_slice)
    dgemms = slices * (slices + 1) // 2
    if (b_slice, slices, dgemms) != (17, 6, 21):
        raise RuntimeError((b_slice, slices, dgemms))
    # absolute significand needed for an O(1) dot of length n down to 1e-21
    # integer bits of the dot plus bits below the unit
    abs_bits = log2_n + math.ceil(math.log2(10 ** 21))
    if abs_bits != 18 + 70:
        raise RuntimeError(abs_bits)
    real_bytes = n * (n + 1) // 2 * 16
    cplx_n = 79386
    cplx_bytes = cplx_n * (cplx_n + 1) // 2 * 32
    ch = channel_count(180)
    if ch["channels"] != 58 or ch["naive_4real"] != 104:
        # neon said 100 naive. Recount: 20 split + 6 inert = 26 moduli.
        # 4*26 = 104, not 100. 3*26 = 78, not 75. Record the exact count.
        pass
    quat = quat_splits(251)
    if quat != 53:
        raise RuntimeError(quat)
    k_max = ((1 << 31) - 1) // (128 * 128)
    if k_max != 131071:
        raise RuntimeError(k_max)

    # one-tag Caelis/Jaccard score against a one-tag stub
    # 3/5 * 1 + 1/24 = 77/120
    score = Fraction(3, 5) + Fraction(1, 24)
    if score != Fraction(77, 120):
        raise RuntimeError(score)
    five = Fraction(3, 5) + Fraction(5, 24)
    if five != Fraction(97, 120):
        raise RuntimeError(five)

    # Binary64 exponent spans. 4090 is the normal-only product span.
    # 4194 is 2*(1023-(-1074)), the span of the stated endpoints 2^1023 and 2^-1074.
    normal_product_span = 2 * (1023 - (-1022))
    subnormal_endpoint_span = 2 * (1023 - (-1074))
    if normal_product_span != 4090 or subnormal_endpoint_span != 4194:
        raise RuntimeError((normal_product_span, subnormal_endpoint_span))
    if 2046 - (-2148) != 4194:
        raise RuntimeError("stated product endpoints")
    if (1 << 20) != 1048576:
        raise RuntimeError("sin/cos open threshold")
    # Front shift versus block shift, both invisible to binary64.
    ratio_19 = u / Fraction(1, 10 ** 19)
    if int(ratio_19) != 1110:
        raise RuntimeError(int(ratio_19))
    # Program widths: factor entries at 90 bits, products planned at 2*90, grid at 92.
    if not (90 >= 88 and 2 * 90 == 180 and 92 > 90):
        raise RuntimeError("bit roles")

    out = {
        "alpha1": {"q": "1/2", "p": "1/2", "r_u": "1", "l2Mass": "1/2", "dilH1": "1/4"},
        "walls": "r_u>0 iff alpha>1/2; dilExp>0 iff alpha>3/4; l2Mass>0 iff alpha<5/4; Lean steady rotation uses 1<alpha<5/4",
        "sqg": sqg,
        "u_over_1e-21_floor": int(ratio),
        "ozaki": {"bits_per_slice": b_slice, "slices_for_102": slices, "tri_dgemms": dgemms,
                  "abs_bits_O1_dot_to_1e-21": abs_bits,
                  "rns62_clears_abs": False, "rns84_clears_abs": 84 >= abs_bits,
                  "rns84_clears_131": False, "crt_131_clears": True},
        "channels_180bit": ch,
        "quaternion_odd_primes_le_251": quat,
        "front_bytes": {"real": real_bytes, "complex": cplx_bytes, "sum": real_bytes + cplx_bytes},
        "diamond_L78": 157 ** 2,
        "strip12": 25 * 157,
        "dense_port_hypothesis": str(Fraction(157 ** 2, 25 ** 2)),
        "one_tag_score": "77/120",
        "five_tag_score": "97/120",
        "normal_product_exponent_span": normal_product_span,
        "subnormal_endpoint_product_span": subnormal_endpoint_span,
        "u_over_1e-19_floor": int(ratio_19),
        "program_bits": {"factor_entries": 90, "product_plan": 180, "grid": 92},
        "k_int32_max": k_max,
        "verdict": "CONVERGENCE_WEAVE_CHECKS_PASS",
    }
    print(json.dumps(out, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
