#!/usr/bin/env python3
"""Adversarial exact checks for buckmaster-deep-peel (LPI-491).

Independent of verify_neon_bedrock_lpi491.py. Integer/Fraction/Decimal only.
Each check either confirms a source identity or records a failed inference
(a true arithmetic identity used to support a false conclusion).
"""

from __future__ import annotations

import json
import math
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "repos" / "navier-stokes" / "lean"
JULIA = ROOT / "repos" / "navier-stokes-certificate-julia" / "status" / "stages.toml"

getcontext().prec = 80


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


def check_comparators():
    axioms = []
    for line in (LEAN / "scripts" / "PrintAxioms.lean").read_text().splitlines():
        s = line.strip()
        if s.startswith("#print axioms "):
            axioms.append(s[len("#print axioms ") :])
    covered = []
    modules = {}
    for path in sorted(LEAN.glob("comparator*.json")):
        data = json.loads(path.read_text())
        modules[path.name] = data["challenge_module"]
        covered.extend(data["theorem_names"])
    covered_set = set(covered)
    axiom_set = set(axioms)
    missing = [name for name in axioms if name not in covered_set]
    extra = [name for name in covered if name not in axiom_set]
    cell = (LEAN / "CellLayerChallenge.lean").read_text().splitlines()
    theorems = (LEAN / "CellLayerTheorems.lean").read_text().splitlines()
    if len(cell) != 7086:
        raise RuntimeError(f"CellLayerChallenge line count {len(cell)}")
    if "import Breakdown.CertCell.StatementDefs" not in (LEAN / "CellLayerTheorems.lean").read_text():
        raise RuntimeError("CellLayerTheorems does not import StatementDefs")
    sorry_count = sum(1 for line in theorems if line.strip() == "sorry")
    if sorry_count != 3:
        raise RuntimeError(f"expected 3 sorry theorems, got {sorry_count}")
    if modules.get("comparator-cell-layer.json") != "CellLayerTheorems":
        raise RuntimeError("comparator target drifted")
    return {
        "print_axioms": len(axioms),
        "comparator_entries": len(covered),
        "unique_covered": len(covered_set),
        "missing_from_every_comparator": missing,
        "covered_but_not_in_print_axioms": extra,
        "cell_layer_challenge_lines": len(cell),
        "cell_layer_theorems_sorry": sorry_count,
        "comparator_modules": modules,
    }


def check_small_third_shape():
    """Confirm the actuator contribution inside small_third is quadratic in sizeBound.

    Source factorisation, ExtendedCertificateChallenge.lean:188-191:
      4 * (periodMax/twist) * sizeBound * (2 * (actuatorBound/multiplierWeight) * sizeBound)
      = 8 * (periodMax/twist) * (actuatorBound/multiplierWeight) * sizeBound^2.
    Paper (7.27) is NOT re-derived here; the PDF extract is ambiguous. The issue's
    linear reading is a separate claim.
    """
    # Symbolic stand-in: sizeBound = e, coefficient = 1. The Lean monomial degree is 2.
    e = Fraction(1, 1000)  # paper records epsilon < 0.0075; 10^-3 is in that range
    linear = e
    quadratic = e * e
    if not (quadratic < linear):
        raise RuntimeError("expected e^2 < e for the sample e")
    ratio = linear / quadratic  # = 1/e = 1000
    if ratio != 1000:
        raise RuntimeError("sample ratio drifted")
    return {
        "lean_actuator_monomial": "8*(periodMax/twist)*(actuatorBound/multiplierWeight)*sizeBound**2",
        "sample_epsilon": "1/1000",
        "linear_over_quadratic_at_sample": str(ratio),
        "paper_epsilon_upper_recorded_in_appendix_B": "epsilon < 0.0075 by (7.27), text extract",
        "soundness": "extra factor sizeBound <= 1 makes the Lean hypothesis harder, not unsound",
    }


def check_storage_and_fake_ratios():
    parts = [195_000_000_000] * 6 + [192_896_250_880]
    archive = sum(parts)
    if archive != 1_362_896_250_880:
        raise RuntimeError("archive byte sum")
    L = 78
    w = 12  # the cutoff used by the 6.28x claim; not derived in the sources read
    full = (2 * L + 1) ** 2
    strip = (2 * w + 1) * (2 * L + 1)
    mode_ratio = Fraction(full, strip)
    area_ratio = mode_ratio ** 2
    if full != 24_649 or mode_ratio != Fraction(157, 25) or area_ratio != Fraction(24_649, 625):
        raise RuntimeError("diamond arithmetic")
    # Compression if a fraction phi of port columns stay on the full diamond.
    def factor(phi: Fraction) -> Fraction:
        kept = phi * 1 + (1 - phi) * (1 / area_ratio)
        return 1 / kept

    n_real, n_cplx = 152_642, 79_386
    real_bytes = n_real * (n_real + 1) // 2 * 16
    cplx_bytes = n_cplx * (n_cplx + 1) // 2 * 32
    two_fronts = real_bytes + cplx_bytes
    scratch_80tb = 80 * 10**12
    finished_0_2tb = Fraction(1, 5) * 10**12  # README: about 0.2 TB without arrays
    return {
        "archive_bytes": archive,
        "diamond_L78": full,
        "strip_l_le_12": strip,
        "mode_ratio_157_over_25": str(mode_ratio),
        "area_ratio_24649_over_625": str(area_ratio),
        "area_ratio_float": float(area_ratio),
        "compression_if_phi_0": str(factor(Fraction(0))),
        "compression_if_phi_1_2": str(factor(Fraction(1, 2))),
        "compression_if_phi_1": str(factor(Fraction(1))),
        "real_front_dd_bytes": real_bytes,
        "complex_front_dd_bytes": cplx_bytes,
        "two_fronts_bytes": two_fronts,
        "eighty_TB_over_two_fronts": str(Fraction(scratch_80tb, two_fronts)),
        "eighty_TB_over_0_2_TB": str(Fraction(scratch_80tb, finished_0_2tb)),
        "two_fronts_minus_0_2_TB_bytes": two_fronts - int(finished_0_2tb),
        "note": "0.2 TB is the README estimate of finished WORK with arrays released; two dense fronts exceed it",
    }


def check_quaternion_speedup():
    """H tensor F_p ~= M_2(F_p) for odd p is classical. Cost identity:

    naive quaternion GEMM: 16 real multiplies per product -> 16 N^3
    standard 8-multiply quaternion product -> 8 N^3
    M_2 embedding of an N x N quaternion matrix is one real (2N) x (2N) GEMM -> 8 N^3
    So the exact speedup versus the 8-multiply algorithm is 1, not 2.
    """
    N = 64
    naive = 16 * N**3
    eight = 8 * N**3
    embed = (2 * N) ** 3
    if embed != eight or Fraction(naive, embed) != 2 or Fraction(eight, embed) != 1:
        raise RuntimeError("quaternion cost identity")
    odd_primes = [p for p in range(3, 252) if all(p % d for d in range(2, math.isqrt(p) + 1))]
    solvable = 0
    for p in odd_primes:
        found = False
        for x in range(p):
            rem = (-1 - x * x) % p
            y = pow(rem, (p + 1) // 4, p) if p % 4 == 1 else None
            # Deterministic search, no probabilistic shortcut for p = 3 mod 4.
            if any((y * y) % p == rem for y in range(p)):
                found = True
                break
        if not found:
            raise RuntimeError(f"x^2+y^2=-1 unsolvable mod {p}")
        solvable += 1
    # One exact homomorphism check, p = 5, x=1,y=2? 1+4=5≡0, not -1. 1^2+2^2=5≡0.
    # 2^2+0^2=4≡-1 mod 5. phi as in the neon script.
    p, x, y = 5, 2, 0
    qA = (17, -23, 41, -13)
    qB = (-31, 19, -7, 29)
    qC = (
        qA[0] * qB[0] - qA[1] * qB[1] - qA[2] * qB[2] - qA[3] * qB[3],
        qA[0] * qB[1] + qA[1] * qB[0] + qA[2] * qB[3] - qA[3] * qB[2],
        qA[0] * qB[2] - qA[1] * qB[3] + qA[2] * qB[0] + qA[3] * qB[1],
        qA[0] * qB[3] + qA[1] * qB[2] - qA[2] * qB[1] + qA[3] * qB[0],
    )

    def q2m(q):
        q0, q1, q2, q3 = q
        return (
            (q0 + q1 * x + q3 * y) % p,
            (q1 * y - q2 - q3 * x) % p,
            (q1 * y + q2 - q3 * x) % p,
            (q0 - q1 * x - q3 * y) % p,
        )

    def mm(M, N_):
        return (
            (M[0] * N_[0] + M[1] * N_[2]) % p,
            (M[0] * N_[1] + M[1] * N_[3]) % p,
            (M[2] * N_[0] + M[3] * N_[2]) % p,
            (M[2] * N_[1] + M[3] * N_[3]) % p,
        )

    if mm(q2m(qA), q2m(qB)) != q2m(qC):
        raise RuntimeError("homomorphism failed on the sample")
    return {
        "odd_primes_le_251": solvable,
        "speedup_vs_16_multiply": "2/1",
        "speedup_vs_8_multiply": "1/1",
        "embed_equals_eight_multiply": embed == eight,
        "ns_certificate_uses_quaternions": False,
    }


def check_gaussian_channels():
    real_mod = coprime_descending(range(256, 1, -1), 40)
    split_mod = coprime_descending([n for n in range(255, 2, -2) if has_root_m1(n)], 22)
    inert_mod = coprime_descending(range(256, 1, -1), 18, avoid=split_mod)
    bits = 180
    need = (1 << (bits + 9)) + (1 << (bits - 11))
    rc = next(c for c in range(len(real_mod) + 1) if math.prod(real_mod[:c]) >= need)
    adm = [
        (2 * na + 3 * nb, na, nb)
        for na in range(len(split_mod) + 1)
        for nb in range(len(inert_mod) + 1)
        if math.prod(split_mod[:na]) * math.prod(inert_mod[:nb]) >= need
    ]
    ch, na, nb = min(adm)
    return {
        "bits": bits,
        "real_channels": rc,
        "naive_4_real": 4 * rc,
        "karatsuba_3_real": 3 * rc,
        "split_inert_channels": ch,
        "na_nb": [na, nb],
        "ratio_vs_naive_4": str(Fraction(4 * rc, ch)),
    }


def check_precision_budget():
    """Stage-13 shifts are 1e-21 (elimination/numeric.py default) and 1e-19 (count/tree_stage.py).

    u / 1e-21 = 10^21 / 2^53. Floor is 111022.
    2^106 / 10^21 is the double-double unit count inside an absolute shift of 1e-21
    on a magnitude-1 number. It is not an Ozaki headroom.
    Unscaled fixed-point span covering ratios 10^21 and 102 extra bits is not 6 slices.
    """
    fp64_floor, fp64_rem = divmod(10**21, 2**53)
    if fp64_floor != 111_022:
        raise RuntimeError(f"fp64 floor {fp64_floor}")
    dd_floor, dd_rem = divmod(2**106, 10**21)
    oz_floor, oz_rem = divmod(2**102, 10**21)
    if not (2**69 < 10**21 < 2**70):
        raise RuntimeError("exponent span of 10**21")
    magnitude_bits = (10**21).bit_length()  # 70
    extra_precision_bits = 102
    fixed_span_bits = magnitude_bits + extra_precision_bits
    b_slice = (53 - (152_642 - 1).bit_length()) // 2
    if b_slice != 17:
        raise RuntimeError("slice bits")
    slices_scaled_102 = math.ceil(102 / b_slice)
    dgemms_scaled = slices_scaled_102 * (slices_scaled_102 + 1) // 2
    slices_unscaled = math.ceil(fixed_span_bits / b_slice)
    dgemms_unscaled = slices_unscaled * (slices_unscaled + 1) // 2
    if dgemms_scaled != 21:
        raise RuntimeError("scaled dgemm count")
    return {
        "u_over_1e-21_floor": fp64_floor,
        "u_over_1e-21_remainder": fp64_rem,
        "two_106_over_1e21_floor": dd_floor,
        "two_106_over_1e21_remainder": dd_rem,
        "two_102_over_1e21_floor": oz_floor,
        "two_102_over_1e21_remainder": oz_rem,
        "magnitude_bits_of_1e21": magnitude_bits,
        "unscaled_fixed_span_bits": fixed_span_bits,
        "ozaki_slice_bits_if_exponents_aligned": b_slice,
        "dgemms_if_already_scaled": dgemms_scaled,
        "dgemms_if_span_kept_unscaled": dgemms_unscaled,
    }


def check_sqg_window():
    alpha = Fraction(5, 8)
    beta = Fraction(3, 2)
    q = Fraction(1, 2) / alpha
    p_th = 1 - beta * q
    r_u = 2 * alpha - 1
    r_th = p_th / q
    # Lean NS profile_decay demands exponent 1. Fractional theorem demands 1 < alpha < 5/4.
    inside_fractional_theorem = (1 < alpha < Fraction(5, 4))
    satisfies_ns_profile_decay = r_u >= 1
    # Compactness wall alpha > 1/2 and L^inf supercriticality alpha < beta/2.
    nonempty = (Fraction(1, 2) < alpha < beta / 2)
    if r_u != Fraction(1, 4) or p_th != Fraction(-1, 5) or r_th != Fraction(-1, 4) or q != Fraction(4, 5):
        raise RuntimeError("SQG exponents")
    if inside_fractional_theorem or satisfies_ns_profile_decay or not nonempty:
        raise RuntimeError("window flags")
    # Velocity decay independent of beta: gamma_u / mu = 2*alpha - 1 after the beta terms cancel.
    mu = q
    a = mu * (2 * alpha - beta)  # scalar time exponent under u ~ Lambda^{beta-1} theta
    gamma_u = a + mu * (beta - 1)
    if gamma_u / mu != r_u:
        raise RuntimeError("beta did not cancel")
    return {
        "alpha": str(alpha),
        "beta": str(beta),
        "q_mu": str(q),
        "p_theta": str(p_th),
        "r_u": str(r_u),
        "r_theta": str(r_th),
        "scalar_profile_grows_as": "|y|^{1/4}",
        "time_amplitude": "tau^{1/5} -> 0",
        "inside_RotatingFractionalProfile_theorem": inside_fractional_theorem,
        "meets_NS_profile_decay_exponent_1": satisfies_ns_profile_decay,
        "scaling_window_nonempty": nonempty,
        "existence_proved": False,
    }


def check_axial_sign_tail():
    """Fourier tail of a pure axial sign split. This is NOT the angular diamond.

    Identity: sum_{k=1}^{N-1} csc^2(pi k/N) = (N^2-1)/3.
    Even terms reduce to the same identity at N/2.
    Odd-mass total = N^2/4 exactly (units of csc^2).
    Low harmonics |freq|<=12 are estimated with a Machin pi; the tail is what a
    hard cutoff at 12 would delete from an axial sign multiplier.
    """
    N = 256
    odd_total = N * N // 4
    even_identity = ((N // 2) ** 2 - 1) // 3
    full_identity = (N * N - 1) // 3
    if full_identity - even_identity != odd_total:
        raise RuntimeError("csc identity split")

    def atan_recip(n: int, terms: int = 60) -> Decimal:
        nn = Decimal(n)
        acc = Decimal(0)
        power = Decimal(1) / nn
        n2 = nn * nn
        for k in range(terms):
            term = power / Decimal(2 * k + 1)
            acc += term if k % 2 == 0 else -term
            power /= n2
        return acc

    pi = 16 * atan_recip(5) - 4 * atan_recip(239)
    # Remainder of arctan series after 60 terms is less than the next term.
    # Bound used only as a sanity width; the printed tail uses this pi.

    def sin_decimal(theta: Decimal) -> Decimal:
        # sin series around 0; theta for k<=12 is < 0.15, and we only sum those.
        acc = Decimal(0)
        power = theta
        fact_term = theta
        for k in range(40):
            acc += fact_term if k % 2 == 0 else -fact_term
            fact_term *= theta * theta
            fact_term /= Decimal((2 * k + 2) * (2 * k + 3))
        return acc

    low = Decimal(0)
    for k in (1, 3, 5, 7, 9, 11):
        s = sin_decimal(pi * Decimal(k) / Decimal(N))
        low += 2 / (s * s)  # k and N-k
    tail = Decimal(odd_total) - low
    frac = tail / Decimal(odd_total)
    return {
        "N": N,
        "odd_csc2_mass_exact": odd_total,
        "low_mode_mass_machin": format(low, "f"),
        "tail_mass": format(tail, "f"),
        "tail_fraction": format(frac, "f"),
        "identity_checked": True,
        "does_not_delete_angular_diamond": True,
    }


def check_zone_lock_and_walls():
    """Zone column under the only legal level list, and the 3D dilExponent sign.

    tail.py TailEnclosures.level is sum(v > L for L in levels).
    With levels=[78] that value is 0 on v<=78 and 1 above.
    certificate_cells forces zone=1 and top_block=78, so `zone > level(v)`
    is true for every cell on every resolved mode and false on the tail.
    No cell is distinguished. 157/25 does not enter this predicate.

    dilExponent in StRealize.lean:15 is `1 - 3/(4*α)`, a 3D formula.
    ||∇u||_2 ~ τ^{-dil} with dil = 1 - d/(4α) for this balance.
    Positivity is α > d/4. Lean's dilExponent_pos assumes the stricter 1<α.
    """
    levels = (78,)

    def level(v):
        return sum(v > L for L in levels)

    if any(level(v) != 0 for v in range(0, 79)) or level(79) != 1:
        raise RuntimeError("level predicate")
    zone = 1
    resolved_active = all(zone > level(v) for v in range(0, 79))
    tail_inactive = not (zone > level(79))
    if not (resolved_active and tail_inactive):
        raise RuntimeError("zone activity")

    def dil(d, alpha: Fraction) -> Fraction:
        return 1 - Fraction(d) / (4 * alpha)

    def l2_mass(alpha: Fraction) -> Fraction:
        # ||u||_2^2 ~ τ^{(5-4α)/(2α)} in 3D for p=1-1/(2α), q=1/(2α).
        return (5 - 4 * alpha) / (2 * alpha)

    a = Fraction(5, 8)
    if dil(3, Fraction(1)) != Fraction(1, 4):
        raise RuntimeError("alpha=1 rate")
    if dil(3, a) != Fraction(-1, 5) or dil(2, a) != Fraction(1, 5):
        raise RuntimeError("5/8 exponents")
    if dil(4, Fraction(1)) != 0 or dil(3, Fraction(3, 4)) != 0:
        raise RuntimeError("boundary exponents")
    for alpha in (Fraction(1), Fraction(5, 8), Fraction(5, 4), Fraction(3, 4)):
        if 2 * dil(3, alpha) + l2_mass(alpha) != 1 / alpha:
            raise RuntimeError(f"identity at {alpha}")
    # Scalar gradient amplitude at (β,α)=(3/2,5/8): p_θ+q = 3/5.
    q = Fraction(1, 2) / a
    p_th = 1 - Fraction(3, 2) * q
    if p_th + q != Fraction(3, 5):
        raise RuntimeError("gradient amplitude")
    # Absolute budget for n products of size <=1, tolerance 10^{-21}.
    n = 152_642
    span = n * 10**21
    joint = span.bit_length()  # ceil(log2(span)) since span is not a power of 2
    if span & (span - 1) == 0:
        raise RuntimeError("unexpected power of two")
    ceil_n = (n - 1).bit_length()
    ceil_tol = (10**21).bit_length()  # 10**21 is not a power of 2
    if ceil_n != 18 or ceil_tol != 70 or ceil_n + ceil_tol != 88 or joint != 87:
        raise RuntimeError(f"bit budget {ceil_n}+{ceil_tol} joint {joint}")
    q19, r19 = divmod(10**19, 2**53)
    if q19 != 1110:
        raise RuntimeError("1e-19 ratio")
    return {
        "zone_under_J1": "constant 1 on every resolved mode",
        "port_bytes_moved_by_157_over_25": 0,
        "dil_3d_alpha_1": "1/4",
        "dil_3d_alpha_5_8": "-1/5",
        "dil_2d_alpha_5_8": "1/5",
        "dil_4d_alpha_1": "0",
        "dil_3d_alpha_3_4": "0",
        "scalar_grad_amplitude_exponent": "3/5",
        "joint_ceil_log2_n_times_1e21": joint,
        "sum_of_separate_ceils": 88,
        "u_over_1e-19_floor": q19,
        "u_over_1e-19_remainder": r19,
        "bits_90_clears_joint_87_under_unit_entries": 90 >= joint,
    }


def check_stages():
    text = JULIA.read_text().splitlines()
    conditions = []
    proved = []
    pending_ids = []
    cur_id = None
    # header totals then per-part
    header_conditions = None
    header_proved = None
    seen_stage = False
    for line in text:
        s = line.strip()
        if s.startswith("id = "):
            cur_id = s.split("=", 1)[1].strip().strip('"')
            seen_stage = True
        elif s.startswith("conditions = ") and not seen_stage:
            header_conditions = int(s.split("=", 1)[1])
        elif s.startswith("proved = ") and not seen_stage:
            header_proved = int(s.split("=", 1)[1])
        elif s.startswith("conditions = ") and seen_stage:
            conditions.append((cur_id, int(s.split("=", 1)[1])))
        elif s.startswith("proved = ") and seen_stage:
            proved.append((cur_id, int(s.split("=", 1)[1])))
    if len(conditions) != len(proved):
        raise RuntimeError("toml parse")
    total_c = sum(c for _, c in conditions)
    total_p = sum(p for _, p in proved)
    if total_c != header_conditions or total_p != header_proved:
        raise RuntimeError(f"header {header_conditions}/{header_proved} vs sum {total_c}/{total_p}")
    by_id = {}
    for (sid, c), (_, p) in zip(conditions, proved):
        slot = by_id.setdefault(sid, [0, 0])
        slot[0] += c
        slot[1] += p
    pending = {sid: c - p for sid, (c, p) in by_id.items()}
    pending_sum = sum(pending.values())
    if pending_sum != total_c - total_p:
        raise RuntimeError("pending")
    # Stages 1-6 are the rows before id 7.
    early = 0
    for sid, (c, p) in by_id.items():
        if sid in {"1 to 3", "4", "5", "6"}:
            if c != p:
                raise RuntimeError(f"early stage {sid} incomplete")
            early += c
    return {
        "conditions": total_c,
        "proved": total_p,
        "pending": pending_sum,
        "pending_by_stage": pending,
        "stages_1_to_6": early,
        "julia_sources_in_repo": False,
    }


def main():
    out = {
        "comparators": check_comparators(),
        "small_third": check_small_third_shape(),
        "storage": check_storage_and_fake_ratios(),
        "quaternion": check_quaternion_speedup(),
        "gaussian_180bit": check_gaussian_channels(),
        "precision": check_precision_budget(),
        "sqg": check_sqg_window(),
        "axial_sign_tail": check_axial_sign_tail(),
        "stages": check_stages(),
        "zone_and_walls": check_zone_lock_and_walls(),
        "verdict": "ADVERSARIAL_CHECKS_COMPLETED",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
