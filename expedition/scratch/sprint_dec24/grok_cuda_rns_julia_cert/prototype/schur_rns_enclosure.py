"""Exact CPU stand-in for the stage-13 panel product.

The Julia repository at commit 5476583 has no verifier source. The CUDA
certificate already multiplies elimination panels in a residue number system
(moduli at most 256, see nsorbit/arith/residue_product.py) and accepts a
front only when the surplus is strictly below the shift delta
(nsorbit/elimination/factor.py, conclude). This script checks that contract
on tiny exact inputs and times the same arithmetic on one CPU.

It does not read the certificate archive and it does not write to either
upstream repository.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
TOML = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "buckmaster_thread_lpi491/repos/navier-stokes-certificate-julia/status/stages.toml"
)
OUT = Path(__file__).resolve().parent / "results.json"

# numeric.py: 0 < delta <= 1e-9, default 1e-21. factor.py refuses sur >= delta.
DELTA_DEFAULT = 1e-21
DELTA_MAX = 1e-9
# error_matrix and conclude budget the pair / residue path near 2^-105 and 2^-104.
PAIR_UNIT = 2 ** -104
FLOAT_UNIT = 2 ** -53


def coprime_descending(candidates, count, avoid=()):
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in avoid) and all(math.gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def has_root_of_minus_one(n):
    return any((x * x + 1) % n == 0 for x in range(n))


REAL_MODULI = coprime_descending(range(256, 1, -1), 40)
SPLIT_MODULI = coprime_descending(
    [n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22
)
INERT_MODULI = coprime_descending(range(256, 1, -1), 18, avoid=SPLIT_MODULI)


def prefix_product(moduli, count):
    p = 1
    for q in moduli[:count]:
        p *= q
    return p


def choose_moduli(bits, complex_=False):
    """Same selection rule as residue_product.choose_moduli."""
    need = 2 ** (bits + 9) + 2 ** (bits + 9 - 20)
    if not complex_:
        for count in range(len(REAL_MODULI) + 1):
            if prefix_product(REAL_MODULI, count) >= need:
                return [(p, 0) for p in REAL_MODULI[:count]]
        raise ValueError("not enough real moduli")
    admissible = []
    for a in range(len(SPLIT_MODULI) + 1):
        for b in range(len(INERT_MODULI) + 1):
            prod = prefix_product(SPLIT_MODULI, a) * prefix_product(INERT_MODULI, b)
            if prod >= need:
                admissible.append((2 * a + 3 * b, a, b, prod))
    if not admissible:
        raise ValueError("not enough complex moduli")
    channels, a, b, prod = min(admissible)
    mods = [(p, 1) for p in SPLIT_MODULI[:a]] + [(p, 2) for p in INERT_MODULI[:b]]
    return mods, channels, prod


def plan_summary(bits, complex_=False):
    if complex_:
        mods, channels, prod = choose_moduli(bits, True)
    else:
        mods = choose_moduli(bits, False)
        channels = len(mods)
        prod = math.prod(p for p, _ in mods)
    return {
        "bits": bits,
        "complex": complex_,
        "n_mod": len(mods),
        "n_chan": channels if complex_ else len(mods),
        "product_bits": prod.bit_length() - 1,
        "moduli_head": [p for p, _ in mods[:6]],
    }


def recount_stages():
    import tomllib

    with TOML.open("rb") as handle:
        data = tomllib.load(handle)
    rows = []
    proved = pending = 0
    for stage in data["stage"]:
        conditions = sum(part["conditions"] for part in stage["part"])
        got = sum(part["proved"] for part in stage["part"])
        trial = sum(part.get("trial", 0) for part in stage["part"])
        parts = [
            {
                "name": part["name"],
                "conditions": part["conditions"],
                "proved": part["proved"],
                "pending": part["conditions"] - part["proved"],
                "trial": part.get("trial", 0),
            }
            for part in stage["part"]
        ]
        rows.append(
            {
                "id": stage["id"],
                "name": stage["name"],
                "state": stage["state"],
                "conditions": conditions,
                "proved": got,
                "pending": conditions - got,
                "trial": trial,
                "parts": parts,
            }
        )
        proved += got
        pending += conditions - got
    if proved != data["proved"] or proved + pending != data["conditions"]:
        raise SystemExit("stage table does not add up")
    early = sum(row["proved"] for row in rows if row["id"] in {"1 to 3", "4", "5"})
    return {
        "date": data["date"],
        "conditions": data["conditions"],
        "proved": proved,
        "pending": pending,
        "stages_1_to_5_proved": early,
        "carryover_if_38_of_stage_6": early + 38,
        "dec31_if_that_carryover": proved - (early + 38),
        "rows": rows,
    }


def two_sum(a, b):
    a = np.float64(a)
    b = np.float64(b)
    s = a + b
    bb = s - a
    err = (a - (s - bb)) + (b - bb)
    return s, err


def split_word(a):
    a = np.float64(a)
    factor = np.float64((1 << 27) + 1)
    c = factor * a
    hi = c - (c - a)
    return hi, a - hi


def two_prod(a, b):
    a = np.float64(a)
    b = np.float64(b)
    product = a * b
    ahi, alo = split_word(a)
    bhi, blo = split_word(b)
    err = ((ahi * bhi - product) + ahi * blo + alo * bhi) + alo * blo
    return product, err


def dd_add(ah, al, bh, bl):
    sh, sl = two_sum(ah, bh)
    sl = np.float64(sl + al + bl)
    return two_sum(sh, sl)


def dd_dot(x, y):
    hi = np.float64(0.0)
    lo = np.float64(0.0)
    for a, b in zip(x, y):
        ph, pl = two_prod(a, b)
        hi, lo = dd_add(hi, lo, ph, pl)
    return float(hi), float(lo)


def fp64_dot(x, y):
    acc = np.float64(0.0)
    for a, b in zip(x, y):
        acc = np.float64(acc + np.float64(a) * np.float64(b))
    return float(acc)


def crt_signed(residues, moduli):
    modulus = 1
    for p in moduli:
        modulus *= p
    total = 0
    for residue, p in zip(residues, moduli):
        cofactor = modulus // p
        total += int(residue) * cofactor * pow(cofactor, -1, p)
    value = total % modulus
    if value > modulus // 2:
        value -= modulus
    return value, modulus


def rns_dot_integers(x, y, bits):
    """Exact dot of Python ints whose product fits in the real moduli plan."""
    mods = [p for p, _ in choose_moduli(bits, False)]
    residues = []
    for p in mods:
        acc = 0
        for a, b in zip(x, y):
            acc = (acc + (int(a) % p) * (int(b) % p)) % p
        residues.append(acc)
    value, modulus = crt_signed(residues, mods)
    exact = sum(int(a) * int(b) for a, b in zip(x, y))
    return {
        "exact": exact,
        "rns": value,
        "n_mod": len(mods),
        "product_bits": modulus.bit_length() - 1,
        "match": value == exact,
    }


def round_scaled(value, shift):
    """Nearest integer to value * 2^shift. Ties round half away from zero."""
    number = np.float64(value)
    numerator, denominator = number.as_integer_ratio()
    scaled = numerator << shift
    half = denominator // 2
    if scaled >= 0:
        return (scaled + half) // denominator
    return -(((-scaled) + half) // denominator)


def enclosure_dot(x, y, shift):
    """Proved ball for sum x_i y_i from nearest integers at scale 2^shift.

    |x * 2^s - q| <= 1/2 and the same for y, so one product loses at most
    (|q_x| + |q_y|) / 2 + 1/4 in units of 2^(-2s). The sum of those losses
    is the radius. Fractions stay integral: each term contributes
    (2|q_x| + 2|q_y| + 1) / 4.
    """
    exact_num = 0
    exact_den = 1
    integer_dot = 0
    radius_num = 0  # in quarters, later / 4 / 2^(2s)
    for a, b in zip(x, y):
        qa = round_scaled(a, shift)
        qb = round_scaled(b, shift)
        integer_dot += qa * qb
        radius_num += 2 * abs(qa) + 2 * abs(qb) + 1
        na, da = np.float64(a).as_integer_ratio()
        nb, db = np.float64(b).as_integer_ratio()
        exact_num = exact_num * db + na * nb * exact_den
        exact_den = exact_den * da * db
        g = math.gcd(exact_num, exact_den)
        exact_num //= g
        exact_den //= g
    # radius = radius_num / 4 / 2^(2 shift)
    # Compare exact_num/exact_den with integer_dot / 2^(2 shift)
    scale = 1 << (2 * shift)
    # |exact - integer_dot/scale| <= radius_num / (4 * scale)
    left = abs(exact_num * scale - integer_dot * exact_den)
    right = (radius_num * exact_den) // 4
    # left/exact_den <= radius. Multiply both by exact_den: left <= radius_num/4 * exact_den
    holds = left * 4 <= radius_num * exact_den
    radius = radius_num / (4.0 * scale)
    center = integer_dot / scale
    return {
        "center": center,
        "radius": radius,
        "holds": bool(holds),
        "exact": exact_num / exact_den,
        "width_over_delta": radius / DELTA_DEFAULT,
    }


def witness():
    # Every input is an exact binary64 number. Left-to-right binary64 drops
    # the +3 while the accumulator is 2^55, then the large terms cancel.
    x = [float(2**27), float(2**27), 1.0, float(2**27), float(2**27), 1.0]
    y = [float(2**27), float(2**27), 3.0, float(-(2**27)), float(-(2**27)), -1.0]
    exact = sum(int(a) * int(b) for a, b in zip(x, y))
    fp = fp64_dot(x, y)
    hi, lo = dd_dot(x, y)
    # Products reach 2^54, running sum 2^55. Ask the plan for 64 bits.
    residue = rns_dot_integers([int(a) for a in x], [int(b) for b in y], 64)
    return {
        "x": x,
        "y": y,
        "exact": exact,
        "fp64": fp,
        "fp64_sign": (fp > 0) - (fp < 0),
        "exact_sign": (exact > 0) - (exact < 0),
        "sign_flipped": (fp < 0) and (exact > 0),
        "pair_hi": hi,
        "pair_lo": lo,
        "pair_value": hi + lo,
        "pair_exact": hi + lo == exact,
        "rns": residue,
    }


def surplus_table():
    """A-priori absolute budgets, not observed errors.

    factor.py budgets the pair path as
    2^-104 * rounds * 10 * (cx+1) * n, and requires that below delta.
    A binary64 product has unit 2^-53 in place of 2^-104.
    """
    rows = []
    shapes = [
        ("one rounding, n=1", 1, 1, 0),
        ("real dense limit 42000", 42000, 4, 0),
        ("complex dense limit 30000", 30000, 4, 1),
        ("tile width 8192", 8192, 4, 0),
        ("tile width 8192, complex", 8192, 4, 1),
    ]
    for name, n, rounds, cx in shapes:
        fp = FLOAT_UNIT * rounds * 10 * (cx + 1) * n
        pair = PAIR_UNIT * rounds * 10 * (cx + 1) * n
        rows.append(
            {
                "name": name,
                "n": n,
                "rounds": rounds,
                "complex": cx,
                "fp64_budget": fp,
                "pair_budget_2_104": pair,
                "fp64_exceeds_1e_21": fp >= DELTA_DEFAULT,
                "pair_exceeds_1e_21": pair >= DELTA_DEFAULT,
                "fp64_exceeds_1e_9": fp >= DELTA_MAX,
                "pair_below_1e_21": pair < DELTA_DEFAULT,
            }
        )
    return rows


def enclosure_sweep():
    rng = np.random.default_rng(20261231)
    values_x = rng.uniform(-1.0, 1.0, size=32)
    values_y = rng.uniform(-1.0, 1.0, size=32)
    rows = []
    for shift in (24, 53, 80, 106):
        ball = enclosure_dot(values_x, values_y, shift)
        rows.append(
            {
                "shift": shift,
                "radius": ball["radius"],
                "holds": ball["holds"],
                "radius_below_1e_21": ball["radius"] < DELTA_DEFAULT,
                "center": ball["center"],
                "exact": ball["exact"],
            }
        )
    # Long inner product: radius scales like J * 2^(-shift) for O(1) entries.
    # Bound each |q| by 2^shift + 1, so one term is at most
    # (2*(2^shift+1) + 2*(2^shift+1) + 1) / 4 / 2^(2 shift) = (2^(shift+1) + 2.25) / 2^(2 shift)
    # which is < 2^(1-shift) + 3 * 2^(-2 shift).
    long_rows = []
    for length in (64, 256, 4096, 8192, 32768):
        for shift in (53, 106, 110):
            per_term = (2 * ((1 << shift) + 1) + 1) / 4 / float(1 << (2 * shift))
            # The formula above used |q| <= 2^shift + 1 for an O(1) entry only when
            # the entry's magnitude is <= 1. Uniform(-1,1) satisfies that.
            radius = length * (2 * ((1 << shift) + 1) + 2 * ((1 << shift) + 1) + 1) / (
                4.0 * float(1 << (2 * shift))
            )
            long_rows.append(
                {
                    "J": length,
                    "shift": shift,
                    "radius_upper": radius,
                    "below_1e_21": radius < DELTA_DEFAULT,
                    "per_term_check": per_term,
                }
            )
    short = enclosure_dot(values_x, values_y, 53)
    return {"sample32": rows, "onyx_upper": long_rows, "sample_holds": short["holds"]}


def cauchy_prune():
    """Drop a block when sum |x_i y_i| is already below the shift.

    For a block whose entries are all equal to sigma, that sum is J * sigma^2.
    Folding it into the surplus avoids the panel multiply.
    """
    length = 8192
    sigmas = [1.0, 2**-8, 2**-12, 2**-20, 2**-40, 2**-60, 0.0]
    rows = []
    for sigma in sigmas:
        majorant = length * sigma * sigma
        rows.append(
            {
                "sigma": sigma,
                "J": length,
                "cauchy_sum": majorant,
                "prune": majorant < DELTA_DEFAULT,
            }
        )
    return rows


def time_products():
    rng = np.random.default_rng(7)
    m = n = 160
    k = 480
    a = rng.standard_normal((m, k))
    b = rng.standard_normal((k, n))
    # Warm up.
    _ = a @ b
    runs = 3
    t0 = time.perf_counter()
    for _ in range(runs):
        fp = a @ b
    fp_s = (time.perf_counter() - t0) / runs

    # Fast pair product: three binary64 products (high-high, high-low, low-high).
    # The low words here are a stand-in of the same shape, not a full Dekker split.
    alo = rng.standard_normal((m, k)) * (2**-53)
    blo = rng.standard_normal((k, n)) * (2**-53)
    t0 = time.perf_counter()
    for _ in range(runs):
        pair = a @ b + a @ blo + alo @ b
    pair_s = (time.perf_counter() - t0) / runs

    real_220 = plan_summary(220, False)
    channels = real_220["n_chan"]
    # Residues in 0..255 accumulated in int32. For k=480 and factors < 256,
    # the inner sum is < 256*256*480 < 2^31, so the int32 product is exact
    # before the modulus.
    residues_a = rng.integers(0, 256, size=(channels, m, k), dtype=np.int32)
    residues_b = rng.integers(0, 256, size=(channels, k, n), dtype=np.int32)
    t0 = time.perf_counter()
    acc = np.zeros((m, n), dtype=np.int64)
    for _ in range(runs):
        acc[:] = 0
        for c in range(channels):
            acc += residues_a[c].astype(np.int64) @ residues_b[c].astype(np.int64)
    rns_s = (time.perf_counter() - t0) / runs
    # Touch the result so the loop cannot be removed.
    checksum = int(acc[0, 0] + fp[0, 0] + pair[0, 0])
    flops = 2 * m * n * k
    return {
        "m": m,
        "n": n,
        "k": k,
        "runs": runs,
        "fp64_seconds": fp_s,
        "pair3_seconds": pair_s,
        "rns_int64_seconds": rns_s,
        "n_chan": channels,
        "fp64_Gflop_s": (flops / fp_s) / 1e9,
        "pair3_over_fp64": pair_s / fp_s,
        "rns_over_fp64": rns_s / fp_s,
        "checksum": checksum,
        "bytes_fp64": 8 * (m * k + k * n + m * n),
        "bytes_pair": 16 * (m * k + k * n + m * n),
        "bytes_rns_int8": channels * (m * k + k * n + m * n),
    }


def main():
    stages = recount_stages()
    plans = [plan_summary(bits, flag) for bits in (90, 110, 180, 220) for flag in (False, True)]
    wit = witness()
    if not wit["sign_flipped"] or not wit["pair_exact"] or not wit["rns"]["match"]:
        raise SystemExit("witness failed: %s" % wit)
    sample = enclosure_sweep()
    if not sample["sample_holds"]:
        raise SystemExit("enclosure failed to contain the exact dot")
    payload = {
        "commit": "54765839bffeda4e8d434317632fdd450421b9d9",
        "julia_on_path": False,
        "stages": stages,
        "plans": plans,
        "witness": wit,
        "surplus": surplus_table(),
        "enclosures": sample,
        "prune": cauchy_prune(),
        "timing": time_products(),
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps({
        "proved": stages["proved"],
        "pending": stages["pending"],
        "carryover": stages["carryover_if_38_of_stage_6"],
        "dec31": stages["dec31_if_that_carryover"],
        "witness_fp64": wit["fp64"],
        "witness_exact": wit["exact"],
        "witness_pair": wit["pair_value"],
        "rns_match": wit["rns"]["match"],
        "timing": payload["timing"],
        "plans_220_real": next(p for p in plans if p["bits"] == 220 and not p["complex"]),
        "plans_220_complex": next(p for p in plans if p["bits"] == 220 and p["complex"]),
        "surplus": payload["surplus"],
        "prune": payload["prune"],
        "enclosure_sample": sample["sample32"],
    }, indent=2))


if __name__ == "__main__":
    main()
