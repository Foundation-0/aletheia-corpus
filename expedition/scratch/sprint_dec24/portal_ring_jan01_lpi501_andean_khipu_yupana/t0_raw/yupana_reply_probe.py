#!/usr/bin/env python3
"""Checks against Neon's Zeckendorf sweep claim and the khipu 0..9 knot question.

Neon's sweep (neon_lpi501_502_lab.py) walks the whole vector in place and
calls that walk one sweep. This probe replays that walk, then compares it
with a snapshot round that may not read a digit it just wrote.
"""

from __future__ import annotations

import random
import math

from yupana_carryfree import (
    add_redundant,
    digits_value,
    normalize_fib_parallel,
    to_digits,
    zeckendorf_encode,
    zeckendorf_value,
)


def fibs_through(limit: int) -> list[int]:
    w = [1, 2]
    while w[-1] < limit:
        w.append(w[-1] + w[-2])
    return w


def neon_one_sweep(d: list[int]) -> list[int]:
    """One in-place pass, copied from neon_lpi501_502_lab.zeck_parallel_sweeps.

    The walk continues after a write, so a carry can cross the whole vector
    inside this single call.
    """
    L = len(d)
    i = L - 2
    while i >= 0:
        if i + 1 < len(d) and d[i] >= 1 and d[i + 1] >= 1:
            d[i] -= 1
            d[i + 1] -= 1
            if i + 2 >= len(d):
                d.append(0)
            d[i + 2] += 1
            i -= 2
        else:
            i -= 1
    i = len(d) - 2
    while i >= 0:
        if d[i] >= 2:
            d[i] -= 2
            if i + 1 >= len(d):
                d.append(0)
            d[i + 1] += 1
            if i >= 2:
                d[i - 2] += 1
            elif i == 1:
                d[0] += 1
            i -= 2
        else:
            i -= 1
    return d


def neon_sweeps(a: list[int], b: list[int], fibs: list[int], cap: int = 10000) -> dict:
    L = max(len(a), len(b)) + 6
    d = [0] * L
    for i, v in enumerate(a):
        d[i] += v
    for i, v in enumerate(b):
        d[i] += v
    # value with the same weights neon uses (index 0 weight 1)
    def val(xs: list[int]) -> int:
        acc = 0
        for i, digit in enumerate(xs):
            if i < len(fibs):
                acc += digit * fibs[i]
            else:
                # extend
                while len(fibs) <= i:
                    fibs.append(fibs[-1] + fibs[-2])
                acc += digit * fibs[i]
        return acc

    v0 = val(d)
    sweeps = 0
    reach = 0
    while any(x >= 2 for x in d) or any(d[i] > 0 and d[i + 1] > 0 for i in range(len(d) - 1)):
        before = d[:]
        neon_one_sweep(d)
        sweeps += 1
        changed = [i for i in range(max(len(before), len(d))) if (before[i] if i < len(before) else 0) != (d[i] if i < len(d) else 0)]
        if changed:
            span = max(changed) - min(changed)
            if span > reach:
                reach = span
        if sweeps > cap:
            break
    if val(d) != v0:
        raise RuntimeError("neon sweep drifted", v0, val(d), sweeps)
    return {"sweeps": sweeps, "max_in_sweep_span": reach, "len": len(d)}


def alt_bumped(pairs: int) -> list[int]:
    d = []
    for _ in range(pairs):
        d += [0, 1]
    d[0] += 1
    return d


def snapshot_to_digits_0_9(ds: list[int]) -> dict:
    """True snapshot: carries are computed from the pre-round digits.

    A 10 sitting in front of a run of 9s moves one place per round.
    """
    d = ds[:]
    start = digits_value(d)
    rounds = 0
    while any(x >= 10 for x in d):
        t = [0] + [x // 10 for x in d]
        w = [x % 10 for x in d]
        d = [w[i] + t[i] for i in range(len(w))]
        if t[-1]:
            d.append(t[-1])
        rounds += 1
        if rounds > len(ds) + 5:
            raise RuntimeError("legal-digit chain did not finish", ds, d)
    if any(x < 0 or x > 9 for x in d):
        raise RuntimeError("illegal digit remains", d)
    if digits_value(d) != start:
        raise RuntimeError("value", start, digits_value(d))
    return {"rounds": rounds, "digits": d}


def yield_on_cell() -> dict:
    """A tupu yield is a measure rescaling. Two places it can sit.

    Global scalar: the cord stores an integer count of tupu. The scalar
    factors out of every column, and the radix-10 transfer is unchanged.

    Per-compartment multipliers: 1+2→3 is an identity only when the three
    compartments carry the nominal weights. Unequal yields move the total.
    A carry of 10 from column i equals +1 on column i+1 only when the next
    column's unit is exactly 10 times this column's unit. A yield ratio is
    not that place weight.
    """
    from fractions import Fraction

    W = (1, 2, 3, 5)
    # nominal
    assert 1 + 2 == 3 and 2 + 3 == 5 and 5 + 5 == 10

    rho = (Fraction(1), Fraction(1, 10), Fraction(1), Fraction(1))
    alias_gap = (rho[0] * 1 + rho[1] * 2) - (rho[2] * 3)
    # equal yield on every compartment of a column: internal rewrites survive
    rho_col = Fraction(1)
    internal_ok = (rho_col * (1 + 2) == rho_col * 3) and (rho_col * (2 + 3) == rho_col * 5)
    # same yield on the next decimal place: the carry identity wants ×10, not ×1
    rho_next_same = Fraction(1)
    carry_gap_same_yield = 10 * rho_col - 1 * rho_next_same
    # the one ratio that preserves the carry is the place weight itself
    carry_gap_when_next_is_10x = 10 * rho_col - 1 * (10 * rho_col)
    # global count of tupu: N tupu added as integers, yield never enters
    a, b = 27, 15
    from yupana_carryfree import add_redundant, to_digits, digits_value
    z = add_redundant(to_digits(a), to_digits(b))
    global_ok = digits_value(z) == a + b
    return {
        "alias_1_plus_2_vs_3_under_rho_1_10": str(alias_gap),
        "column_uniform_yield_keeps_internal_identities": internal_ok,
        "carry_gap_same_yield_on_next_place": str(carry_gap_same_yield),
        "carry_gap_when_next_place_is_10x": str(carry_gap_when_next_is_10x),
        "global_integer_count_of_tupu_adds_exactly": global_ok,
    }


def main() -> None:
    from yupana_carryfree import exhaustive_digit_add

    print("yield", yield_on_cell())
    print("digit9", exhaustive_digit_add(9)["closure_failures"])
    fibs = fibs_through(1 << 36)
    rng = random.Random(42)
    # Match neon's consumption: 64 leaf draws, then the 200 integers.
    for _ in range(64):
        rng.randint(1, 500)
    nums = [rng.randint(1 << 30, (1 << 31) - 1) for _ in range(200)]
    avg_z = sum(len(zeckendorf_encode(x)) for x in nums) / len(nums)
    avg_b = sum(x.bit_length() for x in nums) / len(nums)
    pair_sweeps = []
    pair_snap = []
    for i in range(0, 100, 2):
        a = zeckendorf_encode(nums[i])
        b = zeckendorf_encode(nums[i + 1])
        info = neon_sweeps(a, b, fibs)
        pair_sweeps.append(info["sweeps"])
        L = max(len(a), len(b))
        s = [(a[j] if j < len(a) else 0) + (b[j] if j < len(b) else 0) for j in range(L)]
        pair_snap.append(normalize_fib_parallel(s)["total_parallel_rounds"])
    print("random31", {
        "n": 200,
        "avg_zeck_len": round(avg_z, 2),
        "avg_bin_len": round(avg_b, 2),
        "bloat": round(avg_z / avg_b, 4),
        "log_phi_2": round(math.log(2) / math.log((1 + 5 ** 0.5) / 2), 4),
        "neon_pairs": len(pair_sweeps),
        "neon_sweep_max": max(pair_sweeps),
        "neon_sweep_mean": round(sum(pair_sweeps) / len(pair_sweeps), 3),
        "snapshot_rounds_max_on_same_pairs": max(pair_snap),
        "snapshot_rounds_mean": round(sum(pair_snap) / len(pair_snap), 3),
    })

    print("alternating neon sweeps vs snapshot")
    for pairs in (2, 4, 8, 12, 16, 24, 32):
        bumped = alt_bumped(pairs)
        v = zeckendorf_value(bumped)
        # neon sweep on the already-redundant bumped vector against zero
        ns = neon_sweeps(bumped, [0], fibs)
        snap = normalize_fib_parallel(bumped)
        # one in-place sweep's reach on this vector
        raw = bumped[:]
        before = raw[:]
        neon_one_sweep(raw)
        changed = [i for i in range(max(len(before), len(raw))) if (before[i] if i < len(before) else 0) != (raw[i] if i < len(raw) else 0)]
        span = (max(changed) - min(changed)) if changed else 0
        print({
            "pairs": pairs,
            "value_ok": zeckendorf_value(zeckendorf_encode(v)) == v,
            "neon_sweeps": ns["sweeps"],
            "one_sweep_rewrite_span": span,
            "snapshot_rounds": snap["total_parallel_rounds"],
        })

    # Knot interface: Locke/Ascher digit is 0..9. 10 and 11 have no place-knot.
    print("single column values with no 0..9 knot", [v for v in range(12) if v > 9])

    # Two canonical decimals added in redundant form, then snapshot to 0..9.
    rng2 = random.Random(501)
    rounds = []
    produced_10 = 0
    produced_11 = 0
    for _ in range(5000):
        a = rng2.randrange(10 ** 16)
        b = rng2.randrange(10 ** 16)
        z = add_redundant(to_digits(a), to_digits(b))
        if 10 in z:
            produced_10 += 1
        if 11 in z:
            produced_11 += 1
        info = snapshot_to_digits_0_9(z)
        if digits_value(info["digits"]) != a + b:
            raise RuntimeError("knot norm")
        rounds.append(info["rounds"])
    rs = sorted(rounds)
    print("random canonical add, snapshot rounds to every digit in 0..9", {
        "samples": 5000,
        "p50": rs[len(rs) // 2],
        "p99": rs[int(len(rs) * 0.99)],
        "max": rs[-1],
        "mean": round(sum(rs) / len(rs), 3),
        "fraction_with_a_10": produced_10 / 5000,
        "fraction_with_an_11": produced_11 / 5000,
    })

    print("chain of 9s, low +1, snapshot rounds to 0..9")
    for n in (1, 2, 4, 8, 16, 32, 64):
        digits = [9] * n
        # add 1 at the low place via the redundant adder, then legalize
        z = add_redundant(digits, [1])
        info = snapshot_to_digits_0_9(z)
        print({"nines": n, "redundant": z[:4], "tail": z[-2:], "snapshot_rounds": info["rounds"], "head": info["digits"][:3], "top": info["digits"][-1]})

    # 10 followed by nines: the state that has no knot in place 0
    print("literal 10 then nines")
    for n in (0, 1, 3, 7, 15, 31):
        ds = [10] + [9] * n
        info = snapshot_to_digits_0_9(ds)
        print({"nines_after_10": n, "rounds": info["rounds"], "out_len": len(info["digits"]), "out0": info["digits"][0], "out_top": info["digits"][-1]})


if __name__ == "__main__":
    main()
