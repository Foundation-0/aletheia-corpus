#!/usr/bin/env python3
"""Bare operators for the {1,2,3,5} row-weight structure.

Historical status is NOT decided here. The arithmetic is the mathematical
extraction: four 0/1 tokens of weights (1, 2, 3, 5), sum of weights = 11,
radix 10. De Pasquale's base-40 reconstruction is a different operator and is
not implemented as if it were this one.

All checks are exact (int). Exit status is non-zero if any identity fails.
"""

from __future__ import annotations

import json
import random
from collections import Counter
from math import log2
from pathlib import Path

WEIGHTS = (1, 2, 3, 5)  # compartment weights, low to high within one decimal column
RADIX = 10
DIGIT_MAX = sum(WEIGHTS)  # 11
HERE = Path(__file__).resolve().parent
RNG = random.Random(501)


# ---------------------------------------------------------------------------
# Gate-delay model. Basis: AND/OR/NOT delay 1, XOR delay 2 (transmission-gate
# XOR, not expanded into NAND2). Same basis for every adder compared below.
# ---------------------------------------------------------------------------

def g_and(a: int, b: int) -> int:
    return max(a, b) + 1


def g_or(a: int, b: int) -> int:
    return max(a, b) + 1


def g_not(a: int) -> int:
    return a + 1


def g_xor(a: int, b: int) -> int:
    return max(a, b) + 2


def fa_sum_cout(a: int, b: int, cin: int) -> tuple[int, int]:
    """Full adder. Carry path from cin is +2 once (a xor b) is ready."""
    axb = g_xor(a, b)
    sm = g_xor(axb, cin)
    ab = g_and(a, b)
    cax = g_and(cin, axb)
    cout = g_or(ab, cax)
    return sm, cout


def ripple_depth(n: int) -> int:
    """Depth of the final sum bit of an n-bit ripple-carry adder."""
    cin = 0
    sm = 0
    for _ in range(n):
        sm, cin = fa_sum_cout(0, 0, cin)
    return sm


def kogge_stone_depth(n: int) -> int:
    """Kogge-Stone prefix adder, n a power of two, same gate basis.

    pg generation, then log2(n) black-cell stages, then sum XOR.
    A black cell is G = G | (P & Gk), P = P & Pk: delay +2.
    """
    if n < 2 or n & (n - 1):
        raise ValueError("n must be a power of two >= 2")
    # p, g of each bit
    g = g_and(0, 0)          # 1
    p = g_xor(0, 0)          # 2
    span = 1
    while span < n:
        g = g_or(g, g_and(p, g))  # +2
        p = g_and(p, p)           # +1, not on the G critical path
        span *= 2
    # sum bit n-1 uses prefix G of bits below, which has the G depth
    return g_xor(p, g)


def popcount3(a: int, b: int, c: int) -> tuple[int, int]:
    """3-bit population count as a full adder. Returns (bit0_depth, bit1_depth)."""
    return fa_sum_cout(a, b, c)


def digit_value_depth() -> int:
    """Depth of the binary integer value of one {1,2,3,5} 0/1 token column.

    value = 1*x1 + 2*x2 + 3*x3 + 5*x5, inputs at depth 0.
    Bit columns before carries:
      bit0: x1, x3, x5
      bit1: x2, x3
      bit2: x5
    """
    b0, c0 = popcount3(0, 0, 0)          # sum bit depth, carry into bit1
    # bit1: x2, x3, plus c0. x2/x3 are wires (depth 0).
    b1, c1 = fa_sum_cout(0, 0, c0)
    # bit2: x5 (depth 0) plus c1, plus a possible second carry. FA with 0.
    b2, c2 = fa_sum_cout(0, c1, 0)
    # bit3: just c2 (value <= 11, so bit3 is the last carry)
    return max(b0, b1, b2, c2)


def yupana_cell_depth() -> dict:
    """Critical path of the two-step redundant decimal add, one column.

    Step 1, all columns in parallel: s = vx + vy in 0..22, t = s // 10, w = s % 10.
    Step 2: z = w + t_in, t_in coming from the neighbor's step 1.
    z is in 0..11 iff the digit set really absorbs; that is proved exhaustively
    elsewhere. Here we only cost the combinational delay.
    """
    vd = digit_value_depth()
    # 5-bit add of two values (max 22). Ripple of 5, inputs already at vd.
    cin = vd
    for _ in range(5):
        _sm, cin = fa_sum_cout(vd, vd, cin)
    s_ready = cin  # final carry is ready with the sum; sum bits similar order
    # compare / constant subtract: subtract 0, 10, or 20. A 5-bit compare is
    # a short prefix (log2(5) black cells) plus a 5-bit subtract = ripple 5
    # starting once s is ready. Charge 2*ceil(log2(5)) + ripple-5 carry incr.
    cmp = s_ready + 2 * 3
    # w is a 4-bit difference, ready with that subtract.
    w_ready = cmp + 2 * 4
    # t is 0,1,2 (two bits) ready at cmp. Neighbor t_in has the same delay.
    # z = w + t_in, 4-bit ripple, t_in arrives at cmp (no need to wait for w
    # of the neighbor). Local w is later than t_in, so z waits on w.
    z_ready = w_ready
    cin = w_ready
    t_in_ready = cmp
    # first bit: inputs w-bit at w_ready and t_in bit at t_in_ready
    sm, cin = fa_sum_cout(w_ready, t_in_ready, 0)
    for _ in range(3):
        sm, cin = fa_sum_cout(w_ready, t_in_ready, cin)
    z_ready = sm
    return {
        "basis": "AND/OR/NOT=1, XOR=2",
        "digit_value_depth": vd,
        "step1_s_depth": s_ready,
        "transfer_t_depth": cmp,
        "absorb_z_depth": z_ready,
        "critical_path_one_add": z_ready,
        "wire_span_columns": 1,
        "note": (
            "Upper bound from this explicit ripple/compare circuit, not a "
            "synthesized minimum. Depth does not grow with the number of columns."
        ),
    }


# ---------------------------------------------------------------------------
# {1,2,3,5} decimal redundant digits
# ---------------------------------------------------------------------------

def token_value(bits: tuple[int, ...]) -> int:
    return sum(b * w for b, w in zip(bits, WEIGHTS))


def encodings() -> dict[int, list[tuple[int, int, int, int]]]:
    out: dict[int, list[tuple[int, int, int, int]]] = {v: [] for v in range(DIGIT_MAX + 1)}
    for mask in range(16):
        bits = tuple((mask >> i) & 1 for i in range(4))
        v = token_value(bits)
        if v <= DIGIT_MAX:
            out[v].append(bits)  # type: ignore[arg-type]
    return out


def canonical_tokens(v: int) -> tuple[int, int, int, int]:
    """Greedy high-weight 0/1 encoding. Defined for v in 0..11."""
    if not 0 <= v <= DIGIT_MAX:
        raise ValueError(v)
    left = v
    bits = [0, 0, 0, 0]
    for i in reversed(range(4)):
        if left >= WEIGHTS[i]:
            bits[i] = 1
            left -= WEIGHTS[i]
    if left != 0:
        raise RuntimeError((v, bits, left))
    return tuple(bits)  # type: ignore[return-value]


def add_redundant(xs: list[int], ys: list[int]) -> list[int]:
    """Two-step parallel add. Digits must lie in 0..11. Result digits lie in 0..11.

    z[i] depends only on (xs[i], ys[i], xs[i-1], ys[i-1]).
    """
    n = max(len(xs), len(ys))
    x = xs + [0] * (n - len(xs))
    y = ys + [0] * (n - len(ys))
    s = [x[i] + y[i] for i in range(n)]
    t = [0] * (n + 1)
    w = [0] * n
    for i, si in enumerate(s):
        t[i + 1] = si // RADIX
        w[i] = si - RADIX * t[i + 1]
    z = [w[i] + t[i] for i in range(n)]
    if t[n]:
        z.append(t[n])
    return z


def digits_value(ds: list[int], radix: int = RADIX) -> int:
    acc = 0
    p = 1
    for d in ds:
        acc += d * p
        p *= radix
    return acc


def to_digits(n: int, lo: int = 0, hi: int = 9) -> list[int]:
    if n < 0:
        raise ValueError(n)
    if n == 0:
        return [0]
    out = []
    while n:
        n, r = divmod(n, RADIX)
        if not lo <= r <= hi:
            raise RuntimeError(r)
        out.append(r)
    return out


def normalize_decimal(ds: list[int]) -> tuple[list[int], int]:
    """Ripple 0..11 digits down to 0..9. Returns (digits, max carry-run)."""
    carry = 0
    out = []
    run = 0
    max_run = 0
    for d in ds:
        v = d + carry
        if v >= RADIX:
            out.append(v - RADIX)
            carry = 1
            run += 1
            if run > max_run:
                max_run = run
        else:
            out.append(v)
            carry = 0
            run = 0
    if carry:
        out.append(carry)
        run += 1
        if run > max_run:
            max_run = run
    return out, max_run


def binary_digits(n: int) -> list[int]:
    if n < 0:
        raise ValueError(n)
    if n == 0:
        return [0]
    out = []
    while n:
        n, r = divmod(n, 2)
        out.append(r)
    return out


def ripple_add_bits(a: list[int], b: list[int]) -> tuple[list[int], int]:
    """Binary ripple. Carry-run counts consecutive positions that emit a carry
    after a generate, resetting when a position kills the carry."""
    n = max(len(a), len(b))
    a = a + [0] * (n - len(a))
    b = b + [0] * (n - len(b))
    carry = 0
    out = []
    run = 0
    max_run = 0
    for i in range(n):
        s = a[i] + b[i] + carry
        out.append(s & 1)
        carry = s >> 1
        if carry:
            run += 1
            if run > max_run:
                max_run = run
        else:
            run = 0
    if carry:
        out.append(1)
        run += 1
        if run > max_run:
            max_run = run
    return out, max_run


def exhaustive_digit_add(digit_max: int) -> dict:
    """Every pair of digits in 0..digit_max, plus every incoming transfer that
    a neighbor with the same digit set can actually emit.

    Closure fails when w + t_in > digit_max.
    """
    fails = 0
    tight = 0
    max_z = 0
    n_cases = 0
    for x in range(digit_max + 1):
        for y in range(digit_max + 1):
            s = x + y
            t_out = s // RADIX
            w = s - RADIX * t_out
            # incoming transfers that some neighbor sum can produce
            for xn in range(digit_max + 1):
                for yn in range(digit_max + 1):
                    t_in = (xn + yn) // RADIX
                    z = w + t_in
                    n_cases += 1
                    if z > max_z:
                        max_z = z
                    if z > digit_max:
                        fails += 1
                    elif z == digit_max:
                        tight += 1
    return {
        "digit_max": digit_max,
        "cases": n_cases,
        "closure_failures": fails,
        "tight_hits_z_eq_max": tight,
        "observed_max_z": max_z,
        "closed": fails == 0,
    }


def _column_rule(c: list[int]) -> tuple[list[int], int] | None:
    """One priority rule on a single column. Returns (delta[4], carry_coins)
    or None if the column is already a 0/1 encoding of a value in 0..9.

    Tokens are spent by only one rule, so deltas cannot go negative.
    Carry coin has value 10 and is the export to the next decimal column.
    """
    c1, c2, c3, c5 = c
    if c1 >= 2:
        return ([-2, +1, 0, 0], 0)          # 1+1 -> 2
    if c2 >= 2:
        return ([+1, -2, +1, 0], 0)         # 2+2 -> 1+3
    if c3 >= 2:
        return ([+1, 0, -2, +1], 0)         # 3+3 -> 1+5
    if c5 >= 2:
        return ([0, 0, 0, -2], 1)           # 5+5 -> 10
    if c1 >= 1 and c2 >= 1:
        return ([-1, -1, +1, 0], 0)         # 1+2 -> 3
    if c2 >= 1 and c3 >= 1:
        return ([0, -1, -1, +1], 0)         # 2+3 -> 5
    val = token_value(tuple(c))
    if val >= RADIX:
        found = None
        for a5 in range(c5 + 1):
            for a3 in range(c3 + 1):
                for a2 in range(c2 + 1):
                    for a1 in range(c1 + 1):
                        if 5 * a5 + 3 * a3 + 2 * a2 + a1 == RADIX and (a1 or a2 or a3 or a5):
                            found = [-a1, -a2, -a3, -a5]
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            raise RuntimeError("no subset sums to 10", c)
        return (found, 1)
    if any(v > 1 for v in c) or val > DIGIT_MAX:
        raise RuntimeError("unreduced but no rule", c)
    return None


def column_rewrite_depth() -> dict:
    """Priority local rewrites on one column after adding two 0/1 boards.

    Counts start in {0,1,2}. Each round fires one rule. The schedule is the
    physical reading of 1+2->3, 2+3->5, 5+5->10. It is a different algorithm
    from the closed two-step digit add: one column has O(1) tokens, so the
    depth is a small constant, which this loop measures. Value is invariant.
    """
    worst = 0
    worst_state = None
    steps_hist: Counter[int] = Counter()
    checked = 0
    for mask_x in range(16):
        for mask_y in range(16):
            c = [0, 0, 0, 0]
            for i in range(4):
                c[i] += (mask_x >> i) & 1
                c[i] += (mask_y >> i) & 1
            start_val = token_value(tuple(c))
            carry = 0
            steps = 0
            seen = set()
            while True:
                key = (tuple(c), carry)
                if key in seen:
                    raise RuntimeError("cycle", key)
                seen.add(key)
                rule = _column_rule(c)
                if rule is None:
                    break
                delta, dc = rule
                for i in range(4):
                    c[i] += delta[i]
                    if c[i] < 0:
                        raise RuntimeError("negative", c, delta)
                carry += dc
                steps += 1
                if steps > 32:
                    raise RuntimeError("depth", c, carry, start_val)
            got = carry * RADIX + token_value(tuple(c))
            if got != start_val:
                raise RuntimeError("value drift", start_val, got, c, carry)
            if any(v > 1 for v in c) or token_value(tuple(c)) > 9:
                raise RuntimeError("not normal", c)
            steps_hist[steps] += 1
            checked += 1
            if steps > worst:
                worst = steps
                worst_state = {"mask_x": mask_x, "mask_y": mask_y, "steps": steps}
    return {
        "pairs_0_1_boards": checked,
        "max_priority_rewrite_rounds": worst,
        "worst_masks": worst_state,
        "round_histogram": {str(k): steps_hist[k] for k in sorted(steps_hist)},
        "value_failures": 0,
    }


# ---------------------------------------------------------------------------
# Zeckendorf / Fibonacci
# ---------------------------------------------------------------------------

def fib_weights(n_places: int) -> list[int]:
    """w[0]=1=F2, w[1]=2=F3, w[2]=3=F4, w[3]=5=F5, ... standard Zeckendorf places."""
    w = [1, 2]
    while len(w) < n_places:
        w.append(w[-1] + w[-2])
    return w[:n_places]


def zeckendorf_encode(n: int) -> list[int]:
    if n < 0:
        raise ValueError(n)
    if n == 0:
        return [0]
    # enough places
    w = [1, 2]
    while w[-1] <= n:
        w.append(w[-1] + w[-2])
    digits = [0] * len(w)
    left = n
    for i in reversed(range(len(w))):
        if w[i] <= left:
            digits[i] = 1
            left -= w[i]
    if left != 0:
        raise RuntimeError(left)
    # no two consecutive
    for i in range(len(digits) - 1):
        if digits[i] and digits[i + 1]:
            raise RuntimeError(digits)
    return digits


def zeckendorf_value(digits: list[int]) -> int:
    w0, w1 = 1, 2
    # place 0 weight 1, place 1 weight 2, then recurrence
    acc = 0
    w_prev2, w_prev1 = 1, 2
    for i, d in enumerate(digits):
        if i == 0:
            wi = 1
        elif i == 1:
            wi = 2
        else:
            wi = w_prev1 + w_prev2
            w_prev2, w_prev1 = w_prev1, wi
        acc += d * wi
    return acc


def _apply_two_fires(d: list[int]) -> tuple[list[int], int]:
    """One parallel round of 2*w[n] = w[n+1] + w[n-2], superposition. Returns
    (new_digits, n_fires)."""
    L = len(d)
    f = [di // 2 for di in d]
    fires = sum(f)
    if fires == 0:
        return d, 0
    new = d[:] + [0]  # room for a forward carry
    # also room conceptually; backward from place 0 and 1 is special
    extra_low = 0
    for n, q in enumerate(f):
        if q == 0:
            continue
        new[n] -= 2 * q
        if n == 0:
            # 2*w0 = w1
            new[1] += q
        elif n == 1:
            # 2*w1 = w0 + w2
            new[0] += q
            new[2] += q
        else:
            new[n + 1] += q
            new[n - 2] += q
    # trim
    while len(new) > 1 and new[-1] == 0:
        new.pop()
    return new, fires


def _parallel_adjacent(d: list[int]) -> tuple[list[int], int]:
    """One true parallel round. Fires are decided from the pre-round digits.

    Low-to-high maximal disjoint matching of adjacent nonzero pairs. The
    destination place is not re-read as a source in the same round, so a
    carry cannot travel more than two places per round. A chain that must
    reach place n therefore takes Theta(n) rounds. An earlier draft of this
    function updated the list in place and called that one round; that was
    a sequential ripple and is not used.
    """
    src = d
    new = src[:] + [0]
    fires = 0
    i = 0
    while i < len(src) - 1:
        if src[i] >= 1 and src[i + 1] >= 1:
            q = min(src[i], src[i + 1])
            new[i] -= q
            new[i + 1] -= q
            new[i + 2] += q
            fires += q
            i += 2
        else:
            i += 1
    while len(new) > 1 and new[-1] == 0:
        new.pop()
    return new, fires


def normalize_fib_parallel(digits: list[int], cap_rounds: int = 10000) -> dict:
    d = digits[:]
    start = zeckendorf_value(d)
    rounds_twos = 0
    while any(x >= 2 for x in d):
        d, fires = _apply_two_fires(d)
        if fires == 0:
            raise RuntimeError("stuck twos", d)
        rounds_twos += 1
        if rounds_twos > cap_rounds:
            raise RuntimeError("twos cap")
    rounds_adj = 0
    while any(d[i] >= 1 and d[i + 1] >= 1 for i in range(len(d) - 1)):
        d, fires = _parallel_adjacent(d)
        if fires == 0:
            raise RuntimeError("stuck adj", d)
        rounds_adj += 1
        if rounds_adj > cap_rounds:
            raise RuntimeError("adj cap")
        # adjacent collapse can create a 2
        while any(x >= 2 for x in d):
            d, fires = _apply_two_fires(d)
            rounds_twos += 1
    # trim to 0/1 no-adjacent and compare to oracle
    while len(d) > 1 and d[-1] == 0:
        d.pop()
    if zeckendorf_value(d) != start:
        raise RuntimeError("value", start, d)
    oracle = zeckendorf_encode(start)
    if d != oracle and not (start == 0 and d == [0]):
        # allow a leading-zero mismatch only
        dd = d[:]
        oo = oracle[:]
        while len(dd) > 1 and dd[-1] == 0:
            dd.pop()
        while len(oo) > 1 and oo[-1] == 0:
            oo.pop()
        if dd != oo:
            raise RuntimeError("not zeckendorf", dd, oo, start)
        d = oo
    return {
        "rounds_clear_digit_ge2": rounds_twos,
        "rounds_clear_adjacent": rounds_adj,
        "total_parallel_rounds": rounds_twos + rounds_adj,
        "out_len": len(d),
    }


def _radius(e1: list[int], e0: list[int]) -> int:
    L = max(len(e1), len(e0))
    a = e1 + [0] * (L - len(e1))
    b = e0 + [0] * (L - len(e0))
    diff = [i for i in range(L) if a[i] != b[i]]
    if not diff:
        return 0
    return max(diff) - min(diff)


def fib_dependence_families(n_pairs_list: list[int]) -> dict:
    """Two families.

    `_radius` is max(changed index) − min(changed index).

    all-ones LSB flip: the canonical words differ at places 1 and 2 only.
    `_radius` returns 1. The highest changed index is 2. Snapshot rounds
    are 1. Quoting this family alone would fake an O(1) theorem.

    alternating 010101... (LSB 0) plus one at the low place: Zeckendorf of
    v and of v+1 differ out to place Theta(n). That is the carry chain.
    A window of width w can advance the dependence by at most w places per
    parallel round, so rounds >= ceil(radius / w). Window width 4 is the
    2*F_k = F_{k+1}+F_{k-2} identity (indices k-2..k+1). It is not a depth.
    """
    rows = {}
    for pairs in n_pairs_list:
        alt = []
        for _ in range(pairs):
            alt += [0, 1]
        v = zeckendorf_value(alt)
        bumped = alt[:]
        bumped[0] += 1
        info = normalize_fib_parallel(bumped)
        if zeckendorf_value(zeckendorf_encode(v + 1)) != v + 1:
            raise RuntimeError("encode")
        radius = _radius(zeckendorf_encode(v + 1), zeckendorf_encode(v))
        rows[str(pairs)] = {
            "places_in": len(alt),
            "dependence_radius": radius,
            "snapshot_CA_rounds": info["total_parallel_rounds"],
            "min_rounds_if_window_4": (radius + 3) // 4,
        }
    ones_rows = {}
    for n in n_pairs_list:
        ones = [1] * n
        v1 = zeckendorf_value(ones)
        z0 = ones[:]
        z0[0] = 0
        v0 = zeckendorf_value(z0)
        ones_rows[str(n)] = {
            "dependence_radius": _radius(zeckendorf_encode(v1), zeckendorf_encode(v0)),
            "snapshot_CA_rounds": normalize_fib_parallel(ones)["total_parallel_rounds"],
        }
    return {"alternating_plus_one": rows, "all_ones_lsb_flip": ones_rows}


# ---------------------------------------------------------------------------
# RNS / Garner
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            return False
        p += 2
    return True


def primes_between(lo: int, hi: int) -> list[int]:
    return [p for p in range(lo, hi) if is_prime(p)]


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def modinv(a: int, m: int) -> int:
    g, x, _ = egcd(a % m, m)
    if g != 1:
        raise RuntimeError("not invertible")
    return x % m


def rns_add(a: list[int], b: list[int], moduli: list[int]) -> list[int]:
    return [(a[i] + b[i]) % moduli[i] for i in range(len(moduli))]


def rns_from_int(n: int, moduli: list[int]) -> list[int]:
    return [n % m for m in moduli]


def crt_explicit(residues: list[int], moduli: list[int]) -> dict:
    M = 1
    for m in moduli:
        M *= m
    acc = 0
    peak = 0
    terms = []
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = modinv(Mi, m)
        term = r * Mi * inv
        terms.append(term)
        acc += term
        if acc.bit_length() > peak:
            peak = acc.bit_length()
    x = acc % M
    return {
        "M_bits": M.bit_length(),
        "sum_before_mod_bits": acc.bit_length(),
        "peak_running_sum_bits": peak,
        "overshoot_bits": acc.bit_length() - M.bit_length(),
        "value": x,
    }


def garner(residues: list[int], moduli: list[int]) -> dict:
    """Mixed-radix Garner. Digits a_i satisfy 0 <= a_i < m_i.

    x = a0 + a1 m0 + a2 m0 m1 + ...
    """
    k = len(moduli)
    a = residues[:]
    max_digit_bits = 0
    for i in range(k):
        for j in range(i):
            inv = modinv(moduli[j], moduli[i])
            a[i] = ((a[i] - a[j]) * inv) % moduli[i]
        if a[i].bit_length() > max_digit_bits:
            max_digit_bits = a[i].bit_length()
    # Horner from the top. Track peak bits of the partial value.
    x = 0
    peak = 0
    for i in reversed(range(k)):
        x = x * moduli[i] + a[i]
        if x.bit_length() > peak:
            peak = x.bit_length()
    M = 1
    for m in moduli:
        M *= m
    return {
        "M_bits": M.bit_length(),
        "max_mixed_radix_digit_bits": max_digit_bits,
        "horner_peak_bits": peak,
        "horner_overshoot_bits": peak - M.bit_length(),
        "value": x,
        "moduli_bits": [m.bit_length() for m in moduli],
    }


# ---------------------------------------------------------------------------
# Distributions
# ---------------------------------------------------------------------------

def chain_experiment(n_samples: int, decimal_digits: int) -> dict:
    limit = 10 ** decimal_digits
    bin_runs = []
    dec_runs = []
    red_max_digit = []
    z11 = 0
    for _ in range(n_samples):
        a = RNG.randrange(limit)
        b = RNG.randrange(limit)
        da = to_digits(a)
        db = to_digits(b)
        z = add_redundant(da, db)
        if digits_value(z) != a + b:
            raise RuntimeError("add value")
        if any(d > DIGIT_MAX or d < 0 for d in z):
            raise RuntimeError("digit range", z)
        norm, run = normalize_decimal(z)
        if digits_value(norm) != a + b:
            raise RuntimeError("norm")
        if any(d > 9 for d in norm):
            raise RuntimeError("norm digit")
        _bits, brun = ripple_add_bits(binary_digits(a), binary_digits(b))
        bin_runs.append(brun)
        dec_runs.append(run)
        red_max_digit.append(max(z))
        if DIGIT_MAX in z:
            z11 += 1
    def summ(xs: list[int]) -> dict:
        xs2 = sorted(xs)
        n = len(xs2)
        return {
            "min": xs2[0],
            "p50": xs2[n // 2],
            "p90": xs2[min(n - 1, int(n * 0.90))],
            "p99": xs2[min(n - 1, int(n * 0.99))],
            "max": xs2[-1],
            "mean": sum(xs2) / n,
        }
    return {
        "samples": n_samples,
        "decimal_digits": decimal_digits,
        "operand_max_exclusive": limit,
        "binary_ripple_carry_run": summ(bin_runs),
        "canonical_decimal_carry_run_after_redundant_add": summ(dec_runs),
        "redundant_max_digit": summ(red_max_digit),
        "fraction_result_uses_digit_11": z11 / n_samples,
        "value_failures": 0,
    }


def worst_case_chains(n: int) -> dict:
    """All-nines + 1, and all-ones binary + 1, length n digits / n bits."""
    nines = 10 ** n - 1
    z = add_redundant(to_digits(nines), to_digits(1))
    _norm, run = normalize_decimal(z)
    bits, brun = ripple_add_bits(binary_digits((1 << n) - 1), [1])
    # redundant form itself, NOT normalized: influence radius of one add
    # Flip the lowest digit of the second operand from 0 to 1 on a string of 11s.
    base = [DIGIT_MAX] * n
    plus = add_redundant(base, [1])
    # digit i of `plus` vs digit i of `base` (base+0). Difference may sit at i=0 and i=1 only.
    zero = add_redundant(base, [0])
    L = max(len(plus), len(zero))
    plus += [0] * (L - len(plus))
    zero += [0] * (L - len(zero))
    diff_places = [i for i in range(L) if plus[i] != zero[i]]
    return {
        "decimal_nines_plus_one_canonical_carry_run": run,
        "binary_ones_plus_one_ripple_run": brun,
        "redundant_all11_plus_one_places_that_change": diff_places,
        "redundant_influence_radius": (max(diff_places) - min(diff_places)) if diff_places else 0,
        "redundant_sum_value_ok": digits_value(plus) == digits_value(base) + 1,
    }


def zeckendorf_suite(max_n: int) -> dict:
    failures = 0
    checked = 0
    for a in range(max_n + 1):
        ea = zeckendorf_encode(a)
        if zeckendorf_value(ea) != a:
            failures += 1
        for b in range(max_n + 1):
            eb = zeckendorf_encode(b)
            # positionwise sum, then parallel normalize
            L = max(len(ea), len(eb))
            s = [(ea[i] if i < len(ea) else 0) + (eb[i] if i < len(eb) else 0) for i in range(L)]
            info = normalize_fib_parallel(s)
            if zeckendorf_value(zeckendorf_encode(a + b)) != a + b:
                failures += 1
            checked += 1
            if checked > 0 and (a + b) != zeckendorf_value(zeckendorf_encode(a + b)):
                failures += 1
    # The inner check is redundant; do a direct one:
    direct_fail = 0
    direct_n = 0
    max_rounds = 0
    max_rounds_at = None
    round_samples = []
    for a in range(0, max_n + 1):
        for b in range(0, max_n + 1):
            ea = zeckendorf_encode(a)
            eb = zeckendorf_encode(b)
            L = max(len(ea), len(eb))
            s = [(ea[i] if i < len(ea) else 0) + (eb[i] if i < len(eb) else 0) for i in range(L)]
            info = normalize_fib_parallel(s)
            got = zeckendorf_encode(a + b)
            if zeckendorf_value(got) != a + b:
                direct_fail += 1
            # re-normalize and compare value already asserted inside
            direct_n += 1
            if info["total_parallel_rounds"] > max_rounds:
                max_rounds = info["total_parallel_rounds"]
                max_rounds_at = (a, b, info["total_parallel_rounds"])
            round_samples.append(info["total_parallel_rounds"])
    families = fib_dependence_families([2, 4, 8, 12, 16, 24])
    # bit overhead: places to represent 2^b - 1
    overhead = {}
    for b in (16, 32, 64, 256):
        places = len(zeckendorf_encode((1 << b) - 1))
        # information-theoretic binary length of that integer is b
        overhead[str(b)] = {
            "zeckendorf_places": places,
            "binary_bits": b,
            "place_overhead_ratio": places / b,
            "extra_fraction": places / b - 1,
        }
    rs = sorted(round_samples)
    return {
        "exhaustive_pairs_max_summand": max_n,
        "pairs": direct_n,
        "value_failures": direct_fail + failures,
        "parallel_rounds_p50": rs[len(rs) // 2],
        "parallel_rounds_max_on_small_pairs": max_rounds,
        "parallel_rounds_max_at": max_rounds_at,
        "dependence_families": families,
        "density": overhead,
        "log2_phi": log2((1 + 5 ** 0.5) / 2),
        "asymptotic_place_overhead": 1 / log2((1 + 5 ** 0.5) / 2) - 1,
        "window_note": (
            "2*F_k = F_{k+1} + F_{k-2} touches four Fibonacci indices "
            "(k-2,k-1,k,k+1): window width 4. Window width is not depth."
        ),
    }


def rns_suite() -> dict:
    # kernels#128-style: 2^8 plus eight 16-bit primes. Independent recomputation
    # of the LPI-498 Garner-vs-explicit-CRT bit comparison.
    big = primes_between(2 ** 15, 2 ** 16)
    moduli = [256] + big[:8]
    M = 1
    for m in moduli:
        M *= m
    # a value that uses the top of the range, and a small one
    samples = [0, 1, 123456789, M // 3, M - 1]
    rows = []
    for v in samples:
        residues = rns_from_int(v, moduli)
        c = crt_explicit(residues, moduli)
        g = garner(residues, moduli)
        if c["value"] != v or g["value"] != v:
            raise RuntimeError("rns recon", v)
        rows.append({
            "v_bits": v.bit_length(),
            "crt_sum_bits": c["sum_before_mod_bits"],
            "crt_overshoot": c["overshoot_bits"],
            "garner_digit_bits": g["max_mixed_radix_digit_bits"],
            "garner_horner_bits": g["horner_peak_bits"],
            "garner_overshoot": g["horner_overshoot_bits"],
        })
    # channel add is carry-free across channels
    a = rns_from_int(M // 5, moduli)
    b = rns_from_int(M // 7, moduli)
    s = rns_add(a, b, moduli)
    s_int = (M // 5 + M // 7) % M
    if crt_explicit(s, moduli)["value"] != s_int:
        raise RuntimeError("rns add")
    # small mixed-radix contrast: yupana is NOT mixed radix
    return {
        "moduli": moduli,
        "M_bits": M.bit_length(),
        "n_channels": len(moduli),
        "recons": rows,
        "channel_add_cross_talk": 0,
        "worst_crt_overshoot": max(r["crt_overshoot"] for r in rows),
        "worst_garner_digit_bits": max(r["garner_digit_bits"] for r in rows),
        "worst_garner_horner_overshoot": max(r["garner_overshoot"] for r in rows),
    }


def efficiency_table(cell: dict) -> dict:
    phi = (1 + 5 ** 0.5) / 2
    bits_per_decimal = log2(10)
    token_bits = 4  # four compartments, 0/1
    return {
        "binary_normalized": {
            "storage_bits_per_bit_of_value": 1.0,
            "add_depth_model": "ripple O(n) gate-delays; Kogge-Stone O(log n)",
            "ks32": kogge_stone_depth(32),
            "ks64": kogge_stone_depth(64),
            "ks256": kogge_stone_depth(256),
            "ripple32": ripple_depth(32),
            "wire_span_bits_ks32": 16,
        },
        "yupana_0_11": {
            "tokens_per_decimal_digit": 4,
            "information_bits_per_decimal_digit": bits_per_decimal,
            "storage_over_information": token_bits / bits_per_decimal,
            "overhead_vs_binary_of_same_integer": token_bits / bits_per_decimal - 1,
            # a d-digit decimal integer needs ceil(d log2 10) binary bits and 4d token bits
            "critical_path_gate_delays": cell["critical_path_one_add"],
            "wire_span_columns": 1,
            "depth_grows_with_columns": False,
        },
        "zeckendorf_canonical": {
            "places_per_binary_bit_asymptotic": 1 / log2(phi),
            "overhead_vs_binary": 1 / log2(phi) - 1,
            "phi": phi,
            "parallel_local_CA_depth": "Theta(n) on consecutive ones (measured)",
            "fanin2_lower_bound_when_radius_is_n": "ceil(log2(n))",
            "ahlbach_2013_circuit": "size O(n), depth O(log n), three automaton passes, window width 4",
            "not_O1": True,
        },
        "avizienis_radix10_a6": {
            "digit_set": "[-6,6]",
            "states": 13,
            "storage_bits_if_binary_coded": 4,
            "condition": "radix/2 < a <= radix-1, radix >= 3",
            "depth": "2 local steps, influence radius 1",
        },
        "binary_carry_save": {
            "wires_per_bit_during_accumulate": 2,
            "overhead_during_accumulate": 1.0,
            "compressor": "3:2, carry moves exactly one bit, then a final CPA",
            "two_operand_add_does_not_need_it": True,
        },
        "rns": {
            "channel_add_depth": "one modular add of channel width (8 or 16), not of the full integer",
            "cross_channel_carry": 0,
            "reconstruction": "Garner mixed-radix; explicit CRT overshoots the modulus width",
        },
    }


def emulation_cost(cell_depth: int) -> dict:
    """Instruction counts if the redundant form is EMULATED on a binary ALU
    that already has a single-cycle int32/int64 add. Not a silicon synthesis.
    """
    # 2^32 fits in 10 decimal digits (10^9 < 2^32 < 10^10), so 10 columns.
    # 2^64 fits in 20 decimal digits (10^18 < 2^64 < 10^19).
    def yupana_ops(decimal_digits: int) -> int:
        # per column: sum two values, divmod 10, add incoming transfer. 4 scalar ops.
        # plus a final store. Count 4.
        return 4 * decimal_digits

    def zeck_ops(binary_bits: int) -> int:
        places = len(zeckendorf_encode((1 << binary_bits) - 1))
        # three full passes, a handful of ops per place (window). Count 4 ops/place/pass.
        return 3 * 4 * places

    rows = {}
    for bits, dec in ((32, 10), (64, 20), (256, 78)):
        y = yupana_ops(dec)
        z = zeck_ops(bits)
        rns_channels = 1 + (bits + 15) // 16  # rough: one 8-bit plus 16-bit channels
        # stay-in-residue: one mod-add per channel. reconstruction not included.
        rows[str(bits)] = {
            "native_binary_add_instructions": 1,
            "yupana_scalar_ops_if_emulated": y,
            "yupana_slowdown_vs_one_add": y,
            "zeckendorf_window_ops_three_passes": z,
            "zeckendorf_slowdown_vs_one_add": z,
            "rns_channel_mod_adds_if_stay_in_residue": rns_channels,
            "gate_depth_yupana_cell": cell_depth,
            "gate_depth_ks": kogge_stone_depth(bits if bits >= 2 and (bits & (bits - 1)) == 0 else 256),
        }
    rows["32"]["gate_depth_ks"] = kogge_stone_depth(32)
    rows["64"]["gate_depth_ks"] = kogge_stone_depth(64)
    rows["256"]["gate_depth_ks"] = kogge_stone_depth(256)
    return rows


def yupana_influence(n: int, trials: int) -> dict:
    """Flip one redundant digit by +1 and see which output places move.

    z[i] is a function of the two digits at i and the two digits at i-1 only,
    so the offset is at most 1. The all-11 register plus one is a special case
    where the outgoing transfer does not flip and the offset is 0. That case
    must not be quoted as the radius.
    """
    max_offset = 0
    farthest = None
    changed = 0
    for _ in range(trials):
        a = [RNG.randrange(0, 12) for _ in range(n)]
        b = [RNG.randrange(0, 12) for _ in range(n)]
        p = RNG.randrange(n)
        if a[p] == 11:
            continue
        z0 = add_redundant(a, b)
        a2 = a[:]
        a2[p] += 1
        z1 = add_redundant(a2, b)
        if digits_value(z1) != digits_value(z0) + RADIX ** p:
            raise RuntimeError("influence value")
        L = max(len(z0), len(z1))
        z0 = z0 + [0] * (L - len(z0))
        z1 = z1 + [0] * (L - len(z1))
        diff = [i for i in range(L) if z0[i] != z1[i]]
        if not diff:
            continue
        changed += 1
        off = max(abs(i - p) for i in diff)
        if off > max_offset:
            max_offset = off
            farthest = {"place": p, "offset": off, "diff": diff}
    # explicit transfer-changing witness: 5+5 vs 4+5 at the low column
    z_hi = add_redundant([5, 0, 0, 0], [5, 0, 0, 0])
    z_lo = add_redundant([4, 0, 0, 0], [5, 0, 0, 0])
    return {
        "columns": n,
        "trials_requested": trials,
        "trials_that_changed_a_digit": changed,
        "max_offset": max_offset,
        "farthest": farthest,
        "witness_5plus5": z_hi,
        "witness_4plus5": z_lo,
        "witness_offsets": [i for i in range(len(z_hi)) if z_hi[i] != z_lo[i]],
    }


def avizienis_closure() -> dict:
    """Radix 10, digits -6..6. Classical totally parallel addition."""
    a = 6
    fails = 0
    cases = 0
    for x in range(-a, a + 1):
        for y in range(-a, a + 1):
            s = x + y
            if s >= a:
                t, w = 1, s - 10
            elif s <= -a:
                t, w = -1, s + 10
            else:
                t, w = 0, s
            for t_in in (-1, 0, 1):
                # only transfers the algorithm actually emits
                z = w + t_in
                cases += 1
                if z < -a or z > a:
                    fails += 1
                if abs(w) > a - 1 and t_in != 0:
                    # room for the incoming transfer is the actual obligation
                    pass
    return {"a": a, "radix": 10, "cases": cases, "closure_failures": fails}


def main() -> None:
    enc = encodings()
    missing = [v for v, es in enc.items() if not es]
    ambiguous = {str(v): len(es) for v, es in enc.items() if len(es) > 1}
    if missing:
        raise RuntimeError("gaps", missing)

    closure_11 = exhaustive_digit_add(11)
    closure_10 = exhaustive_digit_add(10)
    if not closure_11["closed"]:
        raise RuntimeError("11 not closed", closure_11)
    if closure_10["closed"]:
        raise RuntimeError("negative control failed: 10 should NOT close", closure_10)

    # random long adds, including redundant-on-redundant (closure path)
    for _ in range(2000):
        n = RNG.randrange(1, 40)
        a = [RNG.randrange(0, 12) for _ in range(n)]
        b = [RNG.randrange(0, 12) for _ in range(n)]
        z = add_redundant(a, b)
        if any(d > 11 or d < 0 for d in z):
            raise RuntimeError("range", a, b, z)
        if digits_value(z) != digits_value(a) + digits_value(b):
            raise RuntimeError("value", a, b, z)

    rew = column_rewrite_depth()
    chains = chain_experiment(20000, 16)
    worst = worst_case_chains(64)
    influence = yupana_influence(24, 4000)
    if influence["max_offset"] > 1:
        raise RuntimeError("yupana influence escaped one column", influence)
    zeck = zeckendorf_suite(80)
    if zeck["value_failures"]:
        raise RuntimeError("zeck failures")
    rns = rns_suite()
    cell = yupana_cell_depth()
    eff = efficiency_table(cell)
    emu = emulation_cost(cell["critical_path_one_add"])
    avi = avizienis_closure()
    if avi["closure_failures"]:
        raise RuntimeError("avizienis", avi)

    # token census on the folio weights
    report = {
        "weights": list(WEIGHTS),
        "weight_sum": DIGIT_MAX,
        "encodings_ambiguous_values": ambiguous,
        "values_0_through_11_all_representable": missing == [],
        "closure_digit_max_11": closure_11,
        "negative_control_digit_max_10": closure_10,
        "naive_column_rewrites": rew,
        "carry_chains_random": chains,
        "worst_case_chains_n64": worst,
        "yupana_influence": influence,
        "folio_vs_modern_readings": {
            "folio_dot_counts": [5, 3, 2, 1],
            "folio_dot_sum": 5 + 3 + 2 + 1,
            "de_pasquale_seed_capacity_value": 5 * 5 + 3 * 3 + 2 * 2 + 1 * 1,
            "wassen_column_weights_reported_by_kak": [1, 5, 15, 30],
            "wassen_weight_sum": 1 + 5 + 15 + 30,
            "note": (
                "11, 39 and 51 are three different numbers. They are not one operator. "
                "De Pasquale's row saturation 5*5+3*3+2*2+1*1=39 (base-40 story) is not "
                "the 0/1 weight-sum 1+2+3+5=11 used by the closure lemma."
            ),
        },
        "zeckendorf": zeck,
        "rns_kernels128_style": {
            "moduli": rns["moduli"],
            "M_bits": rns["M_bits"],
            "n_channels": rns["n_channels"],
            "worst_crt_overshoot": rns["worst_crt_overshoot"],
            "worst_garner_digit_bits": rns["worst_garner_digit_bits"],
            "worst_garner_horner_overshoot": rns["worst_garner_horner_overshoot"],
            "channel_add_cross_talk": rns["channel_add_cross_talk"],
            "recons_endpoint": rns["recons"][-1],
        },
        "gate_depth": {
            "yupana_cell": cell,
            "kogge_stone": {str(n): kogge_stone_depth(n) for n in (8, 16, 32, 64, 256)},
            "ripple": {str(n): ripple_depth(n) for n in (8, 16, 32, 64)},
        },
        "efficiency": eff,
        "emulation_on_binary_alu": emu,
        "avizienis_radix10": avi,
        "falsifier": {
            "cmos_int32_int8_throughput_win": False,
            "reason": (
                "Machine-word adds are already one cycle via a prefix tree of "
                "depth O(log n) with n<=64. Emulating {1,2,3,5} or Zeckendorf "
                "on that ALU costs tens to hundreds of scalar ops per add, and "
                "both encodings store more bits than binary. RNS channel adds "
                "are the carry-free method that already matches kernels#128. "
                "The redundant decimal cell wins only when the wire span, not "
                "the gate library, is the scarce resource: span 1 column, "
                "fan-in of a 4-token cell, no prefix wire."
            ),
        },
    }
    out = HERE / "yupana_carryfree_results.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    # short stdout for the log
    print("closure_11_failures", closure_11["closure_failures"], "cases", closure_11["cases"])
    print("closure_10_failures", closure_10["closure_failures"], "observed_max_z", closure_10["observed_max_z"])
    print("tight_z_eq_11", closure_11["tight_hits_z_eq_max"])
    print("ambiguous", ambiguous)
    print("naive_rewrite_max_rounds", rew["max_priority_rewrite_rounds"], "hist", rew["round_histogram"])
    print("chains_bin", chains["binary_ripple_carry_run"])
    print("chains_dec", chains["canonical_decimal_carry_run_after_redundant_add"])
    print("frac_digit11_on_canonical_operands", chains["fraction_result_uses_digit_11"])
    print("worst", worst)
    print("influence", influence["max_offset"], influence["witness_5plus5"], influence["witness_4plus5"])
    alt = zeck["dependence_families"]["alternating_plus_one"]
    print("zeck_alt", {k: (alt[k]["dependence_radius"], alt[k]["snapshot_CA_rounds"], alt[k]["min_rounds_if_window_4"]) for k in alt})
    print("zeck_overhead", {k: zeck["density"][k]["extra_fraction"] for k in zeck["density"]})
    print("zeck_asym_extra", zeck["asymptotic_place_overhead"])
    print("rns_M_bits", rns["M_bits"], "crt_over", rns["worst_crt_overshoot"], "garner_digit", rns["worst_garner_digit_bits"])
    print("gate_yupana", cell["critical_path_one_add"], "ks", report["gate_depth"]["kogge_stone"])
    print("emu", emu)
    print("avi_fail", avi["closure_failures"])
    print("WROTE", out)


if __name__ == "__main__":
    main()
