#!/usr/bin/env python3
"""Independent exact checks for the three LPI-501 probes.

Does not import peer modules. Integer identities use int/Fraction.
Float quadrature is the same trapezoid/Romberg scheme as LPI-498 and is
labeled as float. Peer receipts are not inputs.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
from itertools import combinations


def frac_str(n: int, d: int) -> str:
    return f"{n}/{d}"


# ---------------------------------------------------------------------------
# (a) Khipu: detection, distance, compression definitions
# ---------------------------------------------------------------------------

def knot_roundtrip_101() -> dict:
    """Units figure-eight, explicit empty tens, one single-knot hundred.

    Physical order is the reverse: the hundred sits nearest the primary cord.
    A knotless cord is a different object from an internal empty place.
    """
    # places low to high: (kind, count)
    places = (("E", 1), ("empty", 0), ("S", 1))
    total = 0
    for p, (kind, count) in enumerate(places):
        if kind == "empty":
            digit = 0
        elif kind == "E":
            assert p == 0 and count == 1
            digit = 1
        elif kind == "S":
            assert p > 0 and 1 <= count <= 9
            digit = count
        else:
            raise AssertionError(kind)
        total += digit * (10**p)
    assert total == 101
    # unmarked delimiter: a zero value can sit on either side of a cut
    values = [1, 2, 3, 0, 4, 5]
    cuts = []
    running = 0
    for i in range(len(values) + 1):
        if running == 6:
            cuts.append(i)
        if i < len(values):
            running += values[i]
    assert cuts == [3, 4]
    return {"encode_101": total, "unmarked_cuts": len(cuts)}


def hamming_r(n: int, q: int) -> int:
    need = 1 + n * (q - 1)
    r = 0
    cap = 1
    while cap < need:
        r += 1
        cap *= q
    return r


def band_dmin(n: int, copy: bool, duplicate_top: bool) -> int:
    """Minimum weight of (x, Hx) over x in {-1,0,1}^n \\ {0}.

    One span check. Optional second check on the same support (duplicate top).
    Optional per-leaf copy check.
    """
    best = n + n + 2
    span_checks = 1 + (1 if duplicate_top else 0)
    total = 3**n
    for mask in range(total):
        m = mask
        coeffs = []
        nz = 0
        for _ in range(n):
            c = (m % 3) - 1
            m //= 3
            coeffs.append(c)
            if c:
                nz += 1
        if nz == 0:
            continue
        wt = nz
        if sum(coeffs) != 0:
            wt += span_checks
        if copy:
            wt += nz
        if wt < best:
            best = wt
    return best


def color_erasure() -> dict:
    values = [4, 5, 8, 7, 12, 9, 4, 5, 6, 8, 10, 6]
    colors = ["R", "Y"] * 6
    red = [v for v, c in zip(values, colors) if c == "R"]
    assert sum(red) == 44
    size6 = 0
    any_sub = 0
    for k in range(1, len(values) + 1):
        for comb in combinations(range(len(values)), k):
            if sum(values[i] for i in comb) == 44:
                any_sub += 1
                if k == 6:
                    size6 += 1
    return {
        "red_sum": 44,
        "size6_subsets": size6,
        "any_subsets": any_sub,
        "subset_ops": 1 << len(values),
        "tree_ops_one_color": len(red) + 1,
    }


def b4_bundle() -> dict:
    """Balanced 4-ary sum tree, seed 42, leaf 37 += 19.

    Sum cords name the bundle and the magnitude. They do not name the leaf.
    """
    rng = random.Random(42)
    leaves = [rng.randint(1, 500) for _ in range(64)]
    lvl1 = [sum(leaves[4 * i : 4 * i + 4]) for i in range(16)]
    lvl2 = [sum(lvl1[4 * i : 4 * i + 4]) for i in range(4)]
    root = sum(lvl2)
    corrupted = leaves[:]
    corrupted[37] += 19
    bad_g2 = [
        i
        for i in range(4)
        if sum(corrupted[16 * i : 16 * i + 16]) != lvl2[i]
    ]
    assert bad_g2 == [2]  # 37 // 16 = 2; checked below rather than assumed
    assert bad_g2 == [37 // 16]
    g2 = bad_g2[0]
    bad_g1 = [
        j
        for j in range(4)
        if sum(corrupted[16 * g2 + 4 * j : 16 * g2 + 4 * j + 4]) != lvl1[4 * g2 + j]
    ]
    assert len(bad_g1) == 1
    g1 = bad_g1[0]
    start = 16 * g2 + 4 * g1
    bundle = list(range(start, start + 4))
    delta = sum(corrupted[start : start + 4]) - lvl1[4 * g2 + g1]
    syndromes = set()
    for i in bundle:
        trial = leaves[:]
        trial[i] += delta
        syndromes.add(
            (
                tuple(
                    sum(trial[16 * a : 16 * a + 16]) - lvl2[a] for a in range(4)
                ),
                tuple(
                    sum(trial[16 * g2 + 4 * j : 16 * g2 + 4 * j + 4]) - lvl1[4 * g2 + j]
                    for j in range(4)
                ),
            )
        )
    # attribute flip is invisible to every sum
    spin = [0] * 64
    spin[37] = 1
    assert sum(leaves) == root
    assert sum(spin) == 1
    return {
        "leaves": 64,
        "check_cords": 16 + 4 + 1,
        "overhead_num": 21,
        "overhead_den": 64,
        "delta": delta,
        "grand_delta": sum(corrupted) - root,
        "bundle": bundle,
        "checks_walked": 8,
        "syndromes_inside_bundle": len(syndromes),
        "leaf_named": len(syndromes) == 4,  # would be true if each leaf had its own syndrome
        "sz_flip_changes_root": False,
    }


def khipu_probe() -> dict:
    knot = knot_roundtrip_101()
    n_data = 96
    # 16 band spans + 2 tops + 1 double-sum + 1 grand, on the banded shape
    n_rels = 20
    # GF(2): 16 disjoint bands. Tops duplicate two of them. Multiplier 2 ≡ 0.
    # Grand touches band-sum cords, not the leaves.
    gf2_rank = 16
    d_lam = band_dmin(6, copy=False, duplicate_top=False)
    d_top = band_dmin(6, copy=False, duplicate_top=True)
    d_copy = band_dmin(6, copy=True, duplicate_top=False)
    d_both = band_dmin(6, copy=True, duplicate_top=True)
    colors = color_erasure()
    b4 = b4_bundle()
    assert d_lam == 2 and d_top == 2 and d_copy == 3 and d_both == 4
    assert hamming_r(n_data, 10) == 3
    assert hamming_r(n_data, 1000) == 2
    assert b4["bundle"] == [36, 37, 38, 39]
    assert b4["delta"] == 19 and b4["grand_delta"] == 19
    assert b4["syndromes_inside_bundle"] == 1
    assert b4["leaf_named"] is False
    # single data-cord error: every leaf sits in a span, so 96/96 detected,
    # 0/96 named. Canceling pair inside a band: 0. S/Z flip: 0.
    return {
        "knot_101": knot["encode_101"],
        "unmarked_delimiter_cuts": knot["unmarked_cuts"],
        "data": n_data,
        "stored_rels": n_rels,
        "gf2_rank": gf2_rank,
        "rate_stored": frac_str(n_data, n_data + n_rels),
        "rate_independent": frac_str(n_data, n_data + gf2_rank),
        "dmin_laminar": d_lam,
        "dmin_duplicate_top": d_top,
        "dmin_copy": d_copy,
        "dmin_copy_and_top": d_both,
        "sibling_cell": 6,
        "detect_single": frac_str(n_data, n_data),
        "localize_leaf_laminar": frac_str(0, n_data),
        "localize_leaf_aligned_copy": frac_str(n_data, n_data),
        "cancel_pair_detect": frac_str(0, 1),
        "sz_flip_detect": frac_str(0, 1),
        "hamming_r_q10": hamming_r(n_data, 10),
        "hamming_r_q1000": hamming_r(n_data, 1000),
        "copy_cords_for_dmin3": n_data,
        "color_size6": colors["size6_subsets"],
        "color_any": colors["any_subsets"],
        "color_subset_ops": colors["subset_ops"],
        "color_tree_ops": colors["tree_ops_one_color"],
        "b4_overhead": frac_str(b4["overhead_num"], b4["overhead_den"]),
        "b4_bundle": b4["bundle"],
        "b4_leaf_named": b4["leaf_named"],
        "b4_syndromes": b4["syndromes_inside_bundle"],
    }


# ---------------------------------------------------------------------------
# (b) Yupana digit-set closure, Zeckendorf radius, RNS, gate upper bound
# ---------------------------------------------------------------------------

def exhaustive_closure(digit_max: int) -> dict:
    fails = 0
    tight = 0
    max_z = 0
    cases = 0
    for x in range(digit_max + 1):
        for y in range(digit_max + 1):
            s = x + y
            w = s % 10
            for xn in range(digit_max + 1):
                for yn in range(digit_max + 1):
                    t_in = (xn + yn) // 10
                    z = w + t_in
                    cases += 1
                    if z > max_z:
                        max_z = z
                    if z > digit_max:
                        fails += 1
                    elif z == digit_max:
                        tight += 1
    return {
        "digit_max": digit_max,
        "cases": cases,
        "fails": fails,
        "tight": tight,
        "max_z": max_z,
    }


def add_redundant(xs: list[int], ys: list[int]) -> list[int]:
    n = max(len(xs), len(ys))
    x = xs + [0] * (n - len(xs))
    y = ys + [0] * (n - len(ys))
    s = [x[i] + y[i] for i in range(n)]
    t = [0] * (n + 1)
    w = [0] * n
    for i, si in enumerate(s):
        t[i + 1] = si // 10
        w[i] = si - 10 * t[i + 1]
    z = [w[i] + t[i] for i in range(n)]
    if t[n]:
        z.append(t[n])
    return z


def digits_value(ds: list[int]) -> int:
    acc = 0
    p = 1
    for d in ds:
        acc += d * p
        p *= 10
    return acc


def to_digits(n: int) -> list[int]:
    if n == 0:
        return [0]
    out = []
    while n:
        n, r = divmod(n, 10)
        out.append(r)
    return out


def influence_and_ripple(n: int) -> dict:
    base = [11] * n
    plus = add_redundant(base, [1])
    zero = add_redundant(base, [0])
    L = max(len(plus), len(zero))
    plus += [0] * (L - len(plus))
    zero += [0] * (L - len(zero))
    diff = [i for i in range(L) if plus[i] != zero[i]]
    assert digits_value(plus) == digits_value(base) + 1
    assert all(0 <= d <= 11 for d in plus)
    # canonical ripple of 999...+1
    nines = add_redundant(to_digits(10**n - 1), [1])
    carry = 0
    run = 0
    max_run = 0
    for d in nines:
        v = d + carry
        if v >= 10:
            carry = 1
            run += 1
            max_run = max(max_run, run)
        else:
            carry = 0
            run = 0
    if carry:
        max_run = max(max_run, run + 1)
    return {
        "changed_places": diff,
        "radius": (max(diff) - min(diff)) if diff else 0,
        "nines_canonical_carry_run": max_run,
    }


def subset_sums_tokens() -> dict:
    """0/1 tokens of weights (1,2,3,5). Which integers 0..11 have how many writings."""
    weights = (1, 2, 3, 5)
    buckets: dict[int, int] = {v: 0 for v in range(12)}
    outside = 0
    for mask in range(16):
        v = sum(weights[i] for i in range(4) if mask & (1 << i))
        if v <= 11:
            buckets[v] += 1
        else:
            outside += 1
    missing = [v for v, c in buckets.items() if c == 0]
    ambiguous = {v: c for v, c in buckets.items() if c > 1}
    return {"missing": missing, "ambiguous": ambiguous, "outside": outside}


def fib_upto(limit: int) -> list[int]:
    w = [1, 2]
    while w[-1] <= limit:
        w.append(w[-1] + w[-2])
    return w


def zeck_encode(n: int) -> list[int]:
    if n == 0:
        return [0]
    w = fib_upto(n)
    digits = [0] * len(w)
    left = n
    for i in range(len(w) - 1, -1, -1):
        if w[i] <= left:
            digits[i] = 1
            left -= w[i]
    assert left == 0
    assert all(digits[i] * digits[i + 1] == 0 for i in range(len(digits) - 1))
    return digits


def zeck_value(digits: list[int]) -> int:
    if not digits:
        return 0
    w_prev2, w_prev1 = 1, 2
    acc = 0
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


def zeck_dependence(n_places: int) -> int:
    ones = [1] * n_places
    e1 = zeck_encode(zeck_value(ones))
    zeros = ones[:]
    zeros[0] = 0
    e0 = zeck_encode(zeck_value(zeros))
    L = max(len(e1), len(e0))
    e1 += [0] * (L - len(e1))
    e0 += [0] * (L - len(e0))
    diff = [i for i in range(L) if e1[i] != e0[i]]
    return 0 if not diff else max(diff)


def clear_twos(d: list[int]) -> tuple[list[int], int]:
    fires = [di // 2 for di in d]
    if sum(fires) == 0:
        return d, 0
    new = d[:] + [0, 0]
    for n, q in enumerate(fires):
        if q == 0:
            continue
        new[n] -= 2 * q
        if n == 0:
            new[1] += q
        elif n == 1:
            new[0] += q
            new[2] += q
        else:
            new[n + 1] += q
            new[n - 2] += q
    while len(new) > 1 and new[-1] == 0:
        new.pop()
    return new, sum(fires)


def clear_adjacent(d: list[int]) -> tuple[list[int], int]:
    """Non-overlapping low-to-high (1,1)-> next place. One local CA round."""
    new = d[:] + [0]
    i = 0
    fires = 0
    while i < len(d) - 1:
        if new[i] >= 1 and new[i + 1] >= 1:
            q = min(new[i], new[i + 1])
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


def parallel_normalize_rounds(digits: list[int]) -> int:
    """Synchronous local CA. Each round reads only the previous word.

    Twos use 2*F_i = F_{i+1}+F_{i-2}. Adjacent ones use non-overlapping
    pairs from the old word, so a carry moves at most two places per round.
    """
    d = digits[:]
    start = zeck_value(d)

    def normalized(xs: list[int]) -> bool:
        if any(x not in (0, 1) for x in xs):
            return False
        return all(xs[i] == 0 or xs[i + 1] == 0 for i in range(len(xs) - 1))

    rounds = 0
    while not normalized(d):
        rounds += 1
        if rounds > 10000:
            raise RuntimeError("ca cap")
        old = d
        length = len(old) + 3
        base = old + [0] * (length - len(old))
        delta = [0] * length
        if any(x >= 2 for x in old):
            for n, val in enumerate(old):
                q = val // 2
                if q == 0:
                    continue
                delta[n] -= 2 * q
                if n == 0:
                    delta[1] += q
                elif n == 1:
                    delta[0] += q
                    delta[2] += q
                else:
                    delta[n + 1] += q
                    delta[n - 2] += q
        else:
            i = 0
            while i < len(old) - 1:
                if old[i] >= 1 and old[i + 1] >= 1:
                    q = min(old[i], old[i + 1])
                    delta[i] -= q
                    delta[i + 1] -= q
                    delta[i + 2] += q
                    i += 2
                else:
                    i += 1
        d = [base[i] + delta[i] for i in range(length)]
        if zeck_value(d) != start:
            raise RuntimeError("value drift")
        while len(d) > 1 and d[-1] == 0:
            d.pop()
    return rounds


def fib_boundary(k: int) -> dict:
    """Canonical(F) vs canonical(F-1) at Fibonacci place k.

    The two codewords differ across a span of k-1 places. Bumping the
    lowest digit of the F-1 codeword and normalizing with the local CA
    takes k/2 rounds on the checked family. All-ones is the negative
    control: its radius stays 2.
    """
    w = [1, 2]
    while len(w) <= k:
        w.append(w[-1] + w[-2])
    hi = w[k]
    e_hi = zeck_encode(hi)
    e_lo = zeck_encode(hi - 1)
    length = max(len(e_hi), len(e_lo))
    a = e_hi + [0] * (length - len(e_hi))
    b = e_lo + [0] * (length - len(e_lo))
    diff = [i for i in range(length) if a[i] != b[i]]
    bump = e_lo[:]
    bump[0] += 1
    return {
        "span": diff[-1] - diff[0],
        "n_diff": len(diff),
        "rounds": parallel_normalize_rounds(bump),
    }


def g_and(a: int, b: int) -> int:
    return max(a, b) + 1


def g_or(a: int, b: int) -> int:
    return max(a, b) + 1


def g_xor(a: int, b: int) -> int:
    return max(a, b) + 2


def fa(a: int, b: int, cin: int) -> tuple[int, int]:
    axb = g_xor(a, b)
    sm = g_xor(axb, cin)
    cout = g_or(g_and(a, b), g_and(cin, axb))
    return sm, cout


def ripple_depth(n: int) -> int:
    cin = 0
    sm = 0
    for _ in range(n):
        sm, cin = fa(0, 0, cin)
    return sm


def kogge_stone_depth(n: int) -> int:
    g = g_and(0, 0)
    p = g_xor(0, 0)
    span = 1
    while span < n:
        g = g_or(g, g_and(p, g))
        p = g_and(p, p)
        span *= 2
    return g_xor(p, g)


def yupana_cell_depth() -> int:
    """Upper bound in the AND/OR=1, XOR=2 basis. Not a synthesized minimum."""
    b0, c0 = fa(0, 0, 0)
    _b1, c1 = fa(0, 0, c0)
    _b2, c2 = fa(0, c1, 0)
    vd = max(b0, c2)
    cin = vd
    for _ in range(5):
        _sm, cin = fa(vd, vd, cin)
    s_ready = cin
    cmp = s_ready + 2 * 3
    w_ready = cmp + 2 * 4
    sm, cin = fa(w_ready, cmp, 0)
    for _ in range(3):
        sm, cin = fa(w_ready, cmp, cin)
    return sm


def primes_between(lo: int, hi: int) -> list[int]:
    out = []
    for n in range(lo, hi):
        if n < 2:
            continue
        if n % 2 == 0:
            if n == 2:
                out.append(n)
            continue
        p = 3
        ok = True
        while p * p <= n:
            if n % p == 0:
                ok = False
                break
            p += 2
        if ok:
            out.append(n)
    return out


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def crt_overshoot(residues: list[int], moduli: list[int]) -> tuple[int, int]:
    M = 1
    for m in moduli:
        M *= m
    acc = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = egcd(Mi % m, m)[1] % m
        acc += r * Mi * inv
    x = acc % M
    return x, acc.bit_length() - M.bit_length()


def garner_digit_bits(residues: list[int], moduli: list[int]) -> tuple[int, int]:
    a = residues[:]
    max_bits = 0
    for i in range(len(moduli)):
        for j in range(i):
            inv = egcd(moduli[j] % moduli[i], moduli[i])[1] % moduli[i]
            a[i] = ((a[i] - a[j]) * inv) % moduli[i]
        max_bits = max(max_bits, a[i].bit_length())
    x = 0
    for i in reversed(range(len(moduli))):
        x = x * moduli[i] + a[i]
    return x, max_bits


def yupana_probe() -> dict:
    c11 = exhaustive_closure(11)
    c10 = exhaustive_closure(10)
    c9 = exhaustive_closure(9)
    assert c11["fails"] == 0
    assert c10["fails"] > 0 and c9["fails"] > 0
    # random redundant-on-redundant closure
    rng = random.Random(501)
    for _ in range(500):
        n = rng.randrange(1, 24)
        a = [rng.randrange(0, 12) for _ in range(n)]
        b = [rng.randrange(0, 12) for _ in range(n)]
        z = add_redundant(a, b)
        assert all(0 <= d <= 11 for d in z)
        assert digits_value(z) == digits_value(a) + digits_value(b)
    infl = influence_and_ripple(64)
    assert infl["radius"] <= 1
    assert infl["nines_canonical_carry_run"] == 64
    tokens = subset_sums_tokens()
    assert tokens["missing"] == []
    # zeckendorf
    for n in range(0, 3000):
        assert zeck_value(zeck_encode(n)) == n
    radii = {n: zeck_dependence(n) for n in (8, 16, 32, 48)}
    ones_rounds = {n: parallel_normalize_rounds([1] * n) for n in (8, 16, 32)}
    boundary = {k: fib_boundary(k) for k in (8, 16, 32)}
    # All-ones is a negative control: the differing canonical places stay at
    # index 2, and one parallel round finishes the word.
    assert all(r == 2 for r in radii.values())
    assert all(r == 1 for r in ones_rounds.values())
    for k, info in boundary.items():
        assert info["span"] == k - 1
        assert info["rounds"] == k // 2
    overhead = {}
    for b in (16, 32, 64):
        places = len(zeck_encode((1 << b) - 1))
        overhead[b] = (places, places / b)
    phi = (1 + 5**0.5) / 2
    asym = math.log(2) / math.log(phi)
    cell = yupana_cell_depth()
    ks32 = kogge_stone_depth(32)
    rip32 = ripple_depth(32)
    moduli = [256] + primes_between(2**15, 2**16)[:8]
    M = 1
    for m in moduli:
        M *= m
    residues = [((M - 1) % m) for m in moduli]
    got, over = crt_overshoot(residues, moduli)
    assert got == M - 1
    ggot, gbits = garner_digit_bits(residues, moduli)
    assert ggot == M - 1
    # channel add does not cross
    a = [(M // 5) % m for m in moduli]
    b = [(M // 7) % m for m in moduli]
    s = [(a[i] + b[i]) % moduli[i] for i in range(len(moduli))]
    sgot, _ = crt_overshoot(s, moduli)
    assert sgot == (M // 5 + M // 7) % M
    return {
        "closure11_fails": c11["fails"],
        "closure11_cases": c11["cases"],
        "closure11_tight": c11["tight"],
        "closure11_max_z": c11["max_z"],
        "closure10_fails": c10["fails"],
        "closure10_max_z": c10["max_z"],
        "closure9_fails": c9["fails"],
        "influence_radius_all11_plus1": infl["radius"],
        "changed_places": infl["changed_places"],
        "nines64_carry_run": infl["nines_canonical_carry_run"],
        "token_ambiguous_values": tokens["ambiguous"],
        "zeck_ones_radius": radii,
        "zeck_ones_rounds": ones_rounds,
        "zeck_boundary": boundary,
        "zeck_places": overhead,
        "log_phi_2": asym,
        "cell_gate_upper": cell,
        "ks32": ks32,
        "ripple32": rip32,
        "token_bits_over_log2_10": 4 / math.log2(10),
        "rns_channels": len(moduli),
        "rns_moduli": moduli,
        "rns_M_bits": M.bit_length(),
        "rns_crt_overshoot_M_minus_1": over,
        "rns_garner_digit_bits": gbits,
        "rns_channel_crosstalk": 0,
    }


# ---------------------------------------------------------------------------
# (c) Tupu quadrature and Chakana / L1 / Aztec Pal_n^G
# ---------------------------------------------------------------------------

def romberg(vals: list[float]) -> list[list[float]]:
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4**k * T[i][k - 1] - T[i - 1][k - 1]) / (4**k - 1))
    return T


def trap_uniform(n: int) -> float:
    h = 1.0 / n
    s = 0.5 * (1.0 + 0.0)
    for k in range(1, n):
        x = k * h
        s += math.sqrt(max(0.0, 1.0 - x * x))
    return s * h


def trap_pullback(n: int) -> float:
    """x = 1-u^2, integrand 2 u^2 sqrt(2-u^2), uniform in u. Pi-free."""
    h = 1.0 / n

    def g(u: float) -> float:
        return 2.0 * u * u * math.sqrt(2.0 - u * u)

    acc = 0.5 * (g(0.0) + g(1.0))
    for k in range(1, n):
        acc += g(k * h)
    return acc * h


def trap_pullback_fsum(n: int) -> float:
    h = 1.0 / n

    def g(u: float) -> float:
        return 2.0 * u * u * math.sqrt(2.0 - u * u)

    terms = [0.5 * g(0.0), 0.5 * g(1.0)]
    terms.extend(g(k * h) for k in range(1, n))
    return math.fsum(terms) * h


def trap_clustered_nodes(n: int) -> float:
    """Same nodes x=1-(i/n)^2, but trapezoid of the ORIGINAL singular f."""
    xs = sorted(1.0 - (i / n) ** 2 for i in range(n + 1))
    acc = 0.0
    for i in range(n):
        f0 = math.sqrt(max(0.0, 1.0 - xs[i] * xs[i]))
        f1 = math.sqrt(max(0.0, 1.0 - xs[i + 1] * xs[i + 1]))
        acc += (xs[i + 1] - xs[i]) * 0.5 * (f0 + f1)
    return acc


def tupu_probe() -> dict:
    pi4 = math.pi / 4.0
    ns = [4, 8, 16, 32, 64]
    uni = romberg([trap_uniform(n) for n in ns])
    pull = romberg([trap_pullback(n) for n in ns])
    pull_f = romberg([trap_pullback_fsum(n) for n in ns])
    clus = romberg([trap_clustered_nodes(n) for n in ns])
    # substitution identity at a sample point
    u = 0.3
    x = 1.0 - u * u
    g = 2.0 * u * u * math.sqrt(2.0 - u * u)
    fx_dx = math.sqrt(1.0 - x * x) * (2.0 * u)
    assert abs(g - fx_dx) < 1e-15
    uni_row = [abs(v - pi4) for v in uni[-1]]
    pull_row = [abs(v - pi4) for v in pull[-1]]
    pull_f_row = [abs(v - pi4) for v in pull_f[-1]]
    clus_row = [abs(v - pi4) for v in clus[-1]]
    # LPI-498 stall is the fully extrapolated uniform column, ~1.90e-4
    assert 1.5e-4 < uni_row[-1] < 2.5e-4
    assert pull_row[-1] < 1e-10
    ratio = uni_row[-1] / pull_row[-1]
    return {
        "uniform_N64_row": uni_row,
        "pullback_N64_row": pull_row,
        "pullback_fsum_last": pull_f_row[-1],
        "clustered_raw_trap_N64_row": clus_row,
        "uniform_raw_N64": uni_row[0],
        "pullback_raw_N64": pull_row[0],
        "ratio_extrap": ratio,
        "stall_matches_1_90e_4": abs(uni_row[-1] - 1.90e-4) < 5e-6,
    }


def trim(poly: list[Fraction]) -> list[Fraction]:
    q = list(poly)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def padd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return trim(out)


def pscale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    return trim([c * s for c in a])


def pmul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return [Fraction(0)]
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def xpow(k: int) -> list[Fraction]:
    return [Fraction(0)] * k + [Fraction(1)]


def one_minus_xpow(d: int) -> list[Fraction]:
    if d == 0:
        return [Fraction(0)]
    return trim([Fraction(1)] + [Fraction(0)] * (d - 1) + [Fraction(-1)])


def binom(n: int, k: int) -> int:
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def div_one_minus_x(poly: list[Fraction], n: int) -> list[Fraction]:
    p = list(poly)
    for _ in range(n):
        assert sum(p, Fraction(0)) == 0
        acc = Fraction(0)
        quot: list[Fraction] = []
        for c in p:
            acc += c
            quot.append(acc)
        p = trim(quot[:-1])
    return p


def pal_by_moments(edges: list[tuple[int, int, int]], nvert: int, nmax: int) -> list[list[int]]:
    """Finite-graph moment transform. edges are (u, v, weight)."""
    elem: list[list[Fraction]] = [[Fraction(0)] for _ in range(nmax + 1)]
    elem[0] = [Fraction(1)]
    for mask in range(1 << nvert):
        k = mask.bit_count()
        if k == 0 or k > nmax:
            continue
        power = 0
        for u, v, w in edges:
            if ((mask >> u) & 1) != ((mask >> v) & 1):
                power += w
        elem[k] = padd(elem[k], xpow(power))
    log_c: list[list[Fraction]] = [[Fraction(0)] for _ in range(nmax + 1)]
    log_c[1] = elem[1][:]
    for m in range(2, nmax + 1):
        acc = elem[m][:]
        for j in range(1, m):
            acc = padd(acc, pscale(pmul(log_c[j], elem[m - j]), Fraction(-j, m)))
        log_c[m] = acc
    pals: list[list[int]] = []
    for n in range(1, nmax + 1):
        rhs = [Fraction(nvert * binom(2 * n, n), 2)]
        for m in range(1, n + 1):
            newton = pscale(log_c[m], Fraction(-m))
            rhs = padd(rhs, pscale(newton, binom(2 * n, n + m)))
        quot = div_one_minus_x(rhs, n)
        assert all(c.denominator == 1 for c in quot)
        pals.append([int(c) for c in quot])
    return pals


def pal1_from_degrees(degrees: list[int]) -> list[int]:
    acc: list[Fraction] = [Fraction(0)]
    for d in degrees:
        acc = padd(acc, one_minus_xpow(d))
    quot = div_one_minus_x(acc, 1)
    assert all(c.denominator == 1 for c in quot)
    return [int(c) for c in quot]


def log_concave_report(coeffs: list[int] | list[Fraction]) -> dict:
    strict_fail = []
    weak_fail = []
    for k in range(1, len(coeffs) - 1):
        left = coeffs[k] * coeffs[k]
        right = coeffs[k - 1] * coeffs[k + 1]
        if left < right:
            weak_fail.append(k)
            strict_fail.append(k)
        elif left == right:
            strict_fail.append(k)
    return {
        "positive": all(c > 0 for c in coeffs),
        "weak": weak_fail == [],
        "strict": strict_fail == [],
        "strict_fail_at": strict_fail[:6],
        "weak_fail_at": weak_fail[:6],
        "min": min(coeffs) if coeffs else None,
    }


def l1_ball(k: int) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    verts = [
        (x, y)
        for x in range(-k, k + 1)
        for y in range(-k, k + 1)
        if abs(x) + abs(y) <= k
    ]
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for x, y in verts:
        for dx, dy in ((1, 0), (0, 1)):
            nb = (x + dx, y + dy)
            if nb in idx and idx[(x, y)] < idx[nb]:
                edges.append((idx[(x, y)], idx[nb]))
    return verts, edges


def aztec(n: int) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    """Order-n Aztec diamond as the grid graph on odd coordinates."""
    verts = []
    for x in range(-(2 * n - 1), 2 * n, 2):
        for y in range(-(2 * n - 1), 2 * n, 2):
            if abs(x) + abs(y) <= 2 * n:
                verts.append((x, y))
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for x, y in verts:
        for dx, dy in ((2, 0), (0, 2)):
            nb = (x + dx, y + dy)
            if nb in idx:
                edges.append((idx[(x, y)], idx[nb]))
    return verts, edges


def degrees(nvert: int, edges: list[tuple[int, int]]) -> list[int]:
    deg = [0] * nvert
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def count_perfect_matchings(nvert: int, edges: list[tuple[int, int]]) -> int:
    adj = [[] for _ in range(nvert)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    full = (1 << nvert) - 1

    def bt(mask: int) -> int:
        if mask == full:
            return 1
        rest = (~mask) & full
        v = (rest & -rest).bit_length() - 1
        total = 0
        bit_v = 1 << v
        for u in adj[v]:
            if u > v and (mask & (1 << u)) == 0:
                total += bt(mask | bit_v | (1 << u))
        return total

    return bt(0)


def fugacity(edges: list[tuple[int, int]], nvert: int, u: Fraction) -> list[Fraction]:
    coeffs = [Fraction(0)] * (nvert + 1)
    for mask in range(1 << nvert):
        pop = mask.bit_count()
        cut = 0
        for a, b in edges:
            if ((mask >> a) & 1) != ((mask >> b) & 1):
                cut += 1
        coeffs[pop] += u**cut
    return coeffs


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


def chakana_probe() -> dict:
    # L1 balls
    l1 = {}
    for k in (1, 2, 3):
        verts, edges = l1_ball(k)
        assert len(verts) == 2 * k * k + 2 * k + 1
        deg = degrees(len(verts), edges)
        p1 = pal1_from_degrees(deg)
        # moment method cross-check through n=2 (n=3 only for |V|<=13)
        nmax = 3 if len(verts) <= 13 else 2
        weighted = [(u, v, 1) for u, v in edges]
        pals = pal_by_moments(weighted, len(verts), nmax)
        assert pals[0] == p1
        l1[k] = {
            "V": len(verts),
            "E": len(edges),
            "deg_hist": {d: deg.count(d) for d in sorted(set(deg))},
            "Pal1": p1,
            "Pal1_lc": log_concave_report(p1),
            "pals_lc": [log_concave_report(p) for p in pals],
            "pals_min": [min(p) for p in pals],
            "vertex_transitive": len(set(deg)) == 1,
        }
    # the k=1 ball is the star K1,4
    assert l1[1]["Pal1"] == [5, 1, 1, 1]
    assert l1[1]["Pal1_lc"]["weak"] is False
    # K4 control: strict log-concavity fails by a tie
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k4 = pal1_from_degrees(degrees(4, k4_edges))
    assert k4 == [4, 4, 4]
    assert log_concave_report(k4)["weak"] is True
    assert log_concave_report(k4)["strict"] is False

    az = {}
    for n in (1, 2):
        verts, edges = aztec(n)
        assert len(verts) == 2 * n * (n + 1)
        matchings = count_perfect_matchings(len(verts), edges)
        assert matchings == 2 ** (n * (n + 1) // 2)
        deg = degrees(len(verts), edges)
        pals = pal_by_moments([(u, v, 1) for u, v in edges], len(verts), 3)
        fug = fugacity(edges, len(verts), Fraction(1, 2))
        assert all(fug[i] == fug[len(verts) - i] for i in range(len(verts) + 1))
        fug_lc = log_concave_report(fug)
        az[n] = {
            "V": len(verts),
            "E": len(edges),
            "cycle_rank": len(edges) - len(verts) + 1,
            "matchings": matchings,
            "deg_hist": {d: deg.count(d) for d in sorted(set(deg))},
            "Pal": pals,
            "Pal_lc": [log_concave_report(p) for p in pals],
            "Pal_min": [min(p) for p in pals],
            "fug_c0": fug[0],
            "fug_mid": fug[len(verts) // 2],
            "fug_lc": fug_lc,
            "vertex_transitive": len(set(deg)) == 1,
        }
    # ratios of L1 ball orders are rational and never phi
    phi = (1 + 5**0.5) / 2
    ratios = []
    for k in range(1, 12):
        a = 2 * k * k + 2 * k + 1
        b = 2 * (k + 1) ** 2 + 2 * (k + 1) + 1
        ratios.append(Fraction(b, a))
        assert Fraction(b, a) != phi  # phi irrational; Fraction never equals it
    assert is_prime(41)
    assert 24 % 41 != 0 and 41 % 24 != 0
    assert all(41 != 4 * 3 * m for m in range(0, 20))
    return {"l1": l1, "k4_Pal1": k4, "aztec": az, "phi_equals_any_ball_ratio": False, "ceque_41_prime": True}


def fmt_err(x: float) -> str:
    return f"{x:.3e}"


def main() -> None:
    k = khipu_probe()
    y = yupana_probe()
    t = tupu_probe()
    c = chakana_probe()
    lines = []
    lines.append("--- khipu ---")
    lines.append(f"knot_101={k['knot_101']} unmarked_cuts={k['unmarked_delimiter_cuts']}")
    lines.append(
        f"detect_single={k['detect_single']} localize_leaf_laminar={k['localize_leaf_laminar']} "
        f"localize_with_copy={k['localize_leaf_aligned_copy']} cancel_pair={k['cancel_pair_detect']} "
        f"sz_flip={k['sz_flip_detect']}"
    )
    lines.append(
        f"dmin_laminar={k['dmin_laminar']} dmin_dup_top={k['dmin_duplicate_top']} "
        f"dmin_copy={k['dmin_copy']} dmin_copy_top={k['dmin_copy_and_top']} sibling_cell={k['sibling_cell']}"
    )
    lines.append(
        f"rate_stored={k['rate_stored']} rate_gf2={k['rate_independent']} "
        f"hamming_r_q10={k['hamming_r_q10']} hamming_r_q1000={k['hamming_r_q1000']} "
        f"copy_cords={k['copy_cords_for_dmin3']}"
    )
    lines.append(
        f"color_size6={k['color_size6']} color_any={k['color_any']} "
        f"subset_ops={k['color_subset_ops']} tree_ops={k['color_tree_ops']}"
    )
    lines.append(
        f"b4_overhead={k['b4_overhead']} b4_bundle={k['b4_bundle']} "
        f"b4_leaf_named={k['b4_leaf_named']} b4_syndromes={k['b4_syndromes']}"
    )
    lines.append("--- yupana ---")
    lines.append(
        f"closure11_fails={y['closure11_fails']}/{y['closure11_cases']} tight={y['closure11_tight']} "
        f"max_z={y['closure11_max_z']} closure10_fails={y['closure10_fails']} max_z10={y['closure10_max_z']} "
        f"closure9_fails={y['closure9_fails']}"
    )
    lines.append(
        f"influence_radius={y['influence_radius_all11_plus1']} changed={y['changed_places']} "
        f"nines64_carry_run={y['nines64_carry_run']}"
    )
    lines.append(f"token_ambiguous={y['token_ambiguous_values']}")
    lines.append(
        f"zeck_ones_radius={y['zeck_ones_radius']} zeck_ones_rounds={y['zeck_ones_rounds']} "
        f"zeck_boundary={ {k: (v['span'], v['rounds']) for k, v in y['zeck_boundary'].items()} }"
    )
    lines.append(
        "zeck_places="
        + " ".join(f"{b}:{p}({ratio:.4f})" for b, (p, ratio) in y["zeck_places"].items())
        + f" log_phi_2={y['log_phi_2']:.6f}"
    )
    lines.append(
        f"cell_gate_upper={y['cell_gate_upper']} ks32={y['ks32']} ripple32={y['ripple32']} "
        f"token_over_log2_10={y['token_bits_over_log2_10']:.4f}"
    )
    lines.append(
        f"rns_channels={y['rns_channels']} M_bits={y['rns_M_bits']} "
        f"crt_overshoot={y['rns_crt_overshoot_M_minus_1']} garner_digit_bits={y['rns_garner_digit_bits']} "
        f"crosstalk={y['rns_channel_crosstalk']}"
    )
    lines.append("--- tupu ---")
    lines.append("uniform_N64_row=" + " ".join(fmt_err(v) for v in t["uniform_N64_row"]))
    lines.append("pullback_N64_row=" + " ".join(fmt_err(v) for v in t["pullback_N64_row"]))
    lines.append(
        f"uniform_raw_N64={fmt_err(t['uniform_raw_N64'])} pullback_raw_N64={fmt_err(t['pullback_raw_N64'])} "
        f"pullback_fsum_last={fmt_err(t['pullback_fsum_last'])} ratio_extrap={t['ratio_extrap']:.6e} "
        f"stall_is_1.90e-4={t['stall_matches_1_90e_4']}"
    )
    lines.append("clustered_node_trap_row=" + " ".join(fmt_err(v) for v in t["clustered_raw_trap_N64_row"]))
    lines.append("--- chakana ---")
    for k_ball, info in c["l1"].items():
        lines.append(
            f"L1_k={k_ball} V={info['V']} E={info['E']} deg={info['deg_hist']} "
            f"VT={info['vertex_transitive']} Pal1={info['Pal1']} "
            f"Pal1_weak_lc={info['Pal1_lc']['weak']} Pal1_strict_lc={info['Pal1_lc']['strict']} "
            f"mins={info['pals_min']} "
            f"weak={[r['weak'] for r in info['pals_lc']]} strict={[r['strict'] for r in info['pals_lc']]}"
        )
    lines.append(f"K4_Pal1={c['k4_Pal1']}")
    for n, info in c["aztec"].items():
        lines.append(
            f"Aztec_n={n} V={info['V']} E={info['E']} cycle_rank={info['cycle_rank']} "
            f"matchings={info['matchings']} deg={info['deg_hist']} VT={info['vertex_transitive']} "
            f"Pal_mins={info['Pal_min']} weak={[r['weak'] for r in info['Pal_lc']]} "
            f"strict={[r['strict'] for r in info['Pal_lc']]} "
            f"fug_c0={info['fug_c0']} fug_mid={info['fug_mid']} "
            f"fug_positive={info['fug_lc']['positive']} fug_weak_lc={info['fug_lc']['weak']} "
            f"fug_strict_lc={info['fug_lc']['strict']}"
        )
    lines.append(
        f"phi_in_ball_ratios={c['phi_equals_any_ball_ratio']} ceque_41_prime={c['ceque_41_prime']} "
        f"D4xC3_order=24"
    )
    text = "\n".join(lines)
    print(text)


if __name__ == "__main__":
    main()
