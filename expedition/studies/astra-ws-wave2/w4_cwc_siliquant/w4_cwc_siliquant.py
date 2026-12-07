#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Block-24 packing certificate and reproducible, CPU-only shape/gain experiment."""

import argparse
from fractions import Fraction
import itertools
import json
import math
import os
import random


N = 24
W = 6
EVEN = tuple(i for i in range(64) if i.bit_count() % 2 == 0)
REGIMES = ("sparse_6_heavy_outlier", "heavy_tailed_pareto_laplace",
           "isotropic_gaussian", "hadamard_flattened_destructive")
EV, FULL, SP, DENSE, TWO, RTN = METHODS = (
    "cwc_even_32M", "cwc_full_64M", "matched_random_sparse_null",
    "matched_random_dense_sphere_null", "matched_rate_scalar_rtn_top2",
    "scalar_rtn_dense_1bit")


def require(ok, code, detail):
    if not ok:
        raise ValueError(f"{code}: {detail}")


def gf4_mul(x, y):
    """Polynomial basis, z^2 = z + 1."""
    zy = (y << 1) ^ (7 if y & 2 else 0)
    return (y if x & 1 else 0) ^ (zy if x & 2 else 0)


def construct():
    """64 transversal hexads and twelve two-group hexads, no search table."""
    code = []
    for a, b, c in itertools.product(range(4), repeat=3):
        symbols = [gf4_mul(a, gf4_mul(x, x)) ^ gf4_mul(b, x) ^ c
                   for x in range(4)] + [a, b]
        code.append(sum(1 << (4*g + v) for g, v in enumerate(symbols)))
    # K6 minus a matching: each group uses its four distinct triples once.
    nbr = [[h for h in range(6) if h not in (g, g ^ 1)] for g in range(6)]
    for g, hs in enumerate(nbr):
        for slot, h in enumerate(hs):
            if g < h:
                lhs = (15 ^ (1 << slot)) << (4*g)
                rhs = (15 ^ (1 << nbr[h].index(g))) << (4*h)
                code.append(lhs | rhs)
    return tuple(code)


def coordinates(mask):
    return tuple(i for i in range(N) if mask >> i & 1)


def verify_code(code):
    require(len(code) > 1, "W4_SIZE", "need at least two supports")
    degrees = [0] * N
    for u in code:
        require(type(u) is int and 0 <= u < 1 << N and u.bit_count() == W,
                "W4_WEIGHT_VIOLATION", "expected a weight-six 24-bit mask")
        for i in coordinates(u):
            degrees[i] += 1
    distance = N
    for u, v in itertools.combinations(code, 2):
        d = (u ^ v).bit_count()
        require((u & v).bit_count() <= 2 and d >= 8,
                "W4_OVERLAP_VIOLATION", "two supports share a triple")
        distance = min(distance, d)
    require(max(degrees) <= 23, "W4_DEGREE", "degree exceeds Johnson link bound")
    return {"size": len(code), "min_hamming": distance, "degrees": degrees,
            "max_degree": max(degrees), "pairs_checked": math.comb(len(code), 2)}


def check_even(mask):
    require(type(mask) is int and 0 <= mask < 64 and not mask.bit_count() % 2,
            "W4_SIGN_PARITY_VIOLATION", "not an even six-bit sign mask")


def lift_minimum(code, signs, floor):
    """Exact reduction, not sampling: zero disagreements minimizes each cross pair."""
    require(0 in signs and len(signs) > 1 and len(set(signs)) == len(signs)
            and all(type(m) is int and 0 <= m < 64 for m in signs),
            "W4_SIGN_FAMILY", "need distinct signs including all-positive")
    cross = verify_code(code)["min_hamming"]
    same = min(4 * (s ^ t).bit_count() for s, t in itertools.combinations(signs, 2))
    actual = min(same, cross)
    require(actual >= floor, "W4_MIN_EUCLID_VIOLATION", f"minimum is {actual}")
    return actual


def verify_cover(universe, cliques):
    flat = [v for clique in cliques for v in clique]
    valid = (len(flat) == len(set(flat)) == len(universe) and
             set(flat) == set(universe) and
             all((u & v).bit_count() >= 3 for clique in cliques
                 for u, v in itertools.combinations(clique, 2)))
    require(valid, "W4_CLIQUE_COVER_INVALID", "not a partition into conflict cliques")


def even_score(total, minimum, negatives):
    return total - 2 * minimum if negatives.bit_count() % 2 else total


def decode_even(x):
    require(len(x) == W, "W4_DECODER_WIDTH", "need six coordinates")
    magnitudes = tuple(map(abs, x))
    greedy = sum(1 << i for i, v in enumerate(x) if v < 0)
    j = min(range(W), key=magnitudes.__getitem__)
    score = even_score(sum(magnitudes), magnitudes[j], greedy)
    return (greedy ^ (1 << j) if greedy.bit_count() % 2 else greedy), score


def verify_decision(x, mask):
    check_even(mask)
    actual = sum(-v if (mask >> i) & 1 else v for i, v in enumerate(x))
    _, optimum = decode_even(x)
    require(actual == optimum, "W4_DECODER_SUBOPTIMAL", "smaller attained inner product")


def hadamard24():
    squares = {i*i % 23 for i in range(1, 23)}
    return ((1,) * 24,) + tuple(
        (1,) + tuple(1 if (i-j) % 23 in squares else -1 for j in range(23))
        for i in range(23))


def exact_oracle(code, decoder, h):
    """Reference calculations: expand coordinates and signs, no production scorers."""
    def ensure(ok, what):
        if not ok:
            raise ValueError("W4_ORACLE: " + what)

    rows = [tuple(int(c) for c in f"{m:024b}"[::-1]) for m in code]
    pairs = 0
    for a, b in itertools.combinations(rows, 2):
        q = sum(i*j for i, j in zip(a, b))
        d = sum(i != j for i, j in zip(a, b))
        sq = sum((i-j)**2 for i, j in zip(a, b))
        ensure(sum(a) == sum(b) == 6 and d == sq and d+2*q == 12 and q <= 2
               and Fraction(q, 6) <= Fraction(1, 3), "binary identity or packing")
        pairs += 1
    signs = [s for s in itertools.product((1, -1), repeat=6) if math.prod(s) == 1]
    rng = random.Random(6429)
    vectors = [(0,)*6, (-1, 1, 1, 1, 1, 1), (-1, 0, 2, 3, 4, 5)] + [
        tuple(rng.randrange(-16, 17) for _ in range(6)) for _ in range(47)]
    for x in vectors:
        optimum = max(sum(a*b for a, b in zip(x, s)) for s in signs)
        m, reported = decoder(x)
        chosen = tuple(-1 if m & 2**i else 1 for i in range(6))
        ensure(0 <= m < 64 and chosen in signs and
               sum(a*b for a, b in zip(x, chosen)) == reported == optimum, "decoder")

    ensure(len(h) == 24 and all(len(r) == 24 and all(abs(i) == 1 for i in r) for r in h)
           and all(sum(a*b for a, b in zip(r, s)) == (24 if i == j else 0)
                   for i, r in enumerate(h) for j, s in enumerate(h)), "Hadamard Gram")
    active = [[i for i, bit in enumerate(r) if bit] for r in rows]
    def exhaustive_capture(x):
        energy = sum(i*i for i in x)
        best = max(sum(x[i]*b for i, b in zip(ix, s))**2 for ix in active for s in signs)
        return Fraction(best, 6*energy)
    flat = [exhaustive_capture(x) for x in h]
    aligned = exhaustive_capture(rows[0])
    ensure(max(flat) == Fraction(1, 4) and aligned == 1, "flat/aligned extremes")
    incidence = [sum(col) for col in zip(*rows)]
    ensure(sum(incidence) == 6*len(rows) and max(incidence) <= 23, "incidence")
    bounds = [Fraction(24*d, 6) for d in (22, 23)] + [23+65, 32*88, 64*88]
    ensure(bounds == [88, 92, 88, 2816, 5632], "bound arithmetic")
    return {"identity_pairs": pairs, "decoder_cases": len(vectors), "decoder_mismatches": 0,
            "flat_rows_checked": len(flat), "max_flat_cos2": str(max(flat)),
            "aligned_cos2": str(aligned), "johnson": int(bounds[1]),
            "conditional_cover": int(bounds[2]), "low_degree": int(bounds[0]),
            "conditional_lift_sizes": bounds[3:]}


def negative_controls(code):
    tests = [
        ("W4_WEIGHT_VIOLATION", verify_code, ((31, 63),)),
        ("W4_OVERLAP_VIOLATION", verify_code, ((63, 119),)),
        ("W4_SIGN_PARITY_VIOLATION", check_even, (1,)),
        ("W4_MIN_EUCLID_VIOLATION", lift_minimum, (code, range(64), 8)),
        ("W4_CLIQUE_COVER_INVALID", verify_cover, (code[:2], [code[:2]])),
        ("W4_DECODER_SUBOPTIMAL", verify_decision, ((1, 2, 3, 4, 5, 6), 3)),
    ]
    caught = []
    for expected, f, args in tests:
        try:
            f(*args)
        except ValueError as exc:
            if str(exc).partition(":")[0] != expected:
                raise
            caught.append(expected)
        else:
            raise ValueError("W4_CONTROL_BYPASS: " + expected)
    return caught


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


fast_dot = getattr(math, "sumprod", dot)


def null_books(m, seed):
    rng = random.Random(131071 + seed)
    masks = {}
    while len(masks) < m:
        masks[sum(1 << i for i in rng.sample(range(N), W))] = None
    dense = []
    for _ in range(32*m):
        v = [rng.gauss(0, 1) for _ in range(N)]
        norm = math.sqrt(fast_dot(v, v))
        q = tuple(t/norm for t in v)
        dense.append((q, fast_dot(q, q)))
    return [(mask, coordinates(mask)) for mask in masks], dense


def sparse_scores(mags, negatives, indexed):
    best_even = best_full = 0.0
    for mask, (a, b, c, d, e, f) in indexed:
        p, q, r, s, t, u = mags[a], mags[b], mags[c], mags[d], mags[e], mags[f]
        total = p+q+r+s+t+u
        best_full = max(best_full, total)
        best_even = max(best_even, even_score(total, min(p, q, r, s, t, u), mask & negatives))
    return best_even, best_full


def projections(x, books):
    indexed, sparse_null, sphere_null = books
    mag = [abs(v) for v in x]
    neg = sum(1 << i for i, v in enumerate(x) if v < 0)
    even, full = sparse_scores(mag, neg, indexed)
    sparse, _ = sparse_scores(mag, neg, sparse_null)
    best, dense_dot, dense_norm = -1.0, 0.0, 1.0
    for q, norm2 in sphere_null:
        val = fast_dot(x, q)
        score = val*val/norm2
        if score > best:
            best, dense_dot, dense_norm = score, val, norm2
    a, b = sorted(mag, reverse=True)[:2]
    return ((even, 6), (full, 6), (sparse, 6), (dense_dot, dense_norm),
            (2*a+b, 5), (sum(mag), 24))


def blocks(seed, count, h):
    # The sparse prior is support-blind. The rotated experiment reuses each draw.
    r = random.Random(100003*seed + 971)
    scale = 1/math.sqrt(24)
    for _ in range(count):
        sparse = [r.uniform(-0.01, 0.01) for _ in range(24)]
        for i in r.sample(range(24), 6):
            sparse[i] = r.choice((-1, 1))*r.uniform(0.7, 1.3)
        tail = tuple(r.gauss(0, 1)**3 for _ in range(24))
        normal = tuple(r.gauss(0, 1) for _ in range(24))
        rotated = tuple(fast_dot(row, sparse)*scale for row in h)
        yield tuple(sparse), tail, normal, rotated


def rates(m):
    counts = (32*m, 64*m, 32*m, 32*m, 8*math.comb(24, 2), 1 << 24)
    out = {}
    for name, count in zip(METHODS, counts):
        fixed = (count-1).bit_length()
        out[name] = {"directions": count, "ideal_shape_bits": math.log2(count),
                     "shape_bits": fixed, "shape_bpw": fixed/24,
                     "gain_bits": 64, "bits_per_block": fixed+64, "bpw": (fixed+64)/24}
    return out


def benchmark(code, seeds=8, per_seed=128):
    require(seeds > 0 and per_seed > 0, "W4_BENCH_SIZE", "empty sample")
    h = hadamard24()
    indexed = tuple((m, coordinates(m)) for m in code)
    stats = {r: {q: [0., 0., math.inf, 0., math.inf, 0.] for q in METHODS}
             for r in REGIMES}
    for seed in range(seeds):
        books = (indexed, *null_books(len(code), seed))
        for batch in blocks(seed, per_seed, h):
            for r, x in zip(REGIMES, batch):
                energy = fast_dot(x, x)
                for q, (inner, norm2) in zip(METHODS, projections(x, books)):
                    gain = inner/norm2
                    captured = gain*inner/energy
                    residual = 1-captured
                    require(0 < residual <= 1, "W4_BENCH_ENERGY", "unexpected residual")
                    distortion = residual*energy
                    s = stats[r][q]
                    s[0] -= 10*math.log10(residual)
                    s[1] += captured
                    s[2], s[3] = min(s[2], distortion), max(s[3], distortion)
                    s[4], s[5] = min(s[4], residual), max(s[5], residual)
    n = seeds*per_seed
    metrics = {r: {q: {"mean_sqnr_db": s[0]/n, "mean_cos2": s[1]/n,
                       "min_squared_error": s[2], "max_squared_error": s[3],
                       "min_relative_distortion": s[4], "max_relative_distortion": s[5]}
                   for q, s in methods.items()} for r, methods in stats.items()}
    return {"seeds": list(range(seeds)), "blocks_per_seed": per_seed,
            "blocks_per_regime": n, "rates": rates(len(code)), "metrics": metrics,
            "protocol": {
                "gain": "Projection gain <x,q>/||q||^2; binary64 per block, no shared scale.",
                "rate": "Fixed-width index plus gain; ideal log2 count also shown. "
                        "Dense 1-bit RTN is a higher-rate comparator, not matched.",
                "scalar_top2": "Top two magnitudes rounded to signed levels 2:1, optimal gain.",
                "distributions": ["Uniform random 6-subset, magnitudes U[0.7,1.3], "
                                  "random signs, background U[-0.01,0.01].",
                                  "Independent cubed standard normals.",
                                  "Independent standard normals.",
                                  "Paired first regime through Paley H24 / sqrt(24)."],
                "nulls": "Fresh unique random supports and independent normalized Gaussian "
                         "directions per seed; signed gain for every method. Dense null "
                         "directions need not be antipodally paired.",
                "aggregation": "Arithmetic mean of per-block -10 log10(relative squared error)."},
            "verdict": {
                "even_beats_both_nulls_by_mean_sqnr": {
                    r: metrics[r][EV]["mean_sqnr_db"] >
                    max(metrics[r][q]["mean_sqnr_db"] for q in (SP, DENSE)) for r in REGIMES},
                "rotation_changes_even_mean_sqnr_db":
                    metrics[REGIMES[3]][EV]["mean_sqnr_db"]-metrics[REGIMES[0]][EV]["mean_sqnr_db"],
                "dense_rtn_beats_even_after_rotation":
                    metrics[REGIMES[3]][RTN]["mean_sqnr_db"] > metrics[REGIMES[3]][EV]["mean_sqnr_db"],
                "flat_ceiling_db": 10*math.log10(4/3),
                "scope": "Exact 1/4 bound requires equal magnitudes, not merely rotation."}}


def run_check():
    code = construct()
    facts = verify_code(code)
    require(facts["size"] >= 74, "W4_SIZE", "construction too small")
    for s in EVEN:
        check_even(s)
    even_min, full_min = lift_minimum(code, EVEN, 8), lift_minimum(code, range(64), 4)
    require((even_min, full_min) == (8, 4), "W4_MIN_EUCLID_VIOLATION", "not tight")
    return {"construction": {**facts, "support_masks": code, "even_size": len(EVEN)*len(code),
                             "full_size": 64*len(code), "even_min_sq": even_min,
                             "full_min_sq": full_min},
            "oracle": exact_oracle(code, decode_even, hadamard24()),
            "negative_controls": negative_controls(code), "benchmark": benchmark(code)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()
    result = run_check()
    path = os.path.join(os.path.dirname(__file__), "w4_results.json")
    with open(path, "w", encoding="ascii") as fp:
        json.dump(result, fp, indent=2, sort_keys=True, allow_nan=False)
        fp.write("\n")
    print(f"Verified {result['construction']['size']} supports; wrote w4_results.json.")


if __name__ == "__main__":
    main()
