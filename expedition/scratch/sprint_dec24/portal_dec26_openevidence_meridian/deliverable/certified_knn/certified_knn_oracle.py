#!/usr/bin/env python3
"""Certified k-nearest-neighbour exclusion: exact rationals and outward-rounded binary64.

Closed shell: with R the k-th smallest distance from q, S_k(q) = {x : d(q, x) <= R}, ties included.
A partition cell with lower bound L may be skipped only if L > R (strict). L >= R can delete tied members.

Also replays three finite facts: norm-expansion cancellation under translation, the non-uniqueness of the
rank-two Gram optimum for a regular tetrahedron, and the exact bias of the two-stratum atlas estimator.
Standard library only. Floats appear only as the object under test or inside outward rounding.
"""
import argparse
import json
import math
import random
import struct
import sys
from fractions import Fraction as F
from itertools import combinations, permutations

K = 15
OFFSETS = (0, 10 ** 4, 10 ** 6, 10 ** 12)
INF = math.inf


def need(ok, what):
    if not ok:
        raise ValueError("verification failed: " + what)


# ---------- exact distances ----------

def exact_d2(x, y):
    need(len(x) == len(y) > 0, "dimension mismatch")
    return sum((a - b) ** 2 for a, b in zip(x, y))


def kth(values, k):
    need(type(k) is int and 1 <= k <= len(values), "k outside candidate set")
    return sorted(values)[k - 1]


def closed_shell(d2, k):
    r = kth(d2.values(), k)
    return {i for i, d in d2.items() if d <= r}


def sqrt_bounds(x, bits=40):
    """Dyadic bounds on sqrt(x) for rational x >= 0, equal when the root is on the grid."""
    n, d = x.numerator << (2 * bits), x.denominator
    lo = math.isqrt(n // d)
    return F(lo, 1 << bits), F(lo if lo * lo * d == n else lo + 1, 1 << bits)


# ---------- outward-rounded binary64 ----------

def dn(x):
    return math.nextafter(x, -INF)


def up(x):
    return math.nextafter(x, INF)


def float_d2(x, y):
    """Bounds on the exact squared distance between two binary64 points."""
    need(len(x) == len(y) > 0, "dimension mismatch")
    lo = hi = 0.0
    for a, b in zip(x, y):
        need(math.isfinite(a) and math.isfinite(b), "nonfinite coordinate")
        d = a - b
        small, large = max(0.0, dn(abs(d))), up(abs(d))
        if d == 0.0:                     # a - b == 0 in binary64 only if a == b
            small = large = 0.0
        lo = max(0.0, dn(lo + max(0.0, dn(small * small))))
        hi = up(hi + up(large * large)) if large else hi
    return lo, hi


# ---------- certified search over a partition ----------

def build_cells(points, centers):
    """Assign each point to its nearest centre. A cell is (centre, exact squared radius, members)."""
    members = {c: [] for c in centers}
    for i, x in points.items():
        members[min(centers, key=lambda c: (exact_d2(x, points[c]), c))].append(i)
    return [(points[c], max(exact_d2(points[c], points[i]) for i in ids), ids) for c, ids in members.items() if ids]


def exclusion(points, cells, q, k, strict, arithmetic):
    """Scan cells outward from q. Returns (retained ids, skipped ids)."""
    need(arithmetic in ("exact", "binary64"), "arithmetic")
    need(type(k) is int and 1 <= k <= len(points), "k outside candidate set")
    # Check the proposed cover independently before counting any witnesses.
    seen = set()
    for center, radius, ids in cells:
        need(radius >= 0 and ids, "invalid cell")
        limit = radius if arithmetic == "exact" else F(radius)**2
        for i in ids:
            need(i in points and i not in seen, "partition identity")
            seen.add(i)
            delta = sum((F(v) - F(w))**2 for v, w in zip(points[i], center, strict=True))
            need(delta <= limit, "radius too small")
    need(seen == points.keys(), "partition omission")
    if arithmetic == "exact":
        def bound(c, r2):
            return max(F(0), sqrt_bounds(exact_d2(q, c))[0] - sqrt_bounds(r2)[1])

        def reach(x):
            return sqrt_bounds(exact_d2(q, x))[1]
    else:
        def bound(c, r2):
            lo, _ = float_d2(q, c)
            return max(0.0, dn(dn(math.sqrt(lo)) - r2))

        def reach(x):
            return up(math.sqrt(float_d2(q, x)[1]))
    order = sorted(((bound(c, r2), n) for n, (c, r2, _) in enumerate(cells)))
    uppers, retained, skipped = [], [], []
    for low, n in order:
        ids = cells[n][2]
        radius = kth(uppers, k) if len(uppers) >= k else None
        if radius is not None and (low > radius if strict else low >= radius):
            skipped += ids
            continue
        retained += ids
        uppers += [reach(points[i]) for i in ids]
    return set(retained), set(skipped)


def certified_members(points, q, k, self_id):
    """Decide the closed shell from binary64 intervals, resolving undecided pairs exactly."""
    need(self_id is None or self_id in points, "unknown query ID")
    box = {i: float_d2(q, x) for i, x in points.items() if i != self_id}
    r_hi = kth([b[1] for b in box.values()], k)
    near = [i for i, b in box.items() if b[0] <= r_hi]      # everything else has d > R for certain
    qf = [F(v) for v in q]
    exact = {i: exact_d2(qf, [F(v) for v in points[i]]) for i in near}
    return closed_shell(exact, k), len(box) - len(near)


# ---------- uncertified baselines ----------

def f32(x):
    return struct.unpack("f", struct.pack("f", x))[0]


def expanded_neighbours(points, i, k, single):
    """argmin of |q|^2 + |x|^2 - 2 q.x, each operation rounded to the stated format."""
    rnd = f32 if single else (lambda v: v)
    pts = {j: [rnd(v) for v in x] for j, x in points.items()} if single else points

    def dot(a, b):
        t = 0.0
        for u, v in zip(a, b):
            t = rnd(t + rnd(u * v))
        return t
    q = pts[i]
    qq = dot(q, q)
    d2 = {j: rnd(rnd(qq + dot(x, x)) - rnd(2.0 * dot(q, x))) for j, x in pts.items() if j != i}
    return set(sorted(d2, key=lambda j: (d2[j], j))[:k])


# ---------- experiments ----------

def translation(dim, n=96, seed=11):
    """Dyadic cloud on a 2^-12 grid, so that x + offset is exact in binary64 at every offset."""
    rng = random.Random(seed + dim)
    grid = 1 << 12
    base = {i: [F(rng.randrange(-4 * grid, 4 * grid + 1), grid) for _ in range(dim)] for i in range(n)}
    truth = {i: closed_shell({j: exact_d2(base[i], x) for j, x in base.items() if j != i}, K) for i in base}
    rows = []
    for offset in OFFSETS:
        moved = {i: [v + offset for v in x] for i, x in base.items()}
        need(all(F(float(v)) == v for x in moved.values() for v in x), "offset cloud must be exact in binary64")
        exact_same = all(exact_d2(moved[i], moved[j]) == exact_d2(base[i], base[j]) for i, j in combinations(base, 2))
        floats = {i: [float(v) for v in x] for i, x in moved.items()}
        hits = ruled = contained = 0
        wrong32 = wrong64 = F(0)
        for i in floats:
            shell, out = certified_members(floats, floats[i], K, i)
            hits += shell == truth[i]
            ruled += out
            for j in floats:
                lo, hi = float_d2(floats[i], floats[j])
                contained += F(lo) <= exact_d2(base[i], base[j]) <= F(hi)
            wrong32 += F(len(expanded_neighbours(floats, i, K, True) & truth[i]), K)
            wrong64 += F(len(expanded_neighbours(floats, i, K, False) & truth[i]), K)
        need(exact_same and hits == n and contained == n * n, "translation invariance")
        rows.append({"offset": offset, "exact_distances_unchanged": exact_same, "certified_recall_at_15": str(F(hits, n)),
                     "interval_containment": f"{contained}/{n * n}", "pairs_excluded_by_intervals": ruled,
                     "norm_expansion_float32_recall": f"{round(wrong32 / n * 10 ** 6) / 10 ** 6:.6f}",
                     "norm_expansion_float64_recall": f"{round(wrong64 / n * 10 ** 6) / 10 ** 6:.6f}"})
    return {"d": dim, "n": n, "k": K, "offsets": rows}


def representability_boundary():
    """Finer data does not survive the largest offset in binary64. No algorithm can recover it afterwards."""
    x, y = F(1, 2 ** 30), F(0)
    a, b = float(x + 10 ** 12), float(y + 10 ** 12)
    need(a == b and x != y, "collision")
    return {"x": "2^-30", "y": "0", "offset": 10 ** 12, "distinct_before": True, "distinct_after_rounding": False}


def exclusion_cases(dim, queries=250, n=60, seed=29):
    """Integer clouds with many exact ties. External queries, exact and binary64 arithmetic, both rules."""
    rng = random.Random(seed + dim)
    span = {2: 6, 8: 2, 24: 1}[dim]
    tally = {f"{a}_{r}": {"lost_members": 0, "failed_queries": 0, "skipped": 0} for a in ("exact", "binary64") for r in ("strict", "nonstrict")}
    ties = 0
    for case in range(queries):
        points = {i: [rng.randint(-span, span) for _ in range(dim)] for i in range(n)}
        cells = build_cells(points, rng.sample(range(n), 14))
        rounded = [(c, up(sqrt_bounds(F(r2))[1].__float__()), ids) for c, r2, ids in cells]
        need(all(F(r) ** 2 >= r2 for (_, r, _), (_, r2, _) in zip(rounded, cells)), "radius rounding")
        q = [rng.randint(-span, span) for _ in range(dim)]
        k = rng.choice((1, 3, K))
        shell = closed_shell({i: exact_d2(q, x) for i, x in points.items()}, k)
        ties += len(shell) > k
        for arithmetic, use in (("exact", [(c, F(r2), ids) for c, r2, ids in cells]), ("binary64", rounded)):
            for rule in ("strict", "nonstrict"):
                _, skipped = exclusion(points, use, q, k, rule == "strict", arithmetic)
                t = tally[f"{arithmetic}_{rule}"]
                t["lost_members"] += len(shell & skipped)
                t["failed_queries"] += bool(shell & skipped)
                t["skipped"] += len(skipped)
    need(tally["exact_strict"]["lost_members"] == 0 and tally["binary64_strict"]["lost_members"] == 0, "strict rule lost a member")
    return {"d": dim, "queries": queries, "points_per_query": n, "candidate_incidences": queries * n, "queries_with_boundary_ties": ties, **tally}


def aligned_exclusion(dim, queries=150, seed=47):
    """Balls whose nearest member faces the query, with integer centre distance and radius, so L = R occurs.

    Directions are signed axes and, for d >= 4, vectors with four entries +-1 (norm 2). The binary64 run is
    repeated at every offset: integers stay exact, so the skipped set may not change.
    """
    rng = random.Random(seed + dim)
    tally = {r: {"lost_members": 0, "failed_queries": 0, "skipped": 0} for r in ("exact_strict", "exact_nonstrict", "binary64_strict")}
    candidates = equal = unchanged = 0
    for _ in range(queries):
        q = [rng.randint(-9, 9) for _ in range(dim)]
        points, cells = {}, []
        for _ in range(12):
            v = [0] * dim
            wide = dim >= 4 and rng.random() < 0.5
            for axis in rng.sample(range(dim), 4 if wide else 1):
                v[axis] = rng.choice((-1, 1))
            norm = 2 if wide else 1
            far = rng.randint(2, 6)
            t = rng.randint(1, far - 1)                       # centre q + far v, nearest member q + (far - t) v
            center = [a + far * b for a, b in zip(q, v)]
            ids = []
            for step in (t, 0, -t):
                points[len(points)] = [a - step * b for a, b in zip(center, v)]
                ids.append(len(points) - 1)
            cells.append((center, F((norm * t) ** 2), ids))
        k = rng.choice((1, 3, 8))
        d2 = {i: exact_d2(q, x) for i, x in points.items()}
        shell, radius = closed_shell(d2, k), kth(d2.values(), k)
        candidates += len(points)
        equal += sum((math.isqrt(exact_d2(q, c)) - math.isqrt(int(r2))) ** 2 == radius for c, r2, _ in cells)
        runs = {"exact_strict": exclusion(points, cells, q, k, True, "exact")[1],
                "exact_nonstrict": exclusion(points, cells, q, k, False, "exact")[1]}
        moved = []
        for offset in OFFSETS:
            shifted = {i: [float(a + offset) for a in x] for i, x in points.items()}
            balls = [([float(a + offset) for a in c], math.sqrt(r2), ids) for c, r2, ids in cells]
            moved.append(exclusion(shifted, balls, [float(a + offset) for a in q], k, True, "binary64")[1])
        unchanged += all(m == moved[0] for m in moved)
        runs["binary64_strict"] = moved[0]
        for rule, skipped in runs.items():
            tally[rule]["lost_members"] += len(shell & skipped)
            tally[rule]["failed_queries"] += bool(shell & skipped)
            tally[rule]["skipped"] += len(skipped)
    need(tally["exact_strict"]["lost_members"] == tally["binary64_strict"]["lost_members"] == 0, "strict rule lost a member")
    need(tally["exact_nonstrict"]["failed_queries"] > 0 and unchanged == queries, "aligned family must separate the rules at every offset")
    return {"d": dim, "queries": queries, "candidate_incidences": candidates, "cells_with_L_equal_R": equal,
            "queries_with_same_skips_at_all_offsets": unchanged, **tally}


def tight_exclusion(dim):
    """Smallest failure of L >= R in dimension d: one witness, one tied point in a skipped unit cell."""
    axis = [1] + [0] * (dim - 1)
    q, near, center, tied = [0] * dim, [-1] + [0] * (dim - 1), [2 * a for a in axis], axis
    low = sqrt_bounds(F(exact_d2(q, center)))[0] - sqrt_bounds(F(exact_d2(center, tied)))[1]
    radius = sqrt_bounds(F(exact_d2(q, near)))[1]
    need(low == radius == 1 and exact_d2(q, tied) == exact_d2(q, near), "tight example")
    return {"d": dim, "L": 1, "R": 1, "strict_keeps_tied_point": not low > radius, "nonstrict_deletes_tied_point": low >= radius}


def round1_probe():
    """All 4-subsets of -5..5, all queries, k = 1, 2, 3, cells of width three."""
    cases = ties = removed = strict_bad = mutant_bad = 0
    for xs in combinations(range(-5, 6), 4):
        box = {x: 3 * (x // 3) + 1 for x in xs}
        for q in range(-5, 6):
            d = {x: abs(q - x) for x in xs}
            low = {x: max(0, abs(q - c) - 1) for x, c in box.items()}
            high = [abs(q - c) + 1 for c in box.values()]
            for k in (1, 2, 3):
                shell, r = closed_shell(d, k), kth(high, k)
                cases += 1
                ties += len(shell) > k
                removed += sum(v > r for v in low.values())
                strict_bad += any(low[x] > r for x in shell)
                mutant_bad += any(low[x] >= r for x in shell)
    need((cases, ties, removed, strict_bad, mutant_bad) == (10890, 900, 14040, 0, 108), "round 1 counts")
    return {"cases": cases, "tie_cases": ties, "removed_incidences": removed, "of": 4 * cases, "strict_failures": strict_bad, "nonstrict_failures": mutant_bad}


# ---------- Gram non-uniqueness ----------

def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def tetrahedron():
    n = 4
    H = [[F(i == j) - F(1, n) for j in range(n)] for i in range(n)]
    need(matmul(H, H) == H and trace(H) == 3, "H is a projection of rank 3")     # eigenvalues 1, 1, 1, 0

    def remove(v):
        norm = sum(x * x for x in v)
        need(sum(v) == 0, "direction must be centred")
        return [[H[i][j] - F(v[i] * v[j], norm) for j in range(n)] for i in range(n)]

    def distances(P):
        return sorted(P[i][i] + P[j][j] - 2 * P[i][j] for i, j in combinations(range(n), 2))

    def relabelled(P, Q):
        return any(all(P[s[i]][s[j]] == Q[i][j] for i in range(n) for j in range(n)) for s in permutations(range(n)))
    maps = {"square": remove([1, -1, -1, 1]), "square_relabelled": remove([1, 1, -1, -1]), "triangle_with_centre": remove([3, -1, -1, -1])}
    for name, P in maps.items():
        R = [[a - b for a, b in zip(r, s)] for r, s in zip(H, P)]
        # P is a rank-two projection, so it is a planar Gram matrix. By Eckart-Young the least residual is
        # the sum of the squared trailing eigenvalues of H, 1^2 + 0^2 = 1.
        need(matmul(P, P) == P and trace(P) == 2 and trace(matmul(R, R)) == 1, name)
    a, b, c = maps.values()
    need(a != b and relabelled(a, b) and not relabelled(a, c), "inequivalence")
    return {"H_eigenvalues": [1, 1, 1, 0], "optimal_squared_residual": 1,
            "squared_distances": {k: [str(x) for x in distances(P)] for k, P in maps.items()},
            "square_vs_triangle_equivalent_under_any_relabelling_or_rotation": False,
            "scope": "with ordered eigenvalues of the centred Gram matrix, the rank-two optimum is unique iff the second exceeds the third or the second is zero"}


# ---------- atlas estimator ----------

def absent(kept, missing, draws, g):
    """P(first `draws` arrivals all come from the stratum of size `kept`), clocks Exp(1) sqrt(N_c), g = sqrt(N1 N2)."""
    out = F(1)
    for i in range(draws):
        if kept - i <= 0:
            return F(0)
        out *= F(kept - i) / (kept - i + g)
    return out


def share_bias(n1, n2, draws, g):
    """E[post-stratified share of stratum 2] - N2/N = (N1/N) P(1 absent) - (N2/N) P(2 absent)."""
    n = n1 + n2
    return F(n1, n) * absent(n2, n1, draws, g) - F(n2, n) * absent(n1, n2, draws, g)


def enumerate_share(n1, n2, draws, g):
    """The same expectation by summing over every arrival sequence of strata. w1 : w2 = N2 : g per row."""
    w1, w2, total = F(n2), F(g), F(0)
    states = {(0, 0): F(1)}
    for _ in range(draws):
        new = {}
        for (a, b), p in states.items():
            r1, r2 = (n1 - a) * w1, (n2 - b) * w2
            for key, r in (((a + 1, b), r1), ((a, b + 1), r2)):
                if r:
                    new[key] = new.get(key, F(0)) + p * r / (r1 + r2)
        states = new
    for (a, b), p in states.items():
        mass1, mass2 = (n1 if a else 0), (n2 if b else 0)
        total += p * F(mass2, mass1 + mass2)
    mean_b = sum(p * b for (_, b), p in states.items())
    return total, mean_b


def atlas_bias():
    share, mean_b = enumerate_share(4, 1, 4, 2)
    inclusion_rare, inclusion_common = mean_b, (4 - mean_b) / 4
    need(share == F(14, 75) and share - F(1, 5) == F(-1, 75) == share_bias(4, 1, 4, 2), "Round 1 bias")
    need((inclusion_rare, inclusion_common) == (F(14, 15), F(23, 30)), "inclusion probabilities")
    checked = under = over = zero = 0
    for n1 in range(1, 37):
        for n2 in range(1, n1 + 1):
            g = math.isqrt(n1 * n2)
            if g * g != n1 * n2:
                continue
            for draws in range(1, n1 + n2):
                bias = share_bias(n1, n2, draws, g)
                need(enumerate_share(n1, n2, draws, g)[0] - F(n2, n1 + n2) == bias, "closed form")
                need(not (n2 < draws <= n1 and n1 > n2) or bias < 0, "sign when only the rare stratum can vanish")
                need(draws <= n1 or bias == 0, "no omission possible")
                checked += 1
                under, over, zero = under + (bias < 0), over + (bias > 0), zero + (bias == 0)
    # Populations with irrational sqrt(N1 N2): the omission probability decreases in g, so bounds on g suffice.
    g_lo, g_hi = sqrt_bounds(F(2500 * 2))
    miss = [absent(2500, 2, 100, g) for g in (g_hi, g_lo)]
    share = F(2, 2502)
    return {"irrational_example": {"N1": 2500, "N2": 2, "draws": 100, "omission_probability": [f"{math.floor(miss[0] * 10 ** 9)}e-9", f"{math.ceil(miss[1] * 10 ** 9)}e-9"],
                                   "bias": [f"{math.floor(-share * miss[1] * 10 ** 12)}e-12", f"{math.ceil(-share * miss[0] * 10 ** 12)}e-12"]},
            "five_points": {"expected_share": "14/75", "target": "1/5", "bias": "-1/75", "omission_probability": str(absent(4, 1, 4, F(2))),
                            "inclusion_probability_rare": str(inclusion_rare), "inclusion_probability_common": str(inclusion_common),
                            "true_horvitz_thompson_weights": [str(1 / inclusion_rare), str(1 / inclusion_common)]},
            "closed_form": "bias = (N1/N) prod_{i<m}(N2-i)/(N2-i+g) - (N2/N) prod_{i<m}(N1-i)/(N1-i+g), g = sqrt(N1 N2), m draws, zero factor once a stratum is exhausted",
            "designs_enumerated": checked, "rare_share_too_small": under, "rare_share_too_large": over, "unbiased": zero}


def invalid_inputs():
    points = {0: [0], 1: [1]}
    invalid = {"missing": [([0], 0, [0])], "duplicate": [([0], 1, [0, 0, 1])],
               "short_radius": [([0], 0, [0, 1])], "unknown": [([0], 1, [0, 2])]}
    trials = {key: (exclusion, points, cells, [0], 1, True, "exact") for key, cells in invalid.items()}
    trials.update(nonfinite=(float_d2, [math.nan], [0.]), dimensions=(exact_d2, [0], [1, 2]),
                  k_zero=(closed_shell, {0: 1}, 0), bool_k=(closed_shell, {0: 1}, True),
                  k_large=(closed_shell, {0: 1}, 2), bad_id=(certified_members, points, [0], 1, 2))
    for name, (func, *args) in trials.items():
        try:
            func(*args)
        except ValueError as err:
            need(str(err).startswith("verification failed:"), "uncontrolled rejection")
        else:
            raise ValueError("accepted invalid input: " + name)
    return sorted(trials)


JOBS = {
    "invalid_inputs_rejected": (invalid_inputs,),
    **{f"translation_d{d}": (translation, d) for d in (2, 8, 24)},
    **{f"exclusion_d{d}": (exclusion_cases, d) for d in (2, 8, 24)},
    **{f"aligned_exclusion_d{d}": (aligned_exclusion, d) for d in (2, 8, 24)},
    **{f"tight_example_d{d}": (tight_exclusion, d) for d in (2, 8, 24)},
    "representability_boundary": (representability_boundary,), "round1_integer_probe": (round1_probe,),
    "tetrahedron": (tetrahedron,), "atlas_estimator": (atlas_bias,),
}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out")
    args = ap.parse_args(argv)
    result = {name: job[0](*job[1:]) for name, job in JOBS.items()}
    result["status"] = "VERIFIED"
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="ascii") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
