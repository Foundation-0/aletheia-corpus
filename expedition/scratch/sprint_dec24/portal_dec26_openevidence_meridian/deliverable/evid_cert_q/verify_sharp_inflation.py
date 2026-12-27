#!/usr/bin/env python3
"""Exact replay of the inverse-E inflation law. No float enters a decision. See THEORY.md for proofs.

Lower bounds: finite couplings, checked row by row with outward-rounded E.
Upper bounds: one dual inequality per (m, alpha), checked with outward-rounded E and G.
"""
import argparse
import math
import re
import json
import random
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent


ALPHAS = (F(1, 20), F(1, 100), F(1, 1000))


def need(ok, what):
    if not ok:
        raise ValueError("verification failed: " + what)


@lru_cache(maxsize=None)
def minus_log(p):
    """Take 12 square roots on a fixed grid, then sum -log(1-z) with a geometric remainder."""
    need(0 < p <= 1, "log domain")
    unit = 1 << 320
    a, b = divmod(p.numerator * unit, p.denominator)
    b = a + int(b != 0)
    for _ in range(12):
        a, b = math.isqrt(a * unit), math.isqrt(b * unit) + 1
    x, y = max(0, unit - b), unit - a
    need(y * 16 < unit, "log reduction")
    lo = hi = 0
    # Nested interval evaluation of sum_{k=1}^64 z^k/k.
    for k in range(64, 0, -1):
        lo = (lo + unit // k) * x // unit
        hi = ((hi + (unit + k - 1) // k) * y + unit - 1) // unit
    return F(lo, unit >> 12), F(hi, unit >> 12) + F(1, 1 << 247)


@lru_cache(maxsize=None)
def E(p):
    if p == 1:
        return (F(1, 2),) * 2
    u, v = minus_log(p)
    need(0 < u <= v < 1 / p - 1, "unresolved E")
    return (1 / p - 1 - v) / v**2, (1 / p - 1 - u) / u**2


@lru_cache(maxsize=None)
def G(p):
    lo, hi = minus_log(p)
    return (1 - p) / hi, (1 - p) / lo


def up(x, digits=9):
    return down(F(-(-x.numerator * 10**digits // x.denominator), 10**digits), digits)


def down(x, digits=9):
    n = x.numerator * 10 ** digits // x.denominator
    return f"{n // 10 ** digits}.{n % 10 ** digits:0{digits}d}"


def parse(raw):
    def unique(pairs):
        need(len(dict(pairs)) == len(pairs), "duplicate key")
        return dict(pairs)

    def integer(token):
        need(len(token) <= 9 and token.isdigit(), "unsigned integer required")
        return int(token)

    need(len(raw) <= 500000, "witness too large")
    try:
        return json.loads(raw.decode("ascii"), object_pairs_hook=unique, parse_int=integer,
                          parse_float=integer, parse_constant=integer)
    except RecursionError:
        raise ValueError("nested too deeply") from None


def rational(s):
    need(type(s) is str and re.fullmatch(r"(0|[1-9][0-9]{0,24})(/[1-9][0-9]{0,24})?", s), "rational syntax")
    x = F(s)
    need(str(x) == s, "noncanonical rational")
    return x


def read(name):
    with (HERE / "witnesses" / name).open("rb") as f:
        return parse(f.read(500001))


def check_plan(plan):
    pairs = {(m, a) for m in (3, 4) for a in ALPHAS}
    designs = {(m, a, int(2000 / a)) for m, a in pairs} | {(m, ALPHAS[0], 100) for m in (3, 4)}
    names = {f"inverse_e_m{m}_alpha{a.denominator}_n{n}.json" for m, a, n in designs}
    means = {(m, k) for m in (3, 4) for k in ("harmonic", "geometric", "arithmetic")}
    specs = {
        "inverse_e": ("file c d", names, lambda x: x["file"]),
        "corrected": ("alpha m level c d", pairs, lambda x: (x["m"], rational(x["alpha"]))),
        "any_m": ("alpha beta", set(ALPHAS), lambda x: rational(x["alpha"])),
        "markov": ("alpha m c d", pairs | {(2, a) for a in ALPHAS}, lambda x: (x["m"], rational(x["alpha"]))),
        "scale_free": ("kind file c d", {f"{k}_m{m}.json" for m,k in means}, lambda x: x["file"]),
    }
    need(type(plan) is dict and plan.keys() == specs.keys(), "plan sections")
    for section, (keys, expected, key) in specs.items():
        rows = plan[section]
        need(type(rows) is list and len(rows) == len(expected), "plan length")
        for x in rows:
            need(type(x) is dict and set(x) == set(keys.split()), "plan fields")
            for k in x.keys() - {"file", "kind", "m"}:
                v = rational(x[k])
                need(0 < v or (k in ("c", "d") and x.get("kind") == "arithmetic"), "positive parameter")
            if "m" in x:
                need(type(x["m"]) is int, "look count")
            if "file" in x:
                need(type(x["file"]) is str, "filename")
            if "kind" in x:
                need(x["kind"] in ("harmonic", "geometric", "arithmetic") and
                     x["file"].startswith(x["kind"] + "_m"), "mean identity")
            if "beta" in x:
                need(rational(x["beta"]) < 1, "beta")
            if "level" in x:
                need(rational(x["level"]) < rational(x["alpha"]), "level")
        need({key(x) for x in rows} == expected, "plan coverage")


def validate_witness(w, name):
    inverse = name.startswith("inverse_e_")
    fields = {"m", "K", "columns"} | ({"n", "alpha"} if inverse else {"a"})
    need(type(w) is dict and w.keys() == fields, "witness shape")
    for k in fields - {"columns", "alpha"}:
        need(type(w[k]) is int and w[k] > 0, "positive integer")
    m = w["m"]
    need(m in (3, 4) and w["K"] <= 10000, "size limits")
    if inverse:
        a = rational(w["alpha"])
        need(a in ALPHAS and name == f"inverse_e_m{m}_alpha{a.denominator}_n{w['n']}.json", "witness identity")
    else:
        need(w["a"] == 1000 and name.endswith(f"_m{m}.json"), "scale identity")
    cols = w["columns"]
    need(type(cols) is list and len(cols) == m, "column count")
    full = list(range(1, w["K"] + 1))
    for c in cols:
        need(type(c) is list and len(c) == len(full) and all(type(i) is int for i in c)
             and sorted(c) == full, "invalid permutation")


# ---------- sharp law ----------

def upper(m, level, c, d):
    """Certified sup over all couplings of P(mean E >= level); level is an interval."""
    need(0 < c < d < 1, "dual point ordering")
    r_lo, r_hi = E(d)
    slack = m * level[0] - m * r_hi
    need(slack > 0, "dual point beyond the threshold")
    return m * (c + (G(d)[1] - G(c)[0] - r_lo * (d - c)) / slack)


def spearman(x, y, n):
    """Exact correlation when both columns are permutations of 1..n that agree outside the block."""
    return 1 - F(6 * sum((i - j) ** 2 for i, j in zip(x, y)), n * (n * n - 1))


def sharp_box(m, alpha, seed):
    """Isolate a solution by two nested intermediate value tests. See THEORY.md."""
    t, T = E(alpha)
    def endpoints(d):
        need(alpha < d < 1, "d domain")
        a, b = F(0), alpha
        low, high = m*t - (m-1)*E(d)[1], m*T - (m-1)*E(d)[0]
        need(low > T, "interior inverse")
        for _ in range(80):
            c = (a+b)/2
            if E(c)[0] > high:
                a = c
            else:
                need(E(c)[1] < low, "ambiguous inverse")
                b = c
        # Enclose integral_c^d (E-T).
        L = G(d)[0] - G(b)[1] - T*(d-a)
        U = G(d)[1] - G(a)[0] - t*(d-b)
        need(L > 0 or U < 0, "ambiguous sign")
        return a, b, L > 0

    l, h = seed * F(999, 1000), seed * F(1001, 1000)
    need(endpoints(l)[2] and not endpoints(h)[2], "root bracket")
    for _ in range(42):
        mid = (l+h)/2
        if endpoints(mid)[2]:
            l = mid
        else:
            h = mid
    # c(d) is decreasing. Convex secants bound -E' at both endpoints.
    a, b = endpoints(h)[0], endpoints(l)[1]
    step = a/10000
    need(E(b)[0] - E(b+step)[1] > (m-1)**2 * (E(l-step)[1] - E(l)[0]), "tail pairing")
    lower, higher = l + (m-1)*a, h + (m-1)*b
    need(0 < lower < higher < 1 and higher-lower < F(1,10**14), "sharp mass")
    return {"m": m, "alpha": str(alpha), "c": [down(a,18),up(b,18)], "d": [down(l,18),up(h,18)],
            "attained_probability": [down(lower,14),up(higher,14)],
            "inflation": [down(lower/alpha,12),up(higher/alpha,12)]}


def inverse_e(plan, witnesses):
    out = []
    for alpha in ALPHAS:                       # m = 2: explicit antithetic block, sharp at exactly 2 alpha
        n = int(2000 / alpha)
        a = int(alpha * n)
        block = [(i, 2 * a - i) for i in range(1, 2 * a)]
        need(all(E(F(i, n))[0] + E(F(j, n))[0] > 2 * E(alpha)[1] for i, j in block if i != j), "m=2 witness row")
        rate = F(len(block), n)
        out.append({"m": 2, "alpha": str(alpha), "worlds": n, "rejected": len(block), "lower": down(rate), "upper": up(2 * alpha),
                    "inflation": down(rate / alpha, 4), "supremum": f"{2 * alpha} exactly (attained by p2 = 2a - p1 on the continuum)",
                    "min_correlation": down(spearman(*zip(*block), n), 12)})
    for item in plan["inverse_e"]:
        w = witnesses[item["file"]]
        m, n, K, alpha = w["m"], w["n"], w["K"], F(w["alpha"])
        need(K >= alpha * n and K <= n, "block size")
        target = m * E(alpha)[1]
        for row in zip(*w["columns"]):
            need(all(F(i, n) == alpha for i in row) or sum(E(F(i, n))[0] for i in row) >= target, "witness row does not reject")
        bound = min(upper(m, E(alpha), F(item["c"]), F(item["d"])), m * alpha)
        rate = F(K, n)
        need(alpha < rate <= bound, "witness above its dual bound")
        if n != 100:
            need(bound - rate < bound * F(7, 10000), "witness precision")
        cols = w["columns"]
        out.append({"m": m, "alpha": str(alpha), "worlds": n, "rejected": K, "lower": down(rate), "upper": up(bound), "gap": up(bound - rate),
                    "inflation": down(rate / alpha, 4), "inflation_upper": up(bound / alpha, 4),
                    "min_correlation": down(min(spearman(cols[i], cols[j], n) for i in range(m) for j in range(i)), 12)})
    return out


def grid_optimum():
    """The Round 1 witness, and the best possible result on the same 100 worlds."""
    worlds = [(i, 9 - i) for i in range(1, 9)] + [(i, i) for i in range(9, 101)]
    c = E(F(1, 20))

    def rejects(i, j):
        low, high = E(F(i, 100))[0] + E(F(j, 100))[0], E(F(i, 100))[1] + E(F(j, 100))[1]
        need((i, j) == (5, 5) or low > 2 * c[1] or high < 2 * c[0], "undecided comparison")
        return (i, j) == (5, 5) or low > 2 * c[1]
    first = sum(rejects(i, j) for i, j in worlds)
    r = 1 - F(6 * sum((i - j) ** 2 for i, j in worlds), 100 * (100 ** 2 - 1))
    best = sum(rejects(i, 10 - i) for i in range(1, 10)) + sum(rejects(i, i) for i in range(10, 101))
    # Cover: a rejecting world has i <= 4 or j <= 5. Hence at most 4 + 5 worlds reject, for every coupling.
    need(not any(rejects(i, j) for i in range(5, 101) for j in range(6, 101)), "cover")
    need((first, best) == (8, 9), "grid counts")
    return {"round1_rejections": first, "round1_correlation": down(r, 12), "round1_correlation_exact": str(r),
            "optimum_on_100_worlds": best, "optimality": "cover {p1 <= 4/100} or {p2 <= 5/100}: no coupling exceeds 9/100"}


def high_correlation():
    """Two looks at alpha = 1/20: excess false positives h/n against 1 - r."""
    n, a, out = 10 ** 5, 5000, []
    for h in (1, 10, 100, 1000, 4999):
        need(all(E(F(a - i, n))[0] + E(F(a + i, n))[0] > 2 * E(F(a, n))[1] for i in range(1, h + 1)), "antithetic row")
        loss = F(6 * 2 * sum((2 * i) ** 2 for i in range(1, h + 1)), n * (n * n - 1))
        excess = F(h, n)
        # every coupling with this excess has 1 - r >= 12 excess^3 (THEORY.md, theorem 3)
        need(loss >= F(12 * h ** 3, n * (n * n - 1)), "cube-root law")
        out.append({"one_minus_r": f"{loss.numerator / loss.denominator:.6e}", "correlation": down(1 - loss, 15), "false_positive_rate": str(F(a + h, n)),
                    "excess_cubed_times_16_over_one_minus_r": down(16 * excess ** 3 / loss, 6)})
    return out


def independent_given_the_study():
    """Looks that are i.i.d. given the study (nonnegatively dependent by construction)."""
    n, a, out = 100000, 5000, []
    need(all(E(F(i, n))[0] + E(F(2 * a - i, n))[0] > 2 * E(F(a, n))[1] for i in range(1, a)), "pair row")
    for m, wins in ((2, 3), (4, 11)):          # P(at least m/2 of m fair coins) = 3/4, 11/16
        rate = F(2 * (a - 1), n) * F(wins, 2 ** m) + F(1, n)
        spread = 2 * sum(F(2 * (a - i), n) ** 2 for i in range(1, a)) / n / 2
        out.append({"m": m, "alpha": "1/20", "false_positive_rate": down(rate), "inflation": down(rate / F(1, 20), 4),
                    "correlation": down(1 - 6 * spread / (1 - F(1, n * n)), 9)})
    return out


# ---------- comparison with valid rules ----------

def multipliers(plan, witnesses):
    """Certified multipliers of the harmonic, geometric and arithmetic mean (alpha = 1 scale)."""
    out, use = [], {("harmonic", 2): F(2), ("geometric", 2): F(2), ("arithmetic", 2): F(2)}
    for item in plan["scale_free"]:
        w, kind = witnesses[item["file"]], item["kind"]
        m, a, K = w["m"], w["a"], w["K"]
        for row in zip(*w["columns"]):
            if kind == "harmonic":
                ok = sum(F(1, i) for i in row) >= F(m, a)
            elif kind == "geometric":
                prod = 1
                for i in row:
                    prod *= i
                ok = prod <= a ** m
            else:
                ok = sum(row) <= m * a
            need(ok, f"{kind} witness row")
        if kind == "arithmetic":
            bound = F(2)                       # dual function (2 - p/alpha)+ has integral 2 alpha
        else:
            c, d = F(item["c"]), F(item["d"])
            need(0 < c < d and d > 1, "scale-free dual point")
            log = lambda x: minus_log(1 / x)
            if kind == "harmonic":
                bound = m * (c + (log(d / c)[1] - (d - c) / d) / (m - m / d))
            else:
                bound = m * (c + (d - c - c * log(d / c)[0]) / (m * log(d)[0]))
        need(F(K, a) <= bound < F(K, a) + F(1, 200), "multiplier precision")
        use[kind, m] = bound
        out.append({"mean": kind, "m": m, "lower": down(F(K, a), 6), "upper": up(bound, 6)})
    return out, use


def thresholds(plan, multiplier):
    """Largest p (on a 1e-9 grid) at which each rule rejects: all looks equal p, or one look p and the rest 1."""
    out, levels = [], {}
    for alpha in ALPHAS[:2]:
        levels[2, alpha] = alpha / 2
    for item in plan["corrected"]:
        m, alpha, level = item["m"], F(item["alpha"]), F(item["level"])
        need(upper(m, E(level), F(item["c"]), F(item["d"])) <= alpha, "corrected level is not valid")
        levels[m, alpha] = level

    def largest(rule):
        lo, hi = 0, 10 ** 9
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if rule(F(mid, 10 ** 9)) else (lo, mid)
        return down(F(lo, 10 ** 9)) if lo else "none on grid"
    for alpha in ALPHAS[:2]:
        for m in (2, 3, 4):
            def above(ps, lower, upper):
                lo = sum(E(p)[0] for p in ps)
                hi = sum(E(p)[1] for p in ps)
                need(lo >= upper or hi < lower, "undecided grid threshold")
                return lo >= upper

            def markov(ps):
                return above(ps, m / alpha, m / alpha)

            def inverse_at(level):
                return lambda ps: all(p == level for p in ps) or above(ps, m * E(level)[0], m * E(level)[1])

            def product(ps):
                prod = F(1)
                for p in ps:
                    prod *= p
                return prod <= (alpha / multiplier["geometric", m]) ** m
            rules = {
                "inverse_E_raw_INVALID": inverse_at(alpha),
                "inverse_E_corrected_level": inverse_at(levels[m, alpha]),
                "bonferroni": lambda ps: min(ps) <= alpha / m,
                "harmonic": lambda ps: sum(1 / p for p in ps) >= m * multiplier["harmonic", m] / alpha,
                "geometric": product,
                "twice_arithmetic": lambda ps: 2 * sum(ps) <= m * alpha,
                "markov_1_over_mean_e": markov,
            }
            out.append({"m": m, "alpha": str(alpha), "corrected_level": down(levels[m, alpha]),
                        "all_equal": {k: largest(lambda p, f=f: f([p] * m)) for k, f in rules.items()},
                        "one_signal": {k: largest(lambda p, f=f: f([p] + [F(1)] * (m - 1))) for k, f in rules.items()}})
    return out, levels


def inadmissible(plan, levels):
    """A rule valid at the same level that also rejects at a point where the corrected inverse-E does not."""
    out = []
    for item in plan["corrected"]:
        m, alpha, d = item["m"], F(item["alpha"]), F(item["d"])
        S, r = [m * x for x in E(F(item["level"]))], E(d)
        need(r[0] > F(1, 2), "dual point keeps an interior threshold")
        # Any p with E(p) >= S - (m-1) r is rejected alone by the dual rule. The mean rule needs E(p) >= S - (m-1)/2.
        lo, hi = 0, 10 ** 9
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if E(F(mid, 10 ** 9))[0] >= S[1] - (m - 1) * r[0] else (lo, mid)
        p = F(lo, 10 ** 9)
        need(E(p)[0] >= S[1] - (m-1)*r[0] and E(p)[1] + F(m - 1, 2) < S[0], "separating point")
        out.append({"m": m, "alpha": str(alpha), "point": [str(p)] + ["1"] * (m - 1), "dual_rule": "rejects", "corrected_inverse_E": "does not reject"})
    return out


def markov(plan, witnesses):
    """min(1, 1/mean E): validity on every witness, and its own sharp level (far below alpha)."""
    mean = sum(E(F(i, 1000))[1] for i in range(1, 1001)) / 1000
    need(mean <= 1, "mean of E on grid ranks")
    counts = []
    for item in plan["inverse_e"]:
        w = witnesses[item["file"]]
        alpha, n = F(w["alpha"]), w["n"]
        hits = sum(sum(E(F(i, n))[1] for i in row) >= w["m"] / alpha for row in zip(*w["columns"]))
        need(hits <= alpha * n, "Markov count")
        counts.append({"witness": item["file"], "inverse_E_rejections": w["K"], "markov_rejections_at_most": hits, "worlds": n})
    sharp = [{"m": x["m"], "alpha": x["alpha"], "worst_case_level_at_most":
              up(upper(x["m"], (1 / F(x["alpha"]),) * 2, F(x["c"]), F(x["d"])), 12)} for x in plan["markov"]]
    need(all(F(s["worst_case_level_at_most"]) <= F(s["alpha"]) for s in sharp), "Markov level")
    return {"mean_E_on_1000_grid_ranks_at_most": up(mean), "witness_counts": counts, "own_worst_case": sharp}


# ---------- e-BH ----------

def fdr(worlds, nulls, alpha):
    """Exact FDR of e-BH over equally likely worlds, with the pointwise certificate FDP <= (alpha/M) sum of null e."""
    total = F(0)
    for e in worlds:
        ordered = sorted(e, key=e.get, reverse=True)
        count = max((i for i,h in enumerate(ordered, 1) if e[h] >= len(e)/(i*alpha)), default=0)
        rejected = ordered[:count]
        false = sum(h in nulls for h in rejected)
        fdp = F(false, max(len(rejected), 1))
        need(fdp <= alpha / len(e) * sum(e[h] for h in nulls), "pointwise FDP certificate")
        total += fdp
    return total / len(worlds)


def e_bh():
    alpha, M = F(1, 20), 20
    # Sharp: all 20 hypotheses null, all e = 20 in one world of 20, zero otherwise.
    worlds = [{f"g{i:02d}": (1 / alpha if w == 0 else F(0)) for i in range(M)} for w in range(20)]
    sharp = fdr(worlds, set(worlds[0]), alpha)
    need(sharp == alpha, "sharp e-BH instance")
    rng, used, nonzero = random.Random(20261226), [], 0
    for _ in range(300):
        size, count = rng.randint(2, 8), rng.choice((20, 40, 80, 160))
        null = rng.randint(1, size)
        table = {}
        for h in range(size):
            if h < null:                       # a null e-value: mean at most 1, mass on a few worlds
                value = rng.choice([v for v in (20, 40, 80, 160) if v <= count])
                hit = set(rng.sample(range(count), count // value))
                row = [F(value) if w in hit else F(0) for w in range(count)]
                need(sum(row) <= count, "null e-value mean")
            else:                              # a signal, strong in most worlds
                row = [F(rng.choice((0, 30, 400, 400))) for _ in range(count)]
            table[f"g{h:02d}"] = row
        got = fdr([{h: r[w] for h, r in table.items()} for w in range(count)], {f"g{h:02d}" for h in range(null)}, alpha)
        need(got <= alpha * null / size, "e-BH FDR")
        nonzero += got > 0
        used.append(got * size / (alpha * null))
    need(nonzero > 100, "random e-BH instances must make false discoveries")
    lost = {"M/e/k <= alpha": 0, "k*alpha*e >= M": 0}
    cases = 0
    for a in (F(1, 20), F(1, 100), F(1, 10)):
        for M in range(1, 101):
            for k in range(1, M + 1):          # e-values exactly on the rejection boundary
                e = float(M / (k * a))
                need(k * a * (M / (k * a)) == M, "boundary equality")
                cases += 1
                lost["M/e/k <= alpha"] += not M / e / k <= float(a)
                lost["k*alpha*e >= M"] += not k * float(a) * e >= M
    return {"sharp_instance_fdr": str(sharp), "random_instances": 300, "random_instances_with_false_discoveries": nonzero,
            "largest_fraction_of_bound_used": down(max(used), 6),
            "boundary_rejections_lost_by_float64": {"cases": cases, **lost}, "boundary_rejections_lost_by_exact_rule": 0}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out")
    args = ap.parse_args(argv)
    plan = read("plan.json")
    check_plan(plan)
    witnesses = {}
    for item in plan["inverse_e"] + plan["scale_free"]:
        name = item["file"]
        w = read(name)
        validate_witness(w, name)
        witnesses[name] = w
    boxes = []
    for item in plan["inverse_e"]:
        w = witnesses[item["file"]]
        if w["n"] != 100:
            boxes.append(sharp_box(w["m"], rational(w["alpha"]), rational(item["d"])))
    any_m = []
    for x in plan["any_m"]:
        alpha, beta = F(x["alpha"]), F(x["beta"])
        need(G(beta)[1] / beta < E(alpha)[0], "uniform-in-m bound")
        any_m.append({"alpha": str(alpha), "sup_over_all_m_at_most": up(beta), "inflation_at_most": up(beta / alpha, 4)})
    table, use = multipliers(plan, witnesses)
    power, levels = thresholds(plan, use)
    result = {
        "inverse_E_sharp_law": inverse_e(plan, witnesses), "any_number_of_looks": any_m, "hundred_worlds": grid_optimum(),
        "correlation_to_one": high_correlation(), "looks_iid_given_study": independent_given_the_study(),
        "mean_multipliers": table, "rejection_thresholds": power, "corrected_inverse_E_is_inadmissible": inadmissible(plan, levels),
        "markov": markov(plan, witnesses), "e_bh": e_bh(), "sharp_continuum": boxes, "witnesses_verified": len(plan["inverse_e"]) + len(plan["scale_free"]), "status": "VERIFIED",
    }
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if args.out:
        Path(args.out).write_text(text, encoding="ascii")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        print(json.dumps({"status": "REJECT", "reason": str(error)[:120]}))
        sys.exit(1)
