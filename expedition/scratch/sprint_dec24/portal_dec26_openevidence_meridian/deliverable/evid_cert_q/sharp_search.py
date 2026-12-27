#!/usr/bin/env python3
"""UNTRUSTED proposer for verify_sharp_inflation.py. Floats are allowed here and nowhere downstream.

Writes finite couplings (columns of permutations) found by the rearrangement algorithm, and
rational dual points (c, d). Neither is believed until the exact verifier has replayed it.
"""
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def E(p):
    if p >= 1:
        return 0.5
    u = -math.log(p)
    return 0.5 + u / 6 if u < 1e-4 else (math.expm1(u) - u) / (u * u)


def G(p):
    return (1 - p) / -math.log(p)


def root(f, lo, hi):
    """Root of a decreasing function in log space."""
    lo, hi = math.log(lo), math.log(hi)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(math.exp(mid)) > 0 else (lo, mid)
    return math.exp((lo + hi) / 2)


def dual(m, level_e):
    """Minimise m E[min(1, (E(p) - r)+ / (S - m r))] over r = E(d), S = m level_e."""
    S, a = m * level_e, root(lambda p: E(p) - level_e, 1e-300, 1)

    def value(t):
        d = math.exp(t)
        r = E(d)
        c = root(lambda p: E(p) - (S - (m - 1) * r), 1e-300, 1)
        return m * (c + (G(d) - G(c) - r * (d - c)) / (S - m * r)), c, d
    grid = [math.log(a) * (1 - i / 2000) for i in range(1, 2000)]
    best = min(range(len(grid)), key=lambda i: value(grid[i])[0])
    lo, hi = grid[max(best - 1, 0)], grid[min(best + 1, len(grid) - 1)]
    for _ in range(80):
        x, y = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, y) if value(x)[0] < value(y)[0] else (x, hi)
    return value((lo + hi) / 2)


def rearrange(values, m, target, rounds=300, seed=0):
    """Permute columns of `values` (decreasing) until each row sums to target, or give up."""
    K, rng = len(values), random.Random(seed)
    cols = [rng.sample(range(K), K) for _ in range(m)]
    last = -math.inf
    for _ in range(rounds):
        for j in range(m):
            rest = [sum(values[cols[i][row]] for i in range(m) if i != j) for row in range(K)]
            for rank, row in enumerate(sorted(range(K), key=rest.__getitem__)):
                cols[j][row] = rank          # smallest remainder gets the largest value
        low = min(sum(values[c[row]] for c in cols) for row in range(K))
        if low >= target:
            return [[x + 1 for x in c] for c in cols]
        if low <= last:
            return None
        last = low
    return None


def largest_block(f, m, a, guess):
    """Largest K the search finds whose rows all reach m f(a)."""
    target, found = m * f(a) * (1 + 1e-13), None
    lo, hi = a, math.floor(guess) + 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        cols = next((c for s in range(3) if (c := rearrange([f(i) for i in range(1, mid + 1)], m, target, seed=s))), None)
        if cols:
            lo, found = mid, cols
        else:
            hi = mid
    return lo, found


def rational(x, digits=9, up=False):
    s = 10 ** (digits - math.floor(math.log10(x)))
    q = Fraction(math.ceil(x * s) if up else math.floor(x * s), s)
    return f"{q.numerator}/{q.denominator}"


def scale_free(kind, m):
    """Multiplier of the harmonic or geometric mean, alpha = 1."""
    def value(t):
        d = 1 + t
        if kind == "harmonic":
            c = 1 / (m - (m - 1) / d)
            return m * (c + (math.log(d / c) - (d - c) / d) / (m - m / d)), c, d
        c = d ** (1 - m)
        return m * (c + (d - c - c * math.log(d / c)) / (m * math.log(d))), c, d
    lo, hi = 1e-6, 20.0
    for _ in range(300):
        x, y = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, y) if value(x)[0] < value(y)[0] else (x, hi)
    return value((lo + hi) / 2)


def main():
    out = HERE / "witnesses"
    out.mkdir(exist_ok=True)
    save = lambda name, obj: (out / name).write_text(json.dumps(obj, separators=(",", ":"), sort_keys=True) + "\n", encoding="ascii")
    plan = {"inverse_e": [], "markov": [], "corrected": [], "any_m": [], "scale_free": []}
    for alpha in (Fraction(1, 20), Fraction(1, 100), Fraction(1, 1000)):
        x = float(alpha)
        b = root(lambda p: G(p) / p - E(x), x, 0.999)
        plan["any_m"].append({"alpha": str(alpha), "beta": rational(b, 5, up=True)})
        for m in (3, 4):
            sup, c, d = dual(m, E(x))
            for n in ([100] if x == 0.05 else []) + [int(2000 / alpha)]:
                a = int(alpha * n)
                K, cols = largest_block(lambda i, n=n: E(i / n), m, a, sup * n)
                name = f"inverse_e_m{m}_alpha{alpha.denominator}_n{n}.json"
                save(name, {"m": m, "alpha": str(alpha), "n": n, "K": K, "columns": cols})
                plan["inverse_e"].append({"file": name, "c": rational(c), "d": rational(d)})
                print(m, alpha, n, K / n, sup, flush=True)
        for m in (2, 3, 4):
            sup, c, d = dual(m, 1 / x)
            plan["markov"].append({"m": m, "alpha": str(alpha), "c": rational(c), "d": rational(d)})
            if m > 2:
                lo, hi = x / m, x
                for _ in range(40):
                    mid = (lo + hi) / 2
                    lo, hi = (mid, hi) if dual(m, E(mid))[0] <= x * (1 - 1e-7) else (lo, mid)
                level = rational(lo, 5)
                _, c, d = dual(m, E(float(Fraction(level))))
                plan["corrected"].append({"m": m, "alpha": str(alpha), "level": level, "c": rational(c), "d": rational(d)})
    for kind, f in (("harmonic", lambda i: 1 / i), ("geometric", lambda i: -math.log(i)), ("arithmetic", lambda i: -float(i))):
        for m in (3, 4):
            a, sup, c, d = 1000, 2.0, 0, 0
            if kind != "arithmetic":
                sup, c, d = scale_free(kind, m)
            if kind == "harmonic":
                K, cols = largest_block(f, m, a, sup * a)
            else:                            # these targets are negative, so nudge them towards zero
                g, t = f, m * f(a)
                lo, hi, K, cols = a, math.floor(sup * a) + 2, None, None
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    got = next((q for s in range(3) if (q := rearrange([g(i) for i in range(1, mid + 1)], m, t * (1 - 1e-14), seed=s))), None)
                    if got:
                        lo, K, cols = mid, mid, got
                    else:
                        hi = mid
            name = f"{kind}_m{m}.json"
            save(name, {"m": m, "a": a, "K": K, "columns": cols})
            plan["scale_free"].append({"kind": kind, "file": name, "c": rational(c) if c else "0", "d": rational(d) if d else "0"})
            print(kind, m, K / a, sup, flush=True)
    save("plan.json", plan)
    return 0


if __name__ == "__main__":
    sys.exit(main())
