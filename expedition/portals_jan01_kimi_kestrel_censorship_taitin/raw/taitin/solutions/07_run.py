#!/usr/bin/env python3
"""Circle 6b — median vs mean in planted 3-SAT. Python 3.12, stdlib only.

Generator identical to circle 6: key uniform; each clause 3 distinct
variables, signs uniform, kept only if the key satisfies it. S = exact
number of satisfying assignments. Counting: exact DPLL model counter (unit propagation, component
decomposition, most-frequent-variable branching), validated against
brute force and the circle-6 bitmask counter in calibration.

Exact first two moments of S under this generator, conditional on the
planted key (Hamming shells):
  mu  = sum_d C(n,d) p_d^m,
        p_0 = 1, p_d = 1 - (1 - C(n-d,3)/C(n,3))/7  (d >= 1)
  E[S^2] = sum_{d,e,t} C(n,d) C(d,t) C(n-d,e-t) q(d,e,t)^m
        q = 1 - Pa - Pb + I,
        Pa = (1 - C(n-d,3)/C(n,3))/7  (0 if d=0), Pb likewise,
        I  = [C(agree,3) - C(both00,3)] / C(n,3) / 7,
        agree = n-d-e+2t (variables where the two assignments agree),
        both00 = n-d-e+t  (variables where both agree with the key).
  Derivation: an assignment falsifies a kept clause only for one sign
  pattern, excluded exactly when the clause avoids its flipped set.
  Two assignments falsify the same clause only when the clause lies
  inside their agreement set and meets their flipped set there; that
  shared event is I. Otherwise the falsification events are disjoint.

Median predictions matched to (mu, var):
  lognormal: mu / sqrt(1 + var/mu^2)
  gamma:     median of Gamma(shape=mu^2/var, scale=var/mu)
  negbin_Y:  1 + median of NegBin(mean=mu-1, var=var)   (Y = S-1)
"""
import csv
import json
import math
import random
import statistics
import sys
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = [20, 24, 28, 32]
ALPHAS = [3.0, 3.5, 4.26, 5.0, 6.0]
REPS_MAIN = 200
REPS_CAL = 40
SEED_MAIN = 63000000
SEED_CAL = 62000000
LOW = 24


def var_masks(n):
    N = 1 << n
    ALL = (1 << N) - 1
    masks, negs = [], []
    for v in range(n):
        block = 1 << v
        mm = ((1 << block) - 1) << block
        size = block * 2
        while size < N:
            mm |= mm << size
            size *= 2
        masks.append(mm)
        negs.append(ALL ^ mm)
    return masks, negs, ALL


def gen_clauses(n, m, rng):
    key = [rng.random() < 0.5 for _ in range(n)]
    clauses = []
    while len(clauses) < m:
        vs = rng.sample(range(n), 3)
        lits = [(v, rng.random() < 0.5) for v in vs]
        if any(key[v] == s for v, s in lits):
            clauses.append(lits)
    return clauses, key


def count_chunked(clauses, n, masks, negs, ALL):
    """Exact count: chunk over variables >= LOW, bitmask over the rest."""
    low = min(n, LOW)
    high = list(range(low, n))
    total = 0
    for chunk in range(1 << len(high)):
        assign = {v: bool((chunk >> i) & 1) for i, v in enumerate(high)}
        acc = ALL
        for cl in clauses:
            cm = 0
            satisfied = False
            for v, s in cl:
                if v in assign:
                    if assign[v] == s:
                        satisfied = True
                        break
                else:
                    cm |= masks[v] if s else negs[v]
            if satisfied:
                continue
            acc &= cm
            if acc == 0:
                break
        total += acc.bit_count()
    return total


def count_dpll(clauses, n):
    """Exact model count: unit propagation + component decomposition."""
    cls0 = tuple(frozenset((v + 1) if s else -(v + 1) for v, s in cl)
                 for cl in clauses)

    def solve(cls, nvars):
        cls = list(cls)
        assigned = 0
        while True:
            unit = None
            for c in cls:
                if len(c) == 0:
                    return 0
                if len(c) == 1:
                    unit = next(iter(c))
                    break
            if unit is None:
                break
            assigned += 1
            new = []
            for c in cls:
                if unit in c:
                    continue
                if -unit in c:
                    nc = c - {-unit}
                    if not nc:
                        return 0
                    new.append(nc)
                else:
                    new.append(c)
            cls = new
        if not cls:
            return 1 << (nvars - assigned)
        parent = {}

        def find(x):
            parent.setdefault(x, x)
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for c in cls:
            vs = [abs(l) for l in c]
            for v in vs[1:]:
                parent[find(vs[0])] = find(v)
        comps = {}
        for c in cls:
            comps.setdefault(find(abs(next(iter(c)))), []).append(c)
        if len(comps) > 1:
            total, used = 1, 0
            for comp in comps.values():
                vs = {abs(l) for c in comp for l in c}
                used += len(vs)
                total *= solve(tuple(comp), len(vs))
                if total == 0:
                    return 0
            return total << (nvars - assigned - used)
        freq = {}
        for c in cls:
            for l in c:
                freq[abs(l)] = freq.get(abs(l), 0) + 1
        v = max(freq, key=freq.get)
        total = 0
        for lit in (v, -v):
            new, ok = [], True
            for c in cls:
                if lit in c:
                    continue
                if -lit in c:
                    nc = c - {-lit}
                    if not nc:
                        ok = False
                        break
                    new.append(nc)
                else:
                    new.append(c)
            if ok:
                total += solve(tuple(new), nvars - assigned - 1)
        return total

    return solve(cls0, n)


def count_brute(clauses, n):
    S = 0
    for a in range(1 << n):
        if all(any(((a >> v) & 1) == (1 if s else 0) for v, s in cl)
               for cl in clauses):
            S += 1
    return S


def c3(k):
    return comb(k, 3) if k >= 3 else 0


def moments(n, m):
    mu = 0.0
    for d in range(n + 1):
        p = 1.0 if d == 0 else 1 - (1 - c3(n - d) / comb(n, 3)) / 7
        mu += comb(n, d) * p ** m
    m2 = 0.0
    cn3 = comb(n, 3)
    for d in range(n + 1):
        pa = 0.0 if d == 0 else (1 - c3(n - d) / cn3) / 7
        for e in range(n + 1):
            pb = 0.0 if e == 0 else (1 - c3(n - e) / cn3) / 7
            for t in range(max(0, d + e - n), min(d, e) + 1):
                cnt = comb(n, d) * comb(d, t) * comb(n - d, e - t)
                agree = n - d - e + 2 * t
                both00 = n - d - e + t
                inter = (c3(agree) - c3(both00)) / cn3 / 7
                q = 1 - pa - pb + inter
                m2 += cnt * q ** m
    return mu, m2 - mu * mu


def gammainc_reg(a, x):
    """Regularized lower incomplete gamma P(a,x), series/continued fraction."""
    if x <= 0:
        return 0.0
    if x < a + 1:
        term = 1.0 / a
        s = term
        for k in range(1, 10000):
            term *= x / (a + k)
            s += term
            if term < s * 1e-15:
                break
        return s * math.exp(-x + a * math.log(x) - math.lgamma(a))
    # continued fraction for Q(a,x)
    tiny = 1e-300
    b = x + 1 - a
    c = 1 / tiny
    d = 1 / b
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1 / d
        delta = d * c
        h *= delta
        if abs(delta - 1) < 1e-15:
            break
    q = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
    return 1 - q


def gamma_median(mu, var):
    k = mu * mu / var
    theta = var / mu
    lo, hi = 0.0, mu + 10 * math.sqrt(var)
    for _ in range(200):
        mid = (lo + hi) / 2
        if gammainc_reg(k, mid / theta) < 0.5:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def negbin_median(mean, var):
    """Median of NegBin with given mean/var (var>mean), via pmf recurrence."""
    r = mean * mean / (var - mean)
    p = r / (r + mean)          # P(success); pmf(k)=C(k+r-1,k) p^r (1-p)^k
    pmf = p ** r
    cdf = pmf
    k = 0
    while cdf < 0.5:
        pmf *= (k + r) / (k + 1) * (1 - p)
        k += 1
        cdf += pmf
    return k


def predictions(n, m):
    mu, var = moments(n, m)
    return dict(
        mu=mu, var=var, cv=math.sqrt(var) / mu,
        pred_lognormal=mu / math.sqrt(1 + var / mu ** 2),
        pred_gamma=gamma_median(mu, var),
        pred_negbin=1 + negbin_median(mu - 1, var),
    )


def run_grid(seed_base, reps_map):
    rows = []
    cell = 0
    for n in NS:
        masks, negs, ALL = var_masks(min(n, LOW))
        for alpha in ALPHAS:
            m = round(alpha * n)
            pred = predictions(n, m)
            reps = reps_map[n] if isinstance(reps_map, dict) else reps_map
            for rep in range(reps):
                rng = random.Random(seed_base + cell * 10000 + rep)
                clauses, key = gen_clauses(n, m, rng)
                S = count_dpll(clauses, n)
                rows.append(dict(n=n, alpha=alpha, m=m, rep=rep, S=S, **pred))
            cell += 1
    return rows


def summarize(rows):
    out = []
    for n in NS:
        for alpha in ALPHAS:
            sub = [r for r in rows if r["n"] == n and r["alpha"] == alpha]
            Ss = [r["S"] for r in sub]
            med, mean = statistics.median(Ss), statistics.mean(Ss)
            c = dict(n=n, alpha=alpha, m=sub[0]["m"], reps=len(sub),
                     median_S=med, mean_S=mean,
                     q1_S=statistics.quantiles(Ss, n=4)[0],
                     q3_S=statistics.quantiles(Ss, n=4)[2],
                     min_S=min(Ss), max_S=max(Ss),
                     frac_S_eq_1=sum(1 for s in Ss if s == 1) / len(Ss))
            for k in ["mu", "var", "cv", "pred_lognormal", "pred_gamma",
                      "pred_negbin"]:
                c[k] = sub[0][k]
            c["median_over_mu"] = med / c["mu"]
            c["mean_over_mu"] = mean / c["mu"]
            for name in ["lognormal", "gamma", "negbin"]:
                c[f"median_over_{name}"] = med / c[f"pred_{name}"]
            out.append(c)
    return out


def calibration():
    ok = tot = 0
    for n in [10, 12, 14]:
        for rep in range(40):
            rng = random.Random(61500000 + n * 1000 + rep)
            m = round(4.26 * n)
            clauses, _ = gen_clauses(n, m, rng)
            tot += 1
            ok += count_dpll(clauses, n) == count_brute(clauses, n)
    # DPLL vs circle-6 bitmask counter at n=24
    masks, negs, ALL = var_masks(24)
    for rep in range(10):
        rng = random.Random(61600000 + rep)
        clauses, _ = gen_clauses(24, round(4.26 * 24), rng)
        tot += 1
        ok += count_dpll(clauses, 24) == count_chunked(clauses, 24, masks, negs, ALL)
    print(f"counter check: {ok}/{tot} exact matches (brute n<=14, bitmask n=24)")
    rows = run_grid(SEED_CAL, REPS_CAL)
    for c in summarize(rows):
        print(f"n={c['n']} a={c['alpha']} med={c['median_S']} mean={c['mean_S']:.1f} "
              f"mu={c['mu']:.1f} cv={c['cv']:.3f} med/mu={c['median_over_mu']:.3f} "
              f"LN={c['pred_lognormal']:.1f}({c['median_over_lognormal']:.3f}) "
              f"Gam={c['pred_gamma']:.1f}({c['median_over_gamma']:.3f}) "
              f"NB={c['pred_negbin']}({c['median_over_negbin']:.3f}) "
              f"mean/mu={c['mean_over_mu']:.3f} frac1={c['frac_S_eq_1']:.3f}")


def main():
    rows = run_grid(SEED_MAIN, REPS_MAIN)
    cells = summarize(rows)
    with open(HERE / "results.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["n", "alpha", "m", "rep", "S", "mu", "var", "cv",
                    "pred_lognormal", "pred_gamma", "pred_negbin"])
        for r in rows:
            w.writerow([r["n"], r["alpha"], r["m"], r["rep"], r["S"],
                        f"{r['mu']:.6f}", f"{r['var']:.6f}", f"{r['cv']:.6f}",
                        f"{r['pred_lognormal']:.6f}", f"{r['pred_gamma']:.6f}",
                        f"{r['pred_negbin']:.6f}"])
    # delta: cases outside a factor 3 of the lognormal median prediction
    outside = sum(1 for r in rows
                  if not (r["pred_lognormal"] / 3 <= r["S"] <= 3 * r["pred_lognormal"]))
    summary = dict(cells=cells, cases=len(rows),
                   delta_factor3_lognormal=outside / len(rows),
                   censored_fraction=0.0)
    with open(HERE / "results.json", "w") as f:
        json.dump(summary, f, indent=1)
    for c in cells:
        print(f"n={c['n']} a={c['alpha']} med={c['median_S']} mean={c['mean_S']:.1f} "
              f"mu={c['mu']:.1f} cv={c['cv']:.3f} med/mu={c['median_over_mu']:.3f} "
              f"LN={c['pred_lognormal']:.1f}({c['median_over_lognormal']:.3f}) "
              f"Gam={c['pred_gamma']:.1f}({c['median_over_gamma']:.3f}) "
              f"NB={c['pred_negbin']}({c['median_over_negbin']:.3f}) "
              f"mean/mu={c['mean_over_mu']:.3f} frac1={c['frac_S_eq_1']:.3f}")
    print(f"cases={len(rows)} delta(factor3 vs lognormal median)="
          f"{outside/len(rows):.4f} censored_fraction=0.0000")


if __name__ == "__main__":
    if "--calibration" in sys.argv:
        calibration()
    else:
        main()
