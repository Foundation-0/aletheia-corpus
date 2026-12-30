#!/usr/bin/env python3
"""Calibrate float min_a0 separation on the 1150 known-exact cells."""
import csv, json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
from f4_fast_lp import float_primal

HERE = os.path.dirname(os.path.abspath(__file__))
D = {}
with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
    for n, k, l, h in list(csv.reader(f))[1:]:
        D[(int(n), int(k))] = (int(l), int(h))


def job(arg):
    n, k, ds = arg
    M = 4 ** k
    out = []
    for d, known in ds:
        twoD = (d % 2 == 1) and k >= 2 and (n + 1, k) in D and D[(n + 1, k)][1] <= d
        if twoD:
            B0, B1 = 5 * M // 8 - 1, 5 * M // 8 - 4
        else:
            B0, B1 = 3 * M // 4 - 3, 3 * M // 4
        xs = list(range(d, n + 1))
        v, ma = float_primal(n, k, d, xs, B0, B1)
        out.append((d, known, v, ma))
    return (n, k, out)


def main():
    recs = {}
    with open(os.path.join(HERE, "f4_sieve_results_n130_k16.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            recs[(r["n"], r["k"])] = r
    jobs = []
    for (n, k), r in sorted(recs.items()):
        lo, hi = r["lo"], r["hi"]
        ds = [(e["d"], "INFEAS") for e in r["exclusions"]]
        stop = r["new_hi"] if r["exclusions"] else hi
        if stop > lo:
            ds.append((stop, "FEAS"))
        if ds:
            jobs.append((n, k, ds))
    t0 = time.time()
    res = []
    with Pool(15) as p:
        for r in p.imap_unordered(job, jobs, chunksize=8):
            res.append(r)
    print(f"{len(res)} cells in {time.time()-t0:.0f}s")
    feas, infeas = [], []
    for n, k, out in res:
        for d, known, v, ma in out:
            (infeas if known == "INFEAS" else feas).append((ma, v, n, k, d))
    feas.sort()
    infeas.sort()
    print("FEASIBLE known: count", len(feas))
    print("  largest 12 min_a0:", [(f"{ma:.2e}", v, n, k, d) for ma, v, n, k, d in feas[-12:]])
    print("INFEASIBLE known: count", len(infeas))
    for ma, v, n, k, d in infeas:
        print(f"  n={n} k={k} d={d} min_a0={ma:.3e} verdict={v}")
    buckets = {}
    for ma, v, _, _, _ in feas:
        b = ("<=0" if ma <= 0 else "<1e-9" if ma < 1e-9 else "<1e-7" if ma < 1e-7
             else "<1e-5" if ma < 1e-5 else ">=1e-5")
        buckets[b] = buckets.get(b, 0) + 1
    print("feasible min_a0 buckets:", buckets)


if __name__ == "__main__":
    main()
