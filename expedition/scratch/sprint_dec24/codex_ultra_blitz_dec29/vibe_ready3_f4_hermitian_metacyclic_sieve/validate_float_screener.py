#!/usr/bin/env python3
"""Validate f4_fast_lp float screening against the 1150 exact-screened cells.

Replicates f4_sieve.py's decision logic using the float screener (with exact
confirmation of every non-feasible verdict) and compares the resulting exclusion
sets to the recorded exact results in f4_sieve_results_n130_k16.jsonl.
"""
import csv, json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f4_fast_lp import screened_primal

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 4

D = {}
with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
    for n, k, l, h in list(csv.reader(f))[1:]:
        D[(int(n), int(k))] = (int(l), int(h))


def decide_cell(n, k, lo, hi):
    """Float-screen replication of f4_sieve.process_cell. Returns list of excluded d."""
    M = Q ** k
    excluded = []
    for d in range(hi, lo, -1):
        twoD = (d % 2 == 1) and k >= 2 and (n + 1, k) in D and D[(n + 1, k)][1] <= d
        if twoD:
            B0, B1 = 5 * M // 8 - 1, 5 * M // 8 - 4
        else:
            B0, B1 = 3 * M // 4 - 3, 3 * M // 4
        xsA = list(range(d, n + 1))
        stA, _, _ = screened_primal(n, k, d, xsA, B0, B1)
        if stA == "error":
            return None, f"LP-A error at d={d}"
        ok = False
        if stA == "infeasible":
            if twoD or 2 * k > n:
                ok = True
            else:
                xsB = [x for x in xsA if x % 2 == 0]
                stB, _, _ = screened_primal(n, k, d, xsB, None, None)
                if stB == "error":
                    return None, f"LP-B error at d={d}"
                ok = (stB == "infeasible")
        if not ok:
            break
        excluded.append(d)
    return excluded, None


def main():
    recs = {}
    with open(os.path.join(HERE, "f4_sieve_results_n130_k16.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            recs[(r["n"], r["k"])] = r
    cells = sorted(recs)
    t0 = time.time()
    mismatches = []
    errors = 0
    for i, (n, k) in enumerate(cells):
        r = recs[(n, k)]
        lo, hi = r["lo"], r["hi"]
        excl, err = decide_cell(n, k, lo, hi)
        if err:
            errors += 1
            mismatches.append(((n, k), "error", err))
            continue
        recorded = [e["d"] for e in r["exclusions"]]
        if excl != recorded:
            mismatches.append(((n, k), recorded, excl))
        if (i + 1) % 200 == 0:
            print(f"  {i+1}/{len(cells)} {time.time()-t0:.0f}s mismatches={len(mismatches)}", flush=True)
    dt = time.time() - t0
    print(f"validated {len(cells)} cells in {dt:.0f}s ({dt/len(cells)*1000:.0f} ms/cell single-threaded)")
    print(f"errors={errors} mismatches={len(mismatches)}")
    for mm in mismatches[:20]:
        print("MISMATCH:", mm)


if __name__ == "__main__":
    main()
