#!/usr/bin/env python3
"""Higher-order (m=3, m=4) Hermitian cut experiments on the best near-miss cells.

Context: the full sweep only ever fired m=1 and m=2 modes (no m=3/m=4 license
cells exist in the grid: 0 pairs for m=3, 0 in the whole table for m=4 under
the sweep's j=0..m-2 rule).  The part-F proof of f4_lemma_targeted_audit.py
shows the m=2 license (j=0 alone: d_U(n+1,k) <= d, d odd) already forces
Hermitian rank >= 3, which would license m=3 cuts under j=0 alone; rank >= 4
(m=4 cuts) is NOT proved.  This script therefore:
  - tests m=3 cuts at levels where the j=0 license holds (tagged
    "m3_licensed_under_partF_proof" -- proof verified computationally but not
    machine-formalized);
  - tests m=4 cuts everywhere as pure LP strengthenings (tagged
    "experimental_unlicensed" -- NOT claimed as valid exclusions);
  - reports whether the LP becomes infeasible (potential further exclusions).

Cells tested: the 6 strict-win cells (at levels below their new_hi) plus the
top near-miss open cells (smallest hi-lo gap, not improved) at d = hi.
Zero floats in all claimed verdicts: screened_primal exact-confirms every
infeasible verdict with the exact rational simplex.
"""
import csv
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from f4_fast_lp import screened_primal

Q = 4


def load_table():
    D = {}
    with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
        for row in list(csv.reader(f))[1:]:
            D[(int(row[0]), int(row[1]))] = (int(row[2]), int(row[3]))
    return D


def cut_bounds(m, M):
    if m == 1:
        return 3 * M // 4 - 3, 3 * M // 4
    if m == 2:
        return 5 * M // 8 - 1, 5 * M // 8 - 4
    if m == 3:
        return 9 * M // 16 - 9, 9 * M // 16
    if m == 4:
        return 17 * M // 32 - 1, 17 * M // 32 - 16
    raise ValueError(m)


def main():
    D = load_table()
    hits = json.load(open(os.path.join(HERE, "f4_hermitian_full_hits.json")))
    results = []

    def test_cell(n, k, lo, hi, d, tag):
        M = Q ** k
        xs = list(range(d, n + 1))
        rec = {"n": n, "k": k, "d": d, "cell_tag": tag}
        lic_j0 = (d % 2 == 1 and k >= 2 and (n + 1, k) in D and D[(n + 1, k)][1] <= d)
        rec["j0_license_holds"] = lic_j0
        for m in (3, 4):
            if k < m:
                continue
            B0, B1 = cut_bounds(m, M)
            st, pay, info = screened_primal(n, k, d, xs, B0, B1)
            rec[f"m{m}"] = {"B0": B0, "B1": B1, "lp_status": st,
                            "float_verdict": info.get("float_verdict"),
                            "tag": ("m3_licensed_under_partF_proof" if (m == 3 and lic_j0)
                                    else "experimental_unlicensed")}
            if st == "infeasible":
                rec[f"m{m}"]["exact_certificate"] = True
            if st == "error":
                rec[f"m{m}"]["error"] = True
        results.append(rec)

    # 1) strict-win cells: test levels new_hi down to max(lo, new_hi-2)
    for h in hits["hits"]:
        n, k, lo, new_hi = h["n"], h["k"], h["lo"], h["new_hi"]
        has_strict = any(e["class"] == "STRICT_HERMITIAN_WIN" for e in h["exclusions"])
        if not has_strict:
            continue
        for d in range(new_hi, max(lo, new_hi - 2), -1):
            test_cell(n, k, lo, h["hi"], d, "strict_win_cell_below_new_hi")

    # 2) best near-miss open cells (not improved, smallest gap), at d = hi
    rows = []
    with open(os.path.join(HERE, "f4_sieve_full_results.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            if not r["improved"] and r["lo"] < r["hi"] and "error" not in r:
                rows.append(r)
    rows.sort(key=lambda r: (r["hi"] - r["lo"], r["n"], r["k"]))
    for r in rows[:20]:
        test_cell(r["n"], r["k"], r["lo"], r["hi"], r["hi"], "near_miss_open_cell")

    out = {"check": "f4_higher_order_cut_experiments",
           "note": "m=3 tagged licensed only under the part-F proof (j=0 license "
                   "=> rank >= 3); m=4 always experimental/unlicensed. "
                   "Infeasible verdicts are exact-rational confirmed.",
           "tests": results}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")


main()
