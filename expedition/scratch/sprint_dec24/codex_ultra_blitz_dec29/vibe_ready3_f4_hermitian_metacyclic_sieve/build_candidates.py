#!/usr/bin/env python3
"""Build f4_hermitian_candidates.json from f4_sieve_results.jsonl."""
import json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE_SHA256 = "1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba"
TABLE_URL = "https://www.codetables.de/BKLC/Tables_color.php?q=4&n0=1&n1=256&k0=1&k1=256"
TABLE_FETCH_UTC = "2026-12-29T18:05:10.638959+00:00"
TABLE_RAW_SHA256 = "2ed9bd621f204f6fbcad7d5db95db1f85e1b0587d0d1cd318f02ff1367a04eca"


def margin_of(ex):
    c = ex.get("certA")
    if c is None:
        return Fraction(0)
    return Fraction(c["margin"])


def main():
    import glob
    rows = []
    seen = set()
    for path in sorted(glob.glob(os.path.join(HERE, "f4_sieve_results*.jsonl"))):
        for l in open(path):
            r = json.loads(l)
            key = (r["n"], r["k"])
            if key in seen:
                continue
            seen.add(key)
            rows.append(r)
    improved = [r for r in rows if r.get("improved")]
    errors = [r for r in rows if "error" in r]
    cells = []
    for r in improved:
        wins = [e for e in r["exclusions"] if e["class"] == "STRICT_HERMITIAN_WIN"]
        dels = [e for e in r["exclusions"] if e["class"] == "DELSARTE_ALREADY_CLOSES"]
        total_margin = sum((margin_of(e) for e in r["exclusions"]), Fraction(0))
        cells.append({
            "n": r["n"], "k": r["k"], "table_lo": r["lo"], "table_hi": r["hi"],
            "new_upper_bound": r["new_hi"], "M": r["M"],
            "num_exclusions": len(r["exclusions"]),
            "num_strict_hermitian_wins": len(wins),
            "num_delsarte_closures": len(dels),
            "total_margin": str(total_margin),
            "exclusions": r["exclusions"],
        })
    # ranking: strict wins desc, total margin desc, n asc, k asc
    def key(c):
        return (-c["num_strict_hermitian_wins"], -Fraction(c["total_margin"]), c["n"], c["k"])
    cells.sort(key=key)
    shortlist = cells[:80]
    for i, c in enumerate(shortlist):
        c["rank"] = i + 1
    out = {
        "task": "READY-3 Task A: F4 Hermitian linear-code sieve + exact integer Farkas certificates",
        "theorem": ("x*sigma(x)=1 on F_q^x iff q in {2,3,4}; over F_4 with sigma(x)=x^2 the Hermitian "
                     "norm H(c)=sum c_i*conj(c_i) in F_2 satisfies H(c) = wt(c) mod 2. Coset parity splits: "
                     "1D line (1,3) => N_r <= 3M/4; 2D nondegenerate (6,10) => N_r <= 5M/8; "
                     "general mD nondegenerate 2^(2m-1) +/- 2^(m-1) => N_r <= (1/2 + 2^(-m-1)) M."),
        "case_split": ("Case 1 (C has an odd-weight word v): cosets of <v> split (1,3), zero coset "
                       "contributes (0 even, 3 odd) among x>=d => N_0 <= 3M/4-3, N_1 <= 3M/4. "
                       "Case 2 (C even): odd A_x = 0; forces 2k <= n (trace-form isotropy). "
                       "2D license (d odd, table excludes [n+1,k,>=d+1]_4): dist(C)=d exactly and C contains "
                       "a 2D nondegenerate Hermitian subspace; zero coset contributes (9 even, 6 odd) => "
                       "N_0 <= 5M/8-1, N_1 <= 5M/8-4, and Case 2 is impossible."),
        "table": {
            "source": "Grassl codetables.de BKLC q=4 (pinned local snapshot from Door 44)",
            "url": TABLE_URL, "fetch_utc": TABLE_FETCH_UTC,
            "raw_html_sha256": TABLE_RAW_SHA256, "csv_sha256": TABLE_SHA256,
            "csv_file": "pinned_gf4_grassl.csv",
        },
        "scope": {"note": "open cells (table lo < hi) with n <= 130, 1 <= k <= 16, lo >= 1",
                  "cells_screened": len(rows), "cells_improved": len(improved),
                  "cells_with_errors": len(errors)},
        "counts": {
            "exclusions_total": sum(c["num_exclusions"] for c in cells),
            "strict_hermitian_wins": sum(c["num_strict_hermitian_wins"] for c in cells),
            "delsarte_closures": sum(c["num_delsarte_closures"] for c in cells),
        },
        "shortlist_size": len(shortlist),
        "cells": cells,
    }
    path = os.path.join(HERE, "f4_hermitian_candidates.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print("wrote", path)
    print("improved cells:", len(improved), "strict wins:", out["counts"]["strict_hermitian_wins"],
          "delsarte closures:", out["counts"]["delsarte_closures"], "errors:", len(errors))
    for c in shortlist[:15]:
        print(f"  rank{c['rank']}: [{c['n']},{c['k']}]_4 table[{c['table_lo']},{c['table_hi']}] "
              f"-> d<={c['new_upper_bound']} wins={c['num_strict_hermitian_wins']} "
              f"margin={c['total_margin']}")


if __name__ == "__main__":
    main()
