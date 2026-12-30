#!/usr/bin/env python3
"""Live prior-art check against codetables.de for all F4 Hermitian sweep results.

Queries https://www.codetables.de/BKLC/BKLC.php?q=4&n=<n>&k=<k> for:
  - all 6 strict Hermitian-cut wins
  - all license dependency cells (n+1 cells for ext-licensed wins)
  - all 112 improved cells (full check, not just sample)
  - all 121 ordinary Delsarte LP hits

Parses live lower/upper bounds and classifies each result honestly:
  N1_UNCONDITIONAL: our new_hi < live d_UB (strict improvement, unconditional)
  N1_EXT_LICENSED:  our new_hi < live d_UB but relies on extension license
  N0_STALE_PINNED:  live d_UB <= our new_hi (live already tightened beyond pinned)
  N0_MATCH:         live d_UB == pinned hi (no change, our improvement stands)
"""
import json
import re
import subprocess
import sys
import time
from fractions import Fraction

HERE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve"


def fetch_live(n, k):
    """Fetch live codetables.de bounds for [n,k]_4. Returns (lo, hi, raw_html)."""
    url = f"https://www.codetables.de/BKLC/BKLC.php?q=4&n={n}&k={k}"
    try:
        r = subprocess.run(["curl", "-s", "-m", "30", url],
                           capture_output=True, text=True, timeout=35)
        html = r.stdout
        # Parse: <TD>lower bound:</TD><TD>128</TD></TR><TR><TD>upper bound:</TD><TD>136</TD>
        m_lo = re.search(r'lower bound:</TD><TD>(\d+)</TD>', html)
        m_hi = re.search(r'upper bound:</TD><TD>(\d+)</TD>', html)
        if m_lo and m_hi:
            return int(m_lo.group(1)), int(m_hi.group(1)), html
        return None, None, html
    except Exception as e:
        return None, None, str(e)


def load_pinned():
    import csv
    D = {}
    with open(f"{HERE}/pinned_gf4_grassl.csv") as f:
        for row in list(csv.reader(f))[1:]:
            D[(int(row[0]), int(row[1]))] = (int(row[2]), int(row[3]))
    return D


def main():
    pinned = load_pinned()
    with open(f"{HERE}/f4_hermitian_full_hits.json") as f:
        H = json.load(f)

    results = {
        "strict_wins": [],
        "license_deps": [],
        "all_improved_cells": [],
        "delsarte_hits": [],
        "summary": {},
    }

    # Collect all unique (n,k) cells to query
    cells_to_query = set()

    # 6 strict wins
    strict_wins = []
    for cell in H["hits"]:
        for e in cell["exclusions"]:
            if e.get("class") == "STRICT_HERMITIAN_WIN":
                strict_wins.append({
                    "n": cell["n"], "k": cell["k"], "d": e["d"],
                    "mode": e["mode"], "new_hi": cell["new_hi"],
                    "pinned_lo": cell["lo"], "pinned_hi": cell["hi"],
                    "unconditional_m1": e.get("unconditional_m1", False),
                    "license_tag": "UNCONDITIONAL" if (e.get("unconditional_m1") or e["mode"].startswith("1D")) else "EXTENSION_LICENSED",
                    "dependency": e.get("dependency"),
                })
                cells_to_query.add((cell["n"], cell["k"]))
                # Also query license dependency cells
                dep = e.get("dependency")
                if dep:
                    for lc in dep.get("license_cells", []):
                        cells_to_query.add((lc[0], lc[1]))

    # All 112 improved cells
    for cell in H["hits"]:
        cells_to_query.add((cell["n"], cell["k"]))

    # All Delsarte-already-closes hits (121)
    delsarte_cells = set()
    for cell in H["hits"]:
        for e in cell["exclusions"]:
            if e.get("class") == "DELSARTE_ALREADY_CLOSES":
                delsarte_cells.add((cell["n"], cell["k"]))
                cells_to_query.add((cell["n"], cell["k"]))

    print(f"Total unique cells to query: {len(cells_to_query)}", file=sys.stderr)

    # Fetch all cells with rate limiting
    live_cache = {}
    for i, (n, k) in enumerate(sorted(cells_to_query)):
        lo, hi, html = fetch_live(n, k)
        live_cache[(n, k)] = (lo, hi)
        if (i + 1) % 20 == 0:
            print(f"  fetched {i+1}/{len(cells_to_query)}...", file=sys.stderr)
        time.sleep(0.3)  # be polite

    # Classify strict wins
    for sw in strict_wins:
        n, k = sw["n"], sw["k"]
        live_lo, live_hi = live_cache.get((n, k), (None, None))
        pinned_lo, pinned_hi = sw["pinned_lo"], sw["pinned_hi"]
        new_hi = sw["new_hi"]

        entry = dict(sw)
        entry["live_lo"] = live_lo
        entry["live_hi"] = live_hi
        entry["pinned_match_live"] = (live_lo == pinned_lo and live_hi == pinned_hi)

        if live_hi is None:
            entry["classification"] = "ERROR_FETCH"
        elif new_hi < live_hi:
            if sw["license_tag"] == "UNCONDITIONAL":
                entry["classification"] = "N1_LIVE_STRICT_UNCONDITIONAL"
            else:
                entry["classification"] = "N1_LIVE_STRICT_EXT_LICENSED"
        elif live_hi < pinned_hi:
            entry["classification"] = "N0_STALE_PINNED_LIVE_TIGHTER"
        elif live_hi == pinned_hi:
            entry["classification"] = "N0_PINNED_MATCHES_LIVE"
        else:
            entry["classification"] = "N0_LIVE_LOOSER_THAN_PINNED"

        # Check license deps against live
        if sw.get("dependency"):
            dep_checks = []
            for lc in sw["dependency"]["license_cells"]:
                dlo, dhi = live_cache.get((lc[0], lc[1]), (None, None))
                plo, phi = pinned.get((lc[0], lc[1]), (None, None))
                dep_checks.append({
                    "cell": lc, "live_hi": dhi, "pinned_hi": phi,
                    "license_holds_live": (dhi is not None and dhi <= sw["d"]),
                    "license_holds_pinned": (phi is not None and phi <= sw["d"]),
                })
            entry["dependency_live_check"] = dep_checks

        results["strict_wins"].append(entry)

    # Classify all improved cells
    for cell in H["hits"]:
        n, k = cell["n"], cell["k"]
        live_lo, live_hi = live_cache.get((n, k), (None, None))
        entry = {
            "n": n, "k": k, "pinned_lo": cell["lo"], "pinned_hi": cell["hi"],
            "new_hi": cell["new_hi"], "live_lo": live_lo, "live_hi": live_hi,
        }
        if live_hi is None:
            entry["classification"] = "ERROR_FETCH"
        elif cell["new_hi"] < live_hi:
            entry["classification"] = "IMPROVEMENT_STANDS"
        elif live_hi < cell["hi"]:
            entry["classification"] = "STALE_PINNED_LIVE_TIGHTER"
        else:
            entry["classification"] = "PINNED_MATCHES_LIVE"
        results["all_improved_cells"].append(entry)

    # Summary
    classifications = {}
    for sw in results["strict_wins"]:
        c = sw["classification"]
        classifications[c] = classifications.get(c, 0) + 1
    results["summary"]["strict_wins"] = classifications

    imp_classifications = {}
    for c in results["all_improved_cells"]:
        cl = c["classification"]
        imp_classifications[cl] = imp_classifications.get(cl, 0) + 1
    results["summary"]["all_improved"] = imp_classifications

    results["summary"]["total_cells_queried"] = len(cells_to_query)
    results["summary"]["delsarte_cells"] = len(delsarte_cells)

    out_path = f"{HERE}/live_prior_art_results.json"
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2, sort_keys=True)
    print(f"Wrote {out_path}", file=sys.stderr)

    # Print summary
    print("\n=== STRICT WINS CLASSIFICATION ===")
    for sw in results["strict_wins"]:
        print(f"  [{sw['n']},{sw['k']}]_4 d={sw['d']}: pinned_hi={sw['pinned_hi']} live_hi={sw['live_hi']} new_hi={sw['new_hi']} -> {sw['classification']}")
        if sw.get("dependency_live_check"):
            for dc in sw["dependency_live_check"]:
                print(f"    dep {dc['cell']}: live_hi={dc['live_hi']} pinned_hi={dc['pinned_hi']} license_live={dc['license_holds_live']} license_pinned={dc['license_holds_pinned']}")

    print("\n=== SUMMARY ===")
    print(f"  Strict wins: {classifications}")
    print(f"  All improved: {imp_classifications}")
    print(f"  Total cells queried: {len(cells_to_query)}")


main()
