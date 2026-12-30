#!/usr/bin/env python3
"""Fixpoint licensing pass for the F4 Hermitian sieve (U16-style dependency DAG).

The 2D Hermitian cut at cell (n,k,d*) is licensed when no [n+1,k,>=d*+1]_4 code
exists. Besides the pinned table upper bounds, our OWN proved exclusions provide
such facts, so exclusions cascade: excluding (n+1,k,d+1) licenses the 2D cut at
(n,k,d) (d odd). This script iterates to a fixpoint over the open cells in scope,
processing only cells whose licensing facts changed ("dirty" cells).

Dependency direction: (n,k,d) depends on (n+1,k,d+1) — n strictly increases along
any dependency chain, so the DAG is acyclic by construction.

Writes f4_fixpoint_results.jsonl (merged records for all touched cells).
Stdlib + exact_simplex only; zero floats.
"""
import glob
import json
import os
import sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from exact_simplex import exact_primal, certificate_to_int, kraw  # noqa: E402
import f4_sieve  # noqa: E402  (loads pinned table D; main() guarded)

Q = 4
D = f4_sieve.D
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 256
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20
WORKERS = int(sys.argv[3]) if len(sys.argv) > 3 else 8

FACTS = {}  # worker-global: (n,k) -> set of d with "no [n,k,>=d]_4 code"


def init_worker(facts):
    global FACTS
    FACTS = facts


def table_facts():
    facts = {}
    for (n, k), (lo, hi) in D.items():
        facts[(n, k)] = set(range(hi + 1, n + 2))
    return facts


def load_proved_exclusions():
    """Return {(n,k): set of excluded d} from all previous result files."""
    proved = {}
    paths = sorted(glob.glob(os.path.join(HERE, "f4_sieve_results*.jsonl")))
    paths += sorted(glob.glob(os.path.join(HERE, "f4_fixpoint_results.jsonl")))
    for path in paths:
        if not os.path.exists(path):
            continue
        for line in open(path):
            r = json.loads(line)
            for e in r.get("exclusions", []):
                proved.setdefault((r["n"], r["k"]), set()).add(e["d"])
    return proved


def license_source(n, k, d):
    """Return None or ('table'|'proved', info) for 2D licensing at (n,k,d)."""
    if d % 2 == 0 or k < 2:
        return None
    if d + 1 not in FACTS.get((n + 1, k), set()):
        return None
    if (n + 1, k) in D and D[(n + 1, k)][1] <= d:
        return ("table", {"cell": [n + 1, k], "table_upper_bound": D[(n + 1, k)][1]})
    return ("proved_exclusion", {"cell": [n + 1, k], "excluded_d": d + 1})


def process_cell(arg):
    n, k, lo, hi = arg
    M = Q ** k
    out = {"n": n, "k": k, "lo": lo, "hi": hi, "M": M, "exclusions": []}
    new_hi = hi
    for d in range(hi, lo, -1):
        lic = license_source(n, k, d)
        twoD = lic is not None
        if twoD:
            B0, B1 = 5 * M // 8 - 1, 5 * M // 8 - 4
        else:
            B0, B1 = 3 * M // 4 - 3, 3 * M // 4
        xsA = list(range(d, n + 1))
        stA, payA = exact_primal(n, k, d, xsA, B0, B1)
        if stA == "error":
            out["error"] = f"LP-A error at d={d}"
            break
        excluded = False
        certA = certB = None
        mode = None
        if stA == "infeasible":
            certA = f4_sieve.cert_json(payA)
            if twoD:
                excluded, mode = True, "2D-hermitian(extension-licensed)"
            elif 2 * k > n:
                excluded, mode = True, "1D-hermitian(case1-only,2k>n)"
            else:
                xsB = [x for x in xsA if x % 2 == 0]
                stB, payB = exact_primal(n, k, d, xsB, None, None)
                if stB == "error":
                    out["error"] = f"LP-B error at d={d}"
                    break
                if stB == "infeasible":
                    excluded, mode = True, "1D-hermitian(case-split)"
                    certB = f4_sieve.cert_json(payB)
        if not excluded:
            break
        if d <= lo:
            raise RuntimeError(f"BUG: excluded d={d} <= lo={lo} at {(n, k)}")
        stO, payO = exact_primal(n, k, d, xsA, None, None)
        if stO == "error":
            out["error"] = f"ordinary LP error at d={d}"
            break
        rec = {"d": d, "mode": mode, "twoD_licensed": twoD,
               "B0": B0, "B1": B1, "certA": certA, "certB": certB,
               "ordinary": ("infeasible" if stO == "infeasible" else "feasible")}
        if stO == "infeasible":
            rec["ordinary_cert"] = f4_sieve.cert_json(payO)
            rec["class"] = "DELSARTE_ALREADY_CLOSES"
        else:
            rec["ordinary_witness"] = f4_sieve.witness_json(payO)
            rec["class"] = "STRICT_HERMITIAN_WIN"
        if twoD:
            src, info = lic
            rec["dependency"] = dict(info)
            rec["dependency"]["source"] = src
            if src == "table":
                rec["dependency"]["requires"] = (
                    f"no [n+1,k,>=d+1]_4 code (table hi={info['table_upper_bound']} <= d={d})")
            else:
                rec["dependency"]["requires"] = (
                    f"no [n+1,k,>=d+1]_4 code (proved exclusion at {info['cell']} d={info['excluded_d']})")
        out["exclusions"].append(rec)
        new_hi = d - 1
    out["new_hi"] = new_hi
    out["improved"] = new_hi < hi
    return out


def merge_records(old, new):
    """Merge exclusion lists by d, preferring records with more info (2D over 1D)."""
    by_d = {}
    for e in old.get("exclusions", []) + new.get("exclusions", []):
        d = e["d"]
        if d not in by_d or (e["twoD_licensed"] and not by_d[d]["twoD_licensed"]):
            by_d[d] = e
    merged = dict(old)
    merged.update({k: v for k, v in new.items() if k != "exclusions"})
    excl = [by_d[d] for d in sorted(by_d, reverse=True)]
    merged["exclusions"] = excl
    ds = [e["d"] for e in excl]
    merged["new_hi"] = (min(ds) - 1) if ds else merged["hi"]
    merged["improved"] = merged["new_hi"] < merged["hi"]
    merged["num_exclusions"] = len(excl)
    return merged


def main():
    facts = table_facts()
    proved = load_proved_exclusions()
    for cell, ds in proved.items():
        facts.setdefault(cell, set()).update(ds)
    # dirty cells: (n,k) such that (n+1,k) has proved exclusions (new license facts)
    dirty = set()
    for (n2, k2), ds in proved.items():
        if (n2 - 1, k2) in D:
            dirty.add((n2 - 1, k2))
    # all open cells in scope (for reference / later passes)
    open_cells = {(n, k): (lo, hi) for (n, k), (lo, hi) in D.items()
                  if lo < hi and n <= NMAX and 1 <= k <= KMAX and lo >= 1}
    dirty &= set(open_cells)
    print(f"fixpoint start: {len(dirty)} dirty cells, {sum(len(v) for v in proved.values())} proved exclusions loaded", flush=True)

    all_results = {}
    # load previous records for merging
    for path in sorted(glob.glob(os.path.join(HERE, "f4_sieve_results*.jsonl"))):
        for line in open(path):
            r = json.loads(line)
            all_results[(r["n"], r["k"])] = r

    pass_no = 0
    total_new = 0
    while dirty:
        pass_no += 1
        cells = [(n, k, *open_cells[(n, k)]) for (n, k) in sorted(dirty)]
        print(f"pass {pass_no}: {len(cells)} cells", flush=True)
        new_facts = {}
        with Pool(WORKERS, initializer=init_worker, initargs=(facts,)) as pool:
            for res in pool.imap_unordered(process_cell, cells, chunksize=2):
                key = (res["n"], res["k"])
                prev = all_results.get(key)
                if prev is not None:
                    before = {e["d"] for e in prev.get("exclusions", [])}
                    merged = merge_records(prev, res)
                else:
                    before = set()
                    merged = res
                all_results[key] = merged
                after = {e["d"] for e in merged.get("exclusions", [])}
                added = after - before
                if added:
                    total_new += len(added)
                    facts.setdefault(key, set()).update(added)
                    new_facts.setdefault(key, set()).update(added)
                    print(f"  NEW exclusions at {key}: {sorted(added)}", flush=True)
        # next dirty set: cells (n,k) with (n+1,k) in new_facts
        dirty = set()
        for (n2, k2) in new_facts:
            if (n2 - 1, k2) in open_cells:
                dirty.add((n2 - 1, k2))
        print(f"pass {pass_no} done: {total_new} new exclusions total, next dirty={len(dirty)}", flush=True)
        if pass_no > 40:
            print("pass cap reached", flush=True)
            break

    outpath = os.path.join(HERE, "f4_fixpoint_results.jsonl")
    with open(outpath, "w") as f:
        for key in sorted(all_results):
            f.write(json.dumps(all_results[key], sort_keys=True) + "\n")
    print(f"wrote {outpath} with {len(all_results)} cells; total new exclusions this run: {total_new}", flush=True)


if __name__ == "__main__":
    main()
