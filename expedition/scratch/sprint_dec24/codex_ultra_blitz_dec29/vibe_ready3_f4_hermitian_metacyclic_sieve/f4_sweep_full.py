#!/usr/bin/env python3
"""READY-3 extended F4 Hermitian sweep: all open cells n<=256, k<=20, m=1..4 cuts.

Cut theory (proved in READY3_F4_EXTENDED_REPORT.md, audited in f4_math_audit.py):
  H(c) = wt(c) mod 2 on F4^n; Hermitian form <x,y> = sum x_i conj(y_i).
  Lemma (extension license): if no [n+1, k-j, >= d+1]_4 code exists for
  j = 0..m-2 (d odd), then EVERY [n,k,>=d]_4 code contains m pairwise
  Hermitian-orthogonal words of weight exactly d (orthonormal m-tuple), so the
  Hermitian form on C has rank >= m and U = span(those words) is a nondegenerate
  m-dim Hermitian subspace of C.
  Coset splits of a nondegenerate m-dim U: every coset splits parity
  (2^(2m-1) - 2^(m-1), 2^(2m-1) + 2^(m-1)) in some order; the ZERO coset split is
  forced: #even - #odd = (-2)^m.  Hence with S = 2^(2m-1)+2^(m-1), E0/O0 the zero
  coset even/odd counts:
      N_even(nonzero) <= (E0-1) + S*(M/4^m - 1) =: B0(m)
      N_odd           <= O0   + S*(M/4^m - 1) =: B1(m)
  m=1: (3M/4-3, 3M/4)      m=2: (5M/8-1, 5M/8-4)
  m=3: (9M/16-9, 9M/16)    m=4: (17M/32-1, 17M/32-16)
  m=1 is unconditional via the case split (odd word / all-even => 2k<=n).
  m>=2 requires d odd, k>=m, and table licenses at (n+1, k-j), j=0..m-2.

LP screening: float64 simplex (two pivot rules) with EXACT rational confirmation
of every claimed exclusion (f4_fast_lp.screened_primal).  Float "feasible" is
conservative (can only miss marginal exclusions, never fabricate one); all claimed
 hits carry exact integer Farkas certificates.

Usage: python3 f4_sweep_full.py [workers]
Writes f4_sieve_full_results.jsonl (all cells) and f4_hermitian_full_hits.json.
"""
import csv, json, os, sys, time
from fractions import Fraction
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from exact_simplex import exact_primal, certificate_to_int, kraw
from f4_fast_lp import screened_primal

Q = 4

D = {}
with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
    for n, k, l, h in list(csv.reader(f))[1:]:
        D[(int(n), int(k))] = (int(l), int(h))


def frac_str(v):
    if v.denominator == 1:
        return str(v.numerator)
    return f"{v.numerator}/{v.denominator}"


def cert_json(cert):
    ic = certificate_to_int(cert)
    K = kraw(cert["n"])
    obj = cert["y"] * (cert["M"] - 1) + sum(v * K[j][0] for j, v in cert["z"].items())
    if cert["B0"] is not None:
        obj += cert["p"] * cert["B0"] + cert["q"] * cert["B1"]
    return {
        "int": ic,
        "margin": frac_str(-obj),
        "B0": cert["B0"], "B1": cert["B1"],
    }


def witness_json(A):
    return {str(x): frac_str(v) for x, v in sorted(A.items())}


def cut_bounds(m, M):
    """(B0, B1) for nondegenerate m-dim Hermitian cut, M = 4^k."""
    if m == 1:
        return 3 * M // 4 - 3, 3 * M // 4
    if m == 2:
        return 5 * M // 8 - 1, 5 * M // 8 - 4
    if m == 3:
        return 9 * M // 16 - 9, 9 * M // 16
    if m == 4:
        return 17 * M // 32 - 1, 17 * M // 32 - 16
    raise ValueError(m)


def griesmer_sum(d, k):
    s = 0
    p = 1
    for _ in range(k):
        s += -(-d // p)  # ceil(d / 4^i)
        p *= Q
    return s


def max_licensed_m(n, k, d):
    """Largest m in 1..4 whose extension licenses hold per the pinned table."""
    if d % 2 == 0:
        return 1
    mmax = 1
    for m in (2, 3, 4):
        if k < m:
            break
        ok = True
        for j in range(0, m - 1):
            cell = (n + 1, k - j)
            if k - j < 1 or cell not in D or D[cell][1] > d:
                ok = False
                break
        if not ok:
            break
        mmax = m
    return mmax


def license_cells(n, k, d, m):
    return [[n + 1, k - j, d + 1] for j in range(0, m - 1)]


def process_cell(arg):
    n, k, lo, hi = arg
    M = Q ** k
    out = {"n": n, "k": k, "lo": lo, "hi": hi, "M": M, "exclusions": []}
    new_hi = hi
    for d in range(hi, lo, -1):
        # --- Griesmer (unconditional) ---
        if griesmer_sum(d, k) > n:
            rec = {"d": d, "mode": "griesmer", "class": "GRIESMER_EXCLUSION",
                   "unconditional": True}
            stO, payO = exact_primal(n, k, d, list(range(d, n + 1)), None, None)
            if stO == "infeasible":
                rec["class"] = "DELSARTE_ALREADY_CLOSES"
                rec["ordinary_cert"] = cert_json(payO)
            elif stO == "feasible":
                rec["class"] = "STRICT_GRIESMER_WIN"
                rec["ordinary_witness"] = witness_json(payO)
            else:
                out["error"] = f"ordinary LP error at d={d}"
                break
            out["exclusions"].append(rec)
            new_hi = d - 1
            continue
        mmax = max_licensed_m(n, k, d)
        xsA = list(range(d, n + 1))
        excluded = False
        mode = None
        certA = certB = None
        B0 = B1 = None
        deps = None
        if mmax >= 2:
            B0 = min(cut_bounds(m, M)[0] for m in range(1, mmax + 1))
            B1 = min(cut_bounds(m, M)[1] for m in range(1, mmax + 1))
            stA, payA, infoA = screened_primal(n, k, d, xsA, B0, B1)
            if stA == "error":
                out["error"] = f"LP-A error at d={d}"
                break
            if stA == "infeasible":
                excluded = True
                mode = f"{mmax}D-hermitian(extension-licensed)"
                certA = cert_json(payA)
                deps = license_cells(n, k, d, mmax)
                out.setdefault("float_info", {})[str(d)] = infoA
        else:
            B0, B1 = cut_bounds(1, M)
            stA, payA, infoA = screened_primal(n, k, d, xsA, B0, B1)
            if stA == "error":
                out["error"] = f"LP-A error at d={d}"
                break
            out.setdefault("float_info", {})[str(d)] = infoA
            if stA == "infeasible":
                if 2 * k > n:
                    excluded = True
                    mode = "1D-hermitian(case1-only,2k>n)"
                    certA = cert_json(payA)
                else:
                    xsB = [x for x in xsA if x % 2 == 0]
                    stB, payB, infoB = screened_primal(n, k, d, xsB, None, None)
                    if stB == "error":
                        out["error"] = f"LP-B error at d={d}"
                        break
                    if stB == "infeasible":
                        excluded = True
                        mode = "1D-hermitian(case-split)"
                        certA = cert_json(payA)
                        certB = cert_json(payB)
        if not excluded:
            break
        if d <= lo:
            out["error"] = f"BUG: excluded d={d} <= lo={lo}"
            break
        # --- honest labeling: would the unconditional m=1 case split also exclude? ---
        uncond = (mode == "griesmer") or mode.startswith("1D")
        if mmax >= 2 and not uncond:
            B0u, B1u = cut_bounds(1, M)
            stU, payU, _ = screened_primal(n, k, d, xsA, B0u, B1u)
            if stU == "infeasible":
                if 2 * k > n:
                    uncond = True
                else:
                    xsB = [x for x in xsA if x % 2 == 0]
                    stUb, _, _ = screened_primal(n, k, d, xsB, None, None)
                    uncond = (stUb == "infeasible")
        # --- ordinary Delsarte LP classification (exact, only on exclusions) ---
        stO, payO = exact_primal(n, k, d, xsA, None, None)
        if stO == "error":
            out["error"] = f"ordinary LP error at d={d}"
            break
        rec = {"d": d, "mode": mode, "mmax": mmax, "B0": B0, "B1": B1,
               "certA": certA, "certB": certB,
               "unconditional_m1": uncond,
               "ordinary": ("infeasible" if stO == "infeasible" else "feasible")}
        if deps:
            rec["dependency"] = {"license_cells": deps,
                                 "requires": "no [n+1,k-j,>=d+1]_4 code for j=0..mmax-2 (table)"}
        if stO == "infeasible":
            rec["class"] = "DELSARTE_ALREADY_CLOSES"
            rec["ordinary_cert"] = cert_json(payO)
        else:
            rec["class"] = "STRICT_HERMITIAN_WIN" if "hermitian" in mode else "STRICT_GRIESMER_WIN"
            rec["ordinary_witness"] = witness_json(payO)
        out["exclusions"].append(rec)
        new_hi = d - 1
    out["new_hi"] = new_hi
    out["improved"] = new_hi < hi
    return out


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    cells = [(n, k, lo, hi) for (n, k), (lo, hi) in sorted(D.items())
             if lo < hi and n <= 256 and 1 <= k <= 20 and lo >= 1]
    print(f"cells to screen: {len(cells)}", flush=True)
    t0 = time.time()
    results = []
    with Pool(workers) as pool:
        for i, res in enumerate(pool.imap_unordered(process_cell, cells, chunksize=4)):
            results.append(res)
            if (i + 1) % 250 == 0:
                print(f"  {i+1}/{len(cells)} done, {time.time()-t0:.0f}s", flush=True)
    results.sort(key=lambda r: (r["n"], r["k"]))
    outpath = os.path.join(HERE, "f4_sieve_full_results.jsonl")
    with open(outpath, "w") as f:
        for r in results:
            f.write(json.dumps(r, sort_keys=True) + "\n")
    hits = [r for r in results if r["improved"]]
    for r in hits:
        r.pop("float_info", None)
    hitpath = os.path.join(HERE, "f4_hermitian_full_hits.json")
    with open(hitpath, "w") as f:
        json.dump({"task": "READY-3 extended F4 Hermitian sweep n<=256 k<=20 m=1..4",
                   "table_sha256": "1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba",
                   "cells_screened": len(results),
                   "cells_improved": len(hits),
                   "hits": hits}, f, sort_keys=True, indent=1)
    nwins = sum(1 for r in results for e in r["exclusions"] if e["class"] == "STRICT_HERMITIAN_WIN")
    nerr = sum(1 for r in results if "error" in r)
    print(f"DONE {len(results)} cells in {time.time()-t0:.0f}s: improved={len(hits)} "
          f"strict_hermitian_wins={nwins} errors={nerr}", flush=True)
    print("wrote", outpath, "and", hitpath, flush=True)


if __name__ == "__main__":
    main()
