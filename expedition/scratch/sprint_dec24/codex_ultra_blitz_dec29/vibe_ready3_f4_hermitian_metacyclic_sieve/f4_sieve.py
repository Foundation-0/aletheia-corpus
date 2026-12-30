#!/usr/bin/env python3
"""READY-3 Task A: F4 Hermitian linear-code sieve over the pinned Grassl q=4 table.

For every open [n,k]_4 cell (table lower bound lo < upper bound hi on d) we try to
exclude d* = hi, hi-1, ... (consecutive from the top) using the exact Delsarte LP
strengthened with the new F4 Hermitian residue cuts:

  Case split (unconditional, rigorous):
    Case 1: C contains an odd-weight word v.  Cosets of <v> split parity (1,3)
            => N_0 <= 3M/4 - 3, N_1 <= 3M/4   (1D Hermitian line bound)
    Case 2: C is even (all weights even).  Then odd A_x = 0; also forces 2k <= n
            (trace-form total isotropy), so Case 2 is impossible when 2k > n.
  2D upgrade (licensed when d* is odd and the pinned table excludes
  [n+1,k,>=d*+1]_4, mirroring Cloud-U16 Lemma 2): any [n,k,>=d*] code then has
  distance exactly d* and contains a 2D nondegenerate Hermitian subspace
  U = span(v,w), H(v)=H(w)=1, <v,w>=0; cosets of U split parity (6,10)
            => N_0 <= 5M/8 - 1, N_1 <= 5M/8 - 4, and Case 2 is impossible.

All LP feasibility/infeasibility decisions and all Farkas certificates are EXACT
(Fraction/int simplex with dual extraction). Zero floats.

Usage: python3 f4_sieve.py [NMAX] [KMAX] [workers]
Writes f4_sieve_results.jsonl (one line per open cell).
"""
import csv, json, os, sys, time
from fractions import Fraction
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
CSV = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/data/gf4.csv"
sys.path.insert(0, HERE)
from exact_simplex import exact_primal, certificate_to_int, kraw  # noqa: E402

Q = 4


def load_table():
    D = {}
    with open(CSV) as f:
        for n, k, l, h in list(csv.reader(f))[1:]:
            D[(int(n), int(k))] = (int(l), int(h))
    return D


D = load_table()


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
        "margin_num": -obj.numerator if obj.denominator == 1 else None,
        "margin": frac_str(-obj),
        "B0": cert["B0"], "B1": cert["B1"],
    }


def witness_json(A):
    return {str(x): frac_str(v) for x, v in sorted(A.items())}


def process_cell(arg):
    n, k, lo, hi = arg
    M = Q ** k
    out = {"n": n, "k": k, "lo": lo, "hi": hi, "M": M, "exclusions": []}
    new_hi = hi
    for d in range(hi, lo, -1):
        twoD = (d % 2 == 1) and k >= 2 and (n + 1, k) in D and D[(n + 1, k)][1] <= d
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
            certA = cert_json(payA)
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
                    certB = cert_json(payB)
        if not excluded:
            break
        if d <= lo:
            raise RuntimeError(f"BUG: excluded d={d} <= lo={lo} at {(n, k)}")
        # ordinary Delsarte LP at d (no cuts) for strict-win classification
        stO, payO = exact_primal(n, k, d, xsA, None, None)
        if stO == "error":
            out["error"] = f"ordinary LP error at d={d}"
            break
        rec = {"d": d, "mode": mode, "twoD_licensed": twoD,
               "B0": B0, "B1": B1, "certA": certA, "certB": certB,
               "ordinary": ("infeasible" if stO == "infeasible" else "feasible")}
        if stO == "infeasible":
            rec["ordinary_cert"] = cert_json(payO)
            rec["class"] = "DELSARTE_ALREADY_CLOSES"
        else:
            rec["ordinary_witness"] = witness_json(payO)
            rec["class"] = "STRICT_HERMITIAN_WIN"
        if twoD:
            rec["dependency"] = {"cell": [n + 1, k], "table_upper_bound": D[(n + 1, k)][1],
                                 "requires": f"no [n+1,k,>=d+1]_4 code (table hi={D[(n+1,k)][1]} <= d={d})"}
        out["exclusions"].append(rec)
        new_hi = d - 1
    out["new_hi"] = new_hi
    out["improved"] = new_hi < hi
    return out


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 130
    KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    cells = [(n, k, lo, hi) for (n, k), (lo, hi) in sorted(D.items())
             if lo < hi and n <= NMAX and 1 <= k <= KMAX and lo >= 1]
    print(f"cells to screen: {len(cells)} (n<={NMAX}, k<={KMAX})", flush=True)
    t0 = time.time()
    results = []
    with Pool(workers) as pool:
        for i, res in enumerate(pool.imap_unordered(process_cell, cells, chunksize=4)):
            results.append(res)
            if (i + 1) % 100 == 0:
                print(f"  {i+1}/{len(cells)} done, {time.time()-t0:.0f}s", flush=True)
    results.sort(key=lambda r: (r["n"], r["k"]))
    outpath = os.path.join(HERE, f"f4_sieve_results_n{NMAX}_k{KMAX}.jsonl")
    with open(outpath, "w") as f:
        for r in results:
            f.write(json.dumps(r, sort_keys=True) + "\n")
    nwins = sum(1 for r in results for e in r["exclusions"] if e["class"] == "STRICT_HERMITIAN_WIN")
    nimp = sum(1 for r in results if r["improved"])
    nerr = sum(1 for r in results if "error" in r)
    print(f"DONE {len(results)} cells in {time.time()-t0:.0f}s: improved={nimp} "
          f"strict_wins={nwins} errors={nerr}", flush=True)
    print("wrote", outpath, flush=True)


if __name__ == "__main__":
    main()
