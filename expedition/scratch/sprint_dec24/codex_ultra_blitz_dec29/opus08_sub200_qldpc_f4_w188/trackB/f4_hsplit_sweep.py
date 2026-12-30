#!/usr/bin/env python3
"""Full UNCONDITIONAL sweep with the exact Hermitian-rank split (no table licenses).

For every open GF(4) cell (n<=256, k<=20, lo<hi in the pinned = live table) and
d = hi, hi-1, ...: [n,k,>=d]_4 is EXCLUDED if
  (G)  Griesmer: sum_{i<k} ceil(d/4^i) > n, or
  (H)  every Hermitian rank h in [max(0,k-n//2), k] gives an infeasible Delsarte LP
       with sum_{even} A_x = E_h - 1, or
  (X)  d odd, all h>=2 infeasible at (n,k,d) and [n+1,k,>=d+1]_4 is excluded by (G)/(H)
       (h in {0,1}: the even words contain an all-even subspace of codim <= 1 with
        min weight >= d+1, which extends to an [n+1,k,>=d+1] code -- extension lemma).
All infeasibility claims carry exact integer Farkas certificates (exact rational simplex);
they are re-verified by the independent zero-float verifier.
"""
import sys, os, json, csv, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from f4_hsplit import lp, E, LAUNCH  # noqa: E402
from exact_simplex import exact_primal, certificate_to_int  # noqa: E402

Q = 4
TABLE = {}
with open(os.path.join(LAUNCH, "pinned_gf4_grassl.csv")) as f:
    for n, k, l, h in list(csv.reader(f))[1:]:
        TABLE[(int(n), int(k))] = (int(l), int(h))


def griesmer(n, k, d):
    s, p = 0, 1
    for _ in range(k):
        s += -(-d // p); p *= Q
    return s > n


def hsplit_fast(n, k, d):
    """h>=2 block first (cheap rejection), then h=0,1.  Returns (verdict, open_h, cases)."""
    M = Q ** k
    hmin = max(0, k - n // 2)
    cases = []
    pending = list(range(max(2, hmin), k + 1))
    while pending:
        vals = [E(h, M) - 1 for h in pending]
        st, cert = lp(n, k, d, min(vals), max(vals))
        cases.append({"h_range": [pending[0], pending[-1]], "S_lo": min(vals), "S_hi": max(vals),
                      "status": st, "cert": cert})
        if st.startswith("infeasible"):
            pending = []
            break
        if len(pending) == 1:
            return "OPEN", pending, cases
        h0 = pending.pop(0)
        s = E(h0, M) - 1
        st0, c0 = lp(n, k, d, s, s)
        cases.append({"h": h0, "S": s, "status": st0, "cert": c0})
        if not st0.startswith("infeasible"):
            return "OPEN", [h0], cases
    open_h = []
    for h in (0, 1):
        if h < hmin or h > k:
            cases.append({"h": h, "status": "impossible"})
            continue
        s = E(h, M) - 1
        st, cert = lp(n, k, d, s, s)
        cases.append({"h": h, "S": s, "status": st, "cert": cert})
        if not st.startswith("infeasible"):
            open_h.append(h)
    return ("EXCLUDED" if not open_h else "OPEN"), open_h, cases


def excluded_direct(n, k, d):
    if griesmer(n, k, d):
        return {"method": "griesmer"}
    v, oh, cases = hsplit_fast(n, k, d)
    if v == "EXCLUDED":
        return {"method": "hsplit", "cases": cases}
    return None


def process(arg):
    n, k, lo, hi = arg
    out = {"n": n, "k": k, "lo": lo, "hi": hi, "exclusions": []}
    new_hi = hi
    t0 = time.time()
    try:
        for d in range(hi, lo, -1):
            if griesmer(n, k, d):
                out["exclusions"].append({"d": d, "method": "griesmer"})
                new_hi = d - 1
                continue
            v, oh, cases = hsplit_fast(n, k, d)
            rec = None
            if v == "EXCLUDED":
                rec = {"d": d, "method": "hsplit", "cases": cases}
            elif d % 2 == 1 and set(oh) <= {0, 1}:
                sub = excluded_direct(n + 1, k, d + 1)
                if sub is not None:
                    rec = {"d": d, "method": "hsplit+extension",
                           "cases": cases,
                           "open_h_resolved_by_extension": oh,
                           "extension_cell": [n + 1, k, d + 1], "extension_proof": sub}
            if rec is None:
                break
            # classify vs ordinary Delsarte LP (exact)
            stO, payO = exact_primal(n, k, d, list(range(d, n + 1)), None, None)
            rec["ordinary"] = stO
            if stO == "infeasible":
                rec["ordinary_cert"] = certificate_to_int(payO)
            out["exclusions"].append(rec)
            new_hi = d - 1
    except Exception as e:  # recorded, never silently dropped
        out["error"] = repr(e)
    out["new_hi"] = new_hi
    out["improved"] = new_hi < hi
    out["seconds"] = round(time.time() - t0, 2)
    return out


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    outp = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "hsplit_sweep_results.jsonl")
    cells = [(n, k, lo, hi) for (n, k), (lo, hi) in sorted(TABLE.items())
             if lo < hi and n <= 256 and 1 <= k <= 20 and lo >= 1]
    # heavy cells last
    cells.sort(key=lambda c: (c[0] * (c[0] - c[3]), c))
    print("cells:", len(cells), flush=True)
    t0 = time.time()
    done = 0
    with open(outp, "w") as fo, Pool(workers) as pool:
        for r in pool.imap_unordered(process, cells, chunksize=2):
            fo.write(json.dumps(r, sort_keys=True) + "\n"); fo.flush()
            done += 1
            if done % 100 == 0:
                print(f"{done}/{len(cells)} {time.time()-t0:.0f}s", flush=True)
    print("DONE", time.time() - t0, flush=True)


if __name__ == "__main__":
    main()
