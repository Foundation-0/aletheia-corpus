#!/usr/bin/env python3
"""Exact Hermitian-RANK case split for linear [n,k,>=d]_4 codes (UNCONDITIONAL).

Theorem (proved in OPUS08 report, Sec. B.2):  for an F4-linear code C of dimension k
with Hermitian form <x,y> = sum x_i y_i^2, let R = C cap C^{perp_H} (the radical) and
h = k - dim R (the Hermitian rank of C).  Then the number of even-weight codewords
(INCLUDING 0) is exactly
        E_h = M/2 + (-1)^h * M / 2^(h+1),       M = 4^k,
because wt(c) mod 2 = <c,c> is a quadratic form on C (over F2) whose polar form is
Tr<x,y>, whose radical is R, which vanishes on R, and which on C/R is an orthogonal
sum of h anisotropic norm planes (zeros: (4^h + (-1)^h 2^h)/2).  R is Hermitian
self-orthogonal, so k - h <= floor(n/2).

So for every h in [max(0,k-floor(n/2)), k] the Delsarte LP with the extra EQUALITY
   sum_{x even, x>=d} A_x = E_h - 1   (equivalently N_odd = M - E_h)
must be feasible for at least one h.  If all are infeasible (exact Farkas certificates),
no [n,k,>=d]_4 code exists -- with NO table dependency.

LP back-end: READY-3 audited float screen + exact rational simplex (imported read-only
from the launchpad dir); every claimed infeasibility carries an exact certificate that
is re-verified by OUR independent verifier (opus08_verify.py).
"""
import sys, os, json, time
from fractions import Fraction

LAUNCH = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                      "..", "..", "vibe_ready3_f4_hermitian_metacyclic_sieve"))
sys.path.insert(0, LAUNCH)
from exact_simplex import exact_primal, certificate_to_int  # noqa: E402
from f4_fast_lp import screened_primal  # noqa: E402

Q = 4


def E(h, M):
    return M // 2 + (-1) ** h * (M >> (h + 1))


def frac_str(v):
    return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"


def lp(n, k, d, S_lo, S_hi, exact_only=False):
    """Feasibility of Delsarte LP with S_lo <= sum_{even} A_x <= S_hi (nonzero words).
    Returns (status, cert_or_None)."""
    M = Q ** k
    xs = list(range(d, n + 1))
    if S_hi == M - 1 and S_lo == M - 1:   # all-even case: drop odd variables
        xs = [x for x in xs if x % 2 == 0]
        B0 = B1 = None
    else:
        B0, B1 = S_hi, M - 1 - S_lo
    if not xs:
        return "infeasible-empty", None
    if exact_only:
        st, pay = exact_primal(n, k, d, xs, B0, B1)
    else:
        st, pay, _ = screened_primal(n, k, d, xs, B0, B1)
    if st == "infeasible":
        ic = certificate_to_int(pay)
        return "infeasible", {"xs": xs, "B0": B0, "B1": B1, "int": ic}
    return st, None


def hsplit(n, k, d, max_refine=40):
    """Returns dict with verdict EXCLUDED/OPEN and per-case certificates."""
    M = Q ** k
    hmin = max(0, k - n // 2)
    cases = []
    open_cases = []
    # h = 0 and h = 1 individually
    for h in (0, 1):
        if h < hmin or h > k:
            cases.append({"h": h, "status": "impossible(k-h>n/2)" if h < hmin else "impossible(h>k)"})
            continue
        s = E(h, M) - 1
        st, cert = lp(n, k, d, s, s)
        cases.append({"h": h, "S": s, "status": st, "cert": cert})
        if st != "infeasible" and st != "infeasible-empty":
            open_cases.append(h)
    # h >= 2: interval tests with refinement
    hs = [h for h in range(max(2, hmin), k + 1)]
    pending = hs[:]
    refine = 0
    while pending:
        vals = [E(h, M) - 1 for h in pending]
        lo, hi = min(vals), max(vals)
        st, cert = lp(n, k, d, lo, hi)
        cases.append({"h_range": [pending[0], pending[-1]], "S_lo": lo, "S_hi": hi,
                      "status": st, "cert": cert})
        if st in ("infeasible", "infeasible-empty"):
            break
        refine += 1
        if refine > max_refine or len(pending) == 1:
            open_cases.extend(pending)
            break
        # peel off the smallest h individually, continue with the rest
        h0 = pending.pop(0)
        s = E(h0, M) - 1
        st0, cert0 = lp(n, k, d, s, s)
        cases.append({"h": h0, "S": s, "status": st0, "cert": cert0})
        if st0 not in ("infeasible", "infeasible-empty"):
            open_cases.append(h0)
            # cannot exclude this cell; stop early
            break
    verdict = "EXCLUDED" if not open_cases else "OPEN"
    return {"n": n, "k": k, "d": d, "M": M, "hmin": hmin, "verdict": verdict,
            "open_h": open_cases, "cases": cases}


def main():
    cells = [tuple(map(int, a.split(","))) for a in sys.argv[1:]]
    out = []
    for (n, k, d) in cells:
        t = time.time()
        r = hsplit(n, k, d)
        r["seconds"] = round(time.time() - t, 1)
        print(n, k, d, r["verdict"], "open_h=", r["open_h"],
              [(c.get("h", c.get("h_range")), c["status"]) for c in r["cases"]],
              f"{r['seconds']}s", flush=True)
        out.append(r)
    return out


if __name__ == "__main__":
    res = main()
    if os.environ.get("HSPLIT_OUT"):
        with open(os.environ["HSPLIT_OUT"], "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
