#!/usr/bin/env python3
"""Standalone exact verifier for READY-3 Task A (F4 Hermitian Farkas candidates).

R4-compliant: stdlib int/Fraction only, ZERO floats, ZERO bare asserts
(explicit require() raising RuntimeError), deterministic JSON output.
Reads: pinned_gf4_grassl.csv, f4_hermitian_candidates.json (both beside this script).

Verifies:
  A. pinned table SHA-256 + parse
  B. q=4 Krawtchouk matrices against the binomial definition
  C. the q in {2,3,4} classification (F4 Hermitian norm; q=5 obstruction)
  D. exhaustive F4 Hermitian coset parity splits for m = 1, 2, 3
     ((1,3), (6,10), (28,36)) and the zero-coset count arithmetic behind
     the licensed bounds B0/B1 = (3M/4-3, 3M/4) and (5M/8-1, 5M/8-4)
  E. every exclusion record: license conditions, B0/B1 formulas, exact integer
     Farkas certificates (rows + strict negative objective), ordinary-LP
     fractional witnesses (exact rational feasibility), ordinary certificates,
     class consistency, new-upper-bound arithmetic, consecutiveness, and the
     no-exclusion-at-or-below-lo sanity gate
  F. mutation suite: corrupted certificates/witnesses must all be rejected
"""

import csv
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE_SHA256 = "1e80bb6abe0b0eb11130a203efc6175f5c727403d577bd8a1e7d721362ad90ba"
Q = 4


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------- table
def load_table():
    path = os.path.join(HERE, "pinned_gf4_grassl.csv")
    with open(path, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    require(digest == TABLE_SHA256, f"pinned table sha256 mismatch: {digest}")
    D = {}
    with open(path) as f:
        for n, k, l, h in list(csv.reader(f))[1:]:
            D[(int(n), int(k))] = (int(l), int(h))
    return D


# ---------------------------------------------------------------- Krawtchouk
_KCACHE = {}


def kraw(n):
    if n in _KCACHE:
        return _KCACHE[n]
    rows = [[1] * (n + 1), [(Q - 1) * n - Q * i for i in range(n + 1)]]
    for j in range(1, n):
        rows.append([
            ((a - (Q - 2) * j) * b - (Q - 1) * (n - j + 1) * c) // (j + 1)
            for a, b, c in zip(rows[1], rows[-1], rows[-2])
        ])
    # full check against the binomial definition
    for j in range(n + 1):
        for x in range(n + 1):
            direct = sum((-1) ** i * (Q - 1) ** (j - i) * comb(x, i) * comb(n - x, j - i)
                         for i in range(0, j + 1))
            require(direct == rows[j][x], f"Krawtchouk mismatch n={n} j={j} x={x}")
    _KCACHE[n] = rows
    return rows


# ---------------------------------------------------------------- F4 arithmetic
def f4_add(x, y):
    return x ^ y


def f4_mul(x, y):
    res = 0
    for bit in (0, 1):
        if (y >> bit) & 1:
            res ^= (x << bit)
    if res & 4:
        res ^= 0b111
    return res


def f4_conj(x):
    return f4_mul(x, x)


def f4_trace(x):
    return f4_add(x, f4_conj(x))


def verify_classification():
    # x * conj(x) == 1 on F_4^\times (Hermitian norm), 0 at 0
    for x in (1, 2, 3):
        require(f4_mul(x, f4_conj(x)) == 1, f"F4 Hermitian norm failed at x={x}")
    require(f4_mul(0, f4_conj(0)) == 0, "F4 zero norm failed")
    # H(c) = sum c_i conj(c_i) == wt(c) mod 2 on F_4^n (sample exhaustive n<=3)
    import itertools
    for n in (1, 2, 3):
        for c in itertools.product((0, 1, 2, 3), repeat=n):
            h = 0
            for ch in c:
                h = f4_add(h, f4_mul(ch, f4_conj(ch)))
            wt = sum(1 for ch in c if ch != 0)
            require(h == (wt % 2), f"H != wt mod 2 at {c}")
    # q = 5 obstruction: squares mod 5 are {1,4}, not {1}
    sq5 = sorted({(x * x) % 5 for x in range(1, 5)})
    require(sq5 == [1, 4], "F5 obstruction check failed")
    return {"f4_norm_unit_on_f4_star": True, "H_eq_wt_mod_2_exhaustive_n_le_3": True,
            "q5_squares": sq5}


# ---------------------------------------------------------------- coset splits
def verify_coset_splits():
    import itertools
    f4 = (0, 1, 2, 3)
    # m = 1: H(c + t v) = h0 ^ [t!=0] ^ Tr(t*alpha); split must be perm of (1,3)
    for h0 in (0, 1):
        for alpha in f4:
            counts = [0, 0]
            for t in f4:
                val = h0 ^ (1 if t != 0 else 0) ^ f4_trace(f4_mul(t, alpha))
                counts[val] += 1
            require(sorted(counts) == [1, 3], f"m=1 split mismatch h0={h0} alpha={alpha}: {counts}")
    # m = 2: split must be perm of (6,10)
    pairs = list(itertools.product(f4, repeat=2))
    for h0 in (0, 1):
        for a1, a2 in pairs:
            counts = [0, 0]
            for t1, t2 in pairs:
                wt = (1 if t1 != 0 else 0) + (1 if t2 != 0 else 0)
                lin = f4_add(f4_mul(t1, a1), f4_mul(t2, a2))
                val = h0 ^ (wt & 1) ^ f4_trace(lin)
                counts[val] += 1
            require(sorted(counts) == [6, 10], f"m=2 split mismatch h0={h0} a=({a1},{a2}): {counts}")
    # m = 3: split must be perm of (28,36)  (2^(2m-1) +/- 2^(m-1) = 32 +/- 4)
    triples = list(itertools.product(f4, repeat=3))
    for h0 in (0, 1):
        for a in triples:
            counts = [0, 0]
            for t in triples:
                wt = sum(1 for ti in t if ti != 0)
                lin = 0
                for ti, ai in zip(t, a):
                    lin = f4_add(lin, f4_mul(ti, ai))
                val = h0 ^ (wt & 1) ^ f4_trace(lin)
                counts[val] += 1
            require(sorted(counts) == [28, 36], f"m=3 split mismatch h0={h0} a={a}: {counts}")
    # zero-coset arithmetic behind the licensed bounds
    # m=1 zero coset <v> = {0, v, w*v, w^2*v} with H(v)=1: parities (0,1,1,1)
    par = [0] + [f4_mul(f4_mul(t, f4_conj(t)), 1) for t in (1, 2, 3)]
    require(par == [0, 1, 1, 1], f"m=1 zero coset parities wrong: {par}")
    # m=2 zero coset U = {t1 v + t2 w}: H = [t1!=0]+[t2!=0] mod 2 -> 10 even (incl 0), 6 odd
    even = odd = 0
    for t1, t2 in pairs:
        h = ((1 if t1 != 0 else 0) + (1 if t2 != 0 else 0)) % 2
        if h == 0:
            even += 1
        else:
            odd += 1
    require((even, odd) == (10, 6), f"m=2 zero coset split wrong: {(even, odd)}")
    return {"m1_split": [1, 3], "m2_split": [6, 10], "m3_split": [28, 36],
            "m1_zero_coset_parities": par, "m2_zero_coset_even_odd": [even, odd]}


# ---------------------------------------------------------------- certificates
def parse_frac(s):
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s))


def verify_int_cert(ic, n, k, d, xs, B0, B1, K, M, label):
    """Verify an all-integer Farkas certificate against its definition."""
    Y = ic["Y"]
    Z = {int(j): v for j, v in ic["Z"].items()}
    P = ic["P"]
    Qq = ic["Q"]
    require(isinstance(Y, int) and isinstance(P, int) and isinstance(Qq, int), f"{label}: non-int")
    require(all(isinstance(v, int) for v in Z.values()), f"{label}: non-int Z")
    require(P >= 0 and Qq >= 0 and all(v >= 0 for v in Z.values()), f"{label}: negative multiplier")
    for x in xs:
        lhs = Y - sum(Z.get(j, 0) * K[j][x] for j in range(1, n + 1))
        if B0 is not None:
            lhs += P * (1 if x % 2 == 0 else 0) + Qq * (1 if x % 2 == 1 else 0)
        require(lhs >= 0, f"{label}: row violated at x={x}: {lhs}")
    obj = Y * (M - 1) + sum(Z.get(j, 0) * K[j][0] for j in range(1, n + 1))
    if B0 is not None:
        obj += P * B0 + Qq * B1
    require(obj < 0, f"{label}: objective not negative: {obj}")
    return -obj


def verify_witness(wit, n, k, d, xs, K, M, label):
    A = {int(x): parse_frac(v) for x, v in wit.items()}
    require(all(v >= 0 for v in A.values()), f"{label}: negative entry")
    require(set(A.keys()) <= set(xs), f"{label}: weight outside range")
    tot = sum(A.values())
    require(tot == M - 1, f"{label}: sum {tot} != M-1={M-1}")
    for j in range(1, n + 1):
        s = sum(A.get(x, Fraction(0)) * K[j][x] for x in xs)
        require(s >= -K[j][0], f"{label}: MacWilliams violated at j={j}")
    return A


def expected_bounds(mode, twoD, M, k):
    if twoD:
        require(k >= 2, "2D license requires k>=2")
        require(M % 16 == 0, "2D license requires 16 | M")
        return 5 * M // 8 - 1, 5 * M // 8 - 4
    require(M % 4 == 0, "1D bound requires 4 | M")
    return 3 * M // 4 - 3, 3 * M // 4


def verify_exclusion(ex, cell, D, mutations):
    n, k = cell["n"], cell["k"]
    d = ex["d"]
    M = Q ** k
    require(M == cell["M"], "M mismatch")
    K = kraw(n)
    twoD = ex["twoD_licensed"]
    B0, B1 = expected_bounds(ex["mode"], twoD, M, k)
    require(ex["B0"] == B0 and ex["B1"] == B1, f"B0/B1 mismatch at {(n,k,d)}: {ex['B0']},{ex['B1']} vs {B0},{B1}")
    # license conditions
    if twoD:
        require(d % 2 == 1, "2D license requires odd d")
        require((n + 1, k) in D, "2D license: extension cell missing from table")
        require(D[(n + 1, k)][1] <= d, f"2D license: table hi {D[(n+1,k)][1]} > d={d}")
        dep = ex.get("dependency")
        require(dep is not None and dep["cell"] == [n + 1, k] and dep["table_upper_bound"] == D[(n + 1, k)][1],
                "2D dependency record mismatch")
    else:
        require(ex["mode"].startswith("1D-hermitian"), f"unknown mode {ex['mode']}")
        if "2k>n" in ex["mode"]:
            require(2 * k > n, "mode claims 2k>n but 2k<=n")
    xsA = list(range(d, n + 1))
    # certificate A
    cA = ex["certA"]
    require(cA is not None, "missing certA")
    require(cA["B0"] == B0 and cA["B1"] == B1, "certA B mismatch")
    marginA = verify_int_cert(cA["int"], n, k, d, xsA, B0, B1, K, M, f"certA{(n,k,d)}")
    require(Fraction(cA["margin"]) == Fraction(marginA, cA["int"]["scale"]), "certA margin mismatch")
    # certificate B (case-split mode only)
    if not twoD and "2k>n" not in ex["mode"]:
        cB = ex["certB"]
        require(cB is not None, "missing certB in case-split mode")
        xsB = [x for x in xsA if x % 2 == 0]
        verify_int_cert(cB["int"], n, k, d, xsB, None, None, K, M, f"certB{(n,k,d)}")
    else:
        require(ex["certB"] is None, "unexpected certB")
    # ordinary LP classification
    if ex["class"] == "STRICT_HERMITIAN_WIN":
        require(ex["ordinary"] == "feasible", "class/ordinary mismatch")
        wit = ex.get("ordinary_witness")
        require(wit is not None, "missing ordinary witness")
        verify_witness(wit, n, k, d, xsA, K, M, f"witness{(n,k,d)}")
        require(ex.get("ordinary_cert") is None, "unexpected ordinary cert")
    elif ex["class"] == "DELSARTE_ALREADY_CLOSES":
        require(ex["ordinary"] == "infeasible", "class/ordinary mismatch")
        cO = ex.get("ordinary_cert")
        require(cO is not None, "missing ordinary cert")
        verify_int_cert(cO["int"], n, k, d, xsA, None, None, K, M, f"ordinaryCert{(n,k,d)}")
        require(ex.get("ordinary_witness") is None, "unexpected witness")
    else:
        raise RuntimeError(f"unknown class {ex['class']}")
    # mutation suite on this exclusion
    run_mutations(ex, cell, D, K, M, xsA, B0, B1, mutations)
    return marginA


def run_mutations(ex, cell, D, K, M, xsA, B0, B1, mutations):
    n, k, d = cell["n"], cell["k"], ex["d"]
    cA = ex["certA"]["int"]

    def expect_reject(fn, label):
        try:
            fn()
        except RuntimeError:
            mutations.append(label)
            return
        raise RuntimeError(f"MUTATION ACCEPTED: {label}")

    def cert_with(**kw):
        ic = dict(cA)
        ic.update(kw)
        return lambda: verify_int_cert(ic, n, k, d, xsA, B0, B1, K, M, "mut")

    # min row slack of the true certificate (rows: Y - sum Z K + P/Q terms >= 0)
    Z = {int(j): v for j, v in cA["Z"].items()}
    min_slack = None
    for x in xsA:
        lhs = cA["Y"] - sum(Z.get(j, 0) * K[j][x] for j in range(1, n + 1))
        if B0 is not None:
            lhs += cA["P"] * (1 if x % 2 == 0 else 0) + cA["Q"] * (1 if x % 2 == 1 else 0)
        if min_slack is None or lhs < min_slack:
            min_slack = lhs
    obj = cA["Y"] * (M - 1) + sum(Z.get(j, 0) * K[j][0] for j in range(1, n + 1))
    if B0 is not None:
        obj += cA["P"] * B0 + cA["Q"] * B1

    # guaranteed-breaking certificate mutations
    zneg = {j: -v for j, v in cA["Z"].items()}
    expect_reject(cert_with(Z=zneg), "certA Z negated (negative multiplier)")
    expect_reject(cert_with(P=-1), "certA P negative")
    expect_reject(cert_with(Q=-1), "certA Q negative")
    expect_reject(cert_with(Y=cA["Y"] - (min_slack + 1)), "certA Y below min row slack")
    # flip objective sign: increase Y by enough to make obj >= 0 (rows stay valid)
    delta = (-obj) // (M - 1) + 1 if M > 1 else 1
    expect_reject(cert_with(Y=cA["Y"] + delta), "certA Y raised to flip objective sign")
    # flip objective sign via P (guard B0 > 0)
    if B0 is not None and B0 > 0:
        dP = (-obj) // B0 + 1
        expect_reject(cert_with(P=cA["P"] + dP), "certA P raised to flip objective sign")

    if ex["class"] == "STRICT_HERMITIAN_WIN":
        wit = ex["ordinary_witness"]
        nonzero = [x for x in wit if parse_frac(wit[x]) != 0]
        require(nonzero, "witness has no nonzero entry")
        x0 = sorted(int(x) for x in nonzero)[0]

        def wit_with(**kw):
            w2 = dict(wit)
            w2.update(kw)
            return lambda: verify_witness(w2, n, k, d, xsA, K, M, "mutw")

        expect_reject(wit_with(**{str(x0): "-1"}), "witness negative entry")
        expect_reject(wit_with(**{str(x0): "0"}), "witness sum broken (entry zeroed)")
        expect_reject(wit_with(**{str(d - 1): "1"}), "witness weight below d")
        expect_reject(lambda: verify_witness(wit, n, k + 1, d, xsA, K, M * 4, "mutw"),
                      "witness wrong k")


# ---------------------------------------------------------------- main
def main():
    D = load_table()
    with open(os.path.join(HERE, "f4_hermitian_candidates.json")) as f:
        cand = json.load(f)
    require(cand["table"]["csv_sha256"] == TABLE_SHA256, "candidates table sha mismatch")

    report = {"check": "verify_f4_hermitian_exact", "status": "PASS"}
    report["classification"] = verify_classification()
    report["coset_splits"] = verify_coset_splits()

    cells = cand["cells"]
    mutations = []
    n_excl = 0
    n_wins = 0
    n_dels = 0
    margins = []
    for cell in cells:
        n, k = cell["n"], cell["k"]
        lo, hi = cell["table_lo"], cell["table_hi"]
        require((n, k) in D and D[(n, k)] == (lo, hi), f"table mismatch at {(n,k)}")
        require(lo < hi, "cell not open")
        excl = cell["exclusions"]
        require(len(excl) == cell["num_exclusions"], "exclusion count mismatch")
        # consecutiveness from hi downward
        ds = [e["d"] for e in excl]
        require(ds == list(range(hi, hi - len(ds), -1)), f"non-consecutive exclusions at {(n,k)}: {ds}")
        require(all(d > lo for d in ds), f"exclusion at or below lo at {(n,k)}")
        new_hi = (min(ds) - 1) if ds else hi
        require(new_hi == cell["new_upper_bound"], f"new_hi mismatch at {(n,k)}")
        require(cell["new_upper_bound"] < hi, "cell not improved")
        nw = sum(1 for e in excl if e["class"] == "STRICT_HERMITIAN_WIN")
        nd = sum(1 for e in excl if e["class"] == "DELSARTE_ALREADY_CLOSES")
        require(nw == cell["num_strict_hermitian_wins"] and nd == cell["num_delsarte_closures"],
                "class counts mismatch")
        for e in excl:
            m = verify_exclusion(e, cell, D, mutations)
            margins.append(m)
            n_excl += 1
            if e["class"] == "STRICT_HERMITIAN_WIN":
                n_wins += 1
            else:
                n_dels += 1
    # shortlist ranking consistency
    sl = cand["cells"][: cand["shortlist_size"]]
    require(all("rank" in c for c in sl), "shortlist ranks missing")
    require([c["rank"] for c in sl] == list(range(1, len(sl) + 1)), "rank sequence broken")
    keys = [(-c["num_strict_hermitian_wins"], -Fraction(c["total_margin"]), c["n"], c["k"]) for c in cells]
    require(keys == sorted(keys), "cells not sorted by ranking key")

    report["summary"] = {
        "cells_verified": len(cells),
        "exclusions_verified": n_excl,
        "strict_hermitian_wins": n_wins,
        "delsarte_closures": n_dels,
        "mutation_rejections": len(mutations),
        "min_margin": str(min(margins)) if margins else None,
        "max_margin": str(max(margins)) if margins else None,
    }
    require(n_excl == cand["counts"]["exclusions_total"], "exclusion total mismatch")
    require(n_wins == cand["counts"]["strict_hermitian_wins"], "win total mismatch")
    require(n_dels == cand["counts"]["delsarte_closures"], "delsarte total mismatch")
    require(len(mutations) >= 6 * max(1, n_excl), "too few mutation rejections")
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
