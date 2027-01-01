#!/usr/bin/env python3
"""World 3 — exact transfer / convolution / tropical operators.

Three probes:
  T1. Signed doubling operator K(s) on Z^n, n odd:
        (Kv)_i = v_i - s_i v_{2i}
      s_i in {+1,-1}. Smith normal form vs sign pattern.
  T2. Sparse signed convolution circulant C[a,b,c] with first row
        e_0*a + e_r*b + e_s*c, SNF and det over Z.
  T3. Tropical-minus return on a finite window of integer profiles:
        (Tu)_i = max(u_{i-1}, u_{i+1}) - min(u_{2i}, u_i)
      Track exact eventual period of the shape u - min(u), and the
      oscillation max-min, from all seeds in {0,1,...,M-1}^n.
"""

from __future__ import annotations

import json
import math
from collections import Counter, defaultdict


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def smith_normal_form(M: list[list[int]]) -> list[int]:
    A = [row[:] for row in M]
    m = len(A)
    n = len(A[0]) if m else 0
    facts: list[int] = []
    k = 0
    rlim = min(m, n)
    while k < rlim:
        piv = None
        best = None
        for i in range(k, m):
            for j in range(k, n):
                if A[i][j] != 0 and (best is None or abs(A[i][j]) < best):
                    best = abs(A[i][j])
                    piv = (i, j)
        if piv is None:
            break
        i0, j0 = piv
        if i0 != k:
            A[k], A[i0] = A[i0], A[k]
        if j0 != k:
            for row in A:
                row[k], row[j0] = row[j0], row[k]
        guard = 0
        while guard < 80:
            guard += 1
            if A[k][k] < 0:
                for j in range(n):
                    A[k][j] = -A[k][j]
            pivv = A[k][k]
            if pivv == 0:
                break
            progressed = False
            for i in range(k + 1, m):
                if A[i][k] % pivv != 0:
                    g, s, t = egcd(pivv, A[i][k])
                    rk = A[k][:]
                    ri = A[i][:]
                    b2 = A[i][k] // g
                    a2 = pivv // g
                    A[k] = [s * rk[j] + t * ri[j] for j in range(n)]
                    A[i] = [-b2 * rk[j] + a2 * ri[j] for j in range(n)]
                    if A[k][k] < 0:
                        for j in range(n):
                            A[k][j] = -A[k][j]
                    pivv = A[k][k]
                    progressed = True
                q = A[i][k] // pivv if pivv else 0
                if q:
                    for j in range(n):
                        A[i][j] -= q * A[k][j]
                    progressed = True
            pivv = A[k][k]
            for j in range(k + 1, n):
                if pivv and A[k][j] % pivv != 0:
                    g, s, t = egcd(pivv, A[k][j])
                    ck = [A[r][k] for r in range(m)]
                    cj = [A[r][j] for r in range(m)]
                    b2 = A[k][j] // g
                    a2 = pivv // g
                    for r in range(m):
                        A[r][k] = s * ck[r] + t * cj[r]
                        A[r][j] = -b2 * ck[r] + a2 * cj[r]
                    if A[k][k] < 0:
                        for j2 in range(n):
                            A[k][j2] = -A[k][j2]
                    pivv = A[k][k]
                    progressed = True
                if pivv:
                    q = A[k][j] // pivv
                    if q:
                        for r in range(m):
                            A[r][j] -= q * A[r][k]
                        progressed = True
            pivv = abs(A[k][k])
            bad = False
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if pivv and A[i][j] % pivv != 0:
                        for j2 in range(n):
                            A[k][j2] += A[i][j2]
                        bad = True
                        break
                if bad:
                    break
            if not bad:
                break
            if not progressed and bad:
                break
        facts.append(abs(A[k][k]))
        k += 1
    facts = [d for d in facts if d != 0]
    changed = True
    while changed:
        changed = False
        for i in range(len(facts) - 1):
            if facts[i] and facts[i + 1] % facts[i] != 0:
                g = math.gcd(facts[i], facts[i + 1])
                facts[i + 1] = facts[i] // g * facts[i + 1]
                facts[i] = g
                changed = True
    return facts


def doubling_cycles(n: int) -> list[list[int]]:
    seen = [False] * n
    cycles = []
    for i in range(n):
        if seen[i]:
            continue
        cyc = []
        j = i
        while not seen[j]:
            seen[j] = True
            cyc.append(j)
            j = (2 * j) % n
        cycles.append(cyc)
    return cycles


def mat_signed_doubling(n: int, signs: list[int]) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = 1
        M[i][(2 * i) % n] -= signs[i]
    return M


def sign_patterns_by_cycle(n: int, max_patterns: int = 256) -> list[list[int]]:
    """Enumerate sign patterns constant-on-description: all 2^n if small,
    else one representative per tuple of per-cycle products (and a few extras)."""
    cycles = doubling_cycles(n)
    if n <= 8:
        pats = []
        for mask in range(1 << n):
            pats.append([1 if (mask >> i) & 1 else -1 for i in range(n)])
        return pats
    # per cycle, choose the product ±1 and also a single flipped position vs all +
    # Full product-type sweep: for each cycle assign a sign to each vertex but
    # if a cycle is longer than 6, only vary the product by flipping the first vertex.
    pats = []
    # all-plus and single-site flips
    base = [1] * n
    pats.append(base[:])
    for i in range(n):
        s = base[:]
        s[i] = -1
        pats.append(s)
    # independent products: flip first vertex of a subset of cycles
    cyc = cycles
    C = len(cyc)
    if C <= 12:
        for mask in range(1 << C):
            s = [1] * n
            for ci, c in enumerate(cyc):
                if (mask >> ci) & 1:
                    s[c[0]] = -1
            pats.append(s)
    # two flips inside the longest cycle (same product +1) to test torsion dependence on placement
    longest = max(cycles, key=len)
    if len(longest) >= 2:
        for a in range(len(longest)):
            for b in range(a + 1, len(longest)):
                s = [1] * n
                s[longest[a]] = -1
                s[longest[b]] = -1
                pats.append(s)
                if len(pats) > max_patterns:
                    return pats
    return pats


def cycle_products(n: int, signs: list[int]) -> list[int]:
    out = []
    for c in doubling_cycles(n):
        p = 1
        for v in c:
            p *= signs[v]
        out.append(p)
    return out


def probe_signed_doubling(ns: list[int]) -> dict:
    result = {}
    for n in ns:
        rows = []
        seen_sig = set()
        for signs in sign_patterns_by_cycle(n):
            pros = tuple(cycle_products(n, signs))
            neg_cycles = sum(1 for p in pros if p == -1)
            pos_cycles = sum(1 for p in pros if p == 1)
            sig = (pros, tuple(signs))
            # collapse storage key by product multiset + snf
            facts = smith_normal_form(mat_signed_doubling(n, signs))
            key = (neg_cycles, pos_cycles, tuple(facts))
            if key in seen_sig and n > 9:
                continue
            seen_sig.add(key)
            rows.append({
                "neg_cycles": neg_cycles,
                "pos_cycles": pos_cycles,
                "products": list(pros),
                "snf": facts,
                "torsion": [d for d in facts if d > 1],
                "nullity": n - len(facts),
                "det_abs": math.prod(facts) if len(facts) == n else 0,
            })
        # aggregate: does SNF depend only on neg_cycles?
        by_neg = defaultdict(set)
        for row in rows:
            by_neg[row["neg_cycles"]].add((tuple(row["snf"]), row["nullity"], tuple(row["products"])))
        result[n] = {
            "n_samples": len(rows),
            "unique_by_neg": {str(k): len(v) for k, v in by_neg.items()},
            "examples": rows[:40],
            "all_snf_set": sorted({tuple(r["snf"]) for r in rows}, key=lambda t: (len(t), t)),
        }
        print(f"T1 n={n} samples={len(rows)} snf_set={result[n]['all_snf_set']}", flush=True)
    return result


def circulant(n: int, coeffs: dict[int, int]) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for shift, val in coeffs.items():
            M[i][(i + shift) % n] += val
    return M


def probe_circulant(ns: list[int]) -> dict:
    """C = I + X^r - X^s for several r,s. Record SNF torsion."""
    result = {}
    for n in ns:
        recs = []
        for r in range(0, n):
            for s in range(r + 1, n):
                M = circulant(n, {0: 1, r: 1, s: -1})
                facts = smith_normal_form(M)
                recs.append({
                    "r": r,
                    "s": s,
                    "g_r": math.gcd(r, n),
                    "g_s": math.gcd(s, n),
                    "g_rs": math.gcd(r - s, n),
                    "snf": facts,
                    "torsion": [d for d in facts if d > 1],
                    "nullity": n - len(facts),
                    "det_abs": math.prod(facts) if len(facts) == n else 0,
                })
        # look for correlation of det with gcd
        by_g = defaultdict(list)
        for rec in recs:
            by_g[rec["g_rs"]].append(rec["det_abs"])
        summary = {str(g): sorted(set(v)) for g, v in by_g.items()}
        result[n] = {"by_gcd_r_minus_s_det_set": summary, "n_pairs": len(recs)}
        print(f"T2 n={n} det_by_gcd(r-s)={summary}", flush=True)
    return result


def shape(u: list[int]) -> tuple[int, ...]:
    m = min(u)
    return tuple(x - m for x in u)


def step_trop(u: list[int]) -> list[int]:
    n = len(u)
    v = []
    for i in range(n):
        v.append(max(u[(i - 1) % n], u[(i + 1) % n]) - min(u[(2 * i) % n], u[i]))
    return v


def step_trop_plain(u: list[int]) -> list[int]:
    """(Tu)_i = max(u_{i-1}, u_{i+1}) - u_i   pure discrete curvature / discrete laplacian tropical."""
    n = len(u)
    return [max(u[(i - 1) % n], u[(i + 1) % n]) - u[i] for i in range(n)]


def step_trop_scale(u: list[int]) -> list[int]:
    """(Tu)_i = max(u_{2i}, u_{i+1}) + min(-u_{i-1}, -u_i) = max(u_{2i}, u_{i+1}) - max(u_{i-1}, u_i)."""
    n = len(u)
    return [
        max(u[(2 * i) % n], u[(i + 1) % n]) - max(u[(i - 1) % n], u[i])
        for i in range(n)
    ]


def orbit_shape_period(step, seed: list[int], cap: int = 64) -> dict:
    """Period of the nonnegative shape. Also record oscillation sequence extremes."""
    seen = {}
    u = seed[:]
    osc_hist = []
    for t in range(cap):
        sh = shape(u)
        osc = max(u) - min(u)
        osc_hist.append(osc)
        key = sh
        if key in seen:
            return {
                "period": t - seen[key],
                "transient": seen[key],
                "max_osc": max(osc_hist),
                "final_osc": osc_hist[-1],
                "terminal_shape": list(sh),
            }
        seen[key] = t
        u = step(u)
        # safety: oscillation blow guard
        if max(u) - min(u) > 50:
            return {
                "period": None,
                "transient": None,
                "max_osc": max(u) - min(u),
                "final_osc": max(u) - min(u),
                "terminal_shape": None,
                "blew": True,
            }
    return {
        "period": None,
        "transient": None,
        "max_osc": max(osc_hist) if osc_hist else 0,
        "final_osc": osc_hist[-1] if osc_hist else 0,
        "terminal_shape": None,
        "unresolved": True,
    }


def probe_tropical(ns: list[int], M: int) -> dict:
    result = {}
    for n in ns:
        if M ** n > 20000:
            continue
        for label, step in (
            ("trop_mix", step_trop),
            ("trop_plain", step_trop_plain),
            ("trop_scale", step_trop_scale),
        ):
            hist = Counter()
            blew = 0
            unresolved = 0
            max_osc_seen = 0
            periods = set()
            total = M ** n
            for k in range(total):
                u = []
                x = k
                for _ in range(n):
                    u.append(x % M)
                    x //= M
                info = orbit_shape_period(step, u)
                if info.get("blew"):
                    blew += 1
                elif info.get("unresolved") or info["period"] is None:
                    unresolved += 1
                else:
                    hist[info["period"]] += 1
                    periods.add(info["period"])
                if info["max_osc"] > max_osc_seen:
                    max_osc_seen = info["max_osc"]
            key = f"{label}|n={n}|M={M}"
            result[key] = {
                "states": total,
                "period_hist": dict(sorted(hist.items())),
                "blew": blew,
                "unresolved": unresolved,
                "max_osc": max_osc_seen,
            }
            print(
                f"T3 {key} hist={dict(sorted(hist.items()))} blew={blew} unres={unresolved} maxosc={max_osc_seen}",
                flush=True,
            )
    return result


def main() -> None:
    # self test snf
    assert smith_normal_form([[2, 1], [0, 2]]) == [1, 4], smith_normal_form([[2, 1], [0, 2]])
    assert smith_normal_form([[2, 0], [0, 4]]) == [2, 4]

    # TRAINING domain: odd n <= 15 for signed doubling, circulant n<=12, tropical small
    t1 = probe_signed_doubling([1, 3, 5, 7, 9, 11, 15])
    t2 = probe_circulant([3, 4, 5, 6, 7, 8, 9, 10, 12])
    t3 = probe_tropical([3, 4, 5, 6], 3)
    # also M=2 slightly larger n
    t3b = probe_tropical([3, 5, 7], 2)

    report = {"signed_doubling": t1, "circulant": t2, "tropical": {**t3, **t3b}}
    # json-friendly keys
    def conv(obj):
        if isinstance(obj, dict):
            return {str(k): conv(v) for k, v in obj.items()}
        if isinstance(obj, list):
            return [conv(x) for x in obj]
        if isinstance(obj, tuple):
            return list(obj)
        return obj

    with open("lab_world3_report.json", "w") as f:
        json.dump(conv(report), f, indent=2)
    print("Wrote lab_world3_report.json")


if __name__ == "__main__":
    main()
