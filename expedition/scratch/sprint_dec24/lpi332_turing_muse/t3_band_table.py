#!/usr/bin/env python3
"""LPI-332 T3 $0 probe: exact-rational Turing (1952) band-alias kill table.

Stage-A operator (Turing 1952, graph form, cf. PORTALS_2_3_5 Stage B Portal 2):
  M = I_n (x) J - L (x) D,  mode k unstable iff
  delta(mu_k) = d_u d_v mu_k^2 - (d_v j_11 + d_u j_22) mu_k + det J < 0.
  With rational band endpoints (a, b) = roots of delta, instability iff
  spec(L) intersects (a, b) -- decided EXACTLY by a Sturm count of
  charpoly(L) on (a, b), pure Fraction arithmetic, no floats.

Outputs:
  - ring C_n / path P_n / complete K_n unstable-mode counts for a grid of
    rational bands (a, b) x tile counts n (hardware-relevant: 24, 35, 40, 140
    tiles of 64 channels for Qwen2.5-1.5B d=1536 / FFN 8960 / Qwen3-4B d=2560);
  - selected spatial periods (ring: n/gcd(m,n); path: ~2n/k) per hit;
  - O2.1 null arm (equal D = dI): coefficient certificate delta > 0 for all
    mu >= 0, every graph, every n;
  - O2.3 complete-graph all-or-none row (exact formula).

Period identification uses float64 cos and is cross-checked against the exact
Sturm count; any mismatch is flagged (boundary cases are measure-zero and
p(a), p(b) != 0 is verified exactly).
"""
import json, math, hashlib, os
from fractions import Fraction as F

# ---------- exact integer polynomials (lists of Fractions, low->high) ----------
def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    r[i + j] += a * b
    return r

def psub(p, q):
    n = max(len(p), len(q))
    r = [F(0)] * n
    for i in range(n):
        r[i] = (p[i] if i < len(p) else F(0)) - (q[i] if i < len(q) else F(0))
    return r

def pdivmod(p, q):
    """exact polynomial division over Q; returns (quot, rem)."""
    p = p[:]
    dq = len(q) - 1
    quot = [F(0)] * max(1, (len(p) - dq))
    while len(p) >= len(q) and any(p):
        # strip leading zeros
        while p and p[-1] == 0:
            p.pop()
        if len(p) < len(q):
            break
        c = p[-1] / q[-1]
        s = len(p) - len(q)
        quot[s] = c
        for i in range(len(q)):
            p[s + i] -= c * q[i]
        while p and p[-1] == 0:
            p.pop()
    while p and p[-1] == 0:
        p.pop()
    return quot, (p if p else [F(0)])

def pderiv(p):
    return [F(i) * p[i] for i in range(1, len(p))] or [F(0)]

def peval(p, x):
    r = F(0)
    for c in reversed(p):
        r = r * x + c
    return r

def sturm_seq(p):
    seq = [p, pderiv(p)]
    while True:
        _, r = pdivmod(seq[-2], seq[-1])
        r = [-c for c in r]
        # strip leading zeros
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(r)
        if len(r) == 1:
            break
    return seq

def sign_changes(seq, x):
    vals = [peval(p, x) for p in seq]
    vals = [v for v in vals if v != 0]
    sc = 0
    for i in range(len(vals) - 1):
        if (vals[i] < 0) != (vals[i + 1] < 0):
            sc += 1
    return sc

def count_roots_open(seq, p, a, b):
    """exact # distinct real roots of p in open interval (a,b); requires
    p(a) != 0 and p(b) != 0 (verified by caller)."""
    return sign_changes(seq, a) - sign_changes(seq, b)

# ---------- charpoly of graph Laplacians (exact integer coefficients) ----------
def cheb_merged(n):
    """T-_n(y) = 2 T_n(y/2): monic integer polynomial, recurrence
    T-_0 = 2, T-_1 = y, T-_k = y T-_{k-1} - T-_{k-2}."""
    if n == 0:
        return [F(2)]
    if n == 1:
        return [F(0), F(1)]
    t0, t1 = [F(2)], [F(0), F(1)]
    for _ in range(2, n + 1):
        t0, t1 = t1, psub(pmul([F(0), F(1)], t1), t0)
    return t1

def charpoly_ring(n):
    """det(xI - L(C_n)) = (-1)^n (T-_n(2-x) - 2)."""
    t = cheb_merged(n)                      # in y
    # substitute y = 2 - x:  p(x) = (-1)^n (t(2-x) - 2)
    # build t(2-x) by composing with (2 - x)
    base = [F(2), F(-1)]                    # 2 - x
    acc = [F(0)]
    for i, c in enumerate(t):
        if c:
            term = [c]
            for _ in range(i):
                term = pmul(term, base)
            acc = psub(acc, [-c for c in term]) if False else [a + b for a, b in zip(
                acc + [F(0)] * (len(term) - len(acc)),
                term + [F(0)] * (len(acc) - len(term)))]
    # acc = t(2-x); subtract 2; multiply by (-1)^n
    acc[0] -= F(2)
    if n % 2 == 1:
        acc = [-c for c in acc]
    return acc

def charpoly_path(n):
    """tridiagonal det recurrence; diag = [1,2,...,2,1], off-diag -1."""
    if n == 1:
        return [F(-1), F(1)]                # x - 1
    d = [F(1)] + [F(2)] * (n - 2) + [F(1)]
    D0 = [F(1)]
    D1 = [F(-d[0]), F(1)]                   # x - d_0
    for k in range(2, n + 1):
        # D_k = (x - d_{k-1}) D_{k-1} - D_{k-2}
        t = pmul([F(-d[k - 1]), F(1)], D1)
        D0, D1 = D1, psub(t, D0)
    return D1

# ---------- float mode spectra for period identification ----------
def ring_modes(n):
    return [(m, 2 - 2 * math.cos(2 * math.pi * m / n)) for m in range(n)]

def path_modes(n):
    return [(k, 2 - 2 * math.cos(math.pi * k / n)) for k in range(n)]

def main():
    ns = list(range(8, 65)) + [96, 128, 140, 192, 256]
    bands = []
    for a in [F(1, 2), F(1), F(3, 2), F(2), F(5, 2), F(3), F(7, 2), F(4), F(9, 2), F(5), F(6)]:
        for w in [F(1, 2), F(1), F(2)]:
            b = a + w
            if b <= F(8):
                bands.append((a, b))
    hardware_ns = [24, 35, 40, 140]

    out = {"bands": [[str(a), str(b)] for a, b in bands], "ns": ns,
           "ring": {}, "path": {}, "complete": {}, "o2_1_null_arm": {},
           "flags": []}

    for gname, cpoly_fn, modes_fn in [("ring", charpoly_ring, ring_modes),
                                      ("path", charpoly_path, path_modes)]:
        for n in ns:
            p = cpoly_fn(n)
            seq = sturm_seq(p)
            row = {}
            modes = modes_fn(n)
            for (a, b) in bands:
                pa, pb = peval(p, a), peval(p, b)
                if pa == 0 or pb == 0:
                    out["flags"].append(f"{gname} n={n} band=({a},{b}): endpoint is a root")
                    continue
                cnt = count_roots_open(seq, p, a, b)
                af, bf = float(a), float(b)
                hits = [(i, mu) for (i, mu) in modes if af < mu < bf]
                # Sturm counts DISTINCT roots; ring modes m and n-m are degenerate.
                distinct = sorted(set(round(mu, 12) for (_, mu) in hits))
                if len(distinct) != cnt:
                    out["flags"].append(
                        f"{gname} n={n} band=({a},{b}): sturm={cnt} "
                        f"float_distinct={len(distinct)} MISMATCH")
                boundary = [(i, mu) for (i, mu) in modes
                            if abs(mu - af) < 1e-12 or abs(mu - bf) < 1e-12]
                if gname == "ring":
                    periods = sorted(set(n // math.gcd(i, n) for (i, _) in hits if i > 0))
                else:
                    periods = sorted(set(round(2 * n / i, 3) for (i, _) in hits if i > 0))
                row[f"{a},{b}"] = {"count": cnt, "periods": periods,
                               "boundary_modes": len(boundary)}
            out[gname][n] = row
        print(f"[done] {gname} table t-cumulative", flush=True)

    # complete graph K_n: spec(L) = {0, n (mult n-1)} -- exact formula.
    # Grid bands plus a per-n band straddling mu = n (the all-or-none test).
    for n in ns:
        row = {}
        n_bands = bands + [(F(n - 1), F(n + 1)), (F(n) - F(1, 2), F(n) + F(1, 2))]
        for (a, b) in n_bands:
            af, bf = float(a), float(b)
            cnt = (n - 1) if (af < n < bf) else 0
            row[f"{a},{b}"] = {"count": cnt,
                               "periods": ["ALL-OR-NONE"] if cnt else []}
        out["complete"][n] = row

    # O2.1 null arm: equal D = dI => delta(mu) = d^2 mu^2 - d trJ mu + detJ
    # with trJ < 0, detJ > 0 => all coefficients > 0 => delta > 0 for mu >= 0.
    # certificate: check coefficient signs for a grid of admissible J.
    certs = 0
    for j11 in [F(1), F(2), F(7)]:
        for j22 in [F(-3), F(-10), F(-1)]:
            if j11 + j22 >= 0:
                continue
            for j12, j21 in [(F(15), F(-21, 2)), (F(1), F(-1)), (F(4), F(-2))]:
                detJ = j11 * j22 - j12 * j21
                if detJ <= 0:
                    continue
                for dv in [F(1), F(10)]:
                    du = dv  # equal D
                    # delta(mu) = du*dv*mu^2 - (dv*j11 + du*j22)*mu + detJ
                    c2 = du * dv
                    c1 = -(dv * j11 + du * j22)
                    c0 = detJ
                    ok = (c2 > 0) and (c1 > 0) and (c0 > 0)
                    # c1 > 0 iff dv*j11 + du*j22 < 0 iff j11 + j22 < 0 (du=dv)
                    assert ok == (j11 + j22 < 0)
                    certs += 1
    out["o2_1_null_arm"] = {"certificates_checked": certs,
                            "result": "delta(mu) > 0 for all mu >= 0 on EVERY graph "
                                      "when D = dI and tr J < 0, det J > 0 "
                                      "(all three coefficients positive)"}

    # hardware-relevant summary
    summary = {}
    for n in hardware_ns:
        summary[n] = {}
        for g in ["ring", "path", "complete"]:
            row = out[g][n]
            hit_bands = {b: v for b, v in row.items() if v["count"] > 0}
            periods = sorted(set(p for v in hit_bands.values() for p in v["periods"]))
            summary[n][g] = {"n_bands_hit": len(hit_bands),
                             "total_bands": len(bands),
                             "selectable_periods": periods[:12]}
    out["hardware_summary"] = summary

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "t3_band_table.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    sha = hashlib.sha256(open(path, "rb").read()).hexdigest()
    self_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
    print(json.dumps(summary, indent=1))
    print("flags:", out["flags"][:20])
    print(f"[receipt] table_sha256={sha}")
    print(f"[receipt] script_sha256={self_sha}")

main()
