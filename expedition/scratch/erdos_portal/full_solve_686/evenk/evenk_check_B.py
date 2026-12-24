#!/usr/bin/env python3
"""Independent checker B for the even-k certificates (no code shared with evenk_cert.py / run_searches_A.py).
1. Rebuilds H(X)=prod_{j odd<k}(X^2-j^2) and G by undetermined coefficients (top h coefficients of
   G^2-H vanish), R=G^2-H, and D = lcm of denominators of G(1),G(3),...,G(2h+1).
2. Compares with the G, R, D recorded by implementation A.
3. Re-verifies every certificate polynomial at A's recorded points by Horner (synthetic-division)
   Taylor shifts, and the beta conditions, then recomputes Y0 and n_high.
4. Runs msearch_B over [0,n_high]; every candidate is rechecked with exact big integers."""
import sys, json, subprocess
from fractions import Fraction as Q

def mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i in range(len(p)):
        for j in range(len(q)):
            out[i + j] += p[i] * q[j]
    return out

def add(p, q, c=1):
    L = max(len(p), len(q))
    p = p + [Q(0)] * (L - len(p)); q = q + [Q(0)] * (L - len(q))
    out = [p[i] + c * q[i] for i in range(L)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out

def val(p, x):
    return sum(c * Q(x) ** i for i, c in enumerate(p))

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a

def shifted_coeffs(p, s):
    # repeated synthetic division by (x - s): remainders are the Taylor coefficients at s
    c = list(reversed(p))  # highest first
    res = []
    while c:
        acc, nxt = Q(0), []
        for a in c:
            acc = acc * s + a
            nxt.append(acc)
        res.append(nxt[-1])
        c = nxt[:-1]
    return res

def certified(p, s):
    co = shifted_coeffs(p, s)
    return co[0] > 0 and min(co) >= 0

def build(k):
    h = k // 2
    Hp = [Q(1)]
    for j in range(1, k, 2):
        Hp = mul(Hp, [Q(-j * j), Q(0), Q(1)])
    g = [Q(0)] * (h + 1); g[h] = Q(1)
    for d in range(2 * h - 1, h - 1, -1):
        # coefficient of X^d in G^2 must equal that of H; unknown g[d-h] appears as 2*g[h]*g[d-h]
        i = d - h
        s = sum(g[a] * g[d - a] for a in range(0, h + 1) if 0 <= d - a <= h and a != h and d - a != h)
        g[i] = (Hp[d] - s) / 2
    Rp = add(mul(g, g), Hp, -1)
    D = 1
    for w in range(h + 1):
        den = val(g, 2 * w + 1).denominator
        D = D * den // gcd(D, den)
    return h, Hp, g, Rp, D

def iroot_floor(x, k):
    lo, hi = 0, 1
    while hi ** k <= x:
        hi *= 2
    while hi - lo > 1:
        md = (lo + hi) // 2
        if md ** k <= x:
            lo = md
        else:
            hi = md
    return lo

def blk(a, k):
    r = 1
    for i in range(1, k + 1):
        r *= a + i
    return r

def main():
    A = json.load(open(sys.argv[1])); BIN = sys.argv[2]; outpath = sys.argv[3]
    report = []
    for rec in A:
        k, t = rec["k"], rec["t"]; N = t * t
        h, Hp, g, Rp, D = build(k)
        e = len(Rp) - 1
        sig = 1 if Rp[-1] > 0 else -1
        ok = (D == rec["D"]) and Rp != [Q(0)]
        beta = Q(rec["beta"])
        ok = ok and beta ** (2 * h) > t * t and (e == 0 or beta ** e < t * t)
        polys = {"A1": [D * c for c in g]}
        if e > 0:
            polys["A2"] = [sig * c for c in Rp]
        if sig < 0:
            polys["A3"] = add(Hp, [100 * c for c in Rp])
        polys["A4"] = add([199 ** 2 * c for c in Hp], [(100 * t * D) ** 2 * c for c in mul(Rp, Rp)], -1)
        base = [Q(1)]
        for _ in range(h):
            base = mul(base, [Q(-(k - 1) ** 2), Q(0), beta ** 2])
        polys["B0"] = [Q(-(k - 1) ** 2), Q(0), beta ** 2]
        polys["B1"] = add(base, [Q(0)] * (2 * h) + [Q(t * t)], -1)
        ab = [abs(c) for c in Rp]
        polys["B2"] = [-(t * t) * ab[i] - ab[i] * beta ** i for i in range(e)] + [t * t * ab[e] - ab[e] * beta ** e]
        pts = rec["cert_points"]
        ok = ok and set(pts) == set(polys)
        for name, P in polys.items():
            ok = ok and certified(P, Q(pts[name]))
        Y0 = max(list(pts.values()) + [k + 1]); Y0 += (Y0 % 2 == 0)
        n_high = (Y0 - k - 1) // 2 - 1
        ok = ok and Y0 == rec["Y0"] and n_high == rec["n_high"]
        # rational bracket for N^(1/k) with S=36 (different from A's S=40)
        S = 36
        Lc = iroot_floor(N << (S * k), k); Uc = Lc + 1
        ok = ok and Lc ** k <= (N << (S * k)) < Uc ** k
        pr = subprocess.run([BIN, str(k), str(N), "0", str(max(n_high, 0)), str(Lc), str(Uc), str(S)],
                            capture_output=True, text=True, check=True)
        sols = []
        endline = None
        for line in pr.stdout.splitlines():
            if line.startswith("CAND"):
                dd = dict(x.split("=") for x in line.split()[1:])
                n, m = int(dd["n"]), int(dd["m"])
                if m >= n + k and blk(m, k) == N * blk(n, k):
                    sols.append((n, m))
            if line.startswith("END"):
                endline = line
        ok = ok and endline is not None
        r = {"N": N, "k": k, "n_high": n_high, "cert_ok": ok, "search": endline, "exact_solutions": sols}
        print(json.dumps(r), flush=True)
        report.append(r)
    json.dump(report, open(outpath, "w"), indent=1)
    if not all(r["cert_ok"] and not r["exact_solutions"] for r in report):
        sys.exit(1)

if __name__ == "__main__":
    main()
