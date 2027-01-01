#!/usr/bin/env python3
"""R4 Exact Zero-Float Verifier for NEON_WILD4_HARDENED.md.
Uses explicit checks (no bare assert) so -I -B, -I -O -B, and -I -B -W error run identically."""
from fractions import Fraction
from itertools import combinations
import random

def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")

def snf_invariants(M):
    if not M or not M[0]:
        return []
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    inv, r, c = [], 0, 0
    while r < m and c < n:
        best = None
        for i in range(r, m):
            for j in range(c, n):
                v = abs(A[i][j])
                if v > 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, pi, pj = best
        A[r], A[pi] = A[pi], A[r]
        if pj != c:
            for i in range(m):
                A[i][c], A[i][pj] = A[i][pj], A[i][c]
        if A[r][c] < 0:
            for j in range(c, n):
                A[r][j] = -A[r][j]
        changed = True
        while changed:
            changed = False
            pv = A[r][c]
            for i in range(r + 1, m):
                if A[i][c]:
                    q = A[i][c] // pv
                    for j in range(c, n):
                        A[i][j] -= q * A[r][j]
                    if A[i][c]:
                        A[r], A[i] = A[i], A[r]
                        if A[r][c] < 0:
                            for j in range(c, n):
                                A[r][j] = -A[r][j]
                        changed = True
                        break
            if changed:
                continue
            for j in range(c + 1, n):
                if A[r][j]:
                    q = A[r][j] // pv
                    for i in range(r, m):
                        A[i][j] -= q * A[i][c]
                    if A[r][j]:
                        for i in range(m):
                            A[i][c], A[i][j] = A[i][j], A[i][c]
                        if A[r][c] < 0:
                            for j2 in range(c, n):
                                A[r][j2] = -A[r][j2]
                        changed = True
                        break
            if changed:
                continue
            pv = A[r][c]
            fnd = None
            for i in range(r + 1, m):
                for j in range(c + 1, n):
                    if A[i][j] % pv:
                        fnd = i
                        break
                if fnd is not None:
                    break
            if fnd is not None:
                for j in range(c, n):
                    A[r][j] += A[fnd][j]
                changed = True
        inv.append(A[r][c])
        r += 1
        c += 1
    return inv

def sparse_rank_mod(entries, p):
    piv = {}
    for row in entries:
        cur = {c: v % p for c, v in row.items() if v % p}
        while cur:
            c0 = min(cur)
            if c0 in piv:
                pv, f = piv[c0], cur[c0]
                for cc, vv in pv.items():
                    nv = (cur.get(cc, 0) - f * vv) % p
                    if nv:
                        cur[cc] = nv
                    elif cc in cur:
                        del cur[cc]
            else:
                inv = pow(cur[c0], -1, p)
                piv[c0] = {cc: (vv * inv) % p for cc, vv in cur.items()}
                break
    return len(piv)

def cherry_components(n, sig):
    s = [[sig[i][j] * sig[0][i] * sig[0][j] for j in range(n)] for i in range(n)]
    neg = [(u, v) for u in range(1, n) for v in range(u + 1, n) if s[u][v] == -1]
    vis, comps = [False] * len(neg), 0
    for i in range(len(neg)):
        if vis[i]:
            continue
        comps += 1
        stack = [i]
        vis[i] = True
        while stack:
            u1, v1 = neg[stack.pop()]
            for j, (u2, v2) in enumerate(neg):
                if vis[j]:
                    continue
                if u1 == u2: x, y = v1, v2
                elif u1 == v2: x, y = v1, u2
                elif v1 == u2: x, y = u1, v2
                elif v1 == v2: x, y = u1, u2
                else: continue
                if s[x][y] == 1:
                    vis[j] = True
                    stack.append(j)
    return comps

def build_sigma_H_homology(n, sig):
    # Star-0 positive gauge H on {1..n-1}, then Sigma(H): V=E(H), E=cherries, 2-cells=ind K_{1,3} + ind C_4
    s = [[sig[i][j] * sig[0][i] * sig[0][j] for j in range(n)] for i in range(n)]
    he = [(u, v) for u in range(1, n) for v in range(u + 1, n) if s[u][v] == -1]
    he_idx = {e: i for i, e in enumerate(he)}
    adj = {i: set() for i in range(1, n)}
    for u, v in he:
        adj[u].add(v)
        adj[v].add(u)
    cherries = []
    for w in range(1, n):
        nbrs = sorted(adj[w])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                u, v = nbrs[i], nbrs[j]
                if s[u][v] == 1:
                    e1 = (min(w, u), max(w, u))
                    e2 = (min(w, v), max(w, v))
                    cherries.append((min(e1, e2), max(e1, e2)))
    cidx = {c: i for i, c in enumerate(cherries)}
    cells = []
    for w in range(1, n):
        nbrs = sorted(adj[w])
        for a, b, c in combinations(nbrs, 3):
            if s[a][b] == 1 and s[a][c] == 1 and s[b][c] == 1:
                ea, eb, ec = (min(w, a), max(w, a)), (min(w, b), max(w, b)), (min(w, c), max(w, c))
                cells.append([(ea, eb, 1), (eb, ec, 1), (ea, ec, -1)])
    for a, b, c, d in combinations(range(1, n), 4):
        # Check all 3 cyclic 4-cycle orderings for induced C_4 in H
        for (p, q, r, t) in [(a, b, c, d), (a, b, d, c), (a, c, b, d)]:
            if (s[p][q] == -1 and s[q][r] == -1 and s[r][t] == -1 and s[t][p] == -1
                    and s[p][r] == 1 and s[q][t] == 1):
                e1 = (min(p, q), max(p, q)); e2 = (min(q, r), max(q, r))
                e3 = (min(r, t), max(r, t)); e4 = (min(t, p), max(t, p))
                cells.append([(e1, e2, 1), (e2, e3, 1), (e3, e4, 1), (e4, e1, 1)])
    D1 = [[0] * len(cherries) for _ in range(len(he))]
    for ci, (e1, e2) in enumerate(cherries):
        D1[he_idx[e2]][ci] = 1
        D1[he_idx[e1]][ci] = -1
    D2 = [[0] * len(cells) for _ in range(len(cherries))]
    for ki, cyc in enumerate(cells):
        for (p, q, sgn) in cyc:
            a, b = min(p, q), max(p, q)
            D2[cidx[(a, b)]][ki] += (sgn if p < q else -sgn)
    for i in range(len(he)):
        for k in range(len(cells)):
            check(sum(D1[i][j] * D2[j][k] for j in range(len(cherries))) == 0, "D1*D2 != 0 in Sigma(H)")
    S1, S2 = snf_invariants(D1), snf_invariants(D2)
    b1 = (len(cherries) - len(S1)) - len(S2)
    t1 = [x for x in S2 if x > 1]
    return b1, t1, len(he), len(cherries), len(cells)

def verify_part1_homology():
    # 1A. Gauge-switching isomorphism & exhaustive K_5 (64 signings) for BOTH H_1^sigma AND H_2^sigma == H_1(Sigma(H))!
    n = 5
    rem = list(combinations(range(1, n), 2))
    for mask in range(1 << len(rem)):
        sig = [[1] * n for _ in range(n)]
        for k, (u, v) in enumerate(rem):
            if (mask >> k) & 1:
                sig[u][v] = sig[v][u] = -1
        # Also apply non-trivial random gauge tau to test gauge invariance!
        tau = [1 if ((mask >> i) & 1) == 0 else -1 for i in range(n)]
        sig_g = [[sig[i][j] * tau[i] * tau[j] for j in range(n)] for i in range(n)]
        edges = list(combinations(range(n), 2))
        eidx = {e: i for i, e in enumerate(edges)}
        tris = [(u, v, w) for u, v, w in combinations(range(n), 3)
                if sig_g[u][v] * sig_g[v][w] * sig_g[u][w] == 1]
        tidx = {t: i for i, t in enumerate(tris)}
        tets = [(u, v, w, x) for u, v, w, x in combinations(range(n), 4)
                if (u, v, w) in tidx and (u, v, x) in tidx and (u, w, x) in tidx and (v, w, x) in tidx]
        d1 = [[0] * len(edges) for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            d1[v][ei] = 1; d1[u][ei] = -sig_g[u][v]
        d2 = [[0] * len(tris) for _ in range(len(edges))]
        for ti, (u, v, w) in enumerate(tris):
            d2[eidx[(v, w)]][ti] = 1; d2[eidx[(u, w)]][ti] = -1; d2[eidx[(u, v)]][ti] = sig_g[v][w]
        d3 = [[0] * len(tets) for _ in range(len(tris))]
        for qi, (u, v, w, x) in enumerate(tets):
            d3[tidx[(v, w, x)]][qi] = 1; d3[tidx[(u, w, x)]][qi] = -1
            d3[tidx[(u, v, x)]][qi] = 1; d3[tidx[(u, v, w)]][qi] = -sig_g[w][x]
        s1, s2, s3 = snf_invariants(d1), snf_invariants(d2), snf_invariants(d3)
        b1 = (len(edges) - len(s1)) - len(s2)
        t1 = [x for x in s2 if x > 1]
        b2 = (len(tris) - len(s2)) - len(s3)
        t2 = [x for x in s3 if x > 1]
        cc = cherry_components(n, sig_g)
        check(t1 == [] and b1 == (0 if cc == 0 else cc - 1), f"K_5 H1 mismatch at mask {mask}")
        sb1, st1, _, _, _ = build_sigma_H_homology(n, sig_g)
        check(b2 == sb1 and t2 == st1, f"K_5 H2 != H1(Sigma(H)) at mask {mask}")
    print("[P1A] K_5 exhaustive (64/64 + non-trivial gauge): H1^sigma=Z^{c(Gamma)-1} & H2^sigma=H1(Sigma(H)) EXACT")

    # 1B. Exact n_min = 8 constructive witness: K_{2,2,2,2} twisted torus T^2!
    part = [0, 0, 1, 1, 2, 2, 3, 3]
    edges = [(u, v) for u in range(8) for v in range(u + 1, 8) if part[u] != part[v]]
    neg = {(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)}
    sig = {e: (-1 if e in neg else 1) for e in edges}
    tris = [(u, v, w) for u, v, w in combinations(range(8), 3)
            if (u, v) in sig and (v, w) in sig and (u, w) in sig and sig[(u, v)] * sig[(v, w)] * sig[(u, w)] == 1]
    check(len(edges) == 24 and len(tris) == 16, "K_{2,2,2,2} witness counts")
    eidx = {e: i for i, e in enumerate(edges)}
    d1 = [[0] * 24 for _ in range(8)]
    for ei, (u, v) in enumerate(edges):
        d1[v][ei] = 1; d1[u][ei] = -sig[(u, v)]
    d2 = [[0] * 16 for _ in range(24)]
    for ti, (u, v, w) in enumerate(tris):
        d2[eidx[(v, w)]][ti] = 1; d2[eidx[(u, w)]][ti] = -1; d2[eidx[(u, v)]][ti] = sig[(v, w)]
    s1, s2 = snf_invariants(d1), snf_invariants(d2)
    check(8 - len(s1) == 0 and [x for x in s1 if x > 1] == [2], "K_{2,2,2,2} H0 != Z/2")
    check((24 - len(s1)) - len(s2) == 0 and [x for x in s2 if x > 1] == [2], "K_{2,2,2,2} H1 != Z/2")
    check(16 - len(s2) == 0, "K_{2,2,2,2} b2 != 0")
    print("[P1B] Exact n_min=8 witness (K_{2,2,2,2}, 8 neg edges, 16 bal tris = T^2): SNF H0=Z/2, H1=Z/2, H2=0 EXACT")

    # 1C. Higher-dim k=2 Lift (A): K_17 with H = Radial(RP^2_6v) -> direct H_2^sigma == H_1(Sigma(H)) == Z/2Z!
    rp2 = [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,1),(1,2,4),(2,3,5),(3,4,1),(4,5,2),(5,1,3)]
    sig17 = [[1] * 17 for _ in range(17)]
    for f, tri in enumerate(rp2):
        for v in tri:
            sig17[1 + v][7 + f] = sig17[7 + f][1 + v] = -1
    sb1, st1, nv, ne, nf = build_sigma_H_homology(17, sig17)
    check(sb1 == 0 and st1 == [2], "Sigma(Radial(RP2_6v)) H1 != Z/2")
    # Direct verification on K_17 chain complex!
    e17 = list(combinations(range(17), 2))
    eidx17 = {e: i for i, e in enumerate(e17)}
    t17 = [(u, v, w) for u, v, w in combinations(range(17), 3) if sig17[u][v] * sig17[v][w] * sig17[u][w] == 1]
    tidx17 = {t: i for i, t in enumerate(t17)}
    q17 = [(u, v, w, x) for u, v, w, x in combinations(range(17), 4)
           if (u, v, w) in tidx17 and (u, v, x) in tidx17 and (u, w, x) in tidx17 and (v, w, x) in tidx17]
    check(len(t17) == 410 and len(q17) == 625, "K_17 balanced simplex counts")
    d2_r = [{eidx17[(v, w)]: 1, eidx17[(u, w)]: -1, eidx17[(u, v)]: sig17[v][w]} for (u, v, w) in t17]
    d3_r = [{tidx17[(v, w, x)]: 1, tidx17[(u, w, x)]: -1, tidx17[(u, v, x)]: 1, tidx17[(u, v, w)]: -sig17[w][x]}
            for (u, v, w, x) in q17]
    r2_q = sparse_rank_mod(d2_r, 1000003)
    r3_q = sparse_rank_mod(d3_r, 1000003)
    r3_2 = sparse_rank_mod(d3_r, 2)
    r3_3 = sparse_rank_mod(d3_r, 3)
    check(r2_q == 119 and r3_q == 291 and r3_2 == 290 and r3_3 == 291, "K_17 direct H2 Z/2 torsion")
    print(f"[P1C] k=2 Lift-A K_17 Radial(RP2_6v): T=410 Q=625 direct H2=Z/2 == Sigma(H) ({nv}v,{ne}e,{nf}f -> H1=Z/2)")

def gt_q2(x, y):  # Exact Z[sqrt(2)] comparison: (a,b) = a + b*sqrt(2)
    da, db = x[0] - y[0], x[1] - y[1]
    if da == 0 and db == 0:
        return False
    if da >= 0 and db >= 0:
        return True
    if da <= 0 and db <= 0:
        return False
    return (da * da > 2 * db * db) if da > 0 else (2 * db * db > da * da)

def add_q2(x, y): return (x[0] + y[0], x[1] + y[1])
def sub_q2(x, y): return (x[0] - y[0], x[1] - y[1])
def mx_q2(x, y): return x if gt_q2(x, y) else y

def verify_part2_tropical():
    # 2A. Irrational A, B in Z[sqrt(2)]^{2x2} AND irrational x_0 in Z[sqrt(2)]^2 (2,000 trials + edge cases!)
    rng = random.Random(202704)
    pdist = {}
    for tr in range(2000):
        if tr < 100:  # Zero / equal / negative degenerate edge cases
            vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, -1)]
            A = [[rng.choice(vals) for _ in range(2)] for _ in range(2)]
            B = [[rng.choice(vals) for _ in range(2)] for _ in range(2)]
        else:
            A = [[(rng.randint(-6, 6), rng.randint(-3, 3)) for _ in range(2)] for _ in range(2)]
            B = [[(rng.randint(-6, 6), rng.randint(-3, 3)) for _ in range(2)] for _ in range(2)]
        x = ((rng.randint(-8, 8), rng.randint(-4, 4)), (rng.randint(-8, 8), rng.randint(-4, 4)))
        seen, t = {}, 0
        while x not in seen and t < 500:
            seen[x] = t
            x = tuple(
                sub_q2(mx_q2(add_q2(A[i][0], x[0]), add_q2(A[i][1], x[1])),
                       mx_q2(add_q2(B[i][0], x[0]), add_q2(B[i][1], x[1])))
                for i in range(2)
            )
            t += 1
        check(x in seen, f"d=2 irrational A,B failed to enter cycle within 500 steps at tr={tr}")
        p = t - seen[x]
        check(p <= 2, f"d=2 irrational A,B violated period<=2: p={p}")
        pdist[p] = pdist.get(p, 0) + 1
    print(f"[P2A] d=2 IRRATIONAL A,B in Z[sqrt2]^(2x2) (2000 trials incl. degenerate): periods={sorted(pdist.items())}")

    # 2B. Fixed A=I_2, B=J_2 (Regime I) & A=J_2, B=I_2 (Regime II): EXACT transient K+1 for x_0 = (2^{-K}, 0)!
    for mode, A, B, exp_p in [
        ("RegimeI_repeller", ((1, 0), (0, 1)), ((0, 1), (1, 0)), 1),
        ("RegimeII_repeller", ((0, 1), (1, 0)), ((1, 0), (0, 1)), 2),
    ]:
        for K in [1, 5, 20, 100, 300]:
            x = (Fraction(1, 1 << K), Fraction(0))
            seen, t = {}, 0
            while x not in seen:
                seen[x] = t
                x = tuple(
                    max(A[i][0] + x[0], A[i][1] + x[1]) - max(B[i][0] + x[0], B[i][1] + x[1])
                    for i in range(2)
                )
                t += 1
            trans, per = seen[x], t - seen[x]
            check(trans == K + 1 and per == exp_p, f"{mode} K={K}: got trans={trans}, per={per}")
    print("[P2B] Fixed d=2 repellers (I_2,J_2) & (J_2,I_2): exact transient=K+1 verified for K=1,5,20,100,300 (unbounded sup!)")

    # 2C. Sharp finiteness boundary: sparse -inf entry -> exponential blowup u_{t+1} = 2*u_t!
    x = (Fraction(1), Fraction(0))
    for t in range(1, 20):
        x = (x[0] - x[1], x[1] - x[0])  # A=diag(0,0), B=anti-diag(0,0), rest -inf
        check(x[0] - x[1] == Fraction(1 << t), "Sparse -inf blowup check")
    print("[P2C] Sharp finiteness boundary (-inf entries): exact u_t = 2^t exponential divergence verified")

if __name__ == "__main__":
    verify_part1_homology()
    verify_part2_tropical()
    print("=== ALL R4 HARDENING CHECKS PASSED (ZERO FLOATS, ZERO SKIPS) ===")
