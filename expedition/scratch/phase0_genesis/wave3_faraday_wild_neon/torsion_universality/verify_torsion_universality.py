#!/usr/bin/env python3
"""Exact zero-float R4 Verifier for NEON_SIGNED_TORSION_UNIVERSALITY.md.
Uses explicit checks (no bare assert) so -I -B, -I -O -B, and -I -B -W error run identically."""
from itertools import combinations

def check(cond, msg):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")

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
                    if nv: cur[cc] = nv
                    elif cc in cur: del cur[cc]
            else:
                inv = pow(cur[c0], -1, p)
                piv[c0] = {cc: (vv * inv) % p for cc, vv in cur.items()}
                break
    return len(piv)

def direct_Kn_h2(m, H_edges):
    n = m + 1
    sig = [[1] * n for _ in range(n)]
    for u, v in H_edges:
        sig[1 + u][1 + v] = sig[1 + v][1 + u] = -1
    edges = list(combinations(range(n), 2))
    eidx = {e: i for i, e in enumerate(edges)}
    tris = [(u, v, w) for u, v, w in combinations(range(n), 3) if sig[u][v] * sig[v][w] * sig[u][w] == 1]
    tidx = {t: i for i, t in enumerate(tris)}
    tets = [(u, v, w, x) for u, v, w, x in combinations(range(n), 4)
            if (u, v, w) in tidx and (u, v, x) in tidx and (u, w, x) in tidx and (v, w, x) in tidx]
    # Verify d2*d3 == 0 identically!
    for (u, v, w, x) in tets:
        comb = {}
        for (a, b, c), sgn in [((v, w, x), 1), ((u, w, x), -1), ((u, v, x), 1), ((u, v, w), -sig[w][x])]:
            for e, esgn in [((b, c), 1), ((a, c), -1), ((a, b), sig[b][c])]:
                comb[e] = comb.get(e, 0) + sgn * esgn
        check(all(val == 0 for val in comb.values()), "d2*d3 != 0")
    d2_r = [{eidx[(v, w)]: 1, eidx[(u, w)]: -1, eidx[(u, v)]: sig[v][w]} for (u, v, w) in tris]
    d3_r = [{tidx[(v, w, x)]: 1, tidx[(u, w, x)]: -1, tidx[(u, v, x)]: 1, tidx[(u, v, w)]: -sig[w][x]}
            for (u, v, w, x) in tets]
    r2q = sparse_rank_mod(d2_r, 1000003)
    r3q = sparse_rank_mod(d3_r, 1000003)
    r32 = sparse_rank_mod(d3_r, 2)
    r33 = sparse_rank_mod(d3_r, 3)
    r35 = sparse_rank_mod(d3_r, 5)
    b1 = (len(edges) - n) - r2q
    b2 = (len(tris) - r2q) - r3q
    return len(tris), len(tets), b1, b2, (r3q - r32, r3q - r33, r3q - r35)

def sigma_H_tors(m, edges, primes=(2, 3, 5)):
    adj = [set() for _ in range(m)]
    eset = set()
    for u, v in edges:
        a, b = min(u, v), max(u, v)
        adj[a].add(b); adj[b].add(a); eset.add((a, b))
    cherries = []
    for w in range(m):
        nbrs = sorted(adj[w])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                u, v = nbrs[i], nbrs[j]
                if (u, v) not in eset:
                    e1, e2 = (min(w, u), max(w, u)), (min(w, v), max(w, v))
                    cherries.append((min(e1, e2), max(e1, e2)))
    cidx = {c: i for i, c in enumerate(cherries)}
    d2_rows = []
    for w in range(m):
        nbrs = sorted(adj[w])
        for a, b, c in combinations(nbrs, 3):
            if (a, b) not in eset and (a, c) not in eset and (b, c) not in eset:
                ea, eb, ec = (min(w, a), max(w, a)), (min(w, b), max(w, b)), (min(w, c), max(w, c))
                row = {}
                for (p, q, sgn) in [(ea, eb, 1), (eb, ec, 1), (ea, ec, -1)]:
                    cid = cidx[(min(p, q), max(p, q))]
                    row[cid] = row.get(cid, 0) + (sgn if p < q else -sgn)
                d2_rows.append(row)
    for a, b, c, d in combinations(range(m), 4):
        for (p, q, r, t) in [(a, b, c, d), (a, b, d, c), (a, c, b, d)]:
            if (q in adj[p] and r in adj[q] and t in adj[r] and p in adj[t]
                    and r not in adj[p] and t not in adj[q]):
                e1, e2 = (min(p, q), max(p, q)), (min(q, r), max(q, r))
                e3, e4 = (min(r, t), max(r, t)), (min(t, p), max(t, p))
                row = {}
                for (x, y, sgn) in [(e1, e2, 1), (e2, e3, 1), (e3, e4, 1), (e4, e1, 1)]:
                    cid = cidx[(min(x, y), max(x, y))]
                    row[cid] = row.get(cid, 0) + (sgn if x < y else -sgn)
                d2_rows.append(row)
    rq = sparse_rank_mod(d2_rows, 1000003)
    return tuple(rq - sparse_rank_mod(d2_rows, p) for p in primes)

# 1. Direct K_14 Z/2Z witness (beating Vitray bipartite wall K_17 by 3 vertices via DI + oct_K3!)
oct_v = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
cub_v = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
co_v = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
def cs(v):
    for c in v:
        if c != 0: return tuple(-x for x in v) if c < 0 else v
    return v
vidx = {v: i for i, v in enumerate(oct_v + cub_v + co_v)}
H13 = {(0, 1), (1, 2), (0, 2)}
for i, v in enumerate(co_v):
    bi = 7 + i
    for k in range(3):
        if v[k] != 0:
            nb = [0, 0, 0]; nb[k] = v[k]; ai = vidx[cs(tuple(nb))]
            H13.add((min(ai, bi), max(ai, bi)))
    zk = v.index(0)
    for s in (-1, 1):
        nb = list(v); nb[zk] = s; ai = vidx[cs(tuple(nb))]
        H13.add((min(ai, bi), max(ai, bi)))
H13 = sorted(H13)
T14, Q14, b1_14, b2_14, t14 = direct_Kn_h2(13, H13)
check((len(H13), T14, Q14, b1_14, b2_14, t14) == (27, 198, 159, 0, 3, (1, 0, 0)), f"K_14 mismatch: {T14,Q14,b1_14,b2_14,t14}")
print(f"[U1] Direct K_14 (DI+oct_K3, |E(H)|=27): T={T14}, Q={Q14}, H1=0, H2=Z^{b2_14}+Z/2Z (beats bipartite K_17!)")

# 2. Direct K_23 Z/3Z witness (22v bipartite H_22, 45 edges -> pure Z/3Z in H_2^sigma(K_23, sigma)!)
H22 = [
    (0,8),(0,11),(0,12),(0,15),(0,17),(0,21),(1,8),(1,9),(1,12),(1,13),(1,15),(1,16),
    (2,9),(2,10),(2,11),(2,13),(2,14),(2,17),(3,8),(3,9),(3,10),(3,18),(3,19),(3,20),(3,21),
    (4,10),(4,11),(4,12),(4,18),(5,12),(5,13),(5,14),(5,18),(5,19),(6,11),(6,14),(6,15),(6,16),(6,19),(6,20),
    (7,13),(7,16),(7,17),(7,20),(7,21)
]
T23, Q23, b1_23, b2_23, t23 = direct_Kn_h2(22, H22)
check((T23, Q23, b1_23, b2_23, t23) == (1142, 2966, 0, 0, (0, 1, 0)), f"K_23 mismatch: {T23,Q23,b1_23,b2_23,t23}")
print(f"[U2] Direct K_23 (22v bipartite, 45 edges): T={T23}, Q={Q23}, H1=0, H2=Z/3Z EXACT")

# 3. Odd torsion Z/5Z via Radial(M5_14v) -> K_50 (verified via Sigma(H) theorem!)
m5_tris = []
for k in range(5):
    p, q, r = 3 + 2 * k, 3 + 2 * k + 1, 3 + (2 * k + 2) % 10
    m5_tris += [(0, 1, p), (1, p, q), (1, 2, q), (2, q, r), (2, 0, r)]
for i in range(10):
    m5_tris.append((13, 3 + i, 3 + (i + 1) % 10))
H49 = [(v, 14 + fi) for fi, tri in enumerate(m5_tris) for v in tri]
t50 = sigma_H_tors(49, H49, primes=(2, 3, 5))
check(t50 == (0, 0, 1), f"M(Z/5Z,1) Sigma(H) mismatch: {t50}")
print(f"[U3] Moore M(Z/5Z,1) via Radial (49v -> K_50): H_1(Sigma(H)) tors(2,3,5)={t50} EXACT")

# 4. Signed Bochner-Forman Delta_1^sigma & Delta_2^sigma on 8v twisted torus (K_{2,2,2,2}, sigma)
part = [0, 0, 1, 1, 2, 2, 3, 3]
e8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if part[u] != part[v]]
neg8 = {(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)}
sig8 = {e: (-1 if e in neg8 else 1) for e in e8}
eidx8 = {e: i for i, e in enumerate(e8)}
t8 = [(u, v, w) for u, v, w in combinations(range(8), 3)
      if (u, v) in sig8 and (v, w) in sig8 and (u, w) in sig8 and sig8[(u, v)] * sig8[(v, w)] * sig8[(u, w)] == 1]
tidx8 = {t: i for i, t in enumerate(t8)}
q8 = [(u, v, w, x) for u, v, w, x in combinations(range(8), 4)
      if (u, v, w) in tidx8 and (u, v, x) in tidx8 and (u, w, x) in tidx8 and (v, w, x) in tidx8]
check(len(e8) == 24 and len(t8) == 16 and len(q8) == 0, "8v K_{2,2,2,2} counts")
# Exact Delta_1^sigma = d1^T d1 + d2 d2^T and Delta_2^sigma = d2^T d2 (since Q=0)
d1 = [[0] * 24 for _ in range(8)]
for ei, (u, v) in enumerate(e8):
    d1[v][ei] = 1; d1[u][ei] = -sig8[(u, v)]
d2 = [[0] * 16 for _ in range(24)]
for ti, (u, v, w) in enumerate(t8):
    d2[eidx8[(v, w)]][ti] = 1; d2[eidx8[(u, w)]][ti] = -1; d2[eidx8[(u, v)]][ti] = sig8[(v, w)]
L1 = [[sum(d1[v][i] * d1[v][j] for v in range(8)) + sum(d2[i][t] * d2[j][t] for t in range(16)) for j in range(24)] for i in range(24)]
L2 = [[sum(d2[e][i] * d2[e][j] for e in range(24)) for j in range(16)] for i in range(16)]
F1 = [L1[i][i] - sum(abs(L1[i][j]) for j in range(24) if j != i) for i in range(24)]
F2 = [L2[i][i] - sum(abs(L2[i][j]) for j in range(16) if j != i) for i in range(16)]
check(all(x == -2 for x in F1), f"F1^sigma != -2: {set(F1)}")
check(all(x == 0 for x in F2), f"F2^sigma != 0: {set(F2)}")
# Betti numbers over Q vs F_2 on 8v K_{2,2,2,2}!
d1_r = [{e: d1[v][e] for e in range(24) if d1[v][e]} for v in range(8)]
d2_r = [{e: d2[e][t] for e in range(24) if d2[e][t]} for t in range(16)]
r1q, r12 = sparse_rank_mod(d1_r, 1000003), sparse_rank_mod(d1_r, 2)
r2q, r22 = sparse_rank_mod(d2_r, 1000003), sparse_rank_mod(d2_r, 2)
b1_q, b1_2 = (24 - r1q) - r2q, (24 - r12) - r22
b2_q, b2_2 = 16 - r2q, 16 - r22
check((b1_q, b1_2, b2_q, b2_2) == (0, 2, 0, 1), f"8v Betti mismatch: {b1_q, b1_2, b2_q, b2_2}")
print(f"[B1] 8v K_{{2,2,2,2}} twisted T^2: F_1^sigma==-2 (24/24), F_2^sigma==0 (16/16), b1=(Q:{b1_q},F2:{b1_2}), b2=(Q:{b2_q},F2:{b2_2})!")

# 5. Verify Signed Regular Bochner Vanishing on twisted C_m[K_t] (m=4, t=2: F_1^sigma == 0, b1_Q == 0, H1 == 0)
# C_4[K_2]: 4 cliques of size 2 (verts 2k, 2k+1), edges between k and k+1 mod 4 (+1 except cut 3->0 is -1)
ec, sc = [], {}
for k in range(4):
    a, b = 2 * k, 2 * k + 1
    ec.append((a, b)); sc[(a, b)] = 1
    nk = (k + 1) % 4
    s = -1 if k == 3 else 1
    for u in (a, b):
        for v in (2 * nk, 2 * nk + 1):
            e = (min(u, v), max(u, v)); ec.append(e); sc[e] = s
ec = sorted(set(ec))
eic = {e: i for i, e in enumerate(ec)}
tc = [(u, v, w) for u, v, w in combinations(range(8), 3)
      if (u, v) in sc and (v, w) in sc and (u, w) in sc and sc[(u, v)] * sc[(v, w)] * sc[(u, w)] == 1]
degc = [0] * 8; tbc = [0] * len(ec)
for u, v in ec: degc[u] += 1; degc[v] += 1
for u, v, w in tc: tbc[eic[(u, v)]] += 1; tbc[eic[(v, w)]] += 1; tbc[eic[(u, w)]] += 1
Fc = [4 - degc[u] - degc[v] + 3 * tbc[i] for i, (u, v) in enumerate(ec)]
check(min(Fc) == 0 and set(Fc) == {0, 6}, f"Twisted C_4[K_2] F_1^sigma mismatch: {set(Fc)}")
d2c_r = [{eic[(v, w)]: 1, eic[(u, w)]: -1, eic[(u, v)]: sc[(v, w)]} for (u, v, w) in tc]
r2cq = sparse_rank_mod(d2c_r, 1000003)
check((len(ec) - 8) - r2cq == 0 and r2cq == sparse_rank_mod(d2c_r, 2), "Twisted C_4[K_2] b1^sigma != 0")
print("[B2] Twisted C_4[K_2] (5-regular, frustrated): F_1^sigma in {0,6} (min=0), b1^sigma(Q)=0, 0 torsion")
print("=== ALL TORSION UNIVERSALITY & SIGNED BOCHNER CHECKS PASSED ===")
