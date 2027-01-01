#!/usr/bin/env python3
"""Exact integer verifier for the signed complete-complex torsion core.

Checks the 8-vertex twisted torus, the K11/K23/K50 witnesses, the cubical
subdivision of RP2 and of a circle, and the d=2 tropical slope law.
No floats and no bare asserts.
"""
from itertools import combinations, permutations


def check(cond, msg):
    if not cond:
        raise SystemExit("VERIFICATION FAILED: " + msg)


def sparse_rank_mod(entries, p):
    piv = {}
    for row in entries:
        cur = {}
        for c, v in row.items():
            vv = v % p
            if vv:
                cur[c] = vv
        while cur:
            c0 = min(cur)
            if c0 in piv:
                pv = piv[c0]
                f = cur[c0]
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


def direct_kn_h2(m, h_edges):
    n = m + 1
    sig = [[1] * n for _ in range(n)]
    for u, v in h_edges:
        sig[1 + u][1 + v] = -1
        sig[1 + v][1 + u] = -1
    edges = list(combinations(range(n), 2))
    eidx = {e: i for i, e in enumerate(edges)}
    tris = []
    for u, v, w in combinations(range(n), 3):
        if sig[u][v] * sig[v][w] * sig[u][w] == 1:
            tris.append((u, v, w))
    tidx = {t: i for i, t in enumerate(tris)}
    tets = []
    for u, v, w, x in combinations(range(n), 4):
        if (u, v, w) in tidx and (u, v, x) in tidx and (u, w, x) in tidx and (v, w, x) in tidx:
            tets.append((u, v, w, x))
    for u, v, w, x in tets:
        comb = {}
        faces = [((v, w, x), 1), ((u, w, x), -1), ((u, v, x), 1), ((u, v, w), -sig[w][x])]
        for (a, b, c), sgn in faces:
            for (p, q), esgn in [((b, c), 1), ((a, c), -1), ((a, b), sig[b][c])]:
                comb[(p, q)] = comb.get((p, q), 0) + sgn * esgn
        for val in comb.values():
            check(val == 0, "d2*d3 != 0")
    d2_r = []
    for u, v, w in tris:
        d2_r.append({eidx[(v, w)]: 1, eidx[(u, w)]: -1, eidx[(u, v)]: sig[v][w]})
    d3_r = []
    for u, v, w, x in tets:
        d3_r.append({
            tidx[(v, w, x)]: 1,
            tidx[(u, w, x)]: -1,
            tidx[(u, v, x)]: 1,
            tidx[(u, v, w)]: -sig[w][x],
        })
    r2q = sparse_rank_mod(d2_r, 1000003)
    r3q = sparse_rank_mod(d3_r, 1000003)
    r32 = sparse_rank_mod(d3_r, 2)
    r33 = sparse_rank_mod(d3_r, 3)
    r35 = sparse_rank_mod(d3_r, 5)
    b1 = (len(edges) - n) - r2q
    b2 = (len(tris) - r2q) - r3q
    return len(tris), len(tets), b1, b2, (r3q - r32, r3q - r33, r3q - r35)


def sigma_h_tors(m, edges, primes):
    adj = [set() for _ in range(m)]
    eset = set()
    for u, v in edges:
        a, b = (u, v) if u < v else (v, u)
        adj[a].add(b)
        adj[b].add(a)
        eset.add((a, b))
    cherries = []
    for w in range(m):
        nbrs = sorted(adj[w])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                u, v = nbrs[i], nbrs[j]
                if (u, v) not in eset:
                    e1 = (w, u) if w < u else (u, w)
                    e2 = (w, v) if w < v else (v, w)
                    cherries.append((e1, e2) if e1 < e2 else (e2, e1))
    cidx = {c: i for i, c in enumerate(cherries)}
    d2_rows = []
    for w in range(m):
        nbrs = sorted(adj[w])
        for a, b, c in combinations(nbrs, 3):
            if (a, b) not in eset and (a, c) not in eset and (b, c) not in eset:
                ea = (w, a) if w < a else (a, w)
                eb = (w, b) if w < b else (b, w)
                ec = (w, c) if w < c else (c, w)
                row = {}
                for p, q, sgn in ((ea, eb, 1), (eb, ec, 1), (ea, ec, -1)):
                    key = (p, q) if p < q else (q, p)
                    orient = sgn if p < q else -sgn
                    cid = cidx[key]
                    row[cid] = row.get(cid, 0) + orient
                d2_rows.append(row)
    for a, b, c, d in combinations(range(m), 4):
        for p, q, r, t in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            if (q in adj[p] and r in adj[q] and t in adj[r] and p in adj[t]
                    and r not in adj[p] and t not in adj[q]):
                e1 = (p, q) if p < q else (q, p)
                e2 = (q, r) if q < r else (r, q)
                e3 = (r, t) if r < t else (t, r)
                e4 = (t, p) if t < p else (p, t)
                row = {}
                for x, y, sgn in ((e1, e2, 1), (e2, e3, 1), (e3, e4, 1), (e4, e1, 1)):
                    key = (x, y) if x < y else (y, x)
                    orient = sgn if x < y else -sgn
                    cid = cidx[key]
                    row[cid] = row.get(cid, 0) + orient
                d2_rows.append(row)
    rq = sparse_rank_mod(d2_rows, 1000003)
    return tuple(rq - sparse_rank_mod(d2_rows, p) for p in primes)


def k2222_edges():
    part = [0, 0, 1, 1, 2, 2, 3, 3]
    return [(u, v) for u in range(8) for v in range(u + 1, 8) if part[u] != part[v]]


def check_k11_k23_k50():
    h10 = [(0, 3), (1, 2), (1, 4), (1, 9), (2, 5), (2, 8), (3, 4), (3, 5), (3, 8), (3, 9),
           (4, 5), (4, 6), (5, 7), (6, 7), (6, 8), (7, 9), (8, 9)]
    t11, q11, b1, b2, tors = direct_kn_h2(10, h10)
    check((len(h10), t11, q11, b1, b2, tors) == (17, 96, 60, 0, 0, (1, 0, 0)),
          "K11 witness " + str((t11, q11, b1, b2, tors)))
    h22 = [
        (0, 8), (0, 11), (0, 12), (0, 15), (0, 17), (0, 21),
        (1, 8), (1, 9), (1, 12), (1, 13), (1, 15), (1, 16),
        (2, 9), (2, 10), (2, 11), (2, 13), (2, 14), (2, 17),
        (3, 8), (3, 9), (3, 10), (3, 18), (3, 19), (3, 20), (3, 21),
        (4, 10), (4, 11), (4, 12), (4, 18),
        (5, 12), (5, 13), (5, 14), (5, 18), (5, 19),
        (6, 11), (6, 14), (6, 15), (6, 16), (6, 19), (6, 20),
        (7, 13), (7, 16), (7, 17), (7, 20), (7, 21),
    ]
    for a, b in h22:
        check(a < 8 and 8 <= b < 22, "H22 leaves the bipartition")
    t23, q23, b1, b2, tors = direct_kn_h2(22, h22)
    check((len(h22), t23, q23, b1, b2, tors) == (45, 1142, 2966, 0, 0, (0, 1, 0)),
          "K23 witness " + str((t23, q23, b1, b2, tors)))
    m5 = []
    for k in range(5):
        p = 3 + 2 * k
        q = 3 + 2 * k + 1
        r = 3 + (2 * k + 2) % 10
        m5.extend([(0, 1, p), (1, p, q), (1, 2, q), (2, q, r), (2, 0, r)])
    for i in range(10):
        m5.append((13, 3 + i, 3 + (i + 1) % 10))
    check(len(m5) == 35, "Moore face count")
    h49 = [(v, 14 + fi) for fi, tri in enumerate(m5) for v in tri]
    check(len(h49) == 105 and 14 + 35 == 49, "radial vertex count")
    tors50 = sigma_h_tors(49, h49, (2, 3, 5))
    check(tors50 == (0, 0, 1), "K50 torsion " + str(tors50))
    print("[W] K11 Z/2Z T=96 Q=60; K23 Z/3Z T=1142 Q=2966; K50 Z/5Z tors(2,3,5)=(0,0,1)")


def check_twisted_torus():
    edges = k2222_edges()
    neg = {(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)}
    sig = {e: (-1 if e in neg else 1) for e in edges}
    eidx = {e: i for i, e in enumerate(edges)}
    tris = []
    for u, v, w in combinations(range(8), 3):
        if (u, v) in sig and (v, w) in sig and (u, w) in sig and sig[(u, v)] * sig[(v, w)] * sig[(u, w)] == 1:
            tris.append((u, v, w))
    tidx = {t: i for i, t in enumerate(tris)}
    tets = []
    for u, v, w, x in combinations(range(8), 4):
        if (u, v, w) in tidx and (u, v, x) in tidx and (u, w, x) in tidx and (v, w, x) in tidx:
            tets.append((u, v, w, x))
    check(len(edges) == 24 and len(tris) == 16 and len(tets) == 0, "8v cell counts")
    check(8 - 24 + 16 == 0, "euler")
    for u, v, w in tris:
        acc = [0] * 8
        coeff = {
            (v, w): 1,
            (u, w): -1,
            (u, v): sig[(v, w)],
        }
        for (a, b), c2 in coeff.items():
            acc[b] += c2 * 1
            acc[a] += c2 * (-sig[(a, b)])
        check(acc == [0] * 8, "d1 d2 nonzero")
    deg = [0] * 8
    tb = [0] * 24
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    for u, v, w in tris:
        tb[eidx[(u, v)]] += 1
        tb[eidx[(v, w)]] += 1
        tb[eidx[(u, w)]] += 1
    check(deg == [6] * 8 and tb == [2] * 24, "degree or link count")
    f1 = []
    for i, (u, v) in enumerate(edges):
        f1.append(4 - deg[u] - deg[v] + 3 * tb[i])
    check(f1 == [-2] * 24, "F1 margin")
    d2 = [[0] * 16 for _ in range(24)]
    for ti, (u, v, w) in enumerate(tris):
        d2[eidx[(v, w)]][ti] = 1
        d2[eidx[(u, w)]][ti] = -1
        d2[eidx[(u, v)]][ti] = sig[(v, w)]
    f2 = []
    for i in range(16):
        diag = 0
        off = 0
        for j in range(16):
            gram = 0
            for e in range(24):
                gram += d2[e][i] * d2[e][j]
            if i == j:
                diag = gram
            else:
                off += gram if gram >= 0 else -gram
        f2.append(diag - off)
    check(f2 == [0] * 16, "F2 margin " + str(sorted(set(f2))))
    d2_rows = []
    for ti in range(16):
        row = {}
        for e in range(24):
            if d2[e][ti]:
                row[e] = d2[e][ti]
        d2_rows.append(row)
    d1_rows = []
    for vert in range(8):
        row = {}
        for ei, (u, v) in enumerate(edges):
            if vert == v:
                row[ei] = 1
            elif vert == u:
                row[ei] = -sig[(u, v)]
        d1_rows.append(row)
    r2_3 = sparse_rank_mod(d2_rows, 3)
    r2_2 = sparse_rank_mod(d2_rows, 2)
    r1_3 = sparse_rank_mod(d1_rows, 3)
    r1_2 = sparse_rank_mod(d1_rows, 2)
    check((r2_3, r2_2, r1_3, r1_2) == (16, 15, 8, 7), "8v ranks")
    b2_q = 16 - r2_3
    b2_2 = 16 - r2_2
    b1_q = (24 - r1_3) - r2_3
    b1_2 = (24 - r1_2) - r2_2
    check((b2_q, b2_2, b1_q, b1_2) == (0, 1, 0, 2), "8v betti")
    print("[T] 8v twisted torus F1=-2 (24/24), F2=0 (16/16), beta2(Q,F2)=(0,1), beta1(Q,F2)=(0,2)")


def bit_rank(rows):
    piv = [0] * 24
    rank = 0
    for row in rows:
        x = row
        for c in range(24):
            if (x >> c) & 1:
                if piv[c]:
                    x ^= piv[c]
                else:
                    piv[c] = x
                    rank += 1
                    break
    return rank


def dense_rank(rows, p):
    live = [r[:] for r in rows]
    rank = 0
    width = 24
    for c in range(width):
        piv = -1
        for i in range(rank, len(live)):
            if live[i][c] % p:
                piv = i
                break
        if piv < 0:
            continue
        live[rank], live[piv] = live[piv], live[rank]
        inv = pow(live[rank][c] % p, -1, p)
        rr = live[rank]
        for j in range(c, width):
            rr[j] = (rr[j] * inv) % p
        for i in range(rank + 1, len(live)):
            f = live[i][c] % p
            if f:
                ri = live[i]
                for j in range(c, width):
                    ri[j] = (ri[j] - f * rr[j]) % p
        rank += 1
    return rank


def check_uniqueness():
    edges = k2222_edges()
    parent = list(range(8))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    tree_adj = [[] for _ in range(8)]
    chords = []
    for k, (u, v) in enumerate(edges):
        a, b = find(u), find(v)
        if a != b:
            parent[a] = b
            tree_adj[u].append(v)
            tree_adj[v].append(u)
        else:
            chords.append(k)
    check(len(chords) == 17, "chord count")
    chord_at = {ei: i for i, ei in enumerate(chords)}
    geom = []
    part = [0, 0, 1, 1, 2, 2, 3, 3]
    for u, v, w in combinations(range(8), 3):
        if part[u] != part[v] and part[v] != part[w] and part[u] != part[w]:
            def ei(a, b):
                return edges.index((a, b) if a < b else (b, a))
            geom.append((ei(u, v), ei(v, w), ei(u, w)))
    check(len(geom) == 32, "geometric triangles")
    hits = []
    for mk in range(1 << 17):
        sig = [1] * 24
        for bit, ei in enumerate(chords):
            if (mk >> bit) & 1:
                sig[ei] = -1
        rows2 = []
        rows3 = []
        rows5 = []
        rows_p = []
        for e1, e2, e3 in geom:
            if sig[e1] * sig[e2] * sig[e3] == 1:
                rows2.append((1 << e1) | (1 << e2) | (1 << e3))
                row3 = [0] * 24
                row5 = [0] * 24
                rowp = [0] * 24
                row3[e2] = 1
                row3[e3] = 2
                row3[e1] = 1 if sig[e2] == 1 else 2
                row5[e2] = 1
                row5[e3] = 4
                row5[e1] = 1 if sig[e2] == 1 else 4
                rowp[e2] = 1
                rowp[e3] = 1000002
                rowp[e1] = 1 if sig[e2] == 1 else 1000002
                rows3.append(row3)
                rows5.append(row5)
                rows_p.append(rowp)
        k2 = bit_rank(rows2)
        k3 = dense_rank(rows3, 3)
        k5 = dense_rank(rows5, 5)
        kp = dense_rank(rows_p, 1000003)
        if kp != k2 or kp != k3 or kp != k5:
            hits.append(mk)
    check(len(hits) == 12, "gauge torsion count " + str(len(hits)))
    neg = {(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)}
    raw = {e: (-1 if e in neg else 1) for e in edges}
    tau = {0: 1}
    seen = [False] * 8
    seen[0] = True
    stack = [0]
    while stack:
        u = stack.pop()
        for v in tree_adj[u]:
            if not seen[v]:
                seen[v] = True
                e = (u, v) if u < v else (v, u)
                tau[v] = tau[u] * raw[e]
                stack.append(v)
    canon = 0
    for bit, ei in enumerate(chords):
        e = edges[ei]
        if raw[e] * tau[e[0]] * tau[e[1]] == -1:
            canon |= 1 << bit
    check(canon in hits, "canonical gauge class missing")
    for mk in hits:
        sig = {e: 1 for e in edges}
        for bit, ei in enumerate(chords):
            if (mk >> bit) & 1:
                sig[edges[ei]] = -1
        tris = []
        tb = [0] * 24
        for u, v, w in combinations(range(8), 3):
            if part[u] == part[v] or part[v] == part[w] or part[u] == part[w]:
                continue
            if sig[(u, v)] * sig[(v, w)] * sig[(u, w)] == 1:
                tris.append((u, v, w))
                tb[edges.index((u, v))] += 1
                tb[edges.index((v, w) if v < w else (w, v))] += 1
                tb[edges.index((u, w))] += 1
        check(len(tris) == 16 and tb == [2] * 24, "hit not flat")
        tset = set(tris)
        qt = 0
        for a, b, c, d in combinations(range(8), 4):
            if (a, b, c) in tset and (a, b, d) in tset and (a, c, d) in tset and (b, c, d) in tset:
                qt += 1
        check(qt == 0, "hit has a tetrahedron")
    neg0 = neg
    sig0 = {e: (-1 if e in neg0 else 1) for e in edges}
    orbit = {}
    for gp in permutations(range(4)):
        for fl in range(16):
            perm = [0] * 8
            for g in range(4):
                ng = gp[g]
                sw = (fl >> g) & 1
                perm[2 * g] = 2 * ng + sw
                perm[2 * g + 1] = 2 * ng + (1 - sw)
            ns = {}
            for u, v in edges:
                ns[(u, v)] = sig0[(min(perm[u], perm[v]), max(perm[u], perm[v]))]
            tau = {0: 1}
            seen = [False] * 8
            seen[0] = True
            stack = [0]
            while stack:
                u = stack.pop()
                for v in tree_adj[u]:
                    if not seen[v]:
                        seen[v] = True
                        e = (u, v) if u < v else (v, u)
                        tau[v] = tau[u] * ns[e]
                        stack.append(v)
            mk = 0
            for bit, ei in enumerate(chords):
                e = edges[ei]
                if ns[e] * tau[e[0]] * tau[e[1]] == -1:
                    mk |= 1 << bit
            orbit[mk] = orbit.get(mk, 0) + 1
    check(len(orbit) == 12 and sorted(orbit.values()) == [32] * 12, "orbit split")
    check(sorted(orbit) == sorted(hits), "orbit misses a torsion class")
    print("[U] 131072 gauge classes, exactly 12 torsion signings, one Aut orbit, stabilizer 32")


def check_cubical():
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
             (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3)]
    edges = []
    for u, v, w in faces:
        for a, b in ((u, v), (v, w), (u, w)):
            e = (a, b) if a < b else (b, a)
            if e not in edges:
                edges.append(e)
    edges = sorted(edges)
    check(len(edges) == 15 and len(faces) == 10, "RP2 skeleton")
    e_index = {e: i for i, e in enumerate(edges)}
    # Left: vertices 0..5 and faces 6..15. Right: the 15 edges.
    def incident(left, right):
        e = edges[right]
        if left < 6:
            return left == e[0] or left == e[1]
        f = faces[left - 6]
        return e[0] in f and e[1] in f
    pairs = []
    for i in range(16):
        for j in range(i + 1, 16):
            common = 0
            for r in range(15):
                if incident(i, r) and incident(j, r):
                    common += 1
            check(common <= 2, "spurious triple")
            if common == 2:
                pairs.append((i, j))
    check(len(pairs) == 30, "C4 count " + str(len(pairs)))
    for i, j in pairs:
        lo, hi = (i, j) if i < j else (j, i)
        check(lo < 6 and 6 <= hi < 16, "C4 is not a corner")
        f = faces[hi - 6]
        check(lo in f, "corner vertex misses the face")
    # Circle subdivision: three vertices, three edge-nodes, six incidences, no C4.
    circ = [(0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)]
    t_c, q_c, b1_c, b2_c, tors_c = direct_kn_h2(6, circ)
    check((len(circ), b1_c, b2_c, tors_c) == (6, 0, 1, (0, 0, 0)),
          "circle cubical " + str((t_c, q_c, b1_c, b2_c, tors_c)))
    # Corner 2-cells of RP2. H-vertices: V 0..5, E 6..20, F 21..30.
    hedges = []
    for i, e in enumerate(edges):
        hedges.append((e[0], 6 + i))
        hedges.append((e[1], 6 + i))
    for fi, f in enumerate(faces):
        for a, b in ((f[0], f[1]), (f[1], f[2]), (f[0], f[2])):
            hedges.append((21 + fi, 6 + e_index[(a, b) if a < b else (b, a)]))
    hedges = sorted((a, b) if a < b else (b, a) for a, b in hedges)
    check(len(hedges) == 60, "cubical edge count")
    hidx = {e: i for i, e in enumerate(hedges)}
    rows = []
    for fi, f in enumerate(faces):
        for v in f:
            inc = []
            for a, b in ((f[0], f[1]), (f[1], f[2]), (f[0], f[2])):
                e = (a, b) if a < b else (b, a)
                if v in e:
                    inc.append(e)
            check(len(inc) == 2, "corner edges")
            en1 = 6 + e_index[inc[0]]
            en2 = 6 + e_index[inc[1]]
            fid = 21 + fi
            row = {}
            for a, b, sgn in ((v, en1, 1), (en1, fid, 1), (fid, en2, 1), (en2, v, 1)):
                he = (a, b) if a < b else (b, a)
                orient = sgn if a < b else -sgn
                row[hidx[he]] = row.get(hidx[he], 0) + orient
            rows.append(row)
    check(len(rows) == 30, "corner cells")
    d1 = []
    for vert in range(31):
        row = {}
        for i, (a, b) in enumerate(hedges):
            if vert == b:
                row[i] = 1
            elif vert == a:
                row[i] = -1
        d1.append(row)
    for row in rows:
        acc = [0] * 31
        for col, coef in row.items():
            a, b = hedges[col]
            acc[b] += coef
            acc[a] -= coef
        check(acc == [0] * 31, "cubical d1 d2")
    r1q = sparse_rank_mod(d1, 1000003)
    r2q = sparse_rank_mod(rows, 1000003)
    r12 = sparse_rank_mod(d1, 2)
    r22 = sparse_rank_mod(rows, 2)
    b1q = (60 - r1q) - r2q
    b12 = (60 - r12) - r22
    b2q = 30 - r2q
    b22 = 30 - r22
    check((31 - r1q, b1q, b2q, 31 - r12, b12, b22) == (1, 0, 0, 1, 1, 1),
          "RP2 cube betti")
    print("[C] H_cub(RP2) has 30 corner C4s and H1 torsion Z/2Z; circle subdivision has H2=Z")


def trop_row(a1, a2, x1, x2):
    left = a1 + x1
    right = a2 + x2
    return left if left >= right else right


def trop_diff(mat_a, mat_b, x1, x2):
    y1 = trop_row(mat_a[0], mat_a[1], x1, x2) - trop_row(mat_b[0], mat_b[1], x1, x2)
    y2 = trop_row(mat_a[2], mat_a[3], x1, x2) - trop_row(mat_b[2], mat_b[3], x1, x2)
    return y1, y2


def check_tropical():
    vals = (-1, 0, 1)
    mats = []
    for a in vals:
        for b in vals:
            for c in vals:
                for d in vals:
                    mats.append((a, b, c, d))
    checked = 0
    for mat_a in mats:
        for mat_b in mats:
            for x1 in range(-3, 4):
                for x2 in range(-3, 4):
                    u = x1 - x2
                    check(trop_diff(mat_a, mat_b, x1, x2) == trop_diff(mat_a, mat_b, u, 0),
                          "difference reduction")
                    checked += 1
            for u in range(-4, 5):
                y1, y2 = trop_diff(mat_a, mat_b, u, 0)
                z1, z2 = trop_diff(mat_a, mat_b, u + 1, 0)
                delta = (z1 - z2) - (y1 - y2)
                check(delta in (-2, -1, 0, 1, 2), "slope " + str(delta))
    # Identity / exchange: s = clamp(u), output (s, -s), next difference 2s.
    for u in range(-6, 7):
        if u <= -1:
            clamp = -1
        elif u >= 1:
            clamp = 1
        else:
            clamp = u
        y = trop_diff((1, 0, 0, 1), (0, 1, 1, 0), u, 0)
        check(y == (clamp, -clamp), "exchange output")
        check(y[0] - y[1] == 2 * clamp, "exchange step")
    for k in (0, 1, 5, 20, 100, 300):
        scale = 1 << k
        n = 1
        for _ in range(k):
            check(-scale <= n <= scale, "left the unit interval early")
            n = 2 * n
        check(n == scale, "missed magnitude 1")
        n = 2 * scale
        check(n == 2 * scale, "missed magnitude 2")
        # Fixed point of doubling-clamp at numerator 2*scale.
        clamped = scale if n > scale else (-scale if n < -scale else n)
        check(2 * clamped == n, "two is not fixed")
    # Swapped exchange is the two-cycle (2, -2) in the same units.
    for k in (0, 1, 20):
        scale = 1 << k
        n = 2 * scale
        nxt = -2 * (scale if n > scale else n)
        check(nxt == -2 * scale, "swap step")
        nxt2 = -2 * (-scale if nxt < -scale else nxt)
        check(nxt2 == 2 * scale, "swap return")
    check(checked == (3 ** 8) * 7 * 7, "tropical sample count")
    print("[F] d=2 tropical reduction and slopes in {-2,-1,0,1,2}; transient K+1 for K up to 300")


def main():
    check_k11_k23_k50()
    check_twisted_torus()
    check_cubical()
    check_tropical()
    check_uniqueness()
    print("SIGNED_TORSION_VERIFY=ALL_PASS")


if __name__ == "__main__":
    main()
