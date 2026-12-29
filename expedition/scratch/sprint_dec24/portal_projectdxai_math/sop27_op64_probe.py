#!/usr/bin/env python3
"""SOP-27 probe for Paper XXV Open Problem 6.4(1) [compiled numbering: 6.5(1)].

Exact F_p arithmetic only (python ints). No numpy, no GPU.
For simple vector configurations S (m vectors, rank R) we compute
  b_k^*(S) = m - dim span{circuit vectors of circuits of rank <= k}
  Phi_U(S;u0) = sum_{k=1}^{R-1} max(0, u0 - b_k^*)
  d_cl(M)  = max size of an independent flat (claw number)
and test the balanced conclusion of Paper XXV Thm 6.4 under the natural
dictionary phi := Phi_U(S;2r), R = r_U = r, m = 3r, s_1 := d_cl(M) + j.
Also sanity-checks Paper XXV Thm 4.1(2) (2b_k^* <= m+s, b_k^* <= s+floor(m/3)
for k >= s+1) and the ceiling b_k^* >= R, b_1^* = m.
"""
import itertools, random, sys, json

def rank_mod(rows, p):
    rows = [list(r) for r in rows]
    if not rows:
        return 0
    n = len(rows[0]); rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        rows[rk] = [(x * inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def kernel_vec(cols, p):
    """1-dim kernel of matrix whose columns are `cols` (a circuit): return coeffs."""
    R = len(cols[0]); n = len(cols)
    M = [[cols[j][i] % p for j in range(n)] for i in range(R)]
    # rref
    piv_cols = []; rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, R) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) % p for x in M[rk]]
        for i in range(R):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rk])]
        piv_cols.append(c); rk += 1
    free = [c for c in range(n) if c not in piv_cols]
    assert len(free) == 1, "not a circuit"
    f = free[0]; v = [0] * n; v[f] = 1
    for i, c in enumerate(piv_cols):
        v[c] = (-M[i][f]) % p
    assert all(v), "circuit vector must have full support"
    return v

def analyse(S, p):
    m = len(S); idx = range(m)
    R = rank_mod(S, p)
    rk = {}
    def r_(A):
        if A not in rk:
            rk[A] = rank_mod([S[i] for i in A], p) if A else 0
        return rk[A]
    # circuits by size
    circ_vecs = {}  # k(rank) -> list of length-m vectors
    for size in range(3, R + 2):  # simple => no circuits of size <=2
        for A in itertools.combinations(idx, size):
            if r_(A) != size - 1:
                continue
            if any(r_(B) != size - 1 for B in itertools.combinations(A, size - 1)):
                continue
            v = kernel_vec([S[i] for i in A], p)
            full = [0] * m
            for j, i in enumerate(A):
                full[i] = v[j]
            circ_vecs.setdefault(size - 1, []).append(full)
    bstar = {}
    acc = []
    for k in range(1, R + 1):
        acc += circ_vecs.get(k, [])
        bstar[k] = m - rank_mod(acc, p)
    # claw number
    def closed(A):
        rA = r_(A)
        return all(r_(tuple(sorted(A + (e,)))) > rA for e in idx if e not in A)
    dcl = 0
    for size in range(1, R + 1):
        found = False
        for A in itertools.combinations(idx, size):
            if r_(A) == size and closed(A):
                found = True; break
        if found:
            dcl = size
    return R, bstar, dcl

def phi_U(bstar, R, u0):
    return sum(max(0, u0 - bstar[k]) for k in range(1, R))

def proj_points(n, p):
    pts = []
    for v in itertools.product(range(p), repeat=n):
        if any(v):
            lead = next(x for x in v if x)
            if lead == 1:
                pts.append(list(v))
    return pts

def run():
    random.seed(20261228)
    out = {"instances": 0, "sanity_fail": 0, "by_r": {}}
    worst = {}
    families = []
    # r=2: U_{2,6} over F_7 ; r=3: all 9-subsets of PG(2,3), random 9-subsets PG(2,5)
    # r=4: all 12-subsets of PG(3,2); random 12-subsets of PG(3,3)
    # r=5: random 15-subsets of PG(4,2), PG(4,3)
    plan = [(2, 7, None, 300), (3, 3, "all", None), (3, 5, None, 400),
            (4, 2, "all", None), (4, 3, None, 250), (5, 2, None, 120), (5, 3, None, 60)]
    for r, p, mode, N in plan:
        pts = proj_points(r, p); m = 3 * r
        if mode == "all":
            subsets = itertools.combinations(range(len(pts)), m)
        else:
            subsets = (tuple(sorted(random.sample(range(len(pts)), m))) for _ in range(N))
        seen = set()
        for sub in subsets:
            if sub in seen:
                continue
            seen.add(sub)
            S = [pts[i] for i in sub]
            R, bstar, s = analyse(S, p)
            if R != r:
                continue
            out["instances"] += 1
            u0 = 2 * r
            phi = phi_U(bstar, R, u0)
            # sanity: Paper XXV Thm 4.1(2) and ceiling
            ok = bstar[1] == m and all(bstar[k] >= R for k in bstar)
            for k in range(s + 1, R + 1):
                ok &= 2 * bstar[k] <= m + s and bstar[k] <= s + m // 3 and bstar[k] ** 2 + s * bstar[k] <= 2 * m * s
            ceiling = max(0, u0 - m) + (R - 2) * max(0, u0 - R)
            ok &= phi <= ceiling
            if not ok:
                out["sanity_fail"] += 1
            key = (r, p)
            d = out["by_r"].setdefault(f"r={r},F_{p}", {"n": 0, "viol_j0": 0, "viol_j1": 0, "viol_j2": 0,
                                                        "min_margin_j0": None, "min_margin_j1": None,
                                                        "s_hist": {}, "phi_hist": {}})
            d["n"] += 1
            d["s_hist"][s] = d["s_hist"].get(s, 0) + 1
            d["phi_hist"][phi] = d["phi_hist"].get(phi, 0) + 1
            for j in (0, 1, 2):
                marg = phi - r * max(0, r - s - j)
                if marg < 0:
                    d[f"viol_j{j}"] += 1
                if j < 2:
                    mk = f"min_margin_j{j}"
                    if d[mk] is None or marg < d[mk][0]:
                        d[mk] = (marg, s, phi, [bstar[k] for k in range(1, R + 1)], sub if len(families) < 0 else None)
            # required s_1 so that phi >= r(r - s_1)
            req = r - phi // r if phi % r == 0 else r - phi // r
            if (r, p) not in worst or (req - s) > worst[(r, p)][0]:
                worst[(r, p)] = (req - s, s, phi, [bstar[k] for k in range(1, R + 1)], [pts[i] for i in sub])
    out["worst_required_minus_dcl"] = {f"r={k[0]},F_{k[1]}": v[:4] for k, v in worst.items()}
    out["worst_witness_vectors"] = {f"r={k[0]},F_{k[1]}": v[4] for k, v in worst.items()}
    print(json.dumps(out, indent=1, default=str))

if __name__ == "__main__":
    run()
