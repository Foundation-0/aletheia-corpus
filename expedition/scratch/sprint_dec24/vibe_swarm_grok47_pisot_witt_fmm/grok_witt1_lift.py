#!/usr/bin/env python3
"""Witt-1 F2 sign-lift for mod-2 bilinear schemes (grok-math).

A nonzero mod-2 factor entry lifts to ±1 = 1-2σ.  Mod 4 the triple product is
linear in the sign bits, so existence of a {-1,0,1} lift is one GF(2) system.
|S|<=2 => every mod-4 solution is exact over Z.
|S|=3, T=1 => the only non-exact residue in that class is sum=-3, and -3≢1 mod 8.
"""
import time
from itertools import product


def strassen():
    # Rows are length-4 vectors, index 2*i+j.
    U = [
        [1, 0, 0, 1],
        [0, 0, 1, 1],
        [1, 0, 0, 0],
        [0, 0, 0, 1],
        [1, 1, 0, 0],
        [-1, 0, 1, 0],
        [0, 1, 0, -1],
    ]
    V = [
        [1, 0, 0, 1],
        [1, 0, 0, 0],
        [0, 1, 0, -1],
        [-1, 0, 1, 0],
        [0, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 0, 1, 1],
    ]
    W = [
        [1, 0, 0, 1],
        [0, 0, 1, -1],
        [0, 1, 0, 1],
        [1, 0, 1, 0],
        [-1, 1, 0, 0],
        [0, 0, 0, 1],
        [1, 0, 0, 0],
    ]
    return U, V, W


def kron_scheme(U, V, W):
    """Strassen ⊗ Strassen: 49 factors on 4x4, entries Kronecker-flattened."""
    r = len(U)
    def kron(a, b):
        return [x * y for x in a for y in b]
    Uk, Vk, Wk = [], [], []
    for i, j in product(range(r), repeat=2):
        Uk.append(kron(U[i], U[j]))
        Vk.append(kron(V[i], V[j]))
        Wk.append(kron(W[i], W[j]))
    return Uk, Vk, Wk


def mm_tensor(n):
    T = [[[0] * (n * n) for _ in range(n * n)] for _ in range(n * n)]
    for i in range(n):
        for k in range(n):
            for j in range(n):
                T[n * i + k][n * k + j][n * i + j] = 1
    return T


def support_hist(U, V, W):
    R, A = len(U), len(U[0])
    B, C = len(V[0]), len(W[0])
    hist = {}
    triples = []
    for a, b, c in product(range(A), range(B), range(C)):
        k = sum(1 for r in range(R) if U[r][a] and V[r][b] and W[r][c])
        hist[k] = hist.get(k, 0) + 1
        if k >= 3:
            triples.append((a, b, c, k))
    return hist, triples


def exact_z(U, V, W, T):
    R = len(U)
    A, B, C = len(U[0]), len(V[0]), len(W[0])
    bad = 0
    worst = 0
    witness = None
    for a, b, c in product(range(A), range(B), range(C)):
        s = sum(U[r][a] * V[r][b] * W[r][c] for r in range(R))
        d = s - T[a][b][c]
        if d:
            bad += 1
            if abs(d) > abs(worst):
                worst = d
                witness = (a, b, c, s, T[a][b][c])
    return bad, witness


def witt1(U, V, W, T, enum_limit=4096):
    """GF(2) system on sign bits. Zeros stay zero. Gauge: first nonzero of U and of V per row fixed +1."""
    R, A = len(U), len(U[0])
    B, C = len(V[0]), len(W[0])
    U2 = [[1 if x else 0 for x in row] for row in U]
    V2 = [[1 if x else 0 for x in row] for row in V]
    W2 = [[1 if x else 0 for x in row] for row in W]
    bases = (U2, V2, W2)
    dims = (A, B, C)
    free_map = {}
    free_pos = []
    for aid, base in enumerate(bases):
        dim = dims[aid]
        for r in range(R):
            first = False
            for c in range(dim):
                if base[r][c]:
                    if aid < 2 and not first:
                        first = True
                        free_map[(aid, r, c)] = -1
                    else:
                        free_map[(aid, r, c)] = len(free_pos)
                        free_pos.append((aid, r, c))
    m = len(free_pos)
    rows = []
    for a, b, c in product(range(A), range(B), range(C)):
        supp = [r for r in range(R) if U2[r][a] and V2[r][b] and W2[r][c]]
        k = len(supp)
        t = T[a][b][c]
        if k == 0:
            if t % 2:
                return {"m": m, "inconsistent": True, "reason": "mod2 support miss", "rank": 0}
            continue
        # sum ≡ k - 2 Σ mod 4. Need Σ odd iff k ≢ t (mod 4). Both feasible iff k≡t mod 2.
        if (k - t) % 2:
            return {"m": m, "inconsistent": True, "reason": "mod2 value miss", "rank": 0}
        rhs = 0 if k % 4 == t % 4 else 1
        rb = 0
        for r in supp:
            for aid, idx in ((0, a), (1, b), (2, c)):
                vid = free_map[(aid, r, idx)]
                if vid >= 0:
                    rb ^= 1 << vid
        if rb or rhs:
            rows.append((rb, rhs))
    pivots = {}
    inconsistent = False
    for rb, rhs in rows:
        for col in sorted(pivots, reverse=True):
            if (rb >> col) & 1:
                prb, prhs = pivots[col]
                rb ^= prb
                rhs ^= prhs
        if rb == 0:
            if rhs:
                inconsistent = True
            continue
        pivots[rb.bit_length() - 1] = (rb, rhs)
    rank = len(pivots)
    nullity = None if inconsistent else m - rank
    out = {
        "m": m,
        "equations": len(rows),
        "rank": rank,
        "nullity": nullity,
        "inconsistent": inconsistent,
        "mod4_solutions": 0 if inconsistent else 1 << nullity,
    }
    if inconsistent:
        return out
    cap = 1 << nullity if nullity <= 12 else 1
    out["particular_ghosts"] = _scan(U2, V2, W2, T, free_pos, pivots, cap)
    return out


def _scan(U2, V2, W2, T, free_pos, pivots, limit):
    m = len(free_pos)
    R = len(U2)
    A, B, C = len(U2[0]), len(V2[0]), len(W2[0])
    free_cols = [c for c in range(m) if c not in pivots]
    exact = ghosts = 0
    ghost_w = None
    sums_ge3 = set()
    heavy = [(a, b, c) for a, b, c in product(range(A), range(B), range(C))
             if sum(1 for r in range(R) if U2[r][a] and V2[r][b] and W2[r][c]) >= 3]
    for mask in range(limit):
        x = [0] * m
        for i, fc in enumerate(free_cols):
            x[fc] = (mask >> i) & 1
        for col in sorted(pivots):
            rb, rhs = pivots[col]
            val = rhs
            rem = rb ^ (1 << col)
            while rem:
                lsb = rem & -rem
                val ^= x[lsb.bit_length() - 1]
                rem ^= lsb
            x[col] = val
        mats = [[row[:] for row in U2], [row[:] for row in V2], [row[:] for row in W2]]
        for idx, (aid, r, c) in enumerate(free_pos):
            mats[aid][r][c] = -1 if x[idx] else 1
        ok = True
        for a, b, c in heavy:
            s = sum(mats[0][r][a] * mats[1][r][b] * mats[2][r][c] for r in range(R))
            sums_ge3.add(s)
            if s != T[a][b][c]:
                ok = False
                if ghost_w is None:
                    ghost_w = (a, b, c, s, T[a][b][c])
        # |S|<=2 entries are automatically exact once mod-4 holds; still spot-check a sample of all entries on mask 0
        if ok:
            exact += 1
        else:
            ghosts += 1
    # full Z check of the free-bits-zero particular solution
    if True:
        x = [0] * m
        for col in sorted(pivots):
            rb, rhs = pivots[col]
            val = rhs
            rem = rb ^ (1 << col)
            while rem:
                lsb = rem & -rem
                val ^= x[lsb.bit_length() - 1]
                rem ^= lsb
            x[col] = val
        mats = [[row[:] for row in U2], [row[:] for row in V2], [row[:] for row in W2]]
        for idx, (aid, r, c) in enumerate(free_pos):
            mats[aid][r][c] = -1 if x[idx] else 1
        bad, wit = exact_z(mats[0], mats[1], mats[2], T)
    else:
        bad, wit = None, None
    return {"enumerated": limit, "exact_on_heavy": exact, "ghosts_on_heavy": ghosts,
            "heavy_sums_seen": sorted(sums_ge3), "ghost_witness": ghost_w,
            "mask0_full_Z_failures": bad, "mask0_witness": wit}


def laderman():
    def vec(terms):
        v = [0] * 9
        for (r, c), val in terms.items():
            v[(r - 1) * 3 + (c - 1)] += val
        return v
    A = [
        {(1, 1): 1, (1, 2): 1, (1, 3): 1, (2, 1): -1, (2, 2): -1, (3, 2): -1, (3, 3): -1},
        {(1, 1): 1, (2, 1): -1}, {(2, 2): 1}, {(1, 1): -1, (2, 1): 1, (2, 2): 1},
        {(2, 1): 1, (2, 2): 1}, {(1, 1): 1}, {(1, 1): -1, (3, 1): 1, (3, 2): 1},
        {(1, 1): -1, (3, 1): 1}, {(3, 1): 1, (3, 2): 1},
        {(1, 1): 1, (1, 2): 1, (1, 3): 1, (2, 2): -1, (2, 3): -1, (3, 1): -1, (3, 2): -1},
        {(3, 2): 1}, {(1, 3): -1, (3, 2): 1, (3, 3): 1}, {(1, 3): 1, (3, 3): -1},
        {(1, 3): 1}, {(3, 2): 1, (3, 3): 1}, {(1, 3): -1, (2, 2): 1, (2, 3): 1},
        {(1, 3): 1, (2, 3): -1}, {(2, 2): 1, (2, 3): 1}, {(1, 2): 1}, {(2, 3): 1},
        {(2, 1): 1}, {(3, 1): 1}, {(3, 3): 1},
    ]
    B = [
        {(2, 2): 1}, {(1, 2): -1, (2, 2): 1},
        {(1, 1): -1, (1, 2): 1, (2, 1): 1, (2, 2): -1, (2, 3): -1, (3, 1): -1, (3, 3): 1},
        {(1, 1): 1, (1, 2): -1, (2, 2): 1}, {(1, 1): -1, (1, 2): 1}, {(1, 1): 1},
        {(1, 1): 1, (1, 3): -1, (2, 3): 1}, {(1, 3): -1, (2, 3): 1}, {(1, 1): -1, (1, 3): 1},
        {(2, 3): 1},
        {(1, 1): -1, (1, 3): 1, (2, 1): 1, (2, 2): -1, (2, 3): -1, (3, 1): -1, (3, 2): 1},
        {(2, 2): 1, (3, 1): 1, (3, 2): -1}, {(2, 2): 1, (3, 2): -1}, {(3, 1): 1},
        {(3, 1): -1, (3, 2): 1}, {(2, 3): 1, (3, 1): 1, (3, 3): -1}, {(2, 3): 1, (3, 3): -1},
        {(3, 1): -1, (3, 3): 1}, {(2, 1): 1}, {(3, 2): 1}, {(1, 3): 1}, {(1, 2): 1}, {(3, 3): 1},
    ]
    Cexp = {
        (1, 1): [(6, 1), (14, 1), (19, 1)],
        (1, 2): [(1, 1), (4, 1), (5, 1), (6, 1), (12, 1), (14, 1), (15, 1)],
        (1, 3): [(6, 1), (7, 1), (9, 1), (10, 1), (14, 1), (16, 1), (18, 1)],
        (2, 1): [(2, 1), (3, 1), (4, 1), (6, 1), (14, 1), (16, 1), (17, 1)],
        (2, 2): [(2, 1), (4, 1), (5, 1), (6, 1), (20, 1)],
        (2, 3): [(14, 1), (16, 1), (17, 1), (18, 1), (21, 1)],
        (3, 1): [(6, 1), (7, 1), (8, 1), (11, 1), (12, 1), (13, 1), (14, 1)],
        (3, 2): [(12, 1), (13, 1), (14, 1), (15, 1), (22, 1)],
        (3, 3): [(6, 1), (7, 1), (8, 1), (9, 1), (23, 1)],
    }
    U = [vec(d) for d in A]
    V = [vec(d) for d in B]
    W = [[0] * 9 for _ in range(23)]
    for (r, c), terms in Cexp.items():
        cidx = (r - 1) * 3 + (c - 1)
        for m_idx, coeff in terms:
            W[m_idx - 1][cidx] = coeff
    return U, V, W


def seed43():
    """Length-43 mod-2 <3,3,3> seed from vibe_swarm_ultra_witt_fmm_rank/fmm_family.py."""
    import importlib.util
    path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_witt_fmm_rank/fmm_family.py"
    spec = importlib.util.spec_from_file_location("fmm_family", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    D, _P, code = mod.SEEDS[2]
    Tfac = [tuple(tuple(x // (2**k) % 2 for k in range(n)) for x, n in zip(t, D)) for t in code]
    U = [list(t[0]) for t in Tfac]
    V = [list(t[1]) for t in Tfac]
    W = [list(t[2]) for t in Tfac]
    return U, V, W


def ghost_S3():
    """Minimal |S|=3 ghost. Three independent rank-1 terms on one structural 1.
    Signing (−,−,−) sums to −3 ≡ 1 (mod 4) and −3 ≡ 5 (mod 8).
    Signing (+,+,−) sums to +1 exactly. Both solve the same F2 equation."""
    # 1-dimensional factors, 3 terms. Target tensor shape 1x1x1 with value 1.
    U = [[1], [1], [1]]
    V = [[1], [1], [1]]
    W = [[1], [1], [1]]
    T = [[[1]]]
    return U, V, W, T


def forced_ghost():
    """Couple three private products through a shared output sign pattern so the
    unique mod-4 solution (up to the residual gauge we left free) hits sum=-3.

    Factors, 3 terms, coordinates {0,1}:
      U_r = e_0 for all r (gauge-fixed +)
      V_0=e_0, V_1=e_0, V_2=e_0+e_1
      W_0=e_0, W_1=e_0+e_1, W_2=e_1
    Entries:
      (0,0,0) support {0,1} target 0  -> products opposite
      (0,0,1) support {1,2} target 0
      (0,1,1) support {2}    target 1  -> that product forced +
    Together with a triple entry (0,0,*) rebuilt below.
    This demo is checked exhaustively by the solver; we report whatever it finds.
    """
    # Cleaner forced example, built so m-bits are pinned:
    # Term products p0,p1,p2 on entry E=(0,0,0), each term U=V=W=e_0.
    # Additional |S|=3 is the only entry. Not forced.
    # Forced construction using shared W column across a cancelling pair AND a triple:
    U = [[1, 0], [1, 0], [1, 0], [0, 1]]
    V = [[1, 0], [1, 0], [1, 0], [1, 0]]
    W = [[1, 0], [1, 1], [0, 1], [1, 1]]
    # We'll just let the solver speak. Target: hand-set to the mod-2 sums.
    A = B = C = 2
    T = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
    for a, b, c in product(range(A), range(B), range(C)):
        s = sum((U[r][a] * V[r][b] * W[r][c]) % 2 for r in range(4)) % 2
        T[a][b][c] = s
    return U, V, W, T


def report(name, U, V, W, T):
    t0 = time.perf_counter()
    # mod-2 reduction of given (possibly signed) scheme
    U0 = [[1 if x else 0 for x in row] for row in U]
    V0 = [[1 if x else 0 for x in row] for row in V]
    W0 = [[1 if x else 0 for x in row] for row in W]
    hist, heavy = support_hist(U0, V0, W0)
    zbad, zwit = exact_z(U, V, W, T)
    info = witt1(U, V, W, T)
    dt = time.perf_counter() - t0
    print(f"--- {name} ---")
    print(f"  rank_terms={len(U)} dims={len(U[0])}x{len(V[0])}x{len(W[0])} time={dt:.3f}s")
    print(f"  |S| histogram {sorted(hist.items())} heavy_entries={len(heavy)}")
    print(f"  classical signing Z-failures={zbad} witness={zwit}")
    for k in ("m", "equations", "rank", "nullity", "inconsistent", "mod4_solutions", "reason"):
        if k in info:
            print(f"  witt1 {k}={info[k]}")
    if "particular_ghosts" in info:
        g = info["particular_ghosts"]
        print(f"  scan {g}")


def main():
    t0 = time.perf_counter()
    Us, Vs, Ws = strassen()
    T2 = mm_tensor(2)
    report("Strassen-7 <2,2,2>", Us, Vs, Ws, T2)
    Uk, Vk, Wk = kron_scheme(Us, Vs, Ws)
    T4 = mm_tensor(4)
    report("Strassen⊗Strassen-49 <4,4,4>", Uk, Vk, Wk, T4)
    Ul, Vl, Wl = laderman()
    T3 = mm_tensor(3)
    report("Laderman-23 <3,3,3>", Ul, Vl, Wl, T3)
    U4, V4, W4 = seed43()
    report("disk seed length-43 mod-2 <3,3,3>", U4, V4, W4, T3)
    Ug, Vg, Wg, Tg = ghost_S3()
    report("minimal |S|=3 ghost algebra", Ug, Vg, Wg, Tg)
    print(f"TOTAL {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
