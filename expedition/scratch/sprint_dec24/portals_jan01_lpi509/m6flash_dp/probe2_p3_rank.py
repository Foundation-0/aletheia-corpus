#!/usr/bin/env python3
"""probe2_p3_rank.py — M6-FLASH audit, Task 1a (continued):

(A) Exact verification of explicit M=2 witnesses for e_3 in A = K[B]/(B_i^2):
      M_K(3,7) <= 2 and M_K(3,8) <= 2 over ANY char-3 field K
      (witness coefficients lie in F_3).
    Witness a=7:  product1 = Neon a=6 block witness on B_1..B_6 (zero on B_7)
                  product2 = (2 B_7 + S) * S * S ,  S = B_1+..+B_6
    Witness a=8:  product1 = same a=6 witness (zero on B_7,B_8)
                  product2 = (2 B_7 + S)(2 B_8 + S) * S
      (identity: (2B_x+S)(2B_y+S)S = B_xB_yS + (B_x+B_y) e_2(S-vars) in char 3)
(B) Computational verification of the components of the analytical theorem
    "no M=1 clique of size >= 7 over ANY char-3 field":
      (i)   T(v,v,v) = 0 for all v (char 3);
      (ii)  rank of the linear map v |-> u(*)v is 3 iff all coords of u
            nonzero, else 2 (u != 0)  [brute force over F_3, sample over F_9];
      (iii) line-restriction identity: T(p+t1 d, p+t2 d, p+t3 d)
            = a0 + a1 e1(t) + a2 e2(t) + a3 e3(t)  (exact symbolic check);
      (iv) pinning computation: 3 independent normals determine a unique point.
(C) EXHAUSTIVE max-clique search for the M=2 form T^{ox2} on F_3^6
    (728 nonzero vectors; normalization by the block-monomial stabilizer
    subgroup of order 1152) => exact max a with M_{F_3}(3,a) = 2, hence exact
    M_{F_3}(3,9) and M_{F_3}(3,10) given lower bound 2 (theorem (B)) and
    upper bound 3 (pair-trick construction, verified in (A)).

All checks exact; 0 bare asserts.
"""

import sys, os, time
from itertools import combinations
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m6flash_dp_lib import (GF, make_F3, make_F9, check, CheckFailure, vec_index,
                            dot, cross3, perm3, T3, CliqueSearch)

OUT = []


def log(s):
    print(s, flush=True)
    OUT.append(s)


# ---------------------------------------------------------------------------
# (A) M=2 witnesses
# ---------------------------------------------------------------------------

def witness_vectors_a7():
    """Returns list of (product_index, var_index) -> vector in K^3 pairs:
    v^{(m)}_i for m in {1,2}, i in 1..7."""
    # product 1: Neon a=6 witness on vars 1..6, zero on var 7
    neon = [(0, 1, 1), (0, 1, 1), (2, 0, 1), (2, 0, 1), (2, 1, 0), (2, 1, 0)]
    p1 = [neon[i] if i < 6 else (0, 0, 0) for i in range(7)]
    # product 2: (2B_7+S)S S  =>  v^{(2)}_i = (1,1,1) for i<=6, v^{(2)}_7 = (2,0,0)
    p2 = [(1, 1, 1)] * 6 + [(2, 0, 0)]
    return [p1, p2]


def witness_vectors_a8():
    neon = [(0, 1, 1), (0, 1, 1), (2, 0, 1), (2, 0, 1), (2, 1, 0), (2, 1, 0)]
    p1 = [neon[i] if i < 6 else (0, 0, 0) for i in range(8)]
    # product 2: (2B_7+S)(2B_8+S)S => v^{(2)}_i=(1,1,1) i<=6; v_7=(2,1,1); v_8=(1,2,1)?
    # L1 = 2B_7 + S, L2 = 2B_8 + S, L3 = S
    # c_{1,7}=2, c_{1,8}=0, c_{1,i<=6}=1 ; c_{2,7}=0, c_{2,8}=2, c_{2,i<=6}=1 ;
    # c_{3,7}=0, c_{3,8}=0, c_{3,i<=6}=1
    p2 = []
    for i in range(8):
        if i < 6:
            p2.append((1, 1, 1))
        elif i == 6:
            p2.append((2, 0, 0))
        else:
            p2.append((0, 2, 0))
    return [p1, p2]


def verify_M2_witness(K, witnesses, a, label):
    """witnesses: list of M lists of a vectors (each in K^3).  Verify
    sum_m perm(v^{(m)}_i, v^{(m)}_j, v^{(m)}_k) = 1 for all triples."""
    M = len(witnesses)
    for (i, j, k) in combinations(range(a), 3):
        tot = 0
        for m in range(M):
            tot = K.add(tot, perm3(K, (witnesses[m][i], witnesses[m][j], witnesses[m][k])))
        check(tot == 1, f"{label}: triple {(i,j,k)} gives {tot} != 1")
    log(f"  {label}: all C({a},3)={len(list(combinations(range(a),3)))} triples verified exactly over K=|{K.q}|")


def probe_witnesses():
    log("=== PART A: explicit M=2 witnesses for a=7 and a=8 (any char-3 field) ===")
    for K, name in ((make_F3(), "F_3"), (make_F9(), "F_9")):
        w7 = witness_vectors_a7()
        w8 = witness_vectors_a8()
        # embed F_3 coefficient tuples into K (F_9 contains F_3 as prime field:
        # element codes 0,1,2 are the same)
        verify_M2_witness(K, w7, 7, f"M=2 witness a=7 over {name}")
        verify_M2_witness(K, w8, 8, f"M=2 witness a=8 over {name}")
    log("  => M_K(3,7) <= 2 and M_K(3,8) <= 2 over every char-3 field K")
    log("     (witness coefficients are in the prime field F_3).")
    # Also verify the pair-trick identity directly as operators on small dim:
    # (2B_x+S)(2B_y+S)S = B_xB_yS + (B_x+B_y)e_2(S-vars) in A, char 3.
    K = make_F3()
    log("  pair-trick identity check (operator level, a=8, dim=256):")
    verify_pair_trick_operator(K)
    # upper bound M(3,9) <= 3, M(3,10) <= 3 via sequential pair trick:
    log("  sequential pair-trick gives M_K(3,9) <= 3, M_K(3,10) <= 3 (construction")
    log("  e_3([a+2]) = e_3([a]) + (2B_{a+1}+S_a)(2B_{a+2}+S_a)S_a, verified below)")
    verify_pair_trick_seq(K)


def build_B(K, a, p):
    """Bit-raise operators B_i on 2^a states over F_p (matrix as list of lists)."""
    dim = 1 << a
    Bs = []
    for i in range(a):
        M = [[0] * dim for _ in range(dim)]
        for mask in range(dim):
            if not (mask & (1 << i)):
                M[mask | (1 << i)][mask] = 1
        Bs.append(M)
    return Bs


def mat_mul(A, B, p):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]


def mat_add(A, B, p):
    n = len(A)
    return [[(A[i][j] + B[i][j]) % p for j in range(n)] for i in range(n)]


def mat_scale(A, c, p):
    n = len(A)
    return [[(c * A[i][j]) % p for j in range(n)] for i in range(n)]


def verify_pair_trick_operator(K):
    """Verify (2B_7+S)(2B_8+S)S = B_7B_8S + (B_7+B_8)e_2(B_1..B_6) as 256x256
    matrices over F_3 (a=8)."""
    p = 3
    a = 8
    Bs = build_B(K, a, p)
    dim = 1 << a
    S = [[0] * dim for _ in range(dim)]
    for i in range(6):
        S = mat_add(S, Bs[i], p)
    two = 2 % p
    L1 = mat_add(mat_scale(Bs[6], two, p), S, p)
    L2 = mat_add(mat_scale(Bs[7], two, p), S, p)
    lhs = mat_mul(mat_mul(L1, L2, p), S, p)
    # RHS: B7B8S + (B7+B8) e_2(B1..B6)
    e2 = [[0] * dim for _ in range(dim)]
    for i in range(6):
        for j in range(i + 1, 6):
            e2 = mat_add(e2, mat_mul(Bs[i], Bs[j], p), p)
    B7B8S = mat_mul(mat_mul(Bs[6], Bs[7], p), S, p)
    B78 = mat_add(Bs[6], Bs[7], p)
    rhs = mat_add(B7B8S, mat_mul(B78, e2, p), p)
    check(lhs == rhs, "pair-trick operator identity FAILED")
    log("    (2B_7+S)(2B_8+S)S == B_7B_8S + (B_7+B_8)e_2([6])  as 256x256 matrices over F_3: VERIFIED")
    # and e_3([8]) = e_3([6]) + that:
    e3_6 = [[0] * dim for _ in range(dim)]
    for i, j, k in combinations(range(6), 3):
        e3_6 = mat_add(e3_6, mat_mul(mat_mul(Bs[i], Bs[j], p), Bs[k], p), p)
    e3_8 = [[0] * dim for _ in range(dim)]
    for i, j, k in combinations(range(8), 3):
        e3_8 = mat_add(e3_8, mat_mul(mat_mul(Bs[i], Bs[j], p), Bs[k], p), p)
    check(mat_add(e3_6, lhs, p) == e3_8, "e_3([8]) = e_3([6]) + pairtrick FAILED")
    log("    e_3([8]) == e_3([6]) + (2B_7+S)(2B_8+S)S  as operators: VERIFIED")


def verify_pair_trick_seq(K):
    """Verify e_3([a+2]) = e_3([a]) + (2B_{a+1}+S_a)(2B_{a+2}+S_a)S_a for
a = 6,7,8 (dims 256, 512, 1024 — use a=6,7 only for speed; a=8 dim 1024 ok)."""
    p = 3
    for a in (6, 7):
        dim = 1 << (a + 2)
        Bs = build_B(K, a + 2, p)
        S = [[0] * dim for _ in range(dim)]
        for i in range(a):
            S = mat_add(S, Bs[i], p)
        L1 = mat_add(mat_scale(Bs[a], 2, p), S, p)
        L2 = mat_add(mat_scale(Bs[a + 1], 2, p), S, p)
        ptrick = mat_mul(mat_mul(L1, L2, p), S, p)
        e3_a = [[0] * dim for _ in range(dim)]
        for i, j, k in combinations(range(a), 3):
            e3_a = mat_add(e3_a, mat_mul(mat_mul(Bs[i], Bs[j], p), Bs[k], p), p)
        e3_full = [[0] * dim for _ in range(dim)]
        for i, j, k in combinations(range(a + 2), 3):
            e3_full = mat_add(e3_full, mat_mul(mat_mul(Bs[i], Bs[j], p), Bs[k], p), p)
        check(mat_add(e3_a, ptrick, p) == e3_full, f"seq pair-trick a={a} FAILED")
        log(f"    e_3([{a+2}]) == e_3([{a}]) + (2B_{a+1}+S)(2B_{a+2}+S)S  (dim {dim}): VERIFIED")


# ---------------------------------------------------------------------------
# (B) theorem component checks
# ---------------------------------------------------------------------------

def rank_mod(M, p):
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        r += 1
    return r


def probe_theorem_components():
    log("=== PART B: computational verification of theorem components ===")
    K = make_F3()
    # (i) T(v,v,v) = 0 for all v in F_3^3 (and F_9^3)
    for KK, name in ((make_F3(), "F_3"), (make_F9(), "F_9")):
        vecs, idx = vec_index(KK, 3)
        bad = [v for v in vecs if T3(KK, v, v, v) != 0]
        check(not bad, f"T(v,v,v) != 0 for some v over {name}: {bad[:3]}")
        log(f"  (i) T(v,v,v) == 0 for all {KK.q**3} vectors v over {name}: VERIFIED")
    # (ii) rank of v |-> u(*)v  (matrix B_u with rows (0,u3,u2),(u3,0,u1),(u2,u1,0))
    for KK, name in ((make_F3(), "F_3"), (make_F9(), "F_9")):
        vecs, idx = vec_index(KK, 3)
        p = KK.p
        cnt = Counter()
        for u in vecs:
            if all(x == 0 for x in u):
                continue
            # matrix of the linear map v |-> u (*) v over the prime field:
            # work over F_p by decoding? For F_9 the map is F_9-linear; rank over
            # F_9 == rank over F_3 of the 6x6 real representation.  Simpler:
            # compute rank over KK directly with KK arithmetic.
            M = [[0, u[2], u[1]], [u[2], 0, u[0]], [u[1], u[0], 0]]
            # rank over KK via Gaussian elimination with KK ops
            r = rank_over_KK(KK, M)
            allnonzero = all(x != 0 for x in u)
            cnt[(r, allnonzero)] += 1
            if allnonzero:
                check(r == 3, f"rank {r} != 3 for u={u} with all coords nonzero over {name}")
            else:
                check(r == 2, f"rank {r} != 2 for u={u} with a zero coord over {name}")
        log(f"  (ii) rank(v |-> u(*)v) over {name}: " +
            ", ".join(f"rank {r} (all-coords-nonzero={an}): {c} vectors" for (r, an), c in sorted(cnt.items())))
        log(f"      => rank 3 iff all coords of u nonzero, else rank 2 (u!=0): VERIFIED over {name}")
    # (iii) line-restriction identity, exact symbolic check over F_3 with
    # random p, d and all t-triples
    import random
    rnd = random.Random(999)
    K3 = make_F3()
    vecs, idx = vec_index(K3, 3)
    for trial in range(200):
        p = vecs[rnd.randrange(len(vecs))]
        d = vecs[rnd.randrange(len(vecs))]
        if all(x == 0 for x in d):
            continue
        # compute a0..a3 from basis evaluations
        def P(t1, t2, t3):
            def addt(t):
                return tuple(K3.add(p[i], K3.mul(t, d[i])) for i in range(3))
            return T3(K3, addt(t1), addt(t2), addt(t3))
        a0 = P(0, 0, 0)
        a1 = K3.sub(P(1, 0, 0), a0)
        a2 = K3.sub(K3.sub(P(1, 1, 0), a0), K3.add(a1, a1))
        a3 = K3.sub(K3.sub(K3.sub(P(1, 1, 1), a0), K3.mul(a1, 3 % 3)), K3.mul(a2, 3 % 3))
        # note 3=0 in char 3, so e1(1,1,1)=3=0, e2=3=0: P(1,1,1)=a0+a3
        a3 = K3.sub(P(1, 1, 1), a0)
        ok = True
        for t1 in range(3):
            for t2 in range(3):
                for t3 in range(3):
                    e1 = (t1 + t2 + t3) % 3
                    e2 = (t1 * t2 + t1 * t3 + t2 * t3) % 3
                    e3 = (t1 * t2 * t3) % 3
                    rhs = K3.add(K3.add(K3.add(a0, K3.mul(a1, e1)), K3.mul(a2, e2)), K3.mul(a3, e3))
                    if P(t1, t2, t3) != rhs:
                        ok = False
        check(ok, f"line identity failed at trial {trial}")
    log("  (iii) T(p+t1 d, p+t2 d, p+t3 d) == a0 + a1 e1(t) + a2 e2(t) + a3 e3(t)")
    log("       for 200 random (p,d) over F_3 and all 27 t-triples: VERIFIED")
    # (iv) pinning: 3 independent normals => unique solution of v.n = 1
    import random
    rnd = random.Random(77)
    checked = 0
    for _ in range(500):
        ns = [vecs[rnd.randrange(len(vecs))] for _ in range(3)]
        M = [list(n) for n in ns]
        if rank_mod([[x % 3 for x in row] for row in M], 3) < 3:
            continue
        # solve v . n_i = 1 over F_3
        sols = [v for v in vecs if all(dot(K3, v, n) == 1 for n in ns)]
        check(len(sols) == 1, f"pinning: expected unique solution, got {len(sols)}")
        checked += 1
    log(f"  (iv) pinning: {checked} random independent normal-triples each give a")
    log("       UNIQUE point v with v.n_i = 1 over F_3: VERIFIED")


def rank_over_KK(KK, M):
    A = [row[:] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = KK.inv(A[r][c])
        A[r] = [KK.mul(x, inv) for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [KK.sub(A[i][j], KK.mul(f, A[r][j])) for j in range(n)]
        r += 1
    return r


# ---------------------------------------------------------------------------
# (C) exhaustive max clique for T^{ox2} on F_3^6
# ---------------------------------------------------------------------------

def T2(K, u, v, w):
    return K.add(perm3(K, (u[0:3], v[0:3], w[0:3])),
                 perm3(K, (u[3:6], v[3:6], w[3:6])))


def pairfunc2(K, u, v):
    c1 = cross3(K, u[0:3], v[0:3])
    c2 = cross3(K, u[3:6], v[3:6])
    return c1 + c2


def mat_mul_vec6(K, g, v):
    """g: 6x6 block matrix [[g1,0],[0,g2]] given as (g1,g2) 3x3 each, or swap."""
    kind, g1, g2 = g
    if kind == "block":
        return tuple(mat_mul_vec3(K, g1, v[0:3])) + tuple(mat_mul_vec3(K, g2, v[3:6]))
    else:  # swap blocks
        return tuple(v[3:6]) + tuple(v[0:3])


def mat_mul_vec3(K, g, v):
    return tuple(K.add(K.add(K.mul(g[i][0], v[0]), K.mul(g[i][1], v[1])),
                       K.mul(g[i][2], v[2])) for i in range(3))


def stabilizer_T_F3():
    """Stab(T) over F_3 (order 24), from probe1 brute force (recomputed)."""
    K = make_F3()
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    triples = [(i, j, k) for i in range(3) for j in range(i, 3) for k in range(j, 3)]
    Tbas = {(i, j, k): T3(K, basis[i], basis[j], basis[k]) for (i, j, k) in triples}
    stab = []
    elems = list(range(3))
    for a in elems:
        for b in elems:
            for c in elems:
                for d in elems:
                    for e in elems:
                        for f in elems:
                            for g_ in elems:
                                for h in elems:
                                    for i_ in elems:
                                        M = [[a, b, c], [d, e, f], [g_, h, i_]]
                                        # det over F_3
                                        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                                               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                                               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % 3
                                        if det == 0:
                                            continue
                                        imgs = [mat_mul_vec3(K, M, basis[t]) for t in range(3)]
                                        ok = True
                                        for (i, j, k) in triples:
                                            t = T3(K, imgs[i], imgs[j], imgs[k])
                                            if t != Tbas[(i, j, k)]:
                                                ok = False
                                                break
                                        if ok:
                                            stab.append(M)
    return stab


def orbits6(K, group, vectors):
    seen = set()
    orbits = []
    for v in vectors:
        if v in seen:
            continue
        orb = set()
        stack = [v]
        while stack:
            x = stack.pop()
            if x in orb:
                continue
            orb.add(x)
            for g in group:
                y = mat_mul_vec6(K, g, x)
                if y not in orb:
                    stack.append(y)
        seen |= orb
        orbits.append(sorted(orb))
    return orbits


def _worker_T2(args):
    rep, stab = args
    K = make_F3()
    vecs, idx = vec_index(K, 6)
    zero = tuple([0] * 6)
    order = [rep] + [v for v in vecs if v != rep and v != zero] + [zero]
    cs = CliqueSearch(K, 6, lambda u, v: pairfunc2(K, u, v), order=order,
                      tfun=lambda u, v, w: T2(K, u, v, w))
    best, nodes = cs.search(first_choices=[0])
    return (rep, len(best), [cs.vecs[i] for i in best], nodes)


def probe_T2_max():
    log("=== PART C: exhaustive max clique for T^{ox2} on F_3^6 (M=2 form) ===")
    K = make_F3()
    t0 = time.time()
    stab3 = stabilizer_T_F3()
    log(f"  |Stab(T) over F_3| = {len(stab3)}")
    # block group: (g1,g2) in Stab x Stab, plus block swap
    group = [("block", g1, g2) for g1 in stab3 for g2 in stab3] + [("swap", None, None)]
    log(f"  normalization subgroup order = {len(group)} (block-diag Stab x Stab + swap)")
    vecs, idx = vec_index(K, 6)
    nzvecs = [v for v in vecs if any(x != 0 for x in v)]
    log(f"  nonzero vectors in F_3^6: {len(nzvecs)}")
    orbs = orbits6(K, group, nzvecs)
    log(f"  orbits of subgroup on F_3^6\\0: {len(orbs)} (sizes {sorted(len(o) for o in orbs)})"
        f"  [{time.time()-t0:.1f}s]")
    reps = [o[0] for o in orbs]
    log(f"  running normalized exhaustive DFS from {len(reps)} reps (multiprocess)...")
    t0 = time.time()
    import multiprocessing as mp
    ctx = mp.get_context("fork")
    results = []
    with ctx.Pool(min(16, len(reps))) as pool:
        for res in pool.imap_unordered(_worker_T2, [(r, stab3) for r in reps]):
            results.append(res)
            log(f"    rep {res[0]}: max clique containing rep = {res[1]} (nodes={res[3]})")
    gmax = max(r[1] for r in results)
    log(f"  GLOBAL max clique size for T^{{ox2}} over F_3^6: {gmax}  [{time.time()-t0:.1f}s]")
    for r in results:
        if r[1] == gmax:
            log(f"  max witness: {r[2]}")
            cs = CliqueSearch(K, 6, lambda u, v: pairfunc2(K, u, v),
                              tfun=lambda u, v, w: T2(K, u, v, w))
            idxs = [cs.idx[v] for v in r[2]]
            cs.verify_clique(idxs)
            log("    witness verified exactly (all triples T^{ox2} = 1)")
            break
    log(f"  => max a with M_{{F_3}}(3,a) = 2 is exactly {gmax}")
    log(f"     M_{{F_3}}(3,9) = {'2' if gmax >= 9 else '3 (since <=3 by pair-trick and >=2 by theorem)'}")
    log(f"     M_{{F_3}}(3,10) = {'2' if gmax >= 10 else '3'}")
    return gmax


# ---------------------------------------------------------------------------

def main():
    log("M6-FLASH probe2: M=2 witnesses + theorem components + T^{ox2} max clique over F_3")
    log(f"python {sys.version}")
    probe_witnesses()
    probe_theorem_components()
    gmax = probe_T2_max()
    log("=== probe2 DONE ===")
    log(f"SUMMARY: max clique T^{{ox2}}/F_3^6 = {gmax}")


if __name__ == "__main__":
    main()
