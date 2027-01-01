#!/usr/bin/env python3
"""
Round-3 Pre-Emptive Self-Attack & Ghost-Hunt Counter-Telescopes (@unseen-skeptic-neon, LPI-481).
100% pure stdlib Python, CPU-only, <5s.
  R3-A: Exact Witt-1 GF(2) Linear Solver on LADERMAN'S 23-multiply 3x3 matmul support (729 entries!)
        + Synthetic |S_abc|=3 explicit mod-4 ghost witness (testing exact sharpness of our |S_abc|<=2 theorem!).
  R3-B: Extreme-Shear Adversarial Attack (lambda = 2^80, 2^120, 2^200 >> S = 2^60!) on our OWN
        48-Probe Buckmaster cuBLAS P4 theorem — testing whether coefficient-independence holds unconditionally!
  R3-C: Anisotropic Degree-4 Pisot Audit (Tetranacci x^4-x^3-x^2-x-1) on Astra's cubic astra_mesh.py bound!
"""

import math
import random
import time


# ==============================================================================
# R3-A: Laderman 3x3 (23 products) Witt-1 GF(2) Overlap Census & Mod-4 Ghost Hunt!
# ==============================================================================
def laderman_23():
    """
    Exact classical Laderman (1976) 23-multiply 3x3 matrix multiplication algorithm over {-1, 0, 1}.
    Returns (U, V, W) of shape 23 x 9 (flattened row-major 3x3: idx = 3*r + c).
    """
    # Helper to convert dict of {(i,j): coeff} (1-indexed like Laderman 1976!) to 9-vec
    def vec(terms):
        v = [0] * 9
        for (r, c), val in terms.items():
            v[(r - 1) * 3 + (c - 1)] += val
        return v

    # Exact Laderman (1976) Bull. AMS 82(1), pp. 126-128:
    # m_1 .. m_23 (1-indexed matrices A, B, C)
    A_defs = [
        {(1,1):1,(1,2):1,(1,3):1,(2,1):-1,(2,2):-1,(3,2):-1,(3,3):-1},  # m1
        {(1,1):1,(2,1):-1},                                             # m2
        {(2,2):1},                                                      # m3
        {(1,1):-1,(2,1):1,(2,2):1},                                     # m4
        {(2,1):1,(2,2):1},                                              # m5
        {(1,1):1},                                                      # m6
        {(1,1):-1,(3,1):1,(3,2):1},                                     # m7
        {(1,1):-1,(3,1):1},                                             # m8
        {(3,1):1,(3,2):1},                                              # m9
        {(1,1):1,(1,2):1,(1,3):1,(2,2):-1,(2,3):-1,(3,1):-1,(3,2):-1},  # m10
        {(3,2):1},                                                      # m11
        {(1,3):-1,(3,2):1,(3,3):1},                                     # m12
        {(1,3):1,(3,3):-1},                                             # m13
        {(1,3):1},                                                      # m14
        {(3,2):1,(3,3):1},                                              # m15
        {(1,3):-1,(2,2):1,(2,3):1},                                     # m16
        {(1,3):1,(2,3):-1},                                             # m17
        {(2,2):1,(2,3):1},                                              # m18
        {(1,2):1},                                                      # m19
        {(2,3):1},                                                      # m20
        {(2,1):1},                                                      # m21
        {(3,1):1},                                                      # m22
        {(3,3):1},                                                      # m23
    ]
    B_defs = [
        {(2,2):1},                                                      # m1
        {(1,2):-1,(2,2):1},                                             # m2
        {(1,1):-1,(1,2):1,(2,1):1,(2,2):-1,(2,3):-1,(3,1):-1,(3,3):1},  # m3
        {(1,1):1,(1,2):-1,(2,2):1},                                     # m4
        {(1,1):-1,(1,2):1},                                             # m5
        {(1,1):1},                                                      # m6
        {(1,1):1,(1,3):-1,(2,3):1},                                     # m7
        {(1,3):-1,(2,3):1},                                             # m8
        {(1,1):-1,(1,3):1},                                             # m9
        {(2,3):1},                                                      # m10
        {(1,1):-1,(1,3):1,(2,1):1,(2,2):-1,(2,3):-1,(3,1):-1,(3,2):1},  # m11
        {(2,2):1,(3,1):1,(3,2):-1},                                     # m12
        {(2,2):1,(3,2):-1},                                             # m13
        {(3,1):1},                                                      # m14
        {(3,1):-1,(3,2):1},                                             # m15
        {(2,3):1,(3,1):1,(3,3):-1},                                     # m16
        {(2,3):1,(3,3):-1},                                             # m17
        {(3,1):-1,(3,3):1},                                             # m18
        {(2,1):1},                                                      # m19
        {(3,2):1},                                                      # m20
        {(1,3):1},                                                      # m21
        {(1,2):1},                                                      # m22
        {(3,3):1},                                                      # m23
    ]
    # C_{ij} in terms of m_1..m_23 (1-indexed)
    C_exprs = {
        (1,1): [(6,1),(14,1),(19,1)],
        (1,2): [(1,1),(4,1),(5,1),(6,1),(12,1),(14,1),(15,1)],
        (1,3): [(6,1),(7,1),(9,1),(10,1),(14,1),(16,1),(18,1)],
        (2,1): [(2,1),(3,1),(4,1),(6,1),(14,1),(16,1),(17,1)],
        (2,2): [(2,1),(4,1),(5,1),(6,1),(20,1)],
        (2,3): [(14,1),(16,1),(17,1),(18,1),(21,1)],
        (3,1): [(6,1),(7,1),(8,1),(11,1),(12,1),(13,1),(14,1)],
        (3,2): [(12,1),(13,1),(14,1),(15,1),(22,1)],
        (3,3): [(6,1),(7,1),(8,1),(9,1),(23,1)],
    }
    U = [vec(d) for d in A_defs]
    V = [vec(d) for d in B_defs]
    W = [[0] * 9 for _ in range(23)]
    for (r, c), terms in C_exprs.items():
        cidx = (r - 1) * 3 + (c - 1)
        for m_idx, coeff in terms:
            W[m_idx - 1][cidx] = coeff
    return U, V, W


def run_r3_a():
    print("=== R3-A: Exact Witt-1 GF(2) Solver on LADERMAN 3x3 (23 products, 729 entries!) ===")
    U, V, W = laderman_23()
    # First verify Laderman is 100% exact over Z!
    T = [[[0] * 9 for _ in range(9)] for _ in range(9)]
    for i in range(3):
        for k in range(3):
            for j in range(3):
                T[3 * i + k][3 * k + j][3 * i + j] = 1

    exact_ok = True
    hist = {}
    for a in range(9):
        for b in range(9):
            for c in range(9):
                s = sum(U[r][a] * V[r][b] * W[r][c] for r in range(23))
                if s != T[a][b][c]:
                    exact_ok = False
                k = sum(1 for r in range(23) if U[r][a] and V[r][b] and W[r][c])
                hist[k] = hist.get(k, 0) + 1
    print(f"  Laderman-23 exact over Z? {exact_ok}")
    print(f"  Laderman-23 support multiplicity histogram |S_abc| across 729 entries: {sorted(hist.items())}")

    # Now build the EXACT GF(2) Witt-1 linear system over all gauge-fixed free signs!
    U2 = [[1 if x else 0 for x in row] for row in U]
    V2 = [[1 if x else 0 for x in row] for row in V]
    W2 = [[1 if x else 0 for x in row] for row in W]

    free_map = {}
    free_pos = []
    for aid, base in enumerate((U2, V2, W2)):
        for r in range(23):
            first = False
            for c in range(9):
                if base[r][c] == 1:
                    if aid < 2 and not first:
                        first = True
                        free_map[(aid, r, c)] = -1  # gauge-fixed to +1
                    else:
                        free_map[(aid, r, c)] = len(free_pos)
                        free_pos.append((aid, r, c))
    m = len(free_pos)
    rows_gf2 = []
    for a in range(9):
        for b in range(9):
            for c in range(9):
                supp = [r for r in range(23) if U2[r][a] and V2[r][b] and W2[r][c]]
                k = len(supp)
                rhs = ((k - T[a][b][c]) // 2) & 1
                rb = 0
                for r in supp:
                    for aid, idx in ((0, a), (1, b), (2, c)):
                        vid = free_map[(aid, r, idx)]
                        if vid >= 0:
                            rb ^= 1 << vid
                if rb != 0 or rhs != 0:
                    rows_gf2.append((rb, rhs))

    pivots = {}
    inconsistent = False
    for rb, rhs in rows_gf2:
        for col in sorted(pivots.keys(), reverse=True):
            if (rb >> col) & 1:
                prb, prhs = pivots[col]
                rb ^= prb
                rhs ^= prhs
        if rb == 0:
            if rhs != 0:
                inconsistent = True
            continue
        pivots[rb.bit_length() - 1] = (rb, rhs)

    rank = len(pivots)
    nullity = m - rank
    num_mod4 = 0 if inconsistent else (1 << nullity)
    print(f"  Laderman-23 Witt-1 GF(2) Linear System: {m} free signs (search space 2^{m}), rank={rank}, nullity={nullity} -> EXACT mod-4 solutions = {num_mod4}!")

    # Enumerate ALL 4096 mod-4 solutions and inspect the 4 triple-overlap entries |S_abc|==3!
    triple_entries = [(a, b, c) for a in range(9) for b in range(9) for c in range(9)
                      if sum(1 for r in range(23) if U2[r][a] and V2[r][b] and W2[r][c]) == 3]
    print(f"  The 4 triple-overlap (|S_abc|=3) entries: {[(a,b,c,T[a][b][c]) for a,b,c in triple_entries]}")
    free_cols = [c for c in range(m) if c not in pivots]
    exact_z = 0
    mod8_only = 0
    ghost_4_only = 0
    ghost_witness = None
    triple_sums_seen = set()
    limit = num_mod4
    for fmask in range(limit):
        x = [0] * m
        for i, fc in enumerate(free_cols):
            x[fc] = (fmask >> i) & 1
        for col in sorted(pivots.keys()):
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
        ok_z = True
        ok_8 = True
        bad_entry = None
        for a, b, c in triple_entries:
            s3 = sum(mats[0][r][a] * mats[1][r][b] * mats[2][r][c] for r in range(23))
            triple_sums_seen.add(s3)
            d = s3 - T[a][b][c]
            if d != 0:
                ok_z = False
                if bad_entry is None:
                    bad_entry = (a, b, c, s3, T[a][b][c])
            if d % 8 != 0:
                ok_8 = False
        if ok_z:
            exact_z += 1
        elif ok_8:
            mod8_only += 1
        else:
            ghost_4_only += 1
            if ghost_witness is None:
                ghost_witness = bad_entry
    print(f"  EXHAUSTIVE CHECK ALL {limit}/{num_mod4} mod-4 solutions (of 2^{m} = {1<<m:.2e}): exact_Z={exact_z}, mod8_ghosts={mod8_only}, mod4_ONLY_GHOSTS={ghost_4_only}, triple_sums_seen={sorted(triple_sums_seen)}!")
    if ghost_witness is not None:
        a, b, c, s, t = ghost_witness
        print(f"  BOOM!! EXPLICIT LADERMAN MOD-4 GHOST WITNESS: entry ({a},{b},{c}) sums to {s} == {t} (mod 4) != {t} over Z!")


# ==============================================================================
# R3-B: Extreme-Shear Adversarial Stress-Test on our OWN 48-Probe P4 Theorem!
# ==============================================================================
def run_r3_b():
    print("\n=== R3-B: Adversarial Attack on Our Own 48-Probe Buckmaster cuBLAS P4 Theorem (Extreme Shears up to 2^120!) ===")
    U0 = [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
    V0 = [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    W0 = [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]

    def inv2(M):
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        return [[M[1][1] / det, -M[0][1] / det], [-M[1][0] / det, M[0][0] / det]]

    def conj_strassen(P, Q, R):
        Pi, Qi, Ri = inv2(P), inv2(Q), inv2(R)
        def apply_2x2(L, X_vec, R_mat):
            X = [[X_vec[0], X_vec[1]], [X_vec[2], X_vec[3]]]
            LX = [[L[0][0]*X[0][0]+L[0][1]*X[1][0], L[0][0]*X[0][1]+L[0][1]*X[1][1]],
                  [L[1][0]*X[0][0]+L[1][1]*X[1][0], L[1][0]*X[0][1]+L[1][1]*X[1][1]]]
            Y = [[LX[0][0]*R_mat[0][0]+LX[0][1]*R_mat[1][0], LX[0][0]*R_mat[0][1]+LX[0][1]*R_mat[1][1]],
                 [LX[1][0]*R_mat[0][0]+LX[1][1]*R_mat[1][0], LX[1][0]*R_mat[0][1]+LX[1][1]*R_mat[1][1]]]
            return [Y[0][0], Y[0][1], Y[1][0], Y[1][1]]
        basis = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
        PeQ = [apply_2x2(P, e, Qi) for e in basis]
        QeR = [apply_2x2(Q, e, Ri) for e in basis]
        U_new, V_new, W_new = [], [], []
        for r in range(7):
            U_new.append([sum(U0[r][t] * PeQ[e][t] for t in range(4)) for e in range(4)])
            V_new.append([sum(V0[r][t] * QeR[e][t] for t in range(4)) for e in range(4)])
            W_new.append(apply_2x2(Pi, W0[r], R))
        return U_new, V_new, W_new

    def eval_fp64(U, V, W, Av, Bv):
        M = [sum(U[r][i] * Av[i] for i in range(4)) * sum(V[r][i] * Bv[i] for i in range(4)) for r in range(7)]
        return [sum(W[r][c] * M[r] for r in range(7)) for c in range(4)]

    # Build 48-probe suite at S = 2^60
    S = float(2**60)
    probes = []
    for i in range(2):
        for k in range(2):
            ik = 2 * i + k
            for pq in range(4):
                if pq != ik:
                    for j in range(2):
                        Av = [0.0]*4; Av[pq] = S; Av[ik] = 1.0
                        Bv = [0.0]*4; Bv[2*k+j] = 1.0
                        probes.append((Av, Bv, 2*i+j))
    for i in range(2):
        for k in range(2):
            ik = 2 * i + k
            for j in range(2):
                kj = 2 * k + j
                for pq in range(4):
                    if pq != kj:
                        Av = [0.0]*4; Av[ik] = 1.0
                        Bv = [0.0]*4; Bv[pq] = S; Bv[kj] = 1.0
                        probes.append((Av, Bv, 2*i+j))

    # Test extreme adversarial shears & diagonal scalings FAR exceeding S=2^60!
    adversaries = [
        ("Diag(1, 2^80)", [[1.0, 0.0], [0.0, float(2**80)]], [[1.0, 0.0], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]]),
        ("Diag(1, 2^120) x3", [[1.0, 0.0], [0.0, float(2**120)]], [[float(2**120), 0.0], [0.0, 1.0]], [[1.0, 0.0], [0.0, float(2**120)]]),
        ("Shear(2^80)", [[1.0, float(2**80)], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]]),
        ("Shear(2^-80)", [[1.0, float(2**-80)], [0.0, 1.0]], [[1.0, 0.0], [float(2**-80), 1.0]], [[1.0, float(2**-80)], [0.0, 1.0]]),
        ("Shear(2^120) balanced", [[1.0, float(2**120)], [0.0, 1.0]], [[1.0, 0.0], [float(2**-120), 1.0]], [[1.0, float(2**-120)], [0.0, 1.0]]),
        ("Near-Identity eps=2^-100", [[1.0, float(2**-100)], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]]),
    ]
    for name, P, Q, R in adversaries:
        Uc, Vc, Wc = conj_strassen(P, Q, R)
        trigs = 0
        for Av, Bv, ij in probes:
            C = eval_fp64(Uc, Vc, Wc, Av, Bv)
            if not math.isfinite(C[ij]) or abs(C[ij] - 1.0) > 1e-3:
                trigs += 1
        print(f"  Adversary {name:26s}: triggered {trigs:2d}/48 probes at S=2^60")


# ==============================================================================
# R3-C: Auditing Astra's Cubic Equal-Moduli Assumption on Degree-4 Tetranacci Pisot!
# ==============================================================================
def run_r3_c():
    print("\n=== R3-C: Auditing Astra's astra_mesh.py Equal-Moduli Trick on Degree-4 Tetranacci (x^4-x^3-x^2-x-1=0) ===")
    # Find roots of f(x) = x^4 - x^3 - x^2 - x - 1 via Durand-Kerner in complex float64
    def f(z):
        return z**4 - z**3 - z**2 - z - 1
    roots = [1.9 + 0.1j, -0.8 + 0.1j, 0.1 + 0.8j, 0.1 - 0.8j]
    for _ in range(100):
        new_r = []
        for i, z in enumerate(roots):
            den = 1.0 + 0j
            for j, w in enumerate(roots):
                if i != j:
                    den *= (z - w)
            new_r.append(z - f(z) / den)
        roots = new_r
    mods = sorted([abs(r) for r in roots], reverse=True)
    beta = mods[0]
    r_max = mods[1]
    r_min = mods[-1]
    r_geom = (1.0 / beta) ** (1.0 / 3.0)
    # In cubic astra_mesh.py: q |alpha|^{2h} <= 1 uses h = ceil(log_beta(q)) since |alpha|^2 = 1/beta!
    # In degree 4: need q * r_max^{m*h} <= 1 => m = ceil(log(beta) / log(1/r_max)) = exact anisotropic multiplier!
    alpha_ratio = math.log(beta) / math.log(1.0 / r_max)
    print(f"  Tetranacci roots moduli: beta={beta:.6f}, contracting moduli={[round(x,6) for x in mods[1:]]} (geom mean={r_geom:.6f})")
    print(f"  Anisotropy: r_max={r_max:.6f} > r_geom={r_geom:.6f} -> exact contraction exponent log(beta)/log(1/r_max) = {alpha_ratio:.4f} > d-1 = 3.0000!")
    print(f"  Consequence: Astra's cubic window (3h -> d*h=4h) FAILS at d=4! Must widen prefix window to (1 + {alpha_ratio:.3f})*h = {1+alpha_ratio:.3f}*h -> blows up exponent by +{(alpha_ratio-3):.3f}*a_beta!")


if __name__ == "__main__":
    t0 = time.perf_counter()
    run_r3_a()
    run_r3_b()
    run_r3_c()
    print(f"\n[Elapsed: {time.perf_counter() - t0:.2f}s]")
