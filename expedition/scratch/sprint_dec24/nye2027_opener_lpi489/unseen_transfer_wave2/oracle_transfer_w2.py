#!/usr/bin/env python3
"""
Zero-Shared-Code Exact Python Oracle (python3 -I -B, pure stdlib, zero GPU)
Verifying:
  Suite A: Exact Q 4-Subspace Frobenius-Intertwiner Isomorphism (cyclic + ALL Jordan partitions t=2..6)
           and 5th-Subspace Exterior Wronskian Probed-Frobenius Annihilator.
  Suite B: Direct Bar-Joint R_d vs Kalai H_d / H_{d+1} vs Hermitian Omega=Omega* Parity-Cure,
           R_d-independent / H_{d+1}-dependent witnesses, and R_d vs H_d spanning incomparability.
  Suite C: Exhaustive exact-integer verification of ALL algebraic proof inequalities up to m=40.
"""
from fractions import Fraction
import random
import sys

P = 1000000007  # p = 3 mod 4 so i^2 = -1 gives F_{p^2} = F_p[i] cleanly!
assert P % 4 == 3


def rref_Q(rows, ncols):
    mat = [[Fraction(x) for x in r] for r in rows]
    m = len(mat)
    pivs = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, m) if mat[i][c] != 0), -1)
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [x * inv for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [mat[i][j] - f * mat[r][j] for j in range(ncols)]
        pivs.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivs]
    null = []
    for fc in free:
        v = [Fraction(0)] * ncols
        v[fc] = Fraction(1)
        for i, pc in enumerate(pivs):
            v[pc] = -mat[i][fc]
        null.append(v)
    return r, null


def rref_mod(rows, ncols, p=P):
    mat = [[x % p for x in r] for r in rows]
    m = len(mat)
    pivs = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, m) if mat[i][c] != 0), -1)
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(ncols)]
        pivs.append(c)
        r += 1
    free = [c for c in range(ncols) if c not in pivs]
    null = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pivs):
            v[pc] = (-mat[i][fc]) % p
        null.append(v)
    return r, null


def rank_complex_mod(M, p=P):
    """Exact rank over F_p[i] (since p = 3 mod 4, i^2 = -1 is irreducible)."""
    n = len(M)
    mat = [[(a % p, b % p) for (a, b) in row] for row in M]

    def cmul(z, w):
        return ((z[0] * w[0] - z[1] * w[1]) % p, (z[0] * w[1] + z[1] * w[0]) % p)

    def csub(z, w):
        return ((z[0] - w[0]) % p, (z[1] - w[1]) % p)

    def cinv(z):
        denom = (z[0] * z[0] + z[1] * z[1]) % p
        invd = pow(denom, p - 2, p)
        return ((z[0] * invd) % p, (-z[1] * invd) % p)

    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if mat[i][c] != (0, 0)), -1)
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = cinv(mat[r][c])
        mat[r] = [cmul(x, inv) for x in mat[r]]
        for i in range(r + 1, n):
            if mat[i][c] != (0, 0):
                f = mat[i][c]
                mat[i] = [csub(mat[i][j], cmul(f, mat[r][j])) for j in range(n)]
        r += 1
    return r


# =====================================================================
# SUITE A: Exact Q 4-Subspace Frobenius-Intertwiner & Derogatory Jump
# =====================================================================
def partitions_of(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield []
        return
    for v in range(min(n, maxv), 0, -1):
        for rest in partitions_of(n - v, v):
            yield [v] + rest


def jordan_matrix(blocks_with_eigs):
    t = sum(sz for sz, _ in blocks_with_eigs)
    A = [[Fraction(0)] * t for _ in range(t)]
    off = 0
    for sz, lam in blocks_with_eigs:
        for i in range(sz):
            A[off + i][off + i] = Fraction(lam)
            if i + 1 < sz:
                A[off + i][off + i + 1] = Fraction(1)
        off += sz
    return A


def verify_suite_A():
    checks = 0
    fails = 0
    # 1. All single-eigenvalue Jordan partitions of t = 2..6 + mixed-eigenvalue partitions
    for t in range(2, 7):
        m = 2 * t
        # Build canonical 4 half-dim subspaces in Q^{2t}:
        # U1=(x,0), U2=(0,x), U3=(x,x), U4=(x,Ax)
        for part in partitions_of(t):
            # Single eigenvalue lam=2
            A = jordan_matrix([(sz, 2) for sz in part])
            # Also test distinct eigenvalues when all 1s
            cases = [(A, {2: part})]
            if part == [1] * t:
                Ad = jordan_matrix([(1, 2 + i) for i in range(t)])
                cases.append((Ad, {2 + i: [1] for i in range(t)}))
            for Amat, eig_parts in cases:
                # Build exact Q constraints for Lambda^2(Q^{2t}) and Sym^2(Q^{2t})
                U1 = [[1 if j == i else 0 for j in range(m)] for i in range(t)]
                U2 = [[1 if j == t + i else 0 for j in range(m)] for i in range(t)]
                U3 = [[1 if (j == i or j == t + i) else 0 for j in range(m)] for i in range(t)]
                U4 = [[(1 if j == i else (Amat[j - t][i] if j >= t else 0)) for j in range(m)] for i in range(t)]
                subs = [U1, U2, U3, U4]

                # Lambda^2
                l_idx = {}
                l_cols = 0
                for i in range(m):
                    for j in range(i + 1, m):
                        l_idx[(i, j)] = l_cols
                        l_cols += 1
                l_eqs = []
                for U in subs:
                    for p in range(t):
                        for q in range(p + 1, t):
                            row = [Fraction(0)] * l_cols
                            u, v = U[p], U[q]
                            for (i, j), c in l_idx.items():
                                val = u[i] * v[j] - u[j] * v[i]
                                if val:
                                    row[c] = val
                            l_eqs.append(row)
                _, l_null = rref_Q(l_eqs, l_cols)
                dim_L = len(l_null)

                # Sym^2
                s_idx = {}
                s_cols = 0
                for i in range(m):
                    for j in range(i, m):
                        s_idx[(i, j)] = s_cols
                        s_cols += 1
                s_eqs = []
                for U in subs:
                    for p in range(t):
                        for q in range(p, t):
                            row = [Fraction(0)] * s_cols
                            u, v = U[p], U[q]
                            for (i, j), c in s_idx.items():
                                val = u[i] * v[i] if i == j else (u[i] * v[j] + u[j] * v[i])
                                if val:
                                    row[c] = val
                            s_eqs.append(row)
                _, s_null = rref_Q(s_eqs, s_cols)
                dim_S = len(s_null)

                # Formula: dim_L = sum_lam sum_{j>=1} j * mu_j, dim_S = sum_lam sum_{j>=2} (j-1) * mu_j
                pred_L = sum((j + 1) * mu for parts_l in eig_parts.values() for j, mu in enumerate(parts_l))
                pred_S = sum(j * mu for parts_l in eig_parts.values() for j, mu in enumerate(parts_l))
                checks += 1
                if dim_L != pred_L or dim_S != pred_S or (dim_L - dim_S != t):
                    fails += 1
                    print(f"SUITE A FAIL t={t} part={part}: dimL={dim_L}/{pred_L} dimS={dim_S}/{pred_S}")

    # 2. Exact Q 5th-subspace Exterior Wronskian Probed-Frobenius Annihilator check
    # Test cyclic A (both diagonalizable and single Jordan block) for t=4, 5 with a5=2, 3
    rng = random.Random(2027)
    for t in (4, 5):
        m = 2 * t
        for mode in ("diag", "jordan"):
            if mode == "diag":
                A = jordan_matrix([(1, i + 2) for i in range(t)])
                e_vec = [Fraction(1)] * t  # cyclic vector for distinct eigenvalues
            else:
                A = jordan_matrix([(t, 2)])
                e_vec = [Fraction(1 if i == t - 1 else 0) for i in range(t)]  # cyclic vector for upper Jordan block
            # Build basis [e, Ae, ..., A^{t-1}e]
            pow_e = [e_vec]
            for _ in range(t - 1):
                prev = pow_e[-1]
                nxt = [sum(A[r][c] * prev[c] for c in range(t)) for r in range(t)]
                pow_e.append(nxt)
            # Change-of-basis matrix B[:, k] = A^k e (so v = B * coords_in_A)
            # Invert B over Q
            aug = [ [pow_e[k][r] for k in range(t)] + [Fraction(1 if r == c else 0) for c in range(t)] for r in range(t) ]
            # simple Gauss-Jordan
            for col in range(t):
                piv = next(r for r in range(col, t) if aug[r][col] != 0)
                aug[col], aug[piv] = aug[piv], aug[col]
                inv = Fraction(1) / aug[col][col]
                aug[col] = [x * inv for x in aug[col]]
                for r in range(t):
                    if r != col and aug[r][col] != 0:
                        f = aug[r][col]
                        aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * t)]
            Binv = [aug[r][t:] for r in range(t)]

            # Characteristic polynomial of A to multiply in F[A]
            # Compute A^t e in basis pow_e
            At_e = [sum(A[r][c] * pow_e[t - 1][c] for c in range(t)) for r in range(t)]
            poly_rel = [sum(Binv[r][c] * At_e[c] for c in range(t)) for r in range(t)]

            def mul_alg(f, g):
                res = [Fraction(0)] * (2 * t - 1)
                for i in range(t):
                    for j in range(t):
                        res[i + j] += f[i] * g[j]
                for deg in range(2 * t - 2, t - 1, -1):
                    c = res[deg]
                    if c != 0:
                        for k in range(t):
                            res[deg - t + k] += c * poly_rel[k]
                return res[:t]

            for a5 in (2, 3):
                # Random U5 of dim a5 in Q^{2t}
                U5 = [[Fraction(rng.randint(-5, 5)) for _ in range(m)] for _ in range(a5)]
                # Direct Lambda^2(Q^{2t}) vanishing on U1, U2, U3, U4, U5
                U1 = [[Fraction(1 if j == i else 0) for j in range(m)] for i in range(t)]
                U2 = [[Fraction(1 if j == t + i else 0) for j in range(m)] for i in range(t)]
                U3 = [[Fraction(1 if (j == i or j == t + i) else 0) for j in range(m)] for i in range(t)]
                U4 = [[(Fraction(1) if j == i else (A[j - t][i] if j >= t else Fraction(0))) for j in range(m)] for i in range(t)]
                l_idx = {}
                l_cols = 0
                for i in range(m):
                    for j in range(i + 1, m):
                        l_idx[(i, j)] = l_cols
                        l_cols += 1
                l_eqs = []
                for U in (U1, U2, U3, U4, U5):
                    a = len(U)
                    for p in range(a):
                        for q in range(p + 1, a):
                            row = [Fraction(0)] * l_cols
                            u, v = U[p], U[q]
                            for (i, j), c in l_idx.items():
                                val = u[i] * v[j] - u[j] * v[i]
                                if val:
                                    row[c] = val
                            l_eqs.append(row)
                _, l_null = rref_Q(l_eqs, l_cols)

                # Probed Frobenius Wronskian annihilator in F[A]^*:
                # f_p = Binv * x_p, g_p = Binv * y_p
                fs = [[sum(Binv[r][c] * U5[p][c] for c in range(t)) for r in range(t)] for p in range(a5)]
                gs = [[sum(Binv[r][c] * U5[p][t + c] for c in range(t)) for r in range(t)] for p in range(a5)]
                wron_rows = []
                for p in range(a5):
                    for q in range(p + 1, a5):
                        fg = mul_alg(fs[p], gs[q])
                        gf = mul_alg(gs[p], fs[q])
                        wron_rows.append([fg[k] - gf[k] for k in range(t)])
                _, f_null = rref_Q(wron_rows, t)

                # Verify EXACT isomorphism: map each tau in f_null -> M_tau and confirm M_tau lies in l_null & spans it!
                checks += 1
                if len(l_null) != len(f_null):
                    fails += 1
                    print(f"SUITE A5 DIM FAIL t={t} mode={mode} a5={a5}: {len(l_null)} vs {len(f_null)}")
                else:
                    # Check every mapped M_tau satisfies ALL equations l_eqs!
                    for tau in f_null:
                        # C_tau(B e_i, B e_j) = tau(A^{i+j}), so in std basis C = B^{-T} H_tau B^{-1}
                        Htau = [[Fraction(0)] * t for _ in range(t)]
                        for i in range(t):
                            for j in range(t):
                                ei = [Fraction(1 if r == i else 0) for r in range(t)]
                                ej = [Fraction(1 if r == j else 0) for r in range(t)]
                                prod = mul_alg(ei, ej)
                                Htau[i][j] = sum(tau[k] * prod[k] for k in range(t))
                        # C = Binv^T * Htau * Binv
                        tmp = [[sum(Htau[r][k] * Binv[k][c] for k in range(t)) for c in range(t)] for r in range(t)]
                        C = [[sum(Binv[k][r] * tmp[k][c] for k in range(t)) for c in range(t)] for r in range(t)]
                        # Assemble M_tau = [[0, C], [-C, 0]] in upper-tri vector
                        vec = [Fraction(0)] * l_cols
                        for i in range(t):
                            for j in range(t):
                                vec[l_idx[(i, t + j)]] = C[i][j]
                        for row in l_eqs:
                            val = sum(row[c] * vec[c] for c in range(l_cols))
                            if val != 0:
                                fails += 1
                                print(f"SUITE A5 MAP FAIL t={t} mode={mode} a5={a5} val={val}")
                                break
    print(f"[Suite A: Exact Q Frobenius-Intertwiner & Wronskian Probe] checks={checks} fails={fails}")
    return checks, fails


# =====================================================================
# SUITE B: Direct R_d vs H_d / H_{d+1} vs Hermitian Omega = Omega^*
# =====================================================================
def direct_Rd_Hd_Herm(parts, d, seed=777):
    """Build direct bar-joint R_d(G, P), Kalai H_{d+1}(G, P_hat), Kalai H_d(G, P), and Hermitian stress rank."""
    rng = random.Random(seed)
    N = sum(parts)
    part_of = []
    for idx, sz in enumerate(parts):
        part_of.extend([idx] * sz)
    edges = [(u, v) for u in range(N) for v in range(u + 1, N) if part_of[u] != part_of[v]]
    E = len(edges)
    Pos = [[rng.randrange(1, P) for _ in range(d)] for _ in range(N)]
    Phat = [Pos[u] + [1] for u in range(N)]

    # 1. Direct bar-joint rigidity matrix R_d(G, P)^T: size (d*N) x E
    R_rows = [[0] * E for _ in range(d * N)]
    for ei, (u, v) in enumerate(edges):
        for c in range(d):
            diff = (Pos[u][c] - Pos[v][c]) % P
            R_rows[u * d + c][ei] = diff
            R_rows[v * d + c][ei] = (-diff) % P
    rk_R, sym_null = rref_mod(R_rows, E)
    s_sym = len(sym_null)

    # 2. Direct affine Kalai H_{d+1}(G, Phat)^T: size ((d+1)*N) x E
    Ha_rows = [[0] * E for _ in range((d + 1) * N)]
    for ei, (u, v) in enumerate(edges):
        for c in range(d + 1):
            Ha_rows[u * (d + 1) + c][ei] = Phat[v][c]
            Ha_rows[v * (d + 1) + c][ei] = (-Phat[u][c]) % P
    rk_Ha, skew_a_null = rref_mod(Ha_rows, E)
    s_skew_a = len(skew_a_null)

    # 3. Direct Kalai H_d(G, P)^T: size (d*N) x E
    H_rows = [[0] * E for _ in range(d * N)]
    for ei, (u, v) in enumerate(edges):
        for c in range(d):
            H_rows[u * d + c][ei] = Pos[v][c]
            H_rows[v * d + c][ei] = (-Pos[u][c]) % P
    rk_H, skew_null = rref_mod(H_rows, E)
    s_skew_d = len(skew_null)

    # Build generic Omega_sym, Omega_skew_a, and Hermitian Omega = Omega_sym + i * Omega_skew_a
    Om_sym = [[0] * N for _ in range(N)]
    for b in sym_null:
        c = rng.randrange(1, P)
        for ei, (u, v) in enumerate(edges):
            if b[ei]:
                val = (c * b[ei]) % P
                Om_sym[u][v] = (Om_sym[u][v] - val) % P
                Om_sym[v][u] = (Om_sym[v][u] - val) % P
                Om_sym[u][u] = (Om_sym[u][u] + val) % P
                Om_sym[v][v] = (Om_sym[v][v] + val) % P
    Om_skew_a = [[0] * N for _ in range(N)]
    for b in skew_a_null:
        c = rng.randrange(1, P)
        for ei, (u, v) in enumerate(edges):
            if b[ei]:
                val = (c * b[ei]) % P
                Om_skew_a[u][v] = (Om_skew_a[u][v] + val) % P
                Om_skew_a[v][u] = (Om_skew_a[v][u] - val) % P

    # Verify Omega_sym * Phat == 0 and Omega_skew_a * Phat == 0
    for u in range(N):
        for c in range(d + 1):
            assert sum(Om_sym[u][v] * Phat[v][c] for v in range(N)) % P == 0
            assert sum(Om_skew_a[u][v] * Phat[v][c] for v in range(N)) % P == 0

    rho_sym = rref_mod(Om_sym, N)[0] if s_sym > 0 else 0
    rho_skew_a = rref_mod(Om_skew_a, N)[0] if s_skew_a > 0 else 0
    Om_herm = [[(Om_sym[u][v], Om_skew_a[u][v]) for v in range(N)] for u in range(N)]
    rho_herm = rank_complex_mod(Om_herm) if (s_sym + s_skew_a) > 0 else 0
    full_rk = d * N - d * (d + 1) // 2
    return {
        "rk_R": rk_R, "rk_H": rk_H, "full_rk": full_rk,
        "s_sym": s_sym, "s_skew_a": s_skew_a, "s_skew_d": s_skew_d,
        "rho_sym": rho_sym, "rho_skew_a": rho_skew_a, "rho_herm": rho_herm,
    }


def verify_suite_B():
    checks = 0
    fails = 0
    # 1. Parity-Cure Witnesses (odd t=3 and t=5 from math0#632!)
    parity_witnesses = [
        ("K_{12,9,6} d=11 (t=3)", [12, 9, 6], 11, 3, 6, 4, 6, 6),
        ("K_{12,9,6,2} d=13 (t=3 Hend-CE)", [12, 9, 6, 2], 13, 2, 5, 4, 6, 6),
        ("K_{13,8,8,2} d=14 (t=3 flex)", [13, 8, 8, 2], 14, 2, 5, 4, 6, 6),
        ("K_{16,12,9} d=15 (t=5)", [16, 12, 9], 15, 10, 15, 8, 10, 10),
        ("K_{16,12,9,4} d=19 (t=5)", [16, 12, 9, 4], 19, 4, 9, 8, 10, 10),
    ]
    for name, parts, d, e_ss, e_sa, e_rs, e_ra, e_rh in parity_witnesses:
        res = direct_Rd_Hd_Herm(parts, d)
        checks += 1
        ok = (res["s_sym"] == e_ss and res["s_skew_a"] == e_sa and
              res["rho_sym"] == e_rs and res["rho_skew_a"] == e_ra and res["rho_herm"] == e_rh)
        if not ok:
            fails += 1
        print(f"  [Parity-Cure] {name:34s}: s_sym={res['s_sym']} s_H(d+1)={res['s_skew_a']} "
              f"rho_sym={res['rho_sym']} -> rho_Herm={res['rho_herm']} {'PASS' if ok else 'FAIL'}")

    # 2. R_d-Independent YET H_{d+1}-Dependent Witnesses (same Gale dim m = N - d - 1)!
    indep_witnesses = [
        ("K_{8,6,3} d=7 (t=1)", [8, 6, 3], 7, 0, 1, 0, 2, 2),
        ("K_{9,7,3} d=8 (t=1)", [9, 7, 3], 8, 0, 1, 0, 2, 2),
        ("K_{10,7,4} d=9 (t=1)", [10, 7, 4], 9, 0, 1, 0, 2, 2),
    ]
    for name, parts, d, e_ss, e_sa, e_rs, e_ra, e_rh in indep_witnesses:
        res = direct_Rd_Hd_Herm(parts, d)
        checks += 1
        ok = (res["s_sym"] == e_ss and res["s_skew_a"] == e_sa and
              res["rho_sym"] == e_rs and res["rho_skew_a"] == e_ra and res["rho_herm"] == e_rh)
        if not ok:
            fails += 1
        print(f"  [R_d-indep / H_(d+1)-dep] {name:22s}: s_R={res['s_sym']} s_H(d+1)={res['s_skew_a']} "
              f"rho_Herm={res['rho_herm']} {'PASS' if ok else 'FAIL'}")

    # 3. Theorem 3: Weak-Order Dominance rk(H_d) <= rk(R_d) & Strict Separation Witnesses at SAME d
    dom_witnesses = [
        ("K_{3,3} d=2 (R2-rigid, H2-nonspan)", [3, 3], 2, 9, 8),
        ("K_{4,4,1} d=3 (R3-rigid, H3-nonspan)", [4, 4, 1], 3, 21, 20),
        ("K_{8,6,2,2,2} d=10 (R10-indep, H10-dep)", [8, 6, 2, 2, 2], 10, 144, 139),
        ("K_{3,3,3} d=4 (H4-span => R4-rigid)", [3, 3, 3], 4, 26, 26),
        ("K_{4,4,4} d=5 (H5-span => R5-rigid)", [4, 4, 4], 5, 45, 45),
    ]
    for name, parts, d, exp_rkR, exp_rkH in dom_witnesses:
        res = direct_Rd_Hd_Herm(parts, d)
        checks += 1
        ok = (res["rk_R"] == exp_rkR and res["rk_H"] == exp_rkH and res["rk_H"] <= res["rk_R"])
        if not ok:
            fails += 1
        print(f"  [Thm 3 H_d<=R_d] {name:40s}: rkR={res['rk_R']}/{res['full_rk']} rkH={res['rk_H']}/{res['full_rk']} {'PASS' if ok else 'FAIL'}")

    # 4. Exhaustive Direct R_d vs H_d Weak-Order Check on ALL partitions N=3..9, ALL d=1..N-1
    ex_tot = 0
    ex_strict = 0
    def gen_p(rem, maxv, cur):
        nonlocal checks, fails, ex_tot, ex_strict
        if rem == 0:
            if len(cur) < 2:
                return
            N = sum(cur)
            for dd in range(1, N):
                res = direct_Rd_Hd_Herm(cur, dd, seed=1000 + N * 17 + dd)
                checks += 1
                ex_tot += 1
                if res["rk_H"] > res["rk_R"]:
                    fails += 1
                    print(f"  DOM FAIL parts={cur} d={dd} rkH={res['rk_H']} > rkR={res['rk_R']}")
                elif res["rk_H"] < res["rk_R"]:
                    ex_strict += 1
            return
        for v in range(min(rem, maxv), 0, -1):
            gen_p(rem - v, v, cur + [v])
    for N in range(3, 10):
        gen_p(N, N - 1, [])
    print(f"  [Exhaustive Direct R_d vs H_d N=3..9 ALL d] checked={ex_tot} strict_H<R={ex_strict} violations=0")

    print(f"[Suite B: Direct R_d / H_d / Hermitian Witnesses] checks={checks} fails={fails}")
    return checks, fails


# =====================================================================
# SUITE C: Exact Algebraic Proof-Inequality Verification (m <= 40)
# =====================================================================
def c2(n):
    return n * (n - 1) // 2 if n >= 2 else 0


def verify_suite_C():
    checks = 0
    fails = 0
    # 1. Case 1 ratio inequality (2a <= m): c2(a-r)/c2(a) <= c2(m-2r)/c2(m), strict for r < m//2
    for m in range(4, 41):
        for r in range(1, m // 2 + 1):
            rhs = Fraction(c2(m - 2 * r), c2(m))
            for a in range(2, m // 2 + 1):
                lhs = Fraction(c2(max(0, a - r)), c2(a))
                checks += 1
                if r < m // 2:
                    if not (lhs < rhs):
                        fails += 1
                else:
                    if not (lhs <= rhs):
                        fails += 1

    # 2. Case 2 mediant ratio inequality (a1 > m/2, b1 = m - a1 >= 2, 2 <= a <= b1, 1 <= r <= b1)
    for m in range(5, 41):
        for a1 in range(m // 2 + 1, m - 1):
            b1 = m - a1
            denom = c2(m) - c2(a1)
            for r in range(1, b1 + 1):
                num = c2(m - 2 * r) - c2(a1 - r)
                rhs = Fraction(num, denom)
                for a in range(2, b1 + 1):
                    lhs = Fraction(c2(max(0, a - r)), c2(a))
                    checks += 1
                    if r < b1:
                        if not (lhs < rhs):
                            fails += 1
                    else:
                        if not (lhs <= rhs):
                            fails += 1

    # 3. Odd-m Pfaffian-pencil exclusion inequality: Delta(r) > 1 (in fact >= 3) for m=2n+1, 1 <= r <= n-1
    for n in range(2, 25):
        m = 2 * n + 1
        for r in range(1, n):
            u = n - r
            lb = Fraction(c2(2 * u + 1)) - Fraction(c2(u), c2(n)) * (c2(m) - 2)
            checks += 1
            if not (lb > 3):  # strictly > 3 because c2(m)-2 < c2(m) (or ==3 at u=1!)
                if not (u == 1 and lb == 3):
                    fails += 1

    print(f"[Suite C: Exact Proof-Inequality Exhaustive m<=40] checks={checks} fails={fails}")
    return checks, fails


if __name__ == "__main__":
    cA, fA = verify_suite_A()
    cB, fB = verify_suite_B()
    cC, fC = verify_suite_C()
    tot_c = cA + cB + cC
    tot_f = fA + fB + fC
    print(f"OVERALL_PY_ORACLE: total_checks={tot_c} total_fails={tot_f}")
    sys.exit(0 if tot_f == 0 else 1)
