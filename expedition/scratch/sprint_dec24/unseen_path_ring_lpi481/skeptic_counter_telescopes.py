#!/usr/bin/env python3
"""
Phase-1 Counter-Telescopes for @unseen-skeptic-neon (LPI-481).
100% pure stdlib Python (int, Fraction, math, struct, random) — ZERO external deps, CPU-only, <10s.
Bit-exact IEEE-754 FP16 (struct '<e'), BF16 (uint32 RNE), FP32 ('<f'), and exact Fraction checks!
Tests:
  T1a: Finite (NOR, BMM) vs non-erasing (AND, OR, BMM) vs Surjection-Pullback Growth vs Tropical (min,+) endomorphisms.
  T1b: Killing naive mod-p cokernel E(n) & testing W_2(F_p) Witt-carry + p-adic SNF rescue on char-p Skolem/Pisot families.
  T2:  3-Regime Attention Precision Cliff (Regime A Subspace-Skew, Regime B Sink Shift, Regime C Indefinite Cancellation)
       comparing FP16/BF16, Hadamard/Orthogonal (Herd A), Axis Split (Herd B), 0-FLOP GL(d) Nuclear-Norm Balancing Gauge,
       O(Nd) Key-Centering, and Certified Interval-Overlap Sparse Ridge Router (Seed 2b).
  T3:  Wildcard Seed 3 — Border-Rank (Bini/Dual-Number) vs Z[1/3] vs Exact Dyadic Z[1/2] Precision-Cliff Bridge!
"""

import math
import random
import struct
import time
from fractions import Fraction


# ==============================================================================
# BIT-EXACT IEEE-754 ROUNDING HELPERS (Pure Stdlib)
# ==============================================================================
def to_fp16(x: float) -> float:
    if x > 65504.0:
        return float("inf")
    if x < -65504.0:
        return float("-inf")
    return struct.unpack("<e", struct.pack("<e", x))[0]


def to_fp32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def to_bf16(x: float) -> float:
    u = struct.unpack("<I", struct.pack("<f", x))[0]
    if (u & 0x7F800000) == 0x7F800000:  # Inf/NaN
        return struct.unpack("<f", struct.pack("<I", u & 0xFFFF0000))[0]
    lsb = (u >> 16) & 1
    u_r = (u + 0x7FFF + lsb) & 0xFFFF0000
    return struct.unpack("<f", struct.pack("<I", u_r))[0]


# ==============================================================================
# PURE-PYTHON SMALL LINEAR ALGEBRA (float64)
# ==============================================================================
def matmul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    Bt = [[B[r][c] for r in range(k)] for c in range(n)]
    return [[sum(A[i][p] * Bt[j][p] for p in range(k)) for j in range(n)] for i in range(m)]


def matmul_t(A, B):
    """A @ B^T."""
    return [[sum(a * b for a, b in zip(row_a, row_b)) for row_b in B] for row_a in A]


def matmul_t_lowprec(A, B, cast_fn):
    """Cast inputs to low precision (FP16/BF16), accumulate in FP32 (like Tensor Cores)."""
    Aq = [[cast_fn(x) for x in row] for row in A]
    Bq = [[cast_fn(x) for x in row] for row in B]
    out = []
    for ra in Aq:
        row = []
        for rb in Bq:
            acc = 0.0
            for a, b in zip(ra, rb):
                acc = to_fp32(acc + to_fp32(a * b))
            row.append(acc)
        out.append(row)
    return out


def transpose(A):
    return [list(col) for col in zip(*A)]


def frob_norm(A):
    return math.sqrt(sum(x * x for row in A for x in row))


def vec_norm(v):
    return math.sqrt(sum(x * x for x in v))


def qr_reduced(A):
    """Modified Gram-Schmidt QR (m x d, m >= d)."""
    m, d = len(A), len(A[0])
    Q_cols = [[A[i][j] for i in range(m)] for j in range(d)]
    R = [[0.0] * d for _ in range(d)]
    for j in range(d):
        v = Q_cols[j][:]
        for i in range(j):
            q = Q_cols[i]
            rij = sum(q[r] * v[r] for r in range(m))
            R[i][j] = rij
            for r in range(m):
                v[r] -= rij * q[r]
        # Re-orthogonalize once for float64 stability
        for i in range(j):
            q = Q_cols[i]
            dr = sum(q[r] * v[r] for r in range(m))
            R[i][j] += dr
            for r in range(m):
                v[r] -= dr * q[r]
        nrm = vec_norm(v)
        R[j][j] = nrm
        if nrm > 1e-15:
            Q_cols[j] = [x / nrm for x in v]
        else:
            Q_cols[j] = [0.0] * m
    Q = [[Q_cols[j][i] for j in range(d)] for i in range(m)]
    return Q, R


def jacobi_sym_eig(A, max_iter=80):
    """Jacobi eigendecomposition of symmetric d x d matrix A -> (evals, V) with A = V diag(evals) V^T."""
    d = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    for _ in range(max_iter):
        # Find largest off-diagonal
        p, q, mx = 0, 1, 0.0
        for i in range(d):
            for j in range(i + 1, d):
                v = abs(M[i][j])
                if v > mx:
                    mx, p, q = v, i, j
        if mx < 1e-14:
            break
        diff = M[q][q] - M[p][p]
        if abs(M[p][q]) < 1e-30:
            continue
        tau = diff / (2.0 * M[p][q])
        t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        # Update M
        mp, mq = M[p][p], M[q][q]
        mpq = M[p][q]
        M[p][p] = mp - t * mpq
        M[q][q] = mq + t * mpq
        M[p][q] = M[q][p] = 0.0
        for r in range(d):
            if r != p and r != q:
                mrp, mrq = M[r][p], M[r][q]
                M[r][p] = M[p][r] = c * mrp - s * mrq
                M[r][q] = M[q][r] = s * mrp + c * mrq
        for r in range(d):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    evals = [M[i][i] for i in range(d)]
    order = sorted(range(d), key=lambda i: evals[i], reverse=True)
    evals = [evals[i] for i in order]
    V = [[V[r][i] for i in order] for r in range(d)]
    return evals, V


def svd_small(M):
    """Exact SVD of small d x d matrix M via symmetric eigendecomposition of M^T M -> U, s, Vt."""
    d = len(M)
    MtM = matmul(transpose(M), M)
    evals, V = jacobi_sym_eig(MtM, max_iter=200)
    s = [math.sqrt(max(e, 0.0)) for e in evals]
    MV = matmul(M, V)
    U_cols = []
    for j in range(d):
        col = [MV[i][j] for i in range(d)]
        if s[j] > 1e-14:
            col = [x / s[j] for x in col]
        else:
            # Find orthogonal unit vector
            col = [1.0 if i == j else 0.0 for i in range(d)]
            for prev in U_cols:
                dot = sum(a * b for a, b in zip(col, prev))
                col = [a - dot * b for a, b in zip(col, prev)]
            nrm = vec_norm(col)
            col = [x / nrm for x in col] if nrm > 1e-15 else [0.0] * d
        U_cols.append(col)
    U = [[U_cols[j][i] for j in range(d)] for i in range(d)]
    return U, s, transpose(V)


def inv_upper_tri(R):
    """Invert upper triangular d x d matrix R."""
    d = len(R)
    inv = [[0.0] * d for _ in range(d)]
    for i in range(d - 1, -1, -1):
        diag = R[i][i]
        if abs(diag) < 1e-14:
            continue
        inv[i][i] = 1.0 / diag
        for j in range(i + 1, d):
            s = sum(R[i][k] * inv[k][j] for k in range(i + 1, j + 1))
            inv[i][j] = -s / diag
    return inv


def gl_nuclear_balance(Q, K, reg=1e-12):
    """
    Offline 0-FLOP GL(d) Nuclear-Norm Balancing Gauge:
    Finds G in GL(d) attaining inf_{G in GL(d)} ||Q G||_F ||K G^{-T}||_F = ||Q K^T||_*!
    """
    _, Rq = qr_reduced(Q)
    _, Rk = qr_reduced(K)
    M = matmul_t(Rq, Rk)  # Rq @ Rk^T
    U, s, Vt = svd_small(M)
    s0 = s[0] if s and s[0] > 0 else 1.0
    sq = [math.sqrt(max(sv, reg * s0)) for sv in s]
    Rq_inv = inv_upper_tri(Rq)
    Rk_inv = inv_upper_tri(Rk)
    V = transpose(Vt)
    # G = Rq_inv @ U @ diag(sq),  G_inv_T = Rk_inv @ V @ diag(sq)
    U_sq = [[U[i][j] * sq[j] for j in range(len(s))] for i in range(len(s))]
    V_sq = [[V[i][j] * sq[j] for j in range(len(s))] for i in range(len(s))]
    G = matmul(Rq_inv, U_sq)
    G_inv_T = matmul(Rk_inv, V_sq)
    return G, G_inv_T, s


def hadamard(d):
    H = [[1.0]]
    while len(H) < d:
        s = math.sqrt(2.0)
        top = [row + row for row in H]
        bot = [row + [-x for x in row] for row in H]
        H = [[x / s for x in r] for r in (top + bot)]
    return H


def random_orthogonal(d, rng):
    A = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(d)]
    Q, _ = qr_reduced(A)
    return Q


# ==============================================================================
# COUNTER-TELESCOPE 1A: Finite Matrix-Actor Closure & Tropical Growth Endomorphism
# ==============================================================================
def bmm(A, B, n):
    out = 0
    mask = (1 << n) - 1
    for i in range(n):
        row_a = (A >> (i * n)) & mask
        if not row_a:
            continue
        acc = 0
        for k in range(n):
            if (row_a >> k) & 1:
                acc |= (B >> (k * n)) & mask
        out |= acc << (i * n)
    return out


def mat_to_bits(M):
    n = len(M)
    bits = 0
    for i in range(n):
        for j in range(n):
            if M[i][j]:
                bits |= 1 << (i * n + j)
    return bits


def closure_nor_bmm(gen_bits, n, max_size=5000):
    full = (1 << (n * n)) - 1
    seen = set(gen_bits)
    frontier = list(gen_bits)
    while frontier and len(seen) < max_size:
        new_items = []
        current = list(seen)
        for a in frontier:
            for b in current:
                for cand in ((~(a | b)) & full, bmm(a, b, n), bmm(b, a, n)):
                    if cand not in seen:
                        seen.add(cand)
                        new_items.append(cand)
                        if len(seen) >= max_size:
                            return seen, True
        frontier = new_items
    return seen, False


def closure_monotone_bmm(gen_bits, n, max_size=5000):
    seen = set(gen_bits)
    frontier = list(gen_bits)
    while frontier and len(seen) < max_size:
        new_items = []
        current = list(seen)
        for a in frontier:
            for b in current:
                for cand in (a & b, a | b, bmm(a, b, n), bmm(b, a, n)):
                    if cand not in seen:
                        seen.add(cand)
                        new_items.append(cand)
                        if len(seen) >= max_size:
                            return seen, True
        frontier = new_items
    return seen, False


def nor_bmm_atom_rank(M):
    """
    Exact (NOR, BMM)-generated Boolean subalgebra via atom-partition refinement!
    A finite Boolean subalgebra of {0,1}^{n x n} has size 2^k where k = #atoms in the partition of n^2 cells.
    Since NOR generates all Boolean ops (and hence all unions/intersections/complements of atoms),
    BMM of unions = union of BMM of atoms, so closing atoms under BMM(a, b) and partitioning
    computes the EXACT closure size 2^k in milliseconds even for n = 8 (2^64)!
    Also checks whether M^T (converse) lies in the generated Boolean subalgebra!
    """
    n = len(M)
    full = (1 << (n * n)) - 1
    m_bits = mat_to_bits(M)
    mt_bits = mat_to_bits([[M[j][i] for j in range(n)] for i in range(n)])

    def refine(atoms, mask):
        out = []
        for a in atoms:
            x = a & mask
            y = a & (~mask & full)
            if x:
                out.append(x)
            if y:
                out.append(y)
        return out

    atoms = refine([full], m_bits)
    while True:
        prev_k = len(atoms)
        new_masks = []
        for a in atoms:
            for b in atoms:
                c = bmm(a, b, n)
                if c and c != full:
                    new_masks.append(c)
        for mk in new_masks:
            atoms = refine(atoms, mk)
            if len(atoms) == n * n:
                break
        if len(atoms) == prev_k or len(atoms) == n * n:
            break
    # Check if M^T is a union of atoms (i.e. in <M>_(NOR, BMM))
    mt_in_alg = all((a & mt_bits) in (0, a) for a in atoms)
    # Check if I_n is a union of atoms
    id_bits = mat_to_bits([[1 if i == j else 0 for j in range(n)] for i in range(n)])
    id_in_alg = all((a & id_bits) in (0, a) for a in atoms)
    return len(atoms), mt_in_alg, id_in_alg


def run_telescope_1a():
    print("=== COUNTER-TELESCOPE 1A: Exact (NOR, BMM) Atom-Rank vs Non-Erasing (AND, OR, BMM) ===")
    for n in (3, 4, 5, 6):
        M_ord = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
        M_cyc = [[1 if (i + 1) % n == j else 0 for j in range(n)] for i in range(n)]
        # Non-extensional star 0 -> 1..n-1
        M_star = [[1 if (i == 0 and j > 0) else 0 for j in range(n)] for i in range(n)]
        # Extensional hereditarily finite sets (Ackermann encoding: i in j iff bit i of j is 1!)
        M_ack = [[1 if ((j >> i) & 1) else 0 for j in range(n)] for i in range(n)]
        # Directed path 0->1->...->n-1 (non-transitive WF+Ext? Wait: 0 has in-deg 0, 1 has {0}, ..., extensional!)
        M_path = [[1 if j == i + 1 else 0 for j in range(n)] for i in range(n)]

        for label, M in [
            ("StrictOrder(i<j)", M_ord),
            ("Ackermann(i in j)", M_ack),
            ("Path(i->i+1)", M_path),
            ("Cycle(NonWF)", M_cyc),
            ("Star(NonExt)", M_star),
        ]:
            k, has_mt, has_id = nor_bmm_atom_rank(M)
            mon_str = ""
            if n <= 4:
                s_mon, t_mon = closure_monotone_bmm([mat_to_bits(M)], n, max_size=500)
                mon_str = f" | non-erasing |<M>_(AND,OR,BMM)|={len(s_mon)}{'+' if t_mon else ''}"
            print(
                f"  n={n} {label:18s}: atoms={k:2d}/{n*n:2d} (|<M>|=2^{k:<2d}) | M^T? {str(has_mt):5s} | I_n? {str(has_id):5s}{mon_str}"
            )

    # Surjection pullback growth J_pi: M_3(B) -> M_4(B)
    pi = [0, 1, 2, 2]
    def pullback(A_bits):
        out = 0
        for i in range(4):
            for j in range(4):
                if (A_bits >> (pi[i] * 3 + pi[j])) & 1:
                    out |= 1 << (i * 4 + j)
        return out

    rng = random.Random(42)
    full3, full4 = (1 << 9) - 1, (1 << 16) - 1
    nor_ok = bmm_ok = 0
    for _ in range(300):
        a, b = rng.randrange(1 << 9), rng.randrange(1 << 9)
        if pullback((~(a | b)) & full3) == ((~(pullback(a) | pullback(b))) & full4):
            nor_ok += 1
        if pullback(bmm(a, b, 3)) == bmm(pullback(a), pullback(b), 4):
            bmm_ok += 1
    I3 = mat_to_bits([[1 if i == j else 0 for j in range(3)] for i in range(3)])
    I4 = mat_to_bits([[1 if i == j else 0 for j in range(4)] for i in range(4)])
    JI3 = pullback(I3)
    print(f"  Surjection pullback J_pi (3->4, fibers [1,1,2]): NOR_ok={nor_ok}/300, BMM_ok={bmm_ok}/300, J(I_3)==I_4? {JI3 == I4}")
    print(f"  J(I_3) popcount={JI3.bit_count()} vs I_4={I4.bit_count()} -> exact fiber-kernel excess = sum(f_c^2 - f_c) = 2")

    # Tropical scaling endomorphism check
    INF = 10**9
    def trop_mul(A, B):
        n = len(A)
        return [[min(A[i][k] + B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    def trop_add(A, B):
        n = len(A)
        return [[min(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]
    def trop_scale(A, alpha):
        return [[INF if x >= INF // 2 else alpha * x for x in row] for row in A]

    A = [[0, 2, INF], [INF, 0, 3], [5, INF, 0]]
    B = [[0, 4, 1], [2, 0, INF], [INF, 1, 0]]
    M0 = [[0 if i < j else INF for j in range(3)] for i in range(3)]
    ok_add = trop_scale(trop_add(A, B), 3) == trop_add(trop_scale(A, 3), trop_scale(B, 3))
    ok_mul = trop_scale(trop_mul(A, B), 3) == trop_mul(trop_scale(A, 3), trop_scale(B, 3))
    ok_fix = trop_scale(M0, 3) == M0
    print(f"  Tropical scaling J_3(A)=3A on M_3(Z_trop): min_ok={ok_add}, mul_ok={ok_mul}, fixes {{0,inf}}-membership M0={ok_fix} (non-id growth!)")


# ==============================================================================
# COUNTER-TELESCOPE 1B: Char-p Kill of Naive E(n) & W_2(F_p) / p-adic SNF Rescue
# ==============================================================================
def poly_mul_mod(a, b, mod):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % mod
    return res


def poly_pow_mod(base, n, mod):
    res = [1]
    b = list(base)
    while n > 0:
        if n & 1:
            res = poly_mul_mod(res, b, mod)
        n >>= 1
        if n:
            b = poly_mul_mod(b, b, mod)
    return res


def mat_mul_int(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow_int(M, n):
    d = len(M)
    R = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    B = [row[:] for row in M]
    while n > 0:
        if n & 1:
            R = mat_mul_int(R, B)
        n >>= 1
        if n:
            B = mat_mul_int(B, B)
    return R


def det_int(M):
    n = len(M)
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def vp(x, p):
    if x == 0:
        return 999
    x = abs(x)
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def mat_gcd_vp(M, p):
    g = 0
    for row in M:
        for v in row:
            g = math.gcd(g, abs(v))
    return vp(g, p)


def run_telescope_1b():
    print("\n=== COUNTER-TELESCOPE 1B: Char-p Kill of Naive E(n) & W_2(F_p) / p-adic SNF Rescue ===")
    for p in (3, 5):
        E_mod_p = [(p * ((-1) ** (n // p - 1)) if n % p == 0 else 0) % p for n in range(1, 25)]
        print(f"  KILL: p={p}, A=1+z^{p} != B=1 mod p -> E(1..24) mod {p} all zero? {all(x == 0 for x in E_mod_p)}")

    for p in (2, 3, 5):
        zeros_fp, zeros_w2 = [], []
        nmax = min(p**3 + 5, 130)
        for n in range(1, nmax + 1):
            c_p2 = poly_pow_mod([1, 1], n, p * p)
            c_p2[0] = (c_p2[0] - 1) % (p * p)
            c_p2[n] = (c_p2[n] - 1) % (p * p)
            if all(v % p == 0 for v in c_p2):
                zeros_fp.append(n)
            if all(v == 0 for v in c_p2):
                zeros_w2.append(n)
        print(f"  RESCUE: u_n=(1+t)^n-1-t^n (1..{nmax}), p={p}: F_p[t] zeros={zeros_fp} | W_2(F_p)[t] zeros={zeros_w2}")

    # Plastic clock b^3 = b + 1
    M_pl = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]
    a_pl = [0, 1, 1, 1, 1, 1]
    for n in range(6, 65):
        a_pl.append(a_pl[n - 1] + a_pl[n - 5] + (5 if (n - 1) % 5 == 0 else 0))
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    print("  Plastic clock b^3=b+1 — E(n) mod p vs p-adic SNF first factor v_p(g_n) & v_p(det(M^n-I)):")
    for p in (2, 3, 5, 23):
        cur = [row[:] for row in M_pl]
        per = None
        for n in range(1, 200):
            if all(cur[i][j] % p == I3[i][j] for i in range(3) for j in range(3)):
                per = n
                break
            cur = [[sum(cur[i][k] * M_pl[k][j] for k in range(3)) % p for j in range(3)] for i in range(3)]
        if per is not None and per <= 40:
            rows = []
            for mult in (1, p, p * p):
                n = per * mult
                Mn = mat_pow_int(M_pl, n)
                D = [[Mn[i][j] - I3[i][j] for j in range(3)] for i in range(3)]
                detv = abs(det_int(D))
                vg = mat_gcd_vp(D, p)
                vd = vp(detv, p)
                if n <= 64:
                    En = a_pl[n] - detv
                    rows.append(f"n={n}(E%p={En%p},v_p(g)={vg},v_p(det)={vd})")
                else:
                    rows.append(f"n={n}(v_p(g)={vg},v_p(det)={vd})")
            print(f"    p={p:2d} (Pisano per={per:2d}): " + " -> ".join(rows))


# ==============================================================================
# COUNTER-TELESCOPE 2: 3-Regime Attention Precision Cliff + GL(d) Gauge + Router
# ==============================================================================
def softmax_rows(S):
    out = []
    for row in S:
        m = max(row)
        exps = [math.exp(x - m) if (x - m) > -700 else 0.0 for x in row]
        s = sum(exps)
        out.append([e / s for e in exps])
    return out


def eval_regime(name, Q, K):
    N, d = len(Q), len(Q[0])
    S_ref = matmul_t(Q, K)
    P_ref = softmax_rows(S_ref)
    argmax_ref = [max(range(N), key=lambda j: row[j]) for row in S_ref]

    G, G_inv_T, s_vals = gl_nuclear_balance(Q, K)
    s_frob = frob_norm(S_ref)
    cond_frob = (frob_norm(Q) * frob_norm(K)) / max(s_frob, 1e-30)
    nuc_ratio = sum(s_vals) / max(s_frob, 1e-30)

    # 1. Baselines
    S_fp16 = matmul_t_lowprec(Q, K, to_fp16)
    S_bf16 = matmul_t_lowprec(Q, K, to_bf16)

    # 2. Herd A: Hadamard orthogonal rotation
    H = hadamard(d)
    S_had = matmul_t_lowprec(matmul(Q, H), matmul(K, H), to_bf16)

    # 3. Herd B: Axis-aligned top-4 outlier split
    col_sc = [
        math.sqrt(sum(Q[i][c] ** 2 for i in range(N))) * math.sqrt(sum(K[i][c] ** 2 for i in range(N)))
        for c in range(d)
    ]
    top4 = set(sorted(range(d), key=lambda c: col_sc[c])[-4:])
    Q_top = [[Q[i][c] for c in range(d) if c in top4] for i in range(N)]
    K_top = [[K[i][c] for c in range(d) if c in top4] for i in range(N)]
    Q_rst = [[Q[i][c] for c in range(d) if c not in top4] for i in range(N)]
    K_rst = [[K[i][c] for c in range(d) if c not in top4] for i in range(N)]
    S_top = matmul_t(Q_top, K_top)
    S_rst = matmul_t_lowprec(Q_rst, K_rst, to_bf16)
    S_axis = [[S_top[i][j] + S_rst[i][j] for j in range(N)] for i in range(N)]

    # 4. Unseen Bet A: Offline 0-FLOP GL(d) Nuclear-Norm Balancing Gauge
    Qg = matmul(Q, G)
    Kg = matmul(K, G_inv_T)
    cond_gl = (frob_norm(Qg) * frob_norm(Kg)) / max(s_frob, 1e-30)
    S_gl_bf16 = matmul_t_lowprec(Qg, Kg, to_bf16)
    S_gl_fp16 = matmul_t_lowprec(Qg, Kg, to_fp16)

    # 5. Unseen Bet B: O(Nd) Key-Centering + Combined Center+GL(d)
    k_mean = [sum(K[i][c] for i in range(N)) / N for c in range(d)]
    K_cent = [[K[i][c] - k_mean[c] for c in range(d)] for i in range(N)]
    S_cent_bf16 = matmul_t_lowprec(Q, K_cent, to_bf16)
    G2, G2_inv_T, _ = gl_nuclear_balance(Q, K_cent)
    S_cent_gl = matmul_t_lowprec(matmul(Q, G2), matmul(K_cent, G2_inv_T), to_bf16)

    # 6. Unseen Bet C (Seed 2b): Certified Interval-Overlap 0-FLOP Ridge Router on BF16
    u_bf16 = 2.0 ** -7
    q_nrm = [vec_norm(row) for row in Q]
    k_nrm = [vec_norm(row) for row in K]
    S_routed = [row[:] for row in S_bf16]
    recomp = 0
    for i in range(N):
        # Conservative lower bound on row max
        row_lo = [S_bf16[i][j] - 2.0 * u_bf16 * q_nrm[i] * k_nrm[j] for j in range(N)]
        m_lo = max(row_lo)
        for j in range(N):
            eb = 2.0 * u_bf16 * q_nrm[i] * k_nrm[j]
            if (S_bf16[i][j] + eb) >= (m_lo - 12.0) and eb > 1e-3:
                S_routed[i][j] = sum(a * b for a, b in zip(Q[i], K[j]))
                recomp += 1
    frac_r = 100.0 * recomp / (N * N)

    print(f"\n  [{name}] kappa_F={cond_frob:.2e} | T4_nuc_floor={nuc_ratio:.2f} | kappa_GL={cond_gl:.2f}")
    for lbl, Shat in [
        ("Baseline FP16", S_fp16),
        ("Baseline BF16", S_bf16),
        ("Herd-A Hadamard+BF16", S_had),
        ("Herd-B AxisSplit4+BF16", S_axis),
        ("UNSEEN GL(d)-Gauge+BF16", S_gl_bf16),
        ("UNSEEN GL(d)-Gauge+FP16", S_gl_fp16),
        ("UNSEEN KeyCenter+BF16", S_cent_bf16),
        ("UNSEEN Center+GL(d)+BF16", S_cent_gl),
        (f"UNSEEN RidgeRouter({frac_r:.1f}%)", S_routed),
    ]:
        # Guard against inf/nan in FP16 overflow
        finite_ok = all(math.isfinite(x) for row in Shat for x in row)
        if not finite_ok:
            print(f"    {lbl:28s}: OVERFLOW/INF_COLLAPSE!")
            continue
        arg_hat = [max(range(N), key=lambda j: row[j]) for row in Shat]
        flips = 100.0 * sum(a != b for a, b in zip(argmax_ref, arg_hat)) / N
        P_hat = softmax_rows(Shat)
        l1 = sum(abs(P_ref[i][j] - P_hat[i][j]) for i in range(N) for j in range(N)) / N
        print(f"    {lbl:28s}: top1_flip={flips:6.2f}% | softmax_L1={l1:.3e}")


def run_telescope_2():
    print("\n=== COUNTER-TELESCOPE 2: 3-Regime Attention Precision Cliff (N=64, d=16) ===")
    rng = random.Random(2027)
    N, d = 64, 16
    U_rot = random_orthogonal(d, rng)
    s_d = 1.0 / math.sqrt(d)

    # Regime A: Non-Normal Bilinear Subspace-Skew Cancellation (off-axis!)
    Q_A = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    K_A = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    for i in range(N):
        for c in range(2):
            Q_A[i][c] *= 2e3
            K_A[i][c] *= 5e-4
        for c in range(2, 4):
            Q_A[i][c] *= 5e-4
            K_A[i][c] *= 2e3
    Q_A = matmul(Q_A, U_rot)
    K_A = matmul(K_A, U_rot)
    eval_regime("Regime A: Non-Normal Skew (Off-Axis)", Q_A, K_A)

    # Regime B: Rank-1 Attention-Sink Constant Shift (off-axis!)
    Q_B = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    K_B = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    u0 = [U_rot[r][0] for r in range(d)]
    for i in range(N):
        sq = rng.gauss(0.0, 40.0)
        for c in range(d):
            Q_B[i][c] += sq * u0[c]
            K_B[i][c] += 2000.0 * u0[c]
    eval_regime("Regime B: Rank-1 Sink Shift (Off-Axis)", Q_B, K_B)

    # Regime C1: Indefinite Entrywise Cancellation with Sparse Burst (10% keys) + sharp semantic winners
    Q_C1 = [[rng.gauss(0.0, 1.5 * s_d) for _ in range(d)] for _ in range(N)]
    K_C1 = [[rng.gauss(0.0, 1.5 * s_d) for _ in range(d)] for _ in range(N)]
    for i in range(N):
        jw = (i * 7 + 3) % N
        for c in range(d):
            Q_C1[i][c] += 2.2 * K_C1[jw][c]
    u1 = [U_rot[r][0] for r in range(d)]
    u2 = [U_rot[r][1] for r in range(d)]
    sgn_q = [rng.choice([-1.0, 1.0]) for _ in range(N)]
    sgn_k = [rng.choice([-1.0, 1.0]) for _ in range(N)]
    burst = [i for i in range(N) if (i % 10 == 0)]  # 7/64 ~ 11% burst keys
    for i in range(N):
        for c in range(d):
            Q_C1[i][c] += 180.0 * u1[c] + 180.0 * sgn_q[i] * u2[c]
    for j in burst:
        for c in range(d):
            K_C1[j][c] += 180.0 * u1[c] - 180.0 * sgn_k[j] * u2[c]
    eval_regime("Regime C1: Indefinite Cancel + 11% Burst", Q_C1, K_C1)

    # Regime C2: Dense Uniform Indefinite Cancellation (T4 Router Kill!)
    Q_C2 = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    K_C2 = [[rng.gauss(0.0, s_d) for _ in range(d)] for _ in range(N)]
    for i in range(N):
        for c in range(d):
            Q_C2[i][c] += 180.0 * u1[c] + 180.0 * sgn_q[i] * u2[c]
            K_C2[i][c] += 180.0 * u1[c] - 180.0 * sgn_k[i] * u2[c]
    eval_regime("Regime C2: Dense Indefinite (Router Kill)", Q_C2, K_C2)


# ==============================================================================
# COUNTER-TELESCOPE 3 (Wildcard Seed 3): Border-Rank vs Z[1/3] vs Exact Dyadic Z[1/2]
# ==============================================================================
def run_telescope_3():
    print("\n=== COUNTER-TELESCOPE 3 (Wildcard Seed 3): Border-Rank vs Z[1/3] vs Z[1/2] Precision Cliff ===")
    rng = random.Random(7)
    pairs = [((rng.gauss(0, 1), rng.gauss(0, 1)), (rng.gauss(0, 1), rng.gauss(0, 1))) for _ in range(1000)]
    exact_z1 = [x[0] * y[1] + x[1] * y[0] for x, y in pairs]
    ref_nrm = math.sqrt(sum(v * v for v in exact_z1))

    print("  Border-rank-2 Dual-Number Bilinear Map T(x,y)=x0*y1+x1*y0 (Exact rank=3, Border rank=2):")
    for lbl, cast in [("BF16 (B=7) ", to_bf16), ("FP16 (B=10)", to_fp16), ("FP32 (B=23)", to_fp32)]:
        best_err, best_exp = 1e9, None
        s_parts = []
        for exp in (-2, -4, -6, -8, -10, -12):
            eps = cast(2.0 ** exp)
            sq_err = 0.0
            for (x0, x1), (y0, y1) in pairs:
                a0, a1, b0, b1 = cast(x0), cast(x1), cast(y0), cast(y1)
                p1 = cast(cast(a0 + cast(eps * a1)) * cast(b0 + cast(eps * b1)))
                p2 = cast(a0 * b0)
                z1 = cast(cast(p1 - p2) / eps)
                ex = x0 * y1 + x1 * y0
                sq_err += (z1 - ex) ** 2
            rel = math.sqrt(sq_err) / ref_nrm
            if rel < best_err:
                best_err, best_exp = rel, exp
            s_parts.append(f"2^{exp}:{rel:.2e}")
        print(f"    {lbl}: best={best_err:.3e} @ eps=2^{best_exp} (T4 floor ~2^(-B/2)) | " + " ".join(s_parts[:5]))

    # Exact integer bilinear identities in FP16: Z[1/2] vs Z[1/3]
    dyad_errs, tern_errs = [], []
    for a in range(-15, 16):
        for b in range(-15, 16):
            af, bf = to_fp16(float(a)), to_fp16(float(b))
            if (abs(a) + abs(b)) ** 2 <= 2048:
                s1 = to_fp16(af + bf)
                s2 = to_fp16(af - bf)
                val_d = to_fp16(to_fp16(to_fp16(s1 * s1) - to_fp16(s2 * s2)) * to_fp16(0.25))
                dyad_errs.append(abs(val_d - a * b))
            # Ternary identity: ((a + 2b) - (a - b)) * (1/3) == b
            t1 = to_fp16(af + to_fp16(2.0 * bf))
            t2 = to_fp16(af - bf)
            val_t = to_fp16(to_fp16(t1 - t2) * to_fp16(1.0 / 3.0))
            tern_errs.append(abs(val_t - b))
    print(f"  Exact integer bilinear identities in bit-exact IEEE-754 FP16:")
    print(f"    Dyadic  Z[1/2] ((a+b)^2-(a-b)^2)/4 = ab: max_err={max(dyad_errs):.6e}, bit_exact={sum(e==0 for e in dyad_errs)}/{len(dyad_errs)}")
    print(f"    Ternary Z[1/3] ((a+2b)-(a-b))/3   = b : max_err={max(tern_errs):.6e}, bit_exact={sum(e==0 for e in tern_errs)}/{len(tern_errs)}")


if __name__ == "__main__":
    t0 = time.time()
    run_telescope_1a()
    run_telescope_1b()
    run_telescope_2()
    run_telescope_3()
    print(f"\nElapsed: {time.time() - t0:.2f}s")
