#!/usr/bin/env python3
"""
shard2_quick_oracle.py — exact CPU-only falsification oracle (stdlib only, <10 s).

Tests the 3 most concrete quantitative claims across SAVANT Shard 2A (ML/Kernels)
and Shard 2B (Physics/Logic), as mapped in:
  retro_catchall_lpi480/SAVANT_SHARD2A_ML_DISCOVERY_MAP.md
  retro_catchall_lpi480/SAVANT_SHARD2B_PHYS_DISCOVERY_MAP.md

  TEST 1 (Shard 2B, Exec Top-10 #1 / HUNT2 C1, map lines 19, 71):
    Retraced damping can AMPLIFY: U=[[2,1],[1,1]], D=diag(3/4,1/4),
    R=U^-1 D U  =>  ||R e1||^2 = 41/16 > 1 while rho(R)=3/4 < 1,
    and the exact metric-defect identity I - R^T R = U^T (H - D H D) U, H=U^-T U^-1.
    Source witness: DEF_CERT_STABILITY_STUDY.md:27971-27974.

  TEST 2 (Shard 2A, Exec Top-10 #1 / HUNT2 C2 / HUNT4 L3-L4, map lines 19, 120, 312):
    0-FLOP GL(d) congruence gauge: for any Q,K (N x d),
      inf_{G in GL(d)} ||QG||_F * ||K G^-T||_F = ||Q K^T||_*   (nuclear norm),
    attained at the balanced factor G* = A^-1/2 (A^1/2 B A^1/2)^1/4, A=Q^T Q, B=K^T K,
    with exact logit invariance Q G* (K G*^-T)^T = Q K^T.
    Source: kernels#124 x River-1 x LPI-481 (kappa_F 2.06e6 -> 3.73 claim bundle).

  TEST 3 (Shard 2B, Exec Top-10 #3 / HUNT2 C3 / HUNT3 U4, map lines 21, 71, 107):
    Section-carry cocycle: for base b, any normalized section s of Z/b^2 -> Z/b
    (s(0)=0, s(x) = x mod b) has carry c_s(x,y) = (s(x)+s(y)-s(x+y))/b with
      (a) cocycle identity c(x,y)+c(x+y,z) = c(y,z)+c(x,y+z)  (mod b),
      (b) sum_x c_s(x,1) = s(1) === 1 (mod b),
      (c) therefore NO normalized section is carry-free everywhere.
    Source: SWARM_UNIVERSAL_DEFECT_REPORT.md:30106-30163.

Exit code 0 iff every assertion passes.
"""
import math
import random
import sys
import time
from fractions import Fraction as F

T0 = time.time()
FAILS = []


def report(name, ok, detail):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}\n       {detail}")
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- matrix helpers
def eye(n):
    return [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def transpose(A):
    return [list(row) for row in zip(*A)]


def fro(A):
    return math.sqrt(sum(x * x for row in A for x in row))


def maxabs_diff(A, B):
    return max(abs(a - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def jacobi_eig(A, tol=1e-15, max_sweeps=100):
    """Eigen-decomposition of a small symmetric matrix. Returns (evals, V) with
    A = V diag(evals) V^T (columns of V are eigenvectors)."""
    n = len(A)
    a = [row[:] for row in A]
    v = eye(n)
    for _ in range(max_sweeps):
        off, p, q = 0.0, 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > off:
                    off, p, q = abs(a[i][j]), i, j
        if off < tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        theta = (aqq - app) / (2.0 * apq)
        t = (1.0 if theta >= 0 else -1.0) / (abs(theta) + math.sqrt(theta * theta + 1.0))
        c = 1.0 / math.sqrt(t * t + 1.0)
        s = t * c
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
        a[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = (c * c - s * s) * apq + s * c * (app - aqq)
        for k in range(n):
            vkp, vkq = v[k][p], v[k][q]
            v[k][p] = c * vkp - s * vkq
            v[k][q] = s * vkp + c * vkq
    return [a[i][i] for i in range(n)], v


def sym_pow(A, p):
    """A^p for symmetric PSD A via eigendecomposition (tiny negative evals clamped)."""
    evals, V = jacobi_eig(A)
    D = [[0.0] * len(A) for _ in range(len(A))]
    for i, lam in enumerate(evals):
        D[i][i] = max(lam, 0.0) ** p
    return matmul(matmul(V, D), transpose(V))


def inv(A):
    """Gauss-Jordan inverse of a small nonsingular matrix."""
    n = len(A)
    M = [row[:] + e for row, e in zip(A, eye(n))]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ValueError("singular")
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [x / d for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [row[n:] for row in M]


# =========================================================== TEST 1 (Shard 2B)
def test1_retraced_damping_amplifies():
    U = [[F(2), F(1)], [F(1), F(1)]]
    D = [[F(3, 4), F(0)], [F(0), F(1, 4)]]
    Uinv = [[F(1), F(-1)], [F(-1), F(2)]]  # det(U)=1

    def mm(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

    def mt(A):
        return [[A[j][i] for j in range(2)] for i in range(2)]

    R = mm(mm(Uinv, D), U)
    Re1 = [R[0][0], R[1][0]]
    norm2 = Re1[0] ** 2 + Re1[1] ** 2
    ok1 = norm2 == F(41, 16)

    # spectral radius: eigenvalues of R equal those of D (similar); verify exactly
    tr = R[0][0] + R[1][1]
    det = R[0][0] * R[1][1] - R[0][1] * R[1][0]
    lam1, lam2 = F(3, 4), F(1, 4)
    ok2 = (tr == lam1 + lam2) and (det == lam1 * lam2) and max(lam1, lam2) < 1

    # metric-defect identity: I - R^T R = U^T (H - D H D) U, H = U^-T U^-1
    H = mm(mt(Uinv), Uinv)
    I2 = [[F(1), F(0)], [F(0), F(1)]]
    lhs = [[I2[i][j] - sum(R[k][i] * R[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    HDhD = [[H[i][j] - sum(D[i][k] * H[k][l] * D[l][j] for k in range(2) for l in range(2))
             for j in range(2)] for i in range(2)]
    rhs = mm(mt(U), mm(HDhD, U))
    ok3 = lhs == rhs

    report("TEST1 Shard2B retraced-damping amplification (41/16 witness)",
           ok1 and ok2 and ok3,
           f"||Re1||^2 = {norm2} (claim 41/16>1: {ok1}); tr={tr}, det={det}, "
           f"rho(R)=3/4<1 exact: {ok2}; I-R^T R = U^T(H-DHD)U exact: {ok3}")


# =========================================================== TEST 2 (Shard 2A)
def test2_gld_nuclear_norm_floor():
    rng = random.Random(47)
    d, N = 3, 5
    # deterministic search for integer Q,K with SPD Gram matrices
    for attempt in range(200):
        Q = [[float(rng.randint(-4, 4)) for _ in range(d)] for _ in range(N)]
        K = [[float(rng.randint(-4, 4)) for _ in range(d)] for _ in range(N)]
        A = matmul(transpose(Q), Q)
        B = matmul(transpose(K), K)
        evA, _ = jacobi_eig(A)
        evB, _ = jacobi_eig(B)
        if min(evA) > 1e-9 and min(evB) > 1e-9:
            break
    else:
        report("TEST2 setup", False, "could not build SPD witness")
        return

    M = matmul(Q, transpose(K))                      # N x N logit matrix
    S = matmul(matmul(sym_pow(A, 0.5), B), sym_pow(A, 0.5))   # A^1/2 B A^1/2
    evS, _ = jacobi_eig(S)
    nuclear = sum(math.sqrt(max(l, 0.0)) for l in evS)        # ||QK^T||_*

    Gstar = matmul(matmul(sym_pow(A, -0.5), sym_pow(S, 0.25)), eye(d))
    Gstar_inv = inv(Gstar)
    Qg = matmul(Q, Gstar)
    Kg = matmul(K, transpose(Gstar_inv))             # K G*^-T
    prod_star = fro(Qg) * fro(Kg)

    ok_floor = abs(prod_star - nuclear) <= 1e-8 * max(1.0, nuclear)

    # exact logit invariance under the congruence
    logits_new = matmul(Qg, transpose(Kg))
    ok_inv = maxabs_diff(logits_new, M) <= 1e-9 * max(1.0, maxabs_diff(M, [[0.0]*N]*N) + 1.0)

    # random G must never beat the floor (falsification direction)
    worst = float("inf")
    for _ in range(300):
        G = [[rng.gauss(0, 1) for _ in range(d)] for _ in range(d)]
        try:
            Gi = inv(G)
        except ValueError:
            continue
        p = fro(matmul(Q, G)) * fro(matmul(K, transpose(Gi)))
        worst = min(worst, p)
    ok_dom = worst >= nuclear - 1e-7 * max(1.0, nuclear)

    prod_I = fro(Q) * fro(K)
    report("TEST2 Shard2A GL(d) gauge floor = nuclear norm ||QK^T||_*",
           ok_floor and ok_inv and ok_dom,
           f"nuclear={nuclear:.12f}; product at balanced G*={prod_star:.12f} "
           f"(match: {ok_floor}); logit invariance max|diff|<=1e-9: {ok_inv}; "
           f"min product over 300 random G={worst:.6f} >= floor: {ok_dom}; "
           f"product at G=I={prod_I:.6f} (gauge gain x{prod_I/nuclear:.4f})")


# =========================================================== TEST 3 (Shard 2B)
def test3_section_carry_cocycle():
    total_sections = 0
    bad_cocycle = bad_sum = carry_free = noninteger = 0
    for b in (2, 3, 4, 5):
        # normalized sections s: {0..b-1} -> {0..b^2-1}, s(0)=0, s(x) ≡ x (mod b)
        choices = [[x + k * b for k in range(b)] for x in range(1, b)]
        def rec(i, s):
            nonlocal total_sections, bad_cocycle, bad_sum, carry_free, noninteger
            if i == len(choices):
                total_sections += 1
                s = [0] + s
                # carry table; must be integer-valued
                c = {}
                for x in range(b):
                    for y in range(b):
                        num = s[x] + s[y] - s[(x + y) % b]
                        if num % b != 0:
                            noninteger += 1
                        c[(x, y)] = num // b
                # (a) cocycle identity mod b
                for x in range(b):
                    for y in range(b):
                        for z in range(b):
                            if (c[(x, y)] + c[((x + y) % b, z)] - c[(y, z)]
                                    - c[(x, (y + z) % b)]) % b != 0:
                                bad_cocycle += 1
                # (b) sum_x c_s(x,1) = s(1) === 1 (mod b)
                tot = sum(c[(x, 1)] for x in range(b))
                if tot != s[1] or tot % b != 1 % b:
                    bad_sum += 1
                # (c) no normalized section is carry-free everywhere (mod b)
                if all(v % b == 0 for v in c.values()):
                    carry_free += 1
                return
            for v in choices[i]:
                rec(i + 1, s + [v])
        rec(0, [])
    ok = (bad_cocycle == 0 and bad_sum == 0 and carry_free == 0 and noninteger == 0
          and total_sections == sum(b ** (b - 1) for b in (2, 3, 4, 5)))
    report("TEST3 Shard2B section-carry cocycle: no normalized section is carry-free",
           ok,
           f"b in {{2,3,4,5}}: {total_sections} normalized sections enumerated exhaustively; "
           f"cocycle violations={bad_cocycle}; sum_x c_s(x,1) != s(1) or not ===1 mod b: {bad_sum}; "
           f"carry-free sections found={carry_free} (claim: 0); non-integer carries={noninteger}")


def main():
    print("shard2_quick_oracle.py — CPU-only exact falsification oracle")
    print(f"python {sys.version.split()[0]}, stdlib only\n")
    test1_retraced_damping_amplifies()
    test2_gld_nuclear_norm_floor()
    test3_section_carry_cocycle()
    dt = time.time() - T0
    print(f"\nruntime: {dt:.2f}s (budget 10s)")
    if FAILS:
        print(f"VERDICT: {len(FAILS)} FAILURE(S): {FAILS}")
        sys.exit(1)
    print("VERDICT: ALL 3 CLAIM BUNDLES SURVIVE EXACT/Numerical FALSIFICATION")


if __name__ == "__main__":
    main()
