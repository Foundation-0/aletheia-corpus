#!/usr/bin/env python3
"""Exact integer verification of Braid 3:
Universal Skew-Commutator & Time-Ordered Bilinear Obstruction:
  - Door 75 Kharaghani Lemma 2 exact correction: D = sum (A_{2r-1} A_{2r}^T - A_{2r} A_{2r-1}^T) = 0
    (counterexample (I_3, P_3, 0^6) + paired non-even cancellation witness on n=5 + mutation test)
  - Door 71 / Meta-02 qLDPC time-ordered commutator K_pi = sum_{t<u} X_t Z_u^T (mod 2)
    (static CSS H_X H_Z^T = 0 holds for BOTH pi_bad and pi_good, yet K_pi != 0 breaks pi_bad!)
  - Door 65 / math0#430 Strassen 3-slice commutator bound on MM222:
    n + rk([A, B]) / 2 = 4 + 4/2 = 6 (exact single-projection Koszul ceiling vs rank 7).

R4-compliant: stdlib int only, 0 bare asserts, deterministic JSON output.
"""

import json
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Basic exact integer matrix primitives
# ---------------------------------------------------------------------------
def mat_zeros(r: int, c: int):
    return [[0] * c for _ in range(r)]


def mat_add(A, B, sign: int = 1):
    return [[A[i][j] + sign * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_neg(A):
    return [[-x for x in row] for row in A]


def mat_tr(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_mul(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    require(k == len(B), "Matrix dimension mismatch")
    out = mat_zeros(r, c)
    for i in range(r):
        for t in range(k):
            a_it = A[i][t]
            if a_it != 0:
                for j in range(c):
                    out[i][j] += a_it * B[t][j]
    return out


def mat_mod(A, m: int):
    return [[x % m for x in row] for row in A]


def is_zero(A) -> bool:
    return all(x == 0 for row in A for x in row)


def circulant(first_row):
    n = len(first_row)
    return [[first_row[(j - i) % n] for j in range(n)] for i in range(n)]


def reversal_mat(n: int):
    return [[1 if j == n - 1 - i else 0 for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# Shared Bare Operator: Bilinear Skew-Commutator & Ordered Commutator
# ---------------------------------------------------------------------------
def skew_gram(A, B):
    """Omega(A, B) = A B^T - B A^T."""
    return mat_add(mat_mul(A, mat_tr(B)), mat_mul(B, mat_tr(A)), sign=-1)


def aggregate_amicability_defect(pairs):
    """D = sum_r (A_{2r-1} A_{2r}^T - A_{2r} A_{2r-1}^T)."""
    n = len(pairs[0][0])
    acc = mat_zeros(n, n)
    for A, B in pairs:
        acc = mat_add(acc, skew_gram(A, B), sign=1)
    return acc


def ordered_commutator_mod2(X_layers, Z_layers):
    """K_pi = sum_{t < u} X_t Z_u^T (mod 2)."""
    D = len(X_layers)
    require(D == len(Z_layers), "Layer count mismatch")
    r_x, r_z = len(X_layers[0]), len(Z_layers[0])
    acc = mat_zeros(r_x, r_z)
    for t in range(D):
        for u in range(t + 1, D):
            acc = mat_add(acc, mat_mul(X_layers[t], mat_tr(Z_layers[u])), sign=1)
    return mat_mod(acc, 2)


# ---------------------------------------------------------------------------
# 1. Door 75: Exact Kharaghani 8-Block Matrix (from KharaghaniWeighing.lean)
# ---------------------------------------------------------------------------
def build_kharaghani_8block(blocks, R):
    """Exact 8x8 block layout from Door 75 KharaghaniWeighing.lean lines 615-631."""
    a, b, c, d, e, f, g, h = blocks
    aT, bT, cT, dT, eT, fT, gT, hT = [mat_tr(x) for x in blocks]
    def mulR(M): return mat_mul(M, R)
    grid = [
        [a, b, mulR(d), mulR(c), mulR(f), mulR(e), mulR(h), mulR(g)],
        [mat_neg(b), a, mulR(c), mat_neg(mulR(d)), mulR(e), mat_neg(mulR(f)), mulR(g), mat_neg(mulR(h))],
        [mat_neg(mulR(d)), mat_neg(mulR(c)), a, b, mat_neg(mulR(hT)), mulR(gT), mulR(fT), mat_neg(mulR(eT))],
        [mat_neg(mulR(c)), mulR(d), mat_neg(b), a, mulR(gT), mulR(hT), mat_neg(mulR(eT)), mat_neg(mulR(fT))],
        [mat_neg(mulR(f)), mat_neg(mulR(e)), mulR(hT), mat_neg(mulR(gT)), a, b, mat_neg(mulR(dT)), mulR(cT)],
        [mat_neg(mulR(e)), mulR(f), mat_neg(mulR(gT)), mat_neg(mulR(hT)), mat_neg(b), a, mulR(cT), mulR(dT)],
        [mat_neg(mulR(h)), mat_neg(mulR(g)), mat_neg(mulR(fT)), mulR(eT), mulR(dT), mat_neg(mulR(cT)), a, b],
        [mat_neg(mulR(g)), mulR(h), mulR(eT), mulR(fT), mat_neg(mulR(cT)), mat_neg(mulR(dT)), mat_neg(b), a],
    ]
    n = len(a)
    full = mat_zeros(8 * n, 8 * n)
    for br in range(8):
        for bc in range(8):
            B = grid[br][bc]
            for i in range(n):
                for j in range(n):
                    full[br * n + i][bc * n + j] = B[i][j]
    return full


def extract_block(M, n: int, br: int, bc: int):
    return [[M[br * n + i][bc * n + j] for j in range(n)] for i in range(n)]


def verify_door75_kharaghani():
    # (a) Exact counterexample (I_3, P_3, 0,0,0,0,0,0): commuting + zero off-lag PAF, yet D != 0!
    I3 = circulant([1, 0, 0])
    P3 = circulant([0, 1, 0])
    Z3 = mat_zeros(3, 3)
    R3 = reversal_mat(3)
    require(mat_mul(I3, P3) == mat_mul(P3, I3), "I3 and P3 must commute")
    blocks_bad = [I3, P3, Z3, Z3, Z3, Z3, Z3, Z3]
    defect_bad = aggregate_amicability_defect([(I3, P3), (Z3, Z3), (Z3, Z3), (Z3, Z3)])
    require(defect_bad == mat_add(mat_tr(P3), P3, sign=-1) and (not is_zero(defect_bad)),
            "Counterexample defect should equal P^T - P != 0")
    M_bad = build_kharaghani_8block(blocks_bad, R3)
    G_bad = mat_mul(M_bad, mat_tr(M_bad))
    off_ba = extract_block(G_bad, 3, 1, 0)
    off_ab = extract_block(G_bad, 3, 0, 1)
    require(off_ba == defect_bad and off_ab == mat_neg(defect_bad),
            "Kharaghani Gram off-diagonal did not match defect exactly")

    # (b) Exact paired non-even cancellation witness on n=5:
    # U non-symmetric, V = U^T non-symmetric, S symmetric => U+V symmetric => D = 0!
    U5 = circulant([1, 1, 0, 0, 0])
    V5 = mat_tr(U5)  # circulant [1, 0, 0, 0, 1]
    S5 = circulant([0, 1, 0, 0, 1])
    Z5 = mat_zeros(5, 5)
    R5 = reversal_mat(5)
    require(U5 != mat_tr(U5) and V5 != mat_tr(V5) and S5 == mat_tr(S5), "Symmetry setup failed")
    blocks_good = [U5, S5, V5, S5, Z5, Z5, Z5, Z5]
    defect_good = aggregate_amicability_defect([(U5, S5), (V5, S5), (Z5, Z5), (Z5, Z5)])
    require(is_zero(defect_good), "Paired non-even cancellation should force D == 0")
    M_good = build_kharaghani_8block(blocks_good, R5)
    G_good = mat_mul(M_good, mat_tr(M_good))
    diag_expected = mat_add(
        mat_add(mat_mul(U5, mat_tr(U5)), mat_mul(V5, mat_tr(V5)), 1),
        mat_add(mat_mul(S5, mat_tr(S5)), mat_mul(S5, mat_tr(S5)), 1),
        1,
    )
    for br in range(8):
        for bc in range(8):
            blk = extract_block(G_good, 5, br, bc)
            if br == bc:
                require(blk == diag_expected, f"Diagonal block ({br},{bc}) mismatch")
            else:
                require(is_zero(blk), f"Off-diagonal block ({br},{bc}) should vanish")

    # (c) Mutation test: break V5 symmetry cancellation by changing V5 first row to [1, 1, 0, 0, 0] (= U5)
    blocks_mut = [U5, S5, U5, S5, Z5, Z5, Z5, Z5]
    defect_mut = aggregate_amicability_defect([(U5, S5), (U5, S5), (Z5, Z5), (Z5, Z5)])
    M_mut = build_kharaghani_8block(blocks_mut, R5)
    G_mut = mat_mul(M_mut, mat_tr(M_mut))
    require((not is_zero(defect_mut)) and extract_block(G_mut, 5, 1, 0) == defect_mut,
            "Mutation test failed to trigger nonzero off-diagonal Gram")

    return {
        "counterexample_I3_P3_defect_nonzero": True,
        "paired_noneven_n5_all_56_offdiag_zero": True,
        "mutation_detected": True,
    }


# ---------------------------------------------------------------------------
# 2. Door 71 / Meta-02: Time-Ordered Commutator K_pi vs Static CSS
# ---------------------------------------------------------------------------
def verify_door71_ordered_commutator():
    HX = [[1, 1, 1, 1]]
    HZ = [[1, 1, 1, 1]]
    require(is_zero(mat_mod(mat_mul(HX, mat_tr(HZ)), 2)), "Static CSS condition failed")

    # Schedule pi_bad: X_1=[1,1,0,0], X_2=[0,0,1,1]; Z_1=[1,0,0,0], Z_2=[0,1,1,1]
    X_bad = [[[1, 1, 0, 0]], [[0, 0, 1, 1]]]
    Z_bad = [[[1, 0, 0, 0]], [[0, 1, 1, 1]]]
    require(mat_add(X_bad[0], X_bad[1]) == HX and mat_add(Z_bad[0], Z_bad[1]) == HZ, "Bad schedule sum mismatch")
    K_bad = ordered_commutator_mod2(X_bad, Z_bad)
    require(K_bad == [[1]], f"Expected K_bad == [[1]], got {K_bad}")

    # Schedule pi_good: X_1=[1,1,0,0], X_2=[0,0,1,1]; Z_1=[0,0,1,1], Z_2=[1,1,0,0]
    X_good = [[[1, 1, 0, 0]], [[0, 0, 1, 1]]]
    Z_good = [[[0, 0, 1, 1]], [[1, 1, 0, 0]]]
    require(mat_add(X_good[0], X_good[1]) == HX and mat_add(Z_good[0], Z_good[1]) == HZ, "Good schedule sum mismatch")
    K_good = ordered_commutator_mod2(X_good, Z_good)
    require(K_good == [[0]], f"Expected K_good == [[0]], got {K_good}")

    # Cut at tick c=1 on X-ancilla in pi_good: hook data error e = X_2^T = [0,0,1,1] (weight 2)
    # and relative Z-readout m = (sum_{1<t<u} X_t Z_u^T) = 0 (since only t=2 remains after c=1).
    hook_data = X_good[1][0]
    hook_wt = sum(hook_data)
    require(hook_wt == 2, f"Expected cut hook weight 2, got {hook_wt}")

    return {
        "static_css_zero": True,
        "K_pi_bad_mod2": K_bad[0][0],
        "K_pi_good_mod2": K_good[0][0],
        "pi_good_cut1_hook_weight": hook_wt,
    }


# ---------------------------------------------------------------------------
# 3. Door 65 / math0#430: Strassen 3-Slice Commutator Lower Bound on MM222
# ---------------------------------------------------------------------------
def exact_int_rank_mod_p(A, p: int = 1000003) -> int:
    """Exact rank over F_p (exact lower bound on rank over Q/C; exact when entries in {-1,0,1} & diagonal)."""
    M = [[x % p for x in row] for row in A]
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[r][j]) % p for j in range(n)]
        r += 1
    return r


def verify_door65_strassen_commutator():
    # For MM222 (n=4), take 3 slices (I_4, A, B) where A = E12 (x) I2, B = E21 (x) I2.
    # [A, B] = (E11 - E22) (x) I2 = diag(1, 1, -1, -1), rank = 4.
    # Strassen 3-slice equation: R(I_4, A, B) >= 4 + rk([A, B]) / 2 = 6 (Koszul single-projection cap).
    A = [
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ]
    B = [
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 0, 0],
    ]
    comm = mat_add(mat_mul(A, B), mat_mul(B, A), sign=-1)
    expected = [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, -1, 0],
        [0, 0, 0, -1],
    ]
    require(comm == expected, f"MM222 slice commutator mismatch: {comm}")
    rk = exact_int_rank_mod_p(comm)
    require(rk == 4, f"Expected commutator rank 4, got {rk}")
    strassen_lb = 4 + rk // 2
    require(strassen_lb == 6, f"Expected Strassen bound 6, got {strassen_lb}")
    return {"mm222_comm_rank": rk, "strassen_3slice_lower_bound": strassen_lb}


def main() -> int:
    report = {
        "check": "check_braid2_skew_commutator_and_amicability",
        "status": "PASS",
        "door75_kharaghani": verify_door75_kharaghani(),
        "door71_ordered_commutator": verify_door71_ordered_commutator(),
        "door65_strassen_commutator": verify_door65_strassen_commutator(),
    }
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
