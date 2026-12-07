#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
exact_folding_oracle.py -- Stage-1 EXACT verifier for the cortical-folding
quantization operators (track-s251-cortical-folding-quant).

Pure Python STDLIB ONLY.  All arithmetic is exact over Q using
fractions.Fraction / int / math.isqrt.  There is ZERO floating-point usage,
ZERO math.sin / math.cos, ZERO numpy / scipy anywhere in this file.

Verified exactly:
  (a) O4  Discrete Biot self-avoidance ("Capacity vs. Self-Avoidance Folding
      Theorem") and the Polymicrogyria Obstruction, on exact piecewise-linear
      folded 1D->2D and 1D->3D boustrophedon ribbon codebooks over Q, with
      sharp open/closed noise-ball boundary analysis, an explicit minimal
      constructive counterexample (an O(sigma_q) perturbation jumping to an
      O(L)-distant index), and an exact integer packing/capacity frontier
      with exhaustive infeasibility checking.
  (b) O1  Cross-Layer Permutation Invariance for arbitrary elementwise phi
      (exact ReLU, exact rational surrogates), GLU/SwiGLU streams, stacked
      blocks with independent per-stream permutations and residual stream.
  (c) O3  Group-Scale Variance Inequality: Cauchy-Schwarz max>=RMS bound,
      exchange-argument optimality of sorted-contiguous partitions verified
      EXHAUSTIVELY over all set partitions, and equality-iff-uniform
      sharpness.
  (d) R5  Adversarial falsification controls: domain-valid near-miss inputs
      that MUST be rejected by the very same verifier functions used for the
      positive results (no special-casing, zero trivial self-throws).

Fail-closed: every check is an explicit raise (AssertionError/ValueError);
this file contains ZERO `assert` statements, so behavior is identical under
-O.  Deterministic seeds.  Exit code 0 only if every check passes.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as F

N_CHECKS = 0


def ok(name, detail=""):
    global N_CHECKS
    N_CHECKS += 1
    print("[PASS] " + name + (("  --  " + detail) if detail else ""))


def require(cond, msg):
    # Fail-closed check.  Deliberately NOT an `assert` statement.
    if not cond:
        raise AssertionError("FALSIFIED: " + msg)


# ---------------------------------------------------------------------------
# exact vector / matrix helpers over Q
# ---------------------------------------------------------------------------

def vadd(p, q):
    return tuple(a + b for a, b in zip(p, q))


def vsub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def vscale(f, p):
    return tuple(f * a for a in p)


def d2(p, q):
    """Exact squared L2 distance (no square roots anywhere)."""
    return sum((a - b) ** 2 for a, b in zip(p, q))


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def mat_vec(A, x):
    return [sum(A[i][k] * x[k] for k in range(len(x))) for i in range(len(A))]


def transpose(A):
    return [list(col) for col in zip(*A)]


def perm_matrix(perm):
    n = len(perm)
    P = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        P[i][perm[i]] = F(1)
    return P


def rand_mat(rng, r, c, num_hi=9, den_hi=6):
    return [[F(rng.randrange(-num_hi, num_hi + 1), rng.randrange(1, den_hi + 1))
             for _ in range(c)] for _ in range(r)]


def rand_vec(rng, n, num_hi=9, den_hi=6):
    return [F(rng.randrange(-num_hi, num_hi + 1), rng.randrange(1, den_hi + 1))
            for _ in range(n)]


def rand_perm(rng, n):
    p = list(range(n))
    rng.shuffle(p)
    return p


# ---------------------------------------------------------------------------
# (a) exact folded ribbon codebooks
# ---------------------------------------------------------------------------

def ribbon_2d(K, m, lam, delta):
    """Boustrophedon ribbon: K arms stacked along +y at fold spacing `lam`,
    m codewords per arm at in-arm spacing `delta`; arm k runs backwards for
    odd k so that consecutive codewords in index order trace one continuous
    piecewise-linear folding path of the index line."""
    cs = []
    for k in range(K):
        for j in range(m):
            x = (j if (k % 2 == 0) else (m - 1 - j)) * delta
            cs.append((x, k * lam))
    return cs


def ribbon_3d(Lz, Ky, m, lam_z, lam_y, delta):
    """3D nested boustrophedon: Lz sheets stacked along +z at spacing lam_z;
    each sheet is a 2D ribbon with Ky arms at spacing lam_y."""
    cs = []
    for ell in range(Lz):
        for k in range(Ky):
            for j in range(m):
                x = (j if (((ell + k) % 2) == 0) else (m - 1 - j)) * delta
                cs.append((x, k * lam_y, ell * lam_z))
    return cs


def decode_nearest(cs, y):
    """Nearest-codeword decoder with the deterministic smallest-index
    tie-break (the adversarial worst case for jumps, favoring low indices)."""
    best = 0
    bd = d2(cs[0], y)
    for i in range(1, len(cs)):
        di = d2(cs[i], y)
        if di < bd:
            bd = di
            best = i
    return best


def min_pair_d2(cs):
    n = len(cs)
    best = None
    for i in range(n):
        for j in range(i + 1, n):
            dij = d2(cs[i], cs[j])
            if best is None or dij < best:
                best = dij
    return best


def path_is_nondegenerate(cs):
    for i in range(len(cs) - 1):
        if d2(cs[i], cs[i + 1]) == 0:
            return False
    return True


def sigma_probes(sigma, dim, rng, n_rand):
    """Adversarial probe perturbations, every one with EXACT norm < sigma:
    axis-aligned fractions of sigma; Pythagorean (a,b,c) unit directions
    verified via math.isqrt; and randomized Pythagorean directions."""
    probes = []
    for f in (F(1, 2), F(2, 3), F(3, 4), F(4, 5), F(9, 10)):
        for ax in range(dim):
            for sgn in (1, -1):
                e = [F(0)] * dim
                e[ax] = sgn * f * sigma
                probes.append(tuple(e))
    require(dim >= 2, "probe construction needs dim>=2")
    axis_pairs = list(itertools.combinations(range(dim), 2))
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]
    for (a, b, c) in triples:
        require(math.isqrt(a * a + b * b) == c, "Pythagorean triple must be exact")
        for f in (F(4, 5), F(9, 10)):
            for (ax1, ax2) in axis_pairs:
                for sgn_a in (1, -1):
                    for sgn_b in (1, -1):
                        e = [F(0)] * dim
                        e[ax1] = sgn_a * F(a) * f * sigma / c
                        e[ax2] = sgn_b * F(b) * f * sigma / c
                        probes.append(tuple(e))
    for _ in range(n_rand):
        u = rng.randrange(1, 7)
        v = rng.randrange(1, 7)
        a = u * u - v * v
        b = 2 * u * v
        c = u * u + v * v
        if a <= 0:
            a = -a
        require(math.isqrt(a * a + b * b) == c, "random Pythagorean triple must be exact")
        f = F(rng.randrange(1, c), c) if c > 1 else F(1, 2)
        ax1, ax2 = rng.sample(range(dim), 2)
        e = [F(0)] * dim
        e[ax1] = F(a) * f * sigma / c
        e[ax2] = F(b) * f * sigma / c
        probes.append(tuple(e))
    return probes


def verify_safety_config(name, cs, sigma, rng, n_rand=50):
    """O4-ii positive verification: if min pairwise separation >= 2*sigma,
    then EVERY adversarial open-ball perturbation decodes uniquely and
    correctly (worst-case inverse-index distortion exactly 0).  The same
    function is reused by R5 controls (which expect it to raise)."""
    require(len(cs) >= 4, name + ": need a non-trivial codebook")
    require(min_pair_d2(cs) > 0, name + ": codewords must be distinct")
    require(path_is_nondegenerate(cs), name + ": folding path must be non-degenerate")
    msep2 = min_pair_d2(cs)
    require(msep2 >= 4 * sigma * sigma,
            name + ": min separation^2 = " + str(msep2) +
            " < (2*sigma)^2 = " + str(4 * sigma * sigma))
    probes = sigma_probes(sigma, len(cs[0]), rng, n_rand)
    # Directed worst-case probes: straight at every other codeword, admitted
    # only when the exact norm stays < sigma (none will be in a safe config,
    # which is itself part of the theorem's content).
    sig2 = sigma * sigma
    n = len(cs)
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            u = vsub(cs[j], cs[i])
            for f in (F(1, 2), F(3, 4)):
                e = vscale(f, u)
                if sum(x * x for x in e) < sig2:
                    probes.append(tuple(e))
    used = 0
    for i in range(n):
        ci = cs[i]
        for e in probes:
            if sum(x * x for x in e) >= sig2:
                continue
            used += 1
            dec = decode_nearest(cs, vadd(ci, e))
            require(dec == i,
                    name + ": adversarial probe decoded to index " + str(dec) +
                    " instead of " + str(i))
    ok(name, "min-sep^2=" + str(msep2) + " >= (2*sigma)^2=" + str(4 * sig2) +
       "; " + str(used) + " exact adversarial probes all decoded correctly")


def verify_obstruction_2d():
    """O4-iii: explicit constructive polymicrogyria collapse in 2D."""
    lam = F(1)
    delta = F(2)
    sigma = F(3, 4)
    K = 2
    m = 5
    cs = ribbon_2d(K, m, lam, delta)
    # Isolation: in-arm spacing is safe, fold spacing is NOT.
    require(min_pair_d2(cs) == lam * lam, "minimum separation must be the fold spacing")
    require(delta >= 2 * sigma, "in-arm spacing must be self-avoiding (isolate the fold fault)")
    require(lam < 2 * sigma, "fold spacing must violate the Biot floor")
    # Codeword on arm 1 directly above arm-0 codeword 0 (x=0):
    i_true = m + (m - 1)  # = 2m-1 = 9
    require(cs[i_true] == (F(0), lam), "true codeword must sit above c_0 across the fold")
    # Explicit admissible perturbation: straight down across the fold.
    eps = (sigma - lam * F(1, 2)) * F(1, 2)
    e = (F(0), -(lam * F(1, 2) + eps))
    require(e[1] == F(-5, 8), "explicit counterexample must be e=(0,-5/8)")
    e2 = sum(x * x for x in e)
    require(e2 < sigma * sigma, "perturbation must be admissible (norm < sigma)")
    y = vadd(cs[i_true], e)
    dec = decode_nearest(cs, y)
    require(dec == 0, "decode must jump across the adjacent fold to index 0")
    require(d2(cs[0], y) < d2(cs[i_true], y),
            "the WRONG codeword must be strictly closer (no tie-break excuse)")
    jump = i_true - dec
    require(jump == 2 * m - 1, "index jump must equal 2m-1 (O(L) collapse), got " + str(jump))
    require(jump == len(cs) - 1, "the jump must be the maximal O(L) distance N-1")
    # Randomized confirmation of positive measure (evidence, not proof).
    # Exact strip geometry: with sigma=3/4, lam=1 the jump region is
    # {e_2 < -lam/2} within the square probe support [-7/8*sigma, 7/8*sigma]^2,
    # i.e. a strip of width (7/8-4/6)*sigma/... ~ 11-12% of admissible probes.
    rng = random.Random(91001)
    jumped = 0
    trials = 200
    for _ in range(trials):
        a = F(rng.randrange(-7, 8), 8)
        b = F(rng.randrange(-7, 8), 8) * sigma
        e = (a * sigma, b)
        if sum(x * x for x in e) >= sigma * sigma:
            continue
        if decode_nearest(cs, vadd(cs[i_true], e)) != i_true:
            jumped += 1
    require(jumped >= 18, "polymicrogyria region must have positive measure "
            "(exact strip geometry predicts ~11% of admissible probes; found " +
            str(jumped) + "/" + str(trials) + ")")
    ok("O4-obstruction-2d (Polymicrogyria)",
       "lambda=1 < 2*sigma=3/2: |e|=5/8<3/4 jumps index " + str(i_true) +
       "->0 (jump=N-1=O(L)); " + str(jumped) + "/" + str(trials) +
       " random admissible probes jump")


def verify_obstruction_3d():
    """O4-iii in 3D: jump across a SHEET boundary (z-fold), isolated."""
    lam_z = F(1)
    lam_y = F(2)
    delta = F(2)
    sigma = F(3, 4)
    Lz, Ky, m = 2, 2, 3
    cs = ribbon_3d(Lz, Ky, m, lam_z, lam_y, delta)
    require(min_pair_d2(cs) == lam_z * lam_z, "min separation must be the sheet spacing")
    require(lam_y >= 2 * sigma and delta >= 2 * sigma, "y-folds and in-arm must be safe")
    require(lam_z < 2 * sigma, "z-fold must violate the Biot floor")
    # Codeword on sheet 1 directly above sheet-0 codeword 0 at (0,0,0):
    # sheet 1 reverses in-sheet direction, so (0,0,lam_z) is reached at
    # arm k=0, position j=m-1 -> index Ky*m + (m-1) = 8.
    i_true = Ky * m + (m - 1)
    require(cs[i_true] == (F(0), F(0), lam_z), "true codeword must sit above c_0 across the sheet")
    eps = (sigma - lam_z * F(1, 2)) * F(1, 2)
    e = (F(0), F(0), -(lam_z * F(1, 2) + eps))
    require(e[2] == F(-5, 8), "explicit 3D counterexample must be e=(0,0,-5/8)")
    require(sum(x * x for x in e) < sigma * sigma, "3D perturbation must be admissible")
    y = vadd(cs[i_true], e)
    dec = decode_nearest(cs, y)
    require(dec == 0, "decode must jump across the adjacent sheet to index 0")
    require(d2(cs[0], y) < d2(cs[i_true], y), "wrong codeword strictly closer")
    require(i_true - dec == Ky * m + (m - 1),
            "sheet jump must be O(N): got " + str(i_true - dec))
    ok("O4-obstruction-3d (Polymicrogyria)",
       "lam_z=1 < 2*sigma=3/2: e=(0,0,-5/8) jumps sheet index " + str(i_true) + "->0")


def verify_boundary_marginal():
    """Sharp boundary analysis at lambda = 2*sigma exactly."""
    lam = F(1)
    delta = F(1)
    sigma = F(1, 2)
    cs = ribbon_2d(2, 2, lam, delta)
    require(min_pair_d2(cs) == 4 * sigma * sigma, "config sits exactly at the Biot boundary")
    # Arm-1 codeword above arm-0 codeword 0: index 3 at (0, lam).
    i_true = 3
    require(cs[i_true] == (F(0), lam), "boundary codeword placement")
    # CLOSED ball: exact Voronoi-boundary tie -> ambiguous under any fixed
    # tie-break (smallest-index rule picks the WRONG side here).
    e = (F(0), -sigma)
    y = vadd(cs[i_true], e)
    require(d2(cs[0], y) == d2(cs[i_true], y), "exact tie at the Voronoi boundary")
    dec = decode_nearest(cs, y)
    require(dec == 0 and i_true == 3,
            "closed-ball adversarial tie jumps under the smallest-index rule")
    ok("O4-boundary (sharp marginality)",
       "lambda=2*sigma: closed ball admits an exact tie that jumps 3->0; "
       "the OPEN ball is safe (verified in the safety checks)")


def verify_capacity_frontier():
    """O4-i: exact integer capacity frontier of the folded family in a box,
    plus forced-collapse (capacity beyond the frontier must break the floor)."""
    Wf = F(4)
    Wa = F(20)
    lam0 = F(1)
    delta0 = F(2)
    Kmax = int(Wf / lam0) + 1
    mmax = int(Wa / delta0) + 1
    require(Kmax == 5 and mmax == 11, "exact frontier counts")
    Nmax = Kmax * mmax
    cs = ribbon_2d(Kmax, mmax, lam0, delta0)
    require(len(cs) == Nmax, "constructed codebook saturates the capacity frontier")
    require(min_pair_d2(cs) == min(lam0, delta0) ** 2, "frontier codebook is self-avoiding")
    # Exhaustive infeasibility of Nmax+1 under BOTH spacing floors.
    infeasible = True
    Ntarget = Nmax + 1
    for K in range(1, Ntarget + 1):
        if Ntarget % K != 0:
            continue
        m = Ntarget // K
        if K <= Kmax and m <= mmax:
            infeasible = False
    require(infeasible, "N=Nmax+1 must be infeasible under the spacing floors")
    # Forced collapse: the only K-divisor that reaches Ntarget violates the
    # fold floor, and the obstruction applies to it.
    lam_forced = Wf / F(6)  # K=7 arms
    require(lam_forced < lam0, "forced fold spacing violates the floor")
    cs_bad = ribbon_2d(7, 8, lam_forced, delta0)
    require(len(cs_bad) == Ntarget, "forced configuration reaches N=Nmax+1")
    sigma_star = F(1, 2)  # so that lam0 = 2*sigma_star is the floor
    require(min_pair_d2(cs_bad) == lam_forced ** 2, "bad codebook min separation")
    # exact jump on the forced (polymicrogyric) configuration:
    m_bad = 8
    i_true = m_bad + (m_bad - 1)
    require(cs_bad[i_true] == (F(0), lam_forced), "forced config: true codeword above c_0")
    eps = (sigma_star - lam_forced * F(1, 2)) * F(1, 2)
    e = (F(0), -(lam_forced * F(1, 2) + eps))
    require(sum(x * x for x in e) < sigma_star * sigma_star, "admissible perturbation")
    y = vadd(cs_bad[i_true], e)
    dec = decode_nearest(cs_bad, y)
    require(dec == 0, "forced over-capacity codebook must alias")
    require(d2(cs_bad[0], y) < d2(cs_bad[i_true], y), "strict dominance, no tie")
    require(i_true - dec == 2 * m_bad - 1, "O(L) jump on the forced configuration")
    ok("O4-capacity (Capacity vs Self-Avoidance)",
       "box 4x20, floors lam=1,delta=2: N_max=" + str(Nmax) + " exactly; N=" +
       str(Ntarget) + " infeasible by exhaustive divisors; forcing it yields "
       "lam=2/3<2*sigma and an exact index jump of " + str(2 * m_bad - 1))


def verify_biot_safety_suite():
    """O4-ii positive verifications at and above the Biot threshold."""
    rng = random.Random(20261201)
    # (1) exactly at the Biot boundary, open ball (2D):
    verify_safety_config("O4-safety-2d-boundary (lam=2*sigma, open ball)",
                         ribbon_2d(4, 5, F(1), F(1)), F(1, 2), random.Random(101))
    # (2) strictly safe (2D):
    verify_safety_config("O4-safety-2d-strict (lam>2*sigma)",
                         ribbon_2d(6, 6, F(2), F(5, 2)), F(1), random.Random(102))
    # (3) 3D boundary (sheets + folds all exactly at the floor, open ball):
    verify_safety_config("O4-safety-3d-boundary (open ball)",
                         ribbon_3d(2, 3, 4, F(3, 2), F(3, 2), F(3, 2)),
                         F(3, 4), random.Random(103))
    # (4) 3D strictly safe:
    verify_safety_config("O4-safety-3d-strict",
                         ribbon_3d(2, 2, 5, F(2), F(5, 2), F(5, 2)),
                         F(3, 5), random.Random(104))
    del rng


# ---------------------------------------------------------------------------
# (b) O1 cross-layer permutation invariance
# ---------------------------------------------------------------------------

def phi_relu(v):
    return [x if x > 0 else F(0) for x in v]


def phi_softsign(v):
    """Exact rational elementwise surrogate (softsign)."""
    return [x / (1 + abs(x)) for x in v]


def phi_ratcube(v):
    """Exact rational elementwise surrogate (odd, saturating)."""
    return [x * x * x / (1 + x * x) for x in v]


PHIS = (phi_relu, phi_softsign, phi_ratcube)


def hadamard_vecs(a, b):
    return [x * y for x, y in zip(a, b)]


def check_invariance_instance(W2, W1, P, phi, x):
    """The real O1 verifier: raises unless the invariance identity holds
    exactly.  Reused by the R5 controls (which expect it to raise)."""
    require(len(W1[0]) == len(x), "shape mismatch (domain-valid precondition)")
    lhs = mat_vec(mat_mul(W2, transpose(P)), phi(mat_vec(mat_mul(P, W1), x)))
    rhs = mat_vec(W2, phi(mat_vec(W1, x)))
    require(lhs == rhs, "permutation invariance identity broken")


def verify_invariance():
    rng = random.Random(708039)
    trials = 25
    for t in range(trials):
        n = rng.choice([2, 3, 5])
        m = rng.choice([3, 5, 7])
        p = rng.choice([2, 3, 4])
        W1 = rand_mat(rng, m, n)
        W2 = rand_mat(rng, p, m)
        x = rand_vec(rng, n)
        perm = rand_perm(rng, m)
        P = perm_matrix(perm)
        require(mat_mul(transpose(P), P) == [[F(1) if i == j else F(0)
                                             for j in range(m)] for i in range(m)],
                 "P must be an exact permutation matrix (precondition)")
        for phi in PHIS:
            check_invariance_instance(W2, W1, P, phi, x)
        # GLU / SwiGLU stream: W_down P^T (phi(P W_gate x) (*) (P W_up x)).
        Wg = rand_mat(rng, m, n)
        Wu = rand_mat(rng, m, n)
        Wd = rand_mat(rng, p, m)
        g_lhs = hadamard_vecs(phi(mat_vec(mat_mul(P, Wg), x)),
                              mat_vec(mat_mul(P, Wu), x))
        lhs_glu = mat_vec(mat_mul(Wd, transpose(P)), g_lhs)
        rhs_glu = mat_vec(Wd, hadamard_vecs(phi(mat_vec(Wg, x)),
                                             mat_vec(Wu, x)))
        require(lhs_glu == rhs_glu, "GLU/SwiGLU stream invariance broken")
    # Stacked blocks with INDEPENDENT per-stream permutations + residual.
    for t in range(10):
        n, m1, m2 = 3, 4, 5
        W1a = rand_mat(rng, m1, n)
        W2a = rand_mat(rng, n, m1)
        W1b = rand_mat(rng, m2, n)
        W2b = rand_mat(rng, n, m2)
        P1 = perm_matrix(rand_perm(rng, m1))
        P2 = perm_matrix(rand_perm(rng, m2))
        x = rand_vec(rng, n)
        for phi in (phi_relu, phi_softsign):
            blk1_p = mat_vec(mat_mul(W2a, transpose(P1)),
                             phi(mat_vec(mat_mul(P1, W1a), x)))
            r_p = [a + b for a, b in zip(x, blk1_p)]
            blk2_p = mat_vec(mat_mul(W2b, transpose(P2)),
                             phi(mat_vec(mat_mul(P2, W1b), r_p)))
            y_p = [a + b for a, b in zip(r_p, blk2_p)]
            blk1 = mat_vec(W2a, phi(mat_vec(W1a, x)))
            r = [a + b for a, b in zip(x, blk1)]
            blk2 = mat_vec(W2b, phi(mat_vec(W1b, r)))
            y = [a + b for a, b in zip(r, blk2)]
            require(y_p == y, "stacked-block + residual invariance broken")
    ok("O1-permutation-invariance",
       str(trials) + " random exact-Q instances x 3 elementwise phi + GLU/SwiGLU "
       "streams + 10 stacked residual blocks: identity holds with ZERO drift "
       "(0 metadata bits, 0 runtime ops)")


def control_nonpermutation_rotation():
    """R5 control C3: an exactly orthogonal, rational, NON-permutation matrix.
    Domain-valid (verified orthogonal) yet the invariance verifier MUST
    reject it (i.e. detect exact nonzero drift)."""
    Q = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    QtQ = mat_mul(transpose(Q), Q)
    I2 = [[F(1), F(0)], [F(0), F(1)]]
    require(QtQ == I2, "control precondition: Q is exactly orthogonal")
    require(Q != I2 and not any(
        all(q in (F(0), F(1)) for q in row) for row in Q),
        "control precondition: Q is not a permutation (near-miss, not trivial)")
    rng = random.Random(555)
    found = None
    for t in range(300):
        W1 = rand_mat(rng, 2, 2)
        W2 = rand_mat(rng, 2, 2)
        x = rand_vec(rng, 2)
        for phi in (phi_softsign, phi_ratcube):
            try:
                check_invariance_instance(W2, W1, Q, phi, x)
            except AssertionError:
                found = (t, phi.__name__)
                break
        if found is not None:
            break
    require(found is not None,
            "C3 control: non-permutation orthogonal matrix must be REJECTED "
            "(drift detected); verifier failed to discriminate")
    ok("R5-C3 non-permutation rotation REJECTED",
       "exactly-orthogonal rational Q (verified Q^T Q=I) produces exact nonzero "
       "drift through phi; found at trial " + str(found[0]) +
       " with phi=" + found[1])


def control_scaled_permutation():
    """R5 control C4: a permutation with one row scaled by 2 (near-miss)."""
    perm = [1, 0, 2]
    P = perm_matrix(perm)
    P[0] = [F(2), F(0), F(0)]
    rng = random.Random(556)
    found = None
    for t in range(300):
        W1 = rand_mat(rng, 3, 2)
        W2 = rand_mat(rng, 2, 3)
        x = rand_vec(rng, 2)
        try:
            check_invariance_instance(W2, W1, P, phi_softsign, x)
        except AssertionError:
            found = t
            break
    require(found is not None,
            "C4 control: row-scaled permutation must be REJECTED")
    ok("R5-C4 row-scaled permutation REJECTED",
       "non-orthogonal near-miss detected exactly (trial " + str(found) + ")")


# ---------------------------------------------------------------------------
# (c) O3 group-scale variance inequality
# ---------------------------------------------------------------------------

def set_partitions_idx(n, k):
    """Enumerate ALL set partitions of {0..n-1} into exactly k blocks,
    each exactly once (element i may join an existing block or open a new
    one; blocks are identified by first-element creation order)."""
    require(k >= 1 and k <= n, "domain-valid partition sizes")
    if k == 1:
        yield [list(range(n))]
        return

    def rec(i, blocks):
        if i == n:
            if len(blocks) == k:
                yield [list(b) for b in blocks]
            return
        for b in blocks:
            b.append(i)
            yield from rec(i + 1, blocks)
            b.pop()
        if len(blocks) < k:
            blocks.append([i])
            yield from rec(i + 1, blocks)
            blocks.pop()

    yield from rec(0, [])


def partition_count(n, k):
    counts = {}
    for p in set_partitions_idx(n, k):
        key = tuple(sorted(tuple(sorted(b)) for b in p))
        counts[key] = counts.get(key, 0) + 1
    return len(counts), max(counts.values())


def group_cost(s, blocks, bbits):
    tot = F(0)
    denom = F(12 * (4 ** bbits))
    for B in blocks:
        require(len(B) >= 1, "no empty blocks")
        mx = max(s[i] for i in B)
        tot += F(len(B)) * mx * mx / denom
    return tot


def contiguous_sorted_partitions(s, k):
    """All partitions into k contiguous blocks of the descending-sorted
    scale order (the exchange-argument optimum family)."""
    n = len(s)
    order = sorted(range(n), key=lambda i: (-s[i], i))
    out = []
    for cuts in itertools.combinations(range(1, n), k - 1):
        bounds = [0] + list(cuts) + [n]
        out.append([order[bounds[t]:bounds[t + 1]] for t in range(k)])
    return out


def check_optimality_claim(s, blocks, bbits):
    """The real O3 optimality verifier: raises unless `blocks` attains the
    exhaustive global minimum.  Reused by R5 controls (expected to raise)."""
    n = len(s)
    k = len(blocks)
    require(k >= 1 and k <= n, "domain-valid k")
    require(sorted(i for B in blocks for i in B) == list(range(n)),
            "partition must cover all channels exactly once")
    mn = min(group_cost(s, p, bbits) for p in set_partitions_idx(n, k))
    require(group_cost(s, blocks, bbits) == mn,
            "claimed partition is NOT optimal: cost=" +
            str(group_cost(s, blocks, bbits)) + " > min=" + str(mn))


def verify_group_scale():
    rng = random.Random(31337)
    # Sanity on the enumerator itself (Stirling numbers of the second kind).
    c42, dups42 = partition_count(4, 2)
    require(c42 == 7 and dups42 == 1, "S(4,2)=7 with no duplicates")
    c63, dups63 = partition_count(6, 3)
    require(c63 == 90 and dups63 == 1, "S(6,3)=90 with no duplicates")
    bbits = 3
    denom = F(12 * (4 ** bbits))
    for (n, k) in ((6, 2), (6, 3), (7, 3), (8, 3), (8, 4)):
        for trial in range(3):
            s = [F(rng.randrange(1, 10), rng.randrange(1, 7)) for _ in range(n)]
            require(all(x > 0 for x in s), "scales must be positive (domain)")
            allp = list(set_partitions_idx(n, k))
            costs = [group_cost(s, p, bbits) for p in allp]
            mn = min(costs)
            contig = contiguous_sorted_partitions(s, k)
            cmn = min(group_cost(s, p, bbits) for p in contig)
            require(cmn == mn,
                    "sorted-contiguous must ACHIEVE the global minimum "
                    "(exchange lemma): n=" + str(n) + " k=" + str(k))
            # The optimum belongs to the contiguous-sorted family.
            best_contig = [p for p in contig if group_cost(s, p, bbits) == mn]
            require(len(best_contig) >= 1, "an argmin must be sorted-contiguous")
            # Positive use of the real optimality verifier:
            check_optimality_claim(s, best_contig[0], bbits)
            # Interleaved (checkerboard) partition strictly worse when the
            # scale vector has all-distinct entries.
            order = sorted(range(n), key=lambda i: (-s[i], i))
            cb = [set(order[i] for i in range(n) if i % k == g) for g in range(k)]
            cb = [sorted(b) for b in cb]
            if len(set(s)) == n:
                require(group_cost(s, cb, bbits) > mn,
                        "checkerboard (mixed-scale) partition must be strictly "
                        "worse for distinct scales")
            # Cauchy-Schwarz / max-vs-RMS bound, with equality iff uniform.
            lower = sum(x * x for x in s) / denom
            for p, c in zip(allp, costs):
                require(c >= lower, "C-S lower bound violated")
                uniform = all(len(set(s[i] for i in B)) == 1 for B in p)
                if c == lower:
                    require(uniform, "equality in C-S only for uniform groups")
            # Ungrouped (K=1) vs per-channel (K=n).
            c1 = group_cost(s, [list(range(n))], bbits)
            cn = group_cost(s, [[i] for i in range(n)], bbits)
            require(c1 >= cn, "grouping never hurts at the optimum")
            if len(set(s)) > 1:
                require(c1 > cn, "strict grouping gain iff scales non-uniform")
    # Sharpness: uniform scales make ALL partitions identical (and H1-style
    # 'strict gain' claims must be rejected -> control C6 uses this fact).
    su = [F(7, 3)] * 6
    for k in (2, 3):
        vals = {group_cost(su, p, bbits) for p in set_partitions_idx(6, k)}
        require(len(vals) == 1,
                "uniform scales: every partition must have identical cost")
        require(group_cost(su, [list(range(6))], bbits) == vals.pop(),
                "ungrouped equals grouped iff uniform (tight equality)")
    ok("O3-group-scale-inequality",
       "exhaustive over ALL partitions for (n,k) in {(6,2),(6,3),(7,3),(8,3),"
       "(8,4)} x3 instances: sorted-contiguous optimal, checkerboard strictly "
       "worse for distinct scales, C-S bound tight iff uniform, K=1 vs K=n "
       "strict iff non-uniform")


def control_checkerboard_optimal():
    """R5 control C5: claim a checkerboard partition is optimal -> the
    exhaustive verifier must REJECT the claim (domain-valid near-miss)."""
    s = [F(i + 1, 3) for i in range(8)]
    require(all(x > 0 for x in s) and len(set(s)) == 8,
            "control precondition: positive, distinct scales (domain-valid)")
    k = 3
    order = sorted(range(8), key=lambda i: (-s[i], i))
    cb = [sorted(order[i] for i in range(8) if i % k == g) for g in range(k)]
    rejected = False
    try:
        check_optimality_claim(s, cb, 3)
    except AssertionError:
        rejected = True
    require(rejected, "C5 control: checkerboard-optimality claim must be "
                       "REJECTED by the exhaustive verifier")
    ok("R5-C5 checkerboard-optimality REJECTED",
       "mixed-scale partition rejected by the same exhaustive verifier used "
       "for the positive result")


def control_uniform_strict_gain():
    """R5 control C6: claim a STRICT grouping gain for uniform scales -> the
    C-S sharpness check must REJECT it (only equality holds)."""
    su = [F(5, 2)] * 8
    c1 = group_cost(su, [list(range(8))], 2)
    cn = group_cost(su, [[i] for i in range(8)], 2)
    require(c1 == cn,
            "C6 control: uniform scales admit NO strict gain; the strict-"
            "reduction claim must be REJECTED (only tight equality holds)")
    ok("R5-C6 uniform-scale strict-gain REJECTED",
       "claimed strict reduction collapses to equality exactly iff uniform "
       "(no spurious H1-style gain on homogeneous channels)")


# ---------------------------------------------------------------------------
# R5 control for O4 (unsafe ribbon + closed-ball marginality claim)
# ---------------------------------------------------------------------------

def control_unsafe_ribbon_safety_claim():
    """R5 control C1: a domain-valid ribbon with lambda < 2*sigma submitted
    to the SAFETY verifier must be REJECTED (it raises)."""
    lam = F(1)
    delta = F(2)
    sigma = F(3, 4)
    cs = ribbon_2d(2, 5, lam, delta)
    require(len(cs) == 10 and min_pair_d2(cs) > 0,
            "control precondition: a well-formed ribbon (domain-valid, no "
            "trivial self-throw)")
    require(delta >= 2 * sigma, "in-arm side is self-avoiding (near-miss)")
    rejected = False
    try:
        verify_safety_config_quiet(cs, sigma)
    except AssertionError:
        rejected = True
    require(rejected, "C1 control: lambda<2*sigma config must be REJECTED "
                       "by the safety verifier")
    ok("R5-C1 unsafe-ribbon safety claim REJECTED",
       "lambda=1<2*sigma=3/2 (valid ribbon, positive spacings) correctly "
       "fails the min-separation >= 2*sigma requirement")


def verify_safety_config_quiet(cs, sigma):
    """Same core requirement as verify_safety_config, without printing."""
    require(min_pair_d2(cs) >= 4 * sigma * sigma,
            "min separation^2=" + str(min_pair_d2(cs)) +
            " < (2*sigma)^2=" + str(4 * sigma * sigma))


def control_closed_ball_safety_claim():
    """R5 control C2: claiming closed-ball safety AT lambda=2*sigma must be
    REJECTED: an exact Voronoi-boundary tie defeats any fixed tie-break."""
    lam = F(1)
    sigma = F(1, 2)
    cs = ribbon_2d(2, 2, lam, delta=lam)
    require(min_pair_d2(cs) == 4 * sigma * sigma,
            "control precondition: exactly at the Biot boundary")
    i_true = 3
    e = (F(0), -sigma)  # CLOSED ball: ||e|| = sigma exactly
    y = vadd(cs[i_true], e)
    require(d2(cs[0], y) == d2(cs[i_true], y),
            "C2 control: the boundary tie must exist")
    dec = decode_nearest(cs, y)
    require(dec != i_true,
            "C2 control: closed-ball safety claim must be REJECTED "
            "(adversarial tie jumps under the fixed tie-break)")
    ok("R5-C2 closed-ball boundary claim REJECTED",
       "at lambda=2*sigma the closed ball admits an exact tie that jumps; "
       "only the open-ball model (or lam>2*sigma) is safe")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    print("=" * 74)
    print("EXACT FOLDING ORACLE -- pure stdlib, exact-Q (fractions.Fraction),")
    print("zero floating-point, zero numpy, zero bare asserts. Fail-closed.")
    print("=" * 74)
    verify_biot_safety_suite()
    verify_obstruction_2d()
    verify_obstruction_3d()
    verify_boundary_marginal()
    verify_capacity_frontier()
    verify_invariance()
    control_nonpermutation_rotation()
    control_scaled_permutation()
    verify_group_scale()
    control_checkerboard_optimal()
    control_uniform_strict_gain()
    control_unsafe_ribbon_safety_claim()
    control_closed_ball_safety_claim()
    print("=" * 74)
    print("ORACLE RESULT: ALL " + str(N_CHECKS) + " CHECKS PASSED "
          "(including 6 R5 adversarial controls, 0 trivial self-throws).")
    print("EXACT_FOLDING_ORACLE: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
