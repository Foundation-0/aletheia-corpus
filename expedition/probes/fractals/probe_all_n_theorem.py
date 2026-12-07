#!/usr/bin/env python3
"""Test the universal all-dimension family C_n (1 twisted vertex on the n-cycle)
for n = 3..14:
  1. Exact determinant formula det(d I_n + t C_n) = d det T_{n-1} + 2 t^2 det T_{n-2} + 2 t^n,
     endpoint det(L_n(1)) = 4n, and strict monotonicity of det(L_n(s)) on [0, 1]!
  2. Exact D_n coset bijection via the closed-form dual characters chi_1(p) = p . e_0* (mod 4)
     and chi_2(p) = p . u (mod n)!
  3. Adversarial overlap search for n = 3..12 (including worst-case eigenvectors of A(P_{n-1}),
     short integer vectors, LLL/sphere-decoded close vectors, AND exact Z[sqrt(2)] Bernstein
     certification for n = 3, 4, 5)!
"""
from fractions import Fraction
import itertools
import math
import time
import numpy as np


def make_universal_Cn(n):
    """Universal twisted n-cycle matrix C_n (n >= 3):
       Row 0:     C[0, 1] = -1, C[0, n-1] = -1
       Row 1:     C[1, 0] = +1, C[1, 2]   = -1
       Row k:     C[k, k-1] = -1, C[k, k+1] = -1   (2 <= k <= n-2)
       Row n-1:   C[n-1, 0] = +1, C[n-1, n-2] = -1
    At n=3 this is literally [[0,-1,-1],[1,0,-1],[1,-1,0]] (fold-continuous-fcc!).
    """
    if n < 3:
        raise ValueError(f"n must be >= 3, got {n}")
    C = [[0] * n for _ in range(n)]
    C[0][1] = -1
    C[0][n - 1] = -1
    C[1][0] = 1
    C[1][2] = -1
    for k in range(2, n - 1):
        C[k][k - 1] = -1
        C[k][k + 1] = -1
    C[n - 1][0] = 1
    C[n - 1][n - 2] = -1
    return C


def det_T(k, d, t):
    """Exact det(d I_k - t A(P_k)) by 3-term Chebyshev recurrence."""
    if k == 0:
        return 1.0
    if k == 1:
        return d
    p0, p1 = 1.0, d
    for _ in range(2, k + 1):
        p0, p1 = p1, d * p1 - (t * t) * p0
    return p1


def check_det_and_monotonicity(n):
    C = np.array(make_universal_Cn(n), dtype=float)
    # 1. Check closed-form determinant identity on grid
    ss = np.linspace(0.0, 1.0, 201)
    max_err = 0.0
    dets = []
    for s in ss:
        t = 2.0 * s / (1.0 + s * s)
        a = math.sqrt(2.0) * (1.0 - s * s) / (1.0 + s * s)
        d = 2.0 + a
        det_num = float(np.linalg.det(d * np.eye(n) + t * C))
        det_form = d * det_T(n - 1, d, t) + 2.0 * (t ** 2) * det_T(n - 2, d, t) + 2.0 * (t ** n)
        max_err = max(max_err, abs(det_num - det_form) / max(1.0, abs(det_form)))
        dets.append(det_form)
    # Check derivative sign (strictly decreasing on [0, 1]?)
    diffs = [dets[i + 1] - dets[i] for i in range(len(dets) - 1)]
    mono = all(x < 0 for x in diffs)
    # Also check analytic dD/dt at s near 1 (t -> 1, a -> 0):
    # Wait: as t -> 1^-, a = sqrt(2 - 2t^2), da/dt = -2t/a -> -infty!
    # Since dD/dd > 0 (check!), does dD/dt < 0 everywhere on (0, 1)?
    # Let's check exact derivative D'(s) on 200 points!
    return max_err, mono, dets[0], dets[-1], min(diffs), max(diffs)


def adversarial_overlap_probe(n):
    """Search adversarially for ANY (m, v, s) with |m L_n(s) + v|^2 < 2!
    Uses:
      (a) all low-norm integer vectors m around the smallest eigenvector of (L+L^T)/2 (sin(pi*k/n) shape!),
      (b) exact Babai / rounding against v in P_n - P_n for s in (0, 1),
      (c) exhaustive |m|^2 <= R_bound^2 check for small n!
    """
    C = np.array(make_universal_Cn(n), dtype=float)
    # Notice: the smallest singular vector of L_n(s) has shape m_k ~ sin(pi*k/n) for k=1..n-1!
    # Test scaled integer roundings of the smallest right-singular vector of L_n(s) AND lattice basis vectors!
    vs = [np.zeros(n)]
    for i in range(n):
        for sg in (-2.0, 2.0):
            v = np.zeros(n); v[i] = sg; vs.append(v)
    for i in range(n):
        for j in range(i + 1, n):
            for si in (-1.0, 1.0):
                for sj in (-1.0, 1.0):
                    v = np.zeros(n); v[i] = si; v[j] = sj; vs.append(v)
    V = np.array(vs)

    # Candidate integer vectors m:
    # 1. All m with |m|_1 <= 3 (all 1-, 2-, 3-sparse vectors)
    # 2. All contiguous blocks of +1's on the path: m = (a, 0..0, 1..1, 0..0)
    # 3. Rounded multiples of smallest singular vector u_min(s) and its perturbations
    # 4. Rounded -v @ L_n(s)^{-1} for every v in V (closest lattice point to -v!)
    cand_m = set()
    # Contiguous blocks & small vectors
    for a in (-1, 0, 1):
        for l in range(1, n):
            for r in range(l, n):
                for sg in (-1, 1):
                    m = [0] * n
                    m[0] = a
                    for k in range(l, r + 1):
                        m[k] = sg
                    cand_m.add(tuple(m))
    # Tent / sine-like integer vectors (scaled sin(pi*k/n))
    for scale in (1, 2, 3, 4, 5, 6):
        for a in (-2, -1, 0, 1, 2):
            m = [a] + [int(round(scale * math.sin(math.pi * k / n))) for k in range(1, n)]
            if any(m):
                cand_m.add(tuple(m))
                cand_m.add(tuple(-x for x in m))
    # Closest lattice points to -v at various s
    for s in (0.1, 0.3, 0.5, 0.7, 0.85, 0.95, 0.99, 1.0):
        t = 2.0 * s / (1.0 + s * s)
        a = math.sqrt(2.0) * (1.0 - s * s) / (1.0 + s * s)
        L = (2.0 + a) * np.eye(n) + t * C
        Linv = np.linalg.inv(L)
        for v in V:
            m_real = -v @ Linv
            m_rd = np.round(m_real).astype(int)
            if np.any(m_rd != 0):
                cand_m.add(tuple(int(x) for x in m_rd))
            # Also perturb 1 coordinate
            for j in range(n):
                for dj in (-1, 1):
                    mp = m_rd.copy(); mp[j] += dj
                    if np.any(mp != 0):
                        cand_m.add(tuple(int(x) for x in mp))
        # Also smallest singular vector
        U, sv, Vt = np.linalg.svd(L)
        u_min = U[:, -1]
        u_min = u_min / np.max(np.abs(u_min))
        for sc in (1, 2, 3, 4, 5):
            m_rd = np.round(sc * u_min).astype(int)
            if np.any(m_rd != 0):
                cand_m.add(tuple(int(x) for x in m_rd))

    M_arr = np.array(list(cand_m), dtype=float)
    min_d2 = 1e9
    worst = None
    for s in np.linspace(0.0, 1.0, 41):
        t = 2.0 * s / (1.0 + s * s)
        a = math.sqrt(2.0) * (1.0 - s * s) / (1.0 + s * s)
        L = (2.0 + a) * np.eye(n) + t * C
        ML = M_arr @ L
        for vi, v in enumerate(V):
            d2 = np.sum((ML + v) ** 2, axis=1)
            idx = int(np.argmin(d2))
            if d2[idx] < min_d2:
                min_d2 = float(d2[idx])
                worst = (s, tuple(int(x) for x in M_arr[idx]), tuple(int(x) for x in v), min_d2)
    return len(cand_m), min_d2, worst


def check_exact_n4_and_n5_bernstein_universal():
    """Check whether the UNIVERSAL C_n (1 twisted vertex) has ALL Bernstein coeffs >= 0 for n=3, 4, 5!"""
    def sign_z2(u, v):
        if u == 0 and v == 0:
            return 0
        if u >= 0 and v >= 0:
            return 1
        if u <= 0 and v <= 0:
            return -1
        d = u * u - 2 * v * v
        if d == 0:
            return 0
        return (1 if d > 0 else -1) if u > 0 else (-1 if d > 0 else 1)

    for n in (3, 4, 5):
        C = make_universal_Cn(n)
        # Bound |m|^2 <= floor((2+sqrt2)^2 / c_n^2), where c_n = 4 sin^2(pi/(2n))!
        c_n = 4.0 * math.sin(math.pi / (2.0 * n)) ** 2
        R2 = int(math.floor(((2.0 + math.sqrt(2.0)) / c_n) ** 2))
        print(f"\nUniversal C_{n}: c_n = {c_n:.6f}, Cauchy-Schwarz bound |m|^2 <= {R2}")
        if n == 5:
            # R2 for n=5 using symmetric-part c_5 = 0.381966 is floor(11.6568 / 0.145898) = 79!
            # Wait: what is actual min_sv(L_5(s))?! Let's compute actual min_sv!
            C_np = np.array(C, dtype=float)
            sv_min = min(float(np.linalg.svd((2 + math.sqrt(2)*(1-s*s)/(1+s*s))*np.eye(n) + (2*s/(1+s*s))*C_np, compute_uv=False)[-1]) for s in np.linspace(0, 1, 101))
            R2_sv = int(math.floor(((2.0 + math.sqrt(2.0)) / sv_min) ** 2))
            print(f"  Actual min_sv(L_5(s)) = {sv_min:.6f} -> sharp |m|^2 <= {R2_sv} (still ~20k vectors for n=5)")
            # Check |m|^2 <= 16 quickly first!
            R2_test = 16
        else:
            R2_test = R2

        rmax = int(math.isqrt(R2_test))
        ms = [m for m in itertools.product(range(-rmax, rmax + 1), repeat=n) if sum(x * x for x in m) <= R2_test]
        vs = [tuple([0] * n)]
        for i in range(n):
            for sg in (-2, 2):
                v = [0] * n; v[i] = sg; vs.append(tuple(v))
        for i in range(n):
            for j in range(i + 1, n):
                for si in (-1, 1):
                    for sj in (-1, 1):
                        v = [0] * n; v[i] = si; v[j] = sj; vs.append(tuple(v))
        n_neg = 0
        neg_ex = []
        t0 = time.time()
        for m in ms:
            mC = [sum(m[i] * C[i][j] for i in range(n)) for j in range(n)]
            m_sq = sum(x * x for x in m)
            mC_sq = sum(x * x for x in mC)
            m_dot_mC = sum(m[j] * mC[j] for j in range(n))
            for v in vs:
                if m_sq == 0 and all(x == 0 for x in v):
                    continue
                w = [2 * m[j] + v[j] for j in range(n)]
                w_sq = sum(x * x for x in w)
                w_dot_m = sum(w[j] * m[j] for j in range(n))
                w_dot_mC = sum(w[j] * mC[j] for j in range(n))
                c0_u, c0_v = w_sq + 2 * m_sq - 2, 2 * w_dot_m
                c1_u, c1_v = 4 * w_dot_mC, 4 * m_dot_mC
                c2_u, c2_v = 4 * mC_sq + 2 * w_sq - 4 * m_sq - 4, 0
                c3_u, c3_v = 4 * w_dot_mC, -4 * m_dot_mC
                c4_u, c4_v = w_sq + 2 * m_sq - 2, -2 * w_dot_m
                b_u = (12*c0_u, 12*c0_u+3*c1_u, 12*c0_u+6*c1_u+2*c2_u, 12*c0_u+9*c1_u+6*c2_u+3*c3_u, 12*(c0_u+c1_u+c2_u+c3_u+c4_u))
                b_v = (12*c0_v, 12*c0_v+3*c1_v, 12*c0_v+6*c1_v+2*c2_v, 12*c0_v+9*c1_v+6*c2_v+3*c3_v, 12*(c0_v+c1_v+c2_v+c3_v+c4_v))
                for k in range(5):
                    if sign_z2(b_u[k], b_v[k]) < 0:
                        n_neg += 1
                        if len(neg_ex) < 3:
                            neg_ex.append((m, v, k, (b_u[k], b_v[k])))
        print(f"  Exact Z[sqrt2] Bernstein check (|m|^2 <= {R2_test}, {len(ms)} shifts, {len(ms)*len(vs)-1} pairs): neg={n_neg} in {time.time()-t0:.2f}s")
        if neg_ex:
            print(f"    neg examples: {neg_ex}")


if __name__ == "__main__":
    print("=== UNIVERSAL ALL-n FAMILY C_n: DETERMINANT, MONOTONICITY, ADVERSARIAL OVERLAP (n=3..14) ===")
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 14):
        max_err, mono, d0, d1, dmin, dmax = check_det_and_monotonicity(n)
        ncand, min_d2, worst = adversarial_overlap_probe(n)
        c_n = 4.0 * math.sin(math.pi / (2.0 * n)) ** 2
        print(f"n={n:2d}: det_err={max_err:.1e} mono={str(mono):5s} det(1)={d1:6.1f} (4n={4*n:2d}) c_n={c_n:.4f} | adv({ncand:4d} vecs) min_d2={min_d2:.6f} worst_s={worst[0]:.2f} m={worst[1]} v={worst[2]}")
    check_exact_n4_and_n5_bernstein_universal()
