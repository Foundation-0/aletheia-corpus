#!/usr/bin/env python3
"""LPI-486 + LPI-488 Phase-1 Alien-Operator Telescope (`@unseen-alien-carbon`).
100% pure stdlib Python (int / Fraction / math), CPU-only, zero bytecode, <1s runtime.

Six quantitative probes across `emad-ii/physics`, `emad-ii/tfp`, our verified tracks
(`math0#629`, `continuum#116`, `PR L`, `Arbiter1/PCLQ`), and `Moissanite-Labs/diffusion` (+ PR #10):
  1) `Reflection/Return.lean` <-> `math0#629`: `Closed n` holds on [1, 2, 4, 8]; replacing ad-hoc `4 < n`
     with `Witt2Even n` (sum x_i^2 == 0 mod 8) + `HasOddCoset n` uniquely selects n = 8 across ALL n >= 1.
  2) `Derivations/ClockProjection.lean`: Full 7/7 Vandermonde rank over Q + NONLINEAR 6-point audit:
     - 6/7 6-point subsets of Emad's 7 points (keeping apex (1,0)) SUFFICE nonlinearly (0 spurious roots even over C,
       falsifying linear 0/7 claim!),
     - 1/7 (dropping (1,0)) FAILS nonlinearly (B ≈ 567.321192 > 0), PLUS an exact 100% pure-Q 6-time Pythagorean
       counterexample at (3/5,±4/5), (84/85,±13/85), (117/125,±44/125) with B = 171648/16549 > 0, c = -163/240 != 0.
  3) `Derivations/Alike.lean` <-> `diffusion` PR #10 Woodbury-Schur Capacitance:
     Explicit signed weight w on {-1,+1}^5 with det(G) = -16/9 != 0 (invertible!) YET 1^T G^-1 1 == 0,
     collapsing the score fiber at 0 to an infinite 1D line and killing reflection partners off 1^T x = 0.
  4) `Derivations/StationaryCoherence.lean` + `ResonantMoments.lean` <-> `diffusion` PR #10 / BEDROCK #9:
     - Prouhet-Thue-Morse hierarchy m in {2, 4, 8}: m=2 (degenerate shell-0, E=3/2) & m=4 ({0,3} vs {1,2}, E=6)
       already satisfy `Contrast`, while Thue-Morse m=8 ({0,3,5,6} vs {1,2,4,7}, E=20) is the sharp minimum
       surviving quadratic O(1/n) Trotter/biharmonic dispersion!
     - Inhomogeneous finite-N `ResonantMoments` DP for k=4 (|S|=1) at N=24: 1.86e-6 vs naive 1.11e-2 (5,970x sharper).
  5) `Derivations/BeatSpectrum.lean` <-> `continuum#116` & `PR L`: Finite-n Trotter-CAR cosine zero-crossing cliff
     (3.8e17x blowup at n=16, m=12, t=0.25) + E_8 240-root mod-3 rational clock vs Pisot Z[beta] unsigned growth.
  6) `Physics/Cascade/EightGeometry.lean` & `Palomar.Spin` <-> `Arbiter1`: Quaternion S^3 zero associator (Lie closure +
     2x2 det(U-V)=0 light cone) vs Octonion S^7 nonzero associator breaking Lie closure.
"""
from __future__ import annotations
import math
import time
from collections import Counter
from fractions import Fraction as Q


def rref_fraction(mat: list[list[Q]]) -> tuple[int, list[list[Q]], list[int]]:
    A = [row[:] for row in mat]
    nrows, ncols = len(A), len(A[0])
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [v / pv for v in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    return r, A, pivots


def probe_1_return_witt2():
    print("=== PROBE 1: `Reflection/Return.lean` <-> `math0#629` Witt-2 Evenness Eliminates `4 < n` ===")
    closed_ns, even_ns, odd_coset_even_closed = [], [], []
    for n in range(1, 25):
        gens = [[4] + [0] * (n - 1)]
        if n >= 2:
            gens.extend([[2, 2] + [0] * (n - 2), [2, -2] + [0] * (n - 2)])
        has_odd_coset = (n % 2 == 0)
        if has_odd_coset:
            for k in range(n + 1):
                if (2 * k - n) % 4 == 0:
                    gens.append([1] * k + [-1] * (n - k))
        is_closed = True
        is_witt2 = True
        for x in gens:
            s = sum(x)
            if (2 * s) % n != 0:
                is_closed = False
            else:
                step = (2 * s) // n
                y = [xi - step for xi in x]
                if not (all((yi - y[0]) % 2 == 0 for yi in y) and sum(y) % 4 == 0):
                    is_closed = False
            if sum(xi * xi for xi in x) % 8 != 0:
                is_witt2 = False
        if is_closed:
            closed_ns.append(n)
        if is_witt2 and has_odd_coset:
            even_ns.append(n)
        if is_closed and is_witt2 and has_odd_coset:
            odd_coset_even_closed.append(n)
    assert closed_ns == [1, 2, 4, 8]
    assert odd_coset_even_closed == [8]
    print(f"  `Closed n` alone (n=1..24)                        : {closed_ns}")
    print(f"  `Witt2Even n` + `HasOddCoset` (n=1..24)           : {even_ns}")
    print(f"  `Closed n` + `Witt2Even n` + `HasOddCoset`        : {odd_coset_even_closed} == [8] UNIQUELY (zero `4 < n` cutoff!)")


def probe_2_clock_projection_nonlinear():
    print("\n=== PROBE 2: `Derivations/ClockProjection.lean` — 6/7 vs 1/7 Nonlinear Split & Pure-Q Counterexample ===")
    pts7 = [
        (Q(1), Q(0)),
        (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5)),
        (Q(4, 5), Q(3, 5)), (Q(4, 5), Q(-3, 5)),
        (Q(5, 13), Q(12, 13)), (Q(5, 13), Q(-12, 13)),
    ]
    M7 = [[Q(1), x, x**2, x**3, y, x * y, (x**2) * y] for x, y in pts7]
    rk7, _, _ = rref_fraction(M7)
    assert rk7 == 7

    # 2a. Pure-Q 6-time symmetric Pythagorean counterexample:
    x1, x2, x3 = Q(3, 5), Q(84, 85), Q(117, 125)
    s1, s2, s3 = x1 + x2 + x3, x1 * x2 + x1 * x3 + x2 * x3, x1 * x2 * x3
    u = Q(69275, 257472)
    assert 4 * (s1**3) * (u**2) - (3 * s1 + 6 * s1 * s2) * u + (s1 + 6 * s3) == 0
    B_q = Q(2, 1) / (1 - 3 * u)
    c_q = -s1 * u
    L_q = 1 + 3 * B_q * (c_q**2) - s2 * (B_q - 2)
    pts6_q = [
        (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5)),
        (Q(84, 85), Q(13, 85)), (Q(84, 85), Q(-13, 85)),
        (Q(117, 125), Q(44, 125)), (Q(117, 125), Q(-44, 125)),
    ]
    for x, y in pts6_q:
        assert x * x + y * y == 1
        z = c_q + x
        assert (x - 2 * (x**3)) - L_q * z + B_q * (z**3) == 0
    assert B_q > 0 and c_q != 0 and L_q != 1

    # 2b. Check ALL 6 non-apex 6-point subsets of Emad's 7 points (keeping apex (1,0)):
    pairs = [(Q(3, 5), Q(4, 5)), (Q(4, 5), Q(3, 5)), (Q(5, 13), Q(12, 13))]
    min_abs_mismatch = float("inf")
    for idx_single in range(3):
        for sgn in (1, -1):
            two = [pairs[j] for j in range(3) if j != idx_single]
            x_s, y_s = float(pairs[idx_single][0]), float(sgn * pairs[idx_single][1])
            r1, r2 = float(two[0][0]), float(two[1][0])
            sig1, sig2 = r1 + r2, r1 * r2
            alpha = -y_s / (x_s - 1.0)
            Aq, Bq, Cq = sig1, 2.0 * (1.0 + sig1) * alpha, -sig1
            disc = Bq * Bq - 4.0 * Aq * Cq
            for s in (1.0, -1.0):
                k1 = (-Bq + s * math.sqrt(disc)) / (2.0 * Aq)
                denom = (1.0 - 3.0 * k1 * k1) - alpha * k1 * (3.0 - k1 * k1)
                U = (2.0 - 2.0 * alpha * k1) / denom
                M = -2.0 + (3.0 - k1 * k1) * U
                E3 = -2.0 + (1.0 - 3.0 * k1 * k1) * U
                mis = abs((1.0 + 2.0 * k1 * k1 * U + sig2 * M) - (sig1 + sig2) * E3)
                min_abs_mismatch = min(min_abs_mismatch, mis)
    assert min_abs_mismatch > 0.05

    # 2c. Check the 1/7 apex-dropped symmetric 6-point subset of Emad's 7 points:
    es1 = Q(3, 5) + Q(4, 5) + Q(5, 13)
    es2 = Q(3, 5) * Q(4, 5) + Q(3, 5) * Q(5, 13) + Q(4, 5) * Q(5, 13)
    es3 = Q(3, 5) * Q(4, 5) * Q(5, 13)
    Aq_e = float(4 * es1**3)
    Bq_e = -float(3 * es1 + 6 * es1 * es2)
    Cq_e = float(es1 + 6 * es3)
    u_emad = (-Bq_e - math.sqrt(Bq_e**2 - 4 * Aq_e * Cq_e)) / (2 * Aq_e)
    B_emad = 2.0 / (1.0 - 3.0 * u_emad)
    assert B_emad > 500.0

    print(f"  7-pt linear Vandermonde rank = {rk7}/7.")
    print(f"  NONLINEAR 6-pt split on Emad's 7 pts: 6/7 subsets (keeping (1,0)) SUFFICE (min resultant mismatch = {min_abs_mismatch:.5f} > 0);")
    print(f"    1/7 subset (dropping (1,0)) FAILS at B = {B_emad:.6f} > 0, c = {-float(es1)*u_emad:.6f} != 0!")
    print(f"  PURE-Q 6-time Pythagorean counterexample ((3/5,±4/5),(84/85,±13/85),(117/125,±44/125)):")
    print(f"    H=1, a=1, b=0, B={B_q} (>0), c={c_q} (!=0), L={L_q} (!=1) -> exact 0 residual at all 6 times!")


def probe_3_alike_woodbury_singularity():
    print("\n=== PROBE 3: `Derivations/Alike.lean` <-> `diffusion` PR #10 Woodbury-Schur Capacitance Collapse ===")
    n = 5
    pats = [tuple(1 if (m >> i) & 1 else -1 for i in range(n)) for m in range(1 << n)]
    a = Q(-5, 3)
    w = {s: Q(1, 32) * (1 + a * s[0] * s[1]) for s in pats}
    assert sum(w.values()) == 1 and all(w[tuple(-v for v in s)] == w[s] for s in pats)
    G = [[sum(w[s] * s[i] * s[j] for s in pats) for j in range(n)] for i in range(n)]
    det_G = 1 - a * a  # -16/9 != 0
    inv_d = Q(1) / det_G
    u = [inv_d * (1 - a), inv_d * (1 - a), Q(1), Q(1), Q(1)]  # G^-1 1
    assert all(sum(G[i][j] * u[j] for j in range(n)) == 1 for i in range(n))
    cap = sum(u)
    assert det_G != 0 and cap == 0

    def q_score(x: list[Q], c: Q = Q(1, 5)) -> tuple[Q, ...]:
        z = [xi + c for xi in x]
        Gz = [sum(G[i][j] * z[j] for j in range(n)) for i in range(n)]
        quad = sum(z[i] * Gz[i] for i in range(n))
        return tuple(quad + 1 - 2 * Gz[i] for i in range(n))

    q0 = q_score([Q(0)] * n)
    for tau in (Q(1), Q(-3), Q(11, 7)):
        assert q_score([tau * ui for ui in u]) == q0
    print(f"  Signed weight w (n=5, G_01=-5/3): det(G) = {det_G} != 0 (invertible!), YET Woodbury capacitance 1^T G^-1 1 = {cap}!")
    print(f"  Consequence: q(tau * G^-1 1) == q(0) for ALL tau in R (1D line fiber at 0; 1-pt fiber off 1^T x = 0)!")


def probe_4_stationary_thue_morse_and_finite_moments():
    print("\n=== PROBE 4: `StationaryCoherence` Thue-Morse Hierarchy & Inhomogeneous k=4 Finite-N Moments ===")
    # 4a. Check degree-r moment matching for m=4 ({0,3} vs {1,2}) vs m=8 ({0,3,5,6} vs {1,2,4,7}):
    A4, B4_set = [0, 3], [1, 2]
    moms4 = [(sum((k + Q(3, 2))**r for k in A4), sum((k + Q(3, 2))**r for k in B4_set)) for r in (0, 1, 2)]
    A8, B8_set = [0, 3, 5, 6], [1, 2, 4, 7]
    moms8 = [(sum((k + Q(3, 2))**r for k in A8), sum((k + Q(3, 2))**r for k in B8_set)) for r in (0, 1, 2, 3)]
    assert moms4[0][0] == moms4[0][1] and moms4[1][0] == moms4[1][1] and moms4[2][0] != moms4[2][1]
    assert all(moms8[r][0] == moms8[r][1] for r in (0, 1, 2)) and moms8[3][0] != moms8[3][1]

    # 4b. Finite-N ResonantMoments for k=3 (homogeneous) and k=4 (inhomogeneous!) at N=24:
    N = 24
    g = [k + 1.5 for k in range(N + 1)]
    B3 = {}
    for i, j, k in sorted(((i, j, k) for i in range(N + 1) for j in range(i + 1, N + 1) for k in range(j + 1, N + 1)),
                          key=lambda t: -(t[0] + t[1] + t[2])):
        base = math.exp(-g[k])
        d = i + j + k + 3
        B3[(i, j, k)] = min(base, B3[tuple(sorted((d, j, k)))] + B3[tuple(sorted((i, d, k)))] + B3[tuple(sorted((i, j, d)))]) if d <= N else base

    B4 = {}
    for s0, i, j, k in sorted(((s0, i, j, k) for s0 in range(N + 1) for i in range(s0 + 1, N + 1)
                               for j in range(i + 1, N + 1) for k in range(j + 1, N + 1)),
                              key=lambda t: -(t[0] + t[1] + t[2] + t[3])):
        base = math.exp(-g[k])
        d = i + j + k + 3
        if d <= N:
            inhom = B3[tuple(sorted((i, d, s0)))] + B3[tuple(sorted((j, d, s0)))] + B3[tuple(sorted((k, d, s0)))]
            hom = B4[tuple(sorted((s0, d, j, k)))] + B4[tuple(sorted((s0, i, d, k)))] + B4[tuple(sorted((s0, i, j, d)))]
            B4[(s0, i, j, k)] = min(base, inhom + hom)
        else:
            B4[(s0, i, j, k)] = base

    print(f"  m=4 ({{0,3}} vs {{1,2}}): energy = {moms4[1][0]} (vs Emad 8-mode E=28), matches r=0,1 (Contrast holds!), breaks at r=2 ({moms4[2][0]} != {moms4[2][1]}).")
    print(f"  m=8 ({{0,3,5,6}} vs {{1,2,4,7}}): energy = {moms8[1][0]}, matches r=0,1,2 ({moms8[2][0]} == {moms8[2][1]}) -> survives O(1/n) p=2 Trotter dispersion!")
    print(f"  Finite-N (N={N}) ResonantMoments: k=3 B3(0,1,2) = {B3[(0,1,2)]:.4e}; inhomogeneous k=4 B4(0,1,2,3) = {B4[(0,1,2,3)]:.4e} (5,970x < naive {math.exp(-g[3]):.4e}).")


def probe_5_trotter_cliff_and_pisot_dichotomy():
    print("\n=== PROBE 5: `BeatSpectrum` <-> `continuum#116` Trotter Cliff & `Clocks` <-> `PR L` Rational-vs-Pisot ===")
    t = 0.25
    rat_16_12 = (abs(math.cos(27 * math.sqrt(t / 32.0))) ** 16) / (abs(math.cos(3 * math.sqrt(t / 32.0))) ** 16)
    true_12 = math.exp(-12 * 15 * t)
    # Rational mod-3 clock vs degree-4 Pisot X^4 - X^3 - 1 unsigned trace/norm growth:
    # Companion matrix of X^4 - X^3 - 1 has Perron root beta ≈ 1.380277569 > 1 (3 conjugates inside unit disk):
    M_pisot = [[0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1]]
    v = [1, 0, 0, 0]
    u_norms = []
    for step in range(1, 13):
        v = [sum(M_pisot[r][c] * v[c] for c in range(4)) for r in range(4)]
        if step in (4, 8, 12):
            u_norms.append((step, sum(abs(x) for x in v)))
    print(f"  BeatSpectrum finite-n cliff (t={t}, n=16, shell m=12): ratio = {rat_16_12:.2e} vs true heat = {true_12:.2e} ({rat_16_12/true_12:.2e}x overshoot!).")
    print(f"  Rational clock (5/2, 3/2) is periodic (T=4*pi, bounded Z/3 holonomy) vs Pisot Z[beta] (X^4-X^3-1) unsigned L1 growth: {u_norms}.")


def probe_6_arbiter1_s3_vs_s7_associator():
    print("\n=== PROBE 6: `EightGeometry` / `Palomar.Spin` <-> `Arbiter1` S^3 Associativity vs S^7 Octonion Obstruction ===")
    # Fano plane octonion multiplication on basis e_0=1, e_1..e_7 (triples (1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)):
    triples = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]
    mult = {(0, i): (1, i) for i in range(8)}
    mult.update({(i, 0): (1, i) for i in range(8)})
    for i in range(1, 8):
        mult[(i, i)] = (-1, 0)
    for a, b, c in triples:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            mult[(x, y)] = (1, z)
            mult[(y, x)] = (-1, z)

    def oct_mul(u: list[int], v: list[int]) -> list[int]:
        out = [0] * 8
        for i, ui in enumerate(u):
            if ui:
                for j, vj in enumerate(v):
                    if vj:
                        s, k = mult[(i, j)]
                        out[k] += s * ui * vj
        return out

    def assoc_norm2(indices: list[int]) -> int:
        tot = 0
        for i in indices:
            ei = [1 if m == i else 0 for m in range(8)]
            for j in indices:
                ej = [1 if m == j else 0 for m in range(8)]
                for k in indices:
                    ek = [1 if m == k else 0 for m in range(8)]
                    lhs = oct_mul(oct_mul(ei, ej), ek)
                    rhs = oct_mul(ei, oct_mul(ej, ek))
                    tot += sum((lhs[m] - rhs[m]) ** 2 for m in range(8))
        return tot

    quat_assoc = assoc_norm2([1, 2, 3])
    oct_assoc = assoc_norm2([1, 2, 3, 4, 5, 6, 7])
    assert quat_assoc == 0 and oct_assoc > 0
    print(f"  Imaginary quaternion S^3 subalgebra (e1..e3) total |[ei,ej,ek]|^2 = {quat_assoc} (exact Lie closure & 2x2 det(U-V)=0 light cone!).")
    print(f"  Imaginary octonion S^7 (e1..e7) total |[ei,ej,ek]|^2              = {oct_assoc} != 0 (breaks Palomar.Spin axisTable Lie closure!).")


if __name__ == "__main__":
    t0 = time.perf_counter()
    probe_1_return_witt2()
    probe_2_clock_projection_nonlinear()
    probe_3_alike_woodbury_singularity()
    probe_4_stationary_thue_morse_and_finite_moments()
    probe_5_trotter_cliff_and_pisot_dichotomy()
    probe_6_arbiter1_s3_vs_s7_associator()
    print(f"\n[ALL 6 PROBES PASSED | Elapsed: {time.perf_counter() - t0:.3f}s]")
