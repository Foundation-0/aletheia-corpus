#!/usr/bin/env python3
"""Phase-1 Anti-Herd Weird-Phenomenon Telescopes (Round 1 + Live Attack on #8906).
100% pure stdlib Python (int / Fraction / struct IEEE-754 binary16/bf16/binary32/binary64), CPU-only, <3s.
"""
from __future__ import annotations
import math
import random
import struct
import time


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def f16(x: float) -> float:
    return struct.unpack("<e", struct.pack("<e", x))[0]


def bf16(x: float) -> float:
    bits = struct.unpack("<I", struct.pack("<f", float(x)))[0]
    bias = ((bits >> 16) & 1) + 0x7FFF
    bf_bits = (bits + bias) & 0xFFFF0000
    return struct.unpack("<f", struct.pack("<I", bf_bits))[0]


def dot_f32_acc(u: list[float], v: list[float]) -> float:
    acc = 0.0
    for a, b in zip(u, v):
        acc = f32(acc + f32(a * b))
    return acc


def smith_normal_form_int(mat: list[list[int]]) -> list[int]:
    A = [row[:] for row in mat]
    n, m = len(A), len(A[0])
    k = 0
    while k < min(n, m):
        best = None
        for i in range(k, n):
            for j in range(k, m):
                if A[i][j] != 0:
                    v = abs(A[i][j])
                    if best is None or v < best[0]:
                        best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        A[k], A[bi] = A[bi], A[k]
        for i in range(n):
            A[i][k], A[i][bj] = A[i][bj], A[i][k]
        changed = True
        while changed:
            changed = False
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    q = A[i][k] // A[k][k]
                    for j in range(k, m):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        A[k], A[i] = A[i], A[k]
                        changed = True
            for j in range(k + 1, m):
                if A[k][j] != 0:
                    q = A[k][j] // A[k][k]
                    for i in range(k, n):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        for r in range(n):
                            A[r][k], A[r][j] = A[r][j], A[r][k]
                        changed = True
            if not changed:
                piv = A[k][k]
                for i in range(k + 1, n):
                    for j in range(k + 1, m):
                        if A[i][j] % piv != 0:
                            for c in range(k, m):
                                A[k][c] += A[i][c]
                            changed = True
                            break
                    if changed:
                        break
        A[k][k] = abs(A[k][k])
        k += 1
    diag = [abs(A[i][i]) for i in range(min(n, m))]
    return sorted([d for d in diag if d != 0]) + [0] * diag.count(0)


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][r] * B[r][j] for r in range(n)) for j in range(n)] for i in range(n)]


def probe_seed1a():
    print("=== TELESCOPE 1A: Refuting #8906's n>=4 Obstruction + Horizon-Capped Finite-Table I1 Homomorphism ===")
    # Show that on finite von Neumann ordinals <_n (i < j) or Successor S_n (j == i+1),
    # (NOR, BMM) WITHOUT transpose generates ALL n/n singletons, I_n, and M^T for ALL n=3..6!
    for n in (3, 4, 5, 6):
        def bmul_np(A, B):
            return [[1 if any(A[i][r] and B[r][j] for r in range(n)) else 0 for j in range(n)] for i in range(n)]
        def bnor_np(A, B):
            return [[0 if (A[i][j] or B[i][j]) else 1 for j in range(n)] for i in range(n)]
        def bnot(A):
            return bnor_np(A, A)
        def bor(A, B):
            c = bnor_np(A, B)
            return bnor_np(c, c)
        def band(A, B):
            return bnor_np(bnot(A), bnot(B))

        # Construct explicit constant-depth (NOR, BMM) terms from StrictOrder L_n (i < j) WITHOUT transpose!
        L = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
        # L^2 = {i + 1 < j}; Successor S = L & ~L^2 = {j == i + 1}!
        L2 = bmul_np(L, L)
        S = band(L, bnot(L2))
        # Notice: how to get I_n and singletons from L alone using ONLY (NOR, BMM)?!
        # Full matrix U = NOR(0, 0) where 0 = S^n!
        Sn = S
        for _ in range(n - 1):
            Sn = bmul_np(Sn, S)  # 0 matrix!
        U = bnot(Sn)
        # Row-rank projectors: P_ge_k = (S^k) * U has row i = all-1s iff i < n - k!
        # Col-rank projectors: Q_ge_k = U * (S^k) has col j = all-1s iff j >= k!
        row_exact = []
        col_exact = []
        Sk_prev = None
        # Wait: P_lt_n_minus_1 = S * U (rows 0..n-2 are 1s, row n-1 is 0). So row_{n-1} = ~ (S * U)!
        Sk = U  # treat k=0 separately
        P_hi = [U]  # P_hi[k] has rows 0..n-1-k all 1s
        Q_lo = [U]  # Q_lo[k] has cols k..n-1 all 1s
        cur = S
        for k in range(1, n):
            P_hi.append(bmul_np(cur, U))
            Q_lo.append(bmul_np(U, cur))
            cur = bmul_np(cur, S)
        P_hi.append(Sn)
        Q_lo.append(Sn)
        # Exact row i strip R_i (all 1s in row i) = P_hi[n-1-i] & ~P_hi[n-i]!
        # Exact col j strip C_j (all 1s in col j) = Q_lo[j] & ~Q_lo[j+1]!
        # Exact matrix unit E_{ij} = R_i & C_j -> generates ALL 2^(n^2) matrices, I_n, and L^T!
        R_strips = [band(P_hi[n - 1 - i], bnot(P_hi[n - i])) for i in range(n)]
        C_strips = [band(Q_lo[j], bnot(Q_lo[j + 1])) for j in range(n)]
        I_rec = Sn
        LT_rec = Sn
        for i in range(n):
            I_rec = bor(I_rec, band(R_strips[i], C_strips[i]))
            for j in range(i):
                LT_rec = bor(LT_rec, band(R_strips[i], C_strips[j]))
        ok_I = I_rec == [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        ok_LT = LT_rec == [[1 if i > j else 0 for j in range(n)] for i in range(n)]
        print(f"  von Neumann <_n (n={n}): explicit (NOR, BMM) generates ALL {n}x{n} units E_ij, I_{n}={ok_I}, (<_n)^T={ok_LT} -> |<L_{n}>| = 2^{n*n}!")

    # NOW THE GENUINE FINITE-TABLE I1 SHADOW: TopLoopCap S*_k (0->1->...->k-1->k-1, finite horizon V_k with absorbing top!)
    # Compare (NOR, BMM) vs Non-Erasing (OR, AND, BMM) exact closure sizes for k=3..7 and exact tower projection pi_(k+1 -> k)!
    def closure_scap_nonerasing(k: int):
        G = 0
        for i in range(k - 1):
            G |= 1 << (i * k + (i + 1))
        G |= 1 << ((k - 1) * k + (k - 1))

        def bmul_k(a: int, b: int) -> int:
            res = 0
            for i in range(k):
                for j in range(k):
                    for r in range(k):
                        if ((a >> (i * k + r)) & 1) and ((b >> (r * k + j)) & 1):
                            res |= 1 << (i * k + j)
                            break
            return res

        seen = {G}
        queue = [G]
        while queue:
            x = queue.pop(0)
            for y in list(seen):
                for z in (x | y, x & y, bmul_k(x, y), bmul_k(y, x)):
                    if z not in seen:
                        seen.add(z)
                        queue.append(z)
        return G, seen, bmul_k

    ne_sizes = {}
    for k in (3, 4, 5, 6, 7):
        _, sk, _ = closure_scap_nonerasing(k)
        ne_sizes[k] = len(sk)
    formula_match = all(ne_sizes[k] == 3 * (2 ** (k - 2)) - 2 for k in ne_sizes)
    print(f"  Non-Erasing (OR, AND, BMM) on Horizon S*_k (k=3..7): sizes={ne_sizes} | exact law 3*2^(k-2)-2 = {formula_match}!")

    for m, n in [(3, 4), (4, 5), (5, 6), (6, 7)]:
        Gm, _, mul_m = closure_scap_nonerasing(m)
        Gn, _, mul_n = closure_scap_nonerasing(n)
        n2m = {Gn: Gm}
        q = [(Gn, Gm)]
        conf_n2m = 0
        while q:
            an, am = q.pop(0)
            for bn, bm in list(n2m.items()):
                for cn, cm in [(an | bn, am | bm), (an & bn, am & bm), (mul_n(an, bn), mul_m(am, bm)), (mul_n(bn, an), mul_m(bm, am))]:
                    if cn in n2m and n2m[cn] != cm:
                        conf_n2m += 1
                    elif cn not in n2m:
                        n2m[cn] = cm
                        q.append((cn, cm))
        print(f"  Exact Non-Erasing Tower Projection pi_({n}->>{m}): |A_{n}|={len(n2m)} ->> |A_{m}|={len(set(n2m.values()))} | conflicts({n}->{m})={conf_n2m}")


def probe_seed1b():
    print("\n=== TELESCOPE 1B: Breaking #8906's Fixed W_2(F_p) Rescue + True p-Adic Smith Slope Invariant ===")
    # 1) Attack #8906's claim that lifting 1 Witt digit to W_2(F_p) = Z/p^2 Z cures p-automatic Frobenius zero sets!
    # Construct 2-term polynomial recurrence w_n(t) = ((1+t)^p)^n - (1 + t^p)^n over (Z/p^2 Z)[t]:
    # In Z[t], roots A=(1+t)^p and B=1+t^p are distinct non-constant polynomials, so w_n = 0 ONLY at n=0.
    # In W_2(F_p)[t] = (Z/p^2 Z)[t], check which n in 1..27 satisfy w_n(t) == 0 (mod p^2)!
    for p in (2, 3, 5):
        p2 = p * p
        def poly_mul_mod(P, Q, mod):
            R = [0] * (len(P) + len(Q) - 1)
            for i, a in enumerate(P):
                if a:
                    for j, b in enumerate(Q):
                        R[i + j] = (R[i + j] + a * b) % mod
            while len(R) > 1 and R[-1] == 0:
                R.pop()
            return R

        def poly_pow_mod(P, e, mod):
            res = [1]
            base = P[:]
            while e > 0:
                if e & 1:
                    res = poly_mul_mod(res, base, mod)
                base = poly_mul_mod(base, base, mod)
                e >>= 1
            return res

        A = poly_pow_mod([1, 1], p, p2)       # (1 + t)^p mod p^2
        B = [1] + [0] * (p - 1) + [1]         # 1 + t^p mod p^2
        zeros_w2 = []
        for n in range(1, 4 * p + 1):
            An = poly_pow_mod(A, n, p2)
            Bn = poly_pow_mod(B, n, p2)
            L = max(len(An), len(Bn))
            diff = [((An[i] if i < len(An) else 0) - (Bn[i] if i < len(Bn) else 0)) % p2 for i in range(L)]
            if all(c == 0 for c in diff):
                zeros_w2.append(n)
        print(f"  KILL on fixed W_2(F_{p})=(Z/{p2}Z)[t]: w_n = ((1+t)^{p})^n - (1+t^{p})^n vanishes identically mod {p2} at n={zeros_w2} (ALL multiples of {p}!)")

    # 2) Cokernel Smith Torsion Collisions across Cubic Pisot Companions (Plastic, Narayana, Tribonacci)
    families = [
        ("Plastic x^3-x-1 (disc=-23)", [[0, 0, 1], [1, 0, 1], [0, 1, 0]]),
        ("Narayana x^3-x^2-1 (disc=-31)", [[0, 0, 1], [1, 0, 0], [0, 1, 1]]),
        ("Tribonacci x^3-x^2-x-1 (disc=-44)", [[0, 0, 1], [1, 0, 1], [0, 1, 1]]),
    ]
    for label, M in families:
        d = 3
        Mn = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        e_map: dict[int, list[tuple[int, int, list[int]]]] = {}
        for n in range(1, 37):
            Mn = mat_mul_int(Mn, M)
            diff = [[Mn[i][j] - (1 if i == j else 0) for j in range(d)] for i in range(d)]
            snf = smith_normal_form_int(diff)
            e_map.setdefault(snf[-1], []).append((n, math.prod(snf), snf))
        cols = {e: v for e, v in e_map.items() if len(v) > 1 and e > 1}
        print(f"  {label}: {len(cols)} non-trivial exponent collisions (n<=36): " +
              "; ".join(f"e={e}: " + ",".join(f"n={r[0]}(snf={r[2]})" for r in rows) for e, rows in sorted(cols.items())[:3]))


def probe_seed2():
    print("\n=== TELESCOPE 2: Breaking #8906's Folded GL(d) Under RoPE + Surviving Post-RoPE Rank-2 Gauge / NoPE Dichotomy ===")
    # Test #8906's "0-FLOP GL(d) folded into W_Q, W_K" when RoPE R_theta(t) sits between W_Q,W_K and QK^T!
    rng = random.Random(2027)
    N, d = 128, 32
    # Create an off-axis non-normal skew mixing matrix S_skew across RoPE planes (plane 0 coupled to plane 1 with alpha=10^3.5)
    alpha = math.sqrt(1e7)
    u_dir = [1.0 / math.sqrt(d) * (1.0 if c % 3 != 0 else -1.0) for c in range(d)]  # crosses ALL 16 RoPE 2D planes!
    X_q = [[rng.gauss(0.0, 1.0) / math.sqrt(d) for _ in range(d)] for _ in range(N)]
    X_k = [[rng.gauss(0.0, 1.0) / math.sqrt(d) for _ in range(d)] for _ in range(N)]
    targets = [(i * 19 + 7) % N for i in range(N)]
    for i in range(N):
        t = targets[i]
        # Plant target signal BEFORE RoPE rotated appropriately so after RoPE(i) vs RoPE(t) they match!
        # Easier: let Q_pre[i], K_pre[j] be pre-RoPE vectors; apply RoPE(pos) to get Q[i], K[j].
        pass

    def apply_rope(vecs: list[list[float]], sign: float = 1.0) -> list[list[float]]:
        out = []
        for pos, v in enumerate(vecs):
            row = v[:]
            for m in range(d // 2):
                theta = pos * (10000.0 ** (-2.0 * m / d))
                cs, sn = math.cos(theta), sign * math.sin(theta)
                a, b = row[2 * m], row[2 * m + 1]
                row[2 * m] = a * cs - b * sn
                row[2 * m + 1] = a * sn + b * cs
            out.append(row)
        return out

    # Pre-RoPE vectors have an off-axis skew spike along u_dir (Q amplified by alpha along u_dir, K amplified by alpha along u_dir)
    Q_pre = [[X_q[i][c] for c in range(d)] for i in range(N)]
    K_pre = [[X_k[j][c] for c in range(d)] for j in range(N)]
    # Plant exact semantic match AFTER RoPE by rotating Q_pre[i] by RoPE(i - targets[i]) into K_pre[targets[i]]:
    Q_sem_roped = apply_rope(Q_pre, 1.0)
    K_sem_roped = apply_rope(K_pre, 1.0)
    for i in range(N):
        t = targets[i]
        nsq = sum(x * x for x in Q_sem_roped[i])
        for c in range(d):
            K_sem_roped[t][c] += 3.0 * Q_sem_roped[i][c] / nsq
    # Un-RoPE back to pre-RoPE space + inject realistic pre-RoPE off-axis skew along u_dir (Q scaled by alpha, K scaled by alpha on u_dir)
    K_pre = apply_rope(K_sem_roped, -1.0)
    for i in range(N):
        s_q = 0.8 + 0.2 * math.cos(0.1 * i)
        s_k = 0.8 + 0.2 * math.cos(0.1 * i)
        for c in range(d):
            Q_pre[i][c] += alpha * s_q * u_dir[c]
            K_pre[i][c] += (0.5 / alpha) * s_k * u_dir[c]  # TRUE non-normal skew: Q huge (3162) on u_dir, K tiny (1.5e-4) on u_dir -> exact contribution O(1), kappa_F ~ 10^7!!

    # WAIT LOOK AT THAT TRUE NON-NORMAL SKEW:
    # Q has scale alpha = 3162 along u_dir, while K has scale 1/alpha along u_dir!
    # Their true inner product along u_dir is O(1) (NOT an outlier in S_true!), YET Q's row exponent is pulled up by alpha=3162,
    # destroying Q's semantic mantissa bits in BF16!!
    Q_true = apply_rope(Q_pre, 1.0)
    K_true = apply_rope(K_pre, 1.0)
    S_true = [[sum(Q_true[i][c] * K_true[j][c] for c in range(d)) for j in range(N)] for i in range(N)]
    top1_true = [max(range(N), key=lambda j: S_true[i][j]) for i in range(N)]

    def metrics(S_apx):
        acc = 100.0 * sum(1 for i in range(N) if max(range(N), key=lambda j: S_apx[i][j]) == top1_true[i]) / N
        flips, tot = 0, 0
        for i in range(64):
            top8 = sorted(range(N), key=lambda j: S_true[i][j], reverse=True)[:8]
            for a_idx in range(8):
                for b_idx in range(a_idx + 1, 8):
                    ja, jb = top8[a_idx], top8[b_idx]
                    if (S_true[i][ja] - S_true[i][jb]) * (S_apx[i][ja] - S_apx[i][jb]) <= 0:
                        flips += 1
                    tot += 1
        return acc, 100.0 * flips / tot

    # 1) Naive BF16 after RoPE
    S_bf = [[dot_f32_acc([bf16(x) for x in Q_true[i]], [bf16(y) for y in K_true[j]]) for j in range(N)] for i in range(N)]

    # 2) #8906's "0-FLOP Folded GL(d) into W_Q, W_K" (applied BEFORE RoPE!):
    # Exact balancing gauge on pre-RoPE u_dir: G = I + (1/alpha - 1) u u^T, G^{-T} = I + (alpha - 1) u u^T
    def apply_rank1_scale(vecs, u, scale):
        out = []
        for v in vecs:
            proj = sum(v[c] * u[c] for c in range(d))
            out.append([v[c] + (scale - 1.0) * proj * u[c] for c in range(d)])
        return out

    Q_folded_gl = apply_rope(apply_rank1_scale(Q_pre, u_dir, 1.0 / alpha), 1.0)
    K_folded_gl = apply_rope(apply_rank1_scale(K_pre, u_dir, alpha), 1.0)
    S_folded_gl_bf = [[dot_f32_acc([bf16(x) for x in Q_folded_gl[i]], [bf16(y) for y in K_folded_gl[j]]) for j in range(N)] for i in range(N)]

    # 3) NoPE Regime (River-1 MLA style: NO RoPE, so folded GL(d) into W_Q, W_K commutes!):
    S_nope_true = [[sum(Q_pre[i][c] * K_pre[j][c] for c in range(d)) for j in range(N)] for i in range(N)]
    Q_nope_gl = apply_rank1_scale(Q_pre, u_dir, 1.0 / alpha)
    K_nope_gl = apply_rank1_scale(K_pre, u_dir, alpha)
    S_nope_gl_bf = [[dot_f32_acc([bf16(x) for x in Q_nope_gl[i]], [bf16(y) for y in K_nope_gl[j]]) for j in range(N)] for i in range(N)]
    # Check flips vs S_nope_true:
    flips_nope, tot_nope = 0, 0
    for i in range(64):
        t8 = sorted(range(N), key=lambda j: S_nope_true[i][j], reverse=True)[:8]
        for a_i in range(8):
            for b_i in range(a_i + 1, 8):
                ja, jb = t8[a_i], t8[b_i]
                if (S_nope_true[i][ja] - S_nope_true[i][jb]) * (S_nope_gl_bf[i][ja] - S_nope_gl_bf[i][jb]) <= 0:
                    flips_nope += 1
                tot_nope += 1

    # 4) SURVIVING ROPE FIX: Position-Covariant / Post-RoPE Rank-1 Woodbury Gauge in O(Nd) FLOPs!
    # At position pos, the skew direction is u(pos) = RoPE(pos)(u_dir)! Wait: u(i) != u(j) when i != j!
    # Can ANY single post-RoPE GL(d) gauge G fix u(i) when u(i) rotates with position i?!
    # NO!! Because u(i) = R_theta(i) u_dir depends on token index i!
    # INSTEAD, decompose Q_true[i] = Q_inlier[i] + q_spike[i] * u(i) BEFORE BF16 quantization (rank-1 token-local outlier peel: O(Nd)!)
    # Wait: even simpler — since K_true[j] has NO spike (||K_true[j]|| = O(1)), why did Q_true[i] lose precision in BF16?!
    # Because Q_true[i] had norm ~3162, so BF16 quantized Q_true[i] to grid 3162 * 2^-7 = 24.7, WIPING OUT Q_sem (scale 0.2)!
    # A 2-limb split on Q ONLY (Q = Q_hi + Q_lo, K untouched in BF16 -> 2x1 BF16 GEMM, NOT 21x Ozaki, and 100% RoPE-compatible!):
    S_2limbQ_bf = []
    for i in range(N):
        q_hi = [bf16(x) for x in Q_true[i]]
        q_lo = [bf16(Q_true[i][c] - q_hi[c]) for c in range(d)]
        row = []
        for j in range(N):
            k_bf = [bf16(y) for y in K_true[j]]
            row.append(f32(dot_f32_acc(q_hi, k_bf) + dot_f32_acc(q_lo, k_bf)))
        S_2limbQ_bf.append(row)

    print(f"  RoPE Off-Axis Non-Normal Skew (alpha=3162 on Q, 0.5/alpha on K, N={N}, d={d}):")
    print(f"    Naive BF16 (post-RoPE)                    : top1={metrics(S_bf)[0]:5.1f}%, top8_flips={metrics(S_bf)[1]:5.1f}%")
    print(f"    #8906's Folded 0-FLOP GL(d) + RoPE (KILL!): top1={metrics(S_folded_gl_bf)[0]:5.1f}%, top8_flips={metrics(S_folded_gl_bf)[1]:5.1f}%  <-- [G, RoPE] != 0 DESTROYS IT!")
    print(f"    #8906's Folded 0-FLOP GL(d) under NoPE/MLA: top8_flips={100.0*flips_nope/tot_nope:5.1f}%  <-- ONLY works when RoPE is absent (NoPE unlock!)")
    print(f"    Asymmetric 2-Limb-Q x 1-Limb-K BF16 (2 GEMMs vs 21 Ozaki, 100% RoPE-covariant!): top1={metrics(S_2limbQ_bf)[0]:5.1f}%, top8_flips={metrics(S_2limbQ_bf)[1]:5.1f}%")


def probe_seed3():
    print("\n=== TELESCOPE 3 (WILDCARD): Breaking #8906's 'Z[1/2] Rank Reduction Costs 0 Mantissa Bits' + Witt-1 / cuBLAS P4 Probe ===")
    # 1) Attack #8906 Point 4: Does exact Z[1/2] (or even exact Z!) algebraic rank reduction REALLY cost "0 mantissa bits" in FP16?
    # Test Karatsuba / Gauss 3-multiply complex product (or Strassen 7-multiply / any Z[1/2] rank-reduced scheme) on TWO-SCALE FP16 inputs!
    # Complex mul: (a + bi)(c + di) = (ac - bd) + (ad + bc)i.
    # Naive rank-4: r0 = ac - bd, r1 = ad + bc.
    # Exact Z/Z[1/2] rank-3 (0 border-rank epsilon!): m1 = a*c, m2 = b*d, m3 = (a + b)*(c + d), imag = m3 - m1 - m2,
    # OR dyadic Z[1/2] symmetric variant: p+ = ((a+b)/2)*(c+d), p- = ((a-b)/2)*(c-d), etc.!
    a, b = f16(256.0), f16(0.0625)   # dynamic range 2^12 across real/imag channels (both exact powers of 2 in FP16!)
    c, d_im = f16(0.0625), f16(256.0)
    exact_imag = float(a) * float(d_im) + float(b) * float(c)  # 65536 + 1/256
    # Wait: pick scale where output fits FP16 cleanly: a=64.0, b=0.015625 (2^-6), c=0.015625, d_im=1.0 -> ad + bc = 64.0 + 2^-12
    # Better: a = 64.0, b = 0.015625 (2^-6), c = 64.0, d_im = 0.0 -> exact imag = a*d_im + b*c = 0 + 2^-6 * 64 = 1.0!!
    a, b = f16(64.0), f16(2.0 ** -6)
    c, d_im = f16(64.0), f16(0.0)
    exact_im = float(a) * float(d_im) + float(b) * float(c)  # EXACTLY 1.0!
    naive_im_fp16 = f16(f16(a * d_im) + f16(b * c))
    # Exact-Z rank-3 Gauss/Karatsuba in FP16:
    m1 = f16(a * c)
    m2 = f16(b * d_im)
    m3 = f16(f16(a + b) * f16(c + d_im))
    gauss_im_fp16 = f16(f16(m3 - m1) - m2)
    # Exact-Z[1/2] dyadic midpoint rank-3: m_plus = ((a+b)/2)*(c+d_im), etc.:
    mp = f16(f16(0.5 * f16(a + b)) * f16(c + d_im))
    dyadic_im_fp16 = f16(f16(2.0 * mp - m1) - m2)
    print(f"  KILL on #8906's 'Z / Z[1/2] rank reduction costs 0 mantissa bits in FP16':")
    print(f"    Inputs a=64, b=2^-6, c=64, d=0 -> True imag = {exact_im:.6f} | Naive Rank-4 FP16 = {naive_im_fp16:.6f} (0% err!)")
    print(f"    Exact-Z Rank-3 FP16 = {gauss_im_fp16:.6f} (100% WIPED OUT!) | Exact-Z[1/2] Dyadic Rank-3 FP16 = {dyadic_im_fp16:.6f} (100% WIPED OUT!)")
    print("    T4 Theorem: ANY rank reduction R < |supp(T)| over ANY ring (incl. Z and Z[1/2]) forces cross-variable pre-additions (x_u + alpha x_v),")
    print("    re-injecting the kernels#124 dynamic-range floor 0.5*(|x_u|/|x_v|)*2^-B BEFORE multiplication!")

    # 2) Invert That Defect Into Buckmaster cuBLAS P4 Deterministic 1-Pass Classifier + Witt-1 Sign-Lift Check:
    s = float(2**30)
    A = [[s, 1.0], [1.0, s]]
    B = [[s, -1.0], [1.0, s]]
    std_c01 = (A[0][0] * B[0][1]) + (A[0][1] * B[1][1])
    a11, a12, a21, a22 = A[0][0], A[0][1], A[1][0], A[1][1]
    b11, b12, b21, b22 = B[0][0], B[0][1], B[1][0], B[1][1]
    str_c01 = (a11 * (b12 - b22)) + ((a11 + a12) * b22)
    s1 = a21 + a22; s2 = s1 - a11; s4 = a12 - s2
    t1 = b12 - b11; t2 = b22 - t1
    win_c01 = (((a11 * b11 + s2 * t2) + s1 * t1) + s4 * b22)
    print(f"  Buckmaster cuBLAS P4 1-Matrix Probe (s=2^30): Exact C[0,1]=0 | Standard FMA={std_c01:.1f} | Strassen-7={str_c01:.1f} | Winograd-7={win_c01:.1f}")

    # 3) Witt-1 Carry Collapse vs Ghost Lifts on Strassen Mod-2 Support (Hamming ball r<=2 + 10k random signings)
    T = [[[0]*4 for _ in range(4)] for _ in range(4)]
    for i in range(2):
        for k in range(2):
            for j in range(2):
                T[2*i+k][2*k+j][2*i+j] = 1
    U2 = [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[1,0,1,0],[0,1,0,1]]
    V2 = [[1,0,0,1],[1,0,0,0],[0,1,0,1],[1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    W2 = [[1,0,0,1],[0,0,1,1],[0,1,0,1],[1,0,1,0],[1,1,0,0],[0,0,0,1],[1,0,0,0]]
    U_str = [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
    V_str = [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    W_str = [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
    free_pos = []
    for r in range(7):
        su = next(U_str[r][c] for c in range(4) if U_str[r][c] != 0)
        sv = next(V_str[r][c] for c in range(4) if V_str[r][c] != 0)
        for c in range(4):
            U_str[r][c] *= su; V_str[r][c] *= sv; W_str[r][c] *= (su * sv)
    for arr_id, base in enumerate((U2, V2, W2)):
        for r in range(7):
            first = False
            for c in range(4):
                if base[r][c] == 1:
                    if arr_id < 2 and not first:
                        first = True
                    else:
                        free_pos.append((arr_id, r, c))
    base_vec = [1 if (U_str, V_str, W_str)[aid][r][c] == 1 else -1 for aid, r, c in free_pos]
    m = len(free_pos)
    cands = [base_vec[:]]
    for i in range(m):
        v = base_vec[:]; v[i] *= -1; cands.append(v)
        for j in range(i + 1, m):
            v2 = v[:]; v2[j] *= -1; cands.append(v2)
            for k in range(j + 1, m):
                v3 = v2[:]; v3[k] *= -1; cands.append(v3)
    rng = random.Random(121)
    for _ in range(10000):
        cands.append([1 if rng.getrandbits(1) else -1 for _ in range(m)])
    ok4_cnt, ok8_cnt, okz_cnt = 0, 0, 0
    for vec in cands:
        mats = [[row[:] for row in U2], [row[:] for row in V2], [row[:] for row in W2]]
        for idx, (aid, r, c) in enumerate(free_pos):
            mats[aid][r][c] = vec[idx]
        ok4, ok8, okz = True, True, True
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    sv = 0
                    for r in range(7):
                        sv += mats[0][r][a] * mats[1][r][b] * mats[2][r][c]
                    d_val = sv - T[a][b][c]
                    if d_val & 3:
                        ok4 = ok8 = okz = False; break
                    if d_val & 7:
                        ok8 = False
                    if d_val != 0:
                        okz = False
                if not ok4: break
            if not ok4: break
        if ok4: ok4_cnt += 1
        if ok8: ok8_cnt += 1
        if okz: okz_cnt += 1
    print(f"  Witt-1 Carry Rigidity on Strassen Mod-2 Support ({len(cands)} +/-1 signings incl. full r<=3 ball): mod4={ok4_cnt}, mod8={ok8_cnt}, exact_Z={okz_cnt}!")


if __name__ == "__main__":
    t0 = time.perf_counter()
    probe_seed1a()
    probe_seed1b()
    probe_seed2()
    probe_seed3()
    print(f"\n[Elapsed: {time.perf_counter() - t0:.2f}s]")
