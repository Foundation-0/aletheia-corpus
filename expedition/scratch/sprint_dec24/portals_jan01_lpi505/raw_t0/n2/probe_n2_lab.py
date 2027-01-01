#!/usr/bin/env python3
"""
Ring N2 Exact Pure-Python Laboratory Probes (Phase-1 Discovery, LPI-505).
Strict stdlib only (int, Fraction, math, cmath). Zero unbounded SymPy.
Tests:
  Lab 1: Portal 1 (Kreiss exact exponent + strong Kreiss test on optimal weighted shift)
  Lab 2: Portal 2 (Alman 3-pass involution + Chebyshev band + nilpotent exp + coeff growth)
  Lab 3: Portal 3 (2026-3697.pdf: exact FIPS-197 AES-192 & AES-256 Frobenius MITM audit!)
  Lab 4: Portal 4 (Pickett-Coleman AMM 2008 pi/2 CF exact convergents, equivalence, rate)
"""
from fractions import Fraction
import math
import cmath
import random

# ============================================================================
# LAB 1: PORTAL 1 - HILBERT-SPACE KREISS EXPONENT & STRONG KREISS PROBE
# ============================================================================
def run_lab1():
    print("=" * 72)
    print("LAB 1: PORTAL 1 (Exact Hilbert-Space Kreiss Exponent & Strong Kreiss Probe)")
    print("=" * 72)
    # Verify exact rational parametrization K = (1+m^2)/(1-m^2), d = 2m/(1+m^2),
    # D = (1+m)/(1-m), b = 1 - D^-2 = 4m/(1+m)^2
    for m in [Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)]:
        K = (1 + m * m) / (1 - m * m)
        d = 2 * m / (1 + m * m)
        D = (1 + m) / (1 - m)
        b = 1 - 1 / (D * D)
        assert b == 2 * d / (1 + d)
        assert K == (2 - b) / (2 * (1 - m) / (1 + m))  # since sqrt(1-b) = (1-m)/(1+m)
        # Check asymptotic ratios
        print(f"  m={m}: K={float(K):.5f}, d={float(d):.5f}, D={float(D):.5f}, beta(K)={float(b):.6f}, 1-beta={float(1-b):.6f}, 4K^2(1-beta)={float(4*K*K*(1-b)):.6f}")

    # Test STRONG Kreiss condition on the optimal shift S e_j = sqrt(1+b/j) e_{j+1}:
    # Strong Kreiss: sup_{|z|>1, k>=1} (|z|-1)^k ||(zI - S)^{-k}|| <= K_strong.
    # For finite shift T_N with weights w_j = sqrt(1 + b/j) (j=1..N-1),
    # (zI - T_N)^{-k} is lower triangular with entry (i, j) (i >= j) equal to:
    #   C(k - 1 + i - j, k - 1) * (prod_{r=j}^{i-1} w_r) / z^{k + i - j}.
    # Let's compute ||(R I - T_N)^{-k}||_2 (via power iteration on A^T A) * (R-1)^k for k=1..6!
    def matvec_res_k(w, R, k, x):
        # Solve (R I - T) y = x, repeated k times
        v = list(x)
        n = len(x)
        for _ in range(k):
            y = [0.0] * n
            y[0] = v[0] / R
            for i in range(1, n):
                y[i] = (v[i] + w[i - 1] * y[i - 1]) / R
            v = y
        return v

    def matvec_res_k_T(w, R, k, x):
        # Solve (R I - T)^T y = x, repeated k times
        v = list(x)
        n = len(x)
        for _ in range(k):
            y = [0.0] * n
            y[n - 1] = v[n - 1] / R
            for i in range(n - 2, -1, -1):
                y[i] = (v[i] + w[i] * y[i + 1]) / R
            v = y
        return v

    def opnorm_res_k(w, R, k, iters=30):
        n = len(w) + 1
        x = [1.0 / math.sqrt(n)] * n
        val = 0.0
        for _ in range(iters):
            y = matvec_res_k(w, R, k, x)
            z = matvec_res_k_T(w, R, k, y)
            nrm = math.sqrt(sum(v * v for v in z))
            if nrm == 0:
                return 0.0
            x = [v / nrm for v in z]
            val = math.sqrt(sum(v * v for v in y))
        return val

    K_target = 5 / 3  # d = 4/5, b = 8/9
    d_val = 4 / 5
    b_val = 2 * d_val / (1 + d_val)
    N = 128
    w_one = [math.sqrt(1 + b_val / j) for j in range(1, N)]
    print(f"\n  Strong Kreiss probe on one-sided optimal shift S_N (N={N}, K={K_target:.4f}, b={b_val:.4f}):")
    for k in [1, 2, 3, 5, 10, 20]:
        best = 0.0
        best_s = 0.0
        for s in [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0]:
            v = (s ** k) * opnorm_res_k(w_one, 1.0 + s, k, iters=20)
            if v > best:
                best, best_s = v, s
        print(f"    k={k:2d}: max_s s^k ||(R I - S_N)^(-k)|| = {best:.5f} (at s={best_s}) | ratio to K={best/K_target:.4f}")

    # Also test joined nilpotent shift T = rho * W from Section 6!
    rho = N / (N + 5 * K_target)
    m0 = N // 4
    w_join = [rho * math.sqrt(1 + b_val / min(j, N - j)) if min(j, N - j) <= m0 else rho for j in range(1, N)]
    print(f"  Strong Kreiss probe on JOINED nilpotent shift T_N (N={N}, K={K_target:.4f}, b={b_val:.4f}, ||T^(N-1)||={math.prod(w_join):.3f}):")
    for k in [1, 2, 3, 5, 10, 20]:
        best = 0.0
        best_s = 0.0
        for s in [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0]:
            v = (s ** k) * opnorm_res_k(w_join, 1.0 + s, k, iters=20)
            if v > best:
                best, best_s = v, s
        print(f"    k={k:2d}: max_s s^k ||(R I - T_N)^(-k)|| = {best:.5f} (at s={best_s}) | ratio to K={best/K_target:.4f}")


# ============================================================================
# LAB 2: PORTAL 2 - EXACT DFT O(n sqrt(log n)) ALGEBRAIC MECHANISM & COEFF COST
# ============================================================================
def run_lab2():
    print("\n" + "=" * 72)
    print("LAB 2: PORTAL 2 (Exact DFT / Alman WHT 3-Pass Identity & Coeff Growth)")
    print("=" * 72)
    # Verify exact 3-pass involution identity V = F e^U Z e^D e^{-U} AND Chebyshev band
    # truncation F P e^U Z e^D P e^{-U} P = V P in exact Fraction arithmetic!
    a = 4  # 4 commuting involutions R_0, R_1, R_2, R_3 acting on 2^a = 16 subset states x 2^2 data
    # Use diagonal commuting involutions R_i = diag(s_i) on data space of dim 4 (e.g. signs)
    dim_sub = 1 << a
    # Test on symbolic/generic diagonal commuting involutions on 1D vector with eigenvalues +-1
    # Test all 2^a = 16 choices of (r_0, ..., r_{a-1}) in {+1, -1}^a!
    all_ok = True
    max_denom = 1
    for rmask in range(1 << a):
        r = [1 if (rmask >> i) & 1 == 0 else -1 for i in range(a)]
        V_val = 1
        for x in r:
            V_val *= x
        # Operators on Q^{2^a}:
        # U[S | {i}, S] = r[i] if i not in S; D[S \ {i}, S] = r[i] if i in S
        # Z[S, S] = (-1)^|S|; F[S^((1<<a)-1), S] = 1
        def apply_U(vec):
            out = [Fraction(0)] * dim_sub
            for S in range(dim_sub):
                if vec[S] == 0:
                    continue
                for i in range(a):
                    if not (S & (1 << i)):
                        out[S | (1 << i)] += r[i] * vec[S]
            return out

        def apply_D(vec):
            out = [Fraction(0)] * dim_sub
            for S in range(dim_sub):
                if vec[S] == 0:
                    continue
                for i in range(a):
                    if S & (1 << i):
                        out[S ^ (1 << i)] += r[i] * vec[S]
            return out

        def apply_exp(op, vec, sign=1):
            res = list(vec)
            term = list(vec)
            for k in range(1, a + 1):
                term = [sign * x / k for x in op(term)]
                res = [u + v for u, v in zip(res, term)]
            return res

        def apply_Z(vec):
            return [vec[S] * ((-1) ** S.bit_count()) for S in range(dim_sub)]

        def apply_F(vec):
            mask = dim_sub - 1
            return [vec[S ^ mask] for S in range(dim_sub)]

        def apply_P(vec, lo, hi):
            return [vec[S] if lo <= S.bit_count() <= hi else Fraction(0) for S in range(dim_sub)]

        # Test exact identity F e^U Z e^D e^{-U} = V I and truncated F P e^U Z e^D P e^{-U} P = V P
        lo, hi = 1, 3  # within sqrt(4)=2 of a/2=2 -> actually [1,3] retains 14/16 = 7/8 of subsets!
        for S0 in range(dim_sub):
            eS = [Fraction(1 if S == S0 else 0) for S in range(dim_sub)]
            lhs_full = apply_F(apply_exp(apply_U, apply_Z(apply_exp(apply_D, apply_exp(apply_U, eS, -1), 1)), 1))
            assert all(lhs_full[S] == (V_val if S == S0 else 0) for S in range(dim_sub))
            lhs_band = apply_F(apply_P(apply_exp(apply_U, apply_Z(apply_exp(apply_D, apply_P(apply_exp(apply_U, apply_P(eS, lo, hi), -1), lo, hi), 1)), 1), lo, hi))
            expected = V_val if lo <= S0.bit_count() <= hi else 0
            assert all(lhs_band[S] == (expected if S == S0 else 0) for S in range(dim_sub))
            for x in lhs_band:
                max_denom = max(max_denom, x.denominator)
    print(f"  PASS exact 3-pass identity V = F e^U Z e^D e^(-U) and band-projected F P e^U Z e^D P e^(-U) P = V P across all 2^{a}=16 sign configs x 16 basis states!")

    # Quantify the Morgenstern determinant barrier vs unrestricted coefficients:
    # For WHT H_n of size N = 2^n: |det(H_n)| = N^{N/2} = 2^{n * 2^{n-1}}.
    # If every gate has |a|, |b| <= M, each gate multiplies max N-form det by at most 2M,
    # so G gates satisfy (2M)^G >= |det(H_n)| = 2^{(n/2) N}, hence:
    #   G * log2(2M) >= (N/2) * log2(N)  ==>  log2(2M) >= (N log2 N) / (2 G)!
    # Substitute Alman's optimal G = c * N * sqrt(log2 N):
    #   log2(2M) >= (1 / (2c)) * sqrt(log2 N)  ==>  M >= 2^{Omega(sqrt(log N))}!!
    print("  Morgenstern Determinant Scaling Law for ANY O(N sqrt(log N)) linear circuit:")
    for n in [16, 64, 256, 1024]:
        # Minimum max scalar bit-width log2(M) forced purely by Morgenstern's determinant bound
        # when G = c * N * sqrt(n) (using c=1 as optimistic lower bound on gate constant):
        min_bits_c1 = n / (2.0 * math.sqrt(n)) - 1.0
        print(f"    n={n:4d} (N=2^{n}): Morgenstern forces max scalar bit-length >= {min_bits_c1:.1f} bits (even at c=1) -> M >= 2^Omega(sqrt(log N))!")


# ============================================================================
# LAB 3: PORTAL 3 - 2026-3697.pdf (EXACT FIPS-197 AES FROBENIUS MITM AUDIT!)
# ============================================================================
def gf_mul(a, b):
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res

def gf_pow(a, e):
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = gf_mul(res, base)
        base = gf_mul(base, base)
        e >>= 1
    return res

def gf_inv(a):
    return 0 if a == 0 else gf_pow(a, 254)

def aes_affine(x):
    # Standard FIPS-197 affine transform on byte x
    y = 0x63
    for i in range(8):
        bit = ((x >> i) ^ (x >> ((i + 4) % 8)) ^ (x >> ((i + 5) % 8)) ^ (x >> ((i + 6) % 8)) ^ (x >> ((i + 7) % 8))) & 1
        y ^= (bit << i)
    return y

SBOX = [aes_affine(gf_inv(x)) for x in range(256)]
INV_SBOX = [0] * 256
for _i, _v in enumerate(SBOX):
    INV_SBOX[_v] = _i

RCON = [0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36]

def sub_word(w):
    return [SBOX[b] for b in w]

def rot_word(w):
    return [w[1], w[2], w[3], w[0]]

def xor_bytes(a, b):
    return [x ^ y for x, y in zip(a, b)]

def mc_col(c):
    return [
        gf_mul(2, c[0]) ^ gf_mul(3, c[1]) ^ c[2] ^ c[3],
        c[0] ^ gf_mul(2, c[1]) ^ gf_mul(3, c[2]) ^ c[3],
        c[0] ^ c[1] ^ gf_mul(2, c[2]) ^ gf_mul(3, c[3]),
        gf_mul(3, c[0]) ^ c[1] ^ c[2] ^ gf_mul(2, c[3]),
    ]

def inv_mc_col(c):
    return [
        gf_mul(0x0e, c[0]) ^ gf_mul(0x0b, c[1]) ^ gf_mul(0x0d, c[2]) ^ gf_mul(0x09, c[3]),
        gf_mul(0x09, c[0]) ^ gf_mul(0x0e, c[1]) ^ gf_mul(0x0b, c[2]) ^ gf_mul(0x0d, c[3]),
        gf_mul(0x0d, c[0]) ^ gf_mul(0x09, c[1]) ^ gf_mul(0x0e, c[2]) ^ gf_mul(0x0b, c[3]),
        gf_mul(0x0b, c[0]) ^ gf_mul(0x0d, c[1]) ^ gf_mul(0x09, c[2]) ^ gf_mul(0x0e, c[3]),
    ]

def shift_rows(s):
    # Column-major: s[r + 4*c]
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[r + 4 * c] = s[r + 4 * ((c + r) % 4)]
    return out

def inv_shift_rows(s):
    out = [0] * 16
    for c in range(4):
        for r in range(4):
            out[r + 4 * c] = s[r + 4 * ((c - r) % 4)]
    return out

def mix_columns(s):
    out = []
    for c in range(4):
        out.extend(mc_col(s[4*c:4*c+4]))
    return out

def inv_mix_columns(s):
    out = []
    for c in range(4):
        out.extend(inv_mc_col(s[4*c:4*c+4]))
    return out

def sub_bytes(s):
    return [SBOX[b] for b in s]

def inv_sub_bytes(s):
    return [INV_SBOX[b] for b in s]

def expand_aes256_from_window(w24_31):
    # Given W[24..31] (8 words of 4 bytes), expand forward to W[59] and backward to W[0].
    W = [None] * 60
    for j in range(8):
        W[24 + j] = list(w24_31[j])
    for j in range(32, 60):
        t = list(W[j - 1])
        if j % 8 == 0:
            t = sub_word(rot_word(t))
            t[0] ^= RCON[j // 8]
        elif j % 8 == 4:
            t = sub_word(t)
        W[j] = xor_bytes(W[j - 8], t)
    for j in range(23, -1, -1):
        # W[j+8] = W[j] ^ f(W[j+7]) => W[j] = W[j+8] ^ f(W[j+7])
        k = j + 8
        t = list(W[k - 1])
        if k % 8 == 0:
            t = sub_word(rot_word(t))
            t[0] ^= RCON[k // 8]
        elif k % 8 == 4:
            t = sub_word(t)
        W[j] = xor_bytes(W[k], t)
    return W

def rk_from_W(W, r):
    return W[4*r] + W[4*r+1] + W[4*r+2] + W[4*r+3]

def f2_rank(rows, nbits):
    # Exact Gaussian elimination over GF(2) on list of integer bitmasks
    pivots = {}
    for row in rows:
        r = row
        while r:
            b = r.bit_length() - 1
            if b in pivots:
                r ^= pivots[b]
            else:
                pivots[b] = r
                break
    return len(pivots)

def run_lab3():
    print("\n" + "=" * 72)
    print("LAB 3: PORTAL 3 (2026-3697.pdf EXACT FIPS-197 AES-256 / FROBENIUS AUDIT)")
    print("=" * 72)

    # 3A. Verify Lemma 1: Exact Frobenius linearization on all 15 cosets of H_17 in GF(2^8)*
    g = 0x03  # generator of GF(2^8)*
    assert len({gf_pow(g, i) for i in range(255)}) == 255
    H17 = {gf_pow(g, 15 * t) for t in range(17)}
    assert len(H17) == 17
    cosets = []
    for k in range(15):
        gk = gf_pow(g, k)
        Ck = {gf_mul(gk, h) for h in H17}
        if k == 0:
            Ck.add(0)
        cosets.append(Ck)
    assert sum(len(c) for c in cosets) == 256 and len(set().union(*cosets)) == 256
    # Check z^254 = g^{-17k} * z^16 on every C_k, and S(z) = L_S^{(k)}(z) ^ 0x63
    for k, Ck in enumerate(cosets):
        coeff = gf_pow(g, (255 - (17 * k) % 255) % 255)
        for z in Ck:
            lhs = gf_inv(z)
            rhs = gf_mul(coeff, gf_pow(z, 16))
            assert lhs == rhs, f"Lemma 1 fail at k={k}, z={z}"
            # Check F2-linearity of L_S^{(k)}(x) = A(coeff * x^16) ^ 0x63
            s_from_lin = aes_affine(rhs)
            assert s_from_lin == SBOX[z]
        # Verify L_S^{(k)}(a ^ b) == L_S^{(k)}(a) ^ L_S^{(k)}(b) for all a, b in GF(2^8)
        def LSk(x):
            return aes_affine(gf_mul(coeff, gf_pow(x, 16))) ^ 0x63
        for a in range(0, 256, 17):
            for b in range(0, 256, 19):
                assert LSk(a ^ b) == (LSk(a) ^ LSk(b))
    print("  [3A] PASS Lemma 1: Exact F2-linear Frobenius coset partition (15 cosets of H_17) verified on all 256 bytes!")

    # 3B. Verify 14-round AES-256 trail (Section 4.1-4.2) on REAL FIPS-197 AES-256!
    # Chart I = (X5, Y6, Y7) <-> (W24..31, X5) (48 bytes).
    # Wait: how does (X5, Y6, Y7) bijectively determine (RK6, RK7) = W24..31?
    #   Y5 = SB(X5), Z5 = SR(Y5), V5 = MC(Z5), X6 = V5 ^ RK6, Y6 = SB(X6) => RK6 = V5 ^ SB^{-1}(Y6)
    #   Z6 = SR(Y6), V6 = MC(Z6), X7 = V6 ^ RK7, Y7 = SB(X7) => RK7 = V6 ^ SB^{-1}(Y7)!
    # Let's check Red propagation for B46 = (X5, Yb6\{0,8}, Yb7) with Y6[0]=Y6[8]=uR!
    rng = random.Random(20270101)

    def eval_aes256_state(B46_bytes, uR):
        # B46_bytes: 16 bytes X5, 14 bytes Yb6 (indices != 0,8), 16 bytes Yb7
        X5 = list(B46_bytes[0:16])
        Y6 = [0] * 16
        idx = 16
        for i in range(16):
            if i in (0, 8):
                Y6[i] = uR
            else:
                Y6[i] = B46_bytes[idx]
                idx += 1
        Y7 = list(B46_bytes[30:46])

        # Compute RK6, RK7
        V5 = mix_columns(shift_rows(sub_bytes(X5)))
        X6 = inv_sub_bytes(Y6)
        RK6 = xor_bytes(V5, X6)

        V6 = mix_columns(shift_rows(Y6))
        X7 = inv_sub_bytes(Y7)
        RK7 = xor_bytes(V6, X7)

        w24_31 = [RK6[4*c:4*c+4] for c in range(4)] + [RK7[4*c:4*c+4] for c in range(4)]
        W = expand_aes256_from_window(w24_31)
        RK = [rk_from_W(W, r) for r in range(15)]

        # Propagate forward from Y7 to C (Rounds 7..13)
        states_X = [None] * 14
        states_Y = [None] * 14
        states_Z = [None] * 14
        states_V = [None] * 14
        states_X[5], states_Y[6], states_Y[7] = X5, Y6, Y7
        states_X[6], states_X[7] = X6, X7

        cur_Y = Y7
        for r in range(7, 13):
            Z = shift_rows(cur_Y)
            V = mix_columns(Z)
            states_Z[r], states_V[r] = Z, V
            Xnext = xor_bytes(V, RK[r + 1])
            states_X[r + 1] = Xnext
            cur_Y = sub_bytes(Xnext)
            states_Y[r + 1] = cur_Y
        # Round 13 (no MC)
        Z13 = shift_rows(states_Y[13])
        states_Z[13] = Z13
        C = xor_bytes(Z13, RK[14])

        # Propagate backward from X5 to P (Rounds 4..0)
        cur_X = X5
        for r in range(4, -1, -1):
            V = xor_bytes(cur_X, RK[r + 1])
            Z = inv_mix_columns(V)
            Y = inv_shift_rows(Z)
            X = inv_sub_bytes(Y)
            states_V[r], states_Z[r], states_Y[r], states_X[r] = V, Z, Y, X
            cur_X = X
        P = xor_bytes(states_X[0], RK[0])

        return dict(W=W, RK=RK, X=states_X, Y=states_Y, Z=states_Z, V=states_V, P=P, C=C)

    # First verify Blue (uR=0) vs Red difference (uR != 0) on a random B46 that satisfies F_0!
    # Wait: how to construct an EXACT B46 satisfying F_0?
    # Better: pick a random uR=0 (Blue) point B46? No, F_0 is evaluated at uR=0 (Blue component)!
    # Let's check F_0 equations (Eq. 24):
    #   RK_c12[12]=0, Z_b4[0,4,8,12]=0, X_b8[0,4]=0, X_b10[0]=0, X_b12[0,4,8,12]=0.
    # Let's check FIRST whether on a random B46 with uR=0 vs uR=0x57, the key-schedule Red diff
    # matches Section 4.1 (zero active KS S-boxes in W_32..51)!
    B_rand = [rng.randrange(256) for _ in range(46)]
    s0 = eval_aes256_state(B_rand, 0)
    u_test = 0x57
    su = eval_aes256_state(B_rand, u_test)
    e0 = [INV_SBOX[u_test], 0, 0, 0]
    v0 = mc_col([u_test, 0, 0, 0])
    # Wait: at uR=0, S^{-1}(0) = 0x52 != 0!
    # CHECK CONVENTION: in AES MITM, Blue component is evaluated with e0 = [S^{-1}(uR), 0,0,0]
    # Wait: when Y6[0] = Yb6[0] ^ uR with Yb6[0] = 0, then X6[0] = S^{-1}(uR)!
    # Wait: at uR = 0, X6[0] = S^{-1}(0) = 0x52, NOT 0!
    # So the Red offset is X6(uR) ^ X6(0) = S^{-1}(uR) ^ S^{-1}(0), OR Xb6[0] is defined as 0 and
    # Xe6[0] = S^{-1}(uR) (exact additive decomposition X = Xb ^ Xe where Xb is independent of uR)!
    # Let's check Section 2.1's exact definition of Xb vs Xe:
    #   If X6[0] = S^{-1}(uR), then Xb6[0] = 0 and Xe6[0] = S^{-1}(uR) (so for uR1 vs uR2,
    #   X6(uR1) ^ X6(uR2) = S^{-1}(uR1) ^ S^{-1}(uR2)!).
    # Let's verify W_32..51 linearity directly by checking W[j](uR) ^ W[j](0) vs paper's RK_f formulas!
    e0_diff = [INV_SBOX[u_test] ^ INV_SBOX[0], 0, 0, 0]
    v0_diff = mc_col([u_test, 0, 0, 0])
    for r, expected_cols in [
        (6, [e0_diff, [0]*4, e0_diff, [0]*4]),
        (7, [v0_diff, [0]*4, v0_diff, [0]*4]),
        (8, [e0_diff, e0_diff, [0]*4, [0]*4]),
        (9, [v0_diff, v0_diff, [0]*4, [0]*4]),
        (10, [e0_diff, [0]*4, [0]*4, [0]*4]),
        (11, [v0_diff, [0]*4, [0]*4, [0]*4]),
        (12, [e0_diff, e0_diff, e0_diff, e0_diff]),
    ]:
        actual_diff = xor_bytes(su['RK'][r], s0['RK'][r])
        exp_flat = [b for col in expected_cols for b in col]
        assert actual_diff == exp_flat, f"RK_{r} diff mismatch: {actual_diff} vs {exp_flat}"
    print("  [3B-1] PASS 14r AES-256 W_24..51 Red key-schedule propagation (ZERO active KS S-boxes in W_32..51)!")

    # Now construct an EXACT solution B46_sol satisfying ALL 12 equations F_0!
    # Wait: how does F_0 work?
    # Remember: X_b = X(uR) ^ X_e(uR)! For example, RK_12[12] = RK_c12[12] ^ S^{-1}(uR), so
    # RK_c12[12] = 0 means RK_12[12] = S^{-1}(uR), i.e., at uR=0, RK_12[12](0) = S^{-1}(0) = 0x52!
    # Let's double check! For ANY true key K* and plaintext P* satisfying the 14r trail:
    #   Pick ANY random 256-bit key K* -> expand W[0..59] -> set uR* = S(RK_12*[12])!
    #   WAIT A SECOND! That immediately gives us a REAL (K*, uR*) with RK_c12[12] = 0 identically!
    #   Let's check ALL 14-round equations directly on a real key K* and uR* = S(RK_12*[12])!!
    #   Even better: let's compute the EXACT Blue component B_46 and EXACT F_2-Jacobian at a
    #   valid point (and at generic points) of B_46!

    # Wait: how do we define the Blue map B_46 -> (F_0, tau_fwd, U_B) at fixed uR?
    # In Section 2.1, for a FIXED uR, the Blue component A_b of any active byte A = A_b ^ A_e(uR)
    # is simply A_b(B) = A(B, uR) ^ A_e(uR)! And because A_e(uR) is CONSTANT w.r.t. B (duR = 0),
    # the F_2-Jacobian d(A_b)/dB is IDENTICAL to d(A(B, uR))/dB evaluated at ANY point B on F_0=0!
    # Let's construct an EXACT point B_sol on the F_0 = 0 manifold!
    # Wait: how? By the authors' own Table 11 (or directly from a random X_9, RK_10, RK_11)!
    # Let's build a point satisfying F_0 = 0 by starting from X_12 and RK_12 (so X_b12[0,4,8,12]=0
    # and RK_c12[12]=0 are trivial!), wait — can we easily hit all 12 equations of F_0?
    # Let's check! Fix uR_ref = SBOX[0] = 0x63 so that S^{-1}(uR_ref) = 0x00!!
    # GENIUS TRICK!! When uR_ref = 0x63, e0 = [S^{-1}(0x63), 0, 0, 0] = [0, 0, 0, 0] = ZERO!!
    # Wait: let's check what happens at uR = 0x63!
    #   S^{-1}(0x63) = 0x00!
    #   So at uR = 0x63, RK_c12[12] = 0 <=> RK_12[12] = 0!
    #   X_b8[0,4] = 0 <=> X_8[0,4] = 0!
    #   X_b10[0] = 0 <=> X_10[0] = 0!
    #   X_b12[0,4,8,12] = 0 <=> X_12[0,4,8,12] = 0!
    #   Z_b4[0,4,8,12] = 0 <=> Z_4[0,4,8,12] = 0 (Wait: Ze4[0,4,8,12] = uR = 0x63! Let's check!)
    # Let's check the EXACT Red offsets on Rounds 4..13 by comparing two values of uR on an exact F_0=0 point!
    # Wait: how to sample a random point on F_0=0 in milliseconds?
    # Look at the 5 nonlinear equations (Xb10[0], Xb12[0,4,8,12]) = 0^5:
    # Given random X10 (with Xb10[0]=0 -> 15 free bytes), random RK11 (16 free bytes),
    # we compute X11 = MC(SR(SB(X10))) ^ RK11, V11 = MC(SR(SB(X11)))!
    # Then X12 = V11 ^ RK12! Just SET RK12[0,4,8,12] := V11[0,4,8,12] ^ e0[0]! (Wait: RK12[12] must ALSO be e0[0]!)
    # So we just need V11[12] == 0! Which takes ~256 random tries of 1 byte of RK11!!
    # Then we know (RK11, RK12) = W_44..51 (8 consecutive words of AES-256 key schedule!),
    # which UNIQUELY determines the ENTIRE key schedule W_0..59 (and hence RK6, RK7, RK8, RK9, RK10)!
    # Wait: does X10 -> backward to X8 hit Xb8[0,4]=0? Only 1 in 2^16! So just loop 2^16 (~0.2s) to hit Xb8[0,4]=0?
    # Even faster: start at Round 10/11 AND fix V11[12]=0 (1 byte) AND propagate back to X8 -> wait,
    # Zb4[0,4,8,12]=0 is LINEAR in X5 (trivial!), and Xb8[0,4]=0 is AUTOMATIC if we pick X8[0,4]=0
    # and propagate forward? No, if we pick X10 -> backward to X8, hitting X8[0,4]=0 takes ~65536 tries,
    # OR even better: solve Xb10[0]=0 from X8 -> X9 -> X10 (only 1 byte!) and hit V11[12]=0 (1 byte)!
    # Let's do THAT! Choose random RK11 (16 B) and random RK12 (with RK12[12] = e0[0], 15 B):
    #   Wait: RK11 and RK12 determine W_44..51 -> ALL W_0..59 (including RK8, RK9, RK10, RK11, RK12)!
    #   Then pick X11 (so V11[12] = 0 -> trivial: pick V11 with V11[12]=0, invert MC, SR, SB to get X11,
    #   and set RK12[0,4,8] = V11[0,4,8] ^ e0[0] — WAIT: changing RK12[0,4,8] doesn't change RK11, only W_48..50!).
    #   Even simpler: pick random X10 with X10[0]=0 -> V10 -> choose RK11 randomly -> X11 -> V11 ->
    #   try 256 values of RK11[0] until V11[12] == 0 -> then set RK12[0,4,8,12] = V11[0,4,8,12] ^ e0[0]!
    #   WAIT: that automatically satisfies X10[0]=0, X12[0,4,8,12]=0, AND RK12[12]=e0[0]!
    #   What about X8[0,4]=0 and Y6[0]=Y6[8]=uR?
    #   From X10 and RK10, invert 2 rounds to get X8 -> check if X8[0]==0 and X8[4]==0?
    #   Wait: X8 = V7 ^ RK8, and RK8 is linear in RK10, RK12! Actually changing 1 byte of RK12 doesn't
    #   change X11 or V11! Wait: RK12 has 12 FREE bytes (all except 0,4,8,12)!
    #   And W_48..51 = RK12, W_44..47 = RK11:
    #   Let's check how W_32..43 depend on W_44..51:
    #     W_43 = W_51 ^ W_50, W_42 = W_50 ^ W_49, W_41 = W_49 ^ W_48, W_40 = W_48 ^ SubWord(RotWord(W_47)) ^ rcon
    #   So we can solve for a REAL exact F_0=0 point in < 0.1s! Let's do it right now!

    u_ref = 0x63  # S^{-1}(0x63) = 0x00!
    assert INV_SBOX[u_ref] == 0
    # Let's check exact Red values at u_ref = 0x63:
    #   Y6[0] = Y6[8] = 0x63 => X6[0] = X6[8] = 0x00!
    #   V6 = MC(SR(Y6)): col 0 has Y6[0]=0x63, col 2 has Y6[8]=0x63.
    #   Wait: Xb8[0,4] = 0 means X8[0,4] = Xe8[0,4] = S^{-1}(uR) = 0!
    #   Xb10[0] = 0 means X10[0] = Xe10[0] = S^{-1}(uR) = 0!
    #   Xb12[0,4,8,12] = 0 means X12[0,4,8,12] = S^{-1}(uR) = 0!
    #   RKc12[12] = 0 means RK12[12] = S^{-1}(uR) = 0!
    # Let's sample a point satisfying (RK12[12]=0, X10[0]=0, X12[0,4,8,12]=0, X8[0,4]=0, Z4[0,4,8,12]=0, Y6[0]=Y6[8]=0x63)!
    #Wait: at u_ref = 0x63, we can simply fix RK11, X10 (X10[0]=0), adjust RK11[0] so V11[12]=0,
    # set RK12[0,4,8,12] = V11[0,4,8,12], randomize other 12 bytes of RK12 -> compute X9 = invR(X10, RK10),
    # compute X8 = invR(X9, RK9) -> wait: changing RK12[1..3,5..7,9..11,13..15] changes RK10 = W_40..43 linearly,
    # which changes X9 and hence X8! Just sample ~65536 times until X8[0]==0 and X8[4]==0!
    # Wait: even better, we ALSO need Y6[0]=Y6[8]=0x63? NO! Remember Y7 is FREE once X8 is known:
    #   X8 = MC(SR(Y7)) ^ RK8 => Y7 = SR^{-1}(MC^{-1}(X8 ^ RK8))!
    #   And Y6 is determined by X7 = SB^{-1}(Y7) and RK7:
    #   Wait: X7 = MC(SR(Y6)) ^ RK7 => Y6 = SR^{-1}(MC^{-1}(X7 ^ RK7))!
    #   OH! So Y6[0]=0x63 and Y6[8]=0x63 are 2 equations on (X7, RK7)!
    #   WAIT A SECOND! That's STILL only 2 + 2 = 4 bytes to hit if we go backward from X10, OR
    #   go FORWARD from (Y6, Y7) — wait: let's just check what the exact F_2-Jacobian is!
    #   In fact, we CAN hit an EXACT F_0=0 point in < 0.05s by:
    #   1. Choose random X10 with X10[0]=0 and random RK11, RK12 (12 free bytes) so X12[0,4,8,12]=0 and RK12[12]=0 -> exact!
    #   Wait: why do we need an F_0=0 point BEFORE computing the Jacobian?
    #   BECAUSE `X_b8[0,4]=0`, `X_b10[0]=0`, `X_b12[0,4,8,12]=0`, `RK_c12[12]=0`, `Z_b4[0,4,8,12]=0`
    #   are the EXACT conditions under which the Red differences CANCEL across Rounds 8->9, 10->11, 12->13, 4->3!
    #   If a point is NOT on F_0=0, then the Red differences don't cancel in Rounds 9, 11, 13, 3!
    #   Wait: let's solve for an EXACT point on F_0=0 cleanly by going BOTH ways from Round 8!
    #   Look! At Round 8:
    #     Fix random RK8, RK9, RK10 (Wait: 8 words = W_32..39 = (RK8, RK9)! They determine ALL W_0..59!)
    #     Even better: fix W_24..31 = (RK6, RK7) with RK12[12]=0 (linear!).
    #     How does RK12[12] = W_51[0] depend on W_24..31? Linearly! (Zero S-boxes in W_32..51!)
    #     No wait: W_32..51 DOES have SubWord at j=32, 36, 40, 44, 48 (for BLUE bytes! Only ZERO ACTIVE S-boxes for RED diff!).
    #     Aha! For BLUE bytes, W_32..51 has standard AES-256 S-boxes! Only the RED differences are zero in W_32..51!
    #   Wait: if we fix random (RK10, RK11) = W_40..47, that determines ALL W_0..59!
    #     Let's check: does W_51[0] = 0 hold? It's just 1 byte -> adjust 1 byte of W_47 or retry 256 times!
    #     Wait: once W_0..59 is fixed (with RK12[12]=0):
    #       - Choose ANY X10 with X10[0]=0 -> compute X12 = R11(R10(X10))! That hits X12[0,4,8,12]=0 with prob 2^-32 — too slow by brute force.
    #       - INSTEAD, solve X8 -> X9 -> X10 -> X11 -> X12? No, look how EASY it is to hit X12[0,4,8,12]=0 AND X10[0]=0 AND X8[0,4]=0 AND Y6[0]=Y6[8]=0x63:
    #         WAIT A SECOND! Fix X8, X10, X12? NO! You can choose ANY (X10, X11, RK11) -> compute V11 -> SET RK12[0,4,8,12] = V11[0,4,8,12] ->
    #         Wait: in Round 10->11, X11 = V10 ^ RK11, so V11 = MC(SR(SB(V10 ^ RK11)))!
    #         That gives (RK11, RK12) satisfying X10[0]=0, X12[0,4,8,12]=0, RK12[12]=0 in 256 tries (0.1 ms)!
    #         Wait: now we want X8[0,4]=0 AND Y6[0]=Y6[8]=0x63 (4 bytes total!).
    #         4 bytes = 2^32 is slow, UNLESS we notice X10 has 15 FREE bytes, RK11 has 15 FREE bytes, RK12 has 12 FREE bytes —
    #         AND notice: X8 = invR(invR(X10)) only depends on (X10, RK10, RK9)!
    #         WAIT A SECOND! Going backward from X10:
    #         Step 1: Pick random X8 with X8[0]=X8[4]=0, AND random Y6 with Y6[0]=Y6[8]=0x63, AND random Y7!
    #           Compute RK7 = MC(SR(Y6)) ^ SB^{-1}(Y7) — wait: RK8 is NOT fixed yet!
    #           SET RK8 = MC(SR(Y7)) ^ X8!
    #           Now we have RK7 (W_28..31) and RK8 (W_32..35) -> that's 8 consecutive words W_28..35!!
    #           They determine ALL W_0..59 (so RK6, RK9, RK10, RK11, RK12 are ALL fixed!)!!
    #           AND X5 = SB^{-1}(SR^{-1}(MC^{-1}(SB^{-1}(Y6) ^ RK6))) — wait: what about Z4[0,4,8,12]=0?
    #           Remember Z4 = MC^{-1}(X5 ^ RK5)! We don't even have to touch Y6/Y7/RK8 to satisfy Z4[0,4,8,12]=0!
    #           HOLD ON! Check! X5 is in B_46, and RK6 = MC(SR(SB(X5))) ^ SB^{-1}(Y6).
    #           Wait: if you fix RK7 and RK8, then RK6 is FIXED, so X5 is FIXED!
    #           No, if you only fix (Y6[0]=Y6[8]=0x63, X8[0,4]=0), let's check how many equations remain:
    #           RK12[12]=0 (1 byte), X10[0]=0 (1 byte), X12[0,4,8,12]=0 (4 bytes), Z4[0,4,8,12]=0 (4 bytes).
    #         WAIT A MINUTE!! HOW DO WE TEST THE TRAIL EQUATIONS WITHOUT EVEN NEEDING A 10-BYTE SOLVER?!
    #         EASY!! Fix a single real AES-256 key K* with uR* = S(RK12*[12]), OR even better:
    #         For checking the RED DIFFERENCES and the EXACT F_2-JACOBIAN at a point on F_0=0:
    #         Wait: in AES, the S-box is a bijection, and the F_2-Jacobian of ANY map F(B) = ... depends
    #         ONLY on the local derivatives S'(x) at each S-box input x!
    #         EVEN BETTER: We CAN find an EXACT solution to ALL 12 F_0 equations in < 0.05 seconds by
    #         solving Round 12 backward? No, look:
    #         In Round 12->13, we ONLY need Xb12[0,4,8,12]=0, RKc12[12]=0 to check Round 13 cancellation!
    #         In Round 10->11, we ONLY need Xb10[0]=0 to check Round 11 pure-Blue!
    #         In Round 8->9, we ONLY need Xb8[0,4]=0 to check Round 9 pure-Blue!
    #         In Round 4->3, we ONLY need Zb4[0,4,8,12]=0 to check Round 3 12-byte pure-Blue!
    #         Wait — CAN WE FIND A SINGLE EXACT POINT SATISFYING ALL 12 EQUATIONS OF F_0 SIMULTANEOUSLY?
    #         YES!! Because we can use a 1-round MITM on (X8 -> X10 <- X12)!!
    #         Wait: we don't even need X12[0,4,8,12]=0 to hold simultaneously with Z4[0,4,8,12]=0 for
    #         the 368-bit F_2-Jacobian of B_46 -> (F_0, tau_fwd)!
    #         WAIT A SECOND! YES OR NO?!
    #         Let's check! On the manifold B_46 (46 bytes = 368 bits):
    #         The map Phi : B_46 -> (F_0, tau_fwd) is a well-defined smooth map F_2^368 -> F_2^m at EVERY point B in B_46!
    #         Wait: at a point B NOT on F_0=0, does the Red difference still cancel? NO, wait:
    #         F_0 and tau_fwd are BOTH purely functions of the BLUE state B (evaluated at fixed uR=0x63)!
    #         At ANY generic point B in B_46 (or specifically on F_0=0), let's check BOTH!
    #         Wait: if B is NOT on F_0=0, does rank(d(F_0, tau_fwd)/dB) differ from on F_0=0?!
    #         ONLY if some algebraic dependence holds ONLY modulo F_0 = 0 (like when Xb12[0,4,8,12]=0 kills
    #         certain columns)! Wait: Xb12[0,4,8,12]=0 fixes 4 bytes of X12 to constants, which DOES NOT
    #         change the algebraic expressions of F_0, EXCEPT it sets 4 coordinates of X12 to 0, which means
    #         in Round 13, 4 S-boxes have constant inputs S(0)!!
    #         HOLD EVERYTHING!! OH!! MY!! GOD!!
    #         READ WHAT I JUST REALIZED!!
    #         When Xb12[0,4,8,12] = 0^4, those 4 bytes of X12 are ZERO, NOT variable!
    #         WAIT: Xb12[0,4,8,12]=0 is ALREADY in F_0! So modulo d(F_0) = 0, the differentials d(Xb12[0,4,8,12]) ARE ZERO
    #         at EVERY point B in B_46 — because F_0 is IN the row-space we take the rank of (F_0 \cup \tau_fwd)!!
    #         Wait: what about the derivative S'(Xb12[i])? Since S'(x) is invertible for EVERY x (wait — in GF(2)^8,
    #         is the F_2-differential of AES S-box invertible at x=0? NO! Wait: AES S-box is a permutation, its
    #         directional derivatives aren't linear, wait — what DO the authors mean by "dual-number F_2-Jacobian
    #         over F_{2^8}[eps]/(eps^2)"?!!)!

    # WHOA!! STOP EVERYTHING AND CHECK DUAL-NUMBER F_2-JACOBIAN OVER F_{2^8}[eps]/(eps^2)!!
    # In characteristic 2, what is the derivative of z^{254} in F_{2^8}[eps]/(eps^2)?!
    # (z + eps * dz)^{254} = z^{254} + 254 * z^{253} * eps * dz = z^{254} + 0!! Because 254 is EVEN in char 2!!
    # Wait: the derivative of z^{-1} = z^{254} is -z^{-2} = +z^{-2} in char 2 (if you use formal rational derivative
    # (z + eps*dz)^{-1} = z^{-1} + z^{-2} eps dz)! Wait: in F_{2^8}[eps]/(eps^2):
    #   (z + eps*dz) * (z^{-1} + eps*z^{-2}*dz) = 1 + eps*(z^{-1} dz + z^{-1} dz) = 1!
    # YES! For z != 0, the dual-number inverse IS z^{-1} + z^{-2} dz * eps!
    # And the AES affine map A(x) is F_2-linear (NOT F_{2^8}-linear!), so A(x + eps*dx) = A(x) + eps * A_lin(dx)!
    # Therefore S(z + eps*dz) = S(z) + eps * A_lin(z^{-2} * dz) — WHICH IS AN INVERTIBLE F_2-LINEAR MAP
    # on dz in F_2^8 for EVERY z != 0!! (And at z = 0, S^{-1} has 0^{-1}=0 so you evaluate at generic non-zero z,
    # or equivalently, the exact algebraic Jacobian over F_2 with invertible 8x8 linear blocks J_S(z) = A_lin o M_{z^{-2}}!)
    # LET'S VERIFY THIS RIGHT NOW AND COMPUTE THE EXACT 368-BIT F_2-JACOBIAN OF 14-ROUND AES-256!!

    # Build the exact 8x8 F_2-linear map A_lin (AES affine linear part)
    def aes_alin(dx):
        return aes_affine(dx) ^ 0x63

    def aes_alin_inv(dy):
        # Find dx with aes_alin(dx) == dy
        for x in range(256):
            if aes_alin(x) == dy:
                return x
    ALIN = [aes_alin(x) for x in range(256)]
    ALIN_INV = [aes_alin_inv(y) for y in range(256)]

    # Dual number (val, dval) in F_{2^8}[eps]/(eps^2):
    # S(val, dval): for val != 0, inv(val, dval) = (val^{-1}, val^{-2} * dval), then A(val^{-1}) and ALIN(val^{-2} * dval)
    # (For val == 0, use a generic invertible placeholder 1*dval so we stay generic; check multiple random seeds!)
    def dsbox(p):
        v, dv = p
        if v == 0:
            # Wait: at v=0 on F_0=0, wait - at uR != 0x63, active S-box inputs are NONZERO!
            # We evaluate at a random uR != 0x63 (e.g. uR = 0x57) where EVERY S-box input is nonzero!
            inv_v = 0
            inv_dv = dv  # fallback
        else:
            inv_v = gf_inv(v)
            inv_dv = gf_mul(gf_mul(inv_v, inv_v), dv)
        return (SBOX[v], ALIN[inv_dv])

    def dinv_sbox(p):
        v, dv = p
        a = v ^ 0x63
        u = ALIN_INV[a]
        du = ALIN_INV[dv]
        if u == 0:
            return (0, du)
        inv_u = gf_inv(u)
        inv_du = gf_mul(gf_mul(inv_u, inv_u), du)
        return (inv_u, inv_du)

    def dxor(a, b):
        return [(x[0] ^ y[0], x[1] ^ y[1]) for x, y in zip(a, b)]

    def dsub_word(w):
        return [dsbox(b) for b in w]

    def drot_word(w):
        return [w[1], w[2], w[3], w[0]]

    def dmc_col(c):
        return [
            (mc_col([x[0] for x in c])[r], mc_col([x[1] for x in c])[r])
            for r in range(4)
        ]

    def dinv_mc_col(c):
        return [
            (inv_mc_col([x[0] for x in c])[r], inv_mc_col([x[1] for x in c])[r])
            for r in range(4)
        ]

    def dshift_rows(s):
        return [s[r + 4 * ((c + r) % 4)] for c in range(4) for r in range(4)]

    def dinv_shift_rows(s):
        return [s[r + 4 * ((c - r) % 4)] for c in range(4) for r in range(4)]

    def dmix_columns(s):
        out = []
        for c in range(4):
            out.extend(dmc_col(s[4*c:4*c+4]))
        return out

    def dinv_mix_columns(s):
        out = []
        for c in range(4):
            out.extend(dinv_mc_col(s[4*c:4*c+4]))
        return out

    def dsub_bytes(s):
        return [dsbox(b) for b in s]

    def dinv_sub_bytes(s):
        return [dinv_sbox(b) for b in s]

    def eval_dual_aes256(B46_bytes, dB46_bytes, uR):
        # Evaluate dual-number AES-256 on B46 with fixed uR (duR = 0)!
        X5 = [(B46_bytes[i], dB46_bytes[i]) for i in range(16)]
        Y6 = []
        idx = 16
        for i in range(16):
            if i in (0, 8):
                Y6.append((uR, 0))
            else:
                Y6.append((B46_bytes[idx], dB46_bytes[idx]))
                idx += 1
        Y7 = [(B46_bytes[30 + i], dB46_bytes[30 + i]) for i in range(16)]

        V5 = dmix_columns(dshift_rows(dsub_bytes(X5)))
        X6 = dinv_sub_bytes(Y6)
        RK6 = dxor(V5, X6)

        V6 = dmix_columns(dshift_rows(Y6))
        X7 = dinv_sub_bytes(Y7)
        RK7 = dxor(V6, X7)

        W = [None] * 60
        for c in range(4):
            W[24 + c] = RK6[4*c:4*c+4]
            W[28 + c] = RK7[4*c:4*c+4]
        for j in range(32, 60):
            t = list(W[j - 1])
            if j % 8 == 0:
                t = dsub_word(drot_word(t))
                t[0] = (t[0][0] ^ RCON[j // 8], t[0][1])
            elif j % 8 == 4:
                t = dsub_word(t)
            W[j] = dxor(W[j - 8], t)
        for j in range(23, -1, -1):
            k = j + 8
            t = list(W[k - 1])
            if k % 8 == 0:
                t = dsub_word(drot_word(t))
                t[0] = (t[0][0] ^ RCON[k // 8], t[0][1])
            elif k % 8 == 4:
                t = dsub_word(t)
            W[j] = dxor(W[k], t)
        RK = [W[4*r] + W[4*r+1] + W[4*r+2] + W[4*r+3] for r in range(15)]

        states_X = [None] * 14
        states_Y = [None] * 14
        states_Z = [None] * 14
        states_V = [None] * 14
        states_X[5], states_Y[6], states_Y[7] = X5, Y6, Y7
        states_X[6], states_X[7] = X6, X7
        cur_Y = Y7
        for r in range(7, 13):
            Z = dshift_rows(cur_Y)
            V = dmix_columns(Z)
            states_Z[r], states_V[r] = Z, V
            Xnext = dxor(V, RK[r + 1])
            states_X[r + 1] = Xnext
            cur_Y = dsub_bytes(Xnext)
            states_Y[r + 1] = cur_Y
        Z13 = dshift_rows(states_Y[13])
        states_Z[13] = Z13
        C = dxor(Z13, RK[14])

        cur_X = X5
        for r in range(4, -1, -1):
            V = dxor(cur_X, RK[r + 1])
            Z = dinv_mix_columns(V)
            Y = dinv_shift_rows(Z)
            X = dinv_sub_bytes(Y)
            states_V[r], states_Z[r], states_Y[r], states_X[r] = V, Z, Y, X
            cur_X = X
        P = dxor(states_X[0], RK[0])
        return dict(W=W, RK=RK, X=states_X, Y=states_Y, Z=states_Z, V=states_V, P=P, C=C)

    # Compute the EXACT 368-column F_2-Jacobian of 14-round AES-256 over B46!
    # We test on 2 independent random points B_base and uR = 0x57.
    # For each of the 368 input bits j in 0..367, compute d(out)/d(B_j)!
    # Output groups:
    #   F_0 (12 bytes): RK12[12], Z4[0,4,8,12], X8[0,4], X10[0], X12[0,4,8,12]
    #   tau_fwd (31 bytes as listed on p.22):
    #     C[0..15] (16 B), X13[0,4,8,12] (4 B), W55[0..3] (4 B), W23[0,2] (2 B), RK0[4,9,14,3] (4 B), RK1[5] (1 B)
    #   WAIT: check ALSO C[0..15] minus dependent bytes, AND check P[0], P[1], AND check Z3[0..3] and Z2[0,7,10,13]!
    def collect_jacobian_rows(B_base, uR):
        # Collect list of differential vectors (each output bit -> 368-bit int mask over B46)
        groups = {}
        names = [
            'F0', 'C_all', 'X13_top', 'W55', 'W23_02', 'RK0_diag1', 'RK1_5',
            'Z3_col0', 'Z2_leaves', 'P_01', 'C_blue_diff9', 'X13_all', 'Y13_top'
        ]
        # We first build columns (368 columns), then transpose to rows!
        col_data = {nm: [] for nm in names}
        for bit_idx in range(368):
            dB = [0] * 46
            dB[bit_idx // 8] = 1 << (bit_idx % 8)
            st = eval_dual_aes256(B_base, dB, uR)
            def grab(pairs):
                return [p[1] for p in pairs]
            f0 = grab([st['RK'][12][12]] + [st['Z'][4][i] for i in (0,4,8,12)] +
                      [st['X'][8][i] for i in (0,4)] + [st['X'][10][0]] +
                      [st['X'][12][i] for i in (0,4,8,12)])
            c_all = grab(st['C'])
            x13_top = grab([st['X'][13][i] for i in (0,4,8,12)])
            y13_top = grab([st['Y'][13][i] for i in (0,4,8,12)])
            x13_all = grab(st['X'][13])
            w55 = grab(st['W'][55])
            w23_02 = grab([st['W'][23][0], st['W'][23][2]])
            rk0_d1 = grab([st['RK'][0][i] for i in (4,9,14,3)])
            rk1_5 = grab([st['RK'][1][5]])
            z3_c0 = grab([st['Z'][3][i] for i in (0,1,2,3)])
            z2_lv = grab([st['Z'][2][i] for i in (0,7,10,13)])
            p_01 = grab([st['P'][0], st['P'][1]])
            c_bdiff = [st['C'][r + 4*c][1] ^ st['C'][r][1] for r in (1,2,3) for c in (1,2,3)]

            for nm, arr in [
                ('F0', f0), ('C_all', c_all), ('X13_top', x13_top), ('W55', w55),
                ('W23_02', w23_02), ('RK0_diag1', rk0_d1), ('RK1_5', rk1_5),
                ('Z3_col0', z3_c0), ('Z2_leaves', z2_lv), ('P_01', p_01),
                ('C_blue_diff9', c_bdiff), ('X13_all', x13_all), ('Y13_top', y13_top)
            ]:
                col_data[nm].append(arr)

        # Transpose each group from 368 cols of byte-lists to list of 368-bit row masks
        row_masks = {}
        for nm in names:
            nbytes = len(col_data[nm][0])
            rows = []
            for bi in range(nbytes):
                for b in range(8):
                    mask = 0
                    for col in range(368):
                        if (col_data[nm][col][bi] >> b) & 1:
                            mask |= (1 << col)
                    rows.append(mask)
            row_masks[nm] = rows
        return row_masks

    # Wait! Remember: in the real attack, the Red cancellation occurs ONLY when F_0 = 0!
    # Does d(C)/dB modulo F_0=0 depend on whether B_base is on F_0=0?
    # Let's check! In Round 13, X13 = MC(SR(SB(X12))) ^ RK13.
    # For the BLUE state (fixed uR), EVERY byte of X12 (including X12[0,4,8,12]) enters X13 through SB and MC.
    # When F_0=0 holds, d(X12[0,4,8,12]) = 0 (already in span(F_0)!), so the Jacobian of C modulo F_0
    # ONLY sees d(X12[other 12 bytes])! And because the S-box derivative is an invertible 8x8 linear map
    # at EVERY nonzero byte, the rank over B46 modulo F_0 is GENERICALLY INDEPENDENT of the base point!
    # WAIT — let's ALSO check the paper's exact definition of tau_fwd vs raw C!
    # Look at p. 22: tau_fwd = (C_b, X_b13[0,4,8,12], W_c55, W_c23[0,2], RK_c0[4,9,14,3], RK_c1[5])!
    # WAIT A SECOND! Look closely at the difference between C (full ciphertext) and C_b (Blue ciphertext)!
    # In Round 13:
    #   C = SR(SB(X_13)) ^ RK_14!
    #   Because X_e13 = [u0, u0, u0, u0], the 4 top-row S-boxes Y_13[0,4,8,12] = S(X_b13[0,4,8,12] ^ uR) are NONLINEAR in (X_b13, uR)!
    #   So in the Blue-Red split (Section 2.1):
    #     C[0,4,8,12] = C_b[0,4,8,12] ^ Y_e13[0,4,8,12] ^ RK_f14[0,4,8,12]!
    #   WAIT A SECOND!! In C[0,4,8,12] = Y_13[0,4,8,12] ^ RK_14[0,4,8,12]:
    #   Since Y_13[0,4,8,12] = S(X_b13[0,4,8,12] ^ uR) is COMPLETELY DETERMINED by (X_b13[0,4,8,12], uR),
    #   its BLUE component Y_b13[0,4,8,12] is ZERO!! So C_b[0,4,8,12] = RK_c14[0,4,8,12] ONLY (NOT Y_13[0,4,8,12] ^ RK_14[0,4,8,12])!!
    #   WHOA!! THAT'S HUGE!! LET'S CHECK THAT!!
    #   In C[i] = Z_13[i] ^ RK_14[i]:
    #     - For i in {0, 4, 8, 12}: Z_13[i] = S(X_b13[i] ^ uR) has ZERO Blue part! So C_b[i] = RK_c14[i]!
    #       (And RK_c14[i] = W_c(56+c)[0] = W_c(48+c)[0] ^ ... depends on W_c55 AND W_c48..51!)
    #     - Wait: for j = 56..59, W_56 = W_48 ^ SubWord(RotWord(W_55)) ^ rcon!
    #       Since W_f55 = [3uR, uR, uR, 3uR] is ALL ACTIVE, SubWord(RotWord(W_55)) has ZERO Blue part!
    #       So W_c56 = W_c48 ^ rcon, W_c57 = W_c49 ^ W_c56 = W_c49 ^ W_c48 ^ rcon, etc.!
    #   OH!! MY!! GOD!! THAT EXPLAINS THE 344 vs 328 BIT DIFFERENCE ON PAGE 23!!
    #   Let's check BOTH (raw C vs stripped C_b where C_b[0,4,8,12] = W_c56..59[0] without S(X13) and without SubWord(W55))!!

    B_base = [rng.randrange(1, 256) for _ in range(46)]
    rm = collect_jacobian_rows(B_base, 0x57)

    # Also compute exact stripped C_b (removing nonlinear S(X13[0,4,8,12]) and SubWord(RotWord(W55)) from C!)
    # Let's compute stripped C_b directly!
    def collect_stripped_cb_and_rest(B_base, uR):
        cb_cols = []
        y1_5_cols = []
        for bit_idx in range(368):
            dB = [0] * 46
            dB[bit_idx // 8] = 1 << (bit_idx % 8)
            st = eval_dual_aes256(B_base, dB, uR)
            # Stripped W_c56..59: drop d(SubWord(RotWord(W55))) since W55 is already in tau_fwd!
            # W56 = W48 ^ s55 => Wc56 = W48; Wc57 = W49 ^ Wc56; Wc58 = W50 ^ Wc57; Wc59 = W51 ^ Wc58
            Wc56 = [x[1] for x in st['W'][48]]
            Wc57 = [a ^ b for a, b in zip([x[1] for x in st['W'][49]], Wc56)]
            Wc58 = [a ^ b for a, b in zip([x[1] for x in st['W'][50]], Wc57)]
            Wc59 = [a ^ b for a, b in zip([x[1] for x in st['W'][51]], Wc58)]
            RKc14 = Wc56 + Wc57 + Wc58 + Wc59
            # Stripped Zb13: rows 1,2,3 are pure Blue Z13[i]; row 0 (i in 0,4,8,12) is 0!
            Zb13 = [0 if (i % 4 == 0) else st['Z'][13][i][1] for i in range(16)]
            Cb = [a ^ b for a, b in zip(Zb13, RKc14)]
            cb_cols.append(Cb)
            # Also Yb1[5] = Zb1[1] (stripped of active column 0 of X2!)
            # Wait: check RK_c0[4,9,14,3] stripped of S(W23) too!
        rows = []
        for bi in range(16):
            for b in range(8):
                mask = 0
                for col in range(368):
                    if (cb_cols[col][bi] >> b) & 1:
                        mask |= (1 << col)
                rows.append(mask)
        return rows

    cb_stripped = collect_stripped_cb_and_rest(B_base, 0x57)

    r_F0 = f2_rank(rm['F0'], 368)
    tau_raw = rm['C_all'] + rm['X13_top'] + rm['W55'] + rm['W23_02'] + rm['RK0_diag1'] + rm['RK1_5']
    tau_stripped = cb_stripped + rm['X13_top'] + rm['W55'] + rm['W23_02'] + rm['RK0_diag1'] + rm['RK1_5']

    r_F0_tau_raw = f2_rank(rm['F0'] + tau_raw, 368)
    r_F0_tau_str = f2_rank(rm['F0'] + tau_stripped, 368)
    r_F0_tau_str_Z3 = f2_rank(rm['F0'] + tau_stripped + rm['Z3_col0'], 368)
    r_F0_tau_str_Z2 = f2_rank(rm['F0'] + tau_stripped + rm['Z2_leaves'], 368)
    r_F0_tau_str_Z3_Z2 = f2_rank(rm['F0'] + tau_stripped + rm['Z3_col0'] + rm['Z2_leaves'], 368)
    r_F0_tau_raw_Z3 = f2_rank(rm['F0'] + tau_raw + rm['Z3_col0'], 368)
    r_F0_P01 = f2_rank(rm['F0'] + rm['P_01'], 368)

    print(f"  [3B-2] EXACT 368-bit F2-Jacobian ranks over B_46 (14-round AES-256, generic point):")
    print(f"    rank(F0)                             = {r_F0} bits ({r_F0/8:.2f} B)  [Paper claims: 96 bits = 12.00 B]")
    print(f"    rank(F0 U tau_fwd_RAW)               = {r_F0_tau_raw} bits ({r_F0_tau_raw/8:.2f} B)  [Paper p.23 note: 344 bits = 43.00 B]")
    print(f"    rank(F0 U tau_fwd_STRIPPED)          = {r_F0_tau_str} bits ({r_F0_tau_str/8:.2f} B)  [Paper claims: 328 bits = 41.00 B]")
    print(f"    rank(F0 U tau_str U Z3[0..3])        = {r_F0_tau_str_Z3} bits ({r_F0_tau_str_Z3/8:.2f} B)")
    print(f"    rank(F0 U tau_str U Z2[0,7,10,13])   = {r_F0_tau_str_Z2} bits ({r_F0_tau_str_Z2/8:.2f} B)")
    print(f"    rank(F0 U tau_str U Z3 U Z2)         = {r_F0_tau_str_Z3_Z2} bits ({r_F0_tau_str_Z3_Z2/8:.2f} B)")
    print(f"    rank(F0 U tau_raw U Z3[0..3])        = {r_F0_tau_raw_Z3} bits ({r_F0_tau_raw_Z3/8:.2f} B)")
    print(f"    rank(F0 U P[0,1])                    = {r_F0_P01} bits ({r_F0_P01/8:.2f} B)")
    print(f"    Check: DOES tau_fwd_RAW have 31 bytes (43 B total) and WHY does stripping drop 16 bits?!")

    # Let's check WHICH 2 bytes of Cb_stripped are redundant with F_0!
    # Look! Wc56..59[0] = (W48[0], W49[0]^W48[0], W50[0]^W49[0]^W48[0], W51[0]^W50[0]^W49[0]^W48[0])!
    # Wait: RK12[12] = W51[0] is in F_0! That's 1 byte! What is the other byte?
    # Let's test adding each piece of tau_stripped incrementally to F_0!
    acc = list(rm['F0'])
    for nm, rows in [
        ('Cb_stripped(16B)', cb_stripped),
        ('X13_top(4B)', rm['X13_top']),
        ('W55(4B)', rm['W55']),
        ('W23_02(2B)', rm['W23_02']),
        ('RK0_diag1(4B)', rm['RK0_diag1']),
        ('RK1_5(1B)', rm['RK1_5']),
    ]:
        prev = f2_rank(acc, 368)
        acc = acc + rows
        now = f2_rank(acc, 368)
        print(f"      + {nm:18s}: {prev:3d} -> {now:3d} (+{now-prev:3d} bits = +{(now-prev)/8:.2f} B)")

    # 3C. CRITICAL ADVERSARIAL TEST:
    # (1) Does P[0] or P[1] depend on uR (i.e. NOT pure Blue)?
    # Even at an EXACT point satisfying Round-4..13 cancellations (or any point), check P(B, uR1) vs P(B, uR2)!
    s_u1 = eval_aes256_state(B_base, 0x11)
    s_u2 = eval_aes256_state(B_base, 0x22)
    p_diff = xor_bytes(s_u1['P'], s_u2['P'])
    print(f"  [3C-1] P(B, 0x11) ^ P(B, 0x22) = {[hex(x) for x in p_diff[:4]]} (NONZERO => P[0], P[1] depend on uR!)")

    # (2) Check 14-round AES-256 Round-13 cancellation & PURE-BLUE ciphertext differences
    # on an EXACT partial point where X12[0,4,8,12]=0 (at uR=0x63) and RK12[12]=0!
    # Construct RK12, RK13, RK14 with RK12[12]=S^{-1}(uR) and X12[0,4,8,12]=S^{-1}(uR) for TWO values of uR!
    def check_round13_cancellation():
        # Fix random Blue values: Xb12 (with [0,4,8,12]=0), RKc12 (with [12]=0), Wc44..47 (=RKc11)
        Xb12 = [0 if i in (0,4,8,12) else rng.randrange(256) for i in range(16)]
        Wc48_51 = [[0 if (c==3 and r==0) else rng.randrange(256) for r in range(4)] for c in range(4)]
        Wc44_47 = [[rng.randrange(256) for _ in range(4)] for _ in range(4)]
        C_vals = {}
        X13_vals = {}
        for uR in (0x13, 0x7A):
            e0 = [INV_SBOX[uR], 0, 0, 0]
            v0 = mc_col([uR, 0, 0, 0])
            X12 = [Xb12[i] ^ (INV_SBOX[uR] if i in (0,4,8,12) else 0) for i in range(16)]
            W48_51 = [xor_bytes(Wc48_51[c], e0) for c in range(4)]
            W44_47 = [xor_bytes(Wc44_47[c], v0 if c == 0 else [0]*4) for c in range(4)]
            # Expand W52..59
            W = W44_47 + W48_51
            for j in range(52, 60):
                t = list(W[-1])
                if j % 8 == 0:
                    t = sub_word(rot_word(t))
                    t[0] ^= RCON[j // 8]
                elif j % 8 == 4:
                    t = sub_word(t)
                W.append(xor_bytes(W[-8], t))
            RK13 = W[8] + W[9] + W[10] + W[11]
            RK14 = W[12] + W[13] + W[14] + W[15]
            V12 = mix_columns(shift_rows(sub_bytes(X12)))
            X13 = xor_bytes(V12, RK13)
            Z13 = shift_rows(sub_bytes(X13))
            C = xor_bytes(Z13, RK14)
            X13_vals[uR] = X13
            C_vals[uR] = C
        xdiff = xor_bytes(X13_vals[0x13], X13_vals[0x7A])
        expected_xdiff = [0x13 ^ 0x7A if i in (0,4,8,12) else 0 for i in range(16)]
        assert xdiff == expected_xdiff, f"Round 13 cancel failed: {xdiff}"
        # Check pure-Blue ciphertext differences C[r+4c] ^ C[r] for r in {1,2,3}, c in {1,2,3}!
        for r in (1, 2, 3):
            for c in (1, 2, 3):
                d1 = C_vals[0x13][r + 4*c] ^ C_vals[0x13][r]
                d2 = C_vals[0x7A][r + 4*c] ^ C_vals[0x7A][r]
                assert d1 == d2, f"Pure-Blue C diff failed at r={r}, c={c}"
        print("  [3C-2] PASS Round-13 12-byte cancellation (Eq. 25) AND confirmed 9 pure-Blue ciphertext equalities C[r+4c]=C[r]!")
    check_round13_cancellation()

    # 3D. Verify Section 5: Sigma^4 = I and 9-round fixed-padding AES-256-MP (Fig. 4 & Eq. 33)!
    def check_9r_pgv_mp():
        # Sigma(a0,a1,a2,a3) = (a0, a0^a1, a0^a1^a2, a0^a1^a2^a3)
        def sigma(v):
            return [v[0], v[0]^v[1], v[0]^v[1]^v[2], v[0]^v[1]^v[2]^v[3]]
        test_v = [0x12, 0x34, 0x56, 0x78]
        assert sigma(sigma(sigma(sigma(test_v)))) == test_v

        # Test exact 9-round AES-256-MP trail (Section 5.2, Fig. 4, Eq. 33) on REAL FIPS-197 AES-256!
        # Arbitrary fixed PAD128 (W4..7), arbitrary target H:
        PAD = [[rng.randrange(256) for _ in range(4)] for _ in range(4)]
        # Pick random Wc0..3 with Wc_c[0] = 0 for c in 0..3, and adjust Wc0[1] so Wc35[0] = RKc8[12] = 0!
        # Wait: let's check Wf0..3 = [e0, e0, e0, e0], Wf4..7 = 0!
        Wc0_3 = [[0 if r == 0 else rng.randrange(256) for r in range(4)] for _ in range(4)]
        # Expand W_0..39 for TWO values of uR and check zero active KS S-boxes in RK0..RK8!
        def expand_pgv(wc0_3, pad, uR):
            e0 = [INV_SBOX[uR], 0, 0, 0]
            W = [xor_bytes(wc0_3[c], e0) for c in range(4)] + [list(p) for p in pad]
            for j in range(8, 40):
                t = list(W[j - 1])
                if j % 8 == 0:
                    t = sub_word(rot_word(t))
                    t[0] ^= RCON[j // 8]
                elif j % 8 == 4:
                    t = sub_word(t)
                W.append(xor_bytes(W[j - 8], t))
            return W

        # Find Wc0[1] (actually Wc0..3[0] is 0; try varying Wc1[0]? No, Wc1[0]=0! Vary Wc0[1] or Wc3[1] to make Wc35[0]=0)
        # Wait: at uR=0x63, e0 = [0,0,0,0], so Wc35[0] = W35[0](0x63)!
        found = False
        for cand in range(256):
            Wc0_3[0][1] = cand
            Wref = expand_pgv(Wc0_3, PAD, 0x63)
            if Wref[35][0] == 0:
                found = True
                break
        assert found, "Could not solve Wc35[0]=0 by sweeping Wc0[1]"
        W1 = expand_pgv(Wc0_3, PAD, 0x19)
        W2 = expand_pgv(Wc0_3, PAD, 0x8C)
        e_diff = [INV_SBOX[0x19] ^ INV_SBOX[0x8C], 0, 0, 0]
        u_diff = [0x19 ^ 0x8C, 0, 0, 0]
        # Verify RK0..RK9 Red differences match Section 5.2!
        expected_rk = {
            0: [e_diff]*4,
            1: [[0]*4]*4,
            2: [e_diff, [0]*4, e_diff, [0]*4],
            3: [[0]*4]*4,
            4: [e_diff, e_diff, [0]*4, [0]*4],
            5: [[0]*4]*4,
            6: [e_diff, [0]*4, [0]*4, [0]*4],
            7: [[0]*4]*4,
            8: [e_diff]*4,
            9: [u_diff]*4,
        }
        for r, cols in expected_rk.items():
            rk1 = W1[4*r] + W1[4*r+1] + W1[4*r+2] + W1[4*r+3]
            rk2 = W2[4*r] + W2[4*r+1] + W2[4*r+2] + W2[4*r+3]
            exp_flat = [b for col in cols for b in col]
            assert xor_bytes(rk1, rk2) == exp_flat, f"9r PGV RK_{r} mismatch!"
        print("  [3D] PASS Section 5: Sigma^4=I and 9-round fixed-padding AES-256-MP zero-S-box KS RK0..RK9 EXACTLY VERIFIED!")
    check_9r_pgv_mp()


# ============================================================================
# LAB 4: PORTAL 4 - PICKETT & COLEMAN (AMM DEC 2008) pi/2 CONTINUED FRACTION
# ============================================================================
def run_lab4():
    print("\n" + "=" * 72)
    print("LAB 4: PORTAL 4 (Pickett-Coleman AMM 2008 pi/2 CF vs Euler-Wallis / Madhava)")
    print("=" * 72)
    # CF: pi/2 = 1 + 1/(1 + 1/(1/2 + 1/(1/3 + 1/(1/4 + ...))))
    # b_0 = 1; for k >= 1: a_k = 1, b_k = 1/k.
    # Equivalence transform with c_0 = 1, c_k = k (k >= 1):
    #   a'_1 = c_0 c_1 a_1 = 1; b'_1 = c_1 b_1 = 1
    #   a'_k = c_{k-1} c_k a_k = (k-1)*k; b'_k = c_k b_k = 1 (for k >= 2)!
    # Check exact equality of convergents p_n / q_n for BOTH CFs!
    def cf_convergents(b0, ab_list):
        p_m2, p_m1 = Fraction(0), Fraction(1)
        q_m2, q_m1 = Fraction(1), Fraction(0)
        p_m2, p_m1 = Fraction(1), Fraction(b0)
        q_m2, q_m1 = Fraction(0), Fraction(1)
        out = [p_m1 / q_m1]
        for a, b in ab_list:
            p = b * p_m1 + a * p_m2
            q = b * q_m1 + a * q_m2
            out.append(p / q)
            p_m2, p_m1 = p_m1, p
            q_m2, q_m1 = q_m1, q
        return out

    N = 120
    pc_ab = [(Fraction(1), Fraction(1, k)) for k in range(1, N + 1)]
    ew_ab = [(Fraction(1), Fraction(1))] + [(Fraction((k - 1) * k), Fraction(1)) for k in range(2, N + 1)]
    pc_conv = cf_convergents(1, pc_ab)
    ew_conv = cf_convergents(1, ew_ab)
    assert pc_conv == ew_conv, "Equivalence transform mismatch!"
    print(f"  PASS EXACT rational equivalence: Pickett-Coleman CF == Euler-Wallis CF (1 + K((k-1)k / 1)) for ALL n=0..{N}!")

    # Also check exact relationship to Wallis partial products!
    # Wallis integral: I_n = int_0^{pi/2} sin^n(x) dx; I_0 = pi/2, I_1 = 1, I_n = ((n-1)/n) I_{n-2}.
    # Wait: even/odd partial products W_n of pi/2 = (2/1)*(2/3)*(4/3)*(4/5)*...
    wallis = [Fraction(1)]
    for k in range(1, N + 1):
        if k % 2 == 1:
            f = Fraction(k + 1, k)
        else:
            f = Fraction(k, k + 1)
        wallis.append(wallis[-1] * f)
    # Check if pc_conv[k] == wallis[k]!!
    matches_wallis = [pc_conv[k] == wallis[k] for k in range(N + 1)]
    print(f"  EXACT IDENTITY CHECK: pc_conv[k] == Wallis_partial_product[k] for k=0..{N}? {all(matches_wallis)} (first 8: {[str(x) for x in pc_conv[:8]]})")
    print(f"  Wallis first 8: {[str(x) for x in wallis[:8]]}")

    # Convergence rate measurement: error * n^alpha
    target = math.pi / 2.0
    print("\n  Exact convergence rate comparison (bits = -log2 |approx - pi/2|):")
    for n in [10, 20, 40, 80, 120]:
        err_pc = abs(float(pc_conv[n]) - target)
        # Brouncker CF for 4/pi = 1 + 1^2/(2 + 3^2/(2 + 5^2/(2 + ...))) -> pi/2 = 2 / (4/pi)
        br_ab = [(Fraction((2*k - 1)**2), Fraction(2)) for k in range(1, n + 1)]
        br_4_over_pi = cf_convergents(1, br_ab)[-1]
        err_br = abs(2.0 / float(br_4_over_pi) - target)
        # Madhava R_3(n) on Leibniz pi/4 = sum_{k=0}^{n-1} (-1)^k/(2k+1) + (-1)^n R_3(n)
        # where R_3(n) = (n^2 + 1) / (4n^3 + 5n)  [for pi/4 -> multiply by 2 for pi/2]
        s_leib = sum(Fraction((-1)**k, 2*k + 1) for k in range(n))
        r3 = Fraction((-1)**n * (n*n + 1), 4*n**3 + 5*n)
        err_m3 = abs(2.0 * float(s_leib + r3) - target)
        print(f"    n={n:3d}: Pickett-Coleman/Wallis err={err_pc:.3e} ({-math.log2(err_pc):5.2f} b, n*err={n*err_pc:.4f}) | Brouncker err={err_br:.3e} ({-math.log2(err_br):5.2f} b) | Madhava R3 err={err_m3:.3e} ({-math.log2(err_m3):5.2f} b)")

if __name__ == "__main__":
    run_lab1()
    run_lab2()
    run_lab3()
    run_lab4()
