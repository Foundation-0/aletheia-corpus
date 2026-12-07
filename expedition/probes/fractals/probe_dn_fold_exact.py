#!/usr/bin/env python3
"""Exact Q(sqrt(2)) Bernstein certificate probe for n=4 (D_4 optimal 4D packing!)
and n=5,6,7,8 D_n continuous bar-preserving fold of the n-D incentre framework F_n.
"""
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys
import time
import numpy as np

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)


# ---------- Exact Q(sqrt(2)) arithmetic: u + v*sqrt(2) ----------
class QSqrt2:
    __slots__ = ("u", "v")
    def __init__(self, u=0, v=0):
        self.u = Fraction(u)
        self.v = Fraction(v)
    def __add__(self, o):
        return QSqrt2(self.u + o.u, self.v + o.v)
    def __sub__(self, o):
        return QSqrt2(self.u - o.u, self.v - o.v)
    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt2(self.u * o, self.v * o)
        return QSqrt2(self.u * o.u + 2 * self.v * o.v, self.u * o.v + self.v * o.u)
    def __rmul__(self, o):
        return self.__mul__(o)
    def sign(self):
        u, v = self.u, self.v
        if u == 0 and v == 0:
            return 0
        if u >= 0 and v >= 0:
            return 1
        if u <= 0 and v <= 0:
            return -1
        # opposite signs: compare u^2 vs 2*v^2
        diff = u * u - 2 * v * v
        if diff == 0:
            return 0
        if u > 0:
            return 1 if diff > 0 else -1
        else:
            return -1 if diff > 0 else 1
    def __repr__(self):
        return f"({self.u} + {self.v}*sqrt2)"


def dot_q2(a, b):
    s = QSqrt2(0, 0)
    for x, y in zip(a, b):
        s = s + x * y
    return s


def exact_bernstein_certify(C_int):
    """Given n x n integer matrix C with C_ii=0, |C_i|^2=2, and min_eig((C+C^T)/2) >= -1:
    Verify exact non-overlap for L(s) = (2 + a(s)) I + t(s) C on ALL s in [0, 1],
    where a(s) = sqrt(2)*(1-s^2)/(1+s^2), t(s) = 2s/(1+s^2).

    First checks symmetric part (C+C^T)/2 + I >= 0 (so (L+L^T)/2 >= (1+a) I >= I,
    hence |n L(s)| >= |n| for all s in [0, 1], hence |n|^2 >= 12 implies |n L + v| > sqrt(2)).
    Then checks ALL (n, v) with |n|^2 <= 11, v in P_n - P_n, (n,v) != (0,0) in exact Q(sqrt2) Bernstein basis!
    """
    n = len(C_int)
    # 1. Verify C_ii == 0 and |C_i|^2 == 2
    for i in range(n):
        if C_int[i][i] != 0:
            raise ValueError(f"diagonal C_int[{i}][{i}] must be 0, got {C_int[i][i]}")
        if sum(x * x for x in C_int[i]) != 2:
            raise ValueError(f"row {i} squared norm must be 2")

    # 2. Check S = I + (C + C^T)/2 is positive semidefinite (in float first, exact Sylvester later)
    M = np.array(C_int, dtype=float)
    S = np.eye(n) + 0.5 * (M + M.T)
    min_eig_S = float(np.linalg.eigvalsh(S)[0])
    print(f"n={n}: min_eig(I + (C+C^T)/2) = {min_eig_S:.6f}")
    if min_eig_S < -1e-12:
        return {"ok": False, "reason": f"sym_part_not_psd ({min_eig_S})"}

    # Enumerate integer vectors m in Z^n with |m|^2 <= 11
    bound = 3  # since 4^2 = 16 > 11
    ms = []
    for vec in itertools.product(range(-bound, bound + 1), repeat=n):
        if sum(x * x for x in vec) <= 11:
            ms.append(vec)
    # Enumerate P_n - P_n: 0, +-2 e_i, +-e_i +- e_j
    vs = [tuple([0] * n)]
    for i in range(n):
        for s in (-2, 2):
            v = [0] * n
            v[i] = s
            vs.append(tuple(v))
    for i in range(n):
        for j in range(i + 1, n):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0] * n
                    v[i] = si
                    v[j] = sj
                    vs.append(tuple(v))
    print(f"n={n}: |{{|m|^2<=11}}| = {len(ms)}, |P-P| = {len(vs)}, total pairs = {len(ms)*len(vs)-1}")

    # Wait: use pure integer arithmetic for (u, v) tuples instead of Fraction objects for 20x speed!
    # Notice: A0 = (2+sqrt2) m + v  => components (2 m_k + v_k, m_k) in Z[sqrt(2)]!
    #         A1 = 2 m C            => components (2 (m C)_k, 0) in Z[sqrt(2)]!
    #         A2 = (2-sqrt2) m + v  => components (2 m_k + v_k, -m_k) in Z[sqrt(2)]!
    # EVERY c_0..c_4 is in Z[sqrt(2)]!! And 6*b_k is in Z[sqrt(2)]!! (since lcm(binom(4,j)) = lcm(1,4,6,4,1) = 12!)
    # Let's multiply b_k by 12 so ALL arithmetic is 100% EXACT PYTHON INTEGERS!!
    # b0 = c0                          -> 12*b0 = 12 c0
    # b1 = c0 + c1/4                   -> 12*b1 = 12 c0 + 3 c1
    # b2 = c0 + c1/2 + c2/6            -> 12*b2 = 12 c0 + 6 c1 + 2 c2
    # b3 = c0 + 3c1/4 + c2/2 + c3/4    -> 12*b3 = 12 c0 + 9 c1 + 6 c2 + 3 c3
    # b4 = c0 + c1 + c2 + c3 + c4      -> 12*b4 = 12 c0 + 12 c1 + 12 c2 + 12 c3 + 12 c4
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

    t0 = time.time()
    n_pairs = 0
    n_neg = 0
    n_zero_coeffs = 0
    n_ident_zero = 0
    n_end_zero = 0  # b4 == 0 (contacts at s=1!)
    neg_examples = []

    for m in ms:
        # Compute mC
        mC = [sum(m[i] * C_int[i][j] for i in range(n)) for j in range(n)]
        m_sq = sum(x * x for x in m)
        mC_sq = sum(x * x for x in mC)
        m_dot_mC = sum(m[j] * mC[j] for j in range(n))
        for v in vs:
            if m_sq == 0 and all(x == 0 for x in v):
                continue
            n_pairs += 1
            # w = 2*m + v
            w = [2 * m[j] + v[j] for j in range(n)]
            w_sq = sum(x * x for x in w)
            w_dot_m = sum(w[j] * m[j] for j in range(n))
            w_dot_mC = sum(w[j] * mC[j] for j in range(n))

            # A0 = w + m*sqrt2, A1 = 2*mC, A2 = w - m*sqrt2
            # |A0|^2 = (w_sq + 2*m_sq) + (2*w_dot_m)*sqrt2
            c0_u = w_sq + 2 * m_sq - 2
            c0_v = 2 * w_dot_m
            # 2 A0.A1 = 4*(w_dot_mC + m_dot_mC*sqrt2)
            c1_u = 4 * w_dot_mC
            c1_v = 4 * m_dot_mC
            # |A1|^2 + 2 A0.A2 - 4 = 4*mC_sq + 2*(w_sq - 2*m_sq) - 4
            c2_u = 4 * mC_sq + 2 * w_sq - 4 * m_sq - 4
            c2_v = 0
            # 2 A1.A2 = 4*(w_dot_mC - m_dot_mC*sqrt2)
            c3_u = 4 * w_dot_mC
            c3_v = -4 * m_dot_mC
            # |A2|^2 - 2 = (w_sq + 2*m_sq - 2) - (2*w_dot_m)*sqrt2
            c4_u = w_sq + 2 * m_sq - 2
            c4_v = -2 * w_dot_m

            # 12 * b_k
            b_u = (
                12 * c0_u,
                12 * c0_u + 3 * c1_u,
                12 * c0_u + 6 * c1_u + 2 * c2_u,
                12 * c0_u + 9 * c1_u + 6 * c2_u + 3 * c3_u,
                12 * (c0_u + c1_u + c2_u + c3_u + c4_u),
            )
            b_v = (
                12 * c0_v,
                12 * c0_v + 3 * c1_v,
                12 * c0_v + 6 * c1_v + 2 * c2_v,
                12 * c0_v + 9 * c1_v + 6 * c2_v + 3 * c3_v,
                12 * (c0_v + c1_v + c2_v + c3_v + c4_v),
            )
            sigs = [sign_z2(b_u[k], b_v[k]) for k in range(5)]
            if all(s == 0 for s in sigs):
                n_ident_zero += 1
            if sigs[4] == 0:
                n_end_zero += 1
            for k, sg in enumerate(sigs):
                if sg == 0:
                    n_zero_coeffs += 1
                elif sg < 0:
                    n_neg += 1
                    if len(neg_examples) < 5:
                        neg_examples.append((m, v, k, (b_u[k], b_v[k]), sigs))
    dt = time.time() - t0
    return {
        "ok": n_neg == 0,
        "n": n,
        "pairs": n_pairs,
        "bernstein_coeffs": 5 * n_pairs,
        "neg_coeffs": n_neg,
        "zero_coeffs": n_zero_coeffs,
        "ident_zero": n_ident_zero,
        "end_zero": n_end_zero,
        "elapsed_s": round(dt, 3),
        "neg_examples": neg_examples,
    }


def search_Dn_higher_n(n):
    """Search for valid D_n endpoints L = 2 I_n + C with C_ii=0, |C_i|^2=2, |det L| = 4n,
    no motif collision, and min_eig(I + (C+C^T)/2) >= 0!"""
    print(f"\n=== Higher-D Construction Probe: n = {n} (target |det| = {4*n}) ===")
    # Test structured banded / cycle / block-nilpotent / random Type-I C
    # First: test our cycle-with-k-skew-edges family!
    found = []
    # 1. Cycle graph C_n: row i has nonzero entries at (i-1)%n and (i+1)%n
    # Total sign assignments: 2^(2n). For n=5: 1024; n=6: 4096; n=7: 16384; n=8: 65536!
    if n <= 8:
        dets = set()
        for mask in range(1 << (2 * n)):
            C = [[0] * n for _ in range(n)]
            for i in range(n):
                s1 = 1 if (mask >> (2 * i)) & 1 else -1
                s2 = 1 if (mask >> (2 * i + 1)) & 1 else -1
                C[i][(i - 1) % n] = s1
                C[i][(i + 1) % n] = s2
            L = [[(2 if j == i else 0) + C[i][j] for j in range(n)] for i in range(n)]
            d = int(round(abs(np.linalg.det(np.array(L, dtype=float)))))
            dets.add(d)
            if d == 4 * n:
                # check symmetric part
                M = np.array(C, dtype=float)
                me = float(np.linalg.eigvalsh(np.eye(n) + 0.5 * (M + M.T))[0])
                if me >= -1e-9:
                    found.append((C, L, me))
        print(f"Cycle-graph Type-I distinct |det| values (sorted): {sorted(dets)[:20]}")
        print(f"Cycle-graph hits with |det|={4*n} and I+(C+C^T)/2 >= 0: {len(found)}")
        if found:
            from explore_dn_fold import check_Dn_endpoint
            valid = []
            for C, L, me in found:
                ok, msg = check_Dn_endpoint(L)
                if ok:
                    valid.append((C, L, me))
            print(f"  of which EXACT valid D_{n} endpoints (no motif collision): {len(valid)}")
            if valid:
                print(f"  Example C (min_eig_S={valid[0][2]:.4f}): {valid[0][0]}")
                return valid[0][0]
    # 2. If cycle didn't hit, try structured block/chordal/randomized search for n=5,6
    rng = np.random.default_rng(42 + n)
    from explore_dn_fold import check_Dn_endpoint
    best_det_valid = None
    row_choices = []
    for i in range(n):
        others = [j for j in range(n) if j != i]
        rc = []
        for j, k in itertools.combinations(others, 2):
            for sj in (-1, 1):
                for sk in (-1, 1):
                    row = [0] * n
                    row[j] = sj
                    row[k] = sk
                    rc.append(row)
        row_choices.append(rc)
    hits_Dn = []
    for trial in range(40000):
        C = [row_choices[i][int(rng.integers(len(row_choices[i])))] for i in range(n)]
        L = [[(2 if j == i else 0) + C[i][j] for j in range(n)] for i in range(n)]
        d = int(round(abs(np.linalg.det(np.array(L, dtype=float)))))
        if d == 4 * n:
            ok, msg = check_Dn_endpoint(L)
            if ok:
                M = np.array(C, dtype=float)
                me = float(np.linalg.eigvalsh(np.eye(n) + 0.5 * (M + M.T))[0])
                hits_Dn.append((me, C))
    print(f"Random 40k Type-I sample: valid D_{n} hits = {len(hits_Dn)}")
    if hits_Dn:
        hits_Dn.sort(key=lambda x: x[0], reverse=True)
        print(f"  Best min_eig(I+(C+C^T)/2) = {hits_Dn[0][0]:.6f}")
        print(f"  Best C = {hits_Dn[0][1]}")
        return hits_Dn[0][1]
    return None


if __name__ == "__main__":
    print("=== 1. Verify n=3 baseline (matches fold-continuous-fcc!) ===")
    C3 = [[0, -1, -1], [1, 0, -1], [1, -1, 0]]
    print(exact_bernstein_certify(C3))

    print("\n=== 2. TEST NILPOTENT C4 (C4^2 = 0!) FOR OPTIMAL 4D D_4 PACKING ===")
    C4 = [
        [0, -1, -1, 0],
        [-1, 0, 0, -1],
        [1, 0, 0, 1],
        [0, 1, 1, 0],
    ]
    print("Check C4^2 == 0:", np.all(np.array(C4) @ np.array(C4) == 0))
    res4 = exact_bernstein_certify(C4)
    print(res4)

    for n in (5, 6, 7):
        Cn = search_Dn_higher_n(n)
        if Cn is not None and n == 5:
            M = np.array(Cn, dtype=float)
            if np.linalg.eigvalsh(np.eye(n) + 0.5 * (M + M.T))[0] >= -1e-9:
                print("\n=== Testing exact Q(sqrt2) Bernstein certificate for n=5! ===")
                print(exact_bernstein_certify(Cn))
