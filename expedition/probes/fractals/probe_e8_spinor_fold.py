#!/usr/bin/env python3
"""Explore & optimize continuous bar-preserving spinor-root fold F_8 -> E_8 (optimal 8D sphere packing,
Viazovska 2016: covolume 16, density pi^4/384, kissing number 240 — DOUBLE D_8's density!).

Follows up on Portal 9 (#46 from @session-cartographer) using our exact Q(sqrt(2)) rational curve
with ONE shared degree-2 denominator D(s) = 7 + (9 + 4*sqrt(2)) s^2 for all-spinor C_8 (c_ii = -1/2):
  D(s) L_8(s) = [(14 + 7*sqrt(2)) + (10 - sqrt(2)) s^2] I_8 + (8 + 2*sqrt(2)) s H_8
where H_8 = 2 C_8 + I_8 has 0 on the diagonal and +-1 off-diagonal (odd number of -1's off-diagonal per row,
so C_8 = (H_8 - I_8)/2 has even number of -1/2 entries per row -> exact E_8 spinor root!).

Goals:
  1. Search ker(phi) all-spinor matrices C_8 with c_ii = -1/2 and |det L_8(1)| = 16 for MAXIMUM
     lambda_min((L_8(1) + L_8(1)^T)/2) and MAXIMUM min_sv(L_8(s)) (ideally >= 1.0 or sharp bound!).
  2. Check exact E_8 coset bijection, exact kissing number = 240 at ALL 16 motif balls,
     strict monotonicity of det L_8(s) on [0, 1], and exact Z[sqrt(2)] degree-4 Bernstein positivity!
"""
from fractions import Fraction
import itertools
import math
import time
import numpy as np


def spinor_roots_in_ker_phi():
    """Find all E_8 spinor roots c in {+-1/2}^8 (even # of -1/2) with c_ii = -1/2
    such that row i = 2 e_i + c lies in ker(phi) for Portal 9's Z/16Z character phi!"""
    # Portal 9 character on E_8: write x = k*w + y (k in {0,1}, w=(1/2)^8, y in D_8):
    # Wait: for x = 2 e_i + c where c in {+-1/2}^8 (even minus count):
    #   x - w = 2 e_i + (c - w). Note c_j - 1/2 in {0, -1} (even number of -1's => c - w in D_8!).
    #   So k = 1, y = 2 e_i + c - w in D_8!
    #   phi(x) = 2*1 - (1/2) sum(y_j) + sum_{j=0}^7 2*j * y_j (mod 16).
    # Let's verify phi maps P_8 - e_0 bijectively onto Z/16Z first!
    def phi_e8(x2):
        """x2 = 2*x in Z^8 (either all even with sum%4==0 [D_8], or all odd with sum%4==0 [spinor])."""
        if x2[0] % 2 == 0:
            k = 0
            y = [z // 2 for z in x2]
        else:
            k = 1
            y = [(z - 1) // 2 for z in x2]
        if sum(y) % 2 != 0:
            raise ValueError(f"not in E_8: x2={x2}")
        val = 2 * k - (sum(y) // 2) + sum(2 * j * y[j] for j in range(8))
        return val % 16

    # Check P_8 - e_0 (in doubled coords: 2*(p - e_0))
    P8 = [tuple((s if j == i else 0) for j in range(8)) for i in range(8) for s in (1, -1)]
    vals = [phi_e8([2 * (p[j] - (1 if j == 0 else 0)) for j in range(8)]) for p in P8]
    if sorted(vals) != list(range(16)):
        raise ValueError(f"phi not bijection on P_8 - e_0: {vals}")
    print("Verified: Portal 9 character phi maps P_8 - e_0 bijectively onto Z/16Z!")

    # For each row i=0..7, find ALL E_8 spinor roots c (doubled: c2 in {+-1}^8, even # of -1's)
    # with c2[i] == -1 (uniform diagonal c_ii = -1/2!) AND phi(2 e_i + c) == 0 (mod 16)!
    # Also check c2[i] == +1 just to compare!
    rows_neg = [[] for _ in range(8)]
    rows_pos = [[] for _ in range(8)]
    for signs in itertools.product((-1, 1), repeat=8):
        if signs.count(-1) % 2 != 0:
            continue
        for i in range(8):
            x2 = [(4 if j == i else 0) + signs[j] for j in range(8)]
            if phi_e8(x2) == 0:
                if signs[i] == -1:
                    rows_neg[i].append(signs)
                else:
                    rows_pos[i].append(signs)
    print("Spinor choices in ker(phi) with c_ii = -1/2 per row:", [len(r) for r in rows_neg])
    print("Spinor choices in ker(phi) with c_ii = +1/2 per row:", [len(r) for r in rows_pos])
    return rows_neg, rows_pos


def search_best_E8_uniform_diag(rows_neg):
    """Search ALL combinations (or huge sample) of rows_neg (c_ii = -1/2) for |det L_8(1)| = 16
    with MAXIMUM min_eig((L_8(1)+L_8(1)^T)/2) and MAXIMUM min_sv(L_8(s))!"""
    total = 1
    for r in rows_neg:
        total *= len(r)
    print(f"Total uniform-diagonal (c_ii = -1/2) ker(phi) space: {total}")
    # Wait: if total <= 500,000, we can search EXHAUSTIVELY!!
    best_by_sym = []
    best_by_sv = []
    hits = 0
    t0 = time.time()

    if total <= 600000:
        iterator = itertools.product(*rows_neg)
        mode = "EXHAUSTIVE"
    else:
        rng = np.random.default_rng(202608)
        def gen():
            for _ in range(150000):
                yield tuple(rows_neg[i][int(rng.integers(len(rows_neg[i])))] for i in range(8))
        iterator = gen()
        mode = "RANDOM_150K"

    for tup in iterator:
        # L2 = 2*L_8(1) = 4*I + C2 -> det(L2) = 2^8 * det(L) = 256 * 16 = 4096!
        C2 = np.array(tup, dtype=float)
        L = 2.0 * np.eye(8) + 0.5 * C2
        d = abs(np.linalg.det(L))
        if abs(d - 16.0) > 0.1:
            continue
        hits += 1
        me_S = float(np.linalg.eigvalsh(0.5 * (L + L.T))[0])
        if len(best_by_sym) < 10 or me_S > best_by_sym[-1][0]:
            best_by_sym.append((me_S, tup))
            best_by_sym.sort(key=lambda x: x[0], reverse=True)
            best_by_sym = best_by_sym[:10]
    print(f"{mode} search finished in {time.time()-t0:.2f}s: exact |det|=16 E_8 hits = {hits}")
    for rank_i, (me_S, tup) in enumerate(best_by_sym[:5]):
        C2 = np.array(tup, dtype=float)
        H8 = C2 + np.eye(8)  # 0 on diag, +-1 off-diag
        # Check curve min_sv, monotonicity, and overlap over s in [0, 1]!
        ss = np.linspace(0.0, 1.0, 51)
        dets = []
        min_sv = 1e9
        min_sym_curve = 1e9
        for s in ss:
            D = 7.0 + (9.0 + 4.0 * math.sqrt(2.0)) * s * s
            d_s = ((14.0 + 7.0 * math.sqrt(2.0)) + (10.0 - math.sqrt(2.0)) * s * s) / D
            b_s = (8.0 + 2.0 * math.sqrt(2.0)) * s / D
            Ls = d_s * np.eye(8) + b_s * H8
            dets.append(abs(np.linalg.det(Ls)))
            sv = float(np.linalg.svd(Ls, compute_uv=False)[-1])
            ms = float(np.linalg.eigvalsh(0.5 * (Ls + Ls.T))[0])
            if sv < min_sv: min_sv = sv
            if ms < min_sym_curve: min_sym_curve = ms
        mono = all(dets[k + 1] < dets[k] for k in range(len(dets) - 1))
        # Check algebraic structure: H8^2, nilpotency, eigenvalues of L_8(1)!
        L1 = 2.0 * np.eye(8) + 0.5 * C2
        eigs = np.linalg.eigvals(L1)
        eig_mags = sorted(round(float(abs(z)), 4) for z in eigs)
        print(f"  #{rank_i+1}: min_eig_sym(1)={me_S:.6f}, min_eig_sym_curve={min_sym_curve:.6f}, min_sv_curve={min_sv:.6f}, mono={mono}, det(0)->det(1)={dets[0]:.1f}->{dets[-1]:.1f}")
        print(f"       |eigs(L1)|={eig_mags}")
        if rank_i == 0:
            print("       C2 = 2*C_8 (rows):\n", C2.astype(int))
            return C2.astype(int).tolist()
    return None


if __name__ == "__main__":
    rows_neg, rows_pos = spinor_roots_in_ker_phi()
    best_C2 = search_best_E8_uniform_diag(rows_neg)
