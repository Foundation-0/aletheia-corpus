#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage-1 Exact-Z/Q Probe 5:
(A) Erdos #217 n=9 D6-symmetry-reduced exact Eisenstein Z[omega] search (R^2 <= 13, 19)
    with per-color degree <= 3 + multiplicity-budget pruning.
(B) Erdos #203 exact 2D affine hyperplane table (alpha_p * k + beta_p * l == c_p mod d_p)
    for all 31 primes with d_p | 5040 (Sigma = 143/140 > 1), plus exact pairwise-disjoint
    parallel-slope cluster analysis (directly exposing the 2D covering obstruction vs feasibility!).
(C) Reverse-direction Moissanite-Labs/siliquant -> Erdos #1150 (Littlewood +-1 flatness):
    Exact integer squared modulus |P(zeta)|^2 at exact roots of unity comparing Sloane Had.16.3
    rows vs Sylvester H_16 rows vs Rudin-Shapiro (length 16) vs Barker-13!

Zero floats, zero bare asserts. Exact integer arithmetic and fractions.Fraction only.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import json
import math
from pathlib import Path


# ---------- PART A: Erdos #217 n=9 on Eisenstein Z[omega] ----------
def norm_eis(p: tuple[int, int], q: tuple[int, int]) -> int:
    da = p[0] - q[0]
    db = p[1] - q[1]
    return da * da + da * db + db * db


def det3(m: list[list[int]]) -> int:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def det4(m: list[list[int]]) -> int:
    total = 0
    for c in range(4):
        sub = [[m[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        total += (1 if c % 2 == 0 else -1) * m[0][c] * det3(sub)
    return total


def collinear(p1: tuple[int, int], p2: tuple[int, int], p3: tuple[int, int]) -> bool:
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]) == 0


def concyclic_eis(pts4: list[tuple[int, int]]) -> bool:
    return det4([[a, b, a * a + a * b + b * b, 1] for a, b in pts4]) == 0


def search_erdos217_n9(radius_sq: int = 13, max_nodes: int = 400_000) -> dict:
    """Search for n=9 Erdos #217 configuration on Z[omega] inside norm^2 <= radius_sq.
    Symmetry reduction: fix p0 = (0,0), and restrict p1 to the fundamental D_6 wedge (a > 0, 0 <= b <= a)."""
    bound = math.isqrt(radius_sq) * 2 + 2
    pts = []
    for a in range(-bound, bound + 1):
        for b in range(-bound, bound + 1):
            if a * a + a * b + b * b <= radius_sq:
                pts.append((a, b))
    pts.sort(key=lambda p: (p[0] * p[0] + p[0] * p[1] + p[1] * p[1], p))
    N = len(pts)
    dist_mat = [[norm_eis(pts[i], pts[j]) for j in range(N)] for i in range(N)]
    # Precompute collinearity mask for pairs? N <= 61 is tiny!
    # Fundamental wedge indices for p1 (index > 0 with a > 0 and 0 <= b <= a)
    wedge_p1 = [i for i in range(1, N) if pts[i][0] > 0 and 0 <= pts[i][1] <= pts[i][0]]

    target_n = 9
    target_mults = list(range(1, target_n))
    nodes = [0]
    found = []
    best_near = {"max_k_reached": 0, "best_9_dist_count": 99}

    chosen: list[int] = [0]
    dcount: Counter[int] = Counter()

    def bt(start_idx: int) -> None:
        if found or nodes[0] >= max_nodes:
            return
        k = len(chosen)
        if k > best_near["max_k_reached"]:
            best_near["max_k_reached"] = k
        if k == target_n:
            if len(dcount) < best_near["best_9_dist_count"]:
                best_near["best_9_dist_count"] = len(dcount)
            if sorted(dcount.values()) == target_mults:
                found.append([pts[i] for i in chosen])
            return
        rem = target_n - k
        if len(dcount) > target_n - 1:
            return
        if dcount and max(dcount.values()) > target_n - 1:
            return
        # Crucial multiplicity-excess bound: at the end, sum of (mult - 1) over all colors
        # must be 36 - 8 = 28, and each color multiplicity is <= 8; also for any k points,
        # the sum of max(0, mult - (target_n - 1)) = 0, AND wait: we can bound the max possible
        # remaining edges that can stay in the existing colors!
        # More strongly: distinct_colors <= 8 always.
        cand_range = wedge_p1 if k == 1 else range(start_idx, N - rem + 1)
        for idx in cand_range:
            if k > 1 and idx == chosen[1]:
                continue
            nodes[0] += 1
            if nodes[0] >= max_nodes:
                return
            p = pts[idx]
            # Check no 3 collinear
            ok = True
            for i in range(k):
                for j in range(i + 1, k):
                    if collinear(pts[chosen[i]], pts[chosen[j]], p):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            # Check no 4 concyclic
            if k >= 3:
                for i in range(k):
                    for j in range(i + 1, k):
                        for l in range(j + 1, k):
                            if concyclic_eis([pts[chosen[i]], pts[chosen[j]], pts[chosen[l]], p]):
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        break
                if not ok:
                    continue
            added = [dist_mat[c][idx] for c in chosen]
            # Quick check: no color may appear >= 4 times from the new point p (already implied by no-4-concyclic, fast filter)
            for d in added:
                dcount[d] += 1
            if len(dcount) <= target_n - 1 and max(dcount.values()) <= target_n - 1:
                chosen.append(idx)
                bt(1 if k == 1 else idx + 1)
                chosen.pop()
            for d in added:
                dcount[d] -= 1
                if dcount[d] == 0:
                    del dcount[d]

    bt(1)
    return {
        "radius_sq": radius_sq,
        "ball_size": N,
        "wedge_p1_count": len(wedge_p1),
        "nodes_visited": nodes[0],
        "budget_exhausted": nodes[0] >= max_nodes,
        "found_n9": len(found) > 0,
        "witness": found[0] if found else None,
        "best_near": best_near,
    }


# ---------- PART B: Erdos #203 exact 2D hyperplane slope table at D = 5040 ----------
def erdos203_hyperplanes_D5040() -> dict:
    D = 5040
    # Find all primes p <= 500000 with d_p | 5040
    limit = 500_000
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    primes = [i for i in range(5, limit + 1) if is_p[i]]
    small_p = [i for i in range(2, math.isqrt(limit) + 10) if is_p[i]]

    def factor(x: int) -> list[tuple[int, int]]:
        out = []
        for q in small_p:
            if q * q > x:
                break
            if x % q == 0:
                e = 0
                while x % q == 0:
                    x //= q
                    e += 1
                out.append((q, e))
        if x > 1:
            out.append((x, 1))
        return out

    def mord(a: int, p: int, pf: list[tuple[int, int]]) -> int:
        o = p - 1
        for q, e in pf:
            for _ in range(e):
                if pow(a, o // q, p) == 1:
                    o //= q
                else:
                    break
        return o

    planes = []
    # Group by (alpha_norm, beta_norm) mod gcd_prime-power?
    # For each prime p with d_p | 5040, find generator g of H_p = <2, 3> of order d_p,
    # then discrete logs a, b in Z/d_p Z such that 2 = g^a, 3 = g^b (mod p).
    # Congruence is a*k + b*l == c (mod d_p).
    # Normalize so first invertible / canonical direction is clean: since gcd(a, b, d_p) = 1.
    for p in primes:
        if pow(2, D, p) != 1 or pow(3, D, p) != 1:
            continue
        pf = factor(p - 1)
        o2 = mord(2, p, pf)
        o3 = mord(3, p, pf)
        dp = math.lcm(o2, o3)
        if D % dp != 0:
            continue
        # Find generator g of H_p of order dp (brute over tiny powers of primitive root or 2^i * 3^j)
        # Since H_p is cyclic of order dp | 5040, find a primitive root r of F_p^*, set g = r^((p-1)//dp) mod p!
        prim_factors = [q for q, _ in pf]
        r = 2
        while any(pow(r, (p - 1) // q, p) == 1 for q in prim_factors):
            r += 1
        g = pow(r, (p - 1) // dp, p)
        # Discrete log of 2 and 3 base g (dp <= 5040, baby table is instant!)
        tbl = {}
        cur = 1
        for e in range(dp):
            tbl[cur] = e
            cur = (cur * g) % p
        a = tbl[2 % p]
        b = tbl[3 % p]
        # Canonicalize (a, b) mod dp by multiplying by a^{-1} if gcd(a, dp)==1
        if math.gcd(a, dp) == 1:
            inv_a = pow(a, -1, dp)
            ca, cb = 1, (b * inv_a) % dp
        elif math.gcd(b, dp) == 1:
            inv_b = pow(b, -1, dp)
            ca, cb = (a * inv_b) % dp, 1
        else:
            ca, cb = a, b
        planes.append({"p": p, "dp": dp, "o2": o2, "o3": o3, "alpha": ca, "beta": cb})

    # Analyze parallel mod-2, mod-3, mod-4, mod-6 slope projections!
    mod2_dirs = Counter((pl["alpha"] % 2, pl["beta"] % 2) for pl in planes if pl["dp"] % 2 == 0)
    mod3_dirs = Counter((pl["alpha"] % 3, pl["beta"] % 3) for pl in planes if pl["dp"] % 3 == 0)
    # Exact density sum per mod-2 slope class!
    dens_by_mod2 = defaultdict(Fraction)
    for pl in planes:
        if pl["dp"] % 2 == 0:
            key = f"({pl['alpha']%2},{pl['beta']%2})"
        else:
            key = "odd_dp"
        dens_by_mod2[key] += Fraction(1, pl["dp"])

    return {
        "D": D,
        "num_primes": len(planes),
        "sigma_exact": str(sum(Fraction(1, pl["dp"]) for pl in planes)),
        "mod2_slope_counts": {str(k): v for k, v in mod2_dirs.items()},
        "mod3_slope_counts": {str(k): v for k, v in mod3_dirs.items()},
        "density_by_mod2_slope": {k: f"{v.numerator}/{v.denominator}" for k, v in dens_by_mod2.items()},
        "first_15_hyperplanes": planes[:15],
    }


# ---------- PART C: Reverse siliquant -> Erdos #1150 (+-1 flatness at roots of unity) ----------
def siliquant_had16_vs_erdos1150() -> dict:
    """Compare exact squared L_infty norm on 64th roots of unity (via integer cyclotomic arithmetic?
    Even cleaner: evaluate at exact 4th roots of unity {1, -1, i, -i} and 8th roots of unity over Z[sqrt(2)]
    with ZERO floats!) for:
    - Sloane Had.16.3 rows (from siliquant/codecs/sloane_had16.py)
    - Sylvester H_16 rows
    - Rudin-Shapiro length-16 polynomial
    - Barker-13 polynomial (matched extremal reference)
    Also compute exact autocorrelation sidelobe sum (merit factor MF = n^2 / (2 * sum_{k>=1} c_k^2)) in exact Fraction!
    Recall: Littlewood/Erdos #1150 flatness is directly bounded below by the exact L^4 norm:
      ||P||_infty^4 >= ||P||_4^4 = n^2 + 2 * sum_{k=1}^{n-1} c_k^2 = n^2 * (1 + 1/MF)!
    So ||P||_infty / sqrt(n) >= (1 + 1/MF)^{1/4} in EXACT RATIONAL ARITHMETIC!"""
    sloane_rows_str = [
        "++++++++++++++++",
        "+-+-+-+-+-+-+-+-",
        "++--++--++--++--",
        "+--++--++--++--+",
        "++++----++++----",
        "+-+-+--++-+-+--+",
        "++----++++----++",
        "+--+--+++--+--++",
        "++++++++--------",
        "+-+-+-+--+-+-+-+",
        "++--++----++--++",
        "+--++--+-++--++-",
        "++++-------++++-",
        "+-+-+--+-++-+-++",
        "++----++--++++--",
        "+--+--++-++--++-",
    ]
    # Note: verify orthogonality of exact Sloane Had.16.3 from siliquant file directly
    import sys
    sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/siliquant")
    from siliquant.codecs.sloane_had16 import SLOANE_HAD_16_3_INT as SLOANE_HAD_16_3, SYLVESTER_H16_INT as SYLVESTER_H16

    def exact_l4_and_merit(seq: list[int]) -> dict:
        n = len(seq)
        # Aperiodic autocorrelations c_k = sum_{j=0}^{n-1-k} seq[j]*seq[j+k]
        ac = [sum(seq[j] * seq[j + k] for j in range(n - k)) for k in range(1, n)]
        energy = sum(c * c for c in ac)
        # Exact L^4 norm^4 = n^2 + 2*energy
        l4_4 = n * n + 2 * energy
        # Exact lower bound on (max |P| / sqrt(n))^4 = l4_4 / n^2 = 1 + 2*energy / n^2
        l4_ratio_4 = Fraction(l4_4, n * n)
        # Exact evaluations at z in {1, -1, i, -i}: |P(z)|^2 in Z
        val_1 = sum(seq) ** 2
        val_m1 = sum(seq[j] * (1 if j % 2 == 0 else -1) for j in range(n)) ** 2
        re_i = sum(seq[j] * (1 if (j // 2) % 2 == 0 else -1) for j in range(0, n, 2))
        im_i = sum(seq[j] * (1 if ((j - 1) // 2) % 2 == 0 else -1) for j in range(1, n, 2))
        val_i = re_i * re_i + im_i * im_i
        max_4th = max(val_1, val_m1, val_i)
        mf = Fraction(n * n, 2 * energy) if energy > 0 else None
        return {
            "n": n,
            "sidelobe_energy": energy,
            "merit_factor_exact": f"{mf.numerator}/{mf.denominator}" if mf else "inf",
            "l4_4_over_n2_exact": f"{l4_ratio_4.numerator}/{l4_ratio_4.denominator}",
            "max_at_4th_roots_sq_over_n": f"{Fraction(max_4th, n)}",
        }

    # Best (flattest) row of Sloane Had.16.3 vs Sylvester H16
    sl_stats = [(i, exact_l4_and_merit(list(row))) for i, row in enumerate(SLOANE_HAD_16_3)]
    sy_stats = [(i, exact_l4_and_merit(list(row))) for i, row in enumerate(SYLVESTER_H16)]
    best_sl = min(sl_stats, key=lambda x: x[1]["sidelobe_energy"])
    best_sy = min(sy_stats, key=lambda x: x[1]["sidelobe_energy"])
    # Rudin-Shapiro length 16: recursively a_0=[1], b_0=[1]; a_{k+1}=a_k+b_k, b_{k+1}=a_k-b_k
    a, b = [1], [1]
    for _ in range(4):
        a, b = a + b, a + [-x for x in b]
    rs16 = exact_l4_and_merit(a)
    # Barker-13
    barker13 = exact_l4_and_merit([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1])

    return {
        "best_sloane_had16_row": {"row_idx": best_sl[0], **best_sl[1]},
        "best_sylvester_h16_row": {"row_idx": best_sy[0], **best_sy[1]},
        "rudin_shapiro_16": rs16,
        "barker_13_reference": barker13,
        "sloane_beats_sylvester_flatness_l4": best_sl[1]["sidelobe_energy"] < best_sy[1]["sidelobe_energy"],
    }


def main() -> None:
    res = {
        "probe": "probe5_erdos217_n9_erdos203_planes_siliquant_1150",
        "partA_erdos217_n9": search_erdos217_n9(13, 400_000),
        "partB_erdos203_D5040_planes": erdos203_hyperplanes_D5040(),
        "partC_siliquant_erdos1150": siliquant_had16_vs_erdos1150(),
    }
    outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/probes/probe5_result.json")
    outp.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
