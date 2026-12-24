#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage-1 Exact-Z Probe 3: Erdos #217 (no 3 collinear, no 4 concyclic, n-1 distinct distances
with multiplicities 1, 2, ..., n-1) on the Eisenstein lattice Z[omega] (incentre-lattices#126/#128)
vs Gaussian Z[i] matched null, plus exact Cayley-Menger & circumcircle determinant certificates.

Zero floats, zero bare asserts. Exact integer arithmetic only.
On Z[omega] (a + b*omega, omega^2 - omega + 1 = 0, i.e. 60-degree basis u=(1,0), v=(1/2, sqrt(3)/2)):
- Squared norm N(a, b) = a^2 + a*b + b^2 in Z_>=0.
- 3 points p1, p2, p3 collinear iff exact 2x2 det (a2-a1)*(b3-b1) - (b2-b1)*(a3-a1) == 0.
- 4 points p1, p2, p3, p4 concyclic iff exact 4x4 lifted determinant:
    det([a_i, b_i, a_i^2 + a_i*b_i + b_i^2, 1]) == 0!
  (Because ||p_i||^2 = a_i^2 + a_i*b_i + b_i^2 is a quadratic form in the affine coordinates (a_i, b_i),
   so a circle in R^2 is an exact linear equation A*a + B*b + C*(a^2+ab+b^2) + D = 0!)
"""

from collections import Counter
import json
from pathlib import Path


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
        sign = 1 if c % 2 == 0 else -1
        total += sign * m[0][c] * det3(sub)
    return total


def norm_eisenstein(p: tuple[int, int], q: tuple[int, int]) -> int:
    da = p[0] - q[0]
    db = p[1] - q[1]
    return da * da + da * db + db * db


def norm_gaussian(p: tuple[int, int], q: tuple[int, int]) -> int:
    da = p[0] - q[0]
    db = p[1] - q[1]
    return da * da + db * db


def collinear(p1: tuple[int, int], p2: tuple[int, int], p3: tuple[int, int]) -> bool:
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0]) == 0


def concyclic(pts4: list[tuple[int, int]], is_eisenstein: bool) -> bool:
    mat = []
    for a, b in pts4:
        nrm = a * a + a * b + b * b if is_eisenstein else a * a + b * b
        mat.append([a, b, nrm, 1])
    return det4(mat) == 0


def check_erdos217(pts: list[tuple[int, int]], is_eisenstein: bool) -> dict:
    n = len(pts)
    nrm_fn = norm_eisenstein if is_eisenstein else norm_gaussian
    col_count = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if collinear(pts[i], pts[j], pts[k]):
                    col_count += 1
    conc_count = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    if concyclic([pts[i], pts[j], pts[k], pts[l]], is_eisenstein):
                        conc_count += 1
    dists = Counter()
    for i in range(n):
        for j in range(i + 1, n):
            dists[nrm_fn(pts[i], pts[j])] += 1
    mults = sorted(dists.values())
    target = list(range(1, n))
    return {
        "n": n,
        "collinear_triples": col_count,
        "concyclic_quads": conc_count,
        "distinct_distances": len(dists),
        "multiplicities": mults,
        "is_erdos217_valid": (col_count == 0 and conc_count == 0 and mults == target),
        "dist_hist": {str(k): v for k, v in sorted(dists.items())},
    }


def search_lattice(radius_sq: int, target_n: int, is_eisenstein: bool, max_nodes: int = 120_000) -> dict:
    """Exact backtracking search for Erdos #217 sets of size target_n inside a lattice ball."""
    import math
    pts = []
    bound = math.isqrt(radius_sq) * 2 + 2
    nrm_fn = norm_eisenstein if is_eisenstein else norm_gaussian
    for a in range(-bound, bound + 1):
        for b in range(-bound, bound + 1):
            if nrm_fn((a, b), (0, 0)) <= radius_sq:
                pts.append((a, b))
    pts.sort(key=lambda p: (nrm_fn(p, (0, 0)), p))
    N = len(pts)
    # Precompute pairwise distances
    dist_mat = [[nrm_fn(pts[i], pts[j]) for j in range(N)] for i in range(N)]

    found = []
    nodes = [0]

    # Fix first point at origin (0,0) = pts[0]
    chosen = [0]
    dcount: Counter[int] = Counter()

    def bt(start_idx: int) -> None:
        if len(found) >= 1 or nodes[0] >= max_nodes:
            return
        k = len(chosen)
        if k == target_n:
            if sorted(dcount.values()) == list(range(1, target_n)):
                found.append([pts[i] for i in chosen])
            return
        rem = target_n - k
        # Max distinct distances allowed at end is target_n - 1
        if len(dcount) > target_n - 1:
            return
        # Max multiplicity allowed at end is target_n - 1
        if dcount and max(dcount.values()) > target_n - 1:
            return
        # Check remaining edges count: total edges = target_n*(target_n-1)//2
        for idx in range(start_idx, N - rem + 1):
            nodes[0] += 1
            if nodes[0] >= max_nodes:
                return
            p = pts[idx]
            # Check no 3 collinear with chosen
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
            # Check no 4 concyclic with chosen
            if k >= 3:
                for i in range(k):
                    for j in range(i + 1, k):
                        for l in range(j + 1, k):
                            if concyclic([pts[chosen[i]], pts[chosen[j]], pts[chosen[l]], p], is_eisenstein):
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        break
                if not ok:
                    continue
            # Add distances
            added = [dist_mat[c][idx] for c in chosen]
            for d in added:
                dcount[d] += 1
            # Prune on distinct distances and max multiplicity and degree<=3 per color
            if len(dcount) <= target_n - 1 and max(dcount.values()) <= target_n - 1:
                chosen.append(idx)
                bt(idx + 1)
                chosen.pop()
            for d in added:
                dcount[d] -= 1
                if dcount[d] == 0:
                    del dcount[d]

    bt(1)
    return {
        "lattice": "Eisenstein_Z[omega]" if is_eisenstein else "Gaussian_Z[i]",
        "radius_sq": radius_sq,
        "ball_size": N,
        "target_n": target_n,
        "nodes_visited": nodes[0],
        "found_count": len(found),
        "witness": found[0] if found else None,
        "witness_cert": check_erdos217(found[0], is_eisenstein) if found else None,
    }


def main() -> None:
    res = {"probe": "probe3_erdos217_eisenstein_cayley_menger", "searches": []}
    # Verify n=4,5,6,7 on Eisenstein Z[omega] and compare against Gaussian Z[i] matched null
    for target_n, r_sq in [(4, 3), (5, 4), (6, 7), (7, 7), (8, 9)]:
        res["searches"].append(search_lattice(r_sq, target_n, True, max_nodes=250_000))
    # Matched null: Gaussian Z[i] for n=5, 6, 7
    for target_n, r_sq in [(5, 5), (6, 8), (7, 10)]:
        res["searches"].append(search_lattice(r_sq, target_n, False, max_nodes=150_000))

    # Also test Palasti's known n=8 configuration on Eisenstein Z[omega] if found or via larger radius search
    outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/probes/probe3_erdos217_result.json")
    outp.write_text(json.dumps(res, indent=2) + "\n")
    for s in res["searches"]:
        print(f"{s['lattice']} n={s['target_n']} R^2={s['radius_sq']} ball={s['ball_size']} nodes={s['nodes_visited']} found={s['found_count']} witness={s['witness']}")


if __name__ == "__main__":
    main()
