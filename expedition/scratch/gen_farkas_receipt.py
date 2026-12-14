#!/usr/bin/env python3
"""Generate exact zero-float Farkas B&B subtree certificates + 1,000-LP matched null receipt."""
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path


def verify_farkas_nonneg(A: list[list[Fraction]], b: list[Fraction], y: list[Fraction]) -> bool:
    m = len(A)
    if m == 0 or len(b) != m or len(y) != m:
        return False
    n = len(A[0])
    if any(yi < 0 for yi in y):
        return False
    for j in range(n):
        if sum(y[i] * A[i][j] for i in range(m)) < 0:
            return False
    return sum(y[i] * b[i] for i in range(m)) < 0


def exact_simplex_farkas(A: list[list[Fraction]], b: list[Fraction]) -> tuple[str, list[Fraction]]:
    m = len(A)
    n = len(A[0])
    if all(bi >= 0 for bi in b):
        return "FEASIBLE", [Fraction(0)] * n
    art_rows = [i for i in range(m) if b[i] < 0]
    k = len(art_rows)
    total_vars = n + m + k
    T: list[list[Fraction]] = []
    basis: list[int] = []
    art_idx = 0
    for i in range(m):
        row = [Fraction(0)] * (total_vars + 1)
        if b[i] >= 0:
            for j in range(n):
                row[j] = A[i][j]
            row[n + i] = Fraction(1)
            row[-1] = b[i]
            basis.append(n + i)
        else:
            for j in range(n):
                row[j] = -A[i][j]
            row[n + i] = Fraction(-1)
            row[n + m + art_idx] = Fraction(1)
            row[-1] = -b[i]
            basis.append(n + m + art_idx)
            art_idx += 1
        T.append(row)

    obj = [Fraction(0)] * (total_vars + 1)
    for idx in range(k):
        obj[n + m + idx] = Fraction(1)
    for i in range(m):
        if basis[i] >= n + m:
            for j in range(total_vars + 1):
                obj[j] -= T[i][j]

    for _ in range(5000):
        enter = -1
        for j in range(total_vars):
            if obj[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            a_ie = T[i][enter]
            if a_ie > 0:
                ratio = T[i][-1] / a_ie
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            break
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                T[i] = [T[i][j] - fac * T[leave][j] for j in range(total_vars + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[j] - fac * T[leave][j] for j in range(total_vars + 1)]
        basis[leave] = enter

    if obj[-1] < 0:
        y = obj[n : n + m]
        if not verify_farkas_nonneg(A, b, y):
            raise RuntimeError("Internal exact Farkas self-check failed")
        return "INFEASIBLE", y

    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return "FEASIBLE", x


def clear_denoms_y(y: list[Fraction]) -> list[int]:
    lcm = 1
    for yi in y:
        lcm = math.lcm(lcm, yi.denominator)
    y_int = [int(yi * lcm) for yi in y]
    g = 0
    for v in y_int:
        g = math.gcd(g, abs(v))
    if g > 1:
        y_int = [v // g for v in y_int]
    return y_int


def run_1000_feasible_null() -> dict:
    state = 0x123456789ABCDEF0
    def next_u32() -> int:
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    false_prunes = 0
    forged_accepted = 0
    h = hashlib.sha256()
    for _ in range(1000):
        n = 3 + (next_u32() % 4)
        m = 4 + (next_u32() % 5)
        x_star = [Fraction(next_u32() % 9, 1 + (next_u32() % 4)) for _ in range(n)]
        A = [[Fraction(int(next_u32() % 11) - 5, 1 + (next_u32() % 3)) for _ in range(n)] for _ in range(m)]
        b = []
        for i in range(m):
            ax = sum(A[i][j] * x_star[j] for j in range(n))
            slack = Fraction(0) if (i % 2 == 0) else Fraction(next_u32() % 5, 1 + (next_u32() % 3))
            b.append(ax + slack)
        status, vec = exact_simplex_farkas(A, b)
        if status == "INFEASIBLE":
            false_prunes += 1
        # Verify primal witness directly
        if any(v < 0 for v in vec):
            raise RuntimeError("Negative primal witness")
        for i in range(m):
            if sum(A[i][j] * vec[j] for j in range(n)) > b[i]:
                raise RuntimeError("Primal witness violated A x <= b")
        forged_y = [Fraction(next_u32() % 5, 1) for _ in range(m)]
        if verify_farkas_nonneg(A, b, forged_y):
            forged_accepted += 1
        h.update(",".join(f"{v.numerator}/{v.denominator}" for v in vec).encode("ascii"))
    return {
        "seed_hex": "123456789abcdef0",
        "num_feasible_lps": 1000,
        "false_prunes": false_prunes,
        "forged_duals_tested": 1000,
        "forged_duals_accepted": forged_accepted,
        "primal_witnesses_sha256": h.hexdigest(),
    }


def main() -> None:
    null_res = run_1000_feasible_null()

    state = 0xCAFEBABE13370001
    def nxt() -> int:
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    instances = []
    # 8 multi-depth root-LP-feasible / 0-1-infeasible instances + 4 root-LP-infeasible instances
    for k in range(12):
        n = 11 + (k % 3)
        w1 = [3 + (nxt() % 7) for _ in range(n)]
        w2 = [3 + (nxt() % 7) for _ in range(n)]
        C1 = sum(w1) // 2
        C2 = sum(w2) // 2
        if k < 8:
            # Multi-depth: root LP IS strictly feasible, 0/1 ILP is provably infeasible!
            w1[0] = w1[1] = w1[2] = (C1 // 2) + 1
            w2[0] = w2[1] = w2[2] = 0
            w1[3] = w1[4] = 0
            w2[3] = w2[4] = C2 // 2
            v = [w1[j] + w2[j] + (4 if j < 3 else 0) for j in range(n)]
            Target = C1 + C2 + 5
            kind = "root_lp_feasible_01_infeasible"
        else:
            # Root-LP-infeasible (single-row bounds still look feasible!)
            v = [w1[j] + w2[j] for j in range(n)]
            Target = C1 + C2 + 2
            kind = "root_lp_infeasible"
        instances.append((k, kind, n, w1, w2, v, C1, C2, Target))

    inst_summaries = []
    certs = []
    total_base = 0
    total_farkas = 0

    for inst_id, kind, n, w1, w2, v, C1, C2, Target in instances:
        base_nodes = 0
        def dfs_base(i: int, s1: int, s2: int, sv: int, rem_v: int) -> bool:
            nonlocal base_nodes
            base_nodes += 1
            if s1 > C1 or s2 > C2 or sv + rem_v < Target:
                return False
            if i == n:
                return s1 <= C1 and s2 <= C2 and sv >= Target
            if dfs_base(i + 1, s1 + w1[i], s2 + w2[i], sv + v[i], rem_v - v[i]):
                return True
            return dfs_base(i + 1, s1, s2, sv, rem_v - v[i])
        res_base = dfs_base(0, 0, 0, 0, sum(v))

        farkas_nodes = 0
        root_lp_status = None
        inst_certs = 0
        max_prune_depth = -1

        def dfs_farkas(i: int, s1: int, s2: int, sv: int) -> bool:
            nonlocal farkas_nodes, root_lp_status, inst_certs, max_prune_depth
            farkas_nodes += 1
            if s1 > C1 or s2 > C2:
                return False
            if i == n:
                return s1 <= C1 and s2 <= C2 and sv >= Target
            rem = n - i
            A_int = [
                [w1[j] for j in range(i, n)],
                [w2[j] for j in range(i, n)],
                [-v[j] for j in range(i, n)],
            ]
            b_int = [C1 - s1, C2 - s2, -(Target - sv)]
            for r in range(rem):
                row = [0] * rem
                row[r] = 1
                A_int.append(row)
                b_int.append(1)
            A_q = [[Fraction(x) for x in row] for row in A_int]
            b_q = [Fraction(x) for x in b_int]
            st, vec = exact_simplex_farkas(A_q, b_q)
            if i == 0:
                root_lp_status = st
            if st == "INFEASIBLE":
                y_int = clear_denoms_y(vec)
                # Double-check strictly in integer arithmetic
                if any(yi < 0 for yi in y_int):
                    raise RuntimeError("y_int < 0")
                for col in range(rem):
                    if sum(y_int[r] * A_int[r][col] for r in range(len(A_int))) < 0:
                        raise RuntimeError("y^T A < 0")
                yb = sum(y_int[r] * b_int[r] for r in range(len(b_int)))
                if yb >= 0:
                    raise RuntimeError("y^T b >= 0")
                certs.append({
                    "cert_id": len(certs),
                    "instance_id": inst_id,
                    "depth": i,
                    "n_vars": rem,
                    "m_rows": len(A_int),
                    "A": A_int,
                    "b": b_int,
                    "y": y_int,
                    "y_dot_b": yb,
                })
                inst_certs += 1
                if i > max_prune_depth:
                    max_prune_depth = i
                return False
            if dfs_farkas(i + 1, s1 + w1[i], s2 + w2[i], sv + v[i]):
                return True
            return dfs_farkas(i + 1, s1, s2, sv)

        res_farkas = dfs_farkas(0, 0, 0, 0)
        if res_base or res_farkas:
            raise RuntimeError(f"Instance {inst_id} unexpectedly feasible: base={res_base}, farkas={res_farkas}")
        total_base += base_nodes
        total_farkas += farkas_nodes
        inst_summaries.append({
            "instance_id": inst_id,
            "kind": kind,
            "n_vars": n,
            "root_lp_status": root_lp_status,
            "unpruned_bnb_nodes": base_nodes,
            "farkas_bnb_nodes": farkas_nodes,
            "certs_emitted": inst_certs,
            "max_prune_depth": max_prune_depth,
        })

    out = {
        "schema": "frontier-farkas-bnb-v1",
        "matched_null": null_res,
        "summary": {
            "num_instances": len(instances),
            "root_lp_feasible_instances": sum(1 for s in inst_summaries if s["root_lp_status"] == "FEASIBLE"),
            "root_lp_infeasible_instances": sum(1 for s in inst_summaries if s["root_lp_status"] == "INFEASIBLE"),
            "total_unpruned_bnb_nodes": total_base,
            "total_farkas_bnb_nodes": total_farkas,
            "node_reduction_num": total_base,
            "node_reduction_den": total_farkas,
            "total_certificates": len(certs),
            "max_prune_depth": max(c["depth"] for c in certs),
        },
        "instances": inst_summaries,
        "certificates": certs,
    }
    dst = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3/theorems/frontier-math-certificates/certificates/farkas_bnb_receipt.json")
    dst.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {dst}: null_false_prunes={null_res['false_prunes']}, root_lp_feas={out['summary']['root_lp_feasible_instances']}, base={total_base}, farkas={total_farkas}, ratio={total_base/total_farkas:.1f}x, certs={len(certs)}, max_depth={out['summary']['max_prune_depth']}")


if __name__ == "__main__":
    main()
