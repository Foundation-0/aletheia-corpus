"""Fresh exact GF(p) check of three candidate witnesses.

Definitions recomputed from first principles:
- rank of a set of column vectors over GF(p) by Gaussian elimination;
- closure, closed independent sets (d_cl), circuits (minimal dependent sets);
- circuit vectors (unique kernel vector of a circuit, up to scale);
- W_{<=k} spanned by circuit vectors of circuit rank <= k;
- b_k^* = m - dim W_{<=k};  Phi_U(S;u0) = sum_{k=1}^{R-1} max(0, u0-b_k^*).
No third-party imports. Every check raises RuntimeError on failure.
"""
import json
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def rank_mod(vecs, p):
    """Rank of a list of row-tuples over GF(p), exact elimination."""
    rows = []
    for v in vecs:
        rows.append([x % p for x in v])
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(rows)):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c] % p, -1, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p != 0:
                f = rows[i][c] % p
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(ncols)]
        r += 1
        if r >= len(rows):
            break
    return r


def nullspace_of_columns(cols, p):
    """Basis (list of coefficient tuples) for {c : sum c_i cols[i] = 0} over GF(p).

    cols: list of column vectors, each a tuple of length R.
    """
    if not cols:
        return []
    n = len(cols)
    R = len(cols[0])
    # Matrix rows: R equations, n unknowns. Row i, col j = cols[j][i].
    mat = [[cols[j][i] % p for j in range(n)] for i in range(R)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, R):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c] % p, -1, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(R):
            if i != r and mat[i][c] % p != 0:
                f = mat[i][c] % p
                mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(n)]
        piv_cols.append(c)
        r += 1
        if r >= R:
            break
    free = [c for c in range(n) if c not in piv_cols]
    basis = []
    for f in free:
        vec = [0] * n
        vec[f] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = (-mat[idx][f]) % p
        basis.append(tuple(vec))
    return basis


def analyse(name, p, points, r_param):
    """points: list of column vectors (tuples) over GF(p). r_param: balanced r."""
    m = len(points)
    R = rank_mod(points, p)
    idx = list(range(m))

    def rank_of(sub):
        return rank_mod([points[i] for i in sub], p)

    def independent(sub):
        return rank_of(sub) == len(sub)

    def closure(sub):
        base = rank_of(sub)
        out = []
        for e in idx:
            if rank_of(list(sub) + [e]) == base:
                out.append(e)
        return out

    # Simple: no zero vector, no parallel pair.
    loops = [i for i in idx if rank_of([i]) == 0]
    parallels = []
    for a, b in combinations(idx, 2):
        if rank_of([a, b]) < 2:
            parallels.append([a, b])
    simple = (len(loops) == 0 and len(parallels) == 0)

    # d_cl: max size of independent closed set, exhaustive.
    dcl = 0
    for size in range(m, -1, -1):
        found = False
        for sub in combinations(idx, size):
            if independent(sub) and closure(sub) == list(sub):
                found = True
                break
        if found:
            dcl = size
            break

    # Circuits: minimal dependent sets.
    circuits = []
    for size in range(1, min(m, R + 1) + 1):
        for sub in combinations(idx, size):
            if independent(sub):
                continue
            minimal = True
            for drop in sub:
                rest = [x for x in sub if x != drop]
                if not independent(rest):
                    minimal = False
                    break
            if minimal:
                circuits.append(sub)

    # Circuit vectors and filtration dimensions.
    circ_vecs_by_rank = {}
    for C in circuits:
        cols = [points[i] for i in C]
        ns = nullspace_of_columns(cols, p)
        require(len(ns) == 1, name + ": circuit kernel must be 1-dimensional")
        local = ns[0]
        require(all(x % p != 0 for x in local),
                name + ": circuit vector must be nonzero on its whole support")
        full = [0] * m
        for pos, i in enumerate(C):
            full[i] = local[pos] % p
        crank = len(C) - 1
        circ_vecs_by_rank.setdefault(crank, []).append(tuple(full))

    bstar = []
    for k in range(0, R + 1):
        vecs = []
        for crank in sorted(circ_vecs_by_rank.keys()):
            if crank <= k:
                vecs.extend(circ_vecs_by_rank[crank])
        dimw = rank_mod(vecs, p) if vecs else 0
        bstar.append(m - dimw)

    u0 = 2 * r_param
    phi = 0
    for k in range(1, R):
        phi += max(0, u0 - bstar[k])

    # Circuit-connectivity (informational; XXV imposes no connectedness hypothesis).
    parent = list(range(m))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for C in circuits:
        for other in C[1:]:
            ra, rb = find(C[0]), find(other)
            if ra != rb:
                parent[ra] = rb
    n_components = len(set(find(i) for i in idx))

    target_dcl = r_param * (r_param - dcl)
    target_dclp1 = r_param * (r_param - (dcl + 1))
    return {
        "name": name,
        "p": p,
        "m": m,
        "R": R,
        "r": r_param,
        "u0": u0,
        "simple": simple,
        "loops": len(loops),
        "parallel_pairs": len(parallels),
        "rank_equals_r": R == r_param,
        "m_equals_3r": m == 3 * r_param,
        "d_cl": dcl,
        "circuit_count_by_size": {
            str(s): sum(1 for C in circuits if len(C) == s)
            for s in sorted(set(len(C) for C in circuits))
        },
        "bstar_k0_to_R": bstar,
        "bstar_1_to_Rminus1": bstar[1:R],
        "phi_U_at_2r": phi,
        "target_r_r_minus_dcl": target_dcl,
        "margin_s1_equals_dcl": phi - target_dcl,
        "target_r_r_minus_dclplus1": target_dclp1,
        "margin_s1_equals_dclplus1": phi - target_dclp1,
        "violates_under_s1_eq_dcl": phi < target_dcl,
        "holds_under_s1_eq_dclplus1": phi >= target_dclp1,
        "b1_equals_m": bstar[1] == m if R >= 1 else None,
        "bR_equals_R": bstar[R] == R,
        "bstar_nonincreasing": all(bstar[k] >= bstar[k + 1] for k in range(R)),
        "circuit_components": n_components,
        "points": [list(pt) for pt in points],
    }


def main():
    witnesses = []

    # U_{2,6} over F7: six distinct points of PG(1,7), slopes 0..5.
    u26 = [(1, t) for t in (0, 1, 2, 3, 4, 5)]
    witnesses.append(analyse("U26_over_F7", 7, u26, 2))

    # AG(2,3) over F3: affine plane points (1,x,y), x,y in F3, rank 3.
    ag23 = [(1, x, y) for x in (0, 1, 2) for y in (0, 1, 2)]
    witnesses.append(analyse("AG23_over_F3", 3, ag23, 3))

    # Rank-4, 12-point configuration over F3 (candidate witness points,
    # supplied as data; every property below is recomputed from scratch).
    rank4_pts = [
        (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 2, 1),
        (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0),
        (1, 1, 1, 2), (1, 1, 2, 0), (1, 1, 2, 1), (1, 2, 1, 0),
    ]
    witnesses.append(analyse("rank4_12pt_over_F3", 3, rank4_pts, 4))

    for w in witnesses:
        require(w["simple"], w["name"] + ": must be simple")
        require(w["rank_equals_r"], w["name"] + ": rank must equal r")
        require(w["m_equals_3r"], w["name"] + ": m must equal 3r")
        require(w["b1_equals_m"], w["name"] + ": b_1^* must equal m for simple S")
        require(w["bR_equals_R"], w["name"] + ": b_R^* must equal R")
        require(w["bstar_nonincreasing"], w["name"] + ": b^* must be nonincreasing")

    receipt = {
        "definitions": "b_k^*=m-dim span{circuit vectors of circuit-rank<=k}; "
                       "Phi_U(S;2r)=sum_{k=1}^{R-1} max(0,2r-b_k^*)",
        "dictionary_tested": {
            "s1_equals_dcl": "phi >= r(r-d_cl)",
            "s1_equals_dcl_plus_1": "phi >= r(r-1-d_cl)",
        },
        "witnesses": witnesses,
        "all_simple_rank_m_hypotheses_hold": all(
            w["simple"] and w["rank_equals_r"] and w["m_equals_3r"] for w in witnesses),
        "all_violate_under_s1_eq_dcl": all(
            w["violates_under_s1_eq_dcl"] for w in witnesses),
        "all_hold_under_s1_eq_dcl_plus_1": all(
            w["holds_under_s1_eq_dclplus1"] for w in witnesses),
    }
    print(json.dumps(receipt, sort_keys=True, indent=1))


if __name__ == "__main__":
    main()
