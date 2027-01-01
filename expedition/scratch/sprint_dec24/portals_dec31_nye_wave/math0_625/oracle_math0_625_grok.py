#!/usr/bin/env python3
"""Exact CPU oracle for Foundation-0/math0#625 (LPI-485 Phase-1).

Stdlib only. Ranks are computed over a prime field at one integer point.
A matching lower bound (explicit Maxwell / star / triangle syzygies, or the
identity rank R = dN - C(d+1, 2) - dim Dep) pins the generic value at that
tuple. A computed kernel can only exceed the generic kernel.

No claim is made about tuples that are not evaluated.
"""

from __future__ import annotations

import time

P = 1_000_003  # prime
P2 = 1_000_033  # second prime, used on the two comment witnesses


def T(x: int) -> int:
    return x * (x + 1) // 2 if x > 0 else 0


def C2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def C(n: int, k: int) -> int:
    if k < 0 or n < k:
        return 0
    num = 1
    for i in range(k):
        num = num * (n - i) // (i + 1)
    return num


def T3(x: int) -> int:
    """dim Sym^3 of an x-dimensional space = C(x+2, 3)."""
    return C(x + 2, 3) if x > 0 else 0


class SplitMix:
    def __init__(self, seed: int):
        self.state = seed & ((1 << 64) - 1)

    def word(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return z ^ (z >> 31)

    def below(self, n: int) -> int:
        return self.word() % n


def mod_rank(rows: list[list[int]], ncols: int, p: int) -> int:
    if not rows or ncols <= 0:
        return 0
    A = [r[:] for r in rows]
    rank = 0
    for col in range(ncols):
        piv = None
        for i in range(rank, len(A)):
            if A[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], p - 2, p)
        for j in range(col, ncols):
            A[rank][j] = A[rank][j] * inv % p
        for i in range(len(A)):
            if i == rank:
                continue
            f = A[i][col] % p
            if f:
                for j in range(col, ncols):
                    A[i][j] = (A[i][j] - f * A[rank][j]) % p
        rank += 1
        if rank == len(A):
            break
    return rank


def kernel_basis(rows: list[list[int]], ncols: int, p: int) -> tuple[int, list[list[int]]]:
    """RREF kernel of a row-span in F_p^{ncols}."""
    m = len(rows)
    A = [r[:] for r in rows]
    where = [-1] * ncols
    row = 0
    for col in range(ncols):
        if row >= m:
            break
        piv = None
        for i in range(row, m):
            if A[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        inv = pow(A[row][col], p - 2, p)
        for j in range(col, ncols):
            A[row][j] = A[row][j] * inv % p
        for i in range(m):
            if i == row:
                continue
            f = A[i][col] % p
            if f:
                for j in range(col, ncols):
                    A[i][j] = (A[i][j] - f * A[row][j]) % p
        where[col] = row
        row += 1
    basis = []
    for free in range(ncols):
        if where[free] != -1:
            continue
        v = [0] * ncols
        v[free] = 1
        for col in range(ncols):
            r = where[col]
            if r != -1:
                v[col] = (p - A[r][free]) % p
        basis.append(v)
    return row, basis


def sym2(x: list[int], y: list[int], p: int) -> list[int]:
    m = len(x)
    out = []
    for i in range(m):
        out.append(x[i] * y[i] % p)
        xi = x[i]
        yi = y[i]
        for j in range(i + 1, m):
            out.append((xi * y[j] + x[j] * yi) % p)
    return out


def sym3(x: list[int], y: list[int], z: list[int], p: int) -> list[int]:
    m = len(x)
    out = []
    for i in range(m):
        for j in range(i, m):
            for k in range(j, m):
                acc = 0
                seen = set()
                for a, b, c in ((i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)):
                    if (a, b, c) in seen:
                        continue
                    seen.add((a, b, c))
                    acc += x[a] * y[b] * z[c]
                out.append(acc % p)
    return out


def vec(rng: SplitMix, m: int, p: int) -> list[int]:
    return [rng.below(p) for _ in range(m)]


def w_formula(m: int, dims: list[int], tri) -> int:
    """max(0, Maxwell, star, triangle) with tri = T or T3."""
    a = sorted(dims, reverse=True)
    if not a:
        return 0
    mx = sum(tri(x) for x in a) - tri(m)
    st = sum(tri(a[0] + x - m) for x in a[1:])
    best = max(0, mx, st)
    if len(a) >= 3:
        tr = (
            tri(a[0] + a[1] - m)
            + tri(a[0] + a[2] - m)
            + tri(a[1] + a[2] - m)
            - tri(a[0] + a[1] + a[2] - 2 * m)
        )
        best = max(best, tr)
    return best


def deficiency_terms(m: int, parts: list[int]) -> tuple[int, int | None, int | None]:
    k = len(parts)
    mu = sum(C2(x) for x in parts) - T(m)
    sigma = None
    for c in range(k):
        value = -parts[c]
        for j in range(k):
            if j == c:
                continue
            extra = T(parts[c] + parts[j] - m) - parts[j]
            if extra > 0:
                value += extra
        sigma = value if sigma is None or value > sigma else sigma
    theta = None
    for a in range(k):
        for b in range(a + 1, k):
            zab = T(parts[a] + parts[b] - m)
            for c in range(b + 1, k):
                value = (
                    zab
                    + T(parts[a] + parts[c] - m)
                    + T(parts[b] + parts[c] - m)
                    - T(parts[a] + parts[b] + parts[c] - 2 * m)
                    - parts[a]
                    - parts[b]
                    - parts[c]
                )
                theta = value if theta is None or value > theta else theta
    return mu, sigma, theta


def delta(m: int, parts: list[int]) -> int:
    best = 0
    for value in deficiency_terms(m, parts):
        if value is not None and value > best:
            best = value
    return best


def edges_of(parts: list[int]) -> int:
    n = sum(parts)
    return C(n, 2) - sum(C2(x) for x in parts)


def maxwell(d: int, n: int) -> int:
    return d * n - C(d + 1, 2)


def dep_rows(parts: list[int], rows_x: list[list[int]], p: int) -> list[list[int]]:
    out = []
    cursor = 0
    for n in parts:
        block = rows_x[cursor : cursor + n]
        cursor += n
        for u in range(n):
            for v in range(u + 1, n):
                out.append(sym2(block[u], block[v], p))
    return out


def dep_dim_from_rows(parts: list[int], rows_x: list[list[int]], p: int) -> int:
    m = len(rows_x[0])
    rows = dep_rows(parts, rows_x, p)
    return len(rows) - mod_rank(rows, T(m), p)


def random_points(parts: list[int], d: int, rng: SplitMix, p: int) -> list[list[int]]:
    return [vec(rng, d, p) for _ in range(sum(parts))]


def gale_from_framework(points: list[list[int]], d: int, p: int) -> list[list[int]] | None:
    """Rows of a Gale matrix: basis of the left kernel of the affine coordinate matrix."""
    n = len(points)
    # Matrix is (d+1) x N, acting on the left on row vectors of length N.
    cols = d + 1
    mat = []
    for u in range(n):
        mat.append(points[u] + [1])
    # We need the kernel of mat^T, i.e. vectors v in F^N with mat^T v = 0,
    # equivalently v^T mat = 0. Rows of the stacked N x (d+1) matrix.
    rank, basis = kernel_basis(mat, cols, p)
    if rank != cols:
        return None
    # basis is a list of vectors in F^{d+1}? NO.
    # kernel_basis treats `mat` as rows of equations in F^{ncols}=F^{d+1}.
    # That is the column-kernel of the N x (d+1) matrix, dimension N - wait no:
    # kernel of the map F^{d+1} -> F^N. That is the RIGHT kernel, dimension
    # (d+1) - rank, not the Gale left kernel.
    # Rebuild: equations are the d+1 coordinate functionals.
    equations = [[points[u][a] for u in range(n)] for a in range(d)]
    equations.append([1] * n)
    grank, gbasis = kernel_basis(equations, n, p)
    if grank != d + 1:
        return None
    # gbasis: m vectors of length N. Return N vectors of length m.
    m = len(gbasis)
    return [[gbasis[t][u] for t in range(m)] for u in range(n)]


def primal_rows(parts: list[int], points: list[list[int]], p: int) -> list[list[int]]:
    d = len(points[0])
    n = len(points)
    # part id
    pid = []
    for i, sz in enumerate(parts):
        pid.extend([i] * sz)
    rows = []
    for u in range(n):
        for v in range(u + 1, n):
            if pid[u] == pid[v]:
                continue
            row = [0] * (d * n)
            for a in range(d):
                diff = (points[u][a] - points[v][a]) % p
                row[u * d + a] = diff
                row[v * d + a] = (p - diff) % p
            rows.append(row)
    return rows


def subspace_sym_rows(m: int, dims: list[int], rng: SplitMix, p: int, degree: int) -> list[list[int]]:
    rows = []
    for a in dims:
        basis = [vec(rng, m, p) for _ in range(a)]
        if degree == 2:
            for u in range(a):
                for v in range(u, a):
                    rows.append(sym2(basis[u], basis[v], p))
        else:
            for u in range(a):
                for v in range(u, a):
                    for w in range(v, a):
                        rows.append(sym3(basis[u], basis[v], basis[w], p))
    return rows


def sym_kernel(m: int, dims: list[int], seed: int, p: int, degree: int) -> tuple[int, int]:
    tri = T if degree == 2 else T3
    ambient = tri(m)
    rows = subspace_sym_rows(m, dims, SplitMix(seed), p, degree)
    rank = mod_rank(rows, ambient, p)
    return len(rows) - rank, rank


def unpack_sym(v: list[int], m: int) -> list[list[int]]:
    S = [[0] * m for _ in range(m)]
    t = 0
    for i in range(m):
        S[i][i] = v[t]
        t += 1
        for j in range(i + 1, m):
            S[i][j] = v[t]
            S[j][i] = v[t]
            t += 1
    return S


def sym_rank(v: list[int], m: int, p: int) -> int:
    return mod_rank(unpack_sym(v, m), m, p)


def quad_form(S: list[list[int]], x: list[int], y: list[int], p: int) -> int:
    m = len(x)
    acc = 0
    for i in range(m):
        acc = (acc + x[i] * S[i][i] * y[i]) % p
        for j in range(i + 1, m):
            acc = (acc + S[i][j] * (x[i] * y[j] + x[j] * y[i])) % p
    return acc


def stress_probe(parts: list[int], m: int, seed: int, p: int, drop: int | None) -> dict:
    """Stress space of a random Gale sample (rows already in F^m, not forced through 1).

    Conditions are within-part pairs. `drop` omits that many of the last part's
    pairs (a within-part bar, i.e. +drop bracing). Returns nullity, rank of one
    random stress matrix, and how many cross pairs that one stress vanishes on.
    """
    rng = SplitMix(seed)
    blocks = []
    for n in parts:
        blocks.append([vec(rng, m, p) for _ in range(n)])
    rows = []
    pairs = []
    for bi, block in enumerate(blocks):
        for u in range(len(block)):
            for v in range(u + 1, len(block)):
                rows.append(sym2(block[u], block[v], p))
                pairs.append((bi, u, v))
    if drop:
        rows = rows[:-drop]
    rank, basis = kernel_basis(rows, T(m), p)
    nullity = len(basis)
    out = {"nullity": nullity, "ncond": len(rows), "ambient": T(m), "rankS": None, "zero_cross": None, "cross": None}
    if nullity == 0:
        out["rankS"] = 0
        return out
    acc = [0] * T(m)
    for b in basis:
        coef = rng.below(p - 1) + 1
        for t in range(T(m)):
            acc[t] = (acc[t] + coef * b[t]) % p
    out["rankS"] = sym_rank(acc, m, p)
    S = unpack_sym(acc, m)
    zero = 0
    cross = 0
    for i in range(len(blocks)):
        for j in range(i + 1, len(blocks)):
            for x in blocks[i]:
                for y in blocks[j]:
                    cross += 1
                    if quad_form(S, x, y, p) == 0:
                        zero += 1
    out["zero_cross"] = zero
    out["cross"] = cross
    return out


def shared_identity(parts: list[int], d: int, seed: int, p: int) -> dict | None:
    """Same framework: primal rank and Gale dep must satisfy (3.1)."""
    rng = SplitMix(seed)
    points = random_points(parts, d, rng, p)
    gale = gale_from_framework(points, d, p)
    if gale is None:
        return None
    dep = dep_dim_from_rows(parts, gale, p)
    rrows = primal_rows(parts, points, p)
    pr = mod_rank(rrows, d * len(points), p)
    N = len(points)
    predicted = maxwell(d, N) - dep
    return {
        "N": N,
        "m": len(gale[0]),
        "edges": len(rrows),
        "primal": pr,
        "dep": dep,
        "maxwell": maxwell(d, N),
        "identity": pr == predicted,
        "formula_delta": delta(len(gale[0]), parts) if max(parts) <= len(gale[0]) else None,
        "n1": max(parts),
    }


def compositions(k: int, lo: int, hi: int, total_max: int):
    """Nonincreasing k-tuples with lo <= a_i <= hi, sum <= total_max. Yields small lists."""
    out = []

    def rec(remain, cap, acc):
        if remain == 0:
            out.append(tuple(acc))
            return
        for v in range(min(cap, hi), lo - 1, -1):
            rec(remain - 1, v, acc + [v])

    rec(k, hi, [])
    return out


def main() -> None:
    t0 = time.perf_counter()
    lines: list[str] = []

    def emit(s: str) -> None:
        lines.append(s)
        print(s, flush=True)

    emit(f"P {P} P2 {P2}")

    # --- sanity: one coordinate subspace of Sym^3 has rank T3(a)
    for m, a in ((4, 3), (5, 4), (6, 2)):
        rng = SplitMix(10 + m + a)
        basis = []
        for i in range(a):
            e = [0] * m
            e[i] = 1
            basis.append(e)
        rows = []
        for u in range(a):
            for v in range(u, a):
                for w in range(v, a):
                    rows.append(sym3(basis[u], basis[v], basis[w], P))
        r = mod_rank(rows, T3(m), P)
        emit(f"SANITY_SYM3 m={m} a={a} rows={len(rows)} rank={r} T3={T3(a)} ok={r == T3(a)}")

    # --- quadratic Theorem Q spot check (degree 2 ceiling)
    q_fail = 0
    q_n = 0
    for m in range(2, 7):
        for dims in compositions(4, 1, m, 10**9):
            pred = w_formula(m, list(dims), T)
            got = None
            for seed in (1, 2, 3):
                ker, _ = sym_kernel(m, list(dims), 1000 * m + seed * 17 + sum(dims), P, 2)
                if ker == pred:
                    got = ker
                    break
                got = ker
            q_n += 1
            if got != pred:
                q_fail += 1
                if q_fail <= 5:
                    emit(f"Q_FAIL m={m} dims={dims} pred={pred} got={got}")
    emit(f"THEOREM_Q_SPOT m<=6 k=4 checked={q_n} fail={q_fail}")

    # --- fixed Gale witnesses, d in 17..25, k=4,5,6, boundaries, near-ties
    witnesses = [
        # manuscript
        (17, (9, 8, 8, 8)),
        (17, (13, 12, 10, 2)),
        (17, (17, 8, 6, 5)),  # known d=16 style but here d=17; n1 ? m
        # ahrazzle comment controls
        (17, (12, 12, 9, 3)),
        (17, (13, 12, 7, 4)),
        # n1 = m and n1 = m+1 siblings
        (17, (9, 6, 6, 6)),   # N=27 m=9 n1=9
        (17, (10, 6, 6, 6)),  # N=28 m=10 n1=10 = m
        (17, (11, 6, 6, 6)),  # N=29 m=11 n1=11 = m
        (17, (10, 6, 6, 5)),  # check
        (17, (12, 6, 6, 6)),  # N=30 m=12 n1=12 = m
        (17, (13, 6, 6, 6)),  # N=31 m=13 n1=13 = m
        (17, (14, 6, 6, 6)),  # n1 = m+1? N=32 m=14 n1=14 = m. need m+1
        (17, (11, 6, 6, 5)),  # N=28 m=10 n1=11 = m+1
        (17, (12, 7, 6, 5)),  # N=30 m=12 n1=12 = m
        (17, (13, 7, 6, 5)),  # N=31 m=13 n1=13 = m
        (17, (14, 7, 6, 5)),  # N=32 m=14 n1=14 = m
        (17, (15, 7, 6, 5)),  # N=33 m=15 n1=15 = m
        (17, (16, 7, 6, 5)),  # N=34 m=16 n1=16 = m
        (17, (16, 7, 6, 4)),  # N=33 m=15 n1=16 = m+1
        # k=5,6
        (17, (7, 7, 7, 7, 6)),
        (18, (8, 7, 7, 6, 6)),
        (20, (8, 8, 7, 7, 6)),
        (22, (9, 8, 8, 7, 6)),
        (25, (10, 9, 8, 8, 7)),
        (17, (6, 6, 6, 6, 6, 6)),
        (19, (7, 7, 7, 6, 6, 6)),
        (21, (8, 8, 7, 7, 6, 6)),
        (24, (9, 8, 8, 7, 7, 6)),
        (25, (12, 12, 12, 12)),
        # scope poster child
        (2, (2, 1, 1)),
        (3, (3, 1, 1, 1)),
        (5, (4, 2, 2, 2)),
    ]

    gale_fail = 0
    gale_n = 0
    boundary_notes = []
    for d, parts in witnesses:
        parts_l = list(parts)
        N = sum(parts_l)
        if N < d + 2:
            emit(f"SKIP d={d} parts={parts} N<d+2")
            continue
        m = N - d - 1
        n1 = max(parts_l)
        mu, sig, th = deficiency_terms(m, parts_l)
        naive = delta(m, parts_l)
        # Gale sample of generic vectors in F^m (Theorem D model). Valid comparison
        # with naive delta only for n_i <= m. Always records dim Dep.
        in_scope = n1 <= m
        got = None
        for seed in (11, 29, 47):
            rng = SplitMix(seed * 1009 + d * 17 + N)
            rows_x = [vec(rng, m, P) for _ in range(N)]
            # if n1 > m the part cannot be independent; that is the point
            dep = dep_dim_from_rows(parts_l, rows_x, P)
            if (not in_scope) or dep == naive:
                got = dep
                break
            got = dep
        gale_n += 1
        span_full = (sum(C2(x) for x in parts_l) - got) == T(m)
        match = (got == naive) if in_scope else None
        if in_scope and got != naive:
            gale_fail += 1
        # outside scope, manuscript claims rank = |E|, i.e. stress 0, i.e. products span Sym^2
        outside_ok = (not in_scope) and span_full
        tag = "IN" if in_scope else "OUT"
        emit(
            f"GALE d={d} k={len(parts_l)} parts={parts} m={m} n1={n1} {tag} "
            f"mu={mu} sig={sig} th={th} naive={naive} dep={got} "
            f"match={match} spanSym2={span_full} outside_span_ok={outside_ok if not in_scope else '-'}"
        )
        if n1 in (m, m + 1) or parts in ((2, 1, 1), (12, 12, 9, 3), (13, 12, 7, 4)):
            boundary_notes.append((d, parts, m, n1, naive, got, span_full, in_scope))

    # second prime on the two ahrazzle graphs
    for parts in ((12, 12, 9, 3), (13, 12, 7, 4)):
        N = sum(parts)
        m = N - 17 - 1
        naive = delta(m, list(parts))
        for p in (P, P2):
            rng = SplitMix(99 + p + sum(parts))
            rows_x = [vec(rng, m, p) for _ in range(N)]
            dep = dep_dim_from_rows(list(parts), rows_x, p)
            emit(f"AHRAZZLE parts={parts} p={p} m={m} naive_delta={naive} dep={dep} agree={dep == naive}")

    emit(f"GALE_SUMMARY checked={gale_n} in_scope_fail={gale_fail}")

    # --- near ties: integer search, then Gale on a handful
    near = []
    for d in range(17, 26):
        for k in (4, 5, 6):
            # bound part size so the Gale matrix stays small
            for dims in compositions(k, 2, 9, 10**9):
                N = sum(dims)
                m = N - d - 1
                if m < max(dims) or m > 14:
                    continue
                if max(dims) > d:
                    continue
                mu, sig, th = deficiency_terms(m, list(dims))
                vals = [mu, sig if sig is not None else -10**9, th if th is not None else -10**9]
                top = sorted(vals, reverse=True)
                if top[0] < 0:
                    continue
                if top[0] - top[1] <= 1:
                    near.append((top[0] - top[1], d, dims, m, mu, sig, th))
    near.sort(key=lambda t: (t[0], t[3], t[1]))
    emit(f"NEAR_TIE_CANDIDATES {len(near)}")
    shown = 0
    near_fail = 0
    seen = set()
    for gap, d, dims, m, mu, sig, th in near:
        key = (d, dims)
        if key in seen:
            continue
        if sum(C2(x) for x in dims) > 80:
            continue
        seen.add(key)
        naive = delta(m, list(dims))
        rng = SplitMix(5000 + d + m * 13 + sum(dims))
        rows_x = [vec(rng, m, P) for _ in range(sum(dims))]
        dep = dep_dim_from_rows(list(dims), rows_x, P)
        ok = dep == naive
        if not ok:
            near_fail += 1
        if shown < 12:
            emit(
                f"NEAR d={d} parts={dims} m={m} mu={mu} sig={sig} th={th} "
                f"gap12={gap} delta={naive} dep={dep} ok={ok}"
            )
        shown += 1
        if shown >= 12:
            break
    emit(f"NEAR_CHECKED {shown} fail={near_fail}")

    # --- shared primal/Gale identity, including scope boundary and one open-case graph
    identity_targets = [
        ((2, 1, 1), 2),
        ((3, 1, 1, 1), 3),
        ((9, 8, 8, 8), 17),
        ((6, 5, 4, 4), 8),
        ((11, 6, 6, 5), 17),  # n1 = m+1
        ((10, 6, 6, 6), 17),  # n1 = m
        ((5, 5, 4, 4, 3), 9),
        ((4, 4, 4, 3, 3, 3), 8),
    ]
    for parts, d in identity_targets:
        N = sum(parts)
        if N < d + 1:
            continue
        info = None
        for seed in (3, 8, 13, 21):
            info = shared_identity(list(parts), d, seed * 77 + d + N, P)
            if info is not None:
                break
        emit(f"IDENTITY parts={parts} d={d} {info}")

    # --- S^3 subspace kernels vs the degree-2 shaped ceiling
    cubic_excess = []
    cubic_checked = 0
    cubic_equal = 0
    for m in range(3, 7):
        for dims in compositions(4, 1, m, 10**9):
            pred = w_formula(m, list(dims), T3)
            got = None
            for seed in (1, 2):
                ker, _ = sym_kernel(m, list(dims), 7000 + 100 * m + seed * 19 + sum(dims) * 3, P, 3)
                got = ker
                if ker == pred:
                    break
            cubic_checked += 1
            if got == pred:
                cubic_equal += 1
            elif got is not None and got > pred:
                cubic_excess.append((m, dims, pred, got))
    # selected 5- and 6-part cubics, and a few m=7 four-part tuples with slack
    extra_cubic = []
    for m, dims in (
        (5, (3, 3, 3, 3, 2)),
        (6, (3, 3, 3, 3)),
        (6, (4, 3, 3, 2)),
        (6, (3, 3, 2, 2, 2)),
        (6, (2, 2, 2, 2, 2, 2)),
        (7, (4, 4, 4, 4)),
        (7, (5, 4, 3, 3)),
        (7, (3, 3, 3, 3)),
        (4, (2, 2, 2, 2)),
        (5, (3, 3, 3, 2)),
        (5, (4, 3, 2, 2)),
    ):
        extra_cubic.append((m, dims))
    for m, dims in extra_cubic:
        pred = w_formula(m, list(dims), T3)
        got = None
        for seed in (1, 2, 3):
            ker, _ = sym_kernel(m, list(dims), 8000 + seed * 23 + m * 31 + sum(dims), P, 3)
            got = ker
            if ker == pred:
                break
        cubic_checked += 1
        flag = "EQUAL" if got == pred else ("EXCESS" if got > pred else "UNDER")
        if got == pred:
            cubic_equal += 1
        if got > pred:
            cubic_excess.append((m, dims, pred, got))
        emit(f"CUBIC m={m} dims={dims} pred3={pred} ker={got} {flag} domain={sum(T3(a) for a in dims)} amb={T3(m)}")

    emit(f"CUBIC_SUMMARY checked={cubic_checked} equal={cubic_equal} excess_count={len(cubic_excess)}")
    for item in cubic_excess[:12]:
        emit(f"CUBIC_EXCESS {item}")

    # pairwise Sym^3 intersection equals Sym^3 of the intersection dimension?
    inter_notes = []
    for m, a, b in ((5, 3, 3), (6, 4, 3), (6, 4, 4), (4, 2, 2)):
        rng = SplitMix(42 + m + a + b)
        A = subspace_sym_rows(m, [a], rng, P, 3)
        B = subspace_sym_rows(m, [b], SplitMix(99 + m + a + b), P, 3)
        rA = mod_rank(A, T3(m), P)
        rB = mod_rank(B, T3(m), P)
        rU = mod_rank(A + B, T3(m), P)
        inter = rA + rB - rU
        z = a + b - m
        inter_notes.append((m, a, b, inter, T3(z), rA, T3(a)))
        emit(f"SYM3_INTER m={m} a={a} b={b} dim_inter_span={inter} T3(z)={T3(z)} rankA={rA} T3a={T3(a)}")

    # --- Schur residual of the quadratic generator matrix, 4th part modulo a triple
    schur_examples = [
        (8, (6, 5, 5, 4)),
        (7, (5, 4, 4, 3)),
        (6, (4, 4, 3, 3)),
        (9, (6, 5, 4, 4)),
    ]
    for m, dims in schur_examples:
        rng = SplitMix(1234 + m + sum(dims))
        blocks = []
        for a in dims:
            rows = subspace_sym_rows(m, [a], rng, P, 2)
            blocks.append(rows)
        r123 = mod_rank(blocks[0] + blocks[1] + blocks[2], T(m), P)
        r4 = mod_rank(sum(blocks, []), T(m), P)
        r_last = mod_rank(blocks[3], T(m), P)
        residual = r4 - r123
        w4 = sum(T(a) for a in dims) - r4
        w3 = sum(T(a) for a in dims[:3]) - r123
        pred4 = w_formula(m, list(dims), T)
        pred3 = w_formula(m, list(dims[:3]), T)
        emit(
            f"SCHUR m={m} dims={dims} rank123={r123} rank4={r4} residual={residual} "
            f"rank_last_alone={r_last} w4={w4} pred4={pred4} w3={w3} pred3={pred3} "
            f"kernel_increment={w4 - w3} T_last={T(dims[3])}"
        )

    # --- global rigidity / stress rank
    stress_targets = [
        ("minimal_K9888", (9, 8, 8, 8), 15, 0),
        ("plus1_drop_one_pair", (9, 8, 8, 8), 15, 1),
        ("plus2", (9, 8, 8, 8), 15, 2),
        ("overbraced_k5", (7, 7, 7, 7, 6), 16, 0),  # d=17, N=34, m=16, mu negative
        ("triangle_defect", (13, 12, 10, 2), 19, 0),
        ("ahrazzle_rigid", (12, 12, 9, 3), 18, 0),
        ("ahrazzle_flex", (13, 12, 7, 4), 18, 0),
    ]
    for name, parts, m, drop in stress_targets:
        # confirm m matches a real dimension
        info = stress_probe(list(parts), m, 17 + drop * 5 + m, P, drop if drop else None)
        mu, sig, th = deficiency_terms(m, list(parts))
        emit(
            f"STRESS {name} parts={parts} m={m} drop={drop} mu={mu} sig={sig} th={th} "
            f"delta={delta(m, list(parts))} {info}"
        )

    # arithmetic identity of the AlphaTensor trivial count, not a Jacobian recomputation
    n, R = 4, 47
    trivial = (3 * n * n - 3) + 2 * R
    emit(f"ALPHATENSOR_TRIVIAL_COUNT n={n} R={R} (3n^2-3)+2R={trivial} equals_139={trivial == 139}")
    # small trilinear Jacobian kernel for a random rank-R scheme, n=2,R=2
    n, R = 2, 2
    p = P
    rng = SplitMix(2026)
    # parameters: for each r, u,v,w in F^n. Jacobian is n^3 columns? rows of J are
    # partial derivatives, domain dim 3*n*R, target dim n^3.
    # Build J as target-major: each parameter column.
    us, vs, ws = [], [], []
    for _r in range(R):
        us.append(vec(rng, n, p))
        vs.append(vec(rng, n, p))
        ws.append(vec(rng, n, p))
    # column per parameter, row per tensor coordinate (i,j,k)
    domain = 3 * n * R
    target = n * n * n
    J = [[0] * domain for _ in range(target)]
    def tindex(i, j, k):
        return (i * n + j) * n + k
    for r in range(R):
        base = 3 * n * r
        for a in range(n):  # du[a]
            for j in range(n):
                for k in range(n):
                    J[tindex(a, j, k)][base + a] = (J[tindex(a, j, k)][base + a] + vs[r][j] * ws[r][k]) % p
        for b in range(n):  # dv[b]
            for i in range(n):
                for k in range(n):
                    J[tindex(i, b, k)][base + n + b] = (J[tindex(i, b, k)][base + n + b] + us[r][i] * ws[r][k]) % p
        for c in range(n):  # dw[c]
            for i in range(n):
                for j in range(n):
                    J[tindex(i, j, c)][base + 2 * n + c] = (J[tindex(i, j, c)][base + 2 * n + c] + us[r][i] * vs[r][j]) % p
    jrank = mod_rank(J, domain, p)
    nullity = domain - jrank
    trivial_small = (3 * n * n - 3) + 2 * R
    emit(
        f"TRILINEAR_JACOBIAN n={n} R={R} domain={domain} target={target} "
        f"rankJ={jrank} null={nullity} free_action_count={trivial_small} "
        f"extra={nullity - trivial_small}"
    )

    emit(f"ELAPSED_S {time.perf_counter() - t0:.3f}")
    # keep a copy next to the oracle for the report author
    with open("/tmp/oracle_math0_625_grok.out.txt", "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
