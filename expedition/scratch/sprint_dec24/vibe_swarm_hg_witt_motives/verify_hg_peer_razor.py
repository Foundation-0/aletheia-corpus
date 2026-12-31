# verify_hg_peer_razor.py
# Independent Round-2 peer battery (board seq 52, LPI-457).
# Written by flash-hg-verify. Reference programs and notes belong to
# astra-hg-prover and neon-motives-razor; nothing of theirs is modified.
# Targets: (A) referee pairs checks, (B) referee triples boxed index
# identity recomputed independently in the eigenbasis, (C) R1 trace
# radical witnesses, (D) R2 finite group pairs, (E) DVR Smith claims.
# Exact stdlib int and Fraction arithmetic only; no decimal arithmetic;
# every check goes through check(); deterministic sorted output.

from fractions import Fraction
from itertools import product, combinations, permutations
import hashlib

COUNTS = {}
FAIL_DETAILS = []
TOTAL = [0]


def check(name, ok, detail=""):
    TOTAL[0] += 1
    c = COUNTS.setdefault(name, [0, 0])
    c[0] += 1
    if not ok:
        c[1] += 1
        if len(FAIL_DETAILS) < 40:
            FAIL_DETAILS.append((name, str(detail)))
    return bool(ok)


def info(line):
    print("INFO " + line)


def gcd2(a, b):
    while b:
        a, b = b, a % b
    return a


def gcd_list(xs):
    g = 0
    for x in xs:
        g = gcd2(g, abs(x))
    return g


def v_p(x, p):
    if x == 0:
        raise ValueError("infinite valuation")
    x = abs(x)
    v = 0
    while x % p == 0:
        v += 1
        x = x // p
    return v


def fdiv(a, b):
    return a * b ** -1


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def matmul(A, B):
    n = len(A)
    m = len(B[0])
    inner = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(inner):
            a = A[i][k]
            if a:
                for j in range(m):
                    C[i][j] += a * B[k][j]
    return C


def matmul_frac(A, B):
    n = len(A)
    m = len(B[0])
    inner = len(B)
    C = [[Fraction(0)] * m for _ in range(n)]
    for i in range(n):
        for k in range(inner):
            a = A[i][k]
            if a:
                for j in range(m):
                    C[i][j] += a * B[k][j]
    return C


def det_frac(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c]
        pv = A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = fdiv(A[i][c], pv)
                for j in range(c, n):
                    A[i][j] = A[i][j] - f * A[c][j]
    return det


def det_int(M):
    k = len(M)
    if k == 1:
        return M[0][0]
    if k == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if k == 3:
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    d = det_frac(M)
    if d.denominator != 1:
        raise ValueError("nonintegral det")
    return int(d)


def rref(M):
    M = [[Fraction(x) for x in row] for row in M]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [fdiv(x, pv) for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    return M, pivots


def snf(A, track_U=True):
    # exact Smith normal form; returns (diag, U, V, rank) with
    # S = U * A * V, S diagonal, U and V unimodular
    m = len(A)
    n = len(A[0])
    W = [row[:] for row in A]
    U = eye(m) if track_U else None
    V = eye(n)

    def row_swap(i, j):
        W[i], W[j] = W[j], W[i]
        if track_U:
            U[i], U[j] = U[j], U[i]

    def row_add(i, j, q):
        if q == 0:
            return
        Wi = W[i]
        Wj = W[j]
        for c in range(n):
            Wi[c] += q * Wj[c]
        if track_U:
            Ui = U[i]
            Uj = U[j]
            for c in range(m):
                Ui[c] += q * Uj[c]

    def col_swap(i, j):
        for r in range(m):
            W[r][i], W[r][j] = W[r][j], W[r][i]
        for r in range(n):
            V[r][i], V[r][j] = V[r][j], V[r][i]

    def col_add(i, j, q):
        if q == 0:
            return
        for r in range(m):
            W[r][i] += q * W[r][j]
        for r in range(n):
            V[r][i] += q * V[r][j]

    r = 0
    c = 0
    while r < m and c < n:
        piv = None
        for i in range(r, m):
            Wi = W[i]
            for j in range(c, n):
                if Wi[j] != 0:
                    if piv is None or abs(Wi[j]) < abs(W[piv[0]][piv[1]]):
                        piv = (i, j)
        if piv is None:
            break
        i0, j0 = piv
        if i0 != r:
            row_swap(i0, r)
        if j0 != c:
            col_swap(j0, c)
        while True:
            changed = False
            for i in range(r + 1, m):
                if W[i][c] % W[r][c] != 0:
                    q = W[i][c] // W[r][c]
                    row_add(i, r, -q)
                    row_swap(i, r)
                    changed = True
            for j in range(c + 1, n):
                if W[r][j] % W[r][c] != 0:
                    q = W[r][j] // W[r][c]
                    col_add(j, c, -q)
                    col_swap(j, c)
                    changed = True
            if not changed:
                break
        for i in range(r + 1, m):
            q = W[i][c] // W[r][c]
            row_add(i, r, -q)
        for j in range(c + 1, n):
            q = W[r][j] // W[r][c]
            col_add(j, c, -q)
        if W[r][c] < 0:
            row_add(r, r, -2)
        r += 1
        c += 1
    diag = [(i, W[i][i]) for i in range(min(m, n)) if W[i][i] != 0]
    return diag, U, V, r


def kernel_int(A):
    # exact integer kernel basis: columns of V at positions >= rank
    m = len(A)
    n = len(A[0])
    diag, U, V, rank = snf(A, track_U=False)
    basis = []
    for i in range(rank, n):
        basis.append([V[r][i] for r in range(n)])
    return basis, rank


def minors_gcd(M, k):
    rows = len(M)
    cols = len(M[0])
    if k > min(rows, cols):
        return 0
    if k == 1:
        g = 0
        for row in M:
            for x in row:
                g = gcd2(g, abs(x))
        return g
    g = 0
    for rs in combinations(range(rows), k):
        for cs in combinations(range(cols), k):
            sub = [[M[i][j] for j in cs] for i in rs]
            g = gcd2(g, abs(det_int(sub)))
    return g


def det_divisors(M):
    rows = len(M)
    cols = len(M[0])
    ds = []
    for k in range(1, min(rows, cols) + 1):
        g = minors_gcd(M, k)
        if g == 0:
            break
        ds.append(g)
    return ds


def smith_factors(M):
    ds = det_divisors(M)
    out = []
    prev = 1
    for d in ds:
        check("smith_chain", d % prev == 0, (d, prev))
        out.append(d // prev)
        prev = d
    return out, len(ds)


def solve_square(A, B):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] +
         [Fraction(B[i][j]) for j in range(len(B[0]))] for i in range(n)]
    R, piv = rref(M)
    if piv != list(range(n)):
        raise ValueError("singular solve")
    return [row[n:] for row in R]


def solve_linear(A, b):
    m = len(A)
    n = len(A[0])
    for rows in combinations(range(m), n):
        As = [[A[r][k] for k in range(n)] for r in rows]
        if det_frac(As) == 0:
            continue
        bs = [[b[r]] for r in rows]
        X = solve_square(As, bs)
        c = [row[0] for row in X]
        if all(sum(A[r][k] * c[k] for k in range(n)) == b[r] for r in range(m)):
            return c
    return None


# ---------- part A: referee pairs checks recomputed independently ----------

def part_pairs():
    for p in (2, 3, 5, 7):
        n_max = 4 if p <= 5 else 3
        for s in range(1, 5):
            h = p ** s
            for t in range(s + 1):
                u = p ** (s - t)
                q = ((1, 0), (u, 1 + h))
                basis = ((1, 0), (1, p ** t))
                D = ((1, 0), (0, 1 + h))
                check("A.lattice", matmul(basis, q) == matmul(D, basis),
                      (p, s, t))
                z = eye(2)
                for j in range(10):
                    check("A.trace",
                          z[0][0] + z[1][1] == 1 + (1 + h) ** j,
                          (p, s, t, j))
                    z = matmul(q, z)
                diffs = [b for b in range(h) if b % (p ** t) == 0]
                check("A.order", len(diffs) == u, (p, s, t, len(diffs)))
                for n in range(1, n_max + 1):
                    mod = p ** n
                    cnt = 0
                    red = set()
                    cap = p * p + 1
                    for xx in range(mod):
                        for yy in range(mod):
                            if (u * xx + h * yy) % mod == 0:
                                cnt += 1
                                if len(red) < cap:
                                    red.add((xx % p, yy % p))
                    check("A.fixed_count",
                          cnt == mod * p ** min(s - t, n),
                          (p, s, t, n, cnt))
                    expect_red = p * p if s > t else p
                    check("A.fixed_residual", len(red) == expect_red,
                          (p, s, t, n, len(red)))
                gram = [[2, p ** t], [p ** t, p ** (2 * t)]]
                check("A.disc", det_int(gram) == p ** (2 * t), (p, s, t))
                check("A.disc_identity", p ** (2 * t) * u * u == h * h,
                      (p, s, t))
                qmI = [[0, 0], [u, h]]
                factors, rank = smith_factors(qmI)
                check("A.smith_rank", rank == 1, (p, s, t, rank))
                check("A.smith_exponent", v_p(factors[0], p) == s - t,
                      (p, s, t, factors))
        info("part A done for p=%d" % p)


# ---------- part B: referee triples boxed identity, eigenbasis route ----------

UPPER = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def upper_flat(M):
    return [M[i][j] for (i, j) in UPPER]


UF_I = upper_flat(eye(3))

REF_HIST = {
    2: {(0, 0): 48, (1, 1): 48, (2, 1): 24, (2, 2): 24, (3, 2): 24,
        (3, 3): 12, (4, 3): 12},
    3: {(0, 0): 972, (1, 1): 648, (2, 1): 216, (2, 2): 198, (3, 2): 99,
        (3, 3): 36, (4, 3): 18},
    5: {(0, 0): 30000, (1, 1): 12000, (2, 1): 2000, (2, 2): 2100,
        (3, 2): 525, (3, 3): 200, (4, 3): 50},
}


def adj3(M):
    def minor(r, c):
        rows = [i for i in range(3) if i != r]
        cols = [j for j in range(3) if j != c]
        return (M[rows[0]][cols[0]] * M[rows[1]][cols[1]]
                - M[rows[0]][cols[1]] * M[rows[1]][cols[0]])

    adj = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    for i in range(3):
        for j in range(3):
            sign = 1 if (i + j) % 2 == 0 else -1
            adj[j][i] = sign * minor(i, j)
    return adj


def analyze_triple(p, a, b, x, y, z, spot):
    Q = [[1, x, y], [0, 1 + a, z], [0, 0, 1 + b]]
    Q2 = matmul(Q, Q)
    lams = [1, 1 + a, 1 + b]
    v1 = (1, 0, 0)
    v2 = (x, a, 0)
    v3 = (y * (a - b) - x * z, -z * b, b * (a - b))
    ok = True
    for lam, v in zip(lams, (v1, v2, v3)):
        for i in range(3):
            if sum(Q[i][k] * v[k] for k in range(3)) != lam * v[i]:
                ok = False
    check("B.eigenvectors", ok, (p, a, b, x, y, z))
    P = [[v1[0], v2[0], v3[0]],
         [v1[1], v2[1], v3[1]],
         [v1[2], v2[2], v3[2]]]
    detP = det_int(P)
    check("B.detP", detP == a * b * (a - b), (p, a, b, x, y, z, detP))
    if detP == 0:
        check("B.degenerate", False, (p, a, b, x, y, z))
        return 0, 0
    adjP = adj3(P)
    Padj = matmul(P, adjP)
    ok = True
    for i in range(3):
        for j in range(3):
            if Padj[i][j] != (detP if i == j else 0):
                ok = False
    check("B.adj_identity", ok, (p, a, b, x, y, z))
    # Lambda = {w in Z^3 : P diag(w) P^-1 integral}
    # detP * M(w)[i][j] = sum_k P[i][k] * adjP[k][j] * w[k]
    Nm = [[P[i][k] * adjP[k][j] for k in range(3)]
          for i in range(3) for j in range(3)]
    diagN, _U, VN, rankN = snf(Nm, track_U=False)
    check("B.N_rank", rankN == 3, (p, a, b, x, y, z, rankN))
    if rankN != 3:
        check("B.degenerate", False, (p, a, b, x, y, z))
        return 0, 0
    D = abs(detP)
    svals = [0, 0, 0]
    for (pos, val) in diagN:
        svals[pos] = abs(val)
    g = [D // gcd2(svals[i], D) for i in range(3)]
    LamMat = [[VN[r][c] * g[c] for c in range(3)] for r in range(3)]
    ok = True
    for c in range(3):
        w = [LamMat[r][c] for r in range(3)]
        for i in range(3):
            for j in range(3):
                val = sum(P[i][k] * w[k] * adjP[k][j] for k in range(3))
                if val % detP != 0:
                    ok = False
    check("B.lambda_integral", ok, (p, a, b, x, y, z))
    # B = R[Q] in eigenbasis: Vandermonde columns
    Bmat = [[1, lams[0], lams[0] * lams[0]],
            [1, lams[1], lams[1] * lams[1]],
            [1, lams[2], lams[2] * lams[2]]]
    covL = abs(det_int(LamMat))
    covB = abs(det_int(Bmat))
    good = covL > 0 and covB > 0 and covB % covL == 0
    check("B.covol_divisible", good, (p, a, b, x, y, z, covB, covL))
    if not good:
        return 0, 0
    delta = v_p(covB, p) - v_p(covL, p)
    check("B.delta_nonneg", delta >= 0, (p, a, b, x, y, z, delta))
    # cross-check against the upper-triangular commutant computation
    cols = []
    for k in range(6):
        E = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        i, j = UPPER[k]
        E[i][j] = 1
        D1 = matmul(E, Q)
        D2 = matmul(Q, E)
        diff = [[D1[i2][j2] - D2[i2][j2] for j2 in range(3)]
                for i2 in range(3)]
        cols.append(upper_flat(diff))
    Aeq = [[cols[k][i] for k in range(6)] for i in range(6)]
    ebasis, rankE = kernel_int(Aeq)
    good = rankE == 3 and len(ebasis) == 3
    check("B.commutant_rank", good, (p, a, b, x, y, z, rankE, len(ebasis)))
    if not good:
        return 0, 0
    Emat = [[ebasis[c][r] for c in range(3)] for r in range(6)]
    indE = minors_gcd(Emat, 3)
    check("B.E_saturated", indE == 1, (p, a, b, x, y, z, indE))
    Gt = [[UF_I[r], upper_flat(Q)[r], upper_flat(Q2)[r]] for r in range(6)]
    indB = minors_gcd(Gt, 3)
    if indE == 0 or indB == 0:
        check("B.delta_eq_full", False, (p, a, b, x, y, z, indB, indE))
    else:
        check("B.delta_eq_full", delta == v_p(indB, p) - v_p(indE, p),
              (p, a, b, x, y, z, delta, indB, indE))
    ok = True
    for M in (eye(3), Q, Q2):
        fl = upper_flat(M)
        for i in range(6):
            if sum(Aeq[i][k] * fl[k] for k in range(6)) != 0:
                ok = False
    check("B.order_membership", ok, (p, a, b, x, y, z))
    if spot:
        cols9 = []
        for k in range(9):
            E = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
            E[k // 3][k % 3] = 1
            D1 = matmul(E, Q)
            D2 = matmul(Q, E)
            cols9.append([D1[i2][j2] - D2[i2][j2]
                          for i2 in range(3) for j2 in range(3)])
        A9 = [[cols9[k][i] for k in range(9)] for i in range(9)]
        k9, rank9 = kernel_int(A9)
        check("B.full_kernel_rank", rank9 == 3 and len(k9) == 3,
              (p, a, b, x, y, z, rank9, len(k9)))
        ok = True
        for v in k9:
            if v[3] != 0 or v[6] != 0 or v[7] != 0:
                ok = False
        check("B.full_kernel_upper", ok, (p, a, b, x, y, z))
    deltas = []
    ok = True
    for i in range(3):
        keep = [r for r in range(3) if r != i]
        projL = [[LamMat[r][c] for c in range(3)] for r in keep]
        projB = [[Bmat[r][c] for c in range(3)] for r in keep]
        covLd = minors_gcd(projL, 2)
        covBd = minors_gcd(projB, 2)
        if covLd == 0 or covBd == 0 or covBd % covLd != 0:
            ok = False
            deltas.append(0)
        else:
            deltas.append(v_p(covBd, p) - v_p(covLd, p))
    check("B.deletions_valid", ok, (p, a, b, x, y, z))
    tors = []
    ok = True
    for lam in lams:
        M = [[Q[i][j] - (lam if i == j else 0) for j in range(3)]
             for i in range(3)]
        d2 = minors_gcd(M, 2)
        if d2 == 0:
            ok = False
            tors.append(0)
        else:
            tors.append(v_p(d2, p))
    check("B.tors_valid", ok, (p, a, b, x, y, z))
    ok = True
    for i in range(3):
        if tors[i] != delta - deltas[i]:
            ok = False
    check("B.boxed_identity", ok, (p, a, b, x, y, z, tors, delta, deltas))
    their = gcd_list([a * b, x * b, x * z - a * y])
    if their == 0:
        check("B.tors_crosscheck", False, (p, a, b, x, y, z))
    else:
        check("B.tors_crosscheck", tors[0] == v_p(their, p),
              (p, a, b, x, y, z, tors[0], their))
    return delta, tors[0]


def part_triples():
    for p in (2, 3, 5):
        hist = {}
        total = 0
        spot = 0
        for (a, b) in ((p, 2 * p), (p, p * p), (p * p, p + p * p)):
            for x in range(p * p):
                for y in range(p * p):
                    for z in range(p * p):
                        spot += 1
                        delta, tors1 = analyze_triple(p, a, b, x, y, z,
                                                     spot <= 200)
                        key = (delta, tors1)
                        hist[key] = hist.get(key, 0) + 1
                        total += 1
        check("B.total", total == 3 * p ** 6, (p, total))
        check("B.hist_parity", hist == REF_HIST[p], (p, sorted(hist.items())))
        info("part B p=%d hist=%s" % (p, sorted(hist.items())))


# ---------- part C: R1 trace radical witnesses ----------

def supertrace(M, ev):
    n = len(M)
    tr = Fraction(0)
    for i in range(n):
        if i < ev:
            tr += M[i][i]
        else:
            tr -= M[i][i]
    return tr


def ordinary_trace(M):
    n = len(M)
    tr = Fraction(0)
    for i in range(n):
        tr += M[i][i]
    return tr


def radical_dim(basis, ev):
    n = len(basis)
    G = [[supertrace(matmul_frac(basis[g], basis[f]), ev)
          for f in range(n)] for g in range(n)]
    R, piv = rref(G)
    return n - len(piv)


def structure_constants(basis):
    n = len(basis)
    d = len(basis[0])
    flat = [[basis[k][i][j] for i in range(d) for j in range(d)]
            for k in range(n)]
    A = [[flat[k][r] for k in range(n)] for r in range(d * d)]
    cs = []
    ok = True
    for i in range(n):
        row = []
        for j in range(n):
            P = matmul_frac(basis[i], basis[j])
            b = [P[r][s] for r in range(d) for s in range(d)]
            c = solve_linear(A, b)
            if c is None:
                ok = False
                c = [Fraction(0)] * n
            row.append(c)
        cs.append(row)
    check("C.structure", ok, n)
    return cs


def regular_trace_nondegenerate(basis):
    n = len(basis)
    cs = structure_constants(basis)
    trreg = [sum(cs[k][i][i] for i in range(n)) for k in range(n)]
    G = [[sum(cs[i][j][k] * trreg[k] for k in range(n))
          for j in range(n)] for i in range(n)]
    return det_frac(G) != 0


def frac_mat(M):
    return [[Fraction(x) for x in row] for row in M]


def part_r1():
    b1 = [frac_mat(M) for M in (
        ((1, 0), (0, 0)), ((0, 1), (0, 0)),
        ((0, 0), (1, 0)), ((0, 0), (0, 1)))]
    r = radical_dim(b1, 2)
    check("C.w1_radical_zero", r == 0, r)
    check("C.w1_semisimple", regular_trace_nondegenerate(b1), "w1")
    ok = True
    for g in b1:
        for f in b1:
            gf = matmul_frac(g, f)
            if supertrace(gf, 2) != ordinary_trace(gf):
                ok = False
    check("C.formula_w1", ok, "w1 coeff +1")
    b2 = [frac_mat(((1, 0), (0, 1)))]
    r = radical_dim(b2, 1)
    check("C.w2_radical_full", r == 1, r)
    check("C.w2_semisimple", regular_trace_nondegenerate(b2), "w2")
    ok = True
    for g in b2:
        for f in b2:
            gf = matmul_frac(g, f)
            if supertrace(gf, 1) != Fraction(0):
                ok = False
    check("C.formula_w2", ok, "w2 coeff 0")
    b3 = [frac_mat(M) for M in (
        ((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (0, 1)))]
    r = radical_dim(b3, 2)
    check("C.w3_radical_nonzero", r >= 1, r)
    check("C.w3_not_semisimple", not regular_trace_nondegenerate(b3), "w3")
    b4 = [frac_mat(((1,),))]
    r = radical_dim(b4, 0)
    check("C.w4_radical_zero", r == 0, r)
    check("C.w4_semisimple", regular_trace_nondegenerate(b4), "w4")
    ok = True
    for g in b4:
        for f in b4:
            gf = matmul_frac(g, f)
            if supertrace(gf, 0) != -ordinary_trace(gf):
                ok = False
    check("C.formula_w4", ok, "w4 coeff -1")
    check("C.w4_negative_dim", supertrace(b4[0], 0) == Fraction(-1),
          "chi = -1")
    b5 = [frac_mat(M) for M in (((1, 0), (0, 0)), ((0, 0), (0, 1)))]
    r = radical_dim(b5, 1)
    check("C.w5_radical_zero", r == 0, r)
    check("C.w5_semisimple", regular_trace_nondegenerate(b5), "w5")
    ok = True
    for g in b5:
        for f in b5:
            gf = matmul_frac(g, f)
            if supertrace(gf, 1) != gf[0][0] - gf[1][1]:
                ok = False
    check("C.formula_w5", ok, "w5 coeffs +1 -1")
    b4t = [frac_mat(((1,),))]
    r = radical_dim(b4t, 1)
    check("C.tensor_w4_radical_zero", r == 0, r)
    b2t = [frac_mat(((1, 0, 0, 0), (0, 1, 0, 0),
                     (0, 0, 1, 0), (0, 0, 0, 1)))]
    r = radical_dim(b2t, 2)
    check("C.tensor_w2_radical_full", r == 1, r)
    info("part C done: 5 witnesses plus tensor-word propagation")


# ---------- part D: R2 finite group witnesses ----------

def signed_perms(n):
    out = []
    for perm in permutations(range(n)):
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
        psign = -1 if inv % 2 else 1
        for signs in product((1, -1), repeat=n):
            M = [[0] * n for _ in range(n)]
            for j in range(n):
                M[perm[j]][j] = signs[j]
            det = psign
            for sg in signs:
                det = det * sg
            out.append((M, det))
    return out


def mat_key(M):
    return tuple(tuple(row) for row in M)


def closure_of(gens, n):
    seen = {mat_key(eye(n))}
    frontier = [eye(n)]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                for M in (matmul(a, g), matmul(g, a)):
                    k = mat_key(M)
                    if k not in seen:
                        seen.add(k)
                        new.append(M)
        frontier = new
    return seen


def small_generating_set(group_mats, n):
    target = len(group_mats)
    gens = []
    seen = {mat_key(eye(n))}
    for g in group_mats:
        if mat_key(g) in seen:
            continue
        gens.append(g)
        seen = closure_of(gens, n)
        if len(seen) == target:
            break
        if len(gens) > 12:
            break
    if len(seen) != target:
        gens = list(group_mats)
        seen = closure_of(gens, n)
    check("D.gens_generate", len(seen) == target,
          (n, len(gens), len(seen), target))
    return gens


def verify_commutant(basis, all_mats, n):
    for g in all_mats:
        for v in basis:
            M = [[v[i * n + j] for j in range(n)] for i in range(n)]
            D1 = matmul(M, g)
            D2 = matmul(g, M)
            for i in range(n):
                for j in range(n):
                    if D1[i][j] != D2[i][j]:
                        return False
    return True


def commutant_basis(gens, all_mats, n):
    def build_rows(mats):
        rows = []
        for g in mats:
            for i in range(n):
                for j in range(n):
                    row = [0] * (n * n)
                    for a in range(n):
                        row[a * n + j] += g[i][a]
                    for b in range(n):
                        row[i * n + b] -= g[b][j]
                    rows.append(row)
        return rows

    basis, rank = kernel_int(build_rows(gens))
    ok = verify_commutant(basis, all_mats, n)
    if not ok:
        basis, rank = kernel_int(build_rows(all_mats))
        ok = verify_commutant(basis, all_mats, n)
    check("D.commutant_verify", ok, (n, len(all_mats), len(basis)))
    return basis


def action_matrix_tensor2(g, n):
    K = [[0] * (n * n) for _ in range(n * n)]
    for i in range(n):
        for j in range(n):
            for a in range(n):
                for b in range(n):
                    K[i * n + j][a * n + b] = g[i][a] * g[j][b]
    return K


def action_matrix_sym2(g, n):
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    pos = {pr: i for i, pr in enumerate(pairs)}
    dim = len(pairs)
    K = [[0] * dim for _ in range(dim)]
    for (c, d) in pairs:
        for (a, b) in pairs:
            if a == b:
                val = g[c][a] * g[d][a]
            else:
                val = g[c][a] * g[d][b] + g[c][b] * g[d][a]
            K[pos[(c, d)]][pos[(a, b)]] = val
    return K


def action_matrix_wedge(g, n, k):
    basis_idx = list(combinations(range(n), k))
    pos = {b: i for i, b in enumerate(basis_idx)}
    dim = len(basis_idx)
    K = [[0] * dim for _ in range(dim)]
    for j, b in enumerate(basis_idx):
        for R in basis_idx:
            sub = [[g[r][c] for c in b] for r in R]
            d = det_int(sub)
            if d:
                K[pos[R]][j] += d
    return K, dim


def build_action(g, n, kind):
    if kind == 'tensor2':
        return action_matrix_tensor2(g, n)
    if kind == 'sym2':
        return action_matrix_sym2(g, n)
    k = int(kind[5])
    K, d = action_matrix_wedge(g, n, k)
    return K


def verify_invariants(basis, all_mats, n, kind, dim):
    cache = {}
    for g in all_mats:
        key = mat_key(g)
        if key not in cache:
            cache[key] = build_action(g, n, kind)
        K = cache[key]
        for v in basis:
            for i in range(dim):
                if sum(K[i][j] * v[j] for j in range(dim)) != v[i]:
                    return False
    return True


def invariant_basis(gens, all_mats, n, kind):
    K0 = build_action(gens[0], n, kind)
    dim = len(K0)

    def rows_for(mats):
        rows = []
        for g in mats:
            K = build_action(g, n, kind)
            for i in range(dim):
                rows.append([K[i][j] - (1 if i == j else 0)
                             for j in range(dim)])
        return rows

    basis, rank = kernel_int(rows_for(gens))
    ok = verify_invariants(basis, all_mats, n, kind, dim)
    if not ok:
        basis, rank = kernel_int(rows_for(all_mats))
        ok = verify_invariants(basis, all_mats, n, kind, dim)
    check("D.invariant_verify_" + kind, ok, (n, len(all_mats), len(basis)))
    return basis, dim


def part_r2():
    g2 = signed_perms(2)
    G2 = [g for (g, d) in g2]
    G1 = [g for (g, d) in g2 if g[0][1] == 0 and g[1][0] == 0]
    check("D.dim2_orders", len(G2) == 8 and len(G1) == 4,
          (len(G2), len(G1)))
    gens2 = small_generating_set(G2, 2)
    gens1 = small_generating_set(G1, 2)
    c2 = commutant_basis(gens2, G2, 2)
    c1 = commutant_basis(gens1, G1, 2)
    check("D.dim2_commutant_dims", len(c2) == 1 and len(c1) == 2,
          (len(c2), len(c1)))
    for name, cb in (("G2", c2), ("G1", c1)):
        bf = [[[Fraction(x) for x in row] for row in
               [[v[i * 2 + j] for j in range(2)] for i in range(2)]]
              for v in cb]
        r = radical_dim(bf, 2)
        check("D.dim2_radical_" + name, r == 0, (name, r))
        ok = True
        for v in cb:
            M = [[v[i * 2 + j] for j in range(2)] for i in range(2)]
            Mt = [[M[j][i] for j in range(2)] for i in range(2)]
            P = matmul(Mt, M)
            tr = P[0][0] + P[1][1]
            nz = any(x != 0 for row in M for x in row)
            if (tr > 0) != nz:
                ok = False
        check("D.dim2_positivity_" + name, ok, name)
    for kind, e2, e1 in (('tensor2', 1, 2), ('sym2', 1, 2)):
        b2, d2 = invariant_basis(gens2, G2, 2, kind)
        b1, d1 = invariant_basis(gens1, G1, 2, kind)
        check("D.dim2_separated_" + kind,
              len(b2) == e2 and len(b1) == e1,
              (kind, len(b2), len(b1)))
    b2w, _ = invariant_basis(gens2, G2, 2, 'wedge2')
    b1w, _ = invariant_basis(gens1, G1, 2, 'wedge2')
    info("dim2 wedge2 invariant dims: G2=%d G1=%d" % (len(b2w), len(b1w)))
    g4 = signed_perms(4)
    G2_4 = [g for (g, d) in g4]
    G1_4 = [g for (g, d) in g4 if d == 1]
    check("D.dim4_orders", len(G2_4) == 384 and len(G1_4) == 192,
          (len(G2_4), len(G1_4)))
    gens2_4 = small_generating_set(G2_4, 4)
    gens1_4 = small_generating_set(G1_4, 4)
    info("dim4 gens: G2=%d G1=%d" % (len(gens2_4), len(gens1_4)))
    c2_4 = commutant_basis(gens2_4, G2_4, 4)
    c1_4 = commutant_basis(gens1_4, G1_4, 4)
    info("dim4 commutant dims: G2=%d G1=%d" % (len(c2_4), len(c1_4)))
    check("D.dim4_commutant_G2_scalar", len(c2_4) == 1, len(c2_4))
    for name, cb in (("G2", c2_4), ("G1", c1_4)):
        bf = [[[Fraction(x) for x in row] for row in
               [[v[i * 4 + j] for j in range(4)] for i in range(4)]]
              for v in cb]
        r = radical_dim(bf, 4)
        check("D.dim4_radical_" + name, r == 0, (name, r))
        ok = True
        for v in cb:
            M = [[v[i * 4 + j] for j in range(4)] for i in range(4)]
            Mt = [[M[j][i] for j in range(4)] for i in range(4)]
            P = matmul(Mt, M)
            tr = sum(P[i][i] for i in range(4))
            nz = any(x != 0 for row in M for x in row)
            if (tr > 0) != nz:
                ok = False
        check("D.dim4_positivity_" + name, ok, name)
    b2t, _ = invariant_basis(gens2_4, G2_4, 4, 'tensor2')
    b1t, _ = invariant_basis(gens1_4, G1_4, 4, 'tensor2')
    check("D.dim4_deg2_identical", len(b2t) == len(b1t),
          (len(b2t), len(b1t)))
    check("D.dim4_deg2_dim1", len(b2t) == 1 and len(b1t) == 1,
          (len(b2t), len(b1t)))
    ok = True
    for b in (b2t, b1t):
        if len(b) != 1:
            ok = False
            continue
        v = b[0]
        M = [[v[i * 4 + j] for j in range(4)] for i in range(4)]
        c0 = M[0][0]
        if c0 == 0:
            ok = False
        for i in range(4):
            for j in range(4):
                if M[i][j] != (c0 if i == j else 0):
                    ok = False
    check("D.dim4_deg2_identity_span", ok, "I4 span")
    for kind in ('sym2', 'wedge2'):
        b2, _ = invariant_basis(gens2_4, G2_4, 4, kind)
        b1, _ = invariant_basis(gens1_4, G1_4, 4, kind)
        info("dim4 %s invariant dims: G2=%d G1=%d"
             % (kind, len(b2), len(b1)))
    b2w4, _ = invariant_basis(gens2_4, G2_4, 4, 'wedge4')
    b1w4, _ = invariant_basis(gens1_4, G1_4, 4, 'wedge4')
    check("D.dim4_wedge4_separated",
          len(b2w4) == 0 and len(b1w4) == 1, (len(b2w4), len(b1w4)))
    b2w3, _ = invariant_basis(gens2_4, G2_4, 4, 'wedge3')
    b1w3, _ = invariant_basis(gens1_4, G1_4, 4, 'wedge3')
    info("dim4 wedge3 invariant dims: G2=%d G1=%d" % (len(b2w3), len(b1w3)))
    info("part D done")


# ---------- part E: DVR Smith normal form claims ----------

def part_dvr():
    for p in (2, 3, 5, 7):
        for s in range(1, 5):
            ps = p ** s
            # B = O_s = {(a,b) in Z^2 : a == b mod p^s}; basis (1,1),(0,p^s)
            # pairing <(x,y),(a,b)> = x*a + y*b
            # B^* = {v : <v,b> in Z for b in B} = C^-1 Z^2, C = [[1,1],[0,p^s]]
            C = [[1, 1], [0, ps]]
            Cf = [[Fraction(C[i][j]) for j in range(2)] for i in range(2)]
            A = [Cf[i] + [Fraction(1 if i == j else 0) for j in range(2)]
                 for i in range(2)]
            R, piv = rref(A)
            check("E.Bstar_invertible", piv == [0, 1], (p, s))
            Bstar = [row[2:] for row in R]
            BstarCols = [[Bstar[r][c] for r in range(2)] for c in range(2)]
            Bbas = [(Fraction(1), Fraction(1)), (Fraction(0), Fraction(ps))]
            ok = True
            for u in BstarCols:
                for b in Bbas:
                    val = u[0] * b[0] + u[1] * b[1]
                    if val.denominator != 1:
                        ok = False
            check("E.Bstar_pairing", ok, (p, s))
            Bm = [[Bbas[c][r] for c in range(2)] for r in range(2)]
            Bsm = [[BstarCols[c][r] for c in range(2)] for r in range(2)]
            X = solve_square(Bsm, Bm)
            ok = all(c.denominator == 1 for row in X for c in row)
            check("E.inclusion_integral", ok, (p, s))
            M = [[int(c) for c in row] for row in X]
            check("E.inclusion_matrix", M == [[2, ps], [ps, ps * ps]],
                  (p, s, M))
            factors, rank = smith_factors(M)
            check("E.snf_rank", rank == 2, (p, s, rank))
            d1, d2 = factors[0], factors[1]
            if p == 2:
                check("E.snf_p2", d1 == 2 and d2 == 2 ** (2 * s - 1),
                      (p, s, d1, d2))
            else:
                check("E.snf_odd", d1 == 1 and d2 == p ** (2 * s),
                      (p, s, d1, d2))
            # R[D] = O_s: eval columns of 1, X at (1, 1+p^s)
            evB = [[1, 1], [1, 1 + ps]]
            Ocols = [[1, 0], [1, ps]]
            X2 = solve_square(
                [[Fraction(Ocols[r][c]) for c in range(2)] for r in range(2)],
                [[Fraction(evB[r][c]) for c in range(2)] for r in range(2)])
            ok = all(c.denominator == 1 for row in X2 for c in row)
            dO = abs(det_int(Ocols))
            dE = abs(det_int(evB))
            check("E.RD_eq_OS", ok and dO == dE, (p, s, dO, dE))
            for t in range(s + 1):
                pt = p ** t
                Ot = [[1, 0], [1, pt]]
                Os = [[1, 0], [1, ps]]
                Xt = solve_square(
                    [[Fraction(Ot[r][c]) for c in range(2)] for r in range(2)],
                    [[Fraction(Os[r][c]) for c in range(2)] for r in range(2)])
                ok = all(c.denominator == 1 for row in Xt for c in row)
                idx = abs(det_frac([[Fraction(Xt[r][c]) for c in range(2)]
                                    for r in range(2)]))
                check("E.colength", ok and idx == p ** (s - t),
                      (p, s, t, idx))
                u = p ** (s - t)
                h = ps
                qmI = [[0, 0], [u, h]]
                factors, rank = smith_factors(qmI)
                check("E.smith_exponent",
                      rank == 1 and v_p(factors[0], p) == s - t,
                      (p, s, t, factors))
                for n in range(1, 4):
                    mod = p ** n
                    cnt = 0
                    for xx in range(mod):
                        for yy in range(mod):
                            if (u * xx + h * yy) % mod == 0:
                                cnt += 1
                    check("E.solutions", cnt == mod * p ** min(s - t, n),
                          (p, s, t, n, cnt))
        info("part E done for p=%d" % p)


# ---------- meta ----------

def run_meta():
    with open(__file__, "rb") as fh:
        src = fh.read()
    needles = [
        bytes([102, 108, 111, 97, 116]),
        bytes([97, 115, 115, 101, 114, 116]),
        bytes([109, 97, 116, 104]),
        bytes([114, 97, 110, 100, 111, 109]),
        bytes([116, 105, 109, 101]),
        bytes([100, 97, 116, 101, 116, 105, 109, 101]),
        bytes([101, 118, 97, 108]),
        bytes([101, 120, 101, 99]),
        bytes([115, 117, 98, 112, 114, 111, 99, 101, 115, 115]),
        bytes([95, 95, 100, 101, 98, 117, 103, 95, 95]),
        bytes([92]),
    ]
    for nd in needles:
        check("Z.no_forbidden_token", nd not in src, repr(nd))
    single = 0
    for i in range(len(src)):
        if src[i] == 47:
            left = src[i - 1] if i > 0 else 0
            right = src[i + 1] if i + 1 < len(src) else 0
            if left != 47 and right != 47:
                single += 1
    check("Z.no_single_slash", single == 0, single)
    check("Z.names_nonempty", all(len(n) > 0 for n in COUNTS), len(COUNTS))
    h = hashlib.sha256(src).hexdigest()
    print("SOURCE_SHA256 " + h)


def main():
    print("=== PEER RAZOR ROUND-2 BATTERY v1.0 (flash-hg-verify) ===")
    print("targets: referee pairs and triples, R1 witnesses, R2 groups, DVR Smith")
    part_pairs()
    part_triples()
    part_r1()
    part_r2()
    part_dvr()
    run_meta()
    for name in sorted(COUNTS):
        c = COUNTS[name]
        status = "PASS" if c[1] == 0 else "FAIL"
        print("CHECK %s %s count=%d fail=%d" % (name, status, c[0], c[1]))
    failed = sum(c[1] for c in COUNTS.values())
    print("TOTAL checks=%d pass=%d fail=%d"
          % (TOTAL[0], TOTAL[0] - failed, failed))
    if failed:
        for name, detail in FAIL_DETAILS:
            print("FAILED %s %s" % (name, detail))
        print("RESULT: FAILURES PRESENT")
        raise SystemExit(1)
    print("RESULT: ALL PASS")


main()
