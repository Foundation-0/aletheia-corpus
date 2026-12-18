#!/usr/bin/env python3
"""Exact-algebra sanity check (int/Fraction only, ZERO floats) for
izulin/thinmatmul concrete artifacts:

  A. Example 2.1 / prop:two symmetric identity (Solomonik-Blaser Eq. 11 style):
     p_ij = M_ij*(a_j + b_i);  (Ma)_i = sum_j p_ij - (sum_j M_ij)*b_i
                              (M^T b)_j = sum_i p_ij - (sum_i M_ij)*a_j
     cost: s^2 + 2s products.
  B. Full 6-call two-column circuit (paper Example 2.1 == Lean TwoColumns.circuit):
     N = 2s, M split into four s x s blocks [[A,B],[C,D]], right input V = [x y; u v]
     (2s x 2). Per block row [P Q]: three calls
       call1: P   with (x, v)  -> P x,  P^T v
       call2: Q^T with (y, u)  -> Q^T y, Q u
       call3: P+Q^T with (y, v)-> (P+Q^T) y, (P+Q^T)^T v
     col1 = call1.Ma + call2.Mtb ; col2 = (call3.Ma - call2.Ma) + (call3.Mtb - call1.Mtb)
     products = 6*(s^2 + 2s); Lean claims 2*products <= 3N^2 + 33N, work <= 76N^2.
  C. Star recovery inclusion-exclusion over binary digits:
     X_000 = X_{**0} - X_{1*0} - X_{*10} + X_{110}  (two disjoint recoveries)
  D. Panel grouping bound (eq:group): sum_i ceil(D_i/v) <= g + R/v, R = sum D_i.
  E. Brute-force rank lower bound: rank_F2(<2,2,1>) >= 4 = N^2 (exhaustive over
     all 3-term rank-1 decompositions over F_2), confirming 'one column requires
     N^2 products' at N=2.

Fields tested: Z (int), F_2 (mod 2), Q (Fraction). No floats anywhere.
"""
import itertools
import random
from fractions import Fraction

random.seed(20261218)
FAILED = []


def check(name, cond):
    print(("PASS" if cond else "FAIL"), name)
    if not cond:
        FAILED.append(name)


# ---------- field helpers ----------
def make_field(kind):
    if kind == "Z":
        return (lambda x: int(x), lambda a, b: a + b, lambda a, b: a - b,
                lambda a, b: a * b, lambda a: -a, lambda a: a == 0)
    if kind == "F2":
        return (lambda x: int(x) % 2, lambda a, b: (a + b) % 2, lambda a, b: (a - b) % 2,
                lambda a, b: (a * b) % 2, lambda a: (-a) % 2, lambda a: a % 2 == 0)
    if kind == "Q":
        return (lambda x: Fraction(x), lambda a, b: a + b, lambda a, b: a - b,
                lambda a, b: a * b, lambda a: -a, lambda a: a == 0)
    raise ValueError(kind)


def rnd_mat(rows, cols, kind, lo=-5, hi=5):
    c, *_ = make_field(kind)
    return [[c(random.randint(lo, hi)) for _ in range(cols)] for _ in range(rows)]


def fsum(xs, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    acc = c(0)
    for x in xs:
        acc = add(acc, x)
    return acc


def matmul(X, Y, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    n, k, m = len(X), len(Y), len(Y[0])
    return [[fsum((mul(X[i][t], Y[t][j]) for t in range(k)), kind) for j in range(m)]
            for i in range(n)]


def transpose(M):
    return [list(r) for r in zip(*M)]


def matvec(M, v, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    return [fsum((mul(M[i][j], v[j]) for j in range(len(v))), kind) for i in range(len(M))]


def vec_add(u, v, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    return [add(a, b) for a, b in zip(u, v)]


def vec_sub(u, v, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    return [sub(a, b) for a, b in zip(u, v)]


def mat_add(A, B, kind):
    c, add, sub, mul, neg, isz = make_field(kind)
    return [[add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


# ---------- A. symmetric identity ----------
def sym_call(M, a, b, kind):
    """Returns (Ma, M^T b, product_count) using p_ij = M_ij*(a_j+b_i)."""
    c, add, sub, mul, neg, isz = make_field(kind)
    s = len(M)
    prods = 0
    p = [[None] * s for _ in range(s)]
    for i in range(s):
        for j in range(s):
            p[i][j] = mul(M[i][j], add(a[j], b[i]))
            prods += 1
    rowsum_M = [fsum((M[i][j] for j in range(s)), kind) for i in range(s)]
    colsum_M = [fsum((M[i][j] for i in range(s)), kind) for j in range(s)]
    Ma = [sub(fsum((p[i][j] for j in range(s)), kind), mul(rowsum_M[i], b[i]))
          for i in range(s)]
    Mtb = [sub(fsum((p[i][j] for i in range(s)), kind), mul(colsum_M[j], a[j]))
           for j in range(s)]
    prods += 2 * s  # the rowsum/colsum scalings count as products per the paper
    return Ma, Mtb, prods


for kind in ("Z", "F2", "Q"):
    for trial in range(200):
        s = random.randint(1, 6)
        M = rnd_mat(s, s, kind)
        a = [make_field(kind)[0](random.randint(-5, 5)) for _ in range(s)]
        b = [make_field(kind)[0](random.randint(-5, 5)) for _ in range(s)]
        Ma, Mtb, prods = sym_call(M, a, b, kind)
        check(f"A[{kind}] sym identity trial={trial} s={s}",
              Ma == matvec(M, a, kind) and Mtb == matvec(transpose(M), b, kind)
              and prods == s * s + 2 * s)

# ---------- B. full 6-call two-column circuit ----------
def two_col_circuit(M, V, kind):
    """M: N x N (N even = 2s), V: N x 2. Returns (M@V, products)."""
    c, add, sub, mul, neg, isz = make_field(kind)
    N = len(M)
    s = N // 2
    A = [row[:s] for row in M[:s]]
    B = [row[s:] for row in M[:s]]
    C = [row[:s] for row in M[s:]]
    D = [row[s:] for row in M[s:]]
    x = [V[i][0] for i in range(s)]
    u = [V[i][0] for i in range(s, N)]
    y = [V[i][1] for i in range(s)]
    v = [V[i][1] for i in range(s, N)]
    prods = 0
    out = [[None, None] for _ in range(N)]

    def block_row(P, Q, r0):
        nonlocal prods
        # call1: P with (x, v)
        c1a, c1b, p1 = sym_call(P, x, v, kind)
        # call2: Q^T with (y, u)
        c2a, c2b, p2 = sym_call(transpose(Q), y, u, kind)
        # call3: P + Q^T with (y, v)
        PQT = mat_add(P, transpose(Q), kind)
        c3a, c3b, p3 = sym_call(PQT, y, v, kind)
        prods += p1 + p2 + p3
        col1 = vec_add(c1a, c2b, kind)                       # P x + Q u
        col2 = vec_add(vec_sub(c3a, c2a, kind), vec_sub(c3b, c1b, kind), kind)
        for i in range(s):
            out[r0 + i][0] = col1[i]
            out[r0 + i][1] = col2[i]

    block_row(A, B, 0)
    block_row(C, D, s)
    return out, prods


for kind in ("Z", "F2", "Q"):
    for trial in range(100):
        s = random.randint(1, 5)
        N = 2 * s
        M = rnd_mat(N, N, kind)
        V = rnd_mat(N, 2, kind)
        got, prods = two_col_circuit(M, V, kind)
        want = matmul(M, V, kind)
        ok_products = (prods == 6 * (s * s + 2 * s))
        ok_lean_bound = (2 * prods <= 3 * N * N + 33 * N)
        check(f"B[{kind}] 6-call circuit trial={trial} N={N}",
              got == want and ok_products and ok_lean_bound)

# ---------- C. star recovery inclusion-exclusion ----------
for kind in ("Z", "F2", "Q"):
    c, add, sub, mul, neg, isz = make_field(kind)
    for trial in range(200):
        X = {(i, j, k): c(random.randint(-9, 9)) for i in (0, 1) for j in (0, 1) for k in (0, 1)}
        def S(fixed):
            # sum over free digits (*)
            tot = c(0)
            for i in (0, 1):
                for j in (0, 1):
                    for k in (0, 1):
                        if all(fixed[t] is None or fixed[t] == (i, j, k)[t] for t in range(3)):
                            tot = add(tot, X[(i, j, k)])
            return tot
        r1 = sub(sub(S((None, None, 0)), S((1, None, 0))), sub(S((None, 1, 0)), S((1, 1, 0))))
        r2 = sub(sub(S((None, 0, None)), S((1, 0, None))), sub(S((None, 0, 1)), S((1, 0, 1))))
        check(f"C[{kind}] star recovery trial={trial}",
              r1 == X[(0, 0, 0)] and r2 == X[(0, 0, 0)] and r1 == r2)

# ---------- D. panel grouping bound ----------
for trial in range(500):
    g = random.randint(1, 8)
    v = random.randint(1, 7)
    D = [random.randint(0, 20) for _ in range(g)]
    R = sum(D)
    lhs = sum(-(-d // v) for d in D)  # ceil
    # bound: sum ceil(D_i/v) <= g + R/v  (real inequality; check with Fractions)
    ok = Fraction(lhs) <= Fraction(g) + Fraction(R, v)
    check(f"D panel grouping trial={trial}", ok)

# ---------- E. brute-force rank_F2(<2,2,1>) >= 4 ----------
# Tensor T[i][j][h] with X-leg (i,j) in F2^4, Y-leg j in F2^2, Z-leg i in F2^2:
# T = sum_{i,j} e_{(i,j)} (x) e_j (x) e_i  (matrix-vector product, 1 output column)
def tensor_T():
    T = {}
    for i in (0, 1):
        for j in (0, 1):
            T[((i, j), j, i)] = 1
    return T

T = tensor_T()
# all nonzero rank-1 terms u (x) v (x) w over F2: u in F2^4\0, v,w in F2^2\0
us = [u for u in itertools.product((0, 1), repeat=4) if any(u)]
vs = [v for v in itertools.product((0, 1), repeat=2) if any(v)]
ws = [w for w in itertools.product((0, 1), repeat=2) if any(w)]
terms = []
for u in us:
    for v in vs:
        for w in ws:
            t = {}
            for a in range(4):
                if u[a]:
                    for b in range(2):
                        if v[b]:
                            for cc in range(2):
                                if w[cc]:
                                    key = ((a // 2, a % 2), b, cc)
                                    t[key] = t.get(key, 0) ^ 1
            terms.append(t)

def tsum(ts):
    acc = {}
    for t in ts:
        for k, val in t.items():
            acc[k] = acc.get(k, 0) ^ val
    return {k: v for k, v in acc.items() if v}

Tnorm = {k: v for k, v in T.items() if v}
found3 = None
for combo in itertools.combinations(range(len(terms)), 3):
    if tsum([terms[i] for i in combo]) == Tnorm:
        found3 = combo
        break
check("E rank_F2(<2,2,1>) >= 4 (no 3-term decomposition exists)", found3 is None)
# and rank <= 4 via the trivial 4-term decomposition (one term per entry)
triv = []
for i in (0, 1):
    for j in (0, 1):
        u = [0] * 4
        u[2 * i + j] = 1
        v = [0, 0]
        v[j] = 1
        w = [0, 0]
        w[i] = 1
        t = {}
        for a in range(4):
            if u[a]:
                for b in range(2):
                    if v[b]:
                        for cc in range(2):
                            if w[cc]:
                                t[((a // 2, a % 2), b, cc)] = 1
        triv.append(t)
check("E rank_F2(<2,2,1>) <= 4 (trivial decomposition)", tsum(triv) == Tnorm)

print()
if FAILED:
    print(f"RESULT: {len(FAILED)} FAILURES")
    for f in FAILED[:20]:
        print("  FAILED:", f)
else:
    print("RESULT: ALL CHECKS PASSED (exact integer/rational/mod-2 arithmetic, 0 floats)")
