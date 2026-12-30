"""Configuration LP for mixed ternary/binary covering codes, radius 1.

SEARCH ONLY (floating point HiGHS).  Certificates found here are re-derived
in exact rational arithmetic by certify_r1.py and checked independently by
verify_ternary_covering_exact.py.

Local configuration of a point x in H = F_3^t x F_2^b w.r.t. code C:
  a   = [x in C]
  n0,n1,n2 = numbers of ternary lines through x carrying 0,1,2 codewords
             among their two points other than x   (n0+n1+n2 = t)
  w   = number of codewords among the b binary neighbours
  c20,c11,c02 = numbers of codewords at distance 2 with (ternary,binary)
             distance profile (2,0),(1,1),(0,2)
Valid local constraints:
  F = a+n1+2*n2+w >= 1
  a = 0  =>  2*c20 + c11 >= 2*n0      (uncovered ternary neighbours)
  a = 0  =>  c11 + 2*c02 >= b - w     (uncovered binary neighbours)
  0 <= c20 <= 4*C(t,2), 0 <= c11 <= 2tb, 0 <= c02 <= C(b,2)
Global identities (mu = |C|/|H|):
  E[a] = mu, E[n1+2n2] = 2t mu, E[w] = b mu, E[c..] = N.. mu
  E[F^2] = E[a (V + 3u + 2w + 2(c20+c11+c02))]           (quadratic)
  E[(1-a) n1] = 2 E[a n0],  E[a n1] = 2 E[(1-a) n2]         (lines)
"""
import sys, itertools
from math import comb
import numpy as np
import highspy


def features(t, b, cfg):
    a, n0, n1, n2, w, c20, c11, c02 = cfg
    V = 1 + 2 * t + b
    u = n1 + 2 * n2
    F = a + u + w
    c2 = c20 + c11 + c02
    return [1, a, u, w, c20, c11, c02,
            F * F - a * (V + 3 * u + 2 * w + 2 * c2),
            (1 - a) * n1 - 2 * a * n0,
            a * n1 - 2 * (1 - a) * n2]


def feasible(t, b, cfg):
    a, n0, n1, n2, w, c20, c11, c02 = cfg
    N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
    if min(cfg) < 0 or n0 + n1 + n2 != t or w > b or a > 1:
        return False
    if c20 > N20 or c11 > N11 or c02 > N02:
        return False
    if a + n1 + 2 * n2 + w < 1:
        return False
    if a == 0 and (2 * c20 + c11 < 2 * n0 or c11 + 2 * c02 < b - w):
        return False
    return True


def rhs_mu(t, b):
    # coefficient of mu in each row (row 0 is the normalisation, rhs 1)
    return [0, 1, 2 * t, b, 4 * comb(t, 2), 2 * t * b, comb(b, 2), 0, 0, 0]


def discrete_parts(t, b):
    for a in (0, 1):
        for n1 in range(t + 1):
            for n2 in range(t + 1 - n1):
                n0 = t - n1 - n2
                for w in range(b + 1):
                    if a + n1 + 2 * n2 + w >= 1:
                        yield a, n0, n1, n2, w


def best_c(t, b, dpart, y):
    """Minimise the c-dependent part of the reduced cost exactly over the
    integer feasible set.  y = dual vector (len 10).  Returns cfg list of
    candidate minimisers (we return the overall min)."""
    a, n0, n1, n2, w = dpart
    N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
    # reduced cost r = sum_k y_k f_k ; c-dependent coefficients:
    # c20: y4 - 2*a*y7 ; c11: y5 - 2*a*y7 ; c02: y6 - 2*a*y7
    k20 = y[4] - 2 * a * y[7]
    k11 = y[5] - 2 * a * y[7]
    k02 = y[6] - 2 * a * y[7]
    best = None
    for c11 in range(N11 + 1):
        if a == 0:
            lo20 = max(0, -(-(2 * n0 - c11) // 2))
            lo02 = max(0, -(-(b - w - c11) // 2))
        else:
            lo20 = lo02 = 0
        if lo20 > N20 or lo02 > N02:
            continue
        c20 = lo20 if k20 >= 0 else N20
        c02 = lo02 if k02 >= 0 else N02
        val = k20 * c20 + k11 * c11 + k02 * c02
        if best is None or val < best[0] - 1e-15:
            best = (val, c20, c11, c02)
    return best


def solve(t, b, iters=200, verbose=False):
    X = 3 ** t * 2 ** b
    cols = []
    seen = set()
    for d in discrete_parts(t, b):
        a, n0, n1, n2, w = d
        if a == 0:
            c11 = 0
            c20 = n0
            c02 = -(-(b - w) // 2)
            cfg = (a, n0, n1, n2, w, c20, 0, c02)
        else:
            cfg = (a, n0, n1, n2, w, 0, 0, 0)
        if feasible(t, b, cfg):
            cols.append(cfg)
            seen.add(cfg)
        N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
        for c20 in (cfg[5], N20):
            for c11 in (cfg[6], N11):
                for c02 in (cfg[7], N02):
                    c2 = (a, n0, n1, n2, w, c20, c11, c02)
                    if c2 not in seen and feasible(t, b, c2):
                        seen.add(c2)
                        cols.append(c2)
    mu_coef = rhs_mu(t, b)
    nrows = 10
    for it in range(iters):
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        inf = highspy.kHighsInf
        # variables: mu (free), p_j >= 0
        h.addVar(-inf, inf)
        h.changeColCost(0, 1.0)
        for _ in cols:
            h.addVar(0.0, inf)
        A = np.zeros((nrows, len(cols) + 1))
        for r in range(nrows):
            A[r, 0] = -mu_coef[r]
        for j, cfg in enumerate(cols):
            A[:, j + 1] = features(t, b, cfg)
        lo = np.zeros(nrows); lo[0] = 1.0
        for r in range(nrows):
            idx = np.nonzero(A[r])[0]
            h.addRow(lo[r], lo[r], len(idx), idx.astype(np.int32), A[r, idx])
        h.run()
        st = h.getModelStatus()
        if st != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError(str(st))
        sol = h.getSolution()
        mu = sol.col_value[0]
        y = list(sol.row_dual)
        # reduced cost of column cfg: 0 - sum_r y_r f_r(cfg)  (HiGHS sign: c - A^T y)
        added = 0
        for d in discrete_parts(t, b):
            a, n0, n1, n2, w = d
            u = n1 + 2 * n2
            F = a + u + w
            # discrete part of features with c = 0
            base = features(t, b, (a, n0, n1, n2, w, 0, 0, 0))
            neg = [-v for v in y]
            res = best_c(t, b, d, neg)
            if res is None:
                continue
            val = sum(neg[r] * base[r] for r in range(nrows)) + res[0]
            if val < -1e-9:
                cfg = (a, n0, n1, n2, w, res[1], res[2], res[3])
                assert feasible(t, b, cfg), cfg
                if cfg not in seen:
                    seen.add(cfg)
                    cols.append(cfg)
                    added += 1
        if verbose:
            print(it, len(cols), mu * X, added, flush=True)
        if added == 0:
            return mu, y, cols
    return mu, y, cols


if __name__ == "__main__":
    t, b = int(sys.argv[1]), int(sys.argv[2])
    mu, y, cols = solve(t, b, verbose=True)
    X = 3 ** t * 2 ** b
    print("LP bound", mu * X)
