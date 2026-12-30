"""RGX model: tail-safe configuration LP for general R (SEARCH ONLY, floats).

Configuration of x: A[d] for |d| <= R+1.  F, dmin, inA as in lp_gen.
ub(A) = valid upper bound on nA(x) = #{y in B_1(x): d(y,C)=R} when F >= 2:
   dmin <= R-2 : 0
   dmin == R-1 : V1 - 1 - max(R-1+imax, u_{R-1}(F_{R-1}), u_R(F_R))
   dmin == R   : V1 - u_R(F)
 where u_k(F) = min{u >= k : C(u,k) >= F} (u_0 := 0), imax = max ternary part
 among present distance-(R-1) profiles, F_k = number of codewords at distance k.
Rows:
   E[1] = 1
   E[A[d]] = mu N[d]                        (|d| <= R+1)
   E[ inA*(sum_d g(d)A[d]-V1) + (F-1)*(V1-R-1-ub) + (V1-R-1) ] <= (V1-R-1) V_R mu
"""
import sys
from math import comb
import numpy as np
import highspy
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from lp_gen import Model, le_configs, best_r1


def u_k(k, F):
    if F <= 0 or k == 0:
        return 0
    u = k
    while comb(u, k) < F:
        u += 1
    return u


def ub_nA(m, A):
    R, V1 = m.R, m.V1
    present = [d for d in m.le if A.get(d, 0) > 0]
    F = sum(A.get(d, 0) for d in m.le)
    dmin = min(d[0] + d[1] for d in present)
    if dmin <= R - 2:
        return 0
    FR = sum(A.get(d, 0) for d in m.le if d[0] + d[1] == R)
    if dmin == R - 1:
        FR1 = sum(A.get(d, 0) for d in m.le if d[0] + d[1] == R - 1)
        imax = max(d[0] for d in present if d[0] + d[1] == R - 1)
        return max(0, V1 - 1 - max(R - 1 + imax, u_k(R - 1, FR1), u_k(R, FR)))
    return max(0, V1 - u_k(R, F))


def VR(m):
    return sum(m.N[d] for d in m.le)


def feats(m, A):
    R, V1 = m.R, m.V1
    F = sum(A.get(d, 0) for d in m.le)
    dmin = min(d[0] + d[1] for d in m.le if A.get(d, 0) > 0)
    inA = 1 if dmin == R else 0
    f = [1] + [A.get(d, 0) for d in m.allp]
    ex = inA * (sum(m.g(d) * A.get(d, 0) for d in m.allp) - V1)
    ex += (F - 1) * (V1 - R - 1 - ub_nA(m, A)) + (V1 - R - 1)
    f.append(ex)
    return f


def solve(t, b, R, Fcap=6, iters=400, verbose=False):
    m = Model(t, b, R)
    X = 3 ** t * 2 ** b
    LE = list(le_configs(m, Fcap))
    rmu = [0] + [m.N[d] for d in m.allp] + [(m.V1 - R - 1) * VR(m)]
    nrow = len(rmu)
    cols, seen = [], set()

    def add(A):
        k = tuple(A.get(d, 0) for d in m.allp)
        if k in seen or not m.feasible(A, 0):
            return False
        seen.add(k); cols.append(dict(A)); return True
    for A in LE:
        for mode in (0, 1):
            coef = {d: (1.0 if mode == 0 else -1.0) for d in m.r1}
            res = best_r1(m, A, coef)
            if res is None:
                continue
            AA = dict(A); AA.update({d: v for d, v in res[1].items() if v})
            add(AA)
    for it in range(iters):
        h = highspy.Highs(); h.setOptionValue("output_flag", False)
        inf = highspy.kHighsInf
        h.addVar(-inf, inf); h.changeColCost(0, 1.0)
        for _ in cols:
            h.addVar(0.0, inf)
        nart = 2 * nrow
        for k in range(nart):
            h.addVar(0.0, inf); h.changeColCost(1 + len(cols) + k, 1e4)
        Fm = np.array([feats(m, A) for A in cols], dtype=float).T
        for r in range(nrow):
            idx = []; val = []
            if rmu[r] != 0:
                idx.append(0); val.append(-float(rmu[r]))
            for j, v in enumerate(Fm[r]):
                if v != 0:
                    idx.append(1 + j); val.append(v)
            idx += [1 + len(cols) + 2 * r, 1 + len(cols) + 2 * r + 1]; val += [1.0, -1.0]
            if r == 0:
                lo = hi = 1.0
            elif r < nrow - 1:
                lo = hi = 0.0
            else:
                lo, hi = -inf, 0.0
            h.addRow(lo, hi, len(idx), np.array(idx, dtype=np.int32), np.array(val))
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError(str(h.getModelStatus()))
        sol = h.getSolution()
        obj = h.getInfo().objective_function_value
        y = list(sol.row_dual)
        idxp = {d: 1 + k for k, d in enumerate(m.allp)}
        yX = y[-1]
        added = 0
        for A in LE:
            dmin = min(d[0] + d[1] for d in A)
            inA = 1 if dmin == R else 0
            coef = {d: -(y[idxp[d]] + yX * inA * m.g(d)) for d in m.r1}
            res = best_r1(m, A, coef)
            if res is None:
                continue
            AA = dict(A); AA.update({d: v for d, v in res[1].items() if v})
            f = feats(m, AA)
            rc = -sum(y[r] * f[r] for r in range(nrow))
            if rc < -1e-9 and add(AA):
                added += 1
        art = sum(sol.col_value[1 + len(cols):])
        if verbose:
            print(it, len(cols), obj * X, added, art, flush=True)
        if added == 0:
            if art > 1e-9:
                raise RuntimeError("artificial %g" % art)
            return obj, y, cols, m
    return obj, y, cols, m


if __name__ == "__main__":
    t, b, R = map(int, sys.argv[1:4])
    Fcap = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    obj, y, cols, m = solve(t, b, R, Fcap=Fcap)
    print(t, b, R, "RGX LP bound", obj * 3 ** t * 2 ** b)
