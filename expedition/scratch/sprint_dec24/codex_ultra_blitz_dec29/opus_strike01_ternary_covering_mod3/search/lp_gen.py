"""General-R configuration LP ("residue/excess LP") for mixed covering codes.
SEARCH ONLY (floating point HiGHS); certificates are re-derived exactly.

H = F_3^t x F_2^b, code C with covering radius R, V1 = 1+2t+b.
Configuration of a point x:
   A[d]  for profiles d=(i,j) with i+j <= R+1   (codewords at that profile)
   nA    = #{y in B_1(x) : d(y,C) = R}
derived: F = sum_{|d|<=R} A[d],  dmin, inA = [dmin == R].
Valid constraints (proved in the report / Lean):
   F >= 1, A[(0,0)] <= 1, A[d] <= N[d]
   ternary-neighbour cover:  sum_d g3(d) A[d] >= 2t
   binary-neighbour cover :  sum_d g2(d) A[d] >= b
   nA = 0                         if dmin <= R-2
   nA <= V1-(1+2i+j)              if dmin == R-1, for each present (i,j) with i+j=R-1
   nA <= V1-R                     if inA and F == 1
   nA <= V1-R-1                   if F >= 2    (van Lint--van Wee Lemma 10)
Identities (averaged over all points x, mu=|C|/|H|):
   E[A[d]] = mu N[d]                                   (|d| <= R+1)
   E[ inA * (sum_d g(d) A[d] - V1) ] = E[ (F-1) nA ]   (double counting of excess)
   E[ nA ] = V1 E[ inA ]
"""
import sys, itertools
from math import comb
import numpy as np
import highspy


def profiles(t, b, r):
    return [(i, r - i) for i in range(r + 1) if i <= t and r - i <= b]


def N(t, b, d):
    i, j = d
    return comb(t, i) * 2 ** i * comb(b, j)


class Model:
    def __init__(self, t, b, R):
        self.t, self.b, self.R = t, b, R
        self.V1 = 1 + 2 * t + b
        self.le = [d for r in range(R + 1) for d in profiles(t, b, r)]
        self.r1 = profiles(t, b, R + 1)
        self.allp = self.le + self.r1
        self.N = {d: N(t, b, d) for d in self.allp}

    def g(self, d):
        R, V1 = self.R, self.V1
        s = d[0] + d[1]
        if s <= R - 1:
            return V1
        if s == R:
            return R + 1 + d[0]
        if s == R + 1:
            return R + 1
        return 0

    def g3(self, d):
        t, R = self.t, self.R
        i = d[0]; s = d[0] + d[1]
        return i * (s - 1 <= R) + i * (s <= R) + 2 * (t - i) * (s + 1 <= R)

    def g2(self, d):
        b, R = self.b, self.R
        j = d[1]; s = d[0] + d[1]
        return j * (s - 1 <= R) + (b - j) * (s + 1 <= R)

    def nA_bound(self, A):
        """upper bound on nA for configuration A (dict)"""
        R, V1 = self.R, self.V1
        F = sum(A.get(d, 0) for d in self.le)
        present = [d for d in self.le if A.get(d, 0) > 0]
        dmin = min(d[0] + d[1] for d in present)
        if dmin <= R - 2:
            return 0
        ub = V1
        if dmin == R - 1:
            ub = min(ub, min(V1 - (1 + 2 * d[0] + d[1]) for d in present if d[0] + d[1] == R - 1))
        if dmin == R and F == 1:
            ub = min(ub, V1 - R)
        if F >= 2:
            ub = min(ub, V1 - R - 1)
        return max(ub, 0)

    def feasible(self, A, nA):
        t, b, R = self.t, self.b, self.R
        if A.get((0, 0), 0) > 1:
            return False
        for d, v in A.items():
            if v < 0 or v > self.N[d]:
                return False
        F = sum(A.get(d, 0) for d in self.le)
        if F < 1:
            return False
        if sum(self.g3(d) * A.get(d, 0) for d in self.allp) < 2 * t:
            return False
        if sum(self.g2(d) * A.get(d, 0) for d in self.allp) < b:
            return False
        if nA < 0 or nA > self.nA_bound(A):
            return False
        return True

    def feats(self, A, nA):
        R, V1 = self.R, self.V1
        F = sum(A.get(d, 0) for d in self.le)
        dmin = min(d[0] + d[1] for d in self.le if A.get(d, 0) > 0)
        inA = 1 if dmin == R else 0
        f = [1]
        f += [A.get(d, 0) for d in self.allp]
        f.append(inA * (sum(self.g(d) * A.get(d, 0) for d in self.allp) - V1) - (F - 1) * nA)
        f.append(nA - V1 * inA)
        return f

    def rhs_mu(self):
        return [0] + [self.N[d] for d in self.allp] + [0, 0]


def le_configs(m, Fcap):
    """enumerate dicts over m.le with A00<=1, 1<=F<=Fcap"""
    P = m.le
    def rec(k, rem):
        if k == len(P):
            yield {}
            return
        d = P[k]
        hi = min(rem, m.N[d], 1 if d == (0, 0) else rem)
        for v in range(hi + 1):
            for rest in rec(k + 1, rem - v):
                r = dict(rest)
                if v:
                    r[d] = v
                yield r
    for A in rec(0, Fcap):
        if sum(A.values()) >= 1:
            yield A


def best_r1(m, A, coef):
    """choose counts on distance-(R+1) profiles minimising sum coef[d]*A[d]
    subject to the two neighbour-cover constraints (given the <=R part)."""
    t, b = m.t, m.b
    need3 = 2 * t - sum(m.g3(d) * A.get(d, 0) for d in m.le)
    need2 = b - sum(m.g2(d) * A.get(d, 0) for d in m.le)
    P = m.r1
    best = None
    # variables with negative coef -> set to max N (they only help cover)
    fixed = {d: (m.N[d] if coef[d] < 0 else 0) for d in P}
    n3 = need3 - sum(m.g3(d) * fixed[d] for d in P)
    n2 = need2 - sum(m.g2(d) * fixed[d] for d in P)
    free = [d for d in P if coef[d] >= 0]
    base = sum(coef[d] * fixed[d] for d in P)
    if n3 <= 0 and n2 <= 0:
        return base, fixed
    # small covering IP by enumeration over free vars (bounded by need)
    caps = []
    for d in free:
        c3, c2 = m.g3(d), m.g2(d)
        cap = 0
        if c3 > 0:
            cap = max(cap, -(-max(n3, 0) // c3))
        if c2 > 0:
            cap = max(cap, -(-max(n2, 0) // c2))
        caps.append(min(cap, m.N[d]))
    def rec(k, r3, r2, val, cur):
        nonlocal best
        if best is not None and val >= best[0]:
            return
        if r3 <= 0 and r2 <= 0:
            best = (val, dict(cur))
            return
        if k == len(free):
            return
        d = free[k]
        for v in range(caps[k] + 1):
            cur[d] = v
            rec(k + 1, r3 - m.g3(d) * v, r2 - m.g2(d) * v, val + coef[d] * v, cur)
        cur[d] = 0
    rec(0, n3, n2, base, {})
    if best is None:
        return None
    sol = dict(fixed)
    for d, v in best[1].items():
        sol[d] = v
    return best[0], sol


def solve(t, b, R, Fcap=6, iters=400, verbose=False, fixedM=None):
    m = Model(t, b, R)
    X = 3 ** t * 2 ** b
    LE = list(le_configs(m, Fcap))
    rmu = m.rhs_mu()
    nrow = len(rmu)
    cols, seen = [], set()

    def key(A, nA):
        return (tuple(A.get(d, 0) for d in m.allp), nA)

    def add(A, nA):
        k = key(A, nA)
        if k in seen or not m.feasible(A, nA):
            return False
        seen.add(k); cols.append((dict(A), nA)); return True

    # initial columns: each le-config with minimal / maximal r1 fill, nA at 0 and max
    for A in LE:
        for mode in (0, 1):
            coef = {d: (1.0 if mode == 0 else -1.0) for d in m.r1}
            res = best_r1(m, A, coef)
            if res is None:
                continue
            AA = dict(A); AA.update({d: v for d, v in res[1].items() if v})
            ub = m.nA_bound(AA)
            add(AA, 0); add(AA, ub)
    for it in range(iters):
        h = highspy.Highs(); h.setOptionValue("output_flag", False)
        inf = highspy.kHighsInf
        if fixedM is None:
            h.addVar(-inf, inf); h.changeColCost(0, 1.0); off = 1
        else:
            off = 0
        for _ in cols:
            h.addVar(0.0, inf)
        nart = 2 * nrow
        BIG = 1.0 if fixedM is not None else 1e4
        for k in range(nart):
            h.addVar(0.0, inf); h.changeColCost(off + len(cols) + k, BIG)
        mu_fixed = None if fixedM is None else fixedM / X
        Fm = np.array([m.feats(A, nA) for (A, nA) in cols], dtype=float).T
        for r in range(nrow):
            row = list(Fm[r])
            idx = []; val = []
            if fixedM is None and rmu[r] != 0:
                idx.append(0); val.append(-float(rmu[r]))
            for j, v in enumerate(row):
                if v != 0:
                    idx.append(off + j); val.append(v)
            idx += [off + len(cols) + 2 * r, off + len(cols) + 2 * r + 1]; val += [1.0, -1.0]
            rhs = 1.0 if r == 0 else (0.0 if fixedM is None else mu_fixed * rmu[r])
            h.addRow(rhs, rhs, len(idx), np.array(idx, dtype=np.int32), np.array(val))
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            raise RuntimeError(str(h.getModelStatus()))
        sol = h.getSolution()
        obj = h.getInfo().objective_function_value
        y = list(sol.row_dual)
        added = 0
        # pricing: reduced cost = - sum_r y_r f_r
        idxp = {d: 1 + k for k, d in enumerate(m.allp)}
        yid, ynA = y[nrow - 2], y[nrow - 1]
        for A in LE:
            F = sum(A.values())
            dmin = min(d[0] + d[1] for d in A)
            inA = 1 if dmin == R else 0
            # coefficient of r1 counts in -y.f
            coef = {d: -(y[idxp[d]] + yid * inA * m.g(d)) for d in m.r1}
            res = best_r1(m, A, coef)
            if res is None:
                continue
            AA = dict(A); AA.update({d: v for d, v in res[1].items() if v})
            ub = m.nA_bound(AA)
            cnA = -(-yid * (F - 1) + ynA)   # coefficient of nA in -y.f
            nA = 0 if cnA >= 0 else ub
            f = m.feats(AA, nA)
            rc = -sum(y[r] * f[r] for r in range(nrow))
            if rc < -1e-9:
                if add(AA, nA):
                    added += 1
        artsum = sum(sol.col_value[off + len(cols):])
        if verbose:
            print(it, len(cols), obj if fixedM is not None else obj * X, added, artsum, flush=True)
        if added == 0:
            if fixedM is None and artsum > 1e-9:
                raise RuntimeError("artificials remain %g" % artsum)
            return obj, y, cols, m
    return obj, y, cols, m


if __name__ == "__main__":
    t, b, R = map(int, sys.argv[1:4])
    Fcap = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    obj, y, cols, m = solve(t, b, R, Fcap=Fcap)
    X = 3 ** t * 2 ** b
    print(t, b, R, "LP bound", obj * X)
