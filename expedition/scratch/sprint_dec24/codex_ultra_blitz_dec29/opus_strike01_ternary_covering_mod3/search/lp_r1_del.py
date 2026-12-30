"""R=1 configuration LP + Delsarte (product Krawtchouk) inequalities on the
inner distribution, at fixed M (feasibility).  SEARCH ONLY (floats).

Extra variables beta_d >= 0 for far profiles d=(i,j), i+j>=3:
   beta_d = (1/|H|) #{(c,c') in C^2 : profile(c,c') = d}
Near profiles come from codeword-centred configurations:
   (1/|H|) #{(c,c'): profile (1,0)} = E[a*u], (0,1): E[a*w], (2,0): E[a*c20] ...
Rows (all multiplied by 1/|H|):
   Delsarte  : sum_d K_kl(d) * pairs_d >= 0   for every (k,l) != (0,0)
   Normalise : sum_d pairs_d = mu^2 |H|        (pairs_0 = mu)
"""
import sys
from math import comb
import numpy as np
import highspy
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from lp_r1 import features, feasible, discrete_parts, rhs_mu, best_c


def kraw(n, q, k, x):
    if x < 0 or x > n:
        return 0
    return sum((-1) ** s * (q - 1) ** (k - s) * comb(x, s) * comb(n - x, k - s)
               for s in range(k + 1))


NEAR = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def near_counts(cfg):
    a, n0, n1, n2, w, c20, c11, c02 = cfg
    u = n1 + 2 * n2
    return [a * u, a * w, a * c20, a * c11, a * c02]


def build_rows(t, b, M):
    X = 3 ** t * 2 ** b
    mu = M / X
    far = [(i, j) for i in range(t + 1) for j in range(b + 1) if i + j >= 3]
    kl = [(k, l) for k in range(t + 1) for l in range(b + 1) if (k, l) != (0, 0)]
    return X, mu, far, kl


def column(t, b, cfg, kl):
    f = features(t, b, cfg)  # 10 equality rows
    nc = near_counts(cfg)
    dels = []
    for (k, l) in kl:
        s = sum(kraw(t, 3, k, i) * kraw(b, 2, l, j) * nc[r] for r, (i, j) in enumerate(NEAR))
        dels.append(s)
    norm = sum(nc)
    return f, dels, norm


def check(t, b, M, iters=300, verbose=False, use_del=True):
    X, mu, far, kl = build_rows(t, b, M)
    if not use_del:
        kl = []
    mc = rhs_mu(t, b)
    eq_rhs = [1.0] + [mu * c for c in mc[1:]]
    # rows: 10 equality, len(kl) Delsarte (>= -K(0)*mu), 1 normalisation (= mu^2 X - mu)
    cols, seen = [], set()
    for d in discrete_parts(t, b):
        a, n0, n1, n2, w = d
        N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
        for c20 in sorted({0, n0, N20}):
            for c11 in sorted({0, N11, max(0, 2 * n0), max(0, b - w)}):
                for c02 in sorted({0, -(-(b - w) // 2), N02}):
                    cfg = (a, n0, n1, n2, w, c20, c11, c02)
                    if feasible(t, b, cfg) and cfg not in seen:
                        seen.add(cfg); cols.append(cfg)
    nE, nD = 10, len(kl)
    for it in range(iters):
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        inf = highspy.kHighsInf
        ncol = len(cols) + len(far)
        # phase 1: artificial s+ s- on equality rows and normalisation, s on Delsarte
        nart = 2 * (nE + 1) + nD
        for _ in range(ncol):
            h.addVar(0.0, inf)
        for k in range(nart):
            h.addVar(0.0, inf)
            h.changeColCost(ncol + k, 1.0)
        Acols = []
        for cfg in cols:
            f, dels, norm = column(t, b, cfg, kl)
            Acols.append(f + dels + [norm])
        for (i, j) in far:
            dels = [kraw(t, 3, k, i) * kraw(b, 2, l, j) for (k, l) in kl]
            Acols.append([0] * nE + dels + [1])
        A = np.array(Acols, dtype=float).T  # rows x ncol
        nrow = nE + nD + 1
        art = np.zeros((nrow, nart))
        for r in range(nE):
            art[r, 2 * r] = 1; art[r, 2 * r + 1] = -1
        art[nE + nD, 2 * nE] = 1; art[nE + nD, 2 * nE + 1] = -1
        for r in range(nD):
            art[nE + r, 2 * (nE + 1) + r] = 1
        Afull = np.hstack([A, art])
        for r in range(nrow):
            idx = np.nonzero(Afull[r])[0]
            if r < nE:
                lo = hi = eq_rhs[r]
            elif r < nE + nD:
                k, l = kl[r - nE]
                lo, hi = -kraw(t, 3, k, 0) * kraw(b, 2, l, 0) * mu, inf
            else:
                lo = hi = mu * mu * X - mu
            h.addRow(lo, hi, len(idx), idx.astype(np.int32), Afull[r, idx])
        h.run()
        sol = h.getSolution()
        obj = h.getInfo().objective_function_value
        y = list(sol.row_dual)
        # pricing for config columns: reduced cost = - y . col
        added = 0
        yE, yD, yN = y[:nE], y[nE:nE + nD], y[-1]
        for d in discrete_parts(t, b):
            a, n0, n1, n2, w = d
            # effective coefficient vector on the 10 features + near counts
            # Delsarte/normalisation enter through near counts (a * c_delta)
            coefnear = [-(sum(yD[r] * kraw(t, 3, k, i) * kraw(b, 2, l, j)
                              for r, (k, l) in enumerate(kl)) + yN) for (i, j) in NEAR]
            negE = [-v for v in yE]
            # c-dependent coefficients
            # features: c20 idx4, c11 idx5, c02 idx6, quadratic idx7 has -2a per c
            k20 = negE[4] - 2 * a * negE[7] + a * coefnear[2]
            k11 = negE[5] - 2 * a * negE[7] + a * coefnear[3]
            k02 = negE[6] - 2 * a * negE[7] + a * coefnear[4]
            base_cfg = (a, n0, n1, n2, w, 0, 0, 0)
            fb = features(t, b, base_cfg)
            u = n1 + 2 * n2
            val0 = sum(negE[r] * fb[r] for r in range(nE)) + a * (coefnear[0] * u + coefnear[1] * w)
            N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
            best = None
            for c11 in range(N11 + 1):
                if a == 0:
                    lo20 = max(0, -(-(2 * n0 - c11) // 2)); lo02 = max(0, -(-(b - w - c11) // 2))
                else:
                    lo20 = lo02 = 0
                if lo20 > N20 or lo02 > N02:
                    continue
                c20 = lo20 if k20 >= 0 else N20
                c02 = lo02 if k02 >= 0 else N02
                v = k20 * c20 + k11 * c11 + k02 * c02
                if best is None or v < best[0]:
                    best = (v, c20, c11, c02)
            if best is None:
                continue
            if val0 + best[0] < -1e-9:
                cfg = (a, n0, n1, n2, w, best[1], best[2], best[3])
                assert feasible(t, b, cfg)
                if cfg not in seen:
                    seen.add(cfg); cols.append(cfg); added += 1
        if verbose:
            print(it, len(cols), obj, added, flush=True)
        if added == 0:
            return obj, y, cols
    return obj, y, cols


if __name__ == "__main__":
    t, b, M = map(int, sys.argv[1:4])
    obj, y, cols = check(t, b, M, verbose=False)
    print(t, b, M, "phase1 infeasibility", obj, "INFEASIBLE" if obj > 1e-7 else "feasible")
