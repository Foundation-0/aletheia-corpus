#!/usr/bin/env python3
"""explore_f4_global.py -- NON-CERTIFYING floating-point exploration.

Maximises Q_n(A,B,C) with C = diag(1,0,-1) fixed over ALL (A,B) in M_spin1^2, using two
independent optimisers:
  R: Riemannian Polak-Ribiere CG whose steps are genuine f4 exponentials
     A <- exp(sum c_i D_i) A, B <- exp(sum c'_i D_i) B  (52-dim f4 in each slot);
  F: L-BFGS on arbitrary A,B in R^27 for the scale-free frame functional
     8 Q/(V(A)V(B)V(C)), V = Vandermonde of the spectrum (equals Q_n after resetting the
     spectrum to (1,0,-1) in the same frame).
Nothing here is used by the verifier or by the proof.

Diagnostics.  "Attained the value" (|best - 4/27| <= VALUE_TOL) and "the optimiser reported
convergence" are different statements and are recorded separately:
  * every L-BFGS-B call records its success flag, status and message;
  * every Riemannian run records why it stopped and its gradient norm RECOMPUTED at the
    returned point, and is counted as converged only if that norm is <= GRAD_TOL.
No statement of universal optimiser convergence is made.
Run (CPU only, needs numpy and scipy): python3 -I -B explore_f4_global.py
"""
import json
import multiprocessing as mp
import os
for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[_k] = "1"
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize

BOUND = 4 / 27
GRAD_TOL = 1e-11
VALUE_TOL = 1e-9


def cd(n, i, j):
    if n == 1:
        return 1, 0
    h = n // 2
    cs = -1
    if i < h and j < h:
        return cd(h, i, j)
    if i < h:
        s, k = cd(h, j - h, i)
        return s, k + h
    if j < h:
        s, k = cd(h, i - h, j)
        return (s if j == 0 else cs * s), k + h
    s, k = cd(h, j - h, i - h)
    return (-s if j == h else s), k


OFF = {1: 3, 2: 11, 3: 19}      # x1 = X23, x2 = X31, x3 = X12
ADJ = {1: (1, 2), 2: (2, 0), 3: (0, 1)}


def structure():
    t = np.zeros((27, 27, 27))
    for i in range(3):
        t[i, i, i] = 1
    for s in OFF:
        for e in range(8):
            u = OFF[s] + e
            for d in ADJ[s]:
                t[d, u, u] += .5
                t[u, d, u] += .5
                t[u, u, d] += 1
    for a, b, c in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        for i in range(8):
            for j in range(8):
                s, k = cd(8, i, j)
                s = s if k == 0 else -s
                t[OFF[a] + i, OFF[b] + j, OFF[c] + k] += s / 2
                t[OFF[b] + j, OFF[a] + i, OFF[c] + k] += s / 2
    return t


JT = structure()
JF = JT.reshape(729, 27)
G = np.array([1.] * 3 + [2.] * 24)
ONE = np.array([1.] * 3 + [0.] * 24)
C0 = np.zeros(27)
C0[0], C0[2] = 1, -1


def jp(x, y):
    return np.outer(x, y).ravel() @ JF


def ip(x, y):
    return (x * G) @ y


def U(x, y):
    return 2 * jp(x, jp(x, y)) - jp(jp(x, x), y)


def Q(a, b, c):
    w = U(c, jp(a, b))
    return ip(c, U(b, U(a, w)) - U(a, U(b, w)))


def grad3(a, b, c):
    """trace-form gradient of Q in its third slot (other slots: cyclic S3 symmetry)."""
    def m(t):
        return U(b, U(a, t)) - U(a, U(b, t))
    w = jp(a, b)
    z = -m(c)
    return m(U(c, w)) + 2 * jp(z, jp(c, w)) + 2 * jp(jp(c, z), w) - 2 * jp(c, jp(z, w))


LM = [JT[a].T for a in range(27)]


def bra(a, b):
    return LM[a] @ LM[b] - LM[b] @ LM[a]


DS = np.array([bra(0, 19 + i) * 2 for i in range(8)] + [bra(1, 3 + i) * 2 for i in range(8)]
              + [bra(2, 11 + i) * 2 for i in range(8)]
              + [bra(3 + i, 3 + j) for i in range(8) for j in range(i)])


def disc(a):
    a = a - ONE * a[:3].sum() / 3
    a2 = jp(a, a)
    p2, p3 = ip(a, a), ip(a2, a)
    return p2 ** 3 / 2 - 3 * p3 ** 2, 3 * p2 ** 2 * a - 18 * p3 * (a2 - ONE * p2 / 3)


def spin1(a):
    a = a - ONE * a[:3].sum() / 3
    a2 = jp(a, a)
    p2, p3 = ip(a, a), ip(a2, a)
    r = np.sort(np.roots([1, 0, -p2 / 2, -p3 / 3]).real)

    def proj(i):
        o = [r[j] for j in range(3) if j != i]
        return (a2 - (o[0] + o[1]) * a + o[0] * o[1] * ONE) / ((r[i] - o[0]) * (r[i] - o[1]))
    return proj(2) - proj(0)


def f4_rand(rng, scale=1.0):
    return expm(np.tensordot(rng.normal(size=52) * scale, DS, 1))


def haar_like(rng):
    v = C0
    for _ in range(6):
        v = f4_rand(rng, 1.5) @ v
    return v


def family(rng):
    def sph(k):
        v = rng.normal(size=k)
        return v / np.linalg.norm(v)
    a, b, c = sph(2), sph(2), sph(3)
    A, B, C = np.zeros(27), np.zeros(27), np.zeros(27)
    A[19 + 1], A[3] = a
    B[19 + 2], B[11] = b
    C[3 + 4], C[11 + 2], C[19] = c
    return A, B, C


def to_c0(A, B, C):
    """move C to C0 by an f4 flow (Riemannian ascent of <gC, C0>, whose max value is 2)."""
    rng = np.random.default_rng(5)
    for _ in range(4000):
        g = np.array([ip(d @ C, C0) for d in DS])
        if ip(C, C0) > 2 - 1e-13:
            break
        if np.linalg.norm(g) < 1e-9:
            g = rng.normal(size=52)
        E = expm(np.tensordot(.25 * g, DS, 1))
        A, B, C = E @ A, E @ B, E @ C
    return A, B, float(ip(C, C0))


def start(kind, rng):
    if kind == "haar_f4_chain":
        return haar_like(rng), haar_like(rng)
    if kind == "peirce_mixed_diag":
        out = []
        for _ in range(2):
            v = rng.normal(size=27)
            v[:3] *= 6
            out.append(spin1(v))
        return tuple(out)
    if kind == "family7_perturbed":
        A, B, err = to_c0(*family(rng))
        return f4_rand(rng, .05) @ A, f4_rand(rng, .05) @ B
    if kind == "quaternion_boundary_escape":
        out = []
        for _ in range(2):
            v = rng.normal(size=27)
            for s in OFF.values():
                v[s + 4:s + 8] = 0
            out.append(f4_rand(rng, 1e-2) @ spin1(v))
        return tuple(out)
    raise ValueError(kind)


def f4_grad(A, B):
    return np.r_[(DS @ A) @ (G * grad3(B, C0, A)), (DS @ B) @ (G * grad3(C0, A, B))]


def rcg(A, B, iters=1500, tol=GRAD_TOL):
    f, step, gprev, dprev = Q(A, B, C0), 1.0, None, None
    why = "iteration_limit"
    for _ in range(iters):
        g = f4_grad(A, B)
        n2 = g @ g
        if n2 < tol ** 2:
            why = "gradient_tolerance"
            break
        d = g if gprev is None else g + max(0., g @ (g - gprev) / (gprev @ gprev)) * dprev
        if d @ g <= 0:
            d = g
        t = step * 2
        while True:
            A1 = expm(np.tensordot(t * d[:52], DS, 1)) @ A
            B1 = expm(np.tensordot(t * d[52:], DS, 1)) @ B
            f1 = Q(A1, B1, C0)
            if f1 >= f + 1e-4 * t * (d @ g) or t < 1e-14:
                break
            t /= 2
        if t < 1e-14:
            why = "line_search_stalled"
            break
        A, B, f, step, gprev, dprev = A1, B1, f1, t, g, d
    return f, A, B, float(np.linalg.norm(f4_grad(A, B))), why


def spin1_defect(X):
    return float(max(abs(X[:3].sum()), np.abs(jp(X, jp(X, X)) - X).max()))


def run_r(arg):
    kind, seed = arg
    rng = np.random.default_rng([63, seed])
    A, B = start(kind, rng)
    f0 = Q(A, B, C0)
    f, A, B, gn, why = rcg(A, B)
    hops = 0
    best = (f, A, B, gn, why)
    for amp in (.3, 1.0):                         # basin hopping kicks
        r = rcg(f4_rand(rng, amp) @ best[1], f4_rand(rng, amp) @ best[2])
        hops += 1
        if r[0] > best[0]:
            best = r
    return dict(kind=kind, seed=seed, start=float(f0), first_basin=float(f), best=float(best[0]),
                gradnorm=best[3], stop_reason=best[4], converged=best[3] <= GRAD_TOL, hops=hops, spin1_defect=max(spin1_defect(best[1]), spin1_defect(best[2])))


def run_f(seed):
    rng = np.random.default_rng([64, seed])

    def obj(v):
        a, b = v[:27], v[27:]
        q = Q(a, b, C0)
        (da, ga), (db, gb), (dc, _) = disc(a), disc(b), disc(C0)
        s = 8 / np.sqrt(da * db * dc)
        f = q * s
        return -f, -np.r_[(grad3(b, C0, a) * s - f * ga / (2 * da)) * G, (grad3(C0, a, b) * s - f * gb / (2 * db)) * G]
    v, calls = rng.normal(size=54), []
    for _ in range(6):
        r = minimize(obj, v, jac=True, method="L-BFGS-B", options=dict(maxiter=3000, ftol=1e-15, gtol=1e-11, maxcor=30))
        calls.append((bool(r.success), int(r.status), str(r.message)))
        v = np.r_[spin1(r.x[:27]), spin1(r.x[27:])]
    return dict(value=float(Q(v[:27], v[27:], C0)), calls=calls)


if __name__ == "__main__":
    kinds = ["haar_f4_chain", "peirce_mixed_diag", "family7_perturbed", "quaternion_boundary_escape"]
    jobs = [(k, 100 * i + s) for i, k in enumerate(kinds) for s in range(24)]
    with mp.Pool(max(1, (os.cpu_count() or 2) - 4)) as pool:
        R = pool.map(run_r, jobs, chunksize=1)
        LR = pool.map(run_f, range(400), chunksize=4)
    L = [x["value"] for x in LR]
    calls = [c for x in LR for c in x["calls"]]
    allv = [r["best"] for r in R] + L

    def count(xs):
        xs = list(xs)
        return {k: xs.count(k) for k in sorted(set(xs))}
    out = dict(status="EXPLORATION ONLY (float, non-certifying)", bound=BOUND, value_tol=VALUE_TOL, grad_tol=GRAD_TOL,
               f4_basis_rank=int(np.linalg.matrix_rank(DS.reshape(52, -1))),
               riemannian_f4_exp_runs=R,
               riemannian_summary=dict(
                   n=len(R), n_value_within_tol=sum(abs(r["best"] - BOUND) <= VALUE_TOL for r in R),
                   n_first_basin_within_tol=sum(abs(r["first_basin"] - BOUND) <= VALUE_TOL for r in R),
                   max_abs_error_best=max(abs(r["best"] - BOUND) for r in R),
                   max_abs_error_first_basin=max(abs(r["first_basin"] - BOUND) for r in R),
                   n_gradient_converged=sum(r["converged"] for r in R),
                   n_gradient_above_tol=sum(not r["converged"] for r in R),
                   max_final_gradnorm=max(r["gradnorm"] for r in R),
                   stop_reasons=count(r["stop_reason"] for r in R)),
               per_kind={k: dict(n=sum(r["kind"] == k for r in R),
                                 min_best=min(r["best"] for r in R if r["kind"] == k),
                                 max_best=max(r["best"] for r in R if r["kind"] == k),
                                 min_first_basin=min(r["first_basin"] for r in R if r["kind"] == k)) for k in kinds},
               lbfgs_frame_runs=dict(n=len(L), min=min(L), max=max(L),
                                     n_value_within_tol=sum(abs(x - BOUND) <= VALUE_TOL for x in L),
                                     n_calls=len(calls), n_calls_success=sum(c[0] for c in calls),
                                     n_calls_not_success=sum(not c[0] for c in calls),
                                     n_runs_last_call_success=sum(x["calls"][-1][0] for x in LR),
                                     call_messages=count("status %d: %s" % (c[1], c[2]) for c in calls)),
               max_over_all=max(allv), max_minus_bound=max(allv) - BOUND,
               any_exceeds_bound_by_value_tol=any(x > BOUND + VALUE_TOL for x in allv),
               interpretation="All counts concern values reached from finitely many starts.  Calls without a success "
                              "flag and runs above grad_tol are NOT counted as converged.  None of this is evidence "
                              "used in the proof.")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "EXPLORE_F4_GLOBAL_SUMMARY.json"), "w") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    out.pop("riemannian_f4_exp_runs")
    print(json.dumps(out, indent=1))
    raise SystemExit(1 if out["any_exceeds_bound_by_value_tol"] else 0)
