# search_three_charges.py
# Direct numerical search for two local minima of V (three positive charges), i.e. for non-injectivity of the
# charge map x -> (log zeta1/zeta3, log zeta2/zeta3), zeta_i = beta_i rho_i^(alpha+1), on the region of minima
# {2(alpha+1) s_min(S) > 1}.  The image of a fine barycentric grid is tested for overlaps.
#  Part 1: 13 x 12 triangle shapes x 11 exponents (1716 configurations), grid n = 140.  "Non-local" overlaps
#          (between grid triangles far apart) would signal two minima.  Overlaps between neighbouring grid
#          triangles occur near the fold curve, where the piecewise-linear image is inaccurate; a sample of them
#          is checked by solving for all preimages with a root finder.
#  Part 2: 1236 random configurations (thin and obtuse triangles, alpha in [0.01, 200]), grid n = 200.
# Double precision; this is evidence, not proof.
import time
import numpy as np
from scipy.spatial import cKDTree
from scipy.optimize import root

def setup(P, n):
    idx = np.array([(i, j) for i in range(n+1) for j in range(n+1-i)])
    B = np.column_stack([idx[:, 0], idx[:, 1], n-idx[:, 0]-idx[:, 1]])/n
    return idx, B, B@P

def fields(B, X, P, alpha):
    d = X[:, None, :]-P[None, :, :]; rho = (d**2).sum(-1)
    with np.errstate(divide='ignore', invalid='ignore'):
        u = d/np.sqrt(rho)[..., None]
        S = np.einsum('ni,nia,nib->nab', B, u, u)
        tr = S[:, 0, 0]+S[:, 1, 1]; det = S[:, 0, 0]*S[:, 1, 1]-S[:, 0, 1]**2
        smin = tr/2-np.sqrt(np.maximum(tr**2/4-det, 0))
        logz = np.log(B)+(alpha+1)*np.log(rho)
        F = np.column_stack([logz[:, 0]-logz[:, 2], logz[:, 1]-logz[:, 2]])
    return smin, F

def overlaps(P, alpha, n=140):
    idx, B, X = setup(P, n); smin, F = fields(B, X, P, alpha)
    M = (smin > 1/(2*alpha+2)) & np.all(B > 0, 1)
    key = {tuple(t): k for k, t in enumerate(idx)}
    tris = []
    for (i, j) in idx:
        if (i+1, j) in key and (i, j+1) in key:
            tris.append((key[(i, j)], key[(i+1, j)], key[(i, j+1)]))
            if (i+1, j+1) in key: tris.append((key[(i+1, j)], key[(i+1, j+1)], key[(i, j+1)]))
    T = np.array(tris); T = T[M[T].all(1)]
    if len(T) == 0: return T, X, np.zeros((0, 2)), []
    A = F[T[:, 0]]; Bv = F[T[:, 1]]; C = F[T[:, 2]]; cen = (A+Bv+C)/3
    tree = cKDTree(cen)
    r = np.max(np.stack([np.linalg.norm(A-cen, axis=1), np.linalg.norm(Bv-cen, axis=1), np.linalg.norm(C-cen, axis=1)]), 0)
    out = []
    for t, c in enumerate(tree.query_ball_point(cen, r)):
        c = np.array(c); c = c[c != t]
        if len(c) == 0: continue
        p = cen[c]; a, b_, cc = A[t], Bv[t], C[t]; v0 = b_-a; v1 = cc-a; v2 = p-a
        den = v0[0]*v1[1]-v0[1]*v1[0]
        l1 = (v2[:, 0]*v1[1]-v2[:, 1]*v1[0])/den; l2 = (v0[0]*v2[:, 1]-v0[1]*v2[:, 0])/den
        ins = (l1 > 1e-9) & (l2 > 1e-9) & (l1+l2 < 1-1e-9)
        for j in c[ins]: out.append((t, j))
    return T, X, cen, out

def nonlocal_pairs(P, T, X, out, n, sep=6):
    h = np.linalg.norm(P[1]-P[0])/n; xc = X[T].mean(1) if len(T) else None
    return [(t, j) for (t, j) in out if np.linalg.norm(xc[t]-xc[j]) > sep*h*max(1, np.linalg.norm(P[2]-P[0]))]

def Fx(x, P, alpha):
    Tm = np.array([[P[0, 0]-P[2, 0], P[1, 0]-P[2, 0]], [P[0, 1]-P[2, 1], P[1, 1]-P[2, 1]]])
    l = np.linalg.solve(Tm, x-P[2]); B = np.array([l[0], l[1], 1-l.sum()])
    rho = ((x-P)**2).sum(1); lz = np.log(B)+(alpha+1)*np.log(rho)
    return np.array([lz[0]-lz[2], lz[1]-lz[2]]), B

def smin_x(x, P, alpha):
    _, B = Fx(x, P, alpha); d = x-P; u = d/np.linalg.norm(d, axis=1)[:, None]
    return np.linalg.eigvalsh(np.einsum('i,ia,ib->ab', B, u, u))[0]

def local_preimages(zeta, P, alpha, xc, rad, nseed=200, seed=0):
    rng = np.random.default_rng(seed); sols = []
    def g(x):
        with np.errstate(all='ignore'):
            v, Bc = Fx(x, P, alpha)
        if np.any(Bc <= 0) or not np.all(np.isfinite(v)): return np.array([1e3, 1e3])
        return v-zeta
    for _ in range(nseed):
        x0 = xc+rad*rng.uniform(-1, 1, 2)
        with np.errstate(all='ignore'):
            s = root(g, x0, method='hybr', tol=1e-14)
        if s.success and np.linalg.norm(g(s.x)) < 1e-11:
            if not any(np.linalg.norm(s.x-q) < 1e-8 for q in sols): sols.append(s.x)
    return sols

if __name__ == '__main__':
    t0 = time.time()
    alphas = [0.05, 0.15, 0.3, 0.5, 0.8, 1.2, 2, 3.5, 6, 10, 20]
    nconf = 0; nonloc = 0; flagged = []
    for a in np.linspace(0.02, 0.5, 13):
        bmax = np.sqrt(1-(1-a)**2)
        for b in np.linspace(0.03, bmax, 12):
            P = np.array([[0, 0], [1, 0], [a, b]])
            for al in alphas:
                T, X, cen, out = overlaps(P, al, 140); nconf += 1
                if out:
                    flagged.append((a, b, al))
                    if nonlocal_pairs(P, T, X, out, 140): nonloc += 1
    print(f"Part 1: {nconf} configurations; with non-local overlaps: {nonloc}; with local (near-fold) overlaps: {len(flagged)}  [{time.time()-t0:.0f} s]", flush=True)
    checked = 0; worst = 0
    for (a, b, al) in flagged[::4]:
        P = np.array([[0, 0], [1, 0], [a, b]])
        T, X, cen, out = overlaps(P, al, 140)
        for (t, j) in out[:2]:
            xc = X[T[t]].mean(0)
            sols = local_preimages(cen[j], P, al, xc, 0.05*b)
            mins = [s for s in sols if smin_x(s, P, al) > 1/(2*al+2)]
            checked += 1; worst = max(worst, len(mins))
    print(f"        local overlaps checked by root finding: {checked}; largest number of minima with the same charges: {worst}  [{time.time()-t0:.0f} s]", flush=True)
    rng = np.random.default_rng(7); surv = 0; N = 1236
    for _ in range(N):
        a = rng.uniform(0, 0.5); bmax = np.sqrt(1-(1-a)**2)
        b = bmax*np.exp(rng.uniform(np.log(0.01), 0))
        al = np.exp(rng.uniform(np.log(0.01), np.log(200)))
        P = np.array([[0, 0], [1, 0], [a, b]])
        T, X, cen, out = overlaps(P, al, 200)
        if out and nonlocal_pairs(P, T, X, out, 200): surv += 1
    print(f"Part 2: {N} random configurations; with non-local overlaps: {surv}  [{time.time()-t0:.0f} s]", flush=True)
