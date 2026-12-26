# search_minima_simplex.py
# Direct search for critical points of V = sum_i zeta_i |x - p_i|^(-2 alpha) for n positive charges at the
# vertices of a random simplex in R^(n-1) (n = 4 and n = 5), by multi-start Newton iteration; counts the local
# minima found.  Charges are chosen so that a random interior point is an equilibrium.  Double precision; the
# counts of critical points are not rigorously certified.
import time
import numpy as np
from scipy.optimize import root

def grad_hess(x, P, z, al):
    d = x - P; rho = (d**2).sum(1)
    g = ((-2*al*z*rho**(-al-1))[:, None]*d).sum(0)
    H = np.einsum('i,ia,ib->ab', 4*al*(al+1)*z*rho**(-al-2), d, d) - 2*al*(z*rho**(-al-1)).sum()*np.eye(P.shape[1])
    return g, H

def count(rng, n, nconf, nstart):
    d = n-1; res = {}; done = 0; maxmin = 0; minima_alpha = []
    while done < nconf:
        P = rng.normal(0, 1, (n, d))
        if abs(np.linalg.det(P[1:]-P[0])) < 0.05: continue
        al = np.exp(rng.uniform(np.log(0.1), np.log(8)))
        b = rng.dirichlet(np.ones(n)); x0 = b@P; z = b*((x0-P)**2).sum(1)**(al+1); z /= z.max()
        sols = []
        for _ in range(nstart):
            xs = rng.dirichlet(np.ones(n)*rng.choice([0.5, 1, 3]))@P
            s = root(lambda x: grad_hess(x, P, z, al)[0], xs, jac=lambda x: grad_hess(x, P, z, al)[1], tol=1e-13)
            if not s.success: continue
            g, H = grad_hess(s.x, P, z, al)
            lam = np.linalg.solve(np.vstack([P.T, np.ones(n)]), np.append(s.x, 1.0))
            if lam.min() <= 1e-9 or np.linalg.norm(g) > 1e-8*np.abs(H).max(): continue
            if not any(np.linalg.norm(s.x-q[0]) < 1e-6 for q in sols):
                sols.append((s.x, np.linalg.eigvalsh(H)))
        nmin = sum(1 for _, e in sols if e[0] > 0)
        if nmin: minima_alpha.append(al)
        key = (len(sols), nmin); res[key] = res.get(key, 0)+1; done += 1; maxmin = max(maxmin, nmin)
    return res, maxmin, minima_alpha

if __name__ == '__main__':
    rng = np.random.default_rng(123); t0 = time.time()
    for n, nconf, nstart in [(4, 400, 150), (5, 150, 200)]:
        res, maxmin, ma = count(rng, n, nconf, nstart)
        thr = (n-3)/2
        print(f"n={n} charges in R^{n-1}: {nconf} configurations; largest number of local minima found = {maxmin}; "
              f"(critical points found, minima): count = {dict(sorted(res.items()))}; "
              f"smallest alpha with a minimum = {min(ma) if ma else None} (threshold (n-3)/2 = {thr})  [{time.time()-t0:.0f} s]", flush=True)
