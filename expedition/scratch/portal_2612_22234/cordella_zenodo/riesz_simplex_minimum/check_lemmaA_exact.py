# check_lemmaA_exact.py
# Lemma A (Lemma 3 of the note): independent checks.
#  Part 1: exact symbolic derivatives (SymPy), evaluated with mpmath at 50 digits, are compared with
#          formula (8)  -M'' = (1-m)/2 * M^(1-2m) * H  and with the moment expression of (log(-M''))''.
#  Part 2: numerical minimisation of (log(-M''))''/E[y^2] over weights P, values y and m in [0.001, 0.999],
#          with a cancellation-free pair formula, rechecked at 60 digits; proved lower bound: C(m) of (1).
import time
import sympy as sp, mpmath as mp, numpy as np
from scipy.optimize import minimize

def build(n):
    t, m = sp.symbols('t m', positive=True)
    pi = sp.symbols(f'p0:{n}', positive=True); a = sp.symbols(f'a0:{n}', positive=True); z = sp.symbols(f'z0:{n}', real=True)
    L = [a[i] + z[i]*t for i in range(n)]
    N = sum(pi[i]*L[i]**m for i in range(n)); M = N**(1/m)
    M2 = sp.diff(M, t, 2); lg2 = sp.diff(sp.log(-M2), t, 2); M4 = sp.diff(M, t, 4)
    return sp.lambdify((t, m) + pi + a + z, [M, M2, lg2, M4], 'mpmath')

def part1(seed=2026, trials=400):
    mp.mp.dps = 50
    rng = np.random.default_rng(seed)
    for n in (2, 3, 4):
        f = build(n); e1 = e2 = mp.mpf(0); minratio = mp.inf; maxM4 = -mp.inf
        for _ in range(trials):
            m = mp.mpf(float(rng.uniform(0.02, 0.98)))
            pi = [mp.mpf(float(v)) for v in rng.dirichlet(np.ones(n))]
            a = [mp.mpf(float(v)) for v in np.exp(rng.normal(0, 1, n))]
            z = [mp.mpf(float(v)) for v in rng.normal(0, 1, n)]
            lo = max([-ai/zi for ai, zi in zip(a, z) if zi > 0] + [mp.mpf(-20)])
            hi = min([-ai/zi for ai, zi in zip(a, z) if zi < 0] + [mp.mpf(20)])
            t = lo + (hi-lo)*mp.mpf(float(rng.uniform(0.03, 0.97)))
            M, M2, lg2, M4 = f(t, m, *pi, *a, *z)
            L = [ai+zi*t for ai, zi in zip(a, z)]; N = mp.fsum(p*l**m for p, l in zip(pi, L))
            P = [p*l**m/N for p, l in zip(pi, L)]; y = [zi/l for zi, l in zip(z, L)]
            mk = lambda k: mp.fsum(Pi*yi**k for Pi, yi in zip(P, y))
            m1, m2, m3, m4 = mk(1), mk(2), mk(3), mk(4); s2 = m2-m1**2
            H = mp.fsum(pi[i]*pi[j]*(z[i]*a[j]-z[j]*a[i])**2*(L[i]*L[j])**(m-2) for i in range(n) for j in range(n))
            e1 = max(e1, abs(-M2 - (1-m)/2*M**(1-2*m)*H)/abs(M2))
            pred = (1-2*m)*(-(1-m)*m2 - m*m1**2) + (2-m)*(m4+m2**2-2*m1*m3)/s2 + (2-m)**2*((m4-m2**2)/s2 - ((m3-m1*m2)/s2)**2)
            e2 = max(e2, abs(lg2-pred)/abs(pred))
            minratio = min(minratio, lg2/m2); maxM4 = max(maxM4, M4/abs(M2))
        print(f"k={n}: rel.err of formula (8) = {mp.nstr(e1,3)}; rel.err of moment formula for (log(-M2))_tt = {mp.nstr(e2,3)}; "
              f"min (log(-M2))_tt/E[y^2] = {mp.nstr(minratio,6)}; max M4/|M2| = {mp.nstr(maxM4,4)}", flush=True)

def unpack(theta, n):
    m = 0.001 + 0.998/(1+np.exp(-np.clip(theta[0], -30, 30)))
    w = np.exp(np.clip(theta[1:1+n], -12, 12)); P = w/w.sum(); y = np.clip(theta[1+n:1+2*n], -1e3, 1e3)
    return m, P, y

def margin_pairs(theta, n):
    m, P, y = unpack(theta, n)
    m1 = (P*y).sum(); m2 = (P*y*y).sum()
    D = (y[:, None]-y[None, :])**2; h = P[:, None]*P[None, :]*D; Hs = h.sum()
    if Hs <= 0 or m2 <= 0: return 1e3
    h = h/Hs; Sq = y[:, None]**2+y[None, :]**2; Sm = y[:, None]+y[None, :]
    Eh = (h*Sq).sum(); mu = (h*Sm).sum(); Vh = (h*(Sm-mu)**2).sum()
    return ((1-2*m)*(-(1-m)*m2-m*m1*m1) + (2-m)*Eh + (2-m)**2*Vh)/m2

def margin_mp(theta, n):
    m, P, y = unpack(theta, n); m = mp.mpf(float(m)); P = [mp.mpf(float(v)) for v in P]; s = mp.fsum(P); P = [p/s for p in P]
    y = [mp.mpf(float(v)) for v in y]
    m1 = mp.fsum(p*v for p, v in zip(P, y)); m2 = mp.fsum(p*v*v for p, v in zip(P, y))
    Hs = mp.fsum(P[i]*P[j]*(y[i]-y[j])**2 for i in range(n) for j in range(n))
    Eh = mp.fsum(P[i]*P[j]*(y[i]-y[j])**2*(y[i]**2+y[j]**2) for i in range(n) for j in range(n))/Hs
    mu = mp.fsum(P[i]*P[j]*(y[i]-y[j])**2*(y[i]+y[j]) for i in range(n) for j in range(n))/Hs
    Vh = mp.fsum(P[i]*P[j]*(y[i]-y[j])**2*(y[i]+y[j]-mu)**2 for i in range(n) for j in range(n))/Hs
    return ((1-2*m)*(-(1-m)*m2-m*m1**2) + (2-m)*Eh + (2-m)**2*Vh)/m2, m

def part2(seed=77, starts=150):
    mp.mp.dps = 60
    rng = np.random.default_rng(seed)
    for n in (2, 3, 4, 5, 6):
        b = np.inf; arg = None
        for k in range(starts):
            x0 = np.concatenate([[rng.normal(0, 3)], rng.normal(0, 3, n), rng.normal(0, 1, n)*np.exp(rng.normal(0, 1.5))])
            r = minimize(margin_pairs, x0, args=(n,), method='Nelder-Mead', options={'xatol': 1e-9, 'fatol': 1e-12, 'maxiter': 4000})
            if r.fun < b: b, arg = r.fun, r.x
        v, m = margin_mp(arg, n); C = (2-m)-max(1-2*m, 0)
        print(f"k={n}: smallest (log(-M2))_tt/E[y^2] found = {b:.8f} (60 digits: {mp.nstr(v,10)}) at m = {mp.nstr(m,5)}; "
              f"proved bound C(m) = {mp.nstr(C,6)}; found - bound = {mp.nstr(v-C,4)}", flush=True)

if __name__ == '__main__':
    t0 = time.time(); part1(); part2(); print(f"done in {time.time()-t0:.0f} s")
