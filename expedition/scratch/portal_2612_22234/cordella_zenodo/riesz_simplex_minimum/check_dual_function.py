# check_dual_function.py  (formerly verifica_maxwell3.py; comments below are in Italian)
# Checks at 40 digits (mpmath): (i) Lemma A by finite differences: (log(-M''))'' >= E[y^2] and M'''' < 0;
# (ii) critical points and Hessian formula (4) of the dual function phi for n = 3, 4, 5.
# verifica_maxwell3.py - controlli numerici (mpmath, 40 cifre) dei passi della dimostrazione:
#  'al piu un minimo locale non degenere per n cariche positive ai vertici di un simplesso in R^(n-1)'.
#  Passo 1: x equilibrio di V  <=>  beta(x) punto critico di phi = log sum c_i beta_i^m - m log A(beta);
#           Hess phi = (m/A)(2I - r S^-1), Hess V proporzionale a 2(alpha+1) S - I  (stessa segnatura).
#  Passo 2 (Lemma A): M(t) = (sum pi_i L_i(t)^m)^(1/m), L_i affini positive, 0<m<1  =>  -M2 log-convessa,
#           con (log(-M2))'' >= (1+m) E_P[y^2]   (M2 = derivata seconda di M).
#  Passo 3 (Lemma B) e un argomento elementare (valor medio) e non richiede verifica numerica.
import mpmath as mp, numpy as np
mp.mp.dps = 40

def lemmaA(trials=2000, seed=11):
    rng = np.random.default_rng(seed); worst = mp.inf; worst4 = -mp.inf
    for _ in range(trials):
        n = int(rng.integers(2, 7)); m = mp.mpf(float(rng.uniform(0.01, 0.99)))
        pi = [mp.mpf(float(v)) for v in rng.dirichlet(np.ones(n))]
        a = [mp.mpf(float(v)) for v in np.exp(rng.normal(0, 1, n))]
        z = [mp.mpf(float(v)) for v in rng.normal(0, 1, n) * np.exp(rng.normal(0, 1))]
        lo = max([-ai / zi for ai, zi in zip(a, z) if zi > 0] + [mp.mpf(-50)])
        hi = min([-ai / zi for ai, zi in zip(a, z) if zi < 0] + [mp.mpf(50)])
        t = lo + (hi - lo) * mp.mpf(float(rng.uniform(0.02, 0.98)))
        M = lambda s: mp.fsum(p * (ai + zi * s) ** m for p, ai, zi in zip(pi, a, z)) ** (1 / m)
        h = (hi - lo) * mp.mpf('1e-6')
        M2 = mp.diff(M, t, 2, h=h); M4 = mp.diff(M, t, 4, h=h)
        lg2 = mp.diff(lambda s: mp.log(-mp.diff(M, s, 2, h=h)), t, 2, h=(hi - lo) * mp.mpf('1e-4'))
        L = [ai + zi * t for ai, zi in zip(a, z)]; N = mp.fsum(p * l ** m for p, l in zip(pi, L))
        P = [p * l ** m / N for p, l in zip(pi, L)]; y = [zi / l for zi, l in zip(z, L)]
        m2 = mp.fsum(Pi * yi * yi for Pi, yi in zip(P, y))
        worst = min(worst, lg2 / ((1 + m) * m2)); worst4 = max(worst4, M4 / abs(M2))
    return worst, worst4

def corrispondenza(n, trials=200, seed=5):
    rng = np.random.default_rng(seed); d = n - 1; errH = 0; errg = 0; mism = 0; nmin = 0
    for _ in range(trials):
        P = mp.matrix(rng.normal(0, 1, (n, d)).tolist())
        beta = [mp.mpf(float(v)) for v in rng.dirichlet(np.ones(n) * 5)]
        al = mp.mpf(float(np.exp(rng.uniform(np.log(0.05), np.log(20))))); r = 1 / (al + 1); m = 1 - r
        x = [mp.fsum(beta[i] * P[i, k] for i in range(n)) for k in range(d)]
        rho = [mp.fsum((x[k] - P[i, k]) ** 2 for k in range(d)) for i in range(n)]
        zeta = [beta[i] * rho[i] ** (al + 1) for i in range(n)]; c = [zt ** r for zt in zeta]
        B_ = mp.matrix(d, d)
        for k in range(d):
            for j in range(d): B_[k, j] = P[j, k] - P[n - 1, k]
        Binv = B_ ** -1
        def bary(xx):
            l = Binv * mp.matrix([xx[k] - P[n - 1, k] for k in range(d)]); l = [l[j] for j in range(d)]
            return l + [1 - mp.fsum(l)]
        def phi_dir(e):
            def f(s):
                xx = [x[k] + s * e[k] for k in range(d)]; b = bary(xx)
                A = mp.fsum(b[i] * mp.fsum((xx[k] - P[i, k]) ** 2 for k in range(d)) for i in range(n))
                return mp.log(mp.fsum(c[i] * b[i] ** m for i in range(n))) - m * mp.log(A)
            return f
        A0 = mp.fsum(beta[i] * rho[i] for i in range(n)); S = mp.matrix(d, d); HV = mp.matrix(d, d)
        for i in range(n):
            for k in range(d):
                for l in range(d):
                    S[k, l] += beta[i] * (x[k] - P[i, k]) * (x[l] - P[i, l]) / rho[i]
                    HV[k, l] += zeta[i] * (4 * al * (al + 1) * rho[i] ** (-al - 2) * (x[k] - P[i, k]) * (x[l] - P[i, l]) - (2 * al * rho[i] ** (-al - 1) if k == l else 0))
        pred = (m / A0) * (2 * mp.eye(d) - r * S ** -1)
        for _ in range(3):
            e = [mp.mpf(float(v)) for v in rng.normal(0, 1, d)]
            f = phi_dir(e); hstep = mp.mpf('1e-9') * min(beta)
            g1 = mp.diff(f, 0, 1, h=hstep); g2 = mp.diff(f, 0, 2, h=hstep)
            q = mp.fsum(e[k] * pred[k, l] * e[l] for k in range(d) for l in range(d))
            errg = max(errg, abs(g1)); errH = max(errH, abs(g2 - q) / (abs(q) + mp.mpf('1e-30')))
        eV = mp.eigsy(HV, eigvals_only=True); eP = mp.eigsy(pred, eigvals_only=True)
        sV = sum(1 for v in eV if v > 0); sP = sum(1 for v in eP if v > 0)
        mism += (sV != sP); nmin += (sV == d)
    return errg, errH, mism, nmin

if __name__ == '__main__':
    w, w4 = lemmaA()
    print('Lemma A: min (log(-M2))_tt/((1+m)E y^2) =', mp.nstr(w, 8), '(atteso >= 1);  max M4/|M2| =', mp.nstr(w4, 6), '(atteso < 0)')
    for n in (3, 4, 5):
        eg, eH, mm, nm = corrispondenza(n)
        print(f'n={n}: |dphi| all equilibrio <= {mp.nstr(eg,3)}; err. rel. Hess phi vs (m/A)(2I - r S^-1) <= {mp.nstr(eH,3)}; segnature diverse: {mm}; minimi nel campione: {nm}')
