# check_charge_map_det.py
# Formula (13) of the note: det dl(x) = sigma * det[2(alpha+1)S - I] / (2 |Delta| beta1 beta2 beta3),
# where l = (log(zeta1/zeta3), log(zeta2/zeta3)) and zeta_i = beta_i rho_i^(alpha+1).  mpmath, 40 digits.
# Triangles are positively oriented here (sigma = +1), so the printed ratio should be 1.
import mpmath as mp, numpy as np
mp.mp.dps = 40
rng = np.random.default_rng(3)
r = []
for _ in range(400):
    P = [(mp.mpf(0), mp.mpf(0)), (mp.mpf(1), mp.mpf(0)), (mp.mpf(float(rng.uniform(-0.5, 1.5))), mp.mpf(float(rng.uniform(0.1, 1.5))))]
    al = mp.mpf(float(np.exp(rng.uniform(np.log(0.05), np.log(20)))))
    b = [mp.mpf(float(v)) for v in rng.dirichlet(np.ones(3))]
    x0 = [mp.fsum(b[i]*P[i][k] for i in range(3)) for k in range(2)]
    det_T = (P[0][0]-P[2][0])*(P[1][1]-P[2][1]) - (P[1][0]-P[2][0])*(P[0][1]-P[2][1])      # = 2 * signed area
    def bary(x, y):
        l0 = ((x-P[2][0])*(P[1][1]-P[2][1]) - (P[1][0]-P[2][0])*(y-P[2][1]))/det_T
        l1 = ((P[0][0]-P[2][0])*(y-P[2][1]) - (x-P[2][0])*(P[0][1]-P[2][1]))/det_T
        return [l0, l1, 1-l0-l1]
    def Z(k):
        def f(x, y):
            bb = bary(x, y); rho = [(x-P[i][0])**2+(y-P[i][1])**2 for i in range(3)]
            lz = [mp.log(bb[i])+(al+1)*mp.log(rho[i]) for i in range(3)]
            return lz[k]-lz[2]
        return f
    h = mp.mpf('1e-12')*min(b)
    J = mp.matrix(2, 2)
    for k in range(2):
        J[k, 0] = mp.diff(Z(k), (x0[0], x0[1]), (1, 0), h=h); J[k, 1] = mp.diff(Z(k), (x0[0], x0[1]), (0, 1), h=h)
    S = mp.matrix(2, 2)
    for i in range(3):
        d = [x0[0]-P[i][0], x0[1]-P[i][1]]; rho = d[0]**2+d[1]**2
        for k in range(2):
            for l in range(2): S[k, l] += b[i]*d[k]*d[l]/rho
    K = 2*(al+1)*S - mp.eye(2)
    r.append(float(mp.det(J)*abs(det_T)*b[0]*b[1]*b[2]/mp.det(K)))
print(f"ratio  det dl * 2|Delta| beta1 beta2 beta3 / det K  over 400 random points: min = {min(r):.15f}, max = {max(r):.15f}")
