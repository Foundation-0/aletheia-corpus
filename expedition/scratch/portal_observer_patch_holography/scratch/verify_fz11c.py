import numpy as np
phi = (1 + 5**0.5) / 2
V = []
for a, b, c in [(0,1,phi),(0,1,-phi),(0,-1,phi),(0,-1,-phi),
                (1,phi,0),(1,-phi,0),(-1,phi,0),(-1,-phi,0),
                (phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)]:
    v = np.array([a,b,c], dtype=float); v /= np.linalg.norm(v); V.append(v)
V = np.array(V)
a = 0.11
rng = np.random.default_rng(11)
ks = rng.normal(size=(6000,3))
ks *= rng.uniform(0.05, 1.0, size=(6000,1))
k2 = (ks**2).sum(axis=1); k4 = k2**2; k6 = k2**3
w2 = 0.5/a**2 * (1 - np.cos(a * (ks @ V.T))).sum(axis=1)
# fit omega2 = k^2 + C4 k^4 + B0 k^6  (isotropic only; anisotropic k^6 term averages out over random dirs)
X = np.stack([k2, k4, k6], axis=1)
coef, *_ = np.linalg.lstsq(X, w2, rcond=None)
C4, B0 = coef[1], coef[2]
print("fitted  C4 =", C4, " B0 =", B0)
print("claimed C4 = -a^2/20 =", -a*a/20, " B0 = a^4/840 =", a**4/840)
print("B0/C4^2 =", B0/C4**2, " claimed 10/21 =", 10/21)
