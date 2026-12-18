import numpy as np
# 12 vertices of icosahedron
phi = (1 + 5**0.5) / 2
V = []
for a, b, c in [(0,1,phi),(0,1,-phi),(0,-1,phi),(0,-1,-phi),
                (1,phi,0),(1,-phi,0),(-1,phi,0),(-1,-phi,0),
                (phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)]:
    v = np.array([a,b,c], dtype=float); v /= np.linalg.norm(v); V.append(v)
V = np.array(V)
# omega^2 = (1/(2 a^2)) sum_i [1 - cos(a k . u_i)]
def omega2(k, a=1.0):
    return 0.5/a**2 * np.sum(1 - np.cos(a * V @ k))
# expand: sum_i [1-cos(a k.u_i)] = (a^2/2) sum_i (k.u_i)^2 - (a^4/24) sum_i (k.u_i)^4 + (a^6/720) sum_i (k.u_i)^6...
rng = np.random.default_rng(7)
a = 0.37
ks = rng.normal(size=(2000,3)) * 0.4
S2, S4, S6 = [], [], []
for k in ks:
    x = V @ k
    S2.append((x**2).sum()); S4.append((x**4).sum()); S6.append((x**6).sum())
S2, S4, S6 = np.array(S2), np.array(S4), np.array(S6)
# k^2 per sample
k2 = (ks**2).sum(axis=1)
print("sum (k.u_i)^2 / k^2        :", np.unique(np.round(S2/k2,10)))
k4 = k2**2
print("sum (k.u_i)^4 / k^4        :", np.unique(np.round(S4/k4,10)))
# (k.u)^4 = k^4 * f(direction); for isotropic icosahedron: sum = c * k^4 + anisotropic rank-6 part
# check C4: omega^2 = k^2 + C4 k^4 + B0 k^6 + B6 k^6 I6
w2, k6 = [], []
for k in ks:
    w2.append(omega2(k, a)); k6.append((k**3).sum()**2)  # I6 ~ (k_x^2+k_y^2+k_z^2)^3 anisotropy test
w2 = np.array(w2)
# fit omega2 - k2 = C4 k^4 + B0 k^6 by least squares on isotropic part
lhs = w2 - k2
A = np.stack([a**0 * k4 * (a**4/2/2/24*0 + 0) + 0*k4, 0*k6], axis=1)  # placeholder
# direct: omega2 = (1/2a^2) sum [1-cos] ; Taylor: sum[1-cos t] = (a^2/2)S2 - (a^4/24)S4 + (a^6/720)S6
# => omega2 = (1/(2a^2))[(a^2/2)S2 - (a^4/24)S4 + (a^6/720)S6]
# S2 = c2 k^2 (isotropic); S4 = c4 k^4 (+rank-6 anisotropy), S6 = c6 k^6 (+...)
# So C4 = -(a^2/24)(c4/2a^2... let's just fit numerically:
X = np.stack([k4, k6], axis=1)
coef, *_ = np.linalg.lstsq(X, lhs, rcond=None)
print("fitted C4, B0 (numeric):", coef)
print("prediction C4 = -a^2/20 =", -a**2/20, " B0 = a^4/840 =", a**4/840)
