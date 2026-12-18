import numpy as np
phi = (1 + 5**0.5) / 2
V = []
for a, b, c in [(0,1,phi),(0,1,-phi),(0,-1,phi),(0,-1,-phi),
                (1,phi,0),(1,-phi,0),(-1,phi,0),(-1,-phi,0),
                (phi,0,1),(-phi,0,1),(phi,0,-1),(-phi,0,-1)]:
    v = np.array([a,b,c], dtype=float); v /= np.linalg.norm(v); V.append(v)
V = np.array(V)
a = 0.37
rng = np.random.default_rng(7)
ks = rng.normal(size=(4000,3)); ks /= np.linalg.norm(ks, axis=1, keepdims=True)  # unit k
def omega2(k):
    return 0.5/a**2 * np.sum(1 - np.cos(a * V @ k))
w2 = np.array([omega2(k) for k in ks])
k2 = np.ones(len(ks))  # unit vectors
k4, k6 = k2**2, k2**3
# anisotropic rank-6 invariant: I6 for icosahedron ~ combination of (k^2)^3 and (k_x^2 k_y^2 k_z^2)? 
# OPH says: rank-6 has unique rotated I6 shape. Use the standard icosahedral invariant:
def I6(k):
    x,y,z = k
    return (x**2+y**2+z**2)**3 - 0.0  # placeholder isotropic
# fit: omega2 = k^2 + C4 k^4 + B0 k^6 + B6 * I6aniso(k), with I6aniso = sum_i (k.u_i)^6 - c_iso
S6 = np.array([ (V @ k)**6 for k in ks]).sum(axis=1)
c_iso = np.median(S6)   # isotropic part
I6aniso = S6 - c_iso
lhs = w2 - k2
X = np.stack([k4, k6, I6aniso], axis=1)
coef, *_ = np.linalg.lstsq(X, lhs, rcond=None)
print("fitted C4 =", coef[0], " B0 =", coef[1], " B6 =", coef[2])
print("claimed  C4 = -a^2/20 =", -a*a/20, "B0 = a^4/840 =", a**4/840, "B6 = 2a^4/7875 =", 2*a**4/7875)
print("ratios: B0/C4^2 =", coef[1]/coef[0]**2, "(claimed 10/21 =", 10/21, ")  B6/C4^2 =", coef[2]/coef[0]**2, "(claimed 32/315 =", 32/315, ")")
print("S6 isotropic const:", c_iso, " -> B6 relation: B6 = (1/(2a^2)) * (a^6/720) * 1 =", a**4/1440)
