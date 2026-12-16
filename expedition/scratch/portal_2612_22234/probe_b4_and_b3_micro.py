import json
import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp

print("================ 1. B4 DIAGNOSTIC: CASE #14, #75, #5 & D_2d CUBIC JET ================")
with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/flat_boxes.json") as f:
    data = json.load(f)

for idx in [5, 8, 11, 13, 14, 20, 36, 38, 75]:
    rec = data[idx]
    u = np.array(rec["u"], dtype=float)
    u /= np.linalg.norm(u)
    if idx == 5:
        print("  sample box format:", rec["boxes"][0])
    print(f"  Case #{idx:2d}: u={np.round(u, 5)}, json_boxes={len(rec['boxes'])}")

# Inspect Case #14 and Case #75 deeply in mpmath!
mp.mp.dps = 50
def make_simplex_mp(u_list):
    u = mp.matrix([mp.mpf(str(x)) for x in u_list])
    u = u / mp.sqrt(sum(u[i]**2 for i in range(4)))
    e0 = mp.matrix([1, 0, 0, 0])
    v = e0 - u
    v = v / mp.sqrt(sum(v[i]**2 for i in range(4)))
    H = mp.eye(4) - 2 * v * v.T
    B = H[:, 1:]
    X, q = [], []
    for i in range(4):
        ui = u[i]
        fac = ui / (1 - ui**2)
        X.append([fac * B[i, j] for j in range(3)])
        q.append(ui**3 / mp.sqrt(1 - ui**2))
    return u, B, X, q

def grad_hess_mp(p, X, q):
    g = [mp.mpf(0)] * 3
    H = mp.zeros(3, 3)
    for i in range(4):
        d = [p[j] - X[i][j] for j in range(3)]
        r2 = sum(dj**2 for dj in d)
        r3 = r2 * mp.sqrt(r2)
        r5 = r3 * r2
        qi = q[i]
        for j in range(3):
            g[j] -= qi * d[j] / r3
            H[j, j] -= qi / r3
            for k in range(3):
                H[j, k] += 3 * qi * d[j] * d[k] / r5
    return g, H

def polish_case(idx, scales=(1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1, 0.5, 1.0, 2.0)):
    rec = data[idx]
    u, B, X, q = make_simplex_mp(rec["u"])
    X_np = np.array([[float(c) for c in row] for row in X])
    q_np = np.array([float(c) for c in q])
    # Wait: use exact Newton WITH Jacobian in float64 first! (scipy.optimize.root without jac used finite diff which fails near 0!)
    def g_and_H_np(p):
        diff = p[None, :] - X_np
        r2 = np.sum(diff**2, axis=1)
        r3 = r2 * np.sqrt(r2)
        r5 = r3 * r2
        g = -np.sum((q_np / r3)[:, None] * diff, axis=0)
        H = np.zeros((3, 3))
        for i in range(4):
            H += (3*q_np[i]/r5[i])*np.outer(diff[i], diff[i]) - (q_np[i]/r3[i])*np.eye(3)
        return g, H
    rng = np.random.default_rng(2026 + idx)
    cands = []
    for sc in scales:
        dirs = rng.normal(size=(40, 3))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        for p0 in dirs * sc:
            p = p0.copy()
            ok = False
            for _ in range(30):
                g, H = g_and_H_np(p)
                if np.linalg.norm(g) < 1e-13:
                    ok = True
                    break
                try:
                    step = np.linalg.solve(H, g)
                except np.linalg.LinAlgError:
                    break
                p -= step
                if np.linalg.norm(p) > 20 or np.linalg.norm(p) < 1e-9:
                    break
            if ok and np.linalg.norm(p) > 1e-8:
                if all(np.linalg.norm(p - c) > 1e-7 for c in cands):
                    cands.append(p)
    # Polish every candidate in 50-digit mpmath!
    roots = []
    for c in cands:
        p = [mp.mpf(float(x)) for x in c]
        for _ in range(30):
            g, H = grad_hess_mp(p, X, q)
            gn = mp.sqrt(sum(x**2 for x in g))
            if gn < mp.mpf('1e-40'):
                break
            try:
                step = mp.lu_solve(H, mp.matrix(g))
            except Exception:
                break
            p = [p[j] - step[j] for j in range(3)]
        g, H = grad_hess_mp(p, X, q)
        gn = mp.sqrt(sum(x**2 for x in g))
        pn = mp.sqrt(sum(x**2 for x in p))
        if gn < mp.mpf('1e-35') and pn > mp.mpf('1e-12'):
            detH = mp.det(H)
            if all(mp.sqrt(sum((p[j]-r[0][j])**2 for j in range(3))) > mp.mpf('1e-10') for r in roots):
                roots.append((p, pn, 1 if detH > 0 else -1, detH))
    roots.sort(key=lambda r: float(r[1]))
    print(f"  POLISHED #{idx:2d}: {len(roots)} TRUE 50-digit companions, inds={[r[2] for r in roots]}, |p|={[f'{float(r[1]):.3e}' for r in roots]}")
    return roots

for idx in [5, 8, 11, 13, 14, 20, 36, 38, 75]:
    polish_case(idx)

# Check D_2d u = (a, a, b, b) exact zeros of grad P_3 on S^2!
print("\n  --- D_2d (u = (a,a,b,b)) EXACT CUBIC JET CHECK ---")
a_s, b_s = sp.symbols('a b', positive=True)
y1, y2, y3, y4 = sp.symbols('y1 y2 y3 y4', real=True)
# Check y = (1, -1, 0, 0) in u^perp:
# grad P_3(y)_i = 5 y_i^2 / u_i - |y|^2 / u_i - 2 y_i (sum y_j/u_j) - mu * u_i
# At y = (1, -1, 0, 0): sum y_j/u_j = 0, |y|^2 = 2!
# Raw grad_i = (5/a - 2/a, 5/a - 2/a, -2/b, -2/b) = (3/a, 3/a, -2/b, -2/b)!
# Is (3/a, 3/a, -2/b, -2/b) proportional to u = (a, a, b, b)?!
# NO! 3/a^2 > 0 vs -2/b^2 < 0! Wait: what about y = (b, b, -a, -a) (the D_2d axis)?
# Let's check analytically where grad P_3 = 0 on u^perp for D_2d!
# Parameterize u^perp for u = (a, a, b, b) with 2a^2 + 2b^2 = 1:
# basis: e1 = (1, -1, 0, 0)/sqrt(2), e2 = (0, 0, 1, -1)/sqrt(2), e3 = (b, b, -a, -a)/sqrt(2(a^2+b^2)) = sqrt(2)*(b, b, -a, -a)
c1, c2, c3 = sp.symbols('c1 c2 c3', real=True)
# Solve with b = sqrt(1/2 - a^2), pick a = 1/3 -> 2a^2 = 2/9 -> 2b^2 = 7/9 -> b = sqrt(7/18)
a_n = 0.3
b_n = math.sqrt(0.5 - a_n**2)
u_d2d = np.array([a_n, a_n, b_n, b_n])
# Check exact P_3 and grad P_3 on S^2 for D_2d!
B_d2d = np.array([
    [1/math.sqrt(2), 0, math.sqrt(2)*b_n],
    [-1/math.sqrt(2), 0, math.sqrt(2)*b_n],
    [0, 1/math.sqrt(2), -math.sqrt(2)*a_n],
    [0, -1/math.sqrt(2), -math.sqrt(2)*a_n],
])
# Check B^T B = I_3, B^T u = 0
print("  D2d B^T B err:", np.max(np.abs(B_d2d.T @ B_d2d - np.eye(3))), "B^T u err:", np.max(np.abs(B_d2d.T @ u_d2d)))
# Evaluate grad P_3 in c-coords on a fine S^2 grid:
def grad_P3_d2d(c):
    y = B_d2d @ c
    s1 = np.sum(y / u_d2d)
    r2 = np.sum(y**2)
    g_y = 5 * (y**2) / u_d2d - r2 / u_d2d - 2 * y * s1
    return B_d2d.T @ g_y

# Check along planes c1=0 and c2=0!
for theta in np.linspace(0, 2*np.pi, 1000):
    c_test = np.array([math.cos(theta), 0.0, math.sin(theta)])
    if np.linalg.norm(grad_P3_d2d(c_test)) < 0.05:
        print(f"  NEAR-ZERO of grad P_3 on D_2d (c2=0): theta={theta:.4f}, c={np.round(c_test,4)}, |g|={np.linalg.norm(grad_P3_d2d(c_test)):.4e}")
        break
# Actually solve grad_P3_d2d = 0 on c2 = 0 symbolically!
# On c2 = 0: y = (c1/sqrt(2) + sqrt(2)b c3, -c1/sqrt(2) + sqrt(2)b c3, -sqrt(2)a c3, -sqrt(2)a c3).
# Let x = c1, z = c3 (unit circle x^2+z^2=1):
x_s, z_s = sp.symbols('x z', real=True)
y_vec = [x_s/sp.sqrt(2) + sp.sqrt(2)*b_s*z_s, -x_s/sp.sqrt(2) + sp.sqrt(2)*b_s*z_s, -sp.sqrt(2)*a_s*z_s, -sp.sqrt(2)*a_s*z_s]
u_vec = [a_s, a_s, b_s, b_s]
P3_d2d = sp.Rational(5, 3)*sum(yi**3/ui for yi, ui in zip(y_vec, u_vec)) - (x_s**2 + z_s**2)*sum(yi/ui for yi, ui in zip(y_vec, u_vec))
P3_d2d = sp.simplify(P3_d2d.subs(b_s**2, sp.Rational(1, 2) - a_s**2))
print("  D_2d P_3(x, 0, z) =", sp.factor(P3_d2d))
dP3_dx = sp.factor(sp.diff(P3_d2d, x_s))
dP3_dz = sp.factor(sp.diff(P3_d2d, z_s))
print("  dP3/dx =", dP3_dx)
print("  dP3/dz =", dP3_dz)
# Notice dP3/dx = 0 at x = 0 OR at a specific z! Wait: check if x=0 is a zero of dP3/dz! No, z=0 has x!=0...
# Check ALL roots of dP3/dx = dP3/dz = 0!
sols_d2d = sp.solve([dP3_dx, dP3_dz], [x_s, z_s], dict=True)
print("  Exact zeros of grad P_3 on c2=0 for D_2d:", sols_d2d)

print("\n================ 2. B3: EXACT ANALYTICAL 3RD DERIVATIVE AT INCENTER I (0 CANCELLATION!) ================")
# Analytical formula for (1/6) d^3/dt^3 |p + t v - a|^(-2 alpha) at t = 0:
# Differentiate f(t) = (R + 2 b t + t^2)^(-alpha) three times where R = |p-a|^2, b = (p-a).v:
t_s, R_s, b_s, al_s = sp.symbols('t R b alpha', positive=True)
f_t = (R_s + 2*b_s*t_s + t_s**2)**(-al_s)
c3_exact = sp.factor(sp.diff(f_t, t_s, 3).subs(t_s, 0) / 6)
print("  Exact Taylor coeff [t^3] (R + 2bt + t^2)^(-alpha) =", c3_exact)
# Substitute b = -sqrt(R)*cos(phi - psi) and express in cos(phi-psi) and cos(3(phi-psi)):
# Remember cos^3(th) = (3 cos(th) + cos(3 th))/4!
th_s, r_s = sp.symbols('th r', positive=True)
c3_trig = sp.simplify(c3_exact.subs({R_s: r_s**2, b_s: -r_s*sp.cos(th_s)}))
c3_harm = sp.simplify(c3_trig.subs(sp.cos(th_s)**3, (3*sp.cos(th_s) + sp.cos(3*th_s))/4))
print("  Exact [t^3] in harmonics (cos th, cos 3th)        =", sp.factor(c3_harm))
# Multiply by R^(alpha+1) = r^(2 alpha + 2) and divide by alpha*(alpha+1):
c3_norm = sp.factor(sp.simplify(c3_harm * r_s**(2*al_s + 2) / (al_s * (al_s + 1))))
print("  Normalized by lam*R^(alpha+1)/(alpha*(alpha+1))   =", c3_norm)
print("  Limit as alpha -> 0+                              =", sp.limit(c3_norm, al_s, 0, '+'))
# WHOA!! CHECK THAT LIMIT!! It should be (2/3) * cos(3*th) / r!!
# Summing lam_k * (2/3) * cos(3*(phi_k - psi)) / R_k^(1/2) = (2/3) Re(e^(-3i psi) Z_3(I)) = -(1/(3 r_in)) Re(e^(-3i psi) Omega)!!
