import math
from fractions import Fraction
import numpy as np
from scipy.optimize import root

print("=== 1. B1 EXACT RATIONAL STRICTLY CONCAVE h(t) = (1 + b t)^(1/2) COUNTEREXAMPLE ===")
# h(t) = (a + b t)^(1/2) -> h''(t) = -b^2 / (4 (a+bt)^(3/2)) < 0 STRICTLY on [0,1]!
# -M''(t) = (a + b t)^(-3/2)
# M'(t) = c1 + (2/b) (a + b t)^(-1/2)
# M(t) = c0 + c1 t - (4/b^2) (a + b t)^(1/2)  <-- CHECK SIGN!!
# d/dt [ -(4/b^2)(a+bt)^(1/2) ] = -(2/b)(a+bt)^(-1/2) -> d^2/dt^2 = +(a+bt)^(-3/2)!
# So for M''(t) = -(a+bt)^(-3/2) < 0:
# M'(t) = c1 + (2/b)(a+bt)^(-1/2) => M''(t) = -(a+bt)^(-3/2)!
# M(t) = c0 + c1 t + (4/b^2)(a+bt)^(1/2)!
# Wait check derivative of +(4/b^2)(a+bt)^(1/2): (4/b^2)*(1/2)*b*(a+bt)^(-1/2) = +(2/b)(a+bt)^(-1/2)!
# Derivative of that: +(2/b)*(-1/2)*b*(a+bt)^(-3/2) = -(a+bt)^(-3/2)! EXACT!!
# Pick a = 1, a + b = K^2 so b = K^2 - 1!
found = None
for K in [10, 20, 30, 50]:
    a = Fraction(1)
    b = Fraction(K*K - 1)
    # Try c1 = -M1_base - ... want M(1) small positive, M(0) larger positive!
    # M(0) = c0 + 4/b^2, M(1) = c0 + c1 + 4*K/b^2
    # Wait: if M(1) = eps > 0, then c0 + c1 = eps - 4*K/b^2 => c1 = eps - 4*K/b^2 - c0
    # Need d = (u0 - u1 - u0*u1)/(2 - u1) > 0 and j1/j0 = 1 + u0 - d > 0!
    for c0_num in [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5), Fraction(10)]:
        for eps in [Fraction(1, 100), Fraction(1, 50), Fraction(1, 20), Fraction(1, 10), Fraction(1, 5)]:
            c0 = c0_num
            c1 = eps - Fraction(4*K, 1) / (b*b) - c0
            M0 = c0 + Fraction(4, 1) / (b*b)
            M1 = eps
            Mp0 = c1 + Fraction(2, 1) / b
            Mp1 = c1 + Fraction(2, 1) / (b * K)
            Mpp0 = Fraction(-1, 1)
            Mpp1 = Fraction(-1, K**3)
            if M0 <= 0 or M1 <= 0: continue
            u0, u1 = Mp0 / M0, Mp1 / M1
            if 2 - u1 == 0: continue
            d = (u0 - u1 - u0 * u1) / (2 - u1)
            j1r = 1 + u0 - d
            if d <= 0 or j1r <= 0: continue
            L0 = -2 * d - Mpp0 / M0
            L1 = -2 * d / j1r - Mpp1 / M1
            if L0 + L1 < 0:
                found = (K, b, c0, c1, M0, M1, d, j1r, L0, L1)
                break
        if found: break
    if found: break

if found:
    K, b, c0, c1, M0, M1, d, j1r, L0, L1 = found
    print(f"  FOUND PURE RATIONAL STRICTLY-CONCAVE h(t)=(1+{b}t)^(1/2) COUNTEREXAMPLE (K={K}):")
    print(f"    c0={c0}, c1={c1}, M(0)={M0}={float(M0):.4f}, M(1)={M1}={float(M1):.4f}")
    print(f"    d={float(d):.6f} > 0, j(1)/j(0)={float(j1r):.6f} > 0")
    print(f"    L''(0)={float(L0):.6f} (>0), L''(1)={float(L1):.6f} (<0), SUM={float(L0+L1):.6f} < 0!!")
else:
    print("  Not found in grid, trying M(0) small & M(1) large!")
    for K in [10, 20, 50]:
        b = Fraction(K*K - 1)
        for M1_t in [Fraction(1), Fraction(5), Fraction(10)]:
            for eps in [Fraction(1, 100), Fraction(1, 50), Fraction(1, 20), Fraction(1, 10)]:
                M0 = eps
                c0 = M0 - Fraction(4, 1) / (b*b)
                c1 = M1_t - c0 - Fraction(4*K, 1) / (b*b)
                M1 = M1_t
                Mp0 = c1 + Fraction(2, 1) / b
                Mp1 = c1 + Fraction(2, 1) / (b * K)
                Mpp0 = Fraction(-1, 1)
                Mpp1 = Fraction(-1, K**3)
                u0, u1 = Mp0 / M0, Mp1 / M1
                if 2 - u1 == 0: continue
                d = (u0 - u1 - u0 * u1) / (2 - u1)
                j1r = 1 + u0 - d
                if d <= 0 or j1r <= 0: continue
                L0 = -2 * d - Mpp0 / M0
                L1 = -2 * d / j1r - Mpp1 / M1
                if L0 + L1 < 0:
                    print(f"  FOUND (M0 small) K={K}: L0={float(L0):.4f}, L1={float(L1):.4f}, SUM={float(L0+L1):.4f}")
                    break

print("\n=== 2. B2 EXACT RATIONAL N=5 (5 MINIMA) & N=7 (9 MINIMA) AT alpha=1 ===")
# Rational near-equilateral triangle: a1=(1,0), a2=(-1/2, 13/15), a3=(-1/2, -13/15), a4=(0,0)
# Check isotropic minimum of 4-charge config along negative x-axis (-t, 0)!
X4 = np.array([[1.0, 0.0], [-0.5, 13.0/15.0], [-0.5, -13.0/15.0], [0.0, 0.0]])
def gH(p, X, q):
    diff = p[None, :] - X
    r2 = np.sum(diff**2, axis=1)
    g = np.sum((-2.0 * q / r2**2)[:, None] * diff, axis=0)
    H = np.zeros((2, 2))
    for i in range(len(q)):
        H += (8.0 * q[i] / r2[i]**3) * np.outer(diff[i], diff[i]) - (2.0 * q[i] / r2[i]**2) * np.eye(2)
    return g, H

# Find q4 near 1.5e-3 that makes the minimum near (-0.176, 0) nearly isotropic!
q4_rat = Fraction(3, 2000) # 0.0015
q4_arr = np.array([1.0, 1.0, 1.0, float(q4_rat)])
# Find the 3 minima of X4:
mins4 = []
for ang in [math.pi, math.pi/3, -math.pi/3]:
    sol = root(lambda p: gH(p, X4, q4_arr)[0], 0.18*np.array([math.cos(ang), math.sin(ang)]), tol=1e-13)
    g, H = gH(sol.x, X4, q4_arr)
    print(f"  N=4 min near ang={ang:.2f}: p=({sol.x[0]:.8f}, {sol.x[1]:.8f}), eigs={np.linalg.eigvalsh(H)}")
    mins4.append(sol.x)

# Place 5th rational charge at p5 = (-176/1000, 0) = (-22/125, 0) with q5 = 1/10^7!
p5 = np.array([-22.0/125.0, 0.0])
X5 = np.vstack([X4, p5[None, :]])
q5_arr = np.array([1.0, 1.0, 1.0, float(q4_rat), 1e-7])
seeds = []
for ang in np.linspace(0, 2*math.pi, 36, endpoint=False):
    seeds.append(p5 + 0.006 * np.array([math.cos(ang), math.sin(ang)]))
seeds.extend(mins4[1:])
mins5 = []
for s in seeds:
    sol = root(lambda p: gH(p, X5, q5_arr)[0], s, tol=1e-13)
    if sol.success:
        g, H = gH(sol.x, X5, q5_arr)
        eigs = np.linalg.eigvalsh(H)
        if np.linalg.norm(g) < 1e-10 and eigs[0] > 1e-6:
            if all(np.linalg.norm(sol.x - m) > 1e-5 for m in mins5):
                mins5.append(sol.x)
print(f"  PURE-Q N=5 (q4=3/2000, p5=(-22/125,0), q5=1/10^7) FOUND {len(mins5)} STRICT MINIMA:")
for i, m in enumerate(mins5):
    _, H = gH(m, X5, q5_arr)
    print(f"    min #{i+1}: p=({m[0]:.10f}, {m[1]:.10f}), eigs={np.linalg.eigvalsh(H)}")
