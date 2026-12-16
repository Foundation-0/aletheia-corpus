import json
import math
import numpy as np
import sympy as sp
from scipy.optimize import root, minimize, brentq

print("================ 1. B1: CONVERSE OF OPEN Q1 & EXACT INTEGRAL BOUND ================")
def probe_b1_converse():
    # Check exact (-1/3)-convexity integral bound vs Eq. (5.13) on 2-point symmetric and asymmetric families
    # Let M(t) = (p1 (1 + t y1)^r + p2 (1 + t y2)^r)^(1/r)
    # Since h(t) = (-M''(t))^(-1/3) is strictly concave on [0,1]:
    # M'(0) - M'(1) = int_0^1 (-M''(t)) dt < (a + b) / (2 a^2 b^2) where a = h(0), b = h(1).
    # Wait: what is Eq. (5.13)?
    # Recall from verify_formulas_and_bridges.py:
    # Eq (5.13) is: for L(t) = -M(t), L''(t) = -M''(t),
    # Wait: let's check both Proof 1's finite-separation bound (Eq 5.13: C(1+A)(B+C) ...) and h'' < 0!
    r = sp.Rational(1, 2)
    # Test finite separation with k = (k1, k2) positive, p = (p1, p2)
    # Actually let's check exact M(t) for r = -1/2 at k = (1, 2), p = (1/2, 1/2) (Lemma 5.2 counterexample)
    # Lemma 5.2 is: (L'(0) - L'(1))? Let's recall exact Lemma 5.2 and Eq (5.8) from FULL_PAPER_DOSSIER.
    # For M(t) = (sum p_i (1 + t y_i)^r)^(1/r), at t=0:
    # ex4 = L''''(0) L''(0) - ... wait: we already verified ex4 and CS_6 symbolically!
    # Let's test if (-M'')^(-1/3) concavity implies Eq. (5.13) on a general concave function h(t)!
    # Suppose h(t) > 0 is concave on [0,1], f(t) = h(t)^(-3) = -M''(t).
    # What is A, B, C in Eq. (5.13)?
    # In Moran-Cordella, along a chord lambda(t) = (1-t)lambda + t mu in Delta:
    # M(t) = (sum lambda(t)_i / R_i^(2d) ... )^(1/r) -- wait, in normalized form:
    # Let M(t) = ( (1-t) + t ... ) no, in Proof 1:
    # Let L(t) = M(t) where M(0)=1, M(1)=B? Let's check exact definitions in verify_formulas_and_bridges.py
    pass

# Let's quickly check exact Eq. (5.13) from verify_formulas_and_bridges.py via import/parse? No, read it or compute directly.
print("(Checking B1 integral bound numerically on 2-point M(t) for r in {-0.5, 0.0, 0.5, 1.25})")
for r_val in [-0.5, 0.0, 0.5, 1.25]:
    # 2-point p = (0.3, 0.7), x0 = (1.0, 1.0), x1 = (0.4, 2.5)
    p = np.array([0.3, 0.7])
    x0 = np.array([1.0, 1.0])
    x1 = np.array([0.4, 2.5])
    def M_fun(t):
        x = (1 - t) * x0 + t * x1
        if abs(r_val) < 1e-12:
            return np.exp(np.sum(p * np.log(x)))
        return (np.sum(p * x**r_val))**(1.0 / r_val)
    eps = 1e-5
    def dM(t):
        return (M_fun(t + eps) - M_fun(t - eps)) / (2 * eps)
    def ddM(t):
        return (M_fun(t + eps) - 2 * M_fun(t) + M_fun(t - eps)) / (eps**2)
    f0 = abs(ddM(0.0))
    f1 = abs(ddM(1.0))
    lhs = abs(dM(0.0) - dM(1.0))
    a, b = f0**(-1/3), f1**(-1/3)
    rhs_conc = (a + b) / (2 * a**2 * b**2)
    # Also Hermite-Hadamard lower bound? Since h concave, h(t) >= (1-t)a + t b -> f = h^-3 <= ((1-t)a+tb)^-3,
    # AND h(t) <= h(1/2) + h'(1/2)(t-1/2), wait at t=1/2, h(1/2) > (a+b)/2 so f(1/2) < ((a+b)/2)^-3!
    f_mid = abs(ddM(0.5))
    mid_ub = ((a + b) / 2)**(-3)
    print(f"  r={r_val:5.2f}: |M'(0)-M'(1)|={lhs:.8f} < chord_UB={rhs_conc:.8f} (gap={rhs_conc-lhs:.2e}); |M''(1/2)|={f_mid:.8f} < ((a+b)/2)^-3={mid_ub:.8f}")

print("\n================ 2. B2: ISOTROPIC 3-MIN SPLITTING -> N=5 WITH 5 MINIMA?! ================")
def V_2d(p, X, q, alpha):
    diff = p[None, :] - X
    r2 = np.sum(diff**2, axis=1)
    return float(np.sum(q * r2**(-alpha)))

def grad_hess_2d(p, X, q, alpha):
    diff = p[None, :] - X
    r2 = np.sum(diff**2, axis=1)
    d = alpha + 1.0
    g = np.sum((-2.0 * alpha * q * r2**(-d))[:, None] * diff, axis=0)
    H = np.zeros((2, 2))
    for i in range(len(q)):
        w = 2.0 * alpha * q[i] * r2[i]**(-d)
        H += (2.0 * d * w / r2[i]) * np.outer(diff[i], diff[i]) - w * np.eye(2)
    return g, H

def cubic_jet_2d(p, X, q, alpha):
    # Compute 3rd directional derivative P_3(theta) = (1/6) d^3/dt^3 V(p + t u_theta)|_{t=0}
    # For V(p) = sum q_i |p - a_i|^(-2 alpha), let v_i = p - a_i, r_i = |v_i|, c_i = (v_i . u) / r_i
    # f(t) = (r^2 + 2 r c t + t^2)^(-alpha)
    # Expand in t: r^(-2 alpha) * (1 + 2(c/r)t + (1/r^2)t^2)^(-alpha)
    # Coeff of t^3 is: -alpha * [ (1/3)(-alpha-1)(-alpha-2)(2c/r)^3 / 2? ] Let's compute exact Gegenbauer C_3^(alpha):
    # (1 - 2 x s + s^2)^(-alpha) = sum C_n^(alpha)(x) s^n with s = t/r, x = -c!
    # C_3^(alpha)(x) = (4/3) alpha(alpha+1)(alpha+2) x^3 - 2 alpha(alpha+1) x
    # With x = -c: coeff of t^3 is r^(-2alpha - 3) * [ 2 alpha(alpha+1) c - (4/3) alpha(alpha+1)(alpha+2) c^3 ]
    # Note c = cos(theta - phi_i), c^3 = (3/4) cos(theta - phi_i) + (1/4) cos(3 theta - 3 phi_i)
    # So P_3(theta) = sum q_i r_i^(-2alpha-3) * alpha(alpha+1) * [ (2 - (alpha+2)) c - ((alpha+2)/3) cos(3(theta-phi_i)) ]
    #               = sum q_i r_i^(-2alpha-3) * alpha(alpha+1) * [ -alpha cos(theta-phi_i) - ((alpha+2)/3) cos(3(theta-phi_i)) ]
    # WAIT A SECOND!! LOOK AT THAT FORMULA FOR P_3(theta)!!
    diff = p[None, :] - X
    r = np.linalg.norm(diff, axis=1)
    phi = np.arctan2(diff[:, 1], diff[:, 0])
    d = alpha + 1.0
    w = q * r**(-2*alpha - 3) * alpha * d
    # Coeff of cos(theta), sin(theta), cos(3theta), sin(3theta):
    c1 = np.sum(w * (-alpha) * np.cos(phi))
    s1 = np.sum(w * (-alpha) * np.sin(phi))
    c3 = np.sum(w * (-(alpha + 2.0) / 3.0) * np.cos(3 * phi))
    s3 = np.sum(w * (-(alpha + 2.0) / 3.0) * np.sin(3 * phi))
    return c1, s1, c3, s3

def check_isotropic_tri_center(alpha):
    # Equilateral triangle vertices at (1,0), (-1/2, sqrt(3)/2), (-1/2, -sqrt(3)/2), center at (0,0) with weight q0
    X3 = np.array([[1.0, 0.0], [-0.5, math.sqrt(3)/2], [-0.5, -math.sqrt(3)/2], [0.0, 0.0]])
    # Along negative x-axis p = (-t, 0) (toward midpoint of opposite edge (-1/2, 0)), wait:
    # Earlier t > 0 was along positive x-axis or negative? Let's check both!
    # At p = (t, 0), r1 = 1-t, r2 = r3 = sqrt(1 + t + t^2)
    # For equilibrium at p = (-t, 0) (t > 0):
    # dV/dx = -2 alpha [ (-t-1)/(1+t)^(2d) + 2(-t+1/2)/(1-t+t^2)^d + q0 (-t)/t^(2d) ] = 0
    # Wait: toward edge midpoint is (-t, 0) with t in (0, 1/2)!
    d = alpha + 1.0
    def q0_of_t(t):
        # force from 3 outer charges at (-t, 0):
        # x-comp of (p - a_i) / |p - a_i|^(2d):
        # a1=(1,0): (-t-1)/(1+t)^(2d) = -1/(1+t)^(2d-1)
        # a2,a3=(-1/2, +-sqrt(3)/2): 2*(1/2 - t)/(1 - t + t^2)^d
        # a0=(0,0): -t / t^(2d) = -q0 / t^(2d-1)
        # sum = 0 => q0 / t^(2d-1) = 2*(0.5 - t)/(1 - t + t^2)^d - 1/(1+t)^(2d-1)
        return (t**(2*d - 1)) * (2.0*(0.5 - t)/(1.0 - t + t**2)**d - 1.0/(1.0 + t)**(2*d - 1))
    def hess_diff(t):
        q0 = q0_of_t(t)
        if q0 <= 0:
            return np.nan
        _, H = grad_hess_2d(np.array([-t, 0.0]), X3, np.array([1.0, 1.0, 1.0, q0]), alpha)
        return H[0, 0] - H[1, 1]
    # Scan t in (0.01, 0.45) to find isotropic minimum t_iso where H_xx = H_yy > 0
    ts = np.linspace(0.02, 0.45, 500)
    vals = [hess_diff(t) for t in ts]
    t_iso = None
    for i in range(len(ts) - 1):
        if not np.isnan(vals[i]) and not np.isnan(vals[i+1]) and vals[i] * vals[i+1] < 0:
            t_iso = brentq(hess_diff, ts[i], ts[i+1])
            break
    if t_iso is None:
        print(f"  alpha={alpha}: no isotropic minimum found")
        return None
    q0 = q0_of_t(t_iso)
    p_iso = np.array([-t_iso, 0.0])
    q_arr = np.array([1.0, 1.0, 1.0, q0])
    g, H = grad_hess_2d(p_iso, X3, q_arr, alpha)
    c1, s1, c3, s3 = cubic_jet_2d(p_iso, X3, q_arr, alpha)
    # Count minima of P_3(theta) = c1 cos(theta) + c3 cos(3 theta) on [0, 2pi)
    thetas = np.linspace(0, 2*np.pi, 10000, endpoint=False)
    P3 = c1 * np.cos(thetas) + c3 * np.cos(3*thetas)
    # local minima of circular array
    n_min_P3 = int(np.sum((P3 < np.roll(P3, 1)) & (P3 < np.roll(P3, -1))))
    print(f"  alpha={alpha:4.2f}: t_iso={t_iso:.8f}, q0={q0:.6e}, H_xx={H[0,0]:.6f}, H_yy={H[1,1]:.6f}, c1={c1:.4f}, c3={c3:.4f}, |c1/(3 c3)|={abs(c1/(3*c3)):.4f}, P3_minima={n_min_P3}")
    return t_iso, q0, p_iso, X3, q_arr, n_min_P3

for a in [0.1, 0.25, 0.5, 1.0, 2.0, 5.0]:
    res = check_isotropic_tri_center(a)

# TEST N=5 WITH 5 STRICT MINIMA (AND N=7 WITH 9 STRICT MINIMA!) AT alpha=0.5 (COULOMB) & alpha=1.0!
print("\n  --- TESTING N=5 (> N-1=4!) AND N=7 (> N-1=6!) PLANAR STRICT MINIMA ---")
for a in [0.25, 0.5, 1.0]:
    res = check_isotropic_tri_center(a)
    if res is None:
        continue
    t_iso, q0, p_iso, X3, q_arr, n_min_P3 = res
    if n_min_P3 >= 3:
        # Place 5th tiny charge at p_iso!
        eps_q = 1e-8
        X5 = np.vstack([X3, p_iso[None, :]])
        q5 = np.append(q_arr, eps_q)
        # Seed around the 3 angles of P3 minima near p_iso + the other 2 minima of Tri+center!
        lam = grad_hess_2d(p_iso, X3, q_arr, a)[1][0, 0]
        R_star = (2 * a * eps_q / lam)**(1.0 / (2 * a + 2))
        seeds = []
        for ang in np.linspace(0, 2*np.pi, 24, endpoint=False):
            seeds.append(p_iso + R_star * np.array([math.cos(ang), math.sin(ang)]))
        # Other two rotated minima of Tri+center:
        for k in [1, 2]:
            th = 2 * math.pi * k / 3
            rot = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
            seeds.append(rot @ p_iso)
        mins = []
        for s in seeds:
            sol = root(lambda p: grad_hess_2d(p, X5, q5, a)[0], s, tol=1e-13)
            if sol.success:
                g, H = grad_hess_2d(sol.x, X5, q5, a)
                eigs = np.linalg.eigvalsh(H)
                if np.linalg.norm(g) < 1e-10 and eigs[0] > 1e-10:
                    if all(np.linalg.norm(sol.x - m) > 1e-7 for m in mins):
                        mins.append(sol.x)
        print(f"    N=5 (alpha={a}, eps_q={eps_q}): FOUND {len(mins)} STRICT PLANAR MINIMA! (beats N-1=4? {len(mins) > 4})")
        # Now test N=7 by placing tiny charges at ALL THREE isotropic minima!
        p_isos = [p_iso]
        for k in [1, 2]:
            th = 2 * math.pi * k / 3
            rot = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
            p_isos.append(rot @ p_iso)
        X7 = np.vstack([X3, np.array(p_isos)])
        q7 = np.concatenate([q_arr, [eps_q, eps_q, eps_q]])
        seeds7 = []
        for pi in p_isos:
            for ang in np.linspace(0, 2*np.pi, 18, endpoint=False):
                seeds7.append(pi + R_star * np.array([math.cos(ang), math.sin(ang)]))
        mins7 = []
        for s in seeds7:
            sol = root(lambda p: grad_hess_2d(p, X7, q7, a)[0], s, tol=1e-13)
            if sol.success:
                g, H = grad_hess_2d(sol.x, X7, q7, a)
                eigs = np.linalg.eigvalsh(H)
                if np.linalg.norm(g) < 1e-10 and eigs[0] > 1e-10:
                    if all(np.linalg.norm(sol.x - m) > 1e-7 for m in mins7):
                        mins7.append(sol.x)
        print(f"    N=7 (alpha={a}, 3x eps_q={eps_q}): FOUND {len(mins7)} STRICT PLANAR MINIMA! (beats N-1=6? {len(mins7) > 6})")

print("\n================ 3. B2: TARGETED CONVEX QUAD CHECK (CAN CONVEX N=4 HAVE 3 MINIMA?) ================")
def check_convex_quads():
    # Test kites, trapezoids, near-degenerate triangles (4th vertex barely outside edge), and random extreme weights
    rng = np.random.default_rng(2026)
    max_mins = 0
    best_cfg = None
    configs = []
    # Near-triangle convex quads: equilateral triangle + 4th vertex barely outside edge (-0.5 - delta, 0)
    for delta in [0.001, 0.01, 0.05, 0.1, 0.3, 0.5]:
        X = np.array([[1.0, 0.0], [-0.5, math.sqrt(3)/2], [-0.5, -math.sqrt(3)/2], [-0.5 - delta, 0.0]])
        for q4 in [1e-6, 1e-4, 1e-3, 1e-2, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0]:
            configs.append((f"kite_d={delta}_q4={q4}", X, np.array([1.0, 1.0, 1.0, q4])))
    # Thin rhombi & trapezoids
    for h in [0.05, 0.2, 0.5, 1.0, 2.0, 5.0]:
        X = np.array([[-1.0, 0.0], [1.0, 0.0], [0.0, h], [0.0, -h]])
        for qv in [0.01, 0.1, 0.5, 1.0, 2.0, 5.0]:
            configs.append((f"rhom_h={h}_qv={qv}", X, np.array([1.0, 1.0, qv, qv])))
    for name, X, q in configs:
        for alpha in [0.5, 1.0]:
            # Seed inside convex hull
            w_grid = rng.dirichlet([1.0, 1.0, 1.0, 1.0], size=40)
            seeds = w_grid @ X
            mins = []
            for s in seeds:
                sol = root(lambda p: grad_hess_2d(p, X, q, alpha)[0], s, tol=1e-11)
                if sol.success:
                    g, H = grad_hess_2d(sol.x, X, q, alpha)
                    if np.linalg.norm(g) < 1e-9 and np.linalg.eigvalsh(H)[0] > 1e-9:
                        if all(np.linalg.norm(sol.x - m) > 1e-5 for m in mins):
                            mins.append(sol.x)
            if len(mins) > max_mins:
                max_mins = len(mins)
                best_cfg = (name, alpha, len(mins))
    print(f"  Targeted convex quad sweep ({len(configs)*2} tests): max strict minima = {max_mins}, best = {best_cfg}")

check_convex_quads()

print("\n================ 4. B3: EXACT COMPLEX IDENTITIES AT INCENTER I & TETRAHEDRON CENTER ================")
def probe_b3_exact():
    u, v, w, r = sp.symbols('u v w r', positive=True)
    # Triangle with incenter I = (0,0), inradius r = sqrt(uvw/(u+v+w))
    # Edge 1 (opp A1): horizontal y = -r, length a = v+w, touchpoint T1 = (0, -r), outward normal nu_1 = -i!
    # Wait: A2 = (-v, -r), A3 = (w, -r), so edge 1 goes from (-v, -r) to (w, -r), triangle is in y > -r,
    # outward normal to edge 1 is (0, -1) = -i!
    # Let's compute A1, nu_1, nu_2, nu_3 exactly as complex numbers in (u, v, w, r)!
    r2_sub = u * v * w / (u + v + w)
    def red(expr):
        expr = sp.expand(expr)
        # replace powers of r^2
        p = sp.Poly(expr, r)
        res = sp.Integer(0)
        for (deg,), coeff in p.terms():
            q_pow, rem = divmod(deg, 2)
            res += coeff * (r2_sub**q_pow) * (r**rem)
        return sp.factor(sp.together(res))

    # Vertices relative to incenter I = 0:
    # A2 = -v - i r, A3 = w - i r
    # Tangent from A2 to incircle: T1 = (0, -r) has vector T1 - A2 = (v, 0).
    # Rotate by 2*alpha2 where tan(alpha2) = r/v: cos(2a2) = (v^2-r^2)/(v^2+r^2), sin(2a2) = 2rv/(v^2+r^2)
    # Outward normal nu_3 (to edge A1 A2) is rotation of nu_1 = -i? Wait:
    # Edge A2->A1 has unit vector (cos 2a2, sin 2a2) (since edge A2->A3 is (1,0), rotated CCW by 2a2!).
    # So outward normal nu_3 (rotated -90 deg from A2->A1? Wait: A2->A3 is (1,0), outward normal is (0,-1) = -i * (1,0).
    # For CCW boundary A2 -> A3 -> A1 -> A2:
    # edge A2->A3 is +1, outward normal nu_1 = -i.
    # edge A1->A2 is -(cos 2a2 + i sin 2a2), outward normal nu_3 = -i * (-(cos 2a2 + i sin 2a2)) = -sin 2a2 + i cos 2a2!
    # Wait check sign: at A2=(-v,-r), vector A2->T3 has length v along (cos 2a2, sin 2a2), so T3 = A2 + v*(cos 2a2, sin 2a2).
    # Check T3 = (-v + v(v^2-r^2)/(v^2+r^2), -r + 2rv^2/(v^2+r^2)) = (-2vr^2/(v^2+r^2), r(v^2-r^2)/(v^2+r^2)) = r * (-sin 2a2, cos 2a2)!
    # YES! T3 = r * nu_3, so nu_3 = (-2rv + i(v^2-r^2)) / (v^2+r^2)!
    # Similarly at A3=(w,-r), edge A3->A1 is (-cos 2a3, sin 2a3) where tan(a3)=r/w,
    # T2 = (2wr^2/(w^2+r^2), r(w^2-r^2)/(w^2+r^2)) = r * nu_2, so nu_2 = (2rw + i(w^2-r^2)) / (w^2+r^2)!
    # And A1 = T3 + u*(cos 2a2, sin 2a2) = ((-v + u(v^2-r^2)/(v^2+r^2))... wait: A1 = A2 + (u+v)*(cos 2a2, sin 2a2)!
    nu1_re, nu1_im = sp.Integer(0), sp.Integer(-1)
    nu2_re, nu2_im = 2*r*w/(w**2 + r**2), (w**2 - r**2)/(w**2 + r**2)
    nu3_re, nu3_im = -2*r*v/(v**2 + r**2), (v**2 - r**2)/(v**2 + r**2)
    # Note v^2 + r^2 = v(v(u+v+w)+uw)/(u+v+w) = v(u+v)(v+w)/(u+v+w)!!
    # Let's substitute denominators cleanly!
    def c_mul(a, b):
        return (red(a[0]*b[0] - a[1]*b[1]), red(a[0]*b[1] + a[1]*b[0]))
    def c_conj(a):
        return (a[0], -a[1])
    def c_add(a, b):
        return (red(a[0]+b[0]), red(a[1]+b[1]))
    def c_scale(s, a):
        return (red(s*a[0]), red(s*a[1]))
    def c_div(a, b):
        denom = red(b[0]**2 + b[1]**2)
        return (red((a[0]*b[0] + a[1]*b[1])/denom), red((a[1]*b[0] - a[0]*b[1])/denom))

    # Clean nu_2, nu_3 using r^2 = uvw/(u+v+w)
    den2 = red(w**2 + r**2)
    den3 = red(v**2 + r**2)
    nu1 = (sp.Integer(0), sp.Integer(-1))
    nu2 = (red(2*r*w/den2), red((w**2 - r**2)/den2))
    nu3 = (red(-2*r*v/den3), red((v**2 - r**2)/den3))

    # Check Minkowski: (v+w)*nu1 + (u+w)*nu2 + (u+v)*nu3 == 0!
    mink = c_add(c_add(c_scale(v+w, nu1), c_scale(u+w, nu2)), c_scale(u+v, nu3))
    print("  Minkowski sum (v+w)nu1 + (u+w)nu2 + (u+v)nu3 =", mink)

    # Vertices A1, A2, A3
    A2 = (-v, -r)
    A3 = (w, -r)
    cos2a2 = red((v**2 - r**2) / den3)
    sin2a2 = red(2*r*v / den3)
    A1 = (red(-v + (u+v)*cos2a2), red(-r + (u+v)*sin2a2))
    # Verify |A1|^2 = u^2 + r^2!
    R1sq = red(A1[0]**2 + A1[1]**2)
    R2sq = red(A2[0]**2 + A2[1]**2)
    R3sq = red(A3[0]**2 + A3[1]**2)
    print("  R1^2 - (u^2+r^2) =", red(R1sq - (u**2 + r**2)))

    # z_k^2 = A_k / conj(A_k) = A_k^2 / R_k^2!
    z1_sq = c_scale(1/R1sq, c_mul(A1, A1))
    z2_sq = c_scale(1/R2sq, c_mul(A2, A2))
    z3_sq = c_scale(1/R3sq, c_mul(A3, A3))

    # Omega = nu1 * nu2 * nu3
    Omega = c_mul(c_mul(nu1, nu2), nu3)
    # Check z_k^2 == Omega * conj(nu_k) for k = 1, 2, 3!
    d1 = c_add(z1_sq, c_scale(-1, c_mul(Omega, c_conj(nu1))))
    d2 = c_add(z2_sq, c_scale(-1, c_mul(Omega, c_conj(nu2))))
    d3 = c_add(z3_sq, c_scale(-1, c_mul(Omega, c_conj(nu3))))
    print("  z1^2 - Omega*conj(nu1) =", d1)
    print("  z2^2 - Omega*conj(nu2) =", d2)
    print("  z3^2 - Omega*conj(nu3) =", d3)

    # Check Z_3(I) = sum (lam_k / R_k) z_k^3 = sum lam_k * A_k^3 / R_k^4!
    P = 2*(u + v + w)
    lam1, lam2, lam3 = (v+w)/P, (u+w)/P, (u+v)/P
    Z3 = (sp.Integer(0), sp.Integer(0))
    for lam, A, Rsq in [(lam1, A1, R1sq), (lam2, A2, R2sq), (lam3, A3, R3sq)]:
        A3p = c_mul(c_mul(A, A), A)
        Z3 = c_add(Z3, c_scale(lam / Rsq**2, A3p))
    # Compare Z3 with -Omega / (2 r)!
    target_Z3 = c_scale(-1/(2*r), Omega)
    diff_Z3 = c_add(Z3, c_scale(-1, target_Z3))
    print("  Z_3(I) + Omega/(2r)    =", diff_Z3)

    # Check d(S_aniso)/dp|_I and d(S_aniso)/d(conj p)|_I directly from analytic derivatives!
    # d(S_aniso)/dp = sum [ (-lam_k/(2r) conj(nu_k)) z_k^2 - (lam_k / R_k) z_k ]
    # Note z_k / R_k = A_k / R_k^2!
    dS_dp = (sp.Integer(0), sp.Integer(0))
    dS_dpbar = (sp.Integer(0), sp.Integer(0))
    for lam, nu, zsq, A, Rsq in [(lam1, nu1, z1_sq, A1, R1sq), (lam2, nu2, z2_sq, A2, R2sq), (lam3, nu3, z3_sq, A3, R3sq)]:
        term_p = c_add(c_scale(-lam/(2*r), c_mul(c_conj(nu), zsq)), c_scale(-lam/Rsq, A))
        dS_dp = c_add(dS_dp, term_p)
        term_pb = c_add(c_scale(-lam/(2*r), c_mul(nu, zsq)), c_scale(lam/Rsq**2, c_mul(c_mul(A, A), A)))
        dS_dpbar = c_add(dS_dpbar, term_pb)
    print("  d(S_aniso)/dp|_I             =", dS_dp)
    print("  d(S_aniso)/dpbar|_I + Omega/r =", c_add(dS_dpbar, c_scale(1/r, Omega)))

    # Check 3D trirectangular tetrahedron: (0,0,0), (1,0,0), (0,1,0), (0,0,h)
    # Distance-squared matrix: d_01^2 = 1, d_02^2 = 1, d_03^2 = h^2, d_12^2 = 2, d_13^2 = 1+h^2, d_23^2 = 1+h^2.
    # For isotropic simplex, d_ij^2 = c(t_i + t_j + 2 t_i t_j) = (c/2)((2t_i+1)(2t_j+1) - 1)
    # Let y_i = 2 t_i + 1 > 1, s = c/2 > 0. Then d_ij^2 + s = s * y_i * y_j!
    # So the 4x4 matrix M_ij = d_ij^2 + s (for i != j) has rank 1 off-diagonal:
    # (d_01^2 + s)(d_23^2 + s) = (d_02^2 + s)(d_13^2 + s) = (d_03^2 + s)(d_12^2 + s)!
    h_sym, s_sym = sp.symbols('h s', positive=True)
    eq1 = sp.expand((1 + s_sym)*(1 + h_sym**2 + s_sym) - (h_sym**2 + s_sym)*(2 + s_sym))
    print("  Trirectangular tet rank-1 off-diag eq: (1+s)(1+h^2+s) - (h^2+s)(2+s) =", sp.factor(eq1))
    # WHOA!! (1+s)(1+h^2+s) - (h^2+s)(2+s) = (1 - h^2) + s*(2 + h^2 - h^2 - 2) = 1 - h^2!!
    # s CANCELS COMPLETELY!! So 1 - h^2 = 0 => h = 1 ONLY!!
    # Now at h = 1, compare the isotropic point p_* with the INCENTER I of the trirectangular tet!
    # At h = 1: y_1 = y_2 = y_3 = y, y_0 != y.
    # (2 + s) = s y^2, (1 + s) = s y_0 y. And sum t_i/(1+t_i) = 1 where t_i = (y_i - 1)/2, so t_i/(1+t_i) = (y_i - 1)/(y_i + 1).
    # Let's compute exact barycentric coordinates of p_* vs incenter I for h=1!
    t_val = (math.sqrt(13) - 1) / 6 # from earlier! wait let's solve directly
    # Face areas of (0,0,0),(1,0,0),(0,1,0),(0,0,1):
    # opp (0,0,0): equilateral face side sqrt(2), area = sqrt(3)/2
    # opp (1,0,0), (0,1,0), (0,0,1): right triangles, area = 1/2 each
    # So incenter I has barycentric coords proportional to (sqrt(3)/2, 1/2, 1/2, 1/2):
    lam_I = np.array([math.sqrt(3), 1.0, 1.0, 1.0]) / (3.0 + math.sqrt(3))
    # For isotropic point: from sum (y_i-1)/(y_i+1) = 1, y_0 = (1+s)/(s y), y = sqrt((2+s)/s):
    s_sol = brentq(lambda s: ((1+s)/(s*math.sqrt((2+s)/s)) - 1)/((1+s)/(s*math.sqrt((2+s)/s)) + 1)
                   + 3*(math.sqrt((2+s)/s) - 1)/(math.sqrt((2+s)/s) + 1) - 1.0, 1e-4, 100.0)
    y = math.sqrt((2 + s_sol) / s_sol)
    y0 = (1 + s_sol) / (s_sol * y)
    ts_tet = np.array([(y0 - 1)/2, (y - 1)/2, (y - 1)/2, (y - 1)/2])
    u2_tet = ts_tet / (1 + ts_tet)
    lam_iso = (1 - u2_tet) / 3.0
    print(f"  h=1 trirectangular tet: s={s_sol:.8f}, u^2={np.round(u2_tet, 6)}")
    print(f"    barycentric lam_iso = {np.round(lam_iso, 8)}")
    print(f"    barycentric lam_I   = {np.round(lam_I, 8)} (incenter)")
    print(f"    p_iso == Incenter? {np.allclose(lam_iso, lam_I, atol=1e-4)}")

probe_b3_exact()

print("\n================ 5. B4: HIGH-PRECISION 9-CASE CHECK & 4D EXACT 10 COMPANIONS ================")
def probe_b4_highprec():
    # Use mpmath (via sympy.mpmath or mpmath) for 50-digit check on Cases #5, #8, #11, #13, #75!
    import mpmath as mp
    mp.mp.dps = 40
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/flat_boxes.json") as f:
        data = json.load(f)

    def make_simplex_mp(u_list):
        u = mp.matrix([mp.mpf(str(x)) for x in u_list])
        nrm = mp.sqrt(sum(u[i]**2 for i in range(4)))
        u = u / nrm
        # Householder reflection mapping e0 to u
        e0 = mp.matrix([1, 0, 0, 0])
        v = e0 - u
        if sum(v[i]**2 for i in range(4)) < mp.mpf('1e-30'):
            H = mp.eye(4)
        else:
            v = v / mp.sqrt(sum(v[i]**2 for i in range(4)))
            H = mp.eye(4) - 2 * v * v.T
        B = H[:, 1:] # 4x3 orthonormal columns perp to u
        X = []
        q = []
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

    def newton_mp(p0, X, q, maxit=40):
        p = [mp.mpf(str(x)) for x in p0]
        for _ in range(maxit):
            g, H = grad_hess_mp(p, X, q)
            gn = mp.sqrt(sum(x**2 for x in g))
            if gn < mp.mpf('1e-32'):
                return p, gn, H
            try:
                step = mp.lu_solve(H, mp.matrix(g))
            except Exception:
                return None, gn, H
            p = [p[j] - step[j] for j in range(3)]
            if mp.sqrt(sum(x**2 for x in p)) > 50:
                return None, gn, H
        g, H = grad_hess_mp(p, X, q)
        return p, mp.sqrt(sum(x**2 for x in g)), H

    two_comp_ids = [i for i, rec in enumerate(data) if len(rec["boxes"]) == 2]
    print(f"  All {len(two_comp_ids)} '2-companion' cases in flat_boxes.json: {two_comp_ids}")
    for idx in two_comp_ids:
        rec = data[idx]
        u, B, X, q = make_simplex_mp(rec["u"])
        # Generate seeds in float64 across scales 1e-6 to 0.5
        X_np = np.array([[float(c) for c in row] for row in X])
        q_np = np.array([float(c) for c in q])
        rng = np.random.default_rng(1000 + idx)
        # First fast float64 search to locate candidate basins, then polish in 40-digit mpmath!
        def g_np(p):
            diff = p[None, :] - X_np
            r2 = np.sum(diff**2, axis=1)
            return -np.sum((q_np * r2**(-1.5))[:, None] * diff, axis=0)
        dirs = rng.normal(size=(250, 3))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        scales = np.concatenate([np.full(50, 1e-5), np.full(50, 1e-4), np.full(50, 1e-3), np.full(50, 1e-2), np.full(50, 1e-1)])
        cands = []
        for s_vec in dirs * scales[:, None]:
            sol = root(g_np, s_vec, tol=1e-13)
            if sol.success and np.linalg.norm(sol.x) > 1e-7:
                if all(np.linalg.norm(sol.x - c) > 1e-6 for c in cands):
                    cands.append(sol.x)
        # Polish all candidates in 40-digit mpmath!
        true_roots = []
        for c in cands:
            p, gn, H = newton_mp(c, X, q)
            if p is not None and gn < mp.mpf('1e-28'):
                pn = mp.sqrt(sum(x**2 for x in p))
                if pn > mp.mpf('1e-12'):
                    detH = mp.det(H)
                    if abs(detH) > mp.mpf('1e-25'):
                        if all(mp.sqrt(sum((p[j]-r[0][j])**2 for j in range(3))) > mp.mpf('1e-10') for r in true_roots):
                            true_roots.append((p, pn, 1 if detH > 0 else -1))
        norms = [f"{float(r[1]):.3e}" for r in true_roots]
        inds = [r[2] for r in true_roots]
        print(f"    Case #{idx:2d}: 40-digit VERIFIED non-origin roots = {len(true_roots)}, indices={inds}, |p|={norms}")

    # 4D REGULAR 4-SIMPLEX (N=5, alpha=1, D=4): FIND EXACT ALGEBRAIC COORDINATES OF ALL 10 COMPANIONS!
    print("\n  --- 4D REGULAR 4-SIMPLEX (D=4, N=5, alpha=1) EXACT 10 COMPANIONS ---")
    # Place regular 4-simplex vertices in R^5 on hyperplane sum x_i = 0:
    # v_i = e_i - (1/5)(1,1,1,1,1), |v_i|^2 = 4/5. Equal charges q_i = 1!
    # Look along edge-midpoint rays p(t) = t * (v_0 + v_1) = t * (3/5, 3/5, -2/5, -2/5, -2/5)!
    t_sym = sp.Symbol('t', real=True)
    # Wait: p = s * (1, 1, -2/3, -2/3, -2/3) ... better: p = t * (v0 + v1)
    # Distances squared |p - v_i|^2:
    # v_i . v_j = 4/5 if i=j else -1/5
    # |v0 + v1|^2 = 4/5 + 4/5 - 2/5 = 6/5
    # (v0 + v1) . v0 = 4/5 - 1/5 = 3/5 (for i=0,1)
    # (v0 + v1) . v2 = -1/5 - 1/5 = -2/5 (for i=2,3,4)
    # So |t(v0+v1) - v0|^2 = (6/5)t^2 - 2*(3/5)t + 4/5 = (2/5)(3t^2 - 3t + 2)
    #    |t(v0+v1) - v2|^2 = (6/5)t^2 + 2*(2/5)t + 4/5 = (2/5)(3t^2 + 2t + 2)
    # Potential V(t) = 2 / |p - v0|^2 + 3 / |p - v2|^2 (since alpha = 1, V = sum |p - v_i|^(-2)!)
    V_edge = 2 / (3*t_sym**2 - 3*t_sym + 2) + 3 / (3*t_sym**2 + 2*t_sym + 2)
    dV_edge = sp.factor(sp.diff(V_edge, t_sym))
    print("  4D regular 4-simplex edge-midpoint ray dV/dt =", dV_edge)
    # Solve numerator = 0!
    num_edge = sp.numer(dV_edge)
    sols_edge = sp.solve(num_edge, t_sym)
    print("  Exact solutions along each of the 10 edge-midpoint rays:", sols_edge)
    for sol in sols_edge:
        if sol != 0 and sol.is_real:
            # Check Hessian in 4D orthogonal space!
            print(f"    t* = {sol} ~ {float(sol):.8f}")
    # Also check facet rays p = t * v_0 (5 vertices / opposite 3-facets):
    # |t v0 - v0|^2 = (4/5)(t-1)^2, |t v0 - v1|^2 = (4/5)t^2 + (2/5)t + 4/5 = (2/5)(2t^2 + t + 2)
    V_vert = 1 / (2*(t_sym - 1)**2) + 4 / (2*t_sym**2 + t_sym + 2)
    dV_vert = sp.factor(sp.diff(V_vert, t_sym))
    print("  4D regular 4-simplex vertex/facet ray dV/dt =", dV_vert)
    sols_vert = sp.solve(sp.numer(dV_vert), t_sym)
    print("  Exact real solutions along vertex rays:", [s for s in sols_vert if s.is_real])

probe_b4_highprec()
