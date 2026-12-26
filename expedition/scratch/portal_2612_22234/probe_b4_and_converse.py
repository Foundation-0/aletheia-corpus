import json
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import root
import mpmath as mp

print("================ 1. B4: 40-DIGIT RESOLUTION OF ALL 9 '2-COMPANION' CASES ================")
def check_b4_complete():
    mp.mp.dps = 40
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/flat_boxes.json") as f:
        data = json.load(f)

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
        X_np = np.array([[float(c) for c in row] for row in X])
        q_np = np.array([float(c) for c in q])
        rng = np.random.default_rng(1000 + idx)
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
        true_roots = []
        for c in cands:
            p, gn, H = newton_mp(c, X, q)
            if p is not None and gn < mp.mpf('1e-28'):
                pn = mp.sqrt(sum(x**2 for x in p))
                if pn > mp.mpf('1e-10'):
                    detH = mp.det(H)
                    if abs(detH) > mp.mpf('1e-20'):
                        if all(mp.sqrt(sum((p[j]-r[0][j])**2 for j in range(3))) > mp.mpf('1e-8') for r in true_roots):
                            true_roots.append((p, pn, 1 if detH > 0 else -1))
        norms = [f"{float(r[1]):.3e}" for r in true_roots]
        inds = [r[2] for r in true_roots]
        print(f"    Case #{idx:2d} (json had {len(rec['boxes'])}): 40-digit VERIFIED roots = {len(true_roots)}, indices={inds}, |p|={norms}")

    # 4D REGULAR 4-SIMPLEX (D=4, N=5, alpha=1) EXACT 10 COMPANIONS!
    print("\n  --- 4D REGULAR 4-SIMPLEX (D=4, N=5, alpha=1) EXACT 10 COMPANIONS ---")
    t_sym = sp.Symbol('t', real=True)
    V_edge = 2 / (3*t_sym**2 - 3*t_sym + 2) + 3 / (3*t_sym**2 + 2*t_sym + 2)
    dV_edge = sp.factor(sp.diff(V_edge, t_sym))
    print("  Edge-midpoint ray dV/dt =", dV_edge)
    sols_edge = [s for s in sp.solve(sp.numer(dV_edge), t_sym) if s.is_real]
    print("  Exact real edge-ray solutions:", sols_edge)
    V_vert = 1 / (2*(t_sym - 1)**2) + 4 / (2*t_sym**2 + t_sym + 2)
    dV_vert = sp.factor(sp.diff(V_vert, t_sym))
    sols_vert = [s for s in sp.solve(sp.numer(dV_vert), t_sym) if s.is_real]
    print("  Vertex/facet ray dV/dt =", dV_vert)
    print("  Exact real vertex-ray solutions:", [f"{s} ~ {float(s):.6f}" for s in sols_vert])

    vs = [sp.Matrix([sp.Integer(1 if j==i else 0) - sp.Rational(1, 5) for j in range(5)]) for i in range(5)]
    b1 = sp.Matrix([3, 3, -2, -2, -2])
    b2 = sp.Matrix([1, -1, 0, 0, 0])
    b3 = sp.Matrix([0, 0, 1, -1, 0])
    def hess_quad(p_vec, w_vec):
        val = sp.Integer(0)
        w2 = (w_vec.T * w_vec)[0]
        for vi in vs:
            diff = p_vec - vi
            r2 = (diff.T * diff)[0]
            dw = (diff.T * w_vec)[0]
            val += 2 * (4 * dw**2 / r2**3 - w2 / r2**2)
        return sp.simplify(val / w2)
    for s in sols_edge:
        if s != 0:
            p_s = s * (vs[0] + vs[1])
            e1, e2, e3 = hess_quad(p_s, b1), hess_quad(p_s, b2), hess_quad(p_s, b3)
            morse = sum(1 for x in [float(e1), float(e2), float(e3), float(e3)] if x < 0)
            sgn = (-1)**morse
            print(f"  Edge-midpoint root t* = {s} ~ {float(s):.8f}:")
            print(f"    eig_rad={e1} ({float(e1):.4f}), eig_edge={e2} ({float(e2):.4f}), eig_tri(x2)={e3} ({float(e3):.4f}), Morse={morse}, idx={sgn}")

    # Check if ANY 3D flat Coulomb tetrahedron achieves >= 5 companions (i.e. 6+ total equilibria)!
    print("\n  --- SEARCHING FOR >= 5 COMPANIONS ON 3D FLAT COULOMB TETRAHEDRA ---")
    rng = np.random.default_rng(777)
    max_comp = 0
    best_u = None
    # Try extreme shapes: 1 large u_i, 2 large + 2 small, 3 equal + 1 different (C_3v symmetry!), near-regular
    test_us = []
    for a in [0.1, 0.2, 0.3, 0.4, 0.45, 0.55, 0.65, 0.75, 0.85, 0.92, 0.97]:
        # C_3v symmetric: u = (a, b, b, b) with a^2 + 3b^2 = 1
        b = math.sqrt((1 - a*a) / 3.0)
        test_us.append((f"C3v_a={a}", [a, b, b, b]))
    for a in [0.1, 0.2, 0.3, 0.4, 0.6, 0.68]:
        # D_2d symmetric: u = (a, a, b, b) with 2a^2 + 2b^2 = 1
        b = math.sqrt((1 - 2*a*a) / 2.0)
        test_us.append((f"D2d_a={a}", [a, a, b, b]))
    for k in range(25):
        u_r = np.abs(rng.normal(size=4)) + 0.05
        u_r /= np.linalg.norm(u_r)
        test_us.append((f"rand_{k}", u_r.tolist()))

    for name, u_l in test_us:
        u_np = np.array(u_l, dtype=float)
        u_np /= np.linalg.norm(u_np)
        e0 = np.array([1.0, 0.0, 0.0, 0.0])
        v = e0 - u_np
        v /= np.linalg.norm(v)
        B = (np.eye(4) - 2 * np.outer(v, v))[:, 1:]
        X = (u_np / (1 - u_np**2))[:, None] * B
        q = u_np**3 / np.sqrt(1 - u_np**2)
        def g_np(p):
            diff = p[None, :] - X
            r2 = np.sum(diff**2, axis=1)
            return -np.sum((q * r2**(-1.5))[:, None] * diff, axis=0)
        def H_np(p):
            diff = p[None, :] - X
            r2 = np.sum(diff**2, axis=1)
            H = np.zeros((3, 3))
            for i in range(4):
                H += (3*q[i]*r2[i]**(-2.5))*np.outer(diff[i], diff[i]) - (q[i]*r2[i]**(-1.5))*np.eye(3)
            return H
        dirs = rng.normal(size=(120, 3))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        scales = np.concatenate([np.full(30, 1e-4), np.full(30, 1e-3), np.full(30, 1e-2), np.full(30, 1e-1)])
        roots = []
        for s_v in dirs * scales[:, None]:
            sol = root(g_np, s_v, tol=1e-12)
            if sol.success and np.linalg.norm(sol.x) > 1e-5:
                g = g_np(sol.x)
                H = H_np(sol.x)
                eigs = np.linalg.eigvalsh(H)
                if np.linalg.norm(g) < 1e-10 and np.min(np.abs(eigs)) > 1e-7:
                    if all(np.linalg.norm(sol.x - r[0]) > 1e-4 for r in roots):
                        roots.append((sol.x, 1 if np.linalg.det(H) > 0 else -1))
        if len(roots) > max_comp:
            max_comp = len(roots)
            best_u = (name, len(roots), [r[1] for r in roots])
        if name.startswith("C3v") or name.startswith("D2d"):
            if len(roots) != 3:
                print(f"    [{name}]: {len(roots)} companions, inds={[r[1] for r in roots]}")
    print(f"  3D Flat Coulomb Tetrahedra sweep ({len(test_us)} shapes): max companions = {max_comp}, best = {best_u}")

check_b4_complete()

print("\n================ 2. B1 CONVERSE: DOES h''<0 ALONE IMPLY L''(0)+L''(1) > 0? ================")
def check_b1_converse_general():
    # Take M(t) > 0 with M''(t) < 0 and h(t) = (-M''(t))^(-1/3) strictly concave!
    # Wait: earlier our affine h(t) = a + b t ALWAYS gave L''(0) + L''(1) > 0? Let's test systematically with
    # (1) M''(t) = -1/(a + b t)^3 (h affine) AND
    # (2) M''(t) = -(1 + A t(1-t))^(-3) (h strictly concave, peaking in the middle!)
    # (3) Plain M'' strictly concave (M'''' < 0): M''(t) = -1 - c t(1-t) (NOT (-1/3)-convex!)
    # Notice: for ANY M(t) on [0,1], given M0, M1, Mp0, Mp1, Mpp0, Mpp1:
    # u0 = Mp0/M0, u1 = Mp1/M1, d = (u0 - u1 - u0*u1)/(2 - u1), j1/j0 = 1 + u0 - d.
    # Need d > 0 and j1/j0 > 0. Then L''(0) = -2d - Mpp0/M0, L''(1) = -2d/(j1/j0) - Mpp1/M1!
    # Notice for symmetric M(t) = M(1-t): u1 = -u0, d = (2 u0 + u0^2)/(2 + u0) = u0! And j1/j0 = 1!
    # Then L''(0) = L''(1) = -2 u0 - Mpp0/M0!
    # Wait: if M is symmetric with M'(0) > 0, M'(1) = -M'(0) < 0, M'(1/2) = 0, then:
    # M'(0) = int_0^(1/2) (-M''(t)) dt!
    # So L''(0) = (-M''(0) - 2 M'(0)) / M(0) = [ -M''(0) - 2 int_0^(1/2) (-M''(t)) dt ] / M(0)!
    # WAIT A SECOND!! LOOK AT THAT FORMULA FOR SYMMETRIC M(t)!!
    # If -M''(t) is CONVEX (which follows from M'''' < 0!) and symmetric around 1/2:
    # Then -M''(0) >= -M''(t) for ALL t in [0, 1/2], so int_0^(1/2) (-M''(t)) dt < (1/2)(-M''(0)),
    # SO L''(0) = [-M''(0) - 2 int_0^(1/2) (-M''(t)) dt] / M(0) > 0 AUTOMATICALLY!!
    # Now try ASYMMETRIC M(t) with j(1)/j(0) VERY SMALL (huge weight on L''(1) = -2d/(j1/j0) - Mpp1/M1)!
    # If L''(0) > 0 slightly, and L''(1) is VERY NEGATIVE (because j1/j0 << 1!), then L''(0) + L''(1) < 0!!
    # Let's test BOTH M''(t) = -(a + b t)^(-3) (h affine) with M1 << M0 (i.e. c1 < 0 so M(1) is small!)!
    rng = np.random.default_rng(42)
    found_neg_h = None
    for _ in range(50000):
        a = 10**rng.uniform(-2, 1)
        b = 10**rng.uniform(-2, 2)
        # M''(t) = -(a + b t)^(-3) => M'(t) = c1 + 1/(2 b (a + b t)^2), M(t) = c0 + c1*t - 1/(2 b^2 (a + b t))
        # Pick c1, c0 so M(t) > 0 on [0,1] (since M concave, min(M(0), M(1)) > 0 suffices!)
        c1 = rng.uniform(-50, 50)
        m0_base = -1.0 / (2 * b**2 * a)
        m1_base = c1 - 1.0 / (2 * b**2 * (a + b))
        c0_min = max(-m0_base, -m1_base)
        c0 = c0_min + 10**rng.uniform(-3, 2)
        M0 = c0 + m0_base
        M1 = c0 + m1_base
        Mp0 = c1 + 1.0 / (2 * b * a**2)
        Mp1 = c1 + 1.0 / (2 * b * (a + b)**2)
        Mpp0 = -1.0 / a**3
        Mpp1 = -1.0 / (a + b)**3
        u0, u1 = Mp0 / M0, Mp1 / M1
        if abs(2 - u1) < 1e-9: continue
        d = (u0 - u1 - u0 * u1) / (2 - u1)
        j1r = 1 + u0 - d
        if d <= 1e-6 or j1r <= 1e-6: continue
        L0 = -2 * d - Mpp0 / M0
        L1 = -2 * d / j1r - Mpp1 / M1
        if L0 + L1 < -1e-4:
            found_neg_h = (a, b, c0, c1, d, j1r, L0, L1)
            break
    if found_neg_h:
        a, b, c0, c1, d, j1r, L0, L1 = found_neg_h
        print(f"  FOUND COUNTEREXAMPLE! Even h''=0 (affine (-M'')^(-1/3)) gives L''(0)+L''(1) < 0:")
        print(f"    a={a:.4f}, b={b:.4f}, c0={c0:.4f}, c1={c1:.4f}, d={d:.4f}, j1/j0={j1r:.4f}")
        print(f"    L''(0)={L0:.6f}, L''(1)={L1:.6f}, SUM={L0+L1:.6f} < 0!!")
        print("    (Proving Lemma 6.2 / (-1/3)-concavity does NOT imply Eq.(5.13)'s L''(0)+L''(1) > 0!)")
    else:
        print("  WHOA!! 50,000 asymmetric samples of h''=0 ALL had L''(0)+L''(1) >= 0!! Check with M1 -> 0+!")

check_b1_converse_general()

print("\n================ 3. B3: EXACT O(1) CUSP FUNCTION H_3(v,v,v) AS alpha -> 0+ ================")
def check_b3_cusp_limit():
    # Recall: at a point p on the caustic det(H(p)) = 0 with null unit eigenvector v = (cos psi, sin psi):
    # V(x) = sum q_k |x - a_k|^(-2 alpha), with q_k = kappa * lam_k(p) * R_k(p)^d (d = alpha + 1).
    # Third directional derivative of V along v at p:
    # Let c_k = (p - a_k) . v / R_k^(1/2) = -cos(phi_k - psi) where z_k = (a_k - p)/|a_k - p| = e^(i phi_k).
    # Wait: earlier we proved the exact Gegenbauer coefficient of t^3 in (R_k + 2 sqrt(R_k) c_k t + t^2)^(-alpha) is:
    #   R_k^(-alpha - 3/2) * alpha(alpha+1) * [ -alpha * c_k - ((alpha+2)/3) * cos(3 * angle(p-a_k, v)) ]!
    # Wait: multiply by q_k = kappa * lam_k * R_k^(alpha+1):
    #   q_k * R_k^(-alpha - 3/2) = kappa * lam_k * R_k^(-1/2) = kappa * lam_k / |a_k - p|!!
    # OMG!! R_k^(alpha+1) * R_k^(-alpha-3/2) = R_k^(-1/2) INDEPENDENT OF alpha!!
    # Now divide by alpha(alpha+1)*kappa and take alpha -> 0+ (p -> I + O(alpha))!
    # The first term has factor (-alpha) -> 0 as alpha -> 0+!!
    # The second term has factor -(alpha + 2)/3 -> -2/3 as alpha -> 0+!!
    # Let's verify this EXACTLY against explicit numerical 3rd derivative of V(p + t v) on a scalene triangle!
    u_v, v_v, w_v = 2.0, 3.0, 5.0
    r_in = math.sqrt(u_v * v_v * w_v / (u_v + v_v + w_v))
    den3 = v_v**2 + r_in**2
    cos2a2, sin2a2 = (v_v**2 - r_in**2) / den3, 2 * r_in * v_v / den3
    A2 = np.array([-v_v, -r_in])
    A3 = np.array([w_v, -r_in])
    A1 = np.array([-v_v + (u_v + v_v) * cos2a2, -r_in + (u_v + v_v) * sin2a2])
    X = np.array([A1, A2, A3])
    # Exact Omega = nu1 * nu2 * nu3
    den2 = w_v**2 + r_in**2
    nu1 = -1j
    nu2 = (2*r_in*w_v + 1j*(w_v**2 - r_in**2)) / den2
    nu3 = (-2*r_in*v_v + 1j*(v_v**2 - r_in**2)) / den3
    Omega = nu1 * nu2 * nu3
    # At p = I = (0,0), lam = (v+w, u+w, u+v)/(2(u+v+w))
    alpha = 1e-4
    d = alpha + 1.0
    lam = np.array([v_v + w_v, u_v + w_v, u_v + v_v]) / (2 * (u_v + v_v + w_v))
    R = np.sum(X**2, axis=1)
    q = lam * (R**d)
    # Test finite-diff 3rd directional derivative of V(t v) at t=0 for psi = 0.7:
    psi = 0.7
    v_dir = np.array([math.cos(psi), math.sin(psi)])
    eps = 1e-4
    def V_f(p): return float(np.sum(q * np.sum((p[None, :] - X)**2, axis=1)**(-alpha)))
    # 3rd derivative via central difference: (V(2e) - 2V(e) + 2V(-e) - V(-2e)) / (2 e^3)
    d3V = (V_f(2*eps*v_dir) - 2*V_f(eps*v_dir) + 2*V_f(-eps*v_dir) - V_f(-2*eps*v_dir)) / (2 * eps**3)
    # Wait: (1/6) d3V / (alpha * d) should equal Re( (2/3) * e^(-3i psi) * Z_3(I) )? Check sign!
    # Recall c_k = (p - a_k).v / |p - a_k| = -Re(z_k e^(-i psi)), so cos(3 angle(p-a_k, v)) = -Re(z_k^3 e^(-3i psi))!
    # Therefore coeff of t^3 = (1/6) d3V = alpha*d * sum (lam_k/|a_k|) * [ alpha Re(z_k e^(-i psi)) + ((alpha+2)/3) Re(z_k^3 e^(-3i psi)) ]!
    # As alpha -> 0+: (1/6) d3V / (alpha*d) -> (2/3) Re(e^(-3i psi) Z_3(I)) = -(1/(3 r_in)) Re(e^(-3i psi) Omega)!
    pred = -(1.0 / (3.0 * r_in)) * np.real(np.exp(-3j * psi) * Omega)
    actual = (d3V / 6.0) / (alpha * d)
    print(f"  Scalene (u=2,v=3,w=5) at alpha=1e-4, psi=0.7:")
    print(f"    (1/6) d^3V/dt^3 / (alpha*(alpha+1)) = {actual:.8f}")
    print(f"    Exact -(1/(3 r_in)) Re(e^(-3i psi) Omega) = {pred:.8f} (rel err = {abs(actual-pred)/abs(pred):.2e})")

check_b3_cusp_limit()
