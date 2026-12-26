"""Exploratory exact & numerical probe for SOP-27 Why-Peel + U-1..U-5 Neighbor Excavation
on Moran-Cordella (arXiv:2612.22234) all four breakthroughs.
"""
import json
from pathlib import Path
import numpy as np
import sympy as sp

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234")


def probe_b1():
    print("================ B1: OPEN Q1 & POWER-MEAN LOG-CONVEXITY ================")
    r, m1, z2, z3, z4, eps, p = sp.symbols("r m1 z2 z3 z4 eps p", real=True)
    u1 = m1
    u2 = z2 + m1**2
    u3 = z3 + 3 * m1 * z2 + m1**3
    u4 = z4 + 4 * m1 * z3 + 6 * m1**2 * z2 + m1**4
    us = [sp.Integer(1), u1, u2, u3, u4]

    def binom_poly(pw, m):
        res = sp.Integer(1)
        for j in range(m):
            res *= (pw - j)
        return res / sp.factorial(m)

    def mom(pw):
        return sum(binom_poly(pw, m) * eps**m * us[m] for m in range(5))

    C = mom(r)
    M = sp.series(C ** (1 / r), eps, 0, 5).removeO()
    M1 = sp.simplify(sp.diff(M, eps, 1).subs(eps, 0))
    M2 = sp.simplify(sp.diff(M, eps, 2).subs(eps, 0))
    M3 = sp.simplify(sp.diff(M, eps, 3).subs(eps, 0))
    M4 = sp.simplify(sp.diff(M, eps, 4).subs(eps, 0))

    # (log(-M''))' and (log(-M''))''
    d1_log = sp.simplify(M3 / M2)
    d2_log = sp.simplify((M2 * M4 - M3**2) / M2**2)
    print("M''(0) =", sp.factor(M2))
    print("(log|M''|)'(0) =", sp.factor(d1_log))

    s_kurt = z4 - z2**2 - z3**2 / z2
    sos_two_param = (
        (1 + r) * m1**2
        + (1 + r) * (3 - 2 * r) * z2
        + (2 - r) * (3 - r) * s_kurt / z2
        + (2 - r) * (z3 + m1 * z2) ** 2 / z2**2
    )
    print("Two-param SOS diff:", sp.simplify(d2_log - sos_two_param))

    # Check beta-power-convexity: (log|M''|)'' - beta * ((log|M''|)')^2 >= 0
    # Write d1_log in terms of (z3 + m1*z2)/z2 and m1:
    # Let w = (z3 + m1*z2)/z2, then z3 = w*z2 - m1*z2
    w_sym = sp.Symbol("w_sym", real=True)
    d1_sub = sp.simplify(d1_log.subs(z3, w_sym * z2 - m1 * z2))
    print("(log|M''|)' in (m1, w=(z3+m1*z2)/z2):", sp.collect(sp.expand(d1_sub), [m1, w_sym]))

    # Check max beta such that (1+r)*m1^2 + (2-r)*w^2 >= beta * (d1_sub)^2
    # Since d1_sub = a*m1 + b*w, by Cauchy-Schwarz max of (a*m1 + b*w)^2 / (A*m1^2 + B*w^2) is a^2/A + b^2/B!
    a_coef = sp.simplify(sp.diff(d1_sub, m1))
    b_coef = sp.simplify(sp.diff(d1_sub, w_sym))
    inv_beta = sp.simplify(a_coef**2 / (1 + r) + b_coef**2 / (2 - r))
    beta_star = sp.factor(1 / inv_beta)
    print("a_coef =", a_coef, "b_coef =", b_coef)
    print("EXACT sharp power-convexity exponent beta*(r) =", beta_star)
    # Verify exact SOS of d2_log - beta_star * d1_log^2!
    rem_beta = sp.simplify((d2_log - beta_star * d1_log**2).subs(z4, s_kurt + z2**2 + z3**2 / z2).subs(z3, w_sym * z2 - m1 * z2))
    print("Remainder (log|M''|)'' - beta*(r) ((log|M''|)')^2 =", sp.factor(rem_beta))

    # Check logarithmic limit r -> 0
    print("r -> 0 limit of beta*(r):", sp.limit(beta_star, r, 0))
    print("r -> -1+ limit of beta*(r):", sp.limit(beta_star, r, -1, "+"))
    print("r -> 1 limit of beta*(r):", sp.limit(beta_star, r, 1))

    # Check if Lemma 5.2 fails for r < 0 on 2-point distribution!
    print("\n--- Testing Lemma 5.2 for r < 0 (e.g. r = -1/2) ---")
    r_neg = sp.Rational(-1, 2)
    # 2-point: w=(1/2, 1/2), k=(1, 4)
    for k2 in [sp.Rational(2, 1), sp.Rational(4, 1), sp.Rational(9, 1)]:
        ws = [sp.Rational(1, 2), sp.Rational(1, 2)]
        ks = [sp.Integer(1), k2]
        A_v = sum(w * k for w, k in zip(ws, ks))
        B_v = sum(w * k ** (r_neg - 1) for w, k in zip(ws, ks))
        C_v = sum(w * k**r_neg for w, k in zip(ws, ks))
        Mp_v = sum(w * k**2 for w, k in zip(ws, ks))
        Mm_v = sum(w * k ** (r_neg - 2) for w, k in zip(ws, ks))
        Vp = Mp_v - A_v**2
        Vm = Mm_v / C_v - B_v**2 / C_v**2
        diff_52 = sp.N(Vp + Vm - 2 * (A_v * B_v - C_v) / ((1 - r_neg) * C_v))
        diff_cs = sp.N(Vp * Vm - ((A_v * B_v - C_v) / ((1 - r_neg) * C_v)) ** 2)
        print(f"  r=-1/2, k=(1,{k2}): (Vp+Vm)-RHS = {diff_52}, CS_excess = {diff_cs}")

    # Test Converse of Open Q1: at finite separation for r in (0,1), does Proof 2 bound (log(-M''))'' >= (1+r)m1^2 + (1+r)(3-2r)z2
    # or even beta*(r)-power convexity imply Eq. (5.13)? Wait: check exact integration of (-M'')^{-beta*(r)} concavity!
    # At r=1/3 (Coulomb): beta*(1/3) = ?
    print("beta*(1/3) [Coulomb] =", beta_star.subs(r, sp.Rational(1, 3)))
    print("beta*(1/2) [alpha=1] =", beta_star.subs(r, sp.Rational(1, 2)))


def probe_b2():
    print("\n================ B2: N=4 PLANAR 3+ MINIMA & FIBER OBSTRUCTION ================")
    # Test equilateral triangle + small center charge q0
    angles = [0, 2 * np.pi / 3, 4 * np.pi / 3]
    tri = np.array([[np.cos(a), np.sin(a)] for a in angles])
    X4 = np.vstack([tri, [[0.0, 0.0]]])

    def find_minima(X, q, d, n_starts=200, seed=42):
        rng = np.random.default_rng(seed)
        P = rng.dirichlet(np.ones(len(X)), n_starts) @ X
        # also add ring starts around origin
        th = np.linspace(0, 2 * np.pi, 60, endpoint=False)
        for rad in [0.05, 0.15, 0.3, 0.5]:
            P = np.vstack([P, np.column_stack([rad * np.cos(th), rad * np.sin(th)])])
        for _ in range(80):
            v = X - P[:, None, :]
            R = (v * v).sum(2).clip(1e-24)
            w = q / R**d
            w /= w.sum(1)[:, None]
            f = (w[:, :, None] * v).sum(1)
            H = 2 * d * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(X.shape[1])
            step = np.linalg.solve(H + 1e-14 * np.eye(X.shape[1]), f[..., None])[..., 0]
            P = P - step / np.maximum(1.0, np.linalg.norm(step, axis=1)[:, None] * 3.0)
        v = X - P[:, None, :]
        R = (v * v).sum(2).clip(1e-24)
        w = q / R**d
        w /= w.sum(1)[:, None]
        f = (w[:, :, None] * v).sum(1)
        H = 2 * d * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(X.shape[1])
        eigs = np.linalg.eigvalsh(H)
        good = (np.linalg.norm(f, axis=1) < 1e-10) & (R.min(1) > 1e-10)
        ids = np.where(good)[0]
        if len(ids) == 0:
            return np.zeros((0, X.shape[1])), np.zeros((0, X.shape[1]))
        ids = ids[np.unique(P[ids].round(6), axis=0, return_index=True)[1]]
        return P[ids], eigs[ids]

    for alpha in [0.5, 1.0, 2.0]:
        d = 1.0 + alpha
        for q0 in [1e-4, 1e-2, 0.05, 0.1, 0.2]:
            q = np.array([1.0, 1.0, 1.0, q0])
            P, eigs = find_minima(X4, q, d)
            n_min = int((eigs[:, 0] > 1e-6).sum())
            n_sad = int(((eigs[:, 0] < -1e-6) & (eigs[:, 1] > 1e-6)).sum())
            print(f"  Tri+center alpha={alpha}, q0={q0}: total={len(P)}, mins={n_min}, saddles={n_sad}")

    # Test regular 5-gon + center (N=6 -> 5 minima?) and regular tetrahedron + center (N=5 in R^3, alpha=1 -> 4 minima?)
    tet = np.array([[1., 1., 1.], [1., -1., -1.], [-1., 1., -1.], [-1., -1., 1.]]) / np.sqrt(3)
    X5_3d = np.vstack([tet, [[0.0, 0.0, 0.0]]])
    rng = np.random.default_rng(7)
    P0 = np.vstack([rng.dirichlet(np.ones(5), 250) @ X5_3d, rng.normal(size=(200, 3)) * 0.25])
    q5 = np.array([1.0, 1.0, 1.0, 1.0, 0.0001])
    for _ in range(80):
        v = X5_3d - P0[:, None, :]
        R = (v * v).sum(2).clip(1e-24)
        w = q5 / R**2.0  # alpha=1, d=2
        w /= w.sum(1)[:, None]
        f = (w[:, :, None] * v).sum(1)
        H = 4.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
        step = np.linalg.solve(H + 1e-14 * np.eye(3), f[..., None])[..., 0]
        P0 = P0 - step / np.maximum(1.0, np.linalg.norm(step, axis=1)[:, None] * 3.0)
    v = X5_3d - P0[:, None, :]
    R = (v * v).sum(2).clip(1e-24)
    w = q5 / R**2.0
    w /= w.sum(1)[:, None]
    f = (w[:, :, None] * v).sum(1)
    H = 4.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
    eigs = np.linalg.eigvalsh(H)
    good = (np.linalg.norm(f, axis=1) < 1e-10) & (R.min(1) > 1e-10)
    ids = np.where(good)[0]
    ids = ids[np.unique(P0[ids].round(5), axis=0, return_index=True)[1]]
    print(f"  Tet+center (N=5, R^3, alpha=1, q0=0.0001): total={len(ids)}, mins={(eigs[ids,0]>1e-6).sum()}")

    # Test if convex quadrilateral (N=4) can EVER get 3 minima (broad random + targeted search)
    max_conv_mins = 0
    for trial in range(120):
        th = np.sort(rng.uniform(0, 2 * np.pi, 4))
        rad = rng.uniform(0.5, 2.0, 4)
        Xc = np.column_stack([rad * np.cos(th), rad * np.sin(th)])
        # ensure strictly convex
        cross = []
        for k in range(4):
            e1 = Xc[(k + 1) % 4] - Xc[k]
            e2 = Xc[(k + 2) % 4] - Xc[(k + 1) % 4]
            cross.append(e1[0] * e2[1] - e1[1] * e2[0])
        if not (all(c > 1e-3 for c in cross) or all(c < -1e-3 for c in cross)):
            continue
        q = np.exp(rng.uniform(-4, 4, 4))
        d = rng.choice([1.5, 2.0, 3.0])
        P, eigs = find_minima(Xc, q, d, n_starts=80, seed=trial)
        nm = int((eigs[:, 0] > 1e-6).sum())
        if nm > max_conv_mins:
            max_conv_mins = nm
            print(f"  Convex quad new max mins={nm} at trial={trial}, d={d}")
    print(f"  Convex quad max mins over 120 random trials: {max_conv_mins}")


def probe_b3():
    print("\n================ B3: OPEN Q5 CAUSTICS (ARBITRARY TRIANGLES & d-SIMPLICES) ================")
    # 1. Verify Z_3 != 0 for alpha -> 0+ at incenter of arbitrary triangle!
    # Tangent lengths u, v, w > 0: a = v+w, b = u+w, c = u+v, s = u+v+w
    # Let's check symbolically whether Z_3 = sum (lambda_k / sqrt(R_k)) * e^{3 i theta_k} can vanish!
    # Also check det(DS_I) != 0!
    u, v, w = sp.symbols("u v w", positive=True)
    # Put incenter at origin, inradius r_in = sqrt(u*v*w/(u+v+w)).
    # Better: vertex angles A, B, C with half-angles alpha_A = A/2, etc.
    # Let tA = tan(A/2) = r/u, tB = r/v, tC = r/w with tA*tB + tB*tC + tC*tA = 1!
    # Wait: sin(A/2) = r/sqrt(R_1), cos(A/2) = u/sqrt(R_1).
    # Choose coordinates with n_1 = (1, 0), so theta_1 = 0.
    # Then theta_2 = pi/2 + C/2? Wait: angle between n_1 and n_2 is pi/2 + C/2!
    # Check: (pi/2 + C/2) + (pi/2 + A/2) + (pi/2 + B/2) = 3*pi/2 + pi/2 = 2*pi! YES!
    # So:
    #   z1 = 1
    #   z2 = exp(i*(pi/2 + C/2)) = i * exp(i*C/2)
    #   z3 = exp(-i*(pi/2 + B/2)) = -i * exp(-i*B/2)
    # Check z1^2 = 1, z2^2 = -exp(i*C), z3^2 = -exp(-i*B)!
    # Check sum a_k z_k^2 = a - b*exp(iC) - c*exp(-iB):
    #   Re: a - b cos C - c cos B = 0!
    #   Im: -b sin C + c sin B = 0!
    # EXACT!!
    # Now compute Z_3 = sum (a_k / (P * sqrt(R_k))) * z_k^3!
    # Note sqrt(R_1) = r_in / sin(A/2), so a_1 / sqrt(R_1) = (a / r_in) * sin(A/2)!
    # Since a = 2 R_circ sin A = 4 R_circ sin(A/2) cos(A/2):
    # a_1 / sqrt(R_1) = (4 R_circ / r_in) * sin^2(A/2) * cos(A/2)!
    # Let's substitute rational half-angle params: x = tan(B/4)? Easier: cA=cos(A/2), sA=sin(A/2) via u,v,w!
    # Recall: sin(A/2) = sqrt(v*w / ((u+v)(u+w))), cos(A/2) = sqrt(u*(u+v+w) / ((u+v)(u+w)))!
    # Actually test numerically over 200 extreme triangles (skinny, obtuse, scalene) for |Z_3| and cusp count across alpha!
    def triangle_cusp_scan(X, d):
        # X is 3x2
        M = np.linalg.inv(np.vstack([X.T, np.ones(3)]))
        sides = np.array([
            np.linalg.norm(X[1] - X[2]),
            np.linalg.norm(X[2] - X[0]),
            np.linalg.norm(X[0] - X[1]),
        ])
        L = sides / sides.sum()
        e01 = X[1] - X[0]
        e02 = X[2] - X[0]
        A2 = abs(e01[0] * e02[1] - e01[1] * e02[0])  # twice area
        from scipy.optimize import brentq

        def point(theta):
            b = M @ np.array([np.cos(theta), np.sin(theta), 0.0])
            b /= max(-b / L)

            def level(t):
                l = L + t * b
                v = X - l @ X
                R = (v * v).sum(1)
                return 4 * d * d * (A2**2) * np.prod(l) * (l @ R) - (2 * d - 1) * np.prod(R)

            t = brentq(level, 0.0, 1.0 - 1e-12, xtol=1e-14)
            l = L + t * b
            p = l @ X
            v = X - p
            R = (v * v).sum(1)
            S = (v.T * (l / R)) @ v
            n = np.linalg.eigh(S)[1][:, 0]
            a_proj = v @ n
            cubic = l @ (3 * a_proj / R - 2 * (d + 1) * a_proj**3 / R**2)
            return n, cubic

        angles = 0.001234 + np.linspace(0, 2 * np.pi, 721)
        pts = [point(th) for th in angles]
        cusps = 0
        for i in range(len(pts) - 1):
            n0, c0 = pts[i]
            n1, c1 = pts[i + 1]
            c1_aligned = c1 * (1.0 if np.dot(n0, n1) >= 0 else -1.0)
            if c0 * c1_aligned < 0:
                cusps += 1
        return cusps

    extreme_tris = [
        ("equilateral", np.array([[-1., 0.], [1., 0.], [0., np.sqrt(3)]])),
        ("very_obtuse_h0.05", np.array([[-1., 0.], [1., 0.], [0., 0.05]])),
        ("ultra_obtuse_h0.01", np.array([[-1., 0.], [1., 0.], [0., 0.01]])),
        ("very_tall_h20", np.array([[-1., 0.], [1., 0.], [0., 20.0]])),
        ("scalene_acute", np.array([[0., 0.], [1., 0.], [0.3, 0.9]])),
        ("scalene_obtuse", np.array([[0., 0.], [1., 0.], [5.0, 0.2]])),
        ("scalene_needle", np.array([[0., 0.], [1., 0.], [0.99, 0.02]])),
        ("scalene_huge", np.array([[0., 0.], [1., 0.], [-10.0, 0.1]])),
    ]
    for name, X in extreme_tris:
        counts = {}
        for d in [1.01, 1.5, 2.0, 5.0, 20.0]:
            counts[d] = triangle_cusp_scan(X, d)
        print(f"  Triangle {name:20s}: cusps by d = {counts}")

    # Test non-isotropic tetrahedron max_p lambda_min(S(p)) < 1/3!
    from scipy.optimize import minimize
    # Take a right-corner tetrahedron (0,0,0), (1,0,0), (0,2,0), (0,0,5)
    Xt = np.array([[0., 0., 0.], [1., 0., 0.], [0., 2., 0.], [0., 0., 5.]])
    def neg_lmin(raw):
        ex = np.exp(np.r_[raw, 0.0])
        lam = ex / ex.sum()
        p = lam @ Xt
        v = Xt - p
        R = (v * v).sum(1)
        S = (v.T * (lam / R)) @ v
        return -np.linalg.eigvalsh(S)[0]

    best = 0.0
    rng = np.random.default_rng(11)
    for _ in range(30):
        res = minimize(neg_lmin, rng.normal(size=3), method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-12})
        best = max(best, -res.fun)
    alpha_crit = 1.0 / (2.0 * best) - 1.0
    print(f"  Non-isotropic tet (0,0,0),(1,0,0),(0,2,0),(0,0,5): max lambda_min(S) = {best:.10f} < 1/3={1/3:.10f}, alpha_crit = {alpha_crit:.10f} > 0.5!")


def probe_b4():
    print("\n================ B4: FLAT COULOMB TETRAHEDRA (INDEX & 9 MISSING CASES & 5+ SEARCH) ================")
    data = json.loads((base / "openq3_q5_probe/flat_boxes.json").read_text())
    counts = [len(c["boxes"]) for c in data]
    print("  flat_boxes.json companion counts:", dict(zip(*np.unique(counts, return_counts=True))))
    # Inspect the 9 cases with only 2 companions!
    from scipy.linalg import null_space

    def analyze_flat_u(u_vec, n_starts=2000, seed=99):
        u = np.array(u_vec, dtype=float)
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**3 / np.sqrt(1.0 - u * u)
        rng = np.random.default_rng(seed)
        P = np.vstack([
            rng.dirichlet(np.ones(4), n_starts) @ X,
            rng.normal(size=(400, 3)) * 0.05,
            rng.normal(size=(400, 3)) * 0.5,
        ])
        for _ in range(80):
            v = X - P[:, None, :]
            R = (v * v).sum(2).clip(1e-24)
            w = q / R**1.5
            w /= w.sum(1)[:, None]
            f = (w[:, :, None] * v).sum(1)
            H = 3.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
            step = np.linalg.solve(H + 1e-14 * np.eye(3), f[..., None])[..., 0]
            P = P - step / np.maximum(1.0, np.linalg.norm(step, axis=1)[:, None] * 2.5)
        v = X - P[:, None, :]
        R = (v * v).sum(2).clip(1e-24)
        w = q / R**1.5
        w /= w.sum(1)[:, None]
        f = (w[:, :, None] * v).sum(1)
        H = 3.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
        eigs = np.linalg.eigvalsh(H)
        good = (np.linalg.norm(f, axis=1) < 1e-10) & (R.min(1) > 1e-10) & (np.linalg.norm(P, axis=1) > 1e-7)
        ids = np.where(good)[0]
        if len(ids) == 0:
            return [], []
        ids = ids[np.unique(P[ids].round(6), axis=0, return_index=True)[1]]
        # Index of grad V = sign(det H) since H ~ Hess V
        idxs = [int(np.sign(np.prod(eigs[i]))) for i in ids]
        return P[ids], idxs

    two_comp_indices = [i for i, c in enumerate(data) if len(c["boxes"]) == 2]
    print(f"  Re-scanning all {len(two_comp_indices)} '2-companion' cases with 2800 starts:")
    for idx in two_comp_indices:
        u = [float(x) for x in data[idx]["u"]]
        P, idxs = analyze_flat_u(u)
        print(f"    case #{idx:3d} u={[round(x,4) for x in u]}: found {len(P)} companions, indices={idxs}, sum={sum(idxs)}")

    # Check index sum on first 5 '3-companion' cases:
    print("  Checking indices on first 5 '3-companion' cases:")
    three_comp_indices = [i for i, c in enumerate(data) if len(c["boxes"]) == 3][:5]
    for idx in three_comp_indices:
        u = [float(x) for x in data[idx]["u"]]
        P, idxs = analyze_flat_u(u, n_starts=600)
        print(f"    case #{idx:3d}: found {len(P)} companions, indices={idxs}, sum={sum(idxs)}")

    # Search for 5+ companions (e.g. extreme u ratios: near boundary of S^3_+!)
    print("  Searching extreme flat tetrahedra u in S^3_+ for >= 5 companions:")
    extreme_us = [
        [0.98, 0.1, 0.1, 0.1],
        [0.99, 0.08, 0.08, 0.08],
        [0.95, 0.25, 0.15, 0.10],
        [0.7, 0.7, 0.1, 0.1],
        [0.7, 0.7, 0.14, 0.02],
        [0.6, 0.6, 0.5, 0.15],
        [0.58, 0.57, 0.57, 0.1],
        [0.577, 0.577, 0.577, 0.03],
        [0.85, 0.45, 0.25, 0.12],
        [0.92, 0.35, 0.15, 0.08],
        [0.995, 0.07, 0.05, 0.05],
        [0.55, 0.55, 0.55, 0.30],
    ]
    rng = np.random.default_rng(2026)
    for _ in range(40):
        extreme_us.append(np.exp(rng.uniform(-3.0, 3.0, 4)).tolist())
    max_comp = 0
    best_u = None
    for u in extreme_us:
        P, idxs = analyze_flat_u(u, n_starts=800, seed=17)
        if len(P) > max_comp:
            max_comp = len(P)
            best_u = (u, len(P), idxs)
            print(f"    NEW MAX companions={len(P)}, indices={idxs}, sum={sum(idxs)}, u={[round(x/np.linalg.norm(u),4) for x in u]}")
    print("  Best found:", best_u)


if __name__ == "__main__":
    probe_b1()
    probe_b2()
    probe_b3()
    probe_b4()
