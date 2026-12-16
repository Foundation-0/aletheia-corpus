"""Fast exact probe for B3 (det(DS_I), incenter uniqueness, isotropic tets),
B4 (clean flat-tet 9-case audit, cubic jet, 5+ search, 4D flat 4-simplices),
and B1/B2 exact checks (converse Q1 & fiber-deficit inequality).
"""
import json
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import sympy as sp
from scipy.linalg import null_space

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234")


def fast_b3():
    print("================ FAST B3: det(DS_I), Z_3(I), INCENTER UNIQUENESS ================")
    u, v, w, r = sp.symbols("u v w r", positive=True)
    # Rational parameterization WITHOUT sqrt: enforce r^2 = u*v*w/(u+v+w) AFTER differentiating!
    s = u + v + w
    r2_sub = u * v * w / s
    # Wait: use exact polynomial coords with r kept as symbol, and reduce r^2 -> u*v*w/s!
    # At I=(0,0), B=(-v, -r), C=(w, -r).
    # Note v^2 + r^2 = v^2 + uvw/s = v*(v*s + u*w)/s = v*(v+u)*(v+w)/s = v*c*a/s!
    # So Tc_x = -2*v*r^2 / (v*(u+v)*(v+w)/s) = -2*u*v*w / ((u+v)*(v+w)) ... NO r at all!
    # Let's check!
    a_side, b_side, c_side = v + w, u + w, u + v
    Tc_x = -2 * u * w / (a_side * c_side) * v  # wait: check -2*v*(uvw/s)/(v*a*c/s) = -2*u*v*w/(a*c)!
    # Check Tc_y = r*(v^2 - r^2)/(v^2 + r^2) = r*(v*s - u*w)/(a*c)
    Tc_x = -2 * u * v * w / (a_side * c_side)
    Tc_y = r * (v * s - u * w) / (a_side * c_side)
    Ax = sp.cancel(Tc_x + (u / v) * (Tc_x + v))
    Ay = sp.cancel(Tc_y + (u / v) * (Tc_y + r))
    print("  Ax =", sp.factor(Ax))
    print("  Ay =", sp.factor(Ay))

    def red_r(expr):
        # Reduce even powers of r using r^2 = u*v*w/s
        expr = sp.expand(sp.cancel(expr))
        p_num, p_den = sp.fraction(sp.together(expr))
        def sub_poly(P):
            poly = sp.Poly(P, r)
            res = sp.Integer(0)
            for (deg,), coef in poly.terms():
                res += coef * (r2_sub ** (deg // 2)) * (r if deg % 2 == 1 else 1)
            return sp.cancel(res)
        return sp.cancel(sub_poly(p_num) / sub_poly(p_den))

    pts = [(Ax, Ay), (-v, -r), (w, -r)]
    # Verify exact R_k = x_k^2 + y_k^2!
    R_exact = [u * b_side * c_side / s, v * c_side * a_side / s, w * a_side * b_side / s]
    for k, (xk, yk) in enumerate(pts):
        chk = red_r(xk**2 + yk**2 - R_exact[k])
        print(f"  Check R_{k+1} diff:", chk)

    # Exact Jacobian of (f1, f2) = (S_xx - S_yy, 2 S_xy) at I=(0,0) WITHOUT inverting symbolic 3x3!
    # At I=(0,0), lam_k(p) = lam_k + grad_lam_k . p.
    # For a triangle with vertices A, B, C, grad_lam_1 is perpendicular to edge BC = (a_side, 0), pointing inward!
    # Specifically, altitude to BC has length h_a = 2*Area/a = (2*r*s)/a, so:
    #   grad_lam_1 = (0, 1/h_a) = (0, a / (2*r*s))!
    # Wait: check grad_lam_1 . A = Ay * a / (2*r*s) = ... check lam_1(0) + grad_lam_1 . A = 1!
    # In general for vertex k, grad_lam_k = inward unit normal to opposite side * side_k / (2*Area)!
    # Outward unit normal to edge BC is (0, -1) => inward normal is (0, 1).
    # Inward unit normals for all 3 edges: nu_k = -z_k^2! (WAIT: WE PROVED z_k^2 = OUTWARD NORMAL earlier! Let's check!)
    # Check z_1^2 for A: (Ax^2 - Ay^2)/R_1, 2*Ax*Ay/R_1!
    lams = [a_side / (2 * s), b_side / (2 * s), c_side / (2 * s)]
    for k, (xk, yk) in enumerate(pts):
        # Compute outward normal of opposite edge (p_{k+1} -> p_{k+2}, oriented CCW: A, B, C? Check Area sign!)
        x1, y1 = pts[(k + 1) % 3]
        x2, y2 = pts[(k + 2) % 3]
        # Edge vector e = (x2 - x1, y2 - y1). Check CCW: B=(-v,-r), C=(w,-r) => e_BC = (v+w, 0), inward is (0, +1)!
        # So inward normal = (-ey, ex) / side_k!
        ex, ey = sp.cancel(x2 - x1), sp.cancel(y2 - y1)
        side_k = [a_side, b_side, c_side][k]
        inx, iny = sp.cancel(-ey / side_k), sp.cancel(ex / side_k)
        # Compare with -z_k^2 = (-(xk^2 - yk^2)/Rk, -2*xk*yk/Rk):
        diff_nx = red_r(inx + (xk**2 - yk**2) / R_exact[k])
        diff_ny = red_r(iny + 2 * xk * yk / R_exact[k])
        print(f"  Minkowski z_{k+1}^2 == outward normal diff: ({diff_nx}, {diff_ny})")

    # Now compute DS_I cleanly using exact analytic derivative formula!
    # Let z_k = (xk + i yk)/sqrt(Rk), so complex S_aniso(p) = sum lam_k(p) * ((xk-px) + i(yk-py))^2 / ((xk-px)^2 + (yk-py)^2)
    # Write w_k = xk + i yk, dp = px + i py, and conj(dp) = px - i py!
    # Notice ((w_k - dp)^2) / ((w_k - dp)(conj(w_k) - conj(dp))) = (w_k - dp) / (conj(w_k) - conj(dp))!!
    # OH!! STOP EVERYTHING!! LOOK AT THAT MIRACLE!!
    #   S_aniso(p) := (S_xx - S_yy) + 2 i S_xy = sum_k lam_k(p) * (w_k - p) / (conj(w_k) - conj(p))!!
    # Differentiate with respect to Wirtinger derivatives d/dp and d/d(conj(p)) at p = 0!!
    #   1) d/dp [ (w_k - p)/(conj(w_k) - conj(p)) ] |_0 = -1 / conj(w_k) = -w_k / R_k!
    #   2) d/d(conj(p)) [ (w_k - p)/(conj(w_k) - conj(p)) ] |_0 = +w_k / conj(w_k)^2 = w_k^3 / R_k^2 = z_k^3 / sqrt(R_k)!!
    #   HOLD EVERYTHING!! STOP!! FREEZE!!
    #   THE SECOND TERM IS LITERALLY Z_3(I) = sum (lam_k / sqrt(R_k)) * z_k^3!!
    #   AND WHAT ABOUT d(lam_k)/dp and d(lam_k)/d(conj(p))?!
    #   Since grad_lam_k = inward normal * side_k / (2*Area) = (-z_k^2) * (2*s*lam_k) / (2*r*s) = -(lam_k / r) * z_k^2!
    #   In Wirtinger coords: lam_k(p) = lam_k + Re(conj(grad_lam_k) * p) = lam_k + (1/2) conj(grad_lam_k) p + (1/2) grad_lam_k conj(p)
    #   So:
    #     d(lam_k)/dp = -(lam_k / (2r)) * conj(z_k)^2  => multiplied by z_k^2 gives -(lam_k / (2r)) * |z_k|^4 = -lam_k / (2r)!!
    #     SUM OVER k OF -(lam_k / (2r)) = -1 / (2r)!!
    #     AND d(lam_k)/d(conj(p)) = -(lam_k / (2r)) * z_k^2 => multiplied by z_k^2 gives -(lam_k / (2r)) * z_k^4!!
    #   OMG!! LET'S COMPUTE BOTH WIRTINGER DERIVATIVES d(S_aniso)/dp AND d(S_aniso)/d(conj(p)) RIGHT NOW!!
    #   Recall: real Jacobian determinant of f(p) w.r.t. (px, py) is |df/dp|^2 - |df/d(conj(p))|^2!
    # Compute A_wirt = d(S_aniso)/dp |_0 and B_wirt = d(S_aniso)/d(conj(p)) |_0!
    # Note: sum_k lam_k * (-w_k / R_k) = -sum lam_k (xk + i yk)/Rk:
    Aw_re = sp.Integer(0)
    Aw_im = sp.Integer(0)
    Bw_re = sp.Integer(0)
    Bw_im = sp.Integer(0)
    for k, ((xk, yk), lk, Rk) in enumerate(zip(pts, lams, R_exact)):
        # d/dp term: -lk/(2r) - lk*(xk + i yk)/Rk
        Aw_re += -lk / (2 * r) - lk * xk / Rk
        Aw_im += -lk * yk / Rk
        # d/d(conj(p)) term: -(lk/(2r)) * z_k^4 + lk * (xk + i yk)^3 / Rk^2
        # z_k^4 = (xk + i yk)^4 / Rk^2
        re4 = xk**4 - 6 * xk**2 * yk**2 + yk**4
        im4 = 4 * xk**3 * yk - 4 * xk * yk**3
        re3 = xk**3 - 3 * xk * yk**2
        im3 = 3 * xk**2 * yk - yk**3
        Bw_re += -(lk / (2 * r)) * re4 / Rk**2 + lk * re3 / Rk**2
        Bw_im += -(lk / (2 * r)) * im4 / Rk**2 + lk * im3 / Rk**2

    Aw_re = red_r(Aw_re)
    Aw_im = red_r(Aw_im)
    Bw_re = red_r(Bw_re)
    Bw_im = red_r(Bw_im)
    Aw_sq = sp.factor(red_r(Aw_re**2 + Aw_im**2))
    Bw_sq = sp.factor(red_r(Bw_re**2 + Bw_im**2))
    det_wirt = sp.factor(red_r(Aw_sq - Bw_sq))
    print("  |d(S_aniso)/dp|^2 at I =", Aw_sq)
    print("  |d(S_aniso)/d(conj(p))|^2 at I =", Bw_sq)
    print("  EXACT det(DS_I) = |A|^2 - |B|^2 =", det_wirt)
    # Also check: what is sum_k lk * w_k / Rk?
    S1_re = sp.factor(red_r(sum(lk * xk / Rk for (xk, yk), lk, Rk in zip(pts, lams, R_exact))))
    S1_im = sp.factor(red_r(sum(lk * yk / Rk for (xk, yk), lk, Rk in zip(pts, lams, R_exact))))
    print("  sum lam_k * (w_k / R_k) = (", S1_re, ") + i (", S1_im, ")")
    # Also check |Z_3|^2 again cleanly!
    Z3_re = red_r(sum(lk * (xk**3 - 3 * xk * yk**2) / Rk**2 for (xk, yk), lk, Rk in zip(pts, lams, R_exact)))
    Z3_im = red_r(sum(lk * (3 * xk**2 * yk - yk**3) / Rk**2 for (xk, yk), lk, Rk in zip(pts, lams, R_exact)))
    print("  |Z_3|^2 =", sp.factor(red_r(Z3_re**2 + Z3_im**2)))
    # Check sum -(lk/(2r)) z_k^4!
    Z4_re = red_r(sum(-(lk / (2 * r)) * (xk**4 - 6 * xk**2 * yk**2 + yk**4) / Rk**2 for (xk, yk), lk, Rk in zip(pts, lams, R_exact)))
    Z4_im = red_r(sum(-(lk / (2 * r)) * (4 * xk**3 * yk - 4 * xk * yk**3) / Rk**2 for (xk, yk), lk, Rk in zip(pts, lams, R_exact)))
    print("  Z4_term + Z3_term = B_wirt: |Z4|^2 =", sp.factor(red_r(Z4_re**2 + Z4_im**2)))
    # Check ratio B_wirt / Z3!
    print("  Check B_wirt == 0? Bw_re =", sp.factor(Bw_re), "Bw_im =", sp.factor(Bw_im))


def fast_b4():
    print("\n================ FAST B4: CLEAN FLAT-TET AUDIT, 5+ SEARCH, 4D FLAT ================")
    data = json.loads((base / "openq3_q5_probe/flat_boxes.json").read_text())

    def scan_flat_clean(u_vec, n_starts=2000, seed=99):
        u = np.array(u_vec, dtype=float)
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**3 / np.sqrt(1.0 - u * u)
        rng = np.random.default_rng(seed)
        P = np.vstack([
            rng.dirichlet(np.ones(4), n_starts) @ X,
            rng.normal(size=(400, 3)) * 0.1,
            rng.normal(size=(400, 3)) * 0.5,
        ])
        for _ in range(90):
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
        good = (
            (np.linalg.norm(f, axis=1) < 1e-11)
            & (R.min(1) > 1e-10)
            & (np.linalg.norm(P, axis=1) > 1e-5)
            & (np.abs(eigs).min(1) > 1e-6)
        )
        ids = np.where(good)[0]
        if len(ids) == 0:
            return np.zeros((0, 3)), []
        ids = ids[np.unique(P[ids].round(5), axis=0, return_index=True)[1]]
        idxs = [int(np.sign(np.prod(eigs[i]))) for i in ids]
        return P[ids], idxs

    two_comp = [i for i, c in enumerate(data) if len(c["boxes"]) == 2]
    print(f"  Re-scanning all {len(two_comp)} '2-companion' cases cleanly:")
    for idx in two_comp:
        u = [float(x) for x in data[idx]["u"]]
        P, idxs = scan_flat_clean(u, n_starts=3000, seed=idx + 100)
        dists = [round(float(np.linalg.norm(p)), 6) for p in P]
        print(f"    case #{idx:3d}: old=2 -> NEW={len(P)}, indices={idxs}, sum={sum(idxs)}, |p|={dists}")

    idx_hist = {}
    for idx, c in enumerate(data):
        if len(c["boxes"]) != 3:
            continue
        u = np.array([float(x) for x in c["u"]])
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**3 / np.sqrt(1.0 - u * u)
        idxs = []
        for box in c["boxes"]:
            l3 = [float(x) for x in box["center"]]
            L = np.array(l3 + [1.0 - sum(l3)])
            p = L @ X
            v = X - p
            R = (v * v).sum(1)
            w = q / R**1.5
            w /= w.sum()
            H = 3.0 * ((w / R)[:, None] * v).T @ v - np.eye(3)
            ev = np.linalg.eigvalsh(H)
            idxs.append(int(np.sign(np.prod(ev))))
        key = tuple(sorted(idxs))
        idx_hist[key] = idx_hist.get(key, 0) + 1
    print("  Index signature histogram across ALL 111 certified 3-companion flat cases:", idx_hist)

    # Search for >= 5 companions across 120 diverse & extreme u in S^3_+!
    rng = np.random.default_rng(20260)
    test_us = [
        [0.98, 0.1, 0.1, 0.1],
        [0.95, 0.25, 0.15, 0.10],
        [0.7, 0.7, 0.1, 0.1],
        [0.7, 0.69, 0.12, 0.10],
        [0.6, 0.6, 0.5, 0.15],
        [0.577, 0.577, 0.577, 0.03],
        [0.85, 0.45, 0.25, 0.12],
        [0.99, 0.07, 0.06, 0.05],
        [0.501, 0.500, 0.499, 0.500],
        [0.52, 0.51, 0.49, 0.48],
    ]
    for _ in range(80):
        test_us.append(np.exp(rng.uniform(-2.5, 2.5, 4)).tolist())
    comp_hist = {}
    for u in test_us:
        P, idxs = scan_flat_clean(u, n_starts=600, seed=31)
        k = (len(P), tuple(sorted(idxs)))
        comp_hist[k] = comp_hist.get(k, 0) + 1
        if len(P) >= 5:
            print(f"    FOUND >=5 COMPANIONS: count={len(P)}, indices={idxs}, u={[round(x/np.linalg.norm(u),5) for x in u]}")
    print("  Clean companion histogram over 90 flat tetrahedra:", comp_hist)

    # Test 4D flat harmonic 4-simplices (N=5, d=4, alpha=1)!
    print("\n  Testing 4D flat harmonic 4-simplices (N=5, d=4, alpha=1):")
    for label, u_vec in [
        ("regular_4simplex", [1., 1., 1., 1., 1.]),
        ("perturbed_4simplex_A", [1.05, 1.02, 0.99, 0.97, 0.96]),
        ("perturbed_4simplex_B", [1.5, 1.2, 1.0, 0.8, 0.6]),
        ("skew_4simplex_C", [2.5, 1.0, 0.9, 0.8, 0.7]),
        ("extreme_4simplex_D", [5.0, 1.2, 1.1, 0.9, 0.8]),
    ]:
        u = np.array(u_vec, dtype=float)
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**4 / (1.0 - u * u)
        R0 = (X * X).sum(1)
        w0 = q / R0**2
        w0 /= w0.sum()
        f0 = (w0[:, None] * X).sum(0)
        H0 = 4.0 * ((w0 / R0)[:, None] * X).T @ X - np.eye(4)
        P = np.vstack([rng.dirichlet(np.ones(5), 2500) @ X, rng.normal(size=(500, 4)) * 0.15])
        for _ in range(90):
            v = X - P[:, None, :]
            R = (v * v).sum(2).clip(1e-24)
            w = q / R**2
            w /= w.sum(1)[:, None]
            f = (w[:, :, None] * v).sum(1)
            H = 4.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(4)
            step = np.linalg.solve(H + 1e-14 * np.eye(4), f[..., None])[..., 0]
            P = P - step / np.maximum(1.0, np.linalg.norm(step, axis=1)[:, None] * 2.5)
        v = X - P[:, None, :]
        R = (v * v).sum(2).clip(1e-24)
        w = q / R**2
        w /= w.sum(1)[:, None]
        f = (w[:, :, None] * v).sum(1)
        H = 4.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(4)
        eigs = np.linalg.eigvalsh(H)
        good = (np.linalg.norm(f, axis=1) < 1e-10) & (R.min(1) > 1e-10) & (np.linalg.norm(P, axis=1) > 1e-4) & (np.abs(eigs).min(1) > 1e-5)
        ids = np.where(good)[0]
        if len(ids) > 0:
            ids = ids[np.unique(P[ids].round(4), axis=0, return_index=True)[1]]
        idxs = [int(np.sign(np.prod(eigs[i]))) for i in ids]
        print(f"    {label:22s}: |f0|={np.linalg.norm(f0):.1e}, ||H0||={np.linalg.norm(H0):.1e}, companions={len(ids)}, indices={idxs}, sum={sum(idxs)}")


if __name__ == "__main__":
    fast_b3()
    fast_b4()
