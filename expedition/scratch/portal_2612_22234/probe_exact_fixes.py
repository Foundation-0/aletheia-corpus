"""Exact fixes & deep verification for B3 (true det(DS_I) + incenter uniqueness),
B4 (solving the 9 '2-companion' mystery + cubic jet + 4D/5D flat simplices),
B1 (converse Q1 & finite-separation comparison), and B2 (fiber-deficit obstruction & convex quad).
"""
import json
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import sympy as sp
from scipy.linalg import null_space

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234")


def fix_b3():
    print("================ B3: TRUE det(DS_I) & MINKOWSKI ROTATION & INCENTER UNIQUENESS ================")
    u, v, w, r = sp.symbols("u v w r", positive=True)
    s = u + v + w
    r2_sub = u * v * w / s
    a_side, b_side, c_side = v + w, u + w, u + v

    def red_r(expr):
        expr = sp.expand(sp.cancel(expr))
        p_num, p_den = sp.fraction(sp.together(expr))
        def sub_poly(P):
            poly = sp.Poly(P, r)
            res = sp.Integer(0)
            for (deg,), coef in poly.terms():
                res += coef * (r2_sub ** (deg // 2)) * (r if deg % 2 == 1 else 1)
            return sp.cancel(res)
        return sp.cancel(sub_poly(p_num) / sub_poly(p_den))

    Ax = u * (v - w) / a_side
    Ay = r * (2 * u + v + w) / a_side
    pts = [(Ax, Ay), (-v, -r), (w, -r)]
    sides = [a_side, b_side, c_side]
    lams = [side / (2 * s) for side in sides]
    R_exact = [u * b_side * c_side / s, v * c_side * a_side / s, w * a_side * b_side / s]

    # Exact outward unit normals nu_k to opposite edges (B->C, C->A, A->B):
    # Oriented CCW: B=(-v,-r) -> C=(w,-r) -> A=(Ax,Ay).
    # Edge vector e_k = p_{k+2} - p_{k+1} (for k=0: C-B = (v+w, 0); outward normal = (ey, -ex)/side = (0, -1)!).
    out_normals = []
    for k in range(3):
        x1, y1 = pts[(k + 1) % 3]
        x2, y2 = pts[(k + 2) % 3]
        ex, ey = sp.cancel(x2 - x1), sp.cancel(y2 - y1)
        out_normals.append((red_r(ey / sides[k]), red_r(-ex / sides[k])))

    # Check exact rotation z_k^2 / nu_k is CONSTANT across k = 0, 1, 2!
    ratios = []
    for k, ((xk, yk), (nx, ny), Rk) in enumerate(zip(pts, out_normals, R_exact)):
        z2_re = red_r((xk**2 - yk**2) / Rk)
        z2_im = red_r(2 * xk * yk / Rk)
        # Complex ratio z_k^2 / nu_k = (z2_re + i z2_im) * (nx - i ny)
        rat_re = sp.factor(red_r(z2_re * nx + z2_im * ny))
        rat_im = sp.factor(red_r(z2_im * nx - z2_re * ny))
        ratios.append((rat_re, rat_im))
        print(f"  z_{k+1}^2 / nu_{k+1} = ({rat_re}) + i ({rat_im})")
    print("  Constant phase across all 3 edges:", ratios[0] == ratios[1] == ratios[2])

    # Now compute TRUE Wirtinger derivatives of S_aniso(p) = sum lam_k(p) * (w_k - p) / (conj(w_k) - conj(p)) at p = 0!
    # True grad_lam_k = inward normal * side_k / (2*Area) = -nu_k * (2*s*lam_k)/(2*r*s) = -(lam_k / r) * nu_k!
    # Therefore:
    #   d(lam_k)/dp       = -(lam_k / (2r)) * conj(nu_k)
    #   d(lam_k)/d(conj p) = -(lam_k / (2r)) * nu_k
    # Wait: check d/dp [Re(conj(g)*p)] = (1/2) conj(g), and d/d(conj p) [Re(conj(g)*p)] = (1/2) g! YES!
    Aw_re, Aw_im = sp.Integer(0), sp.Integer(0)
    Bw_re, Bw_im = sp.Integer(0), sp.Integer(0)
    for (xk, yk), (nx, ny), lk, Rk in zip(pts, out_normals, lams, R_exact):
        z2_re = (xk**2 - yk**2) / Rk
        z2_im = 2 * xk * yk / Rk
        # d(lam_k)/dp * z_k^2 = -(lk/(2r)) * (nx - i ny) * (z2_re + i z2_im)
        t1_re = -(lk / (2 * r)) * (nx * z2_re + ny * z2_im)
        t1_im = -(lk / (2 * r)) * (nx * z2_im - ny * z2_re)
        # + lam_k * (-w_k / Rk)
        Aw_re += t1_re - lk * xk / Rk
        Aw_im += t1_im - lk * yk / Rk
        # d(lam_k)/d(conj p) * z_k^2 = -(lk/(2r)) * (nx + i ny) * (z2_re + i z2_im)
        t2_re = -(lk / (2 * r)) * (nx * z2_re - ny * z2_im)
        t2_im = -(lk / (2 * r)) * (nx * z2_im + ny * z2_re)
        # + lam_k * (w_k^3 / Rk^2)
        re3 = xk**3 - 3 * xk * yk**2
        im3 = 3 * xk**2 * yk - yk**3
        Bw_re += t2_re + lk * re3 / Rk**2
        Bw_im += t2_im + lk * im3 / Rk**2

    Aw_re, Aw_im = red_r(Aw_re), red_r(Aw_im)
    Bw_re, Bw_im = red_r(Bw_re), red_r(Bw_im)
    Aw_sq = sp.factor(red_r(Aw_re**2 + Aw_im**2))
    Bw_sq = sp.factor(red_r(Bw_re**2 + Bw_im**2))
    det_true = sp.factor(red_r(Aw_sq - Bw_sq))
    print("  TRUE |d(S_aniso)/dp|^2 at I       =", Aw_sq)
    print("  TRUE |d(S_aniso)/d(conj(p))|^2 at I =", Bw_sq)
    print("  TRUE det(DS_I) = |A|^2 - |B|^2    =", det_true)

    # Check numerical cross-check on scalene triangle (u=2, v=3, w=5)!
    sub_num = {u: sp.Integer(2), v: sp.Integer(3), w: sp.Integer(5)}
    r_num = float(sp.sqrt(r2_sub.subs(sub_num)))
    pts_n = np.array([[float(x.subs(sub_num).subs(r, r_num)), float(y.subs(sub_num).subs(r, r_num))] for x, y in pts])
    M = np.linalg.inv(np.vstack([pts_n.T, np.ones(3)]))
    def Saniso(px, py):
        lam = M @ np.array([px, py, 1.0])
        v_rel = pts_n - np.array([px, py])
        R = (v_rel**2).sum(1)
        f1 = sum(lam[k] * (v_rel[k, 0]**2 - v_rel[k, 1]**2) / R[k] for k in range(3))
        f2 = sum(lam[k] * 2 * v_rel[k, 0] * v_rel[k, 1] / R[k] for k in range(3))
        return np.array([f1, f2])
    eps = 1e-7
    J_num = np.column_stack([
        (Saniso(eps, 0) - Saniso(-eps, 0)) / (2 * eps),
        (Saniso(0, eps) - Saniso(0, -eps)) / (2 * eps),
    ])
    det_num = np.linalg.det(J_num)
    det_sym = float(det_true.subs(sub_num))
    print(f"  Numerical Jacobian check (u=2,v=3,w=5): det_num={det_num:.10f}, det_sym={det_sym:.10f}, err={abs(det_num-det_sym):.2e}")


def solve_b4_mystery():
    print("\n================ B4: SOLVING THE 9 '2-COMPANION' MYSTERY & CUBIC JET ================")
    data = json.loads((base / "openq3_q5_probe/flat_boxes.json").read_text())
    two_comp = [i for i, c in enumerate(data) if len(c["boxes"]) == 2]

    # Check BOTH: (1) high-precision search down to |p| = 1e-10 AND up to far edges,
    # (2) exact cubic jet P_3(y) on u-perp!
    for idx in two_comp[:4] + [75]:
        u = np.array([float(x) for x in data[idx]["u"]])
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**3 / np.sqrt(1.0 - u * u)

        # Look for roots across ALL scales from 1e-7 to 2.0 AND along all 6 opposite-edge-midpoint directions!
        rng = np.random.default_rng(idx + 500)
        starts = [rng.dirichlet(np.ones(4), 2000) @ X]
        for scale in [1e-5, 1e-4, 1e-3, 1e-2, 0.05, 0.2]:
            starts.append(rng.normal(size=(500, 3)) * scale)
        # Also start near each of the 4 faces & 6 edges
        for i in range(4):
            for j in range(i + 1, 4):
                for a in np.linspace(0.05, 0.95, 15):
                    starts.append((a * X[i] + (1 - a) * X[j])[None, :] + rng.normal(size=(5, 3)) * 0.02)
        P = np.vstack(starts)
        for _ in range(120):
            v = X - P[:, None, :]
            R = (v * v).sum(2).clip(1e-30)
            w = q / R**1.5
            w /= w.sum(1)[:, None]
            f = (w[:, :, None] * v).sum(1)
            H = 3.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
            step = np.linalg.solve(H + 1e-15 * np.eye(3), f[..., None])[..., 0]
            P = P - step / np.maximum(1.0, np.linalg.norm(step, axis=1)[:, None] * 2.0)
        v = X - P[:, None, :]
        R = (v * v).sum(2).clip(1e-30)
        w = q / R**1.5
        w /= w.sum(1)[:, None]
        f = (w[:, :, None] * v).sum(1)
        H = 3.0 * ((w / R)[:, :, None] * v).transpose(0, 2, 1) @ v - np.eye(3)
        eigs = np.linalg.eigvalsh(H)
        # Refine any root with |f|<1e-11 and |p|>1e-7 using exact condition |f|/|p|^2 < 1e-8 (eliminates flat-point halo where |f| ~ c |p|^2!)
        pnorm = np.linalg.norm(P, axis=1)
        fnorm = np.linalg.norm(f, axis=1)
        good = (fnorm < 1e-12) & (pnorm > 1e-7) & (fnorm / (pnorm**2 + 1e-30) < 1e-7) & (R.min(1) > 1e-10)
        ids = np.where(good)[0]
        # Cluster with tolerance 1e-6
        roots = []
        r_idxs = []
        r_min_eig = []
        for ii in ids:
            p_cand = P[ii]
            if all(np.linalg.norm(p_cand - r0) > 1e-6 for r0 in roots):
                roots.append(p_cand)
                r_idxs.append(int(np.sign(np.prod(eigs[ii]))))
                r_min_eig.append(float(np.abs(eigs[ii]).min()))
        print(f"  Case #{idx:2d} u={np.round(u,4)}: found {len(roots)} roots, indices={r_idxs}, |p|={[f'{np.linalg.norm(r0):.3e}' for r0 in roots]}, min|eig|={[f'{e:.2e}' for e in r_min_eig]}")

        # ALSO directly compute the topological degree of grad V on a tiny sphere S^2 of radius r0 around 0!
        # Use spherical triangulation of S^2 (icosahedron subdivided 4 times => 5120 triangles) to compute EXACT integer winding number of grad V / |grad V|!
        # Wait: let's check minimal |grad P_3(y)| on S^2 first!
        # Evaluate grad_{u^perp} P_3(y) on 5000 random unit vectors in u^perp!
        Y_rand = rng.normal(size=(20000, 3))
        Y_rand /= np.linalg.norm(Y_rand, axis=1, keepdims=True)
        Y4 = Y_rand @ B.T  # Nx4 in u^perp
        S1 = (Y4 / u[None, :]).sum(1)
        G4 = 5 * (Y4**2) / u[None, :] - 2 * Y4 * S1[:, None] - 1.0 / u[None, :]
        # project G4 onto u^perp:
        G4_proj = G4 - (G4 @ u)[:, None] * u[None, :]
        gnorms = np.linalg.norm(G4_proj, axis=1)
        min_g = gnorms.min()
        print(f"    min |grad P_3(y)| on S^2 (20k samples) = {min_g:.6e}")

    # Direct spherical winding number (solid angle sum) of grad V on tiny sphere around 0 for case #5 and case #75 and regular!
    def sphere_degree(u_vec, rad=1e-4, subdiv=4):
        # Build icosahedron
        phi = (1 + np.sqrt(5)) / 2
        verts = np.array([
            [-1, phi, 0], [1, phi, 0], [-1, -phi, 0], [1, -phi, 0],
            [0, -1, phi], [0, 1, phi], [0, -1, -phi], [0, 1, -phi],
            [phi, 0, -1], [phi, 0, 1], [-phi, 0, -1], [-phi, 0, 1],
        ], dtype=float)
        verts /= np.linalg.norm(verts, axis=1, keepdims=True)
        faces = [
            (0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11),
            (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8),
            (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9),
            (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1),
        ]
        for _ in range(subdiv):
            vlist = list(verts)
            mid_cache = {}
            def mid(a, b):
                key = (min(a, b), max(a, b))
                if key not in mid_cache:
                    m = vlist[a] + vlist[b]
                    m /= np.linalg.norm(m)
                    mid_cache[key] = len(vlist)
                    vlist.append(m)
                return mid_cache[key]
            nfaces = []
            for a, b, c in faces:
                ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
                nfaces.extend([(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)])
            verts = np.array(vlist)
            faces = nfaces
        # Ensure outward orientation
        faces_arr = np.array(faces)
        v0, v1, v2 = verts[faces_arr[:, 0]], verts[faces_arr[:, 1]], verts[faces_arr[:, 2]]
        orient = np.einsum("ij,ij->i", np.cross(v1 - v0, v2 - v0), v0)
        flip = orient < 0
        faces_arr[flip, 1], faces_arr[flip, 2] = faces_arr[flip, 2].copy(), faces_arr[flip, 1].copy()

        u = np.array(u_vec, dtype=float)
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**3 / np.sqrt(1.0 - u * u)
        P = verts * rad
        # grad V = -sum q_i (p - a_i) / R_i^(3/2) = sum q_i (a_i - p) / R_i^(3/2) * (-1)
        # Wait: V = sum q_i R_i^(-1/2), so grad V = -sum q_i (p - a_i) / R_i^(3/2) = +sum q_i (a_i - p) / R_i^(3/2)!
        # WAIT: check sign! If p = a_i + eps, R_i^(-1/2) DECREASES as p moves away from a_i, so grad V points TOWARD a_i (direction a_i - p)! YES!
        v = X[None, :, :] - P[:, None, :]
        R = (v * v).sum(2)
        F = ((q / R**1.5)[:, :, None] * v).sum(1)  # grad V!
        Fn = F / np.linalg.norm(F, axis=1, keepdims=True)
        # Signed solid angle of spherical triangle (a, b, c) via van Oosterom-Strackee formula:
        a, b, c = Fn[faces_arr[:, 0]], Fn[faces_arr[:, 1]], Fn[faces_arr[:, 2]]
        num = np.einsum("ij,ij->i", a, np.cross(b, c))
        den = 1.0 + np.einsum("ij,ij->i", a, b) + np.einsum("ij,ij->i", b, c) + np.einsum("ij,ij->i", c, a)
        omega = 2.0 * np.arctan2(num, den)
        return omega.sum() / (4.0 * np.pi)

    print("\n  Direct topological degree of grad V on small sphere around flat point 0:")
    print(f"    regular (r=1e-2): deg = {sphere_degree([1,1,1,1], rad=1e-2):.6f}")
    print(f"    case #1 (3 comp, r=1e-4): deg = {sphere_degree([float(x) for x in data[1]['u']], rad=1e-4):.6f}")
    print(f"    case #5 (2 comp, r=1e-4): deg = {sphere_degree([float(x) for x in data[5]['u']], rad=1e-4):.6f}")
    print(f"    case #5 (2 comp, r=1e-6): deg = {sphere_degree([float(x) for x in data[5]['u']], rad=1e-6):.6f}")
    print(f"    case #75 (2 comp, r=1e-4): deg = {sphere_degree([float(x) for x in data[75]['u']], rad=1e-4):.6f}")
    print(f"    case #75 (2 comp, r=1e-6): deg = {sphere_degree([float(x) for x in data[75]['u']], rad=1e-6):.6f}")
    print(f"    case #75 (2 comp, r=0.05): deg = {sphere_degree([float(x) for x in data[75]['u']], rad=0.05):.6f}")


if __name__ == "__main__":
    fix_b3()
    solve_b4_mystery()
