"""Deep diagnostic probe #2 for SOP-27 Why-Peel + U-1..U-5 across B1-B4."""
import json
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.linalg import null_space

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234")


def deep_b1():
    print("================ DEEP B1: (-1/3)-CONCAVITY, r<0 SEPARATION, CONVERSE Q1 ================")
    r, m1, z2, z3, z4, s_k, eps = sp.symbols("r m1 z2 z3 z4 s_k eps", real=True)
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

    C = sum(binom_poly(r, m) * eps**m * us[m] for m in range(5))
    M = sp.series(C ** (1 / r), eps, 0, 5).removeO()
    M2 = sp.simplify(sp.diff(M, eps, 2).subs(eps, 0))
    M3 = sp.simplify(sp.diff(M, eps, 3).subs(eps, 0))
    M4 = sp.simplify(sp.diff(M, eps, 4).subs(eps, 0))
    d1_log = sp.simplify(M3 / M2)
    d2_log = sp.simplify((M2 * M4 - M3**2) / M2**2)

    # Verify EXACT shift-invariant (-1/3)-concavity SOS identity:
    # (log|M''|)'' - (1/3)*((log|M''|)')^2 = (1+r)(3-2r)*z2 + (2-r)(3-r)*s/z2 + ((1+r)(2-r)/3)*(z3/z2)^2
    s_expr = z4 - z2**2 - z3**2 / z2
    rhs_third = (
        (1 + r) * (3 - 2 * r) * z2
        + (2 - r) * (3 - r) * s_expr / z2
        + (1 + r) * (2 - r) * z3**2 / (3 * z2**2)
    )
    diff_third = sp.simplify((d2_log - sp.Rational(1, 3) * d1_log**2) - rhs_third)
    print("EXACT (-1/3)-concavity SOS diff:", diff_third)

    # Check direct logarithmic mean r -> 0: M_0(t) = prod (1 + t y_i)^{P_i} = exp(E[log(1 + t y)])
    # Expand log(1 + eps y) = eps y - eps^2 y^2/2 + eps^3 y^3/3 - eps^4 y^4/4
    L0 = eps * u1 - eps**2 * u2 / 2 + eps**3 * u3 / 3 - eps**4 * u4 / 4
    M0 = sp.series(sp.exp(L0), eps, 0, 5).removeO()
    M0_2 = sp.simplify(sp.diff(M0, eps, 2).subs(eps, 0))
    M0_3 = sp.simplify(sp.diff(M0, eps, 3).subs(eps, 0))
    M0_4 = sp.simplify(sp.diff(M0, eps, 4).subs(eps, 0))
    d1_0 = sp.simplify(M0_3 / M0_2)
    d2_0 = sp.simplify((M0_2 * M0_4 - M0_3**2) / M0_2**2)
    diff_logmean = sp.simplify((d2_0 - sp.Rational(1, 3) * d1_0**2) - rhs_third.subs(r, 0))
    print("Logarithmic mean (r=0) (-1/3)-concavity SOS diff:", diff_logmean)

    # Check if Lemma 5.2 (Vp + Vm >= 2(AB-C)/((1-r)C)) ALSO fails for r in (-1, 0)!
    # Try asymmetric weights w = (p, 1-p) and k = (1, K) at r = -1/2 and r = -4/5
    found_fail = False
    for r_val in [sp.Rational(-1, 2), sp.Rational(-4, 5), sp.Rational(-9, 10)]:
        for p_val in [sp.Rational(1, 100), sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10), sp.Rational(99, 100)]:
            for K_val in [sp.Rational(11, 10), sp.Rational(2, 1), sp.Rational(4, 1), sp.Rational(16, 1)]:
                ws = [p_val, 1 - p_val]
                ks = [sp.Integer(1), K_val]
                A = sum(w * k for w, k in zip(ws, ks))
                B = sum(w * k ** (r_val - 1) for w, k in zip(ws, ks))
                C_v = sum(w * k**r_val for w, k in zip(ws, ks))
                Mp = sum(w * k**2 for w, k in zip(ws, ks))
                Mm = sum(w * k ** (r_val - 2) for w, k in zip(ws, ks))
                Vp = Mp - A**2
                Vm = Mm / C_v - B**2 / C_v**2
                diff52 = float(sp.N(Vp + Vm - 2 * (A * B - C_v) / ((1 - r_val) * C_v)))
                diffcs = float(sp.N(Vp * Vm - ((A * B - C_v) / ((1 - r_val) * C_v)) ** 2))
                if diff52 < 0 and not found_fail:
                    print(f"  LEMMA 5.2 FAILS for r={r_val}, p={p_val}, K={K_val}: diff52={diff52:.6e}, diffcs={diffcs:.6e}")
                    found_fail = True
    if not found_fail:
        # Check infinitesimal eps^4 coefficient ex4 of Lemma 5.2 for r < 0!
        A_s = sum(binom_poly(1, m) * eps**m * us[m] for m in range(5))
        B_s = sum(binom_poly(r - 1, m) * eps**m * us[m] for m in range(5))
        C_s = sum(binom_poly(r, m) * eps**m * us[m] for m in range(5))
        Mp_s = sum(binom_poly(2, m) * eps**m * us[m] for m in range(5))
        Mm_s = sum(binom_poly(r - 2, m) * eps**m * us[m] for m in range(5))
        ex52 = sp.series((Mp_s - A_s**2) + (Mm_s / C_s - B_s**2 / C_s**2) - 2 * (A_s * B_s - C_s) / ((1 - r) * C_s), eps, 0, 5).removeO()
        ex4 = sp.simplify(ex52.coeff(eps, 4).subs(z4, s_k + z2**2 + z3**2 / z2))
        print("  Lemma 5.2 eps^4 coeff ex4 =", sp.factor(ex4))
        # Check CS_6 for r < 0!
        S_CS = sp.series((Mp_s - A_s**2) * (Mm_s / C_s - B_s**2 / C_s**2) - ((A_s * B_s - C_s) / ((1 - r) * C_s)) ** 2, eps, 0, 7).removeO()
        cs6 = sp.simplify(S_CS.coeff(eps, 6).subs(z4, s_k + z2**2 + z3**2 / z2))
        print("  Eq. (5.8) eps^6 coeff CS_6 =", sp.factor(cs6))
        # Minimize ex4 over m1, z3 at s_k=0!
        ex4_s0 = sp.expand(ex4.subs(s_k, 0))
        # Evaluate at m1 = 0, z3 = 0, s_k = 0:
        print("  ex4(m1=0, z3=0, s=0) =", sp.factor(ex4_s0.subs({m1: 0, z3: 0})))
        print("  CS_6(z3=0, s=0) =", sp.factor(cs6.subs({z3: 0, s_k: 0})))
        # Complete the square in m1 and z3 for ex4_s0!
        dm = sp.diff(ex4_s0, m1)
        m1_opt = sp.solve(dm, m1)[0]
        ex4_min_m1 = sp.factor(sp.simplify(ex4_s0.subs(m1, m1_opt)))
        print("  ex4 minimized over m1 (at s=0) =", ex4_min_m1)


def deep_b2():
    print("\n================ DEEP B2: TET+CENTER, TRI+CENTER EXACT, FIBER OBSTRUCTION ================")
    # 1. Inspect Tet+center (N=5, R^3, alpha=1) properly!
    tet = np.array([[1., 1., 1.], [1., -1., -1.], [-1., 1., -1.], [-1., -1., 1.]]) / np.sqrt(3)
    X5 = np.vstack([tet, [[0., 0., 0.]]])
    # Along ray toward face center (-1,-1,-1)/sqrt(3): p = -t*(1,1,1)/sqrt(3), t > 0!
    # Compute V(t) and Hessian eigenvalues along that ray directly!
    for alpha in [1.0, 2.0]:
        d = 1.0 + alpha
        # Find local min along ray p = -t * tet[0] for small q0!
        for q0 in [1e-6, 1e-4, 1e-3, 5e-3]:
            q = np.array([1., 1., 1., 1., q0])
            ts = np.linspace(0.01, 0.5, 5000)
            # Compute radial derivative along u_dir = -tet[0]
            u_dir = -tet[0]
            best_t = None
            prev_f = None
            for t in ts:
                p = t * u_dir
                v = X5 - p
                R = (v * v).sum(1)
                f = (q / R**d) @ v  # points in direction of -grad V
                fr = f @ u_dir
                if prev_f is not None and prev_f * fr < 0:
                    # refine by bisection
                    lo, hi = t - (ts[1] - ts[0]), t
                    for _ in range(60):
                        mid = 0.5 * (lo + hi)
                        pm = mid * u_dir
                        vm = X5 - pm
                        Rm = (vm * vm).sum(1)
                        fm = ((q / Rm**d) @ vm) @ u_dir
                        if prev_f * fm <= 0:
                            hi = mid
                        else:
                            lo = mid
                    p_eq = 0.5 * (lo + hi) * u_dir
                    v_eq = X5 - p_eq
                    R_eq = (v_eq * v_eq).sum(1)
                    w = q / R_eq**d
                    w /= w.sum()
                    H = 2 * d * ((w / R_eq)[:, None] * v_eq).T @ v_eq - np.eye(3)
                    ev = np.linalg.eigvalsh(H)
                    print(f"  Tet+center alpha={alpha}, q0={q0}: ray root t={0.5*(lo+hi):.6f}, H_eigs={np.round(ev, 5)}")
                prev_f = fr

    # 2. Exact rational witness for Tri+center 3 strict minima (alpha=1/2, 1, 2)!
    # Put equilateral triangle vertices at (1,0), (-1/2, sqrt(3)/2), (-1/2, -sqrt(3)/2), center at (0,0).
    # Ray toward midpoint of edge 2-3 is (-t, 0) for t in (0, 1/2)!
    # Check distances squared from (-t, 0):
    #   R1 = (1+t)^2
    #   R2 = R3 = (1/2 - t)^2 + 3/4 = 1 - t + t^2
    #   R4 = t^2
    # ZERO SQUARE ROOTS!! ALL R_i ARE RATIONAL IN t!!
    t_s, d_s = sp.symbols("t d", positive=True)
    R1 = (1 + t_s) ** 2
    R2 = 1 - t_s + t_s**2
    R4 = t_s**2
    # Horizontal field at (-t, 0): sum q_i (p_x - a_{ix}) / R_i^d = 0
    # p_x - a_{1x} = -t - 1 = -(1+t)
    # p_x - a_{2x} = -t + 1/2 = (1 - 2t)/2 (two of these!)
    # p_x - a_{4x} = -t
    # So q4 * (-t) / t^(2d) + 1 * (-(1+t)) / (1+t)^(2d) + 2 * ((1-2t)/2) / (1-t+t^2)^d = 0
    # => q4(t) = t^(2d-1) * [ (1-2t)/(1-t+t^2)^d - 1/(1+t)^(2d-1) ]
    q4_expr = t_s ** (2 * d_s - 1) * ((1 - 2 * t_s) / R2**d_s - 1 / (1 + t_s) ** (2 * d_s - 1))
    print("\n  Exact Tri+center q4(t) formula:", q4_expr)
    # Check Taylor expansion as t -> 0+:
    q4_ser = sp.series(q4_expr / t_s ** (2 * d_s - 1), t_s, 0, 4)
    print("  q4(t)/t^(2d-1) series at t=0:", q4_ser)
    # Check Hessian diagonal (H_xx, H_yy) at (-t, 0) for t = 1/10, d = 2 (alpha=1) and d=3/2 (Coulomb):
    for d_val in [sp.Rational(3, 2), sp.Integer(2), sp.Integer(3)]:
        # For Coulomb (d=3/2), pick t so 1 - t + t^2 is a perfect square!
        # Wait: 1 - t + t^2 = u^2: set t = (1 - m^2)/(1 - 2m) or test rational t = 3/8 -> 1 - 3/8 + 9/64 = 49/64 = (7/8)^2!!
        # WAIT: 1 - 3/8 + 9/64 = (64 - 24 + 9)/64 = 49/64 = (7/8)^2!! Try t = 3/8 or t = 5/21 or t = 7/40 or t = 1/3?
        # Parametrize 1 - t + t^2 = (1 - m t)^2 => 1 - t + t^2 = 1 - 2mt + m^2 t^2 => t = (2m - 1)/(m^2 - 1)!
        # Try m = 5 => t = 9/24 = 3/8 (check: 1-3/8+9/64=49/64); m = 10 => t = 19/99; m = 15 => t = 29/224!
        # Let's test m = 10 (t = 19/99) and m = 20 (t = 39/399 = 13/133)!
        for t_cand in [sp.Rational(3, 8), sp.Rational(19, 99), sp.Rational(13, 133), sp.Rational(1, 10)]:
            if d_val == sp.Rational(3, 2) and not sp.sqrt(1 - t_cand + t_cand**2).is_rational:
                continue
            R1v = (1 + t_cand) ** 2
            R2v = 1 - t_cand + t_cand**2
            R4v = t_cand**2
            q4v = sp.simplify(q4_expr.subs({t_s: t_cand, d_s: d_val}))
            if q4v <= 0:
                continue
            # Hessian / (2*alpha): S_xx = sum w_i (dx_i)^2 / R_i, etc.
            # Actually direct Hessian of V = sum q_i R_i^(-alpha):
            # V_xx / (2*alpha) = sum q_i [ 2*d*(dx_i)^2 / R_i^(d+1) - 1/R_i^d ]
            # V_yy / (2*alpha) = sum q_i [ 2*d*(dy_i)^2 / R_i^(d+1) - 1/R_i^d ]
            terms = [
                (sp.Integer(1), -t_cand - 1, sp.Integer(0), R1v),
                (sp.Integer(1), -t_cand + sp.Rational(1, 2), -sp.sqrt(3) / 2, R2v),
                (sp.Integer(1), -t_cand + sp.Rational(1, 2), sp.sqrt(3) / 2, R2v),
                (q4v, -t_cand, sp.Integer(0), R4v),
            ]
            Hxx = sp.simplify(sum(qi * (2 * d_val * dx**2 / Ri ** (d_val + 1) - 1 / Ri**d_val) for qi, dx, dy, Ri in terms))
            Hyy = sp.simplify(sum(qi * (2 * d_val * dy**2 / Ri ** (d_val + 1) - 1 / Ri**d_val) for qi, dx, dy, Ri in terms))
            print(f"  Tri+center d={d_val}, t={t_cand}: q4={q4v} (~{float(q4v):.6e}), Hxx={float(Hxx):.6f}, Hyy={float(Hyy):.6f}, MIN={Hxx>0 and Hyy>0}")

    # 3. Also check if Tet+center has rational witness!
    # Vertices (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1), center (0,0,0) (all unit-sphere radius sqrt(3)).
    # Face-center ray: p = (-t, -t, -t) (t in (0, 1/3))!
    # R1 = 3*(1+t)^2
    # R2 = R3 = R4 = (1+t)^2 + 2*(1-t)^2? Wait: (-t - 1)^2 + (-t + 1)^2 + (-t + 1)^2 = (1+t)^2 + 2(1-t)^2 = 3 - 2t + 3t^2!
    # R5 = 3*t^2!
    # Check field along (1,1,1):
    # p - a1 = (-t-1)(1,1,1) -> dot(1,1,1) = -3(1+t)
    # p - a2 = (-t-1, -t+1, -t+1) -> dot(1,1,1) = 1 - 3t (three of these!)
    # p - a5 = (-t, -t, -t) -> dot(1,1,1) = -3t
    # So q5(t) = (3 t^2)^d / (3t) * [ 3*(1-3t)/(3 - 2t + 3t^2)^d - 3*(1+t)/(3(1+t)^2)^d ]
    # WAIT: check Taylor series of Tet+center q5(t) at t=0!
    R1_3 = 3 * (1 + t_s) ** 2
    R2_3 = 3 - 2 * t_s + 3 * t_s**2
    q5_ratio = (3**d_s / 3) * (3 * (1 - 3 * t_s) / R2_3**d_s - 3 * (1 + t_s) / R1_3**d_s)
    q5_expr = t_s ** (2 * d_s - 1) * q5_ratio
    print("\n  Tet+center q5(t)/t^(2d-1) series at t=0:", sp.simplify(sp.series(q5_ratio, t_s, 0, 4)))
    for d_val in [sp.Integer(2), sp.Integer(3)]:
        for t_cand in [sp.Rational(1, 20), sp.Rational(1, 50), sp.Rational(1, 100)]:
            q5v = sp.simplify(q5_expr.subs({t_s: t_cand, d_s: d_val}))
            if q5v <= 0:
                continue
            pts3 = [
                (sp.Integer(1), (-t_cand - 1, -t_cand - 1, -t_cand - 1)),
                (sp.Integer(1), (-t_cand - 1, -t_cand + 1, -t_cand + 1)),
                (sp.Integer(1), (-t_cand + 1, -t_cand - 1, -t_cand + 1)),
                (sp.Integer(1), (-t_cand + 1, -t_cand + 1, -t_cand - 1)),
                (q5v, (-t_cand, -t_cand, -t_cand)),
            ]
            # Radial direction u_r = (1,1,1)/sqrt(3), transverse u_t = (1,-1,0)/sqrt(2)
            Hrr = sp.Integer(0)
            Htt = sp.Integer(0)
            for qi, vec in pts3:
                Ri = sum(x * x for x in vec)
                dr = sum(vec) / sp.sqrt(3)
                dt = (vec[0] - vec[1]) / sp.sqrt(2)
                Hrr += qi * (2 * d_val * dr**2 / Ri ** (d_val + 1) - 1 / Ri**d_val)
                Htt += qi * (2 * d_val * dt**2 / Ri ** (d_val + 1) - 1 / Ri**d_val)
            Hrr = sp.simplify(Hrr)
            Htt = sp.simplify(Htt)
            print(f"  Tet+center d={d_val}, t={t_cand}: q5={float(q5v):.6e}, Hrr={float(Hrr):.6f}, Htt={float(Htt):.6f}, MIN={Hrr>0 and Htt>0}")


def deep_b3():
    print("\n================ DEEP B3: INCENTER UNIQUENESS, Z_3 != 0, ISOTROPIC d-SIMPLICES ================")
    # Exact symbolic proof in tangent lengths u, v, w > 0 for ANY triangle!
    u, v, w = sp.symbols("u v w", positive=True)
    # Sides a = v+w, b = u+w, c = u+v, semiperimeter s = u+v+w, inradius^2 = uvw/s
    # Place incenter I at (0,0), side a = BC horizontal below at y = -r_in,
    # Wait: let's place vertices explicitly using rational coordinates if possible, or compute DS_I and |Z_3|^2 symbolically!
    # Even cleaner: place I at (0,0), vertex A at (r_in / tan(A/2), ...) -> NO, use complex/trig in half-angles!
    # Let x = tan(A/2), y = tan(B/2), z = tan(C/2) with xy + yz + zx = 1!
    # Even simpler: u = r/x, v = r/y, w = r/z, so xy + yz + zx = 1 <=> r^2(u+v+w) = uvw!
    # Set r = sqrt(u*v*w / (u+v+w)).
    # Incenter at (0,0). Put edge BC on line y = -r, with tangency point at (0, -r):
    #   B = (-v, -r), C = (w, -r)!
    # Check: |BC| = v + w = a! Distance from I=(0,0) to B is sqrt(v^2 + r^2) = sqrt(v^2 + uvw/s) = sqrt(v(uv+v^2+vw+uw)/s) = sqrt(v(v+u)(v+w)/s) = sqrt(v*c*a/s)!
    # Wait: where is A? Line through B tangent to circle of radius r at angle pi - B from BC!
    # Unit normal to BC is (0, -1). Rotate by angle B? Easier: reflection of tangency point (0, -r) across IB gives tangency point on AB!
    # Let's compute A directly in rational functions of (u, v, w, r)!
    s = u + v + w
    r2 = u * v * w / s
    r_in = sp.sqrt(r2)
    B_pt = (-v, -r_in)
    C_pt = (w, -r_in)
    # Tangency point T_c on AB is reflection of (0, -r) across line IB (direction (-v, -r)):
    # Projection of (0, -r) onto (-v, -r): dot = r^2, norm^2 = v^2 + r^2
    # Reflect: T_c = 2 * (r^2 / (v^2+r^2)) * (-v, -r) - (0, -r) = (-2 v r^2 / (v^2+r^2), r (v^2 - r^2) / (v^2+r^2))
    # Similarly T_b on AC: T_b = (2 w r^2 / (w^2+r^2), r (w^2 - r^2) / (w^2+r^2))
    # Vertex A lies on tangent at T_c (perp to T_c) at distance u from T_c (same direction as T_c - B)!
    # Direction from B to T_c has length v! So A = T_c + (u/v) * (T_c - B)!
    # Wait: check |T_c - B| = v! Let's compute A directly!
    Tc_x = -2 * v * r2 / (v**2 + r2)
    Tc_y = r_in * (v**2 - r2) / (v**2 + r2)
    Ax = sp.simplify(Tc_x + (u / v) * (Tc_x - (-v)))
    Ay = sp.simplify(Tc_y + (u / v) * (Tc_y - (-r_in)))
    # Check |A - B|^2 == (u+v)^2 and |A - C|^2 == (u+w)^2!
    dAB2 = sp.simplify((Ax - B_pt[0]) ** 2 + (Ay - B_pt[1]) ** 2)
    dAC2 = sp.simplify((Ax - C_pt[0]) ** 2 + (Ay - C_pt[1]) ** 2)
    print("  Check |A-B|^2 - (u+v)^2:", sp.simplify(dAB2 - (u + v) ** 2))
    print("  Check |A-C|^2 - (u+w)^2:", sp.simplify(dAC2 - (u + w) ** 2))

    # Compute |Z_3|^2 = |sum (lam_k / sqrt(R_k)) * (n_kx + i n_ky)^3|^2!
    pts = [(Ax, Ay), B_pt, C_pt]
    sides = [v + w, u + w, u + v]
    P_per = 2 * s
    lams = [side / P_per for side in sides]
    # n_k = (a_k) / sqrt(R_k), so z_k^3 / sqrt(R_k) = (x_k + i y_k)^3 / R_k^2!
    # NO SQUARE ROOTS IN R_k^2!! (Except linear factor of r_in in y_k!)
    Re_Z3 = sp.Integer(0)
    Im_Z3 = sp.Integer(0)
    for (xk, yk), lk in zip(pts, lams):
        Rk = sp.simplify(xk**2 + yk**2)
        re3 = xk**3 - 3 * xk * yk**2
        im3 = 3 * xk**2 * yk - yk**3
        Re_Z3 += lk * re3 / Rk**2
        Im_Z3 += lk * im3 / Rk**2
    Z3_sq = sp.factor(sp.simplify(Re_Z3**2 + Im_Z3**2))
    print("  EXACT |Z_3(I)|^2 in (u,v,w) =", Z3_sq)

    # Now compute det(DS_I) (Jacobian of (S_xx - S_yy, 2 S_xy) w.r.t. (px, py) at I = (0,0))!
    px, py = sp.symbols("px py", real=True)
    # Barycentric coords of (px, py): linear functions lam_k(px, py) = lams[k] + c_kx*px + c_ky*py
    # Solve [Ax, Bx, Cx; Ay, By, Cy; 1, 1, 1] [lam1, lam2, lam3]^T = [px, py, 1]^T
    M_bary = sp.Matrix([[pts[0][0], pts[1][0], pts[2][0]], [pts[0][1], pts[1][1], pts[2][1]], [1, 1, 1]])
    lam_p = M_bary.LUsolve(sp.Matrix([px, py, 1]))
    # S_xx - S_yy = sum lam_k(p) * ((xk-px)^2 - (yk-py)^2) / ((xk-px)^2 + (yk-py)^2)
    # 2 S_xy = sum lam_k(p) * 2*(xk-px)*(yk-py) / ((xk-px)^2 + (yk-py)^2)
    # Differentiate at px=py=0!
    f1 = sum(lam_p[k] * ((pts[k][0] - px) ** 2 - (pts[k][1] - py) ** 2) / ((pts[k][0] - px) ** 2 + (pts[k][1] - py) ** 2) for k in range(3))
    f2 = sum(lam_p[k] * 2 * (pts[k][0] - px) * (pts[k][1] - py) / ((pts[k][0] - px) ** 2 + (pts[k][1] - py) ** 2) for k in range(3))
    J_S = sp.Matrix([
        [sp.diff(f1, px).subs({px: 0, py: 0}), sp.diff(f1, py).subs({px: 0, py: 0})],
        [sp.diff(f2, px).subs({px: 0, py: 0}), sp.diff(f2, py).subs({px: 0, py: 0})],
    ])
    det_JS = sp.factor(sp.simplify(J_S.det()))
    print("  EXACT det(D(S_xx-S_yy, 2*S_xy) at I) =", det_JS)

    # Check if right-corner tetrahedron (0,0,0), (1,0,0), (0,1,0), (0,0,h) is EVER isotropic!
    # Edge squared lengths:
    # d01^2 = 1, d02^2 = 1, d03^2 = h^2
    # d12^2 = 2, d13^2 = 1+h^2, d23^2 = 1+h^2
    # Opposite pairs: (d01^2, d23^2) = (1, 1+h^2), (d02^2, d13^2) = (1, 1+h^2), (d03^2, d12^2) = (h^2, 2)!
    # Rank-1 separability: (2*1 + c)(2*(1+h^2) + c) == (2*h^2 + c)(2*2 + c)
    h_s, c_s = sp.symbols("h c", positive=True)
    eq_c = sp.expand((2 + c_s) * (2 + 2 * h_s**2 + c_s) - (2 * h_s**2 + c_s) * (4 + c_s))
    print("\n  Right-corner tet rank-1 equation:", sp.factor(eq_c))
    # WAIT: c = 2*(1 - h^2) / ... let's solve!
    c_sol = sp.solve(eq_c, c_s)
    print("  Solved c =", c_sol)


def deep_b4():
    print("\n================ DEEP B4: CLEAN FILTER ON ALL 121 FLAT CASES + 5+ SEARCH + 4D FLAT ================")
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
        # Strict filter: true nondegenerate companion away from flat point 0!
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

    # Re-scan ALL 9 '2-companion' cases!
    two_comp = [i for i, c in enumerate(data) if len(c["boxes"]) == 2]
    print(f"  Re-scanning all {len(two_comp)} '2-companion' cases cleanly:")
    for idx in two_comp:
        u = [float(x) for x in data[idx]["u"]]
        P, idxs = scan_flat_clean(u, n_starts=3000, seed=idx + 100)
        dists = [round(float(np.linalg.norm(p)), 6) for p in P]
        print(f"    case #{idx:3d}: old=2 -> NEW={len(P)}, indices={idxs}, sum={sum(idxs)}, |p|={dists}")

    # Check indices on ALL 111 '3-companion' cases (fast check directly from stored boxes!)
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

    # Search for >= 5 companions across 200 diverse & extreme u in S^3_+!
    rng = np.random.default_rng(20260)
    test_us = [
        [0.98, 0.1, 0.1, 0.1],
        [0.95, 0.25, 0.15, 0.10],
        [0.7, 0.7, 0.1, 0.1],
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
    max_c = 0
    for u in test_us:
        P, idxs = scan_flat_clean(u, n_starts=700, seed=31)
        k = (len(P), tuple(sorted(idxs)))
        comp_hist[k] = comp_hist.get(k, 0) + 1
        if len(P) > max_c:
            max_c = len(P)
            print(f"    NEW MAX clean companions={len(P)}, indices={idxs}, u={[round(x/np.linalg.norm(u),4) for x in u]}")
    print("  Clean companion histogram over 89 flat tetrahedra:", comp_hist)

    # Test 4D flat harmonic 4-simplex (N=5, d=4, alpha=1 => d_riesz=2, q_i = u_i^4 / (1 - u_i^2))!
    print("\n  Testing 4D flat harmonic 4-simplices (N=5, d=4, alpha=1):")
    for label, u_vec in [
        ("regular_4simplex", [1., 1., 1., 1., 1.]),
        ("perturbed_4simplex_A", [1.05, 1.02, 0.99, 0.97, 0.96]),
        ("perturbed_4simplex_B", [1.5, 1.2, 1.0, 0.8, 0.6]),
        ("skew_4simplex_C", [2.5, 1.0, 0.9, 0.8, 0.7]),
    ]:
        u = np.array(u_vec, dtype=float)
        u /= np.linalg.norm(u)
        B = null_space(u[None, :])  # 5x4
        X = B * (u / (1.0 - u * u))[:, None]
        q = u**4 / (1.0 - u * u)
        # Verify flat at 0:
        R0 = (X * X).sum(1)
        w0 = q / R0**2
        w0 /= w0.sum()
        f0 = (w0[:, None] * X).sum(0)
        H0 = 4.0 * ((w0 / R0)[:, None] * X).T @ X - np.eye(4)
        # Search companions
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
    deep_b1()
    deep_b2()
    deep_b3()
    deep_b4()
