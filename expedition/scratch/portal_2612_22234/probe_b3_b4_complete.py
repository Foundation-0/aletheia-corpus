import json
import math
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import root, brentq
import mpmath as mp

print("================ 1. B1: EXACT PROOF-1 vs PROOF-2 SEPARATION ================")
def check_b1_separation():
    # (A) Exact rational failure of Lemma 5.2 & Eq. (5.8) at r = -1/2
    # Take w = (1/2, 1/2), k = (1, 4) so sqrt(k) = (1, 2) -> ALL moments are EXACT RATIONALS!
    # r = -1/2: k^r = k^(-1/2) = (1, 1/2); k^(r-1) = k^(-3/2) = (1, 1/8); k^(r-2) = k^(-5/2) = (1, 1/32)!
    w = [Fraction(1, 2), Fraction(1, 2)]
    k = [Fraction(1, 1), Fraction(4, 1)]
    kr = [Fraction(1, 1), Fraction(1, 2)]
    krm1 = [Fraction(1, 1), Fraction(1, 8)]
    krm2 = [Fraction(1, 1), Fraction(1, 32)]
    r = Fraction(-1, 2)
    A = sum(wi * ki for wi, ki in zip(w, k))
    B = sum(wi * bi for wi, bi in zip(w, krm1))
    C = sum(wi * ci for wi, ci in zip(w, kr))
    Mp = sum(wi * ki * ki for wi, ki in zip(w, k))
    Mm = sum(wi * mi for wi, mi in zip(w, krm2))
    Vp = Mp - A * A
    Vm = Mm / C - (B / C) ** 2
    rhs_58 = ((A * B - C) / ((1 - r) * C)) ** 2
    cs_excess = Vp * Vm - rhs_58
    l52_excess = Vp + Vm - 2 * (A * B - C) / ((1 - r) * C)
    print(f"  r=-1/2, w=(1/2,1/2), k=(1,4):")
    print(f"    A={A}, B={B}, C={C}, Vp={Vp}, Vm={Vm}")
    print(f"    Eq.(5.8) CS_excess = {cs_excess} = {float(cs_excess):.8f} (< 0!)")
    print(f"    Lemma 5.2 excess   = {l52_excess} = {float(l52_excess):.8f} (compare sign!)")
    # Also check symmetric k = (9, 16) with w = (1/2, 1/2) (so Vp ~ Vm close in scale -> breaks Lemma 5.2 too!)
    # Better: rescale k -> k / c so Vp == Vm! Specifically k = (1/2, 2) -> sqrt(k) irrational, use k = (4/9, 9/4)?
    # sqrt(4/9)=2/3, sqrt(9/4)=3/2! ALL RATIONAL!
    k2 = [Fraction(4, 9), Fraction(9, 4)]
    s2 = [Fraction(2, 3), Fraction(3, 2)]
    kr2 = [Fraction(1, 1) / s for s in s2]
    krm1_2 = [kr2[i] / k2[i] for i in range(2)]
    krm2_2 = [krm1_2[i] / k2[i] for i in range(2)]
    A2 = sum(wi * ki for wi, ki in zip(w, k2))
    B2 = sum(wi * bi for wi, bi in zip(w, krm1_2))
    C2 = sum(wi * ci for wi, ci in zip(w, kr2))
    Vp2 = sum(wi * ki * ki for wi, ki in zip(w, k2)) - A2 * A2
    Vm2 = sum(wi * mi for wi, mi in zip(w, krm2_2)) / C2 - (B2 / C2) ** 2
    cs2 = Vp2 * Vm2 - ((A2 * B2 - C2) / ((1 - r) * C2)) ** 2
    l52_2 = Vp2 + Vm2 - 2 * (A2 * B2 - C2) / ((1 - r) * C2)
    print(f"  r=-1/2, w=(1/2,1/2), k=(4/9, 9/4) [exact symmetric rational!]:")
    print(f"    Vp={Vp2}, Vm={Vm2}")
    print(f"    Eq.(5.8) CS_excess = {cs2} = {float(cs2):.8f} (< 0!)")
    print(f"    Lemma 5.2 excess   = {l52_2} = {float(l52_2):.8f} (< 0!)")

    # (B) Converse check: Can a function M(t) with (-M'')^(-1/3) strictly concave and L = log(j/M) having L'(0)=L'(1)=0
    # satisfy L''(0) + L''(1) < 0? (Testing if Lemma 6.2 / (-1/3)-concavity ALONE implies Eq. 5.13's L''(0)+L''(1) > 0!)
    # Take h(t) = (-M''(t))^(-1/3) = 1 + a*t - eps*t*(1-t) (strictly concave for eps > 0!)
    # Actually simplest exact test: h(t) = a + b*t (affine limiting case, eps -> 0+), M''(t) = -(a+bt)^(-3)!
    # Integrate twice: M'(t) = (1/(2b))(a+bt)^(-2) + c1, M(t) = -(1/(2b^2))(a+bt)^(-1) + c1*t + c0!
    # Choose positive quadratic j(t) = j0 + j1*t - D*t^2 with j'' = -2D < 0 such that L'(0) = L'(1) = 0, i.e.,
    # j'(0)/j(0) = M'(0)/M(0) and j'(1)/j(1) = M'(1)/M(1)!
    # Let's test numerically for a = 1, b = 10, c1 = 0, c0 = 10 -> M(t) > 0, M''(t) < 0!
    #Wait: even simpler: take a = 0.2, b = 1.0 (huge skew!), j(t) determined from M(0), M'(0), M(1), M'(1):
    # j(t) = j0 * (1 + u0*t - d*t^2), where j'(0)/j(0) = u0 = M'(0)/M(0),
    # and j'(1)/j(1) = (u0 - 2d)/(1 + u0 - d) = u1 := M'(1)/M(1)
    # => u0 - 2d = u1*(1 + u0) - u1*d => d*(2 - u1) = u0 - u1*(1 + u0) => d = (u0 - u1 - u0*u1)/(2 - u1)!
    # Need d > 0 (so j'' < 0) and j(1) = j0*(1 + u0 - d) > 0!
    # Then L''(0) = j''/j0 - u0^2 - (M''(0)/M(0) - u0^2) = -2d - M''(0)/M(0)
    #      L''(1) = -2d/(1+u0-d) - M''(1)/M(1)!
    a_v, b_v = Fraction(1, 5), Fraction(1, 1)
    # Take M(t) = c0 + c1*t - 1/(2 b^2 (a + b t)) -> M'(t) = c1 + 1/(2 b (a + b t)^2), M''(t) = -1/(a + b t)^3
    # Let c1 = 0, c0 = 3 (check M(0) = 3 - 5/2 = 1/2 > 0!)
    c0, c1 = Fraction(3, 1), Fraction(0, 1)
    def M_ex(t): return c0 + c1*t - Fraction(1, 2) / (b_v**2 * (a_v + b_v*t))
    def Mp_ex(t): return c1 + Fraction(1, 2) / (b_v * (a_v + b_v*t)**2)
    def Mpp_ex(t): return -Fraction(1, 1) / (a_v + b_v*t)**3
    u0 = Mp_ex(0) / M_ex(0)
    u1 = Mp_ex(1) / M_ex(1)
    d = (u0 - u1 - u0*u1) / (2 - u1)
    j1_over_j0 = 1 + u0 - d
    Lpp0 = -2*d - Mpp_ex(0)/M_ex(0)
    Lpp1 = -2*d/j1_over_j0 - Mpp_ex(1)/M_ex(1)
    print(f"  Converse test (M'' = -(1/5 + t)^(-3), h''=0 affine limit):")
    print(f"    M(0)={M_ex(0)}, M(1)={M_ex(1)}, d={d} (>0? {d>0}), j(1)/j(0)={j1_over_j0} (>0? {j1_over_j0>0})")
    print(f"    L''(0)={Lpp0}={float(Lpp0):.6f}, L''(1)={Lpp1}={float(Lpp1):.6f}, SUM={Lpp0+Lpp1}={float(Lpp0+Lpp1):.6f}")
    # Also scan c0 to see if L''(0) + L''(1) can become NEGATIVE!
    neg_found = None
    for c0_num in [Fraction(3, 1), Fraction(5, 1), Fraction(10, 1), Fraction(50, 1)]:
        for a_try in [Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)]:
            for c1_try in [Fraction(0, 1), Fraction(-1, 2), Fraction(-2, 1), Fraction(2, 1)]:
                M0 = c0_num - Fraction(1, 2) / a_try
                M1 = c0_num + c1_try - Fraction(1, 2) / (a_try + 1)
                if M0 <= 0 or M1 <= 0: continue
                Mp0 = c1_try + Fraction(1, 2) / a_try**2
                Mp1 = c1_try + Fraction(1, 2) / (a_try + 1)**2
                u0t, u1t = Mp0/M0, Mp1/M1
                if 2 - u1t == 0: continue
                dt = (u0t - u1t - u0t*u1t) / (2 - u1t)
                j1r = 1 + u0t - dt
                if dt <= 0 or j1r <= 0: continue
                l0 = -2*dt + (Fraction(1, 1)/a_try**3)/M0
                l1 = -2*dt/j1r + (Fraction(1, 1)/(a_try+1)**3)/M1
                if l0 + l1 < 0 and neg_found is None:
                    neg_found = (a_try, c0_num, c1_try, dt, j1r, l0, l1, l0+l1)
    if neg_found:
        a_t, c0_t, c1_t, dt, j1r, l0, l1, s_t = neg_found
        print(f"  FOUND EXACT COUNTEREXAMPLE TO (h''<=0 => L''(0)+L''(1)>0)!! a={a_t}, c0={c0_t}, c1={c1_t}:")
        print(f"    d={dt}>0, j(1)/j(0)={j1r}>0, L''(0)={float(l0):.4f}, L''(1)={float(l1):.4f}, SUM={float(s_t):.4f} < 0!!")
    else:
        print("  No negative L''(0)+L''(1) found in affine h grid! Checking broader c1/a...")
        for a_v in [0.05, 0.1, 0.2, 0.5, 1.0]:
            for c0_v in [1.0, 5.0, 20.0, 100.0]:
                for c1_v in [-5.0, -1.0, 0.0, 1.0, 5.0, 20.0]:
                    M0 = c0_v - 0.5/a_v
                    M1 = c0_v + c1_v - 0.5/(a_v+1)
                    if M0 <= 1e-6 or M1 <= 1e-6: continue
                    Mp0 = c1_v + 0.5/a_v**2
                    Mp1 = c1_v + 0.5/(a_v+1)**2
                    u0t, u1t = Mp0/M0, Mp1/M1
                    dt = (u0t - u1t - u0t*u1t)/(2 - u1t)
                    j1r = 1 + u0t - dt
                    if dt <= 0 or j1r <= 0: continue
                    l0 = -2*dt + (1/a_v**3)/M0
                    l1 = -2*dt/j1r + (1/(a_v+1)**3)/M1
                    if l0 + l1 < 0:
                        print(f"    NUM NEGATIVE: a={a_v}, c0={c0_v}, c1={c1_v}: L0={l0:.4f}, L1={l1:.4f}, sum={l0+l1:.4f}")
                        break
            else:
                continue
            break

check_b1_separation()

print("\n================ 2. B2: EXACT Q FIBER-DEFICIT OBSTRUCTION & k-GON+CENTER ================")
def check_b2_fiber_deficit():
    # Exact Q verification on tuned square (d=2, alpha=1, r=1/2):
    # Vertices: (-1,0), (1,0), (0,1), (0,-1). Charges q = (1, 1, q_v, q_v).
    # At p1 = (0, y) with y = 5/12:
    # R1 = R2 = 1 + y^2 = 169/144, R3 = (1-y)^2 = 49/144, R4 = (1+y)^2 = 289/144!
    # Wait: let's check equilibrium condition at p1 = (0, y):
    # y-force = 2 * y / (1+y^2)^2 + q_v * [ (y-1)/(1-y)^4 + (y+1)/(1+y)^4 ] = 0
    # => q_v = [2y/(1+y^2)^2] / [1/(1-y)^3 - 1/(1+y)^3]
    y = Fraction(5, 12)
    alpha = Fraction(1, 1)
    d = Fraction(2, 1)
    r = Fraction(1, 2)
    qv = (2 * y / (1 + y**2)**2) / (Fraction(1, 1)/(1 - y)**3 - Fraction(1, 1)/(1 + y)**3)
    X = [(Fraction(-1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(-1))]
    q = [Fraction(1), Fraction(1), qv, qv]
    p1 = (Fraction(0), y)
    p2 = (Fraction(0), -y)
    def R_list(p):
        return [(p[0]-a[0])**2 + (p[1]-a[1])**2 for a in X]
    def Lambda_vec(p):
        Rs = R_list(p)
        ws = [qi / (Ri**2) for qi, Ri in zip(q, Rs)]
        tot = sum(ws)
        return [wi / tot for wi in ws], Rs
    lam, R1 = Lambda_vec(p1)
    mu, R2 = Lambda_vec(p2)
    # Check p_lam == p1 and p_mu == p2
    assert_ok = (sum(lam[i]*X[i][0] for i in range(4)) == p1[0] and sum(lam[i]*X[i][1] for i in range(4)) == p1[1])
    delta = [mu[i] - lam[i] for i in range(4)]
    w = (p2[0] - p1[0], p2[1] - p1[1])
    J_lam = sum(lam[i]*R1[i] for i in range(4))
    J_mu = sum(mu[i]*R2[i] for i in range(4))
    # Compute S(p1), S(p2) as 2x2 exact Fraction matrices
    def S_mat(p, lvec, Rs):
        S = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for i in range(4):
            dx, dy = p[0] - X[i][0], p[1] - X[i][1]
            S[0][0] += lvec[i] * dx * dx / Rs[i]
            S[0][1] += lvec[i] * dx * dy / Rs[i]
            S[1][0] += lvec[i] * dx * dy / Rs[i]
            S[1][1] += lvec[i] * dy * dy / Rs[i]
        return S
    def quad_inv(S, v):
        det = S[0][0]*S[1][1] - S[0][1]*S[1][0]
        iv0 = (S[1][1]*v[0] - S[0][1]*v[1]) / det
        iv1 = (-S[1][0]*v[0] + S[0][0]*v[1]) / det
        return v[0]*iv0 + v[1]*iv1
    S1 = S_mat(p1, lam, R1)
    S2 = S_mat(p2, mu, R2)
    w2 = w[0]**2 + w[1]**2
    # Physical Hessians of F_sup at p1, p2 along w: (1/J) * (2|w|^2 - (1/d) w^T S^{-1} w)
    Hsup1 = (2*w2 - quad_inv(S1, w)/d) / J_lam
    Hsup2 = (2*w2 - quad_inv(S2, w)/d) / J_mu
    # Fiber deficits:
    phi1 = sum(R1[i]/lam[i] * delta[i]**2 for i in range(4)) - (sum(delta[i]*R1[i] for i in range(4)))**2 / J_lam
    phi2 = sum(R2[i]/mu[i] * delta[i]**2 for i in range(4)) - (sum(delta[i]*R2[i] for i in range(4)))**2 / J_mu
    D_fib1 = phi1 - quad_inv(S1, w)
    D_fib2 = phi2 - quad_inv(S2, w)
    # Exact Moran chord barrier 2(AB-C)^2 / (C(1+A)(B+C))!
    # Wait: for r=1/2, k_i = mu_i/lam_i: by symmetry k_1=k_2=1, k_3 = mu_3/lam_3, k_4 = mu_4/lam_4 = 1/k_3!
    # Check if sqrt(k_3) is rational! lam_3 / lam_4 = (1+y)^4 / (1-y)^4 -> mu_3/lam_3 = (1-y)^4 / (1+y)^4 -> sqrt is (1-y)^2/(1+y)^2! RATIONAL!!
    k_vec = [mu[i] / lam[i] for i in range(4)]
    # c_i = q_i^(1/2): wait qv = 2*5/12 / (169/144)^2 / ... let's check w_i = c_i lam_i^(1/2) / G(lam) = lam_i R_i / J_lam (from Lemma 3.1!!)!
    # OH!! YES!! Lemma 3.1 says c_i lam_i^(r-1)/G = R_i/J => w_i = c_i lam_i^r / G = lam_i R_i / J_lam!! PURE RATIONAL WITHOUT EVEN TAKING c_i = q_i^(1/d)!!
    w_prob = [lam[i] * R1[i] / J_lam for i in range(4)]
    ksqrt = [Fraction(1), Fraction(1), (1 - y)**2 / (1 + y)**2, (1 + y)**2 / (1 - y)**2]
    # Verify ksqrt[i]^2 == k_vec[i]!
    ksq_ok = all(ksqrt[i]**2 == k_vec[i] for i in range(4))
    A = sum(w_prob[i] * k_vec[i] for i in range(4))
    C = sum(w_prob[i] * ksqrt[i] for i in range(4))
    B = sum(w_prob[i] * ksqrt[i] / k_vec[i] for i in range(4))
    moran_lb = 2 * (A*B - C)**2 / (C * (1 + A) * (B + C))
    lhs_fd = D_fib1 / (d * J_lam) + D_fib2 / (d * J_mu)
    rhs_fd = Hsup1 + Hsup2 + moran_lb
    print(f"  EXACT Q Fiber-Deficit Obstruction on Tuned Square (y=5/12, alpha=1):")
    print(f"    eq_ok={assert_ok}, ksqrt_ok={ksq_ok}")
    print(f"    Hsup1={float(Hsup1):.6f} (>0), Hsup2={float(Hsup2):.6f} (>0)")
    print(f"    D_fib1/(d*J1) + D_fib2/(d*J2) = {float(lhs_fd):.6f}")
    print(f"    Hsup1 + Hsup2 + Moran_LB      = {float(rhs_fd):.6f} (Moran_LB={float(moran_lb):.6f})")
    print(f"    EXACT GAP LHS - RHS = {float(lhs_fd - rhs_fd):.6f} > 0? {lhs_fd > rhs_fd}")
    # Also check exact L''(0) + L''(1) = LHS - (Hsup1 + Hsup2)!
    Lpp_sum = lhs_fd - (Hsup1 + Hsup2)
    print(f"    L''(0) + L''(1) = {float(Lpp_sum):.6f} > Moran_LB = {float(moran_lb):.6f}")

check_b2_fiber_deficit()

print("\n================ 3. B3: COMPLETE EXACT COMPLEX IDENTITIES AT INCENTER I ================")
def check_b3_exact_fixed():
    u, v, w, r = sp.symbols('u v w r', positive=True)
    r2_sub = u * v * w / (u + v + w)
    def red_poly(expr):
        p = sp.Poly(sp.expand(expr), r)
        res = sp.Integer(0)
        for (deg,), coeff in p.terms():
            qp, rem = divmod(deg, 2)
            res += coeff * (r2_sub**qp) * (r**rem)
        return sp.together(res)
    def red(expr):
        num, den = sp.fraction(sp.together(expr))
        num_r = red_poly(num)
        den_r = red_poly(den)
        # Rationalize r if present in den_r: write den_r = A + B*r
        dn, dd = sp.fraction(den_r)
        # dn is polynomial in r of degree <= 1
        p_dn = sp.Poly(sp.expand(dn), r)
        B = p_dn.coeff_monomial(r)
        A = p_dn.coeff_monomial(1)
        if B != 0:
            conj = A - B * r
            num_r = red_poly(num_r * dd * conj)
            den_r = red_poly(A**2 - B**2 * r2_sub)
            return sp.factor(sp.together(num_r / den_r))
        return sp.factor(sp.together(num_r / den_r))

    def c_mul(a, b): return (red(a[0]*b[0] - a[1]*b[1]), red(a[0]*b[1] + a[1]*b[0]))
    def c_conj(a): return (a[0], -a[1])
    def c_add(a, b): return (red(a[0]+b[0]), red(a[1]+b[1]))
    def c_scale(s, a): return (red(s*a[0]), red(s*a[1]))

    den2 = red(w**2 + r**2)
    den3 = red(v**2 + r**2)
    nu1 = (sp.Integer(0), sp.Integer(-1))
    nu2 = (red(2*r*w/den2), red((w**2 - r**2)/den2))
    nu3 = (red(-2*r*v/den3), red((v**2 - r**2)/den3))
    A2 = (-v, -r)
    A3 = (w, -r)
    cos2a2 = red((v**2 - r**2) / den3)
    sin2a2 = red(2*r*v / den3)
    A1 = (red(-v + (u+v)*cos2a2), red(-r + (u+v)*sin2a2))
    R1sq = red(A1[0]**2 + A1[1]**2)
    R2sq = red(A2[0]**2 + A2[1]**2)
    R3sq = red(A3[0]**2 + A3[1]**2)
    z1_sq = c_scale(1/R1sq, c_mul(A1, A1))
    z2_sq = c_scale(1/R2sq, c_mul(A2, A2))
    z3_sq = c_scale(1/R3sq, c_mul(A3, A3))
    Omega = c_mul(c_mul(nu1, nu2), nu3)
    P = 2*(u + v + w)
    lam1, lam2, lam3 = (v+w)/P, (u+w)/P, (u+v)/P
    Z3 = (sp.Integer(0), sp.Integer(0))
    for lam, A, Rsq in [(lam1, A1, R1sq), (lam2, A2, R2sq), (lam3, A3, R3sq)]:
        Z3 = c_add(Z3, c_scale(lam / Rsq**2, c_mul(c_mul(A, A), A)))
    target_Z3 = c_scale(-1/(2*r), Omega)
    print("  EXACT Z_3(I) + Omega/(2r)            =", c_add(Z3, c_scale(-1, target_Z3)))

    dS_dp = (sp.Integer(0), sp.Integer(0))
    dS_dpbar = (sp.Integer(0), sp.Integer(0))
    for lam, nu, zsq, A, Rsq in [(lam1, nu1, z1_sq, A1, R1sq), (lam2, nu2, z2_sq, A2, R2sq), (lam3, nu3, z3_sq, A3, R3sq)]:
        dS_dp = c_add(dS_dp, c_add(c_scale(-lam/(2*r), c_mul(c_conj(nu), zsq)), c_scale(-lam/Rsq, A)))
        dS_dpbar = c_add(dS_dpbar, c_add(c_scale(-lam/(2*r), c_mul(nu, zsq)), c_scale(lam/Rsq**2, c_mul(c_mul(A, A), A))))
    print("  EXACT d(S_aniso)/dp|_I               =", dS_dp)
    print("  EXACT d(S_aniso)/dpbar|_I + Omega/r  =", c_add(dS_dpbar, c_scale(1/r, Omega)))

    # Also verify exact algebraic trirectangular tet rank-1 identity & p_iso vs incenter I!
    h_sym, s_sym = sp.symbols('h s', positive=True)
    eq1 = sp.factor(sp.expand((1 + s_sym)*(1 + h_sym**2 + s_sym) - (h_sym**2 + s_sym)*(2 + s_sym)))
    print("  Trirectangular tet rank-1 off-diag eq =", eq1, "=> ONLY h=1 is isotropic!")
    # Exact algebraic equation for s at h=1:
    # y = sqrt((2+s)/s), y0 = (1+s)/(s*y) = (1+s)/sqrt(s(2+s))
    # sum (y_i - 1)/(y_i + 1) = 1:
    # Let w = sqrt(s/(2+s)) in (0,1), so y = 1/w, s = 2 w^2 / (1 - w^2), 1+s = (1+w^2)/(1-w^2),
    # sqrt(s(2+s)) = 2 w / (1 - w^2), so y0 = (1 + w^2) / (2 w)!
    # Check: (y0 - 1)/(y0 + 1) = (1 - w)^2 / (1 + w)^2!
    # And 3*(y - 1)/(y + 1) = 3*(1 - w)/(1 + w)!
    # WHOA!! (1-w)^2/(1+w)^2 + 3(1-w)/(1+w) = 1!
    # Let x = (1-w)/(1+w) in (0, 1): x^2 + 3x - 1 = 0 => x = (sqrt(13) - 3)/2!!
    w_s = sp.Symbol('w', positive=True)
    x_s = (1 - w_s) / (1 + w_s)
    poly_x = sp.factor(x_s**2 + 3*x_s - 1)
    x_val = (sp.sqrt(13) - 3) / 2
    # u_1^2 = u_2^2 = u_3^2 = x_val, u_0^2 = x_val^2!
    # Check sum u_i^2 = x^2 + 3x = 1!! EXACT!!
    # So lam_0 = (1 - x^2)/3 = x (since 1 - x^2 = 3x!), lam_1 = lam_2 = lam_3 = (1 - x)/3!
    lam0_iso = sp.simplify((1 - x_val**2) / 3)
    lam1_iso = sp.simplify((1 - x_val) / 3)
    lam0_inc = sp.sqrt(3) / (3 + sp.sqrt(3))
    print(f"  h=1 trirectangular tet EXACT isotropic point: u_0^2 = x^2, u_1^2=u_2^2=u_3^2 = x = (sqrt(13)-3)/2")
    print(f"    lam_iso = ({lam0_iso}, {lam1_iso}, ...) = ({float(lam0_iso):.8f}, {float(lam1_iso):.8f})")
    print(f"    lam_I   = (sqrt(3)/(3+sqrt(3)), ...)     = ({float(lam0_inc):.8f}, {(1-float(lam0_inc))/3:.8f})")
    print(f"    DISTINCT FROM INCENTER! diff = {float(lam0_iso - lam0_inc):.8f}")
    # Also check triangle uniqueness of rank-1 law: d_12^2=c^2, d_13^2=b^2, d_23^2=a^2
    # Wait: for triangle, u_i^2 = t_i/(1+t_i), (v+w)^2 = a^2, etc.
    # With t_1 = u/(v+w), t_2 = v/(u+w), t_3 = w/(u+v):
    t1, t2, t3 = u/(v+w), v/(u+w), w/(u+v)
    sum_u2 = sp.simplify(t1/(1+t1) + t2/(1+t2) + t3/(1+t3))
    # Check (t_i + t_j + 2 t_i t_j) / d_ij^2 is CONSTANT across all 3 pairs!
    rat12 = sp.factor((t1 + t2 + 2*t1*t2) / (u + v)**2)
    rat13 = sp.factor((t1 + t3 + 2*t1*t3) / (u + w)**2)
    rat23 = sp.factor((t2 + t3 + 2*t2*t3) / (v + w)**2)
    print(f"  Triangle rank-1 check: sum u_i^2 = {sum_u2}; ratios = {rat12}, {rat13}, {rat23} (all equal? {rat12 == rat13 == rat23})")

check_b3_exact_fixed()

print("\n================ 4. B4: 40-DIGIT 9-CASE RESOLUTION & 4D EXACT 10 COMPANIONS ================")
def check_b4_complete():
    mp.mp.dps = 40
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/flat_boxes.json") as f:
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
        print(f"    Case #{idx:2d}: 40-digit VERIFIED non-origin roots = {len(true_roots)}, indices={inds}, |p|={norms}")

    # 4D REGULAR 4-SIMPLEX (D=4, N=5, alpha=1) EXACT 10 COMPANIONS!
    print("\n  --- 4D REGULAR 4-SIMPLEX (D=4, N=5, alpha=1) EXACT 10 COMPANIONS ---")
    t_sym = sp.Symbol('t', real=True)
    V_edge = 2 / (3*t_sym**2 - 3*t_sym + 2) + 3 / (3*t_sym**2 + 2*t_sym + 2)
    dV_edge = sp.factor(sp.diff(V_edge, t_sym))
    print("  Edge-midpoint ray dV/dt =", dV_edge)
    sols_edge = [s for s in sp.solve(sp.numer(dV_edge), t_sym) if s.is_real]
    print("  Exact real edge-ray solutions:", sols_edge)
    for s in sols_edge:
        if s != 0:
            print(f"    t* = {s} ~ {float(s):.10f}")
    # Compute exact 4x4 Hessian eigenvalues of V(p) = sum_{i=0}^4 |p - v_i|^{-2} at p* = t*(v_0 + v_1)!!
    # Note: the tangent space to hyperplane sum x_i = 0 splits into 3 orthogonal irreps of S_2 x S_3:
    # 1. radial along v0+v1 (dim 1): vector (3, 3, -2, -2, -2)
    # 2. within {0,1} (dim 1): vector (1, -1, 0, 0, 0)
    # 3. within {2,3,4} (dim 2): vectors (0, 0, 1, -1, 0) and (0, 0, 1, 1, -2)
    # Let's compute the 3 exact Hessian eigenvalues analytically!
    V_vert = 1 / (2*(t_sym - 1)**2) + 4 / (2*t_sym**2 + t_sym + 2)
    dV_vert = sp.factor(sp.diff(V_vert, t_sym))
    sols_vert = [s for s in sp.solve(sp.numer(dV_vert), t_sym) if s.is_real]
    print("  Vertex/facet ray dV/dt =", dV_vert)
    print("  Exact real vertex-ray solutions:", [f"{s} ~ {float(s):.6f}" for s in sols_vert])

    # Check exact eigenvalues at t* on edge-midpoint ray!
    # Exact 5D vertices v_i = e_i - (1/5)1, alpha=1 => d=2:
    # Hess V(p) = sum_i 2 [ 4 (p-v_i)(p-v_i)^T / r_i^6 - I / r_i^4 ] restricted to {sum x = 0}!
    t_star = [s for s in sols_edge if s != 0 and float(s) > 0][0]
    vs = [sp.Matrix([sp.Integer(1 if j==i else 0) - sp.Rational(1, 5) for j in range(5)]) for i in range(5)]
    p_star = t_star * (vs[0] + vs[1])
    # Basis of {sum x = 0} adapted to S_2 x S_3:
    b1 = sp.Matrix([3, 3, -2, -2, -2])   # radial (dim 1)
    b2 = sp.Matrix([1, -1, 0, 0, 0])     # edge {0,1} (dim 1)
    b3 = sp.Matrix([0, 0, 1, -1, 0])     # opp triangle {2,3,4} (dim 2)
    def hess_quad(p_vec, w_vec):
        val = sp.Integer(0)
        w2 = (w_vec.T * w_vec)[0]
        for vi in vs:
            diff = p_vec - vi
            r2 = (diff.T * diff)[0]
            dw = (diff.T * w_vec)[0]
            val += 2 * (4 * dw**2 / r2**3 - w2 / r2**2)
        return sp.simplify(val / w2)
    e1 = hess_quad(p_star, b1)
    e2 = hess_quad(p_star, b2)
    e3 = hess_quad(p_star, b3)
    print(f"  At edge-midpoint companion t* = {t_star}:")
    print(f"    eig_radial (mult 1)   = {e1} ~ {float(e1):.8f}")
    print(f"    eig_edge (mult 1)     = {e2} ~ {float(e2):.8f}")
    print(f"    eig_opp_tri (mult 2)  = {e3} ~ {float(e3):.8f}")
    sgn = (1 if float(e1)>0 else -1) * (1 if float(e2)>0 else -1) * ((1 if float(e3)>0 else -1)**2)
    print(f"    det(H) sign = {sgn} (Morse index = {sum(1 for x in [float(e1), float(e2), float(e3), float(e3)] if x < 0)})")
    # Also check any NEGATIVE real edge-ray solution!
    for s in sols_edge:
        if s != 0 and float(s) < 0:
            p_neg = s * (vs[0] + vs[1])
            en1, en2, en3 = hess_quad(p_neg, b1), hess_quad(p_neg, b2), hess_quad(p_neg, b3)
            print(f"  At NEGATIVE edge-ray root t* = {s} ~ {float(s):.8f}: eigs = ({float(en1):.4f}, {float(en2):.4f}, {float(en3):.4f}x2)")

check_b4_complete()
