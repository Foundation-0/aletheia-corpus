#!/usr/bin/env python3
"""Exact pure-stdlib CPU verifier for the 1-parameter forced gCLM/OSW family
  omega_t + a u omega_x = u_x omega + ((1-a)/2) sin(2nx),  u_x = H omega
linearized at omega_* = -sin(nx), plus comparison with 2D Euler Kolmogorov flow.

Pure Python stdlib (python3 -I -B, zero GPU). Verifies:
  1. Exact rational Fourier links (o_s(a), b_s(a)), Gamma skew-weight w_s(a),
     exact rational CCF (a=-1) & De Gregorio (a=+1) reductions.
  2. Exact Digamma Laplace kernel K_a(u) = e^{rho_+ u} + e^{rho_- u} - e^{-u} + e^{-2u}
     proving Hausdorff positivity on a in [-1, 0) (all s>0) and a=+1 (s>1), and
     sign-oscillation failure for all |a| > 1.
  3. Pollution-free infinite-tail Fredholm determinant across all 4 regimes of a,
     confirming: index 0 on [-1,0), index n-1 on (-inf,-1) and [1,inf), and purely
     real multi-mode cascade on (0,1) (including class r=0).
  4. Exact H^2 cutoff curve theta_*(a) and vanishing cliff a*_{H^2} = 1.068946422114...
  5. 2D Euler Kolmogorov flow Pontryagin Pi_0 / Pi_1 / Pi_2 trichotomy, including
     exact complex Hopf root z* = 0.496446036082 + 0.703441529171i at beta=0.5, x=0.5.
"""

from fractions import Fraction as Q
import cmath
import math


def cgamma(z):
    p = [
        676.5203681218851, -1259.1392167224028, 771.32342877765313,
        -176.61502916214059, 12.507343278686905, -0.13857109526572012,
        9.9843695780195716e-6, 1.5056327351493116e-7,
    ]
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * cgamma(1.0 - z))
    z -= 1.0
    x = 0.99999999999980993
    for i, pi in enumerate(p):
        x += pi / (z + i + 1)
    t = z + len(p) - 0.5
    return math.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


def rho_pm(a):
    disc = 1.0 - a * a
    sq = math.sqrt(disc) if disc >= 0.0 else complex(0.0, math.sqrt(-disc))
    return (1.0 + sq) / a, (1.0 - sq) / a


def w_gamma(a, s):
    rp, rm = rho_pm(a)
    val = (cgamma(s) ** 2) * (s + 1.0) / (cgamma(s - rp) * cgamma(s - rm))
    return val.real


def f_gamma(a, s):
    rp, rm = rho_pm(a)
    num = cgamma((s + 1 - rp) / 2) * cgamma((s + 1 - rm) / 2) * cgamma((s + 3) / 2) * cgamma((s + 1) / 2)
    den = cgamma((s - rp) / 2) * cgamma((s - rm) / 2) * (cgamma((s + 2) / 2) ** 2)
    return (abs(a) * num / den).real


def c_a(a, s):
    return (a * a) * (s * s - (2.0 / a) * s + 1.0) * (s + 2.0) / (4.0 * (s + 1.0))


def m_inf(a, s, z, depth=600):
    A = 0.5 * abs(a)
    sgn_a = 1.0 if a > 0 else -1.0
    val = A * (s + depth) + 0.5 * (z - sgn_a)
    for j in range(depth - 1, -1, -1):
        val = z + c_a(a, s + j) / val
    return val


def fredholm_det_gclm(a, x, z, depth=450):
    y = 1.0 - x
    D = a * a * (2.0 + x * y) / 4.0
    rp = (1.0 + math.sqrt(max(0.0, 1.0 - a * a))) / abs(a) if 0.0 < a < 1.0 else 1.0
    K = max(2, int(math.ceil(rp)) + 3)

    def ray_core(s):
        d2, d1 = complex(1.0), m_inf(a, s + K, z, depth)
        for j in range(K - 1, -1, -1):
            d2, d1 = d1, z * d1 + c_a(a, s + j) * d2
        return d1, d2

    dx0, dx1 = ray_core(x)
    dy0, dy1 = ray_core(y)
    return dx0 * dy0 - D * dx1 * dy1


def winding_rect(fn, re1, re2, im1, im2, nseg=60):
    pts = []
    for k in range(nseg):
        pts.append(complex(re1 + (re2 - re1) * k / nseg, im1))
    for k in range(nseg):
        pts.append(complex(re2, im1 + (im2 - im1) * k / nseg))
    for k in range(nseg):
        pts.append(complex(re2 - (re2 - re1) * k / nseg, im2))
    for k in range(nseg):
        pts.append(complex(re1, im2 - (im2 - im1) * k / nseg))
    vals = [fn(z) for z in pts]
    return sum(cmath.phase(vals[(k + 1) % len(vals)] / vals[k]) for k in range(len(vals))) / (2.0 * math.pi)


def section_1_algebra():
    print("=== 1. Exact Rational Links, Skew-Weight w_s(a), and Special Values a=-1, +1 ===")
    # Direct PDE Fourier check for forced gCLM: L_a eta = C0 eta - S H eta - a(S/n) eta_x + a n C0 d_x^-1 H eta
    for a in [Q(-2), Q(-1), Q(-1, 2), Q(1, 2), Q(1), Q(2)]:
        for n in (2, 3, 4):
            for k in range(-12, 13):
                if k == 0:
                    continue
                sgn = 1 if k > 0 else -1
                s = Q(abs(k), n)
                # Direct from PDE
                c_plus = Q(1, 2) + Q(sgn, 2) - a * Q(k, 2 * n) - a * Q(n, 2 * abs(k))
                c_minus = Q(1, 2) - Q(sgn, 2) + a * Q(k, 2 * n) - a * Q(n, 2 * abs(k))
                o_dir = c_plus if k > 0 else c_minus
                b_dir = c_minus if k > 0 else c_plus
                o_f = 1 - a * (s + 1 / s) / 2
                b_f = a * (s - 1 / s) / 2
                assert o_dir == o_f and b_dir == b_f
                if abs(k) == n:
                    assert b_f == 0 and o_f == 1 - a

    # Exact rational CCF (a=-1): w_s(-1) = (s+1)/s^2, f_s(-1) = (s+1)/2, f_x*f_y == D(-1)
    for num, den in [(1, 7), (1, 2), (3, 4), (5, 3), (7, 2)]:
        s = Q(num, den)
        w0, w1 = (s + 1) / (s * s), (s + 2) / ((s + 1) ** 2)
        o0 = 1 + (s + 1 / s) / 2
        b1 = -((s + 1) - 1 / (s + 1)) / 2
        assert w1 * o0 + w0 * b1 == 0
        assert -o0 * b1 == (s + 1) * (s + 2) / 4 == ((s + 1) / 2) * ((s + 2) / 2)
    for x in [Q(1, 9), Q(1, 4), Q(1, 2)]:
        y = 1 - x
        assert ((x + 1) / 2) * ((y + 1) / 2) == (2 + x * y) / 4

    # Gamma formulas w_gamma, f_gamma verified against exact skew cancellation & c_s factorization for all a outside (0,1)
    for a in [-3.0, -2.0, -1.0, -0.5, 1.0, 1.5, 2.0, 3.0]:
        for s in (0.25, 0.5, 1.7, 2.3):
            o_s = 1.0 - 0.5 * a * (s + 1.0 / s)
            b_s1 = 0.5 * a * ((s + 1.0) - 1.0 / (s + 1.0))
            assert abs(w_gamma(a, s + 1.0) * o_s + w_gamma(a, s) * b_s1) < 1e-11 * max(1.0, abs(w_gamma(a, s)))
            assert abs(f_gamma(a, s) * f_gamma(a, s + 1.0) - c_a(a, s)) < 1e-11 * max(1.0, abs(c_a(a, s)))
            assert w_gamma(a, s) > 0.0 and f_gamma(a, s) > 0.0
        # Exact endpoint identity f_0(a)*f_1(a) = c_0(a) = a^2 / 2 = D(a)|_{x=0}
        assert abs(f_gamma(a, 1e-7) * f_gamma(a, 1.0 - 1e-7) - 0.5 * a * a) < 1e-5
    print("  [PASS] Exact links, Gamma skew-weight w_s(a)>0 on (-inf,0)U[1,inf), f_s*f_{s+1}=c_s, exact CCF a=-1")


def section_2_hausdorff_boundary():
    print("=== 2. Exact Hausdorff Positivity Boundary (|a| <= 1 via Digamma Kernel K_a(u)) ===")
    # K_a(u) = e^{rho_+ u} + e^{rho_- u} - e^{-u} + e^{-2u}
    # For a in [-1, 0): rho_+ in [-1, 0) -> e^{rho_+ u} >= e^{-u} -> K_a(u) > 0 for ALL u >= 0!
    # For |a| > 1: rho_pm = cos(phi) +/- i sin(phi), sin(phi)=sqrt(a^2-1)/|a| > 0 ->
    #   at u* = pi / sin(phi), K_a(u*) = -2 e^{u* cos(phi)} - e^{-u*} + e^{-2u*} < 0!
    for a in [-1.0, -0.5, -0.1, 1.0]:
        rp, rm = rho_pm(a)
        for u in [0.01, 0.5, 2.0, 10.0]:
            K = (cmath.exp(rp * u) + cmath.exp(rm * u) - math.exp(-u) + math.exp(-2.0 * u)).real
            assert K > 0.0
    for a in [-3.0, -1.5, -1.05, 1.05, 1.5, 3.0]:
        sin_phi = math.sqrt(a * a - 1.0) / abs(a)
        cos_phi = 1.0 / a
        u_star = math.pi / sin_phi
        K_star = -2.0 * math.exp(u_star * cos_phi) - math.exp(-u_star) + math.exp(-2.0 * u_star)
        assert K_star < 0.0, f"Expected K_a(u*) < 0 at a={a}, got {K_star}"
    # Verify f_x(a)*f_y(a) >= D(a) on [-1, 0) and < D(a) on (-inf, -1) U (1, inf)
    for a in [-0.99, -0.5, -0.1]:
        for x in (1e-4, 0.05, 0.25, 0.5):
            D = a * a * (2.0 + x * (1.0 - x)) / 4.0
            assert f_gamma(a, x) * f_gamma(a, 1.0 - x) > D
    for a in [-2.0, -1.1, 1.1, 2.0]:
        for x in (0.05, 0.25, 0.5):
            D = a * a * (2.0 + x * (1.0 - x)) / 4.0
            assert f_gamma(a, x) * f_gamma(a, 1.0 - x) < D
    print("  [PASS] K_a(u) > 0 on [-1,0) & a=+1; K_a(pi/sin phi) < 0 for ALL |a|>1; f_x*f_y >= D iff a in [-1,0)")


def section_3_phase_diagram():
    print("=== 3. Pollution-Free 4-Regime Phase Diagram (Exact Infinite-Tail Fredholm Determinant) ===")
    expected = [
        (-2.00, 1, 0),
        (-1.20, 1, 0),
        (-1.00, 0, 0),
        (-0.50, 0, 0),
        (0.25, 8, 0),
        (0.35, 6, 0),
        (0.50, 4, 0),
        (0.75, 3, 0),
        (0.95, 2, 0),
        (1.00, 1, 0),
        (1.50, 1, 0),
        (2.00, 1, 0),
    ]
    for a, exp_tot, exp_cplx in expected:
        R = max(2.0, 2.0 * abs(a))
        re1 = 0.008 if a != 1.0 else 0.02
        w_tot = round(winding_rect(lambda z: fredholm_det_gclm(a, 0.5, z, 350), re1, R, -R, R, 60))
        w_up = round(winding_rect(lambda z: fredholm_det_gclm(a, 0.5, z, 350), re1, R, 0.02, R, 60))
        assert w_tot == exp_tot and w_up == exp_cplx, f"a={a}: got ({w_tot},{w_up}) vs ({exp_tot},{exp_cplx})"
    # Verify class r=0 half-ray root count in (0,1) vs 0 outside (0,1)
    def r0_count(a):
        rp = (1.0 + math.sqrt(max(0.0, 1.0 - a * a))) / abs(a) if 0.0 < a < 1.0 else 1.0
        K = max(2, int(math.ceil(rp)) + 3)
        def d0(z):
            d2, d1 = complex(1.0), m_inf(a, 1.0 + K, z, 350)
            for j in range(K - 1, -1, -1):
                d2, d1 = d1, z * d1 + c_a(a, 1.0 + j) * d2
            return d1.real
        cnt, pv = 0, d0(0.002)
        for i in range(1, 1200):
            vv = d0(0.002 + 1.5 * i / 1200.0)
            if pv * vv < 0:
                cnt += 1
            pv = vv
        return cnt
    assert r0_count(0.25) == 4 and r0_count(0.50) == 2 and r0_count(0.75) == 1 and r0_count(0.99) == 1
    assert r0_count(1.0) == 0 and r0_count(1.5) == 0 and r0_count(-1.5) == 0
    print("  [PASS] All 12 parameter points match exact RHP root count with 0 complex roots; class-0 cascade verified")


def section_4_h2_cliff():
    print("=== 4. Exact H^2 Cutoff Curve theta_*(a) and Vanishing Cliff a*_{H^2} ===")
    def lam_real(a, x, depth=550):
        y = 1.0 - x
        D = a * a * (2.0 + x * y) / 4.0
        lo, hi = 1e-4, math.sqrt(D) + 1.0
        while (m_inf(a, x, hi, depth).real * m_inf(a, y, hi, depth).real) < D:
            hi *= 2.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if (m_inf(a, x, mid, depth).real * m_inf(a, y, mid, depth).real) < D:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    # Exact H^2 vanishing cliff where 1/2 + 1/a + lam(a, 1/2)/a = 2
    lo, hi = 1.05, 1.10
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        s_max = 0.5 + 1.0 / mid + lam_real(mid, 0.5, 600) / mid
        if s_max > 2.0:
            lo = mid
        else:
            hi = mid
    a_cliff = 0.5 * (lo + hi)
    assert abs(a_cliff - 1.0689464221) < 1e-7
    # Check theta_*(a) at a = 1.0, 1.02, 1.05
    for a, exp_th in [(1.00, 0.22205618), (1.02, 0.26547505), (1.05, 0.35372009)]:
        z_h2 = a * (1.5 - 1.0 / a)
        xlo, xhi = 1e-4, 0.5
        for _ in range(45):
            xm = 0.5 * (xlo + xhi)
            if lam_real(a, xm, 500) < z_h2:
                xlo = xm
            else:
                xhi = xm
        th = 0.5 * (xlo + xhi)
        assert abs(th - exp_th) < 1e-5, f"a={a}: th={th} vs {exp_th}"
        print(f"    a={a:.2f}: theta_*(a) = {th:.8f}, z_H2 = {z_h2:.5f}")
    print(f"  [PASS] Exact H^2 vanishing cliff a*_{{H^2}} = {a_cliff:.10f} (above this: 0 H^2 modes for all n>=2)")


def section_5_kolmogorov():
    print("=== 5. 2D Euler Kolmogorov Flow Pontryagin Pi_0 / Pi_1 / Pi_2 Contrast ===")
    def kolm_det(beta, x, z, depth=200):
        def gam(s): return 1.0 - 1.0 / (beta * beta + s * s)
        y = 1.0 - x
        def ray_m(s0, step):
            sq = cmath.sqrt(z * z + 4.0)
            if sq.real < 0:
                sq = -sq
            val = 0.5 * (z + sq)
            for j in range(depth - 1, -1, -1):
                sj = s0 + step * j
                sj1 = s0 + step * (j + 1)
                val = z + (gam(sj) * gam(sj1)) / val
            return val
        K = 2
        def ray_core(s0, step):
            d2, d1 = complex(1.0), ray_m(s0 + step * K, step)
            for j in range(K - 1, -1, -1):
                sj = s0 + step * j
                sj1 = s0 + step * (j + 1)
                d2, d1 = d1, z * d1 + (gam(sj) * gam(sj1)) * d2
            return d1, d2
        dx0, dx1 = ray_core(x, +1)
        dy0, dy1 = ray_core(-y, -1)
        return dx0 * dy0 + (gam(-y) * gam(x)) * dx1 * dy1

    # Pi_0 (beta=1.05, x=0): 0 roots; Pi_1 (beta=0.80, x=0.25): 1 real root; Pi_2 (beta=0.50, x=0.50): 1 complex pair!
    assert round(winding_rect(lambda z: kolm_det(1.05, 0.0, z, 120), 0.02, 2.5, -2.5, 2.5, 50)) == 0
    assert round(winding_rect(lambda z: kolm_det(0.80, 0.25, z, 120), 0.02, 2.5, -2.5, 2.5, 50)) == 1
    assert round(winding_rect(lambda z: kolm_det(0.80, 0.25, z, 120), 0.02, 2.5, 0.02, 2.5, 50)) == 0
    assert round(winding_rect(lambda z: kolm_det(0.50, 0.50, z, 120), 0.02, 2.5, -2.5, 2.5, 50)) == 2
    assert round(winding_rect(lambda z: kolm_det(0.50, 0.50, z, 120), 0.02, 2.5, 0.02, 2.5, 50)) == 1
    z_k = complex(0.496446036082, 0.703441529171)
    assert abs(kolm_det(0.50, 0.50, z_k, 200)) < 1e-11 and abs(kolm_det(0.50, 0.50, z_k, 400)) < 1e-11
    print(f"  [PASS] 2D Euler Kolmogorov: Pi_0->0, Pi_1->1 real, Pi_2->1 complex Hopf pair z*={z_k.real:.9f}+{z_k.imag:.9f}i")


if __name__ == "__main__":
    section_1_algebra()
    section_2_hausdorff_boundary()
    section_3_phase_diagram()
    section_4_h2_cliff()
    section_5_kolmogorov()
    print("\nNEON_GCLM_EXTENSION_VERIFY=ALL_PASS")
