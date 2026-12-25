"""G3-A, B and C. Interval checks on the parameter boxes, kernel
estimates, sector errors and integral bounds. See PROOF.md, G3_A.md,
G3-BC.md, G3-SECTORS.md and G3-ANNULUS.md for the analytic arguments.
The short decimal summaries are rounded for display.
"""
import time
import mpmath as mp
from mpmath import iv

if __package__:
    from . import g3_annulus, g3_poles
else:
    import g3_annulus, g3_poles


def _check(cond, msg=""):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}" if msg else "VERIFICATION FAILED")


t0 = time.time()
iv.dps = 50
mp.mp.dps = 50
PI = iv.pi

def iv_min(x, y): return iv.mpf(min(x.a, y.a))
def iv_max_hi(x, y): return iv.mpf(max(x.b, y.b))
def iv_min_hi(x, y): return iv.mpf(min(x.b, y.b))
def iv_abs_hi(x): return iv.mpf(max(abs(x.a), abs(x.b)))
def iv_sym(e): return iv.mpf([-e.b, e.b])

# Rigorous 50-digit iv enclosure of zeta(3) via partial sum M=2000 + monotone integral sandwich:
M_z3 = 2000
z3_part = sum(iv.mpf(1) / (iv.mpf(m) ** 3) for m in range(1, M_z3 + 1))
zeta3 = z3_part + iv.mpf([(iv.mpf(1) / (2 * (iv.mpf(M_z3 + 1) ** 2))).a, (iv.mpf(1) / (2 * (iv.mpf(M_z3) ** 2))).b])
z3_ratio = zeta3 / ((PI ** 2) / 6)

CT_MIN    = iv.mpf(10)
R0K_MAX   = iv.mpf('0.45')
CTAU2_MIN = iv.mpf(40)
CK2_MAX   = iv.mpf(42)
R3CK2_MAX = iv.mpf(60)

print("==========================================================================")
print("PIECE G3 (CASES A1, A2, B, C): ZERO-HARDCODED 50-DIGIT mpmath.iv PROOF")
print("==========================================================================")

# ------------------------------------------------------------------------------
# SUB-LEMMA G3.1: EXACT FINITE-n GEOMETRY ON [-L_n, L_n] + PIGEONHOLE-ANNULUS
# ------------------------------------------------------------------------------
def make_geom(kap_ub):
    y = kap_ub / (2 * PI)
    al_b = iv.mpf((y / (1 - (y ** 2) / 5)).b)
    _check((iv.sin(al_b) - y).a > 0)
    th_m = al_b / 2
    S_b = iv.sin(al_b) / al_b
    n_m = 2 * (PI ** 2) * (S_b ** 2) * 23 / kap_ub
    RzRy = iv.exp(-PI * iv.cos(al_b / 2) / iv.sin(al_b / 2))
    c_sh = iv.mpf(1) / (24 * (1 - (th_m ** 2) / 24))
    c_cos = iv.mpf(1) / (2 * (1 - (al_b ** 2) / 2))
    C_D0 = (c_cos - (iv.mpf(1) / 6) * (1 - (al_b ** 2) / 20) + c_cos + c_cos / 4 + c_sh + c_sh * c_cos * (al_b ** 2)) / (16 * (PI ** 2) * (S_b ** 4))
    gam_m = (kap_ub ** 2) / (2 * (PI ** 2) * (S_b ** 2) * (iv.cos(al_b) ** 3))
    xcot = (th_m / 2) * iv.cos(th_m / 2) / iv.sin(th_m / 2)
    te_lo = xcot
    te_hi = 1 / (iv.cos(al_b) ** 2)
    _check((1 - te_lo).b <= (te_hi - 1).a)
    T_c5 = iv.mpf('0.05'); ut_c5 = iv.mpf('0.080')
    _check((iv.sin(ut_c5) - iv.sqrt(T_c5 / 8)).a > 0)
    sinc_c5_sq = (iv.sin(ut_c5) / ut_c5) ** 2
    # Exact MVT lower bound (sin^2 b - sin^2 a)/(b^2 - a^2) >= sinc(2*b) (#96 fix #2!):
    sinc_2c5 = iv.sin(2 * ut_c5) / (2 * ut_c5)
    c_re5 = te_lo * sinc_2c5 / (1 + T_c5)
    T_in = gam_m * iv.mpf('0.31'); ut_in = iv.mpf('0.55') * th_m
    _check(T_in.b < T_c5.a)
    sinc_in_sq = (iv.sin(ut_in) / ut_in) ** 2
    sinc_2in = iv.sin(2 * ut_in) / (2 * ut_in)
    c_rein = te_lo * sinc_2in / (1 + T_in)
    r_re0 = te_lo * (iv.sin(2 * iv.mpf('0.52') * th_m) / (2 * iv.mpf('0.52') * th_m)) / (1 + gam_m * iv.mpf('0.28'))
    S_half = iv.sin(iv.mpf('0.5') * th_m) / (iv.mpf('0.5') * th_m)
    K_D2 = 12 / ((S_half ** 3) * (iv.cos(al_b) ** 3) * (1 - (al_b ** 2) / 3))
    C_D2 = K_D2 * C_D0
    thc_hi = kap_ub / (4 * PI * (S_b ** 2))
    thc_1ms = kap_ub / (2 * PI * S_half * iv.cos(al_b))
    y_br = PI * iv.cos(al_b) / kap_ub
    # Strip |Im u| <= Y_big = 0.50*r_0: q_str = 1 - 0.50/(y_br/r_0), tau_str = te_hi * 2^{0.50/(y_br/r_0)} / q_str^2
    # Concavity of log(1+T) on [T_in, 0.50] + MVT sinc(2*ut_50) (#96 fix #2!):
    r_br = iv.mpf('0.50') / y_br  # upper bound on 0.50*r_0 / y_branch (since y_br <= y_branch/r_0!)
    q_str = 1 - r_br
    te_str = te_hi * (iv.mpf(2) ** r_br) / (q_str ** 2)
    ut_50 = iv.mpf('0.255')
    _check((iv.sin(ut_50) - iv.mpf('0.501') / iv.sqrt(iv.mpf(4))).a > 0)  # sin(x*thc) <= (1-s_j)/sqrt(8*s_j) <= 0.501/2
    c_re50 = te_lo * ((iv.log(iv.mpf('1.5')) - iv.log(1 + T_in)) / (iv.mpf('0.5') - T_in)) * (iv.sin(2 * ut_50) / (2 * ut_50))
    return dict(al=al_b, th_m=th_m, S=S_b, S_half=S_half, n_min=n_m, RzRy=RzRy, C_D0=C_D0, K_D2=K_D2, C_D2=C_D2,
                gam=gam_m, te_lo=te_lo, te_hi=te_hi, te_str=te_str, T_c5=T_c5, sinc_c5_sq=sinc_c5_sq, sinc_2c5=sinc_2c5,
                c_re5=c_re5, c_re50=c_re50, T_in=T_in, sinc_in_sq=sinc_in_sq, c_rein=c_rein, r_re0=r_re0,
                thc_hi=thc_hi, thc_1ms=thc_1ms, y_br=y_br)

G0 = make_geom(R0K_MAX)
Del0_all = G0['C_D0'] * CK2_MAX
ct_tau_min_D3 = iv.sqrt(CT_MIN * CTAU2_MIN)  # >= 20 * |D|^3
r02k_max_D = iv.sqrt(R3CK2_MAX / CT_MIN)     # <= sqrt(6) / |D|

# ------------------------------------------------------------------------------
# The same relative bound applies to every G3 radius. See G3-ANNULUS.md.
N_G3 = iv.mpf(int(G0['n_min'].a))
_check(N_G3.a >= 1000)
E_cubic_G3_sub = g3_annulus.integral_loss()

# Sub-Lemma G3.3 universal shifted-line Poisson ingredients (ALL r_0 >= 1, ALL sectors nu, Y_big = 0.50*r_0):
NB_exp = (PI ** 2) * G0['c_rein'] * CT_MIN / r02k_max_D
NB_err = 2 * iv.exp(-NB_exp) / (1 - iv.exp(-3 * NB_exp))
Y_big_err = 100 * iv.exp(-9 * PI) / (1 - iv.exp(-9 * PI))
_check(NB_exp.a > 39 and NB_err.b < mp.mpf('1e-16') and Y_big_err.b < mp.mpf('1e-10') and G0['y_br'].a > mp.mpf('6.9'))
# Certify T(x) < 0.50 for EVERY pole in |Im u| <= Y_big = 0.50*r_0:
#   (pi*D_hi*r_0 + 0.25*te_str*tau*r_0^2) / (r_0*n) <= pi*1.15/1007 + (0.25*te_str/pi)*(al/2)*sqrt(6) < 0.05 < 0.5*log(1.5/(1+T_in))!
strip_T50_lhs = PI * (1 + Del0_all) / N_G3 + (iv.mpf('0.25') * G0['te_str'] / PI) * G0['th_m'] * r02k_max_D
strip_T50_rhs = iv.mpf('0.5') * iv.log(iv.mpf('1.5') / (1 + G0['T_in']))
_check(strip_T50_lhs.b < strip_T50_rhs.a)

# ------------------------------------------------------------------------------
# ZERO-HARDCODED CERTIFIED HIGHER-POLE RESIDUE SUM (BOTH y > 0 AND y < 0 BRANCHES, ALL k >= 2!)
# ------------------------------------------------------------------------------
def solve_out_neg_E(G, J, lo, hi, delta, q, prod, ct, angle):
    return g3_poles.Outer(G, J, lo, hi, delta, q, prod, ct).lower(angle)


def cert_E_higher(G, J, lo, hi, delta, q, prod, ct):
    return g3_poles.higher(G, J, lo, hi, delta, q, prod, ct)


def CW3_free_bound(G, D_min, c_min, Del0_u, T_loc):
    # Exact 1/(1-s_j) factor (#106 fix #1!): 2*pi*th_c/(kap*(1-s_j)) <= (c/j)/(S*cos(al)) < 1/(S*cos(al))!
    a_p = (D_min + Del0_u) / (G['S'] * iv.cos(G['al']) * c_min)
    b_p = iv.sqrt((1 + D_min / c_min) * (2 + D_min / c_min)) / (G['S'] * iv.cos(G['al']))
    P_th = iv.sqrt(a_p ** 2 + (b_p ** 2) * T_loc)
    t1 = 15 * ((2 * G['te_hi']) ** 3)
    t2 = 40 * ((2 * G['te_hi']) ** 2) * P_th
    t3 = 48 * G['te_hi'] * (P_th ** 2)
    return (t1 + t2 + t3) / 120

def far_T5_helpers(G, D_min, c_min, Del0_u):
    """Exact 50-digit iv bounds on T(u) > 0.05 far tail (|u| <= L_n = n/(2c) <= n/2, #106 fix #5a!)."""
    n_lo = iv.mpf(max(N_G3.a, G['n_min'].a))
    _check((2 / iv.log(iv.mpf('1.05') / (1 + G['T_in']))).b < n_lo.a)
    far_r5 = n_lo * (((1 + G['T_in']) / iv.mpf('1.05')) ** (n_lo / 2))
    _check(far_r5.b < mp.mpf('1e-6'))
    Q_T5 = G['thc_1ms'] / (iv.sqrt(iv.mpf('0.05')) * (1 - D_min / c_min) * iv.cos(G['th_m'] / 2))
    C_W3_T5 = (15 * ((2 * G['te_hi']) ** 3) * (Q_T5 ** 2)
               + 40 * ((2 * G['te_hi']) ** 2) * Q_T5 * G['thc_1ms']
               + 24 * (2 * G['te_hi']) * (G['thc_1ms'] ** 2))
    K_th1 = 1 / (2 * PI * c_min * G['S_half'] * iv.cos(G['al']))
    d_lo = 1 - Del0_u / D_min
    P_lo = 2 * PI * d_lo * D_min
    A_W3_T5 = (15 * ((2 * G['te_hi']) ** 3) * Q_T5 / (P_lo ** 2)
               + 40 * ((2 * G['te_hi']) ** 2) * K_th1 * Q_T5 / P_lo
               + 24 * (2 * G['te_hi']) * (K_th1 ** 2) * Q_T5)
    return far_r5, Q_T5, C_W3_T5, A_W3_T5

CW3_2_in  = CW3_free_bound(G0, iv.mpf(2), iv.mpf(40), Del0_all, G0['T_in'])
CW3_2_out = CW3_free_bound(G0, iv.mpf(2), iv.mpf(40), Del0_all, G0['T_c5'])
CW3_B_in  = CW3_free_bound(G0, iv.mpf(1), iv.mpf(88), Del0_all, G0['T_in'])
CW3_B_out = CW3_free_bound(G0, iv.mpf(1), iv.mpf(88), Del0_all, G0['T_c5'])

print(f"[G3.1] n >= {int(N_G3.a)}, relative loss on the annulus <= {E_cubic_G3_sub.b}")
print(f"[G3.3] NB_exp >= {float(NB_exp.a):.2f}*|D|^3 (err<={float(NB_err.b):.2e}), Y_big err<={float(Y_big_err.b):.2e}")

# ------------------------------------------------------------------------------
# HELPER: EXACT FINITE-n RELATIVE PERTURBATION OF B_1 AND B_2 AT +-u_0
# ------------------------------------------------------------------------------
def cert_B1_B2_pert(G, D_min, c_min, u0_lo, u0_hi, Del0_u, r0ck2_u, s_min=None):
    if s_min is None: s_min = iv.mpf(0)
    scale_s = iv.sqrt(s_min ** 2 + 1)
    c_over_D = c_min / D_min
    b_ub = (1 + Del0_u / D_min) / (2 * c_over_D)
    d_re = (G['te_hi'] - 1) + G['te_hi'] * b_ub + G['te_hi'] * (1 + b_ub) * ((2 * u0_hi * G['thc_hi']) ** 2) / 6
    d_im = iv_max_hi((Del0_u / D_min) / scale_s, G['te_hi'] * (1 + b_ub) * u0_hi * G['thc_hi'])
    ep_P = iv.sqrt(d_re ** 2 + d_im ** 2)
    inv2 = 1 / ((1 - ep_P) ** 2)
    rel_W1 = ((G['te_hi'] - 1) + 2 * u0_hi * G['thc_hi']) * inv2 + (inv2 - 1)
    d_im_z = iv_max_hi(Del0_u / D_min, (G['C_D2'] * r0ck2_u * (u0_hi ** 2)) / D_min) / scale_s
    ep_dz = iv.sqrt(((G['te_hi'] - G['r_re0']) ** 2) + (d_im_z ** 2))
    rel_B1 = (1 + rel_W1) / (1 - ep_dz) - 1
    a_p0 = (1 + Del0_u / D_min) / (G['S'] * iv.cos(G['al']) * c_over_D)
    Pth_2t = iv.sqrt(a_p0 ** 2 + (u0_hi * G['thc_1ms']) ** 2) * (1 + ep_P)
    mult_W2 = ((G['te_hi'] ** 2) + (iv.mpf(4) / 3) * G['te_hi'] * Pth_2t) / ((1 - ep_P) ** 4)
    mult_B2 = mult_W2 / (1 - ep_dz)
    return rel_B1, mult_B2

# ------------------------------------------------------------------------------
# HELPER: CERTIFIED SUB-LEMMA G3.4 MASTER INTEGRAL POSITIVITY (ALL X >= X_min)
# ------------------------------------------------------------------------------
def certify_positivity_all_X(X_min, c_lo, c_hi, eps_im2, K3_im, g1_mis, c_drop_pi, drop_floor,
                             th_core_max, th_hit_min, E_pk, V_bump, E_higher_case, label,
                             sqrt_drop=None, ep_per_rad=None, z_core_coeff=None, E_pk_at_ratio=None):
    X_big = iv.mpf('25.0')
    Z_c = iv.mpf('1.55')
    Z_core_big = th_core_max * iv.sqrt(X_big)
    if z_core_coeff is not None:
        # Exact certified peak half-width pi*u_0*sqrt(X) >= z_core_coeff * X^{1/4} for ALL X >= X_min!
        Z_core_big = iv_min(Z_core_big, z_core_coeff * (X_big ** iv.mpf('0.25')))
    _check((Z_c.b <= Z_core_big.a), (f"Z_c={Z_c} > Z_core_big={Z_core_big}"))
    E_rest = E_higher_case + NB_err + Y_big_err
    def E_pk_at(t_hi_iv, X_lo_iv, th_use_iv=None):
        if E_pk_at_ratio is not None and th_use_iv is not None:
            return E_pk_at_ratio(t_hi_iv / th_use_iv)
        if ep_per_rad is None:
            return E_pk
        # All 4 m = 1 boundary poles (2 inner y>0 + 2 outer y<0), taking worst of del>=0 vs del<0!
        a_in_near, a_in_far, a_out, e_out_cap, th_hit_neg = ep_per_rad
        sc = X_lo_iv / X_min
        # Case del >= 0: inner poles at (th_hit_min - t, th_hit_min) [<= th_hit_min => a_in_near!], outer poles at (pi - t, pi):
        e1p = a_in_near * (th_hit_min - t_hi_iv) * sc
        e2p = a_in_near * th_hit_min * sc
        e3p = iv_min(a_out * (PI - t_hi_iv) * sc, e_out_cap)
        e4p = iv_min(a_out * PI * sc, e_out_cap)
        E_pos = -iv.log(1 - iv.exp(-e1p)) - iv.log(1 - iv.exp(-e2p)) - iv.log(1 - iv.exp(-e3p)) - iv.log(1 - iv.exp(-e4p))
        # Case del < 0: outer poles at (th_hit_neg - t, th_hit_neg), inner poles at (pi - t, pi) [<= pi => a_in_far!]:
        e1n = iv_min(a_out * (th_hit_neg - t_hi_iv) * sc, e_out_cap)
        e2n = iv_min(a_out * th_hit_neg * sc, e_out_cap)
        e3n = a_in_far * (PI - t_hi_iv) * sc
        e4n = a_in_far * PI * sc
        E_neg = -iv.log(1 - iv.exp(-e1n)) - iv.log(1 - iv.exp(-e2n)) - iv.log(1 - iv.exp(-e3n)) - iv.log(1 - iv.exp(-e4n))
        return iv_max_hi(E_pos, E_neg) + E_rest
    E_pk_big = E_pk_at(Z_c / iv.sqrt(X_big), X_big, th_use_iv=Z_core_big / iv.sqrt(X_big))
    N_z = 80; dz = Z_c / N_z
    L_pk_big = iv.mpf(0)
    for i in range(N_z):
        z_iv = iv.mpf([(dz * i).a, (dz * (i + 1)).b])
        phi_z = E_pk_big + iv.sqrt(g1_mis) * z_iv + iv.mpf('0.5') * eps_im2 * (z_iv ** 2) + (K3_im / (6 * iv.sqrt(X_big))) * (z_iv ** 3)
        if phi_z.b < (PI / 2).a:
            L_pk_big += iv.exp(-E_pk_big) * iv.mpf((iv.exp(-iv.mpf('0.5') * c_hi * (z_iv ** 2)) * iv.cos(phi_z)).a) * dz
        else:
            L_pk_big -= iv.exp(E_pk_big) * iv.mpf((iv.exp(-iv.mpf('0.5') * c_lo * (z_iv ** 2))).b) * dz
    U_pt_big = (iv.exp(E_pk) * iv.exp(-iv.mpf('0.5') * c_lo * (Z_c ** 2)) / (c_lo * Z_c)
                + V_bump * iv.exp(-iv.mpf('0.5') * c_lo * (Z_core_big ** 2)) / (c_lo * Z_core_big))
    if sqrt_drop is not None:
        # The radius floor is a minimum. Both scaled tails decrease once
        # their exponents exceed 1, so their maximum decreases as well.
        d_big = iv_min(drop_floor * X_big / X_min, sqrt_drop * iv.sqrt(X_big))
        _check(d_big.a > 1, "valley tail monotonicity")
        U_vl_big = V_bump * PI * iv.sqrt(X_big) * iv.exp(-d_big)
    else:
        _check(X_big.a > (1 / (2 * c_drop_pi)).b)
        U_vl_big = V_bump * (PI - th_hit_min) * iv.sqrt(X_big) * iv.exp(-c_drop_pi * X_big)
    U_tot_big = iv.exp(E_pk) * iv.sqrt(PI / (2 * c_lo)) + V_bump * iv.exp(-iv.mpf('0.5') * c_lo * (Z_core_big ** 2)) / (c_lo * Z_core_big) + U_vl_big
    rat_big = (L_pk_big - U_pt_big - U_vl_big) / U_tot_big - E_cubic_G3_sub

    min_rat_box = rat_big.a
    worst_X = float(X_big.a)
    if X_min.a < X_big.b:
        N_X = 60; N_t = 60
        for k in range(N_X):
            Xa = X_min + (X_big - X_min) * k / N_X
            Xb = X_min + (X_big - X_min) * (k + 1) / N_X
            if z_core_coeff is not None:
                th_use = iv_min(th_core_max, z_core_coeff * (Xa ** iv.mpf('0.25')) / iv.sqrt(Xb))
            elif sqrt_drop is not None:
                th_use = iv_min(th_core_max, iv.mpf('3.5') / iv.sqrt(Xb))
            else:
                th_use = th_core_max
            dt = th_use / N_t
            pk_sum = iv.mpf(0); pk_abs = iv.mpf(0)
            for i in range(N_t):
                t_iv = iv.mpf([(dt * i).a, (dt * (i + 1)).b])
                E_t = E_pk_at(iv.mpf(t_iv.b), Xa, th_use_iv=th_use)
                phi_t = E_t + iv.sqrt(g1_mis * Xb) * t_iv + iv.mpf('0.5') * eps_im2 * Xb * (t_iv ** 2) + (K3_im / 6) * Xb * (t_iv ** 3)
                e_hi = iv.exp(E_t) * iv.exp(-iv.mpf('0.5') * c_lo * Xa * (t_iv ** 2))
                pk_abs += iv.mpf(e_hi.b) * dt
                if phi_t.b < (PI / 2).a:
                    e_lo = iv.exp(-E_t) * iv.exp(-iv.mpf('0.5') * c_hi * Xb * (t_iv ** 2)) * iv.cos(phi_t)
                    pk_sum += iv.mpf(e_lo.a) * dt
                else:
                    pk_sum -= iv.mpf(e_hi.b) * dt
            mid_abs = iv.mpf(0)
            if z_core_coeff is not None:
                # Exact finite buffer [th_use, th_hit] subset [th_use, PI] using 20-bin Riemann sum of V_bump * exp(-0.5*c_lo*Xa*t^2)
                # (for t in [th_use, th_hit], curvature c_lo holds throughout; extending the positive integral to PI is strictly conservative!):
                th_buf_hi = PI
                N_m = 24; dm = (th_buf_hi - th_use) / N_m
                for i in range(N_m):
                    t_iv = iv.mpf([(th_use + dm * i).a, (th_use + dm * (i + 1)).b])
                    mid_abs += V_bump * iv.mpf((iv.exp(-iv.mpf('0.5') * c_lo * Xa * (t_iv ** 2))).b) * dm
            elif th_hit_min.a > th_use.b:
                N_m = 30; dm = (th_hit_min - th_use) / N_m
                for i in range(N_m):
                    t_iv = iv.mpf([(th_use + dm * i).a, (th_use + dm * (i + 1)).b])
                    mid_abs += V_bump * iv.mpf((iv.exp(-iv.mpf('0.5') * c_lo * Xa * (t_iv ** 2))).b) * dm
            if sqrt_drop is not None:
                d_box = iv_min(drop_floor * Xa / X_min, sqrt_drop * iv.sqrt(Xa))
                vl_abs = V_bump * (PI - th_use) * iv.exp(-d_box)
            else:
                d_box = iv.mpf(max(drop_floor.a, (c_drop_pi * Xa).a))
                vl_abs = V_bump * (PI - th_hit_min) * iv.exp(-d_box)
            rat_b = (pk_sum - mid_abs - vl_abs) / (pk_abs + mid_abs + vl_abs) - E_cubic_G3_sub
            if rat_b.a < min_rat_box:
                min_rat_box = rat_b.a; worst_X = float(Xa.a)
    _check(min_rat_box > iv.mpf('0.05').b,
           f"{label} failed the 0.05 floor at X={worst_X:.4f} with lower bound {min_rat_box}")
    print(f"  [{label:28s}] E_pk<={float(E_pk.b):.4f} V={float(V_bump.b):.3f} | rat(X>=25)>={float(rat_big.a):+.5f} | GLOBAL rat(X>={float(X_min.a):.2f})>={float(min_rat_box):+.5f} (worst X={worst_X:.2f})!!")
    return float(min_rat_box)

# G3-BC.md derives the normalization of these W_3 integrals. The factor
# 5/(8*u^2) includes both halves of the real period and tau = pi*s/u.
def compute_R3_free(G, c_min, u_min, s_start, CW3_i, CW3_o, M, mu_i, mu_o, drift):
    ci = G['c_rein']
    co = G['c_re5']
    scale_i = 5 * CW3_i / (8 * G['r_re0'] * u_min ** 2)
    scale_o = 5 * CW3_o / (8 * G['r_re0'] * u_min ** 2)
    dh, dl = 1 + drift, 1 - drift
    far_r5, Q_T5, C_W3_T5, _ = far_T5_helpers(G, iv.mpf(1), c_min, drift)
    far = (PI ** 2 / 6) * far_r5 * C_W3_T5 / G['r_re0'] * (
        dh ** 2 / (16 * PI ** 2 * dl ** 4 * u_min)
        + M * iv.mpf('0.52') * Q_T5 ** 2 / (4 * PI ** 2 * dl ** 2)
    )

    # For s >= S split the inner integral at x and y. The four bounds
    # decrease in s. In the deepest part this uses s^4 exp(-c*s).
    S = iv.mpf(15)
    x, y = iv.mpf('0.50'), iv.mpf('0.82')
    B = ci * PI * u_min * S
    _check((B * (1 - x ** 2)).a > iv.mpf(4).b)
    factor = M + dh ** 2 / S ** 2
    tail_o = scale_o * factor / (2 * co * PI * u_min * mu_o ** 3 * S ** 3)
    tail_a = scale_i * factor / (B * (1 + y) * S ** 2 * (mu_i * y ** 2) ** 3)
    tail_b = (scale_i * factor * (y - x) * iv.exp(-B * (1 - y ** 2))
              / (S ** 2 * (mu_i * x ** 2) ** 3))
    tail_c = scale_i * factor * x * S ** 4 * iv.exp(-B * (1 - x ** 2)) / dl ** 6
    worst = tail_o + tail_a + tail_b + tail_c

    # On the compact part use separate upper endpoints for the exponential
    # and reciprocal denominator. Keep the first Li_2 term apart from its tail.
    z2 = PI ** 2 / 6
    count = 96
    cells = [(1 - (iv.mpf(j + 1) / count) ** 2, (iv.mpf(j) / count) ** 2)
             for j in range(count)]
    for k in range(120):
        sa = s_start + (S - s_start) * k / 120
        sb = s_start + (S - s_start) * (k + 1) / 120
        local = iv_min_hi(drift, G['C_D0'] * R0K_MAX * PI * sb / u_min)
        gap = (1 - local) ** 2
        weight = sb ** 2 * (M * sb ** 2 + (1 + local) ** 2)
        outer = scale_o * weight / (2 * co * PI * u_min * sa * (mu_o * sa ** 2 + gap) ** 3)
        B = ci * PI * u_min * sa
        inner = iv.mpf(0)
        for width, left2 in cells:
            e = iv.exp(-B * width)
            inner += (e + (z2 - 1) * e ** 2) / (mu_i * sa ** 2 * left2 + gap) ** 3
        worst = iv_max_hi(worst, outer + scale_i * weight * inner / (z2 * count))
    return iv.mpf((worst + far).b)

# Exact certified E_pk for Cases A1, A2, B accounting for ALL 4 m = 1 boundary poles (2 inner y>0 + 2 outer y<0)!
def cert_E_pk_general(G, D_min, X_min, th_core, del_pos_max, del_neg_max, Del0_u, u0_lo, s_min_iv, E_higher_case, ct_over_tau_min, ct_tau_min):
    th_hit_pos = PI * (1 - 2 * del_pos_max)
    th_hit_neg = PI * (1 - 2 * del_neg_max)
    d1p = th_hit_pos - th_core
    d1n = th_hit_neg - th_core
    _check(d1p.a > mp.mpf('0.40') and d1n.a > mp.mpf('0.40'))
    d_rat = Del0_u / D_min
    num_0 = (1 - d_rat) ** 2
    inner_hi = 1 + g3_poles.phase_drift(G, iv.mpf('0.52'), Del0_u) / D_min
    outer_hi = 1 + g3_poles.phase_drift(G, iv.mpf('0.52') * iv.mpf('1.22'), Del0_u) / D_min
    den_0 = inner_hi ** 2
    vert = g3_poles.inner_vertical(G, CT_MIN * D_min ** 2)
    f_p_lo = (1 - D_min / (CT_MIN * (D_min ** 2))) * (1 - D_min / (2 * CT_MIN * (D_min ** 2)))
    mob_in = f_p_lo * (G['S'] ** 4) * G['te_lo'] * G['sinc_in_sq']

    def slope_in(Del_th):
        fq = iv.mpf(max(mp.mpf(1), (2 - Del_th / (2 * PI * D_min * (1 - d_rat) * u0_lo)).a))
        coeff_s = vert * G['c_rein'] * fq / 2
        r_min = iv_min((num_0 + mob_in * (s_min_iv ** 2)) / (den_0 + coeff_s * (s_min_iv ** 2)), mob_in / coeff_s)
        return (PI * X_min) * (G['c_rein'] * fq / (2 * G['te_hi'] * (1 + G['T_in']))) * r_min

    # Inner (y > 0) slope valid for any Del_th <= PI (conservative at max angle <= PI; sharper at d1p):
    a_in = slope_in(PI)
    # Use tighter inner slope at d1p when valid for all t in [0, th_core] (since Del_th(t) <= th_hit_pos!):
    a_in_near = slope_in(th_hit_pos)
    a_in_use = iv_min(a_in, a_in_near)  # Note: slope_in is decreasing in Del_th, so a_in = slope_in(PI) <= slope_in(th_hit_pos)!
    # Actually at t = 0..th_core, d1(t) <= th_hit_pos and d3(t) <= PI! Use exact slope_in(th_hit_pos) for inner near poles
    # and slope_in(PI) for inner far poles — even simpler, check if slope_in(th_hit_pos) works for all d <= th_hit_pos:
    # Since fq(d) is decreasing in d, d1p <= th_hit_pos <= PI => a_in_near applies to (d1, d2) and a_in applies to (d3, d4)!
    # Outer (y < 0) m = 1 pole slope via AM-GM linearization of (*1)+(*2) with eps_Y = 0.20, alpha_d = 0.22:
    eps_Y = iv.mpf('0.20'); alpha_d = iv.mpf('0.22')
    _check((G['gam'] * ((iv.mpf('0.52') * (1 + alpha_d)) ** 2)).b < G['T_c5'].a)
    E_eps_cut = (4 * (PI ** 2) * D_min * outer_hi * eps_Y / g3_poles.strip_curvature()) * ct_over_tau_min
    E_ad_cut = G['c_re5'] * (2 * alpha_d + alpha_d ** 2) * (u0_lo ** 2) * ct_tau_min / ((1 + eps_Y) * D_min * outer_hi)
    e_out_cap = iv_min(E_eps_cut, E_ad_cut)
    _check((e_out_cap.a > mp.mpf('4.0')), (f"e_out_cap too small: {e_out_cap}"))
    A_out = 2 * (1 + eps_Y) / G['c_re5'] + eps_Y
    B_out = 2 * G['te_hi'] * (1 + alpha_d) + eps_Y
    r_out_min = iv_min((num_0 + mob_in * (s_min_iv ** 2)) / (A_out * outer_hi ** 2 + B_out * (s_min_iv ** 2)), mob_in / B_out)
    a_out = (2 * PI * X_min) * (1 / (G['te_hi'] * (1 + G['T_in']))) * r_out_min

    # Case del >= 0: inner (d1p, th_hit_pos) + outer (PI - th_core, PI):
    e1p = a_in_near * d1p; e2p = a_in_near * th_hit_pos
    e3p = iv_min(a_out * (PI - th_core), e_out_cap); e4p = iv_min(a_out * PI, e_out_cap)
    E_pos = -iv.log(1 - iv.exp(-e1p)) - iv.log(1 - iv.exp(-e2p)) - iv.log(1 - iv.exp(-e3p)) - iv.log(1 - iv.exp(-e4p))
    # Case del < 0: outer (d1n, th_hit_neg) + inner (PI - th_core, PI):
    e1n = iv_min(a_out * d1n, e_out_cap); e2n = iv_min(a_out * th_hit_neg, e_out_cap)
    e3n = a_in * (PI - th_core); e4n = a_in * PI
    E_neg = -iv.log(1 - iv.exp(-e1n)) - iv.log(1 - iv.exp(-e2n)) - iv.log(1 - iv.exp(-e3n)) - iv.log(1 - iv.exp(-e4n))
    _check((e1p.a > mp.mpf('1.5') and e1n.a > mp.mpf('1.5')), (f"e1 too small: e1p={float(e1p.a)}, e1n={float(e1n.a)}"))
    return iv_max_hi(E_pos, E_neg) + E_higher_case + NB_err + Y_big_err, (a_in_near, a_in, a_out, e_out_cap, th_hit_neg)

# ==============================================================================
# CASE G3-A: ALL |D| >= 2, ALL tau > 0 (SPLIT AT s = 2.0, WITH UNBOUNDED s >= 10 TAIL!)
# ==============================================================================
print("\n--- CASE G3-A: ALL |D| >= 2, ALL tau > 0 (EXHAUSTIVE s in (0, 2] U [2, inf)) ---")
# G3-A. Here d = |D|, p = d/(c r0), delta = d(1/2-u), s = tau*u/(pi*d).
# Work with Delta_0/d and (c r0 kappa^2)/d to retain uniformity as d grows.
# See G3_A.md for the algebra and normalization of the two remainders.
D2 = iv.mpf(2)
c_min_2 = CT_MIN * D2**2
p_A = D2 / c_min_2
G = G0
S, ca = G['S'], iv.cos(G['al'])
rho_min = G['r_re0']
rho_max = G['te_hi']
A_D0 = 1 / (16 * PI**2 * S * ca**3)
A_Delta = A_D0 * CK2_MAX
A_Fmin = iv.sin(2 * G['thc_hi'] * iv.mpf('0.52')) / (2 * G['thc_hi'] * iv.mpf('0.52')) / (1 + G['T_in'])**2
_check((12/A_Fmin).b <= G['K_D2'].a)
A_M = (1 + p_A) * (1 + p_A/2) * rho_max / S**2
A_mu = (1 - p_A) * (1 - p_A/2) * G['te_lo']
A_mu_i = A_mu * G['sinc_in_sq']
A_mu_o = A_mu * G['sinc_c5_sq']
A_W3_i = CW3_free_bound(G, D2, c_min_2, A_Delta, G['T_in'])
A_W3_o = CW3_free_bound(G, D2, c_min_2, A_Delta, G['T_c5'])
# For D < 0, p0/r0 > 1. For r0 = 1 use beta/a >= 2-p_A in B0.
# For r0 >= 2 we have kappa <= 0.225 and U*kappa^2 <= 15.
A_neg = (1/(2-p_A)+1/(3-p_A))*2/3
_check(A_neg.a > iv.mpf('0.5').b)
A_end = iv.mpf('0.515')
A_extra = A_neg*(12*A_end**2-A_Fmin)

E_higher_A = cert_E_higher(G, D2, iv.mpf('0.4175'), A_end, A_Delta,
                            D2/iv.sqrt(iv.mpf(6)), iv.mpf(20)*D2**3, c_min_2)
E_line_val_A = E_higher_A + NB_err + Y_big_err
V_BUMP_A = 4*iv.exp(E_line_val_A)
print(f"  [G3-A Poisson] E_higher <= {float(E_higher_A.b):.5f}, V_bump <= {float(V_BUMP_A.b):.4f}")

def A_boundary(X, core, pos, neg, first):
    """Slopes for both signs of D. All constants are upper/lower enclosures."""
    lower = iv.mpf('0.4175' if first else '0.485')
    s2 = iv.mpf(0 if first else 4)
    hpos, hneg = PI*(1-2*pos), PI*(1-2*neg)
    _check((hpos-core).a > iv.mpf('0.40').b and (hneg-core).a > iv.mpf('0.40').b)
    d0 = A_D0*R0K_MAX*PI*2/lower if first else A_Delta/D2
    at_end = A_D0*R0K_MAX*PI*2/A_end if first else A_Delta/D2
    inner_lo = 1 - iv_max_hi(d0, (12*A_end**2-A_Fmin)*at_end)
    inner_hi = 1 + iv_max_hi(d0, A_extra*at_end)
    eps = iv.mpf('0.12')
    shift = iv.mpf('0.19')
    limit = (1+shift)*A_end
    outer_hi = 1 + iv_max_hi(d0, A_neg*(12*limit**2-A_Fmin)*at_end)
    _check((12*limit**2*at_end).b < 1 and (G['gam']*limit**2).b < G['T_c5'].a)
    # The common higher-pole budget already covers returning or tall inward poles.
    vertical = g3_poles.inner_vertical(G, c_min_2)
    strip = g3_poles.strip_curvature()
    _check(inner_lo.a > 0 and inner_hi.a > 0 and outer_hi.a > 0)

    def slope(a, b):
        ratio = iv_min(((1-d0)**2 + A_mu_i*s2)/(a+b*s2), A_mu_i/b)
        return PI*X*ratio/(rho_max*(1+G['T_in']))

    def inner(angle):
        f = iv.mpf(max(iv.mpf(1), (2-angle/(2*PI*D2*inner_lo*lower)).a))
        return slope(2*inner_hi**2/(G['c_rein']*f), vertical)

    ai, af = inner(hpos), inner(PI)
    ao = slope(outer_hi**2*((1+eps)/G['c_re5']+eps/2), rho_max*(1+shift)+eps/2)
    cap = iv_min((4*PI**2*D2*outer_hi*eps/strip)*(D2/iv.sqrt(iv.mpf(6))),
                 G['c_re5']*(2*shift+shift**2)*lower**2*iv.mpf(20)*D2**3/((1+eps)*D2*outer_hi))
    _check(cap.a > 4, f"outer slope cap={cap}")
    ep = [ai*(hpos-core), ai*hpos, iv_min(ao*(PI-core),cap), iv_min(ao*PI,cap)]
    en = [iv_min(ao*(hneg-core),cap), iv_min(ao*hneg,cap), af*(PI-core), af*PI]
    _check(ep[0].a > iv.mpf('1.5').b and en[0].a > iv.mpf('1.5').b,
           f"first pole exponents {ep[0]}, {en[0]}")
    def total(exponents):
        return -sum(iv.log(1-iv.exp(-v)) for v in exponents)
    return iv_max_hi(total(ep), total(en)) + E_line_val_A, (ai, af, ao, cap, hneg)

def A_interval(lo, hi):
    return iv.mpf([lo.a, hi.b])

def A_nonneg(hi):
    return A_interval(iv.mpf(0), hi)

def A_rho_and_phase(sb, delta, sigma, tail=False):
    """Enclose rho, b and the average of b from u to 1/2, for a whole s bin."""
    half = iv.mpf('0.5')
    u = half - delta * A_nonneg(1 / D2)
    w = iv.mpf((D2 / 2 - delta).a)  # lower bound on d*u
    _check(u.a >= iv.mpf('0.415').b and u.b <= iv.mpf('0.52').a and w.a > 0)
    kap = R0K_MAX if tail else iv_min_hi(R0K_MAX, PI * sb * p_A / u)
    a = kap / (4 * PI * S**2)
    top = 2 * a * u
    rho = A_interval(rho_min, 1 / iv.cos(G['al'])**2)
    # E''(v)/(2*pi*d) = -B*v*f(v), f_min <= f <= 1.
    Bx = 3 * p_A / (2 * S * ca**3 * u**2)
    B = 24 * A_Delta / D2
    if not tail:
        B = iv_min_hi(B, iv_min_hi(24 * A_D0 * R0K_MAX * PI * sb / u, Bx * sb**2))
    bpar = sigma * A_nonneg(B)
    f = A_interval(A_Fmin, iv.mpf(1))
    b = 1 + bpar * (f/24 - f*u**2/2)
    bav = 1 + bpar * (f/24 - f*(u**2 + u/2 + half**2)/6)
    q = delta * bav
    _check(b.a > 0 and bav.a > 0 and iv_abs_hi(q).b < half.a)
    return u, w, rho, b, q, Bx, top, a, kap

def A_components(sa, sb, delta, sigma, scale=None):
    """Signed endpoint projections; formulas are regular even when sa = 0."""
    s = A_interval(sa, sb)
    x = s**2
    u, w, rho, b, q, Bx, top, a, kap = A_rho_and_phase(sb, delta, sigma)
    K = sigma * A_nonneg(3 * p_A / (4 * S * ca))
    J = A_nonneg(rho * p_A**2 / (2 * S**2))
    xJ = A_nonneg(iv_min_hi(x*J, 2*a*kap*u**2*rho / PI))
    N = rho * (A_interval(iv.cos(top), iv.mpf(1)) - 2*xJ)
    L = 2 * rho * K
    # For z = s*rho + i*b, z^k = s*Pk + i*Qk (odd k), Pk + i*s*Qk (even k).
    z2, b2 = x*rho**2, b**2
    m = z2 + b2
    P3, Q3 = rho*(z2 - 3*b2), b*(3*z2 - b2)
    P4, Q4 = z2**2 - 6*z2*b2 + b2**2, 4*rho*b*(z2 - b2)
    P5, Q5 = rho*(z2**2 - 10*z2*b2 + 5*b2**2), b*(5*z2**2 - 10*z2*b2 + b2**2)
    C1 = (N*P3 - L*Q3) / m**3
    S1 = (N*Q3 + x*L*P3) / m**3
    R, I = K*N - xJ*L, K*L + J*N
    Z = N**2 - (2*rho*K)**2 * x
    C2 = (Z*P5 - 2*N*L*Q5)/m**5 + (2*(R*Q4 + I*P4))/(3*m**4)
    S2 = (Z*Q5 + 2*x*N*L*P5)/m**5 - (2*(R*P4 - x*I*Q4))/(3*m**4)
    inv = A_nonneg(1 / w) if scale is None else 1/scale
    # d(1+s²)/s² times the three signed terms in g1. The derivative of b
    # controls b(u) minus its average, without a division by s near zero.
    drift = sigma * delta * A_nonneg(Bx * (2*u + iv.mpf('0.5')) / (6*D2))
    T1 = -2*delta*(1+x)/m * (rho**2 + b*drift)
    T2 = (q**2 - iv.mpf(1)/12) * (1+x) * inv * C1
    T3 = q*(1 - 4*q**2)*(1+x)*inv**2*S2/4
    # Real coefficients of Psi''/H0 and coefficient of i*theta.
    L1 = m*S1*inv/rho
    L2 = 3*x*m*C2*inv**2/(4*PI**2*rho)
    K3 = s*m/(2*PI*rho) * (C1*inv - 3*q*S2*inv**2)
    return T1, T2, T3, q, L1, L2, K3

def A_bracket(s):
    """Positive and negative endpoint sizes at one scale."""
    floor = iv.mpf('0.030')
    pos = iv.mpf('0.165') / (1+s**2)**iv.mpf('1.4')
    if s.a <= 0:
        return pos, floor
    cap = iv.mpf('0.40') / s**2
    return iv.mpf([min(cap.a, max(floor.a, pos.a)), min(cap.b, max(floor.b, pos.b))]), \
        iv.mpf([min(floor.a, cap.a), min(floor.b, cap.b)])


# Absolute remainders in Psi''/H0 and d(1+s^2)g1/s^2, respectively.
# The far-field estimate is independent of s, and also bounds s^2 E for
# the reciprocal-scale tail. Both endpoints of the integration period cancel.
A_z2 = PI**2 / 6
A_qf = 2*PI*iv.sqrt(G['T_c5']*(1-p_A)*(2-p_A))
A_gf = 1/(2*PI*ca)
A_Cf = (15*(2*rho_max)**3 / A_qf**6
        + 40*(2*rho_max)**2*A_gf / A_qf**5 + 48*rho_max*A_gf**2 / A_qf**4)
A_ratio = (1+G['T_in'])/(1+G['T_c5'])
_check((2 / iv.log(1 / A_ratio)).b < N_G3.a)
A_far = N_G3 * A_ratio**(N_G3/2) * A_Cf / c_min_2**2
A_umin, A_umax = iv.mpf('0.415'), iv.mpf('0.52')
A_Rfar = A_z2*A_far/rho_min * (
    (PI*p_A*R0K_MAX*(1+A_Delta/D2))**2/A_umin + A_M*R0K_MAX**4*A_umax)
A_Efar = zeta3*A_far*(PI**2*p_A**3*R0K_MAX/A_umin**2 + p_A*R0K_MAX**3)
A_xEfar = zeta3*A_far*(p_A*R0K_MAX**3 + R0K_MAX**5*A_umax**2*c_min_2/(D2*PI**2))

def A_remainders(sa, sb, pos, tail=False):
    """Upper rectangles in y = |v|/u. Return (R3, E) or (R3, s^2 E) on the tail."""
    w = iv.mpf((1-pos).a)
    dsh = A_Delta / D2
    if not tail:
        dsh = iv_min_hi(dsh, 2*A_D0*R0K_MAX*PI*sb/w)
        dsh = iv_min_hi(dsh, A_D0*p_A*(2*PI*sb/w)**2)
    dl, dh = 1-dsh, 1+dsh
    ci, co = PI*w*G['c_rein'], PI*w*G['c_re5']
    r = 5*sb**2*(dh**2 + A_M*sb**2)/(8*w**2*rho_min)
    e = 15*zeta3*sb*(1 + sb**2)/(4*PI**3*w**2)
    if tail:
        # Here sa = sb = threshold and both prefactors are evaluated there.
        split = iv.mpf('0.70')
        slope = ci*(1-split**2)
        _check((slope*sa).a > 5)
        inner = (split*iv.exp(-slope*sa)/dl**6
                 + 1 / (ci*(1+split)*A_mu_i**3 * split**6 * sa**7))
        outer = 1 / (2*co*A_mu_o**3 * sa**7)
        integral = A_W3_i*inner + A_W3_o*outer
        return r*integral + A_Rfar, sa**2*e*integral + A_xEfar
    if sa.a == 0:
        # Gaussian outer majorant contributes s^{-1/2}, absorbed into r,e.
        integral = (A_W3_i + A_W3_o*iv.sqrt(PI)/(2*iv.sqrt(co*sb))) / dl**6
        return r*integral + A_Rfar, e*integral + A_Efar

    bi, bo = ci*sa, co*sa
    def rectangles(inner, count):
        mu = A_mu_i if inner else A_mu_o
        Y = iv.mpf(1) if inner else iv.sqrt(1 + 12/bo)
        left = iv.mpf(0 if inner else 1)
        sums = [iv.mpf(0), iv.mpf(0)]
        for k in range(1, count+1):
            f = iv.mpf(k)/count
            right = f if inner else 1 + (Y-1)*f**2
            t = bi*(1-right**2) if inner else bo*(left**2-1)
            weight = iv.exp(-t)
            area = (right-left)*weight/(dl**2 + mu*sa**2*left**2)**3
            sums[0] += area
            sums[1] += area*weight
            left = right
        # Tangent-line bound for exp(-bo*(y^2-1)) on [Y, infinity).
        rem = 0 if inner else iv.exp(iv.mpf(-12))/(2*bo*Y*(dl**2+mu*sa**2*Y**2)**3)
        # On the bounded part kappa*|v| <= pi*p_A*sb*Y. The tail
        # still uses the full outer W3 bound independently of Y.
        T_limit = G['T_in'] if inner else G['T_c5']
        T_local = iv_min_hi(T_limit, (p_A*sb*Y)**2/(2*S**2*ca**2))
        C = CW3_free_bound(G, D2, c_min_2, D2*dsh, T_local)
        return [C*(sums[0]+(z-1)*sums[1])/z + A_W3_o*rem for z in (A_z2, zeta3)]

    ri, ei = rectangles(True, 64)
    ro, eo = rectangles(False, 64)
    return r*(ri+ro) + A_Rfar, e*(ei+eo) + A_Efar

def A_tail(start, delta, sigma):
    """t=1/s in [0,1/start]. Return an upper bound for the worse IVT sign."""
    t = 1/start
    u, w, rho, b, q, _, _, _, _ = A_rho_and_phase(start, delta, sigma, tail=True)
    m0 = rho**2 + A_nonneg((b*t)**2)
    A1 = rho_max / rho_min**3
    sV = 3*R0K_MAX*u/(4*PI*S*ca)
    A2 = rho_max**2/rho_min**5 + 2*sV*rho_max/(3*rho_min**4)
    # After multiplication by s^2, the two IVT endpoints have |s^2 delta|=.40.
    drift = iv_abs_hi(delta)*iv.mpf('0.5')*(24*A_Delta/D2)*(2*u+iv.mpf('0.5'))/6
    main = iv.mpf('0.80')*(rho_min**2 - b*drift*t**2)/m0
    _check(main.a > 0 and iv_abs_hi(q).b < iv.mpf('0.1').a)
    positive = -main + (1+t**2)*(A1/(12*w) + iv_abs_hi(q)*t*A2/(4*w**2))
    L1 = iv_sym(t*m0*A1/(rho_min*w))
    L2 = iv_sym(3*t**2*m0*A2/(4*PI**2*rho_min*w**2))
    K3 = m0*(t*A1/w + 3*iv_abs_hi(q)*t**2*A2/w**2)/(2*PI*rho_min)
    return positive, q, L1, L2, K3

def check_G3A_review():
    """Independent finite-n evaluation in the original w,A,B coordinates."""
    I = iv.mpc(0, 1)
    for n, c, j, r0, p0, u_str in ((4796, 51, 53, 1, 1, '0.485'),
                                    (15002, 51, 100, 1, 2, '0.49'),
                                    (70004, 181, 273, 2, 3, '0.495')):
        d0 = r0*j - c*p0
        d, sigma = iv.mpf(abs(d0)), (1 if d0 > 0 else -1)
        a, beta, u = PI*c/n, PI*j/n, iv.mpf(u_str)
        sj = iv.sin(beta)/iv.sin(a+beta)
        kap = 2*PI*iv.sin(beta)*iv.sin(a+beta)/iv.sin(a)
        ct, tau = iv.mpf(c)/r0, c*r0*kap
        _check(n % 2 == 0 and d.a >= 2 and ct.a >= (CT_MIN*d**2).b and (r0*kap).b <= R0K_MAX.a
               and (r0**3*c*kap**2).b <= R3CK2_MAX.a and (c*kap**2).b < CK2_MAX.a
               and (ct*tau**2).a >= (CTAU2_MIN*d**4).b, "G3-A regression domain")
        delta = d*(iv.mpf('0.5')-u)
        s = tau*u/(PI*d)
        w = iv.mpc(sj*iv.cos(2*a*u), sj*iv.sin(2*a*u))
        alpha = r0*n*iv.atan2(w.imag, 1-w.real) + PI*r0*j - 2*PI*c*p0*(u+iv.mpf('0.5')) - 2*PI*d0
        A = 2*I*PI*c*((r0+p0)*w-p0)
        B = 4*PI*c*r0*a
        zp, zpp = A/(1-w), -B*w/(1-w)**2
        F1 = zpp/zp**3
        F2 = (3*B**2*w**2 + 2*I*a*A*B*w*(1+w))/(A**4*zp)
        H0, q = -2*(1/zp).real, -sigma*alpha/(2*PI)
        norm = d*(1+s**2)/s**2
        exact = (norm*(2*u-1+2*alpha*(1/zp).imag),
                 norm*(alpha**2-PI**2/3)*F1.real,
                 -norm*alpha*(alpha**2-PI**2)*F2.imag/3,
                 q, 4*PI*sigma*F1.imag/H0, -2*F2.real/H0,
                 (2*F1.real+4*PI*sigma*q*F2.imag)/H0)
        boxes = A_components(s.a, s.b, delta, sigma)
        for name, value, enclosure in zip(('T1','T2','T3','q','L1','L2','K3'), exact, boxes):
            _check(value in enclosure, f"{name} at n={n}: {value} outside {enclosure}")
        if n == 4796:
            # The former scale would select bin 54 and underestimate c*r0*kappa^2.
            # Even in the correct bin 104, 3-s^2 is negative, but T2 is positive.
            old_s = tau/(2*PI*d**2)
            old_pos = iv.mpf('0.165')/(1+(iv.mpf(54)/60)**2)**iv.mpf('1.4')
            wrong = R0K_MAX*PI*(iv.mpf(55)/60)*d/((1-old_pos)/2)
            _check((54 < old_s*60) and (old_s*60 < 55) and wrong.b < (c*r0*kap**2).a)
            delta0 = r0*(c*sj/(1-sj)-j)
            _check((G['C_D0']*wrong).b < delta0.a)
            _check((104 < s*60) and (s*60 < 105) and (3-(iv.mpf(104)/60)**2).b < 0
                   and exact[1].a > 0)
            _check((c*r0*kap**2).b < (R0K_MAX*PI*s*d/u).a)
            _check((delta0/d).b < (A_D0*R0K_MAX*PI*s/u).a)
            _check(exact[1] in A_components(iv.mpf(104)/60, iv.mpf(105)/60, delta, sigma)[1])
    print("  [G3-A regression] finite-n signed projections enclosed, including n=4796")

check_G3A_review()

def cert_G3A_split(lo, hi, count, tail=False):
    """Cover both signs of D, both IVT signs and the entire intervening tube."""
    zero = iv.mpf(0)
    high, low = iv.mpf(100), iv.mpf(-100)
    c_lo = drop = drop_small = high
    c_hi = k3 = q_abs = q_neg = r_max = zero
    worst = low
    for i in range(count+int(tail)):
        sa = iv.mpf(lo)+iv.mpf(hi-lo)*i/count
        beyond = (i == count)
        sb = sa if beyond else iv.mpf(lo)+iv.mpf(hi-lo)*(i+1)/count
        p_hi, n_hi = A_bracket(sa)
        p_lo, n_lo = A_bracket(sb)
        r3, er = A_remainders(sa, sb, p_hi, beyond)
        r_max = iv_max_hi(r_max, r3)
        for sigma in (-1, 1):
            if beyond:
                positive, *_ = A_tail(sa, A_interval(-n_hi, p_hi), sigma)
                worst = iv_max_hi(worst, positive+er)
            else:
                for sign, endpoint in ((1, A_interval(p_lo, p_hi)), (-1, A_interval(-n_hi, -n_lo))):
                    # The common factor f=(1-p_hi)/(d*u) lies in [0,1].
                    # Use the three degree-two Bernstein coefficients to retain
                    # the correlation of T2*f, T3*f^2 and the near error.
                    T1, T2, T3, *_ = A_components(sa, sb, endpoint, sigma, scale=1-p_hi)
                    g0 = sign*T1 + A_Efar
                    g1 = g0 + sign*T2/2
                    g2 = sign*(T1+T2+T3) + er
                    g = iv_max_hi(g0, iv_max_hi(g1, g2))
                    _check(g.b < 0, f"IVT [{sa},{sb}] D sign={sigma} delta={endpoint}: "
                           f"{T1} + {T2} + {T3} with error {er}")
                    worst = iv_max_hi(worst, g)
            for side, delta_top in ((1, p_hi), (-1, n_hi)):
                parts = 6 if (side == 1 and lo == 0) else 2
                for j in range(parts):
                    delta = side*A_interval(delta_top*j/parts, delta_top*(j+1)/parts)
                    if beyond:
                        _, q, L1, L2, K3 = A_tail(sa, delta, sigma)
                    else:
                        _, _, _, q, L1, L2, K3 = A_components(sa, sb, delta, sigma)
                    q_abs = iv_max_hi(q_abs, abs(q))
                    q_neg = iv_max_hi(q_neg, -q)
                    k3 = iv_max_hi(k3, abs(K3))
                    # Effective curvature after two integrations about 0.
                    curv = 1 - q*L1 + iv_sym(A_z2*iv_abs_hi(L2) + r3)
                    c_lo = iv_min(c_lo, curv)
                    c_hi = iv_max_hi(c_hi, curv)
                    # Integrate back from pi where the real slope vanishes.
                    h, r = PI*(1-2*abs(q)), 2*PI*abs(q)
                    qout = q - side*iv.mpf('0.5')
                    outer = 1-qout*L1 + 2*A_z2*iv_abs_hi(L2) + r3
                    val = (h**2*curv - r**2*iv_max_hi(zero, outer))/2
                    drop = iv_min(drop, val)
                    if abs(q).a <= iv.mpf('0.08').b:
                        drop_small = iv_min(drop_small, val)
    # The master integral starts the valley at a uniform hit lower bound.
    # Between that bound and the actual hit use the integrated peak estimate.
    drop = iv_min(drop, c_lo*(PI*(1 - 2*q_abs))**2/2)
    drop_small = iv_min(drop_small, c_lo*(PI*iv.mpf('0.84'))**2/2)
    _check(worst.b < 0 and c_lo.a > 0 and drop.a > 0 and q_abs.b < iv.mpf('0.20').a,
           f"G3-A [{lo},{hi}] worst IVT={worst}, c_lo={c_lo}, drop={drop}, abs q={q_abs}")
    return c_lo, c_hi, drop, k3, q_abs, float(worst.b), q_neg, r_max, drop_small

# Sub-case G3-A1: s in (0, 2.0] — split at |del_fin| = 0.08 with local s in (0, 2.0] R_3 bound!
Del0_s2_D = A_D0 * R0K_MAX * PI * 2 / A_umin
c_lo_A1, c_hi_A1, c_drop_A1, K3_A1, del_A1, gA1, del_neg_A1, r3_A1, c_drop_A1b = cert_G3A_split(0, 2, 240)
# For lambda_* the sign of log(lambda_*) is opposite to that of delta.
_check((rho_max*PI*2*iv.mpf('0.165')*(1+1/(2*A_umin))).b < iv.log(iv.mpf(20)).a)
_check((rho_max*PI*2*iv.mpf('0.030')*2).b < iv.log(iv.mpf(3)).a)
denom_A1_lo = ((PI ** 2) * ((1 + Del0_s2_D) ** 2)) / (ct_tau_min_D3 * D2 * iv.mpf('0.415')) + A_M * iv.sqrt(CTAU2_MIN / (CT_MIN ** 3)) * iv.mpf('0.415') / D2
denom_A1_s2 = (PI / (CT_MIN * D2)) * (A_M * 4 + (1 + Del0_s2_D) ** 2) / 2
X_min_A1 = G0['r_re0'] / iv_max_hi(denom_A1_lo, denom_A1_s2)
th_core_A1 = iv.mpf('1.55')
th_hit_A1 = PI * (1 - 2 * del_A1)
E_pk_A1, ep_pair_A1 = A_boundary(X_min_A1, th_core_A1, del_A1, del_neg_A1, True)
a_in_A1, a_in_far_A1, a_out_A1, e_cap_A1, _ = ep_pair_A1
# On |del_fin| > 0.08 in G3-A1a, del_fin > +0.08 STRICTLY (since del_fin >= -del_neg_A1 > -0.08);
# on t in [th_hit, pi] the 2 near m=1 poles cross into the y<0 outer branch, so use a_sep = min(a_in_A1, a_out_A1) capped at e_cap_A1 (#96 fix #1!):
del_cut_A1 = iv.mpf('0.08')
_check(del_neg_A1.b < del_cut_A1.a)
sep_A1 = 4 * PI * del_cut_A1
_check(sep_A1.b <= th_hit_A1.a)
e_opp_A1 = iv_min(iv_min(a_in_far_A1, a_out_A1) * PI, e_cap_A1)
opp_fac_A1 = (1 + iv.exp(-e_opp_A1)) ** 2
a_sep_A1 = iv_min(a_in_A1, a_out_A1)
v_end = 2 * (1 + iv.exp(-iv_min(a_sep_A1 * sep_A1, e_cap_A1)))
v_mid = (1 + iv.exp(-iv_min(a_sep_A1 * (sep_A1 / 2), e_cap_A1))) ** 2
V_bump_A1_sep = iv_max_hi(v_end, v_mid) * opp_fac_A1 * iv.exp(E_line_val_A)
V_BUMP_A_full = V_BUMP_A * opp_fac_A1
print(f"  [G3-A1] r3_A1<={float(r3_A1.b):.4f}, maxG={gA1:+.4f}, del_f<={float(del_A1.b):.4f}, c=[{float(c_lo_A1.a):.3f},{float(c_hi_A1.b):.3f}], K3<={float(K3_A1.b):.3f}, drop>={float(c_drop_A1.a):.3f}, X>={float(X_min_A1.a):.3f}, V_sep<={float(V_bump_A1_sep.b):.3f}")
rat_A1a = certify_positivity_all_X(X_min_A1, c_lo_A1, c_hi_A1, r3_A1, K3_A1, iv.mpf(0), c_drop_A1, iv.mpf(0),
                                   th_core_A1, th_hit_A1, E_pk_A1, V_bump_A1_sep, E_higher_A, "CASE G3-A1a (|del|>0.08)", ep_per_rad=ep_pair_A1)
th_hit_A1b = PI * (1 - 2 * del_cut_A1)
E_pk_A1b, ep_pair_A1b = A_boundary(X_min_A1, th_core_A1, del_cut_A1, del_neg_A1, True)
rat_A1b = certify_positivity_all_X(X_min_A1, c_lo_A1, c_hi_A1, r3_A1, K3_A1, iv.mpf(0), c_drop_A1b, iv.mpf(0),
                                   th_core_A1, th_hit_A1b, E_pk_A1b, V_BUMP_A_full, E_higher_A, "CASE G3-A1b (|del|<=0.08)", ep_per_rad=ep_pair_A1b)
rat_A1 = min(rat_A1a, rat_A1b)

# Sub-case G3-A2: ALL s >= 2.0 (boxes [2.0, 10.0] PLUS explicit unbounded tail [10.0, infinity)!)
c_lo_A2, c_hi_A2, c_drop_A2, K3_A2, del_A2, gA2, _, r3_A2, _ = cert_G3A_split(2, 10, 160, tail=True)
_check((rho_max*PI*iv.sqrt(iv.mpf('0.030')*iv.mpf('0.40'))*(1+1/(2*iv.mpf('0.47')))).b < iv.log(iv.mpf(3)).a)
denom_A2_s2 = (PI/(CT_MIN*D2))*(A_M*4 + (1+A_Delta/D2)**2)/2
denom_A2_hi = (PI**2*(D2+A_Delta)**2/(c_min_2*iv.sqrt(R3CK2_MAX*c_min_2)*iv.mpf('0.48'))
               + A_M*r02k_max_D*iv.mpf('0.515')/D2)
X_min_A2 = rho_min / iv_max_hi(denom_A2_s2, denom_A2_hi)
th_core_A2 = iv.mpf('2.05')
th_hit_A2 = PI * (1 - 2 * del_A2)
E_pk_A2, ep_pair_A2 = A_boundary(X_min_A2, th_core_A2, del_A2, del_A2, False)
a_in_A2, a_in_far_A2, a_out_A2, e_cap_A2, _ = ep_pair_A2
V_BUMP_A2 = V_BUMP_A * ((1 + iv.exp(-iv_min(iv_min(a_in_far_A2, a_out_A2) * PI, e_cap_A2))) ** 2)
print(f"  [G3-A2] r3_A2<={float(r3_A2.b):.4f}, maxG={gA2:+.4f}, del_f<={float(del_A2.b):.4f}, c=[{float(c_lo_A2.a):.3f},{float(c_hi_A2.b):.3f}], K3<={float(K3_A2.b):.3f}, drop>={float(c_drop_A2.a):.3f}, X>={float(X_min_A2.a):.3f}, a_in>={float(a_in_A2.a):.2f}, a_out>={float(a_out_A2.a):.2f}")
rat_A2 = certify_positivity_all_X(X_min_A2, c_lo_A2, c_hi_A2, r3_A2, K3_A2, iv.mpf(0), c_drop_A2, iv.mpf(0),
                                  th_core_A2, th_hit_A2, E_pk_A2, V_BUMP_A2, E_higher_A, "CASE G3-A2 (|D|>=2, s>=2)", ep_per_rad=ep_pair_A2)

# ==============================================================================
# G3-B |D| = 1, tau >= 40.0 (c >= 89, ct >= 26.67, r0^2*kap <= 1.50)
# ==============================================================================
print("\n--- CASE G3-B: |D| = 1, tau >= 40.0 (signed projections and normalized W_3 integrals) ---")
D1 = iv.mpf(1); c_min_B = iv.mpf(88); ct_min_B = (iv.mpf('40.0') ** 2) / R3CK2_MAX; Du_B = iv.mpf('0.48'); u0_B = iv.mpf('0.48')
f_p_hi_B = (1 + 1 / c_min_B) * (1 + 1 / (2 * c_min_B))
f_p_lo_B = (1 - 1 / c_min_B) * (1 - 1 / (2 * c_min_B))
M_hi_B = f_p_hi_B * G0['te_hi'] / (G0['S'] ** 4)
mob_in_B  = f_p_lo_B * (G0['S'] ** 4) * G0['te_lo'] * G0['sinc_in_sq']
mob_out_B = f_p_lo_B * (G0['S'] ** 4) * G0['te_lo'] * G0['sinc_c5_sq']
s_min_B = iv.mpf('40.0') * Du_B / PI

# Certified higher-pole sum & safe 2-pole valley factor for Case G3-B:
r02k_max_B = iv.sqrt(R3CK2_MAX / ct_min_B)  # <= 1.50
E_higher_B = cert_E_higher(G0, D1, u0_B, iv.mpf('0.52'), Del0_all, 1 / r02k_max_B, ct_min_B * iv.mpf('40.0'), ct_min_B)
V_BUMP_B = 4 * iv.exp(E_higher_B + NB_err + Y_big_err)
print(f"  [G3-B Poisson] E_higher <= {float(E_higher_B.b):.6f}, V_bump_safe <= {float(V_BUMP_B.b):.4f}")

# The first interval must include 19.2/pi. See G3-BC.md for the
# signed projections and both endpoint signs of this IVT test.
r3_B = compute_R3_free(G0, c_min_B, u0_B, s_min_B.a, CW3_B_in, CW3_B_out,
                       M_hi_B, mob_in_B, mob_out_B, Del0_all)
d_B = iv.mpf('0.020')
U_B = iv.mpf('0.52')
rho_minus_B, rho_plus_B = G0['r_re0'], G0['te_hi']
b_upper_B = 1 + g3_poles.phase_drift(G0, U_B, Del0_all)
del_f_B = d_B * b_upper_B
Z_B = rho_minus_B * s_min_B
V_B = 3 * R0K_MAX * U_B / (4 * PI * G0['S'] * iv.cos(G0['al']))
_check((2 * b_upper_B).b < Z_B.a and del_f_B.b < iv.mpf('.20').a)
N1_B = rho_plus_B / Z_B ** 3
M2_B = rho_plus_B ** 2 / Z_B ** 3 + 2 * V_B * rho_plus_B / (3 * s_min_B * Z_B ** 2)
N2_B = M2_B / Z_B ** 2
leading_B = 2 * (1 - b_upper_B ** 2 / Z_B ** 2)
T2_B_ub = s_min_B * N1_B / (12 * u0_B)
T3_B_coeff = b_upper_B * s_min_B ** 2 * N2_B / (4 * u0_B ** 2)
# The compact Li_2 majorant also covers Li_3, without a zeta rescaling.
R3_B_coeff = r3_B / rho_minus_B
# Evaluate at u = 1/2 +/- .80/tau, multiplying the equation by tau.
ivt_B_margin = (iv.mpf('.80') * (leading_B - T3_B_coeff)
                - PI * s_min_B * T2_B_ub / u0_B - R3_B_coeff / u0_B)
_check(ivt_B_margin.a > 0, "G3-B endpoint signs")
_check((rho_plus_B * iv.mpf('.80') * (U_B + iv.mpf('.5'))).b < iv.log(iv.mpf(3)).a)

# The phase projection uses Im(P*z^3), including the Im(P) correction.
proj_B = (3 * Z_B ** 2 * b_upper_B - b_upper_B ** 3) / (Z_B ** 2 + b_upper_B ** 2) ** 2
L1_B = rho_plus_B * (proj_B + 2 * V_B / Z_B) / (rho_minus_B * u0_B)
L2_B = 3 * s_min_B * M2_B / (4 * PI ** 2 * rho_minus_B * u0_B ** 2)
K3_B = (rho_plus_B / (u0_B * Z_B) + 3 * del_f_B * s_min_B * M2_B / u0_B ** 2) / (2 * PI * rho_minus_B)
denom_B = (rho_plus_B * r02k_max_B * U_B
           + (PI ** 2 * b_upper_B ** 2) / (ct_min_B * 40 * u0_B * rho_minus_B))
X_min_B = 1 / denom_B
ReB1_B_ub = del_f_B * L1_B
ReB2_B_ub = (PI ** 2 / 6) * L2_B
c_lo_B = 1 - ReB1_B_ub - ReB2_B_ub - r3_B
c_hi_B = 1 + ReB1_B_ub + ReB2_B_ub + r3_B
th_core_B = iv.mpf('2.15')
th_hit_B = PI * (1 - 2 * del_f_B)
outer_curv_B = 1 + L1_B / 2 + 2 * ReB2_B_ub + r3_B
c_drop_B = (c_lo_B * th_hit_B ** 2 - outer_curv_B * (2 * PI * del_f_B) ** 2) / 2
_check(c_drop_B.a > 0 and c_lo_B.a > 0, "G3-B peak and valley bounds")
print(f"  [G3-B] IVT sign margin after scaling by tau: {ivt_B_margin.a}", flush=True)
E_pk_B, ep_pair_B = cert_E_pk_general(G0, D1, X_min_B, th_core_B, del_f_B, del_f_B, Del0_all, u0_B, s_min_B, E_higher_B, 1 / r02k_max_B, ct_min_B * iv.mpf('40.0'))
a_in_B, a_in_far_B, a_out_B, e_cap_B, _ = ep_pair_B
V_BUMP_B_full = V_BUMP_B * ((1 + iv.exp(-iv_min(iv_min(a_in_far_B, a_out_B) * PI, e_cap_B))) ** 2)
print(f"  [G3-B] r3<={float(r3_B.b):.4f}, c=[{float(c_lo_B.a):.3f},{float(c_hi_B.b):.3f}], K3<={float(K3_B.b):.4f}, drop>={float(c_drop_B.a):.3f}, X>={float(X_min_B.a):.3f}, a_in>={float(a_in_B.a):.2f}, a_out>={float(a_out_B.a):.2f}")
rat_B = certify_positivity_all_X(X_min_B, c_lo_B, c_hi_B, r3_B, K3_B, iv.mpf(0), c_drop_B, iv.mpf(0),
                                 th_core_B, th_hit_B, E_pk_B, V_BUMP_B_full, E_higher_B, "CASE G3-B (|D|=1, tau>=40)", ep_per_rad=ep_pair_B)

# ==============================================================================
# CASE G3-C: |D| = 1, tau in (0, 1.05] (5-LINE HARMONICITY + CERTIFIED v=0 SADDLE!)
# ==============================================================================
print("\n--- CASE G3-C: |D| = 1, tau in (0, 1.05] (100% ZERO-HARDCODED HARMONICITY PROOF!) ---")
tau_C = iv.mpf('1.05')
ct_min_C = CTAU2_MIN / (tau_C ** 2)       # >= 36.28
ct_tau_C = CTAU2_MIN / tau_C              # >= 38.095
kap_C_max = tau_C / ct_min_C              # <= 0.02894!
r0ck2_C_max = (tau_C ** 4) / CTAU2_MIN    # <= 0.03039!
GC = make_geom(kap_C_max)
Del0_C = GC['C_D0'] * r0ck2_C_max         # <= 0.000194!!
CW3_C_in  = CW3_free_bound(GC, D1, ct_min_C, Del0_C, GC['T_in'])
CW3_C_out = CW3_free_bound(GC, D1, ct_min_C, Del0_C, GC['T_c5'])
d_lo_C = 1 - Del0_C
# Certify lam_* in [0.75, 1.00] subset [0.05, 3.00] (since u_0 <= 0.42 < 0.50 => log(1/lam_*) <= te_hi*1.05/4 <= 0.27):
_check((GC['te_hi'] * tau_C / 4).b < iv.log(iv.mpf(20)).a)

# Certified higher-pole sum & safe 2-pole valley factor for Case G3-C (u0 <= 0.42 < 1/(2*d_hi), ct/tau >= 36.28/1.05 >= 34.5!):
E_higher_C = cert_E_higher(GC, D1, iv.mpf(0), iv.mpf('0.42'), Del0_C, ct_min_C / tau_C, ct_tau_C, ct_min_C)
V_BUMP_C = 4 * iv.exp(E_higher_C + NB_err + Y_big_err)
print(f"  [G3-C Poisson] E_higher <= {float(E_higher_C.b):.2e}, V_bump_safe <= {float(V_BUMP_C.b):.5f}")

# 1. Exact |R_3_fin| / (tau/(2*pi^2)) for ALL tau in (0, 1.05], ALL u0 in (0, 0.42] (#106 fix #2 + #5a!):
#    |P(u)|^2 >= 4*(mob_loc * tau^2 * u^2 + A_C) on T(u) <= 0.05, PLUS explicit far_T5 tail on T(u) > 0.05!
f_p_lo_C = (1 - 1 / ct_min_C) * (1 - 1 / (2 * ct_min_C))
mob_in_C  = f_p_lo_C * (GC['S'] ** 4) * GC['te_lo'] * GC['sinc_in_sq']
mob_out_C = f_p_lo_C * (GC['S'] ** 4) * GC['te_lo'] * GC['sinc_c5_sq']
A_C = (d_lo_C * PI) ** 2
_check((iv.sqrt(mob_in_C) * tau_C * iv.mpf('0.42')).b < iv.sqrt(A_C / 2).a)
# 10-bin exact Riemann upper bound on inner integral at tau = tau_C:
s_in_C = iv.mpf(0); du_in_C = iv.mpf('0.42') / 10
for k in range(10):
    ua = du_in_C * k
    s_in_C += CW3_C_in * ((PI ** 2) / 6) * (tau_C ** 2) / ((mob_in_C * ((tau_C * ua) ** 2) + A_C) ** 3) * du_in_C
# 60-bin exact Riemann upper bound on outer v in [0, v_split = sqrt(A_C/(mob_out_C*tau_C))] + exact tail v >= v_split:
v_split_C = iv.sqrt(A_C / (mob_out_C * tau_C))
s_out_C = iv.mpf(0); dv_C = v_split_C / 60
def li2_pos_ub_C(r):
    # For 0 <= r <= 1, each r^m in the series is at most r.
    if r.b <= mp.mpf('1e-18'): return (PI ** 2) * r / 6
    if r.b >= mp.mpf('0.999999'): return (PI ** 2) / 6
    s = iv.mpf(0); rk = iv.mpf(1)
    for m in range(1, 16):
        rk = rk * r
        s += rk / (m * m)
    return s + (rk * r) / (256 * (1 - r))
for k in range(60):
    va = dv_C * k
    rf = iv.exp(-GC['c_re5'] * (va ** 2))
    s_out_C += CW3_C_out * (tau_C ** iv.mpf('1.5')) * li2_pos_ub_C(rf) / ((mob_out_C * tau_C * (va ** 2) + A_C) ** 3) * dv_C
tail_out_C = CW3_C_out * ((PI ** 2) / 6) * ((tau_C ** iv.mpf('1.5')) / (8 * (A_C ** 3))) * iv.exp(-GC['c_re5'] * (v_split_C ** 2)) / (2 * GC['c_re5'] * v_split_C)
far_r5_C, _, C_W3_T5_C, _ = far_T5_helpers(GC, D1, ct_min_C, Del0_C)
far_R3_C = ((PI ** 2) / 6) * far_r5_C * C_W3_T5_C * (2 * (PI ** 2)) / ((2 * PI * d_lo_C) ** 4)
R3_C = (iv.mpf(15) / 2) * (PI ** 2) * (s_in_C + s_out_C + tail_out_C) + far_R3_C
# 2. Exact certified peak curvature on u0 in [0, 0.42]:
s_max_C = tau_C * iv.mpf('0.42') / PI
p_lo_C = mp.mpf('10'); p_hi_C = mp.mpf('0')
for i in range(20):
    ua = iv.mpf('0.42') * i / 20; ub = iv.mpf('0.42') * (i + 1) / 20
    u_i = iv.mpf([ua.a, ub.b]); s_i = iv.mpf([mp.mpf(0), (tau_C * ub / PI).b])
    val_i = (2 * u_i) / (1 + s_i ** 2) + (1 - 2 * u_i) * (1 - 3 * (s_i ** 2)) / ((1 + s_i ** 2) ** 3)
    if val_i.a < p_lo_C: p_lo_C = val_i.a
    if val_i.b > p_hi_C: p_hi_C = val_i.b
rel_B1_C, mult_B2_C = cert_B1_B2_pert(GC, D1, ct_min_C, iv.mpf(0), iv.mpf('0.42'), Del0_C, r0ck2_C_max)
_check(rel_B1_C.a > iv.mpf('.02').b and mult_B2_C.a > iv.mpf('1.05').b)
_check(GC['r_re0'].a > iv.mpf('.99996').b and GC['te_hi'].b < iv.mpf('1.00003').a
       and Del0_C.b < iv.mpf('.000194').a, "G3-C projection constants")
err_HB1_C = (1 - GC['r_re0']) + (GC['te_hi'] - 1) + rel_B1_C + 2 * Del0_C
ReB2_C = mult_B2_C * (iv.mpf(5) / (2 * (PI ** 2))) * (tau_C ** 2) * iv.mpf('0.42')
c_lo_C = iv.mpf(p_lo_C) - err_HB1_C - ReB2_C - R3_C
c_hi_C = iv.mpf(p_hi_C) + err_HB1_C + ReB2_C + R3_C
K3_C = (1 + rel_B1_C) * (3 * tau_C * iv.mpf('0.42') / (PI ** 2)) + mult_B2_C * (3 * tau_C / (2 * (PI ** 2)))

# 3. Exact Harmonicity bound on g_{1,fin}(u_0) (including exact D = -1 residue +Del0/(1-Del0) at u_0 = 0+!):
c_u = iv.mpf('1.22')
sq_g1_mis_C = (c_hi_C * GC['te_hi'] * (c_u ** 2)) / (iv.sqrt(2) * PI) + (iv.sqrt(2) * PI * GC['C_D0'] * (tau_C ** iv.mpf('2.5'))) / ((1 - Del0_C) * iv.sqrt(CTAU2_MIN))
g1_mis_C = sq_g1_mis_C ** 2

# 4. Exact CERTIFIED v = 0 saddle ratio c_v0_ratio (ZERO hardcoded 2.15!!):
#    On horizontal saddle line u = x + i*y_s (where w_s = p_0/(r_0+p_0) solves zeta_0'(i*y_s) = 0):
#      |(w_s - s_j)/(1 - s_j)| <= (1 + Del0_C)/(2*ct_min_C) =: dw_C <= 0.014!
#      => -Re zeta_0''(i*t)/(2*tau) in [te_lo*(1-dw_C)/(1+dw_C)^2, te_hi*(1+dw_C)/(1-dw_C)^2] =: [a_s_lo, a_s_hi]!
#      => -zeta_0(i*y_s) >= pi^2*(1-Del0_C)^2 / (a_s_hi * tau_C) >= 8.95!
#    On u = x + i*y_s, exact phase |phi_s(x)| <= (4/3)*pi*c*p_0*(1+w_s)*(th_c^2/(1-w_s)^2)*|x|^3:
#      Since 4*pi*c*p_0*th_c^2/(1-w_s)^2 <= (2/3)*a_s_hi * (1+dw_C) * (thc_hi * tau) * ... even cleaner:
#      (2*c*p_0*(1+w_s)*th_c^2)/(1-w_s)^2 = (2*r_0*c*th_c/(1-w_s)) * (w_s*(1+w_s)*th_c/(1-w_s)^2)
#        <= (1/(2*pi)) * 2 * (a_s_hi * tau) * (2 * kap_C / (2*pi*S_C))? Let's write EXACT identity:
#      Notice |phi_s'(x)| = 4*pi*c*p_0*(1+w_s)*sin^2(x*th_c) / ((1-w_s)^2*(1 + T_s(x)))
#        = (1+w_s)/(2*w_s) * (2*pi*c*p_0) * T_s(x)/(1+T_s(x)) <= (1+w_s) * (4*pi*c*r_0*th_c*w_s/(1-w_s)^2) * (th_c/(1-w_s)) * x^2?
#      Check: 4*pi*c*p_0*(1+w_s)/(1-w_s)^2 * th_c^2 = [4*pi*c*r_0*th_c*w_s/(1-w_s)^2] * [(p_0/(r_0*w_s))*(1+w_s)*th_c]!
#      Wait: w_s = p_0/(r_0+p_0) => p_0/(r_0*w_s) = (r_0+p_0)/r_0 = 1/(1 - w_s)!
#      And 4*pi*c*r_0*th_c*w_s/(1-w_s)^2 = 2 * a_s * tau (EXACTLY -Re zeta_0''(i*y_s)!!),
#      while th_c / (1 - w_s) <= th_c / ((1 - s_j)*(1 - dw_C)) <= kap_C_max / (2*pi * S_C * cos(al_C) * (1 - dw_C))!
#      WAIT: check th_c / (1 - s_j) <= r_1 / (S_C * cos(al_C)) <= kap_C_max / (2*pi * S_C * cos(al_C))!! YES!!
#      So |phi_s'(x)| <= 2 * (2*a_s_hi*tau) * (kap_C_max / (2*pi*S_C*cos(al_C)*(1-dw_C))) * x^2
#      => |phi_s(x)| <= (4/3) * a_s_hi * (kap_C_max / (2*pi*S_C*cos(al_C)*(1-dw_C))) * tau * |x|^3
#                    = C_phi_s * (sqrt(tau)*|x|)^3 / sqrt(tau)... wait: tau*|x|^3 = (sqrt(tau)*|x|)^3 / sqrt(tau)!
#      WAIT A SECOND! That has 1/sqrt(tau), which grows as tau -> 0? CHECK kap_C / sqrt(tau)!!
#      In Case G3-C: ct*tau^2 >= 40 => kap = tau / (r_0*ct) <= tau^3 / 40!!
#      SO kap / sqrt(tau) <= tau^{2.5} / 40 <= 1.05^{2.5} / 40 <= 0.0283!! (SHRINKS AS tau^{2.5} -> 0!!)
dw_C = (1 + Del0_C) / (2 * ct_min_C)
a_s_lo = GC['te_lo'] * (1 - dw_C) / ((1 + dw_C) ** 2)
a_s_hi = GC['te_hi'] * (1 + dw_C) / ((1 - dw_C) ** 2)
exp_s_lo = (PI ** 2) * ((1 - Del0_C) ** 2) / (a_s_hi * tau_C)  # >= 8.9!
_check(exp_s_lo.a > mp.mpf('8.5'))
# Lower bound on I_1 / (sqrt(pi/tau)*e^{zeta_0(iy_s)}): integrate over |sqrt(tau)*x| <= X_s = 2.0:
X_s = iv.mpf('2.0')
kap_over_sqtau = (tau_C ** iv.mpf('2.5')) / CTAU2_MIN
phi_s_max = (iv.mpf(4) / 3) * a_s_hi * (kap_over_sqtau / (2 * PI * GC['S'] * iv.cos(GC['al']) * (1 - dw_C))) * (X_s ** 3)
_check(phi_s_max.b < mp.mpf('0.10'))
# Lower bound on int_{-2}^{2} e^{-a_s_hi*t^2} dt via 40-bin Riemann sum:
I1_core = iv.mpf(0)
N_s = 40; dt_s = X_s / N_s
for j in range(N_s):
    tb_s = dt_s * (j + 1)
    I1_core += 2 * iv.exp(-a_s_hi * (tb_s ** 2)) * dt_s
# Tail |t| > X_s: modulus <= e^{-c_re5_s * t^2} where c_re5_s = a_s_lo * sinc_2c5 / (1 + T_c5), plus far-x tail T_s(x) > 0.05:
c_re5_s = a_s_lo * GC['sinc_2c5'] / (1 + GC['T_c5'])
n_lo_C = iv.mpf(max(N_G3.a, GC['n_min'].a))
far_s_err_C = n_lo_C * (iv.mpf('1.05') ** (-n_lo_C / 2))
_check(far_s_err_C.b < mp.mpf('1e-12'))
I1_tail = 2 * iv.exp(-c_re5_s * (X_s ** 2)) / (2 * c_re5_s * X_s) + far_s_err_C
c_I1_lo = (iv.cos(phi_s_max) * I1_core - I1_tail) / iv.sqrt(PI)
_check(c_I1_lo.a > mp.mpf('0.80'))
# Upper bound on sum_{m >= 2} |I_m| / (sqrt(pi/tau)*e^{zeta_0(iy_s)}):
rho_I = (1 / (iv.sqrt(2 * c_re5_s) * c_I1_lo) + far_s_err_C) * iv.exp(-exp_s_lo) / (1 - iv.exp(-exp_s_lo))
c_v0_ratio = 2 * (1 + iv.mpf('0.5') * rho_I) / (1 - rho_I)
_check(c_v0_ratio.b < mp.mpf('2.05'))

# Exact proof of g_{1,fin}(0.42) > 0 for ALL tau in (0, 1.05] (#96 fix #3!):
#   u_0 := max(u_*, u_floor) where g_{1,fin}(u_*) = 0 (if g_{1,fin}(u_floor) < 0, else u_floor).
#   Since exp_s_lo >= 8.5 > 2.5, tau^{-5/2}*exp(-E_s/tau) is strictly increasing on (0, tau_C], so
#   -g_{1,fin}(0+) / tau^2 <= C_D0*tau_C^2/((1-Del0_C)*40) + (1+rho_I)*(sqrt(pi/c_re5_s)*tau_C^{-2.5} + far_s_err_C*tau_C^{-2})*exp(-exp_s_lo)
#                          <  c_lo_C * r_re0 * 0.42^2 / (2*pi^2) <= (g_{1,fin}(0.42) - g_{1,fin}(0+)) / tau^2,
#   certifying u_* < 0.42, hence u_0 in [u_floor, 0.42] AND g_{1,fin}(u_0) >= 0 (with g_{1,fin}(u_0) = 0 whenever u_0 > u_floor)!
_check(exp_s_lo.a > mp.mpf('2.5'))
g1_042_gain_div_t2 = c_lo_C * GC['r_re0'] * (iv.mpf('0.42') ** 2) / (2 * (PI ** 2))
neg_g1_0_div_t2_ub = (GC['C_D0'] * (tau_C ** 2) / ((1 - Del0_C) * CTAU2_MIN)
                      + (1 + rho_I) * (iv.sqrt(PI / c_re5_s) * (tau_C ** (-iv.mpf('2.5'))) + far_s_err_C / (tau_C ** 2)) * iv.exp(-exp_s_lo))
_check((g1_042_gain_div_t2.a > neg_g1_0_div_t2_ub.b), (f"g1(0.42) > 0 failed: {g1_042_gain_div_t2} vs {neg_g1_0_div_t2_ub}"))

# Post-hit drop from the exact axial residue, with g1(u0) >= 0 (G3-VALLEY.md).
B_C, b_C, _, _, _ = g3_poles.valley_coefficients(GC, tau_C, iv.mpf('0.42'), ct_min_C, Del0_C)
dtu2_C = iv_min(ct_tau_C * iv.mpf('0.42') ** 2, c_u ** 2 * iv.sqrt(CTAU2_MIN) / tau_C ** iv.mpf('1.5'))
_check(dtu2_C.a > 0)
res_drop_C = 2 * GC['C_D0'] * tau_C ** 2 / (b_C * dtu2_C)
c_drop_tau_u02 = B_C * GC['r_re0'] - res_drop_C
_check((c_drop_tau_u02.a > mp.mpf('0.60')), (f"c_drop_tau_u02 too small: {c_drop_tau_u02}"))

drop_floor_C = c_drop_tau_u02 * ct_tau_C * (iv.mpf('0.42') ** 2)
sqrt_drop_C = c_drop_tau_u02 * (c_u ** 2) * PI * iv.sqrt(2) / tau_C

# 5. Exact Sub-Lemma G3.3 Poisson peak error E_pk_C accounting for ALL 4 m = 1 boundary poles (2 inner y>0 + 2 outer y<0)!
#    Peak core uses f_core = 1.42 => th_core(u_0) = 1.42*pi*u_0 <= 1.874 (for u_0 = 0.42), leaving Del_th >= 0.58*pi*u_0!
#    For any t in [0, th_use] with ratio gamma = t/th_use in [0, 1], since th_use <= f_core*pi*u_0, we have t <= (gamma*f_core)*pi*u_0,
#    giving an exact angle-dependent bound E_pk_C_at(gamma) (far inner pole at distance >= th_hit uses gamma=0; near inner pole uses gamma)!
f_core_C = iv.mpf('1.42')
th_core_Cmax = f_core_C * PI * iv.mpf('0.42')  # = 1.8736 < th_hit(0.42) = 2.6389
inner_hi_C = 1 + g3_poles.phase_drift(GC, iv.mpf('0.42'), Del0_C)
outer_hi_C = 1 + g3_poles.phase_drift(GC, iv.mpf('0.42') * iv.sqrt(iv.mpf('1.70')), Del0_C)
strip_C = g3_poles.strip_curvature()
_check((2 * GC['c_rein'] * tau_C * iv.mpf('0.42')).b < (2 * PI * inner_hi_C).a)
def ep_in_C_for_f(f_eff):
    th_eff = f_eff * PI * iv.mpf('0.42')
    d_st1 = (2 * PI * iv.mpf('0.42') * (1 - Del0_C) - th_eff) / (2 * PI * inner_hi_C + 2 * g3_poles.inner_vertical(GC, ct_min_C) * tau_C * iv.mpf('0.42'))
    ep1 = GC['c_rein'] * ct_tau_C * (2 * iv.mpf('0.42') * d_st1 - d_st1 ** 2) / inner_hi_C
    rho = ((2 - f_eff) * PI - 2 * PI * Del0_C) / (2 * PI * inner_hi_C + 2 * g3_poles.inner_vertical(GC, ct_min_C) * tau_C * iv.mpf('0.42'))
    _check(rho.a > 0 and rho.b < 1)
    ep2 = GC['c_rein'] * (2 * rho - rho ** 2) * (c_u ** 2) * iv.sqrt(CTAU2_MIN) / ((tau_C ** iv.mpf('1.5')) * inner_hi_C)
    return iv_min(ep1, ep2)
ep_C1_out = solve_out_neg_E(GC, D1, iv.mpf('0.42'), iv.mpf('0.42'), Del0_C, ct_min_C / tau_C, ct_tau_C, ct_min_C, PI - th_core_Cmax)
_check((2 * PI * outer_hi_C * (iv.sqrt(iv.mpf('1.70')) - 1) + iv.mpf('0.35')).b < ((1 / iv.mpf('0.42') - f_core_C) * PI).a)
ep_C2_out = GC['c_re5'] * iv.mpf('0.70') * (c_u ** 2) * iv.sqrt(CTAU2_MIN) / ((tau_C ** iv.mpf('1.5')) * iv.mpf('1.02') * outer_hi_C)
# Explicit 50-digit iv certification of ALL 3 constants (T_c5, 1.02, 0.35) + u*th_c <= 0.080 in ep_C2_out (#96 fix #4 + #106 fix #5!):
_check((GC['gam'] * (iv.mpf('0.42') ** 2) * iv.mpf('1.70')).b < GC['T_c5'].a)
_check((iv.sqrt(iv.mpf('1.70')) * iv.mpf('0.42') * GC['thc_hi']).b <= mp.mpf('0.080'))
_check((1 + strip_C * ep_C2_out / (4 * (PI ** 2) * outer_hi_C * (ct_min_C / tau_C))).b <= mp.mpf('1.02'))
_check((GC['te_hi'] * iv.sqrt(iv.mpf('1.70')) * ep_C2_out / (PI * (ct_min_C / tau_C))
        + strip_C * (ep_C2_out ** 2) * (tau_C ** iv.mpf('5.25')) / (4 * (PI ** 2) * c_u * (CTAU2_MIN ** iv.mpf('1.75')))).b <= mp.mpf('0.35'))
ep_C_in   = ep_in_C_for_f(f_core_C)
ep_C_in_0 = ep_in_C_for_f(iv.mpf(0))
ep_C_out  = iv_min(ep_C1_out, ep_C2_out)
def E_pk_C_at_ratio(gamma_iv):
    g_hi = iv_min_hi(iv.mpf(1), iv.mpf(gamma_iv.b))
    e_near = ep_in_C_for_f(g_hi * f_core_C)
    return -iv.log(1 - iv.exp(-e_near)) - iv.log(1 - iv.exp(-ep_C_in_0)) - 2 * iv.log(1 - iv.exp(-ep_C_out)) + E_higher_C + NB_err + Y_big_err
E_pk_C = E_pk_C_at_ratio(iv.mpf(1))
# Opposite-half-plane valley poles at distance >= pi (using u0_lo = 0):
ep_C_opp = solve_out_neg_E(GC, D1, iv.mpf('0.0'), iv.mpf('0.42'), Del0_C, ct_min_C / tau_C, ct_tau_C, ct_min_C, PI)
ep_C_opp = iv_min(ep_C_opp, PI * (PI - 2 * PI * inner_hi_C * iv.mpf('0.42')) * (ct_min_C / tau_C) / (strip_C * iv.mpf('0.42')))
_check(ep_C_opp.a > 0)
V_BUMP_C_full = V_BUMP_C * ((1 + iv.exp(-ep_C_opp)) ** 2)
ep_C = iv_min(ep_C_in, ep_C_out)
Z_core_C2 = f_core_C * iv.sqrt(iv.mpf('0.5') * (c_u ** 2) * iv.sqrt(CTAU2_MIN) / (tau_C ** iv.mpf('1.5')))
_check(Z_core_C2.a > mp.mpf('2.50'))

X_min_C = ct_tau_C / (2 * (PI ** 2))
print(f"  [G3-C] Del0<={float(Del0_C.b):.5f}, R3<={float(R3_C.b):.4f}, c=[{float(c_lo_C.a):.3f},{float(c_hi_C.b):.3f}], g1_mis<={float(g1_mis_C.b):.4f}")
print(f"         v=0 saddle: exp_s>={float(exp_s_lo.a):.2f}, c_I1>={float(c_I1_lo.a):.3f}, c_v0_ratio<={float(c_v0_ratio.b):.5f}!!")
print(f"         drop >= {float(c_drop_tau_u02.a):.3f}*tau*u0^2 => floor>={float(drop_floor_C.a):.2f}, sqrt_drop>={float(sqrt_drop_C.a):.2f}*sqrt(X), ep_in>={float(ep_C_in.a):.2f} (ep0>={float(ep_C_in_0.a):.2f}), ep_out>={float(ep_C_out.a):.2f}, Z_core>={float(Z_core_C2.a):.2f}")
z_core_coeff_C = f_core_C * (c_u / iv.sqrt(2)) * ((2 * (PI ** 2)) ** iv.mpf('0.25')) / iv.sqrt(tau_C)
rat_C = certify_positivity_all_X(X_min_C, c_lo_C, c_hi_C, R3_C, K3_C, g1_mis_C, iv.mpf(0), drop_floor_C,
                                 th_core_Cmax, th_core_Cmax, E_pk_C, V_BUMP_C_full, E_higher_C,
                                 "CASE G3-C (|D|=1, tau<=1.05)", sqrt_drop=sqrt_drop_C, z_core_coeff=z_core_coeff_C,
                                 E_pk_at_ratio=E_pk_C_at_ratio)

print("\n==========================================================================")
print(f"Cases G3-A1, G3-A2, G3-B and G3-C passed the 50-digit interval checks.")
print(f"  Margins: A1 >= {rat_A1:+.5f}, A2 >= {rat_A2:+.5f}, B >= {rat_B:+.5f}, C >= {rat_C:+.5f}")
print(f"  Elapsed: {time.time() - t0:.2f}s")
print("==========================================================================")
