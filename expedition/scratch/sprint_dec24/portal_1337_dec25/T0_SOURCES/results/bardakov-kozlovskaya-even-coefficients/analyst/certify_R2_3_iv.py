"""Interval bounds for sub-regime 2C.

See REGIME2_DERIVATIONS.md, Section 2, for the finite-grid comparison,
the sector expansion, the negative-binomial bounds and the error terms.
"""

import mpmath as mp
from mpmath import iv


def _check(cond, msg=""):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}" if msg else "VERIFICATION FAILED")


iv.dps = 50
print('Numerical summaries are rounded. Directed tests use interval endpoints.')
mp.mp.dps = 50
PI = iv.pi
C2 = iv.mpf('0.90')

print("==========================================================================")
print("50-DIGIT mpmath.iv CERTIFICATION OF LEMMA R2.3 (c*q*kap <= 0.90)")
print("==========================================================================")

# ------------------------------------------------------------------------------
# STEP 1: AUTOMATIC SHARP GEOMETRIC BOUNDS IN c*q*kap <= 0.90
# ------------------------------------------------------------------------------
kap_max_all = C2 / 2   # 0.45 (q = 1, c >= 2)
kap_max_q2  = C2 / 4   # 0.225 (q >= 2, c >= 2)
alpha_all = iv.mpf('0.07169')
_check((iv.sin(alpha_all) - kap_max_all / (2 * PI)).a > 0)
alpha_q2 = iv.mpf('0.03583')
_check((iv.sin(alpha_q2) - kap_max_q2 / (2 * PI)).a > 0)

S_all = iv.sin(alpha_all) / alpha_all
S_q2  = iv.sin(alpha_q2) / alpha_q2
n_min_q1 = 24 * (PI ** 2) * (S_all ** 2) / kap_max_all
n_min_q2 = 15 * (PI ** 2) * (S_q2 ** 2) / kap_max_q2
n_min = iv.mpf(min(n_min_q1.a, n_min_q2.a))
_check(n_min_q1.a > 525 and n_min_q2.a > 657)
Rz_Ry_2C = iv.exp(-PI * iv.cos(alpha_all / 2) / iv.sin(alpha_all / 2))

print(f"[Step 1] alpha_all <= {float(alpha_all.b):.5f}, alpha_q2 <= {float(alpha_q2.b):.5f}")
print(f"         n_min(q=1) >= {float(n_min_q1.a):.1f}, n_min(q>=2) >= {float(n_min_q2.a):.1f} | R_z/R_y <= {float(Rz_Ry_2C.b):.3e}")

# ------------------------------------------------------------------------------
# STEP 2: EXACT ZERO-EXTERIOR-ROOT BOUND W_0 < W_max AND H_q >= g / (1 + W_max)
# ------------------------------------------------------------------------------
def certify_W_max(alpha_b, W_try):
    gam_u = 1 / (iv.cos(alpha_b) ** 2)
    a_u = gam_u * C2
    L_alt = 120
    alt_s = sum(((-1) ** (l - 1)) * (W_try ** l) / iv.sqrt(l) for l in range(1, L_alt + 1))
    alt_e = (W_try ** (L_alt + 1)) / iv.sqrt(L_alt + 1)
    I_m = iv.sqrt(PI / a_u) * (alt_s + iv.mpf([-alt_e.b, alt_e.b]))
    y_sh = iv.mpf('0.80')
    ay2 = a_u * (y_sh ** 2)
    # Explicit strip pole-free check on |Im z| <= y_sh:
    _check((W_try * iv.exp(ay2 - (PI ** 2) / (4 * ay2))).b < iv.mpf("0.1").a)
    r_far = W_try * iv.exp(ay2 - (PI ** 2) / (9 * ay2))
    _check(r_far.b < iv.mpf("0.5").a)
    d_min = iv.mpf(min((iv.sqrt(3) / 2).a, (1 - r_far).a))
    e_p = iv.exp(-4 * PI * y_sh)
    j_err = (W_try * iv.exp(ay2) / d_min) * iv.sqrt(PI / a_u) * (2 * e_p / (1 - e_p))
    x_tr = PI / (2 * alpha_b)
    t_err = 2 * iv.exp(-a_u * (x_tr ** 2)) / (1 - iv.exp(-a_u * x_tr))
    S_lo = I_m - j_err - t_err
    _check(S_lo.a > 1, f"W_try={W_try} failed, S_lo={S_lo}")
    return S_lo, gam_u

W_max_all = iv.mpf('0.836')
W_max_q2  = iv.mpf('0.832')
S_lo_all, gam_up_all = certify_W_max(alpha_all, W_max_all)
S_lo_q2,  gam_up_q2  = certify_W_max(alpha_q2,  W_max_q2)
H_per_g = 1 / (1 + W_max_all)
print(f"[Step 2] ALL q>=1: W_0 < {float(W_max_all.b):.3f} (S_lo >= {float(S_lo_all.a):.6f} > 1)")
print(f"         q >= 2:   W_0 < {float(W_max_q2.b):.3f} (S_lo >= {float(S_lo_q2.a):.6f} > 1)")
print(f"         1-line curvature bound: H_q >= {float(H_per_g.a):.5f} * g >= 0.5446!")
_check(H_per_g.a > iv.mpf("0.54466").b)

# ------------------------------------------------------------------------------
# STEP 3: 3-LINE POLYA-SZEGO POSITIVE-ROOT THEOREM (ALL H >= 0.544)
# ------------------------------------------------------------------------------
H_split = iv.mpf('5.0')
C_th = iv.mpf('2.5')
th0_max = (C_th / H_split) ** (iv.mpf(1) / 3)
u0 = th0_max / 2
phi_max = (C_th / 6) / (iv.cos(u0) ** 2)
cos_phi = iv.cos(phi_max)
a_lo = iv.mpf('0.5') / iv.cos(u0)
Ht2_min = (C_th ** (iv.mpf(2) / 3)) * (H_split ** (iv.mpf(1) / 3))
z_sq_min = a_lo * Ht2_min
erf_lo = 1 - iv.exp(-z_sq_min) / (iv.sqrt(PI) * iv.sqrt(z_sq_min))
sH_main = (cos_phi / (2 * iv.sqrt(PI * a_lo))) * erf_lo
sH_tail1 = (PI / (8 * iv.sqrt(Ht2_min))) * iv.exp(-4 * Ht2_min / (PI ** 2))
sH_tail2 = iv.mpf('0.5') * iv.sqrt(H_split) * iv.exp(-H_split)
sH_L = sH_main - sH_tail1 - sH_tail2
sH_U = iv.sqrt(PI) / 4 + sH_tail2
_check(th0_max.b < (PI / 2).a and phi_max.b < (PI / 2).a and erf_lo.a > 0)
rat_ge5 = sH_L / sH_U

# The trial cutoff selects the cells. All phase tests below use intervals.
N_H = 150; N_t = 120
Hs = [iv.mpf('0.544') + (H_split - iv.mpf('0.544')) * k / N_H for k in range(N_H + 1)]
min_rat_box = 1e9
for k in range(N_H):
    Ha = iv.mpf(Hs[k].a); Hb = iv.mpf(Hs[k + 1].b)
    # Solve 2*Hb*(2*tan(t/2) - t) = pi/2 by bisection for tightest th_cut:
    lo_t, hi_t = 0.0, 2.8
    for _ in range(30):
        mt = 0.5 * (lo_t + hi_t)
        if 2.0 * float(Hb.b) * (2.0 * float(mp.tan(mt / 2)) - mt) < float(mp.pi / 2) - 1e-4:
            lo_t = mt
        else:
            hi_t = mt
    th_cut = iv.mpf(str(round(lo_t, 5)))
    _check(th_cut.a > 0 and th_cut.b < PI.a)
    pos_sum = iv.mpf(0); dt1 = th_cut / N_t
    for i in range(N_t):
        t_iv = iv.mpf([(dt1 * i).a, (dt1 * (i + 1)).b])
        ph_iv = 2 * Hb * (2 * iv.tan(t_iv / 2) - t_iv)
        if ph_iv.b < (PI / 2).a:
            pos_sum += iv.mpf(((iv.cos(t_iv / 2) ** (4 * Hb)) * iv.cos(ph_iv)).a) * dt1
        else:
            pos_sum -= iv.mpf((iv.exp(-2 * Ha * (iv.sin(t_iv / 2) ** 2))).b) * dt1
    neg_sum = iv.mpf(0); dt2 = (PI - th_cut) / N_t
    for i in range(N_t):
        t_iv = iv.mpf([(th_cut + dt2 * i).a, (th_cut + dt2 * (i + 1)).b])
        neg_sum += iv.mpf((iv.exp(-2 * Ha * (iv.sin(t_iv / 2) ** 2))).b) * dt2
    u_sum = iv.mpf(0); dt3 = PI / N_t
    for i in range(N_t):
        t_iv = iv.mpf([(dt3 * i).a, (dt3 * (i + 1)).b])
        u_sum += iv.mpf((iv.exp(-2 * Ha * (iv.sin(t_iv / 2) ** 2))).b) * dt3
    _check(u_sum.a > 0)
    rat_box = (pos_sum - neg_sum) / u_sum
    if rat_box.a < min_rat_box: min_rat_box = rat_box.a

rat_main_cert = min(min_rat_box, rat_ge5.a)
print(f"[Step 3] Polya-Szego rat_main: H >= 5.0 => {float(rat_ge5.a):.5f}; H in [0.544, 5.0] => {float(min_rat_box):.5f}")
print(f"         GLOBAL CERTIFIED rat_main(H) >= {float(rat_main_cert):.5f} for ALL H >= 0.544!")
_check(iv.mpf(rat_main_cert).a > iv.mpf("0.4738").b)

# ------------------------------------------------------------------------------
# STEP 4: TIGHT NEGATIVE-BINOMIAL KL BOUND ON |R_{non-q}| (q >= 2, c*q*kap <= 0.90)
# ------------------------------------------------------------------------------
# The maximum of x^(-3/2) W^x exp(-B/x) is obtained by clamping
# its positive stationary point to [xa,xb]. At zero the limit is zero.

def max_f_on_interval(W, B, xa, xb):
    _check(B.a > 0 and W.a > 0 and W.b < 1 and xa.a >= 0 and xa.b < xb.a)

    mlw = -iv.log(W)
    xp = (iv.sqrt(iv.mpf('2.25') + 4 * B * mlw) - iv.mpf('1.5')) / (2 * mlw)
    _check(xp.a > 0)
    if xp.b <= xa.a:
        xc = xa
    elif xp.a >= xb.b:
        xc = xb
    else:
        # xp overlaps [xa, xb]: evaluate f on the tiny interval [max(xa, xp.a), min(xb, xp.b)]
        xc = iv.mpf([max(xa.a, xp.a), min(xb.b, xp.b)])
    _check(xc.a > 0)
    return (xc ** (iv.mpf(-3) / 2)) * (W ** xc) * iv.exp(-B / xc)

C_sh_q2 = (iv.mpf(49) / 96) / (1 - (iv.mpf(49) / 96) * (alpha_q2 ** 2))
K_drift = C_sh_q2 * (C2 ** 2) / (4 * (PI ** 2) * (S_q2 ** 3)) # q^2 * delta_shift <= K_drift / (g^2 * q^2) <= 0.0105 / (g^2 * q^2)
gam_lo_q2 = (iv.sin(alpha_q2 / 4) / (alpha_q2 / 4)) * (iv.cos(alpha_q2) ** 2)
sinc_h_q2 = iv.sin(alpha_q2 / 2) / (alpha_q2 / 2)
C_pref = iv.sqrt(PI / sinc_h_q2)

# Section 2.4. Each residue occurs once on either side after relabeling.
# Maximize over the entire block, including the limit x -> 0 for l = 0.
_check((3 * iv.exp(-iv.mpf("0.6"))).b < 2)
_check(((iv.mpf(2) ** 656) * iv.exp(-iv.mpf(657)/2)).a > iv.sqrt(2 * PI * 657).b)
_check((iv.log(2) - iv.mpf("0.5") - 1 / iv.mpf(1314)).a > 0)

R_nonq_bound = iv.mpf(0)
W_q = W_max_q2
e_iv = iv.exp(1)

for l in range(0, 48):
    xa = iv.mpf(l)
    xb = iv.mpf(l + 1)
    eps_l = (l + 1) * K_drift / 4  # since q >= 2 => q^2 >= 4!
    _check(eps_l.b < iv.mpf("0.13").a)

    # Exact A_r lower bound on block l: A_r >= 4 * gam_lo_q2 * pi^2 / ((l+1) * C2)
    A_r_min = 4 * gam_lo_q2 * (PI ** 2) / (xb * C2)
    _check(A_r_min.a > C2.b)
    # At the first integer on the left the prefactor is at most
    # T_r / floor(T_r) <= (2*l+2)/(2*l+1), since r >= 2*l+1.

    pref_L0 = iv.mpf('2.0') if l == 0 else (iv.mpf(2 * l + 2) / (2 * l + 1))
    pref_L_far = iv.mpf('2.0') if l == 0 else (iv.mpf(2 * l + 2) / (2 * l + 1))
    # The last term of tail_L covers the zero-index mass.
    _check((A_r_min * ((iv.mpf(l + 1)) ** 2)).a > 40)

    tail_L = 2 * iv.exp(-A_r_min) / (1 - iv.exp(-3 * A_r_min)) + 2 * iv.exp(-A_r_min * (iv.mpf(l + 1) ** 2))
    tail_R = iv.exp(-A_r_min / 2) / (1 - iv.exp(-A_r_min / 2))

    F_R = (iv.mpf(9) / 14) if l == 0 else (iv.mpf(4 * l + 2) / (4 * l + 3))
    M_L = gam_lo_q2 * (PI ** 2) * ((1 - eps_l) ** 2)
    M_R = F_R * M_L

    # The drift is nonnegative and less than one lattice spacing.
    # Only right distances require the factor (1 - eps_l).

    M_L_exact = gam_lo_q2 * (PI ** 2) # Left dist >= k/q with ZERO eps_l loss!!

    def phi_side(M_side, k_val):
        if (2 * M_side * (k_val ** 2) / xb).a >= C2.b:
            return (1 / iv.sqrt(C2)) * max_f_on_interval(W_q, M_side * (k_val ** 2) / C2, xa, xb)
        else:
            _check(xa.a > 0)
            return (1 / iv.sqrt(2 * e_iv * M_side)) * (W_q ** xa) / (k_val * xa)

    # k = 1 (weight 1 each for Left and Right!!):
    t_L1 = (pref_L0 + tail_L) * phi_side(M_L_exact, 1)
    t_R1 = (iv.mpf('1.0') + tail_R) * phi_side(M_R, 1)
    # k >= 2 uses an extra factor of two for slack.
    t_L2 = 2 * (pref_L_far + tail_L) * phi_side(M_L_exact, 2)
    t_R2 = 2 * (iv.mpf('1.0') + tail_R) * phi_side(M_R, 2)
    # k >= 3 (weight 2 each):
    _check((2 * M_R * 9 / xb).a >= C2.b and M_L_exact.a > M_R.b)
    t_L3 = 2 * (pref_L_far + tail_L) * (1 / iv.sqrt(C2)) * max_f_on_interval(W_q, M_L_exact * 9 / C2, xa, xb) / (1 - iv.exp(-7 * M_L_exact / (xb * C2)))
    t_R3 = 2 * (iv.mpf('1.0') + tail_R) * (1 / iv.sqrt(C2)) * max_f_on_interval(W_q, M_R * 9 / C2, xa, xb) / (1 - iv.exp(-7 * M_R / (xb * C2)))

    term_l = C_pref * (t_L1 + t_R1 + t_L2 + t_R2 + t_L3 + t_R3)
    R_nonq_bound += term_l
    if l <= 5 or l in [10, 15, 25, 47]:
        print(f"    l={l:2d}: term_l <= {float(term_l.b):.6f}")

# Tail A uses the drift bound and a Gaussian sum. Tail B uses the saddle equation.
# Note: drift threshold L_drift = 12 * g^2 * q^2 >= 48 (for all q >= 2, g >= 1)!
eps_drift = 12 * K_drift
M0_tail = (iv.mpf(6) / 7) * gam_lo_q2 * (PI ** 2) * ((1 - eps_drift) ** 2)
A_r_drift = gam_lo_q2 * (PI ** 2) / (12 * C2)
_check(eps_drift.b < iv.mpf("0.13").a and A_r_drift.a > C2.b)
mult_LR_drift = iv.mpf('3.0') + iv.exp(-A_r_drift / 2) / (1 - iv.exp(-A_r_drift / 2)) + 2 * iv.exp(-A_r_drift) / (1 - iv.exp(-3 * A_r_drift)) + 2 * iv.exp(-A_r_drift * (iv.mpf(48) ** 2))
tail_A = 2 * C_pref * mult_LR_drift * iv.sqrt(PI / (4 * M0_tail)) * (W_q ** 48) / (48 * (1 - W_q))
tail_B = ((1 + W_q) / (24 * (-iv.log(W_q)) * (W_q ** 2))) * (W_q ** 48)
R_nonq_bound += tail_A + tail_B
print(f"    tail_A <= {float(tail_A.b):.6f}, tail_B <= {float(tail_B.b):.6f}")
print(f"[Step 4] TOTAL CERTIFIED |R_nonq| <= {float(R_nonq_bound.b):.6f} (ALL q >= 2, g >= 1, c*q*kap <= 0.90)!")

# ------------------------------------------------------------------------------
# STEP 5: TIGHT CONJUGATE-PAIR QUADRATIC PHASE ERROR E_phase (ALL q >= 1, g >= 1)
# ------------------------------------------------------------------------------
# Using EXACT identity x / (1 - x)^2 = sum_{m=1}^inf m * x^m!
# When x_k <= W_max * exp(-a_g * u_k^2):
#   (1/c) sum_k (x_k / (1 - x_k)^2) * u_k^{2p}
#     <= sum_{m=1}^inf m * W_max^m * [ I_p / (m * a_g)^{p+1/2} + (2/c) * M_p / (m * a_g)^p ]
#     = Li_{p - 1/2}(W_max) * I_p / a_g^{p+1/2} + (2/c) * Li_{p - 1}(W_max) * M_p / a_g^p !!
# Compute Li_s(W) rigorously in 50-digit mpmath.iv for s in {0, 0.5, 1, 1.5, 2, 2.5}:
def polylog_iv(s, W):
    # Sum m = 1..250 + tail bound W^{251} / (251^s * (1 - W))
    M_cut = 250
    tot = sum((W ** m) / (iv.mpf(m) ** s) for m in range(1, M_cut + 1))
    tail = (W ** (M_cut + 1)) / ((iv.mpf(M_cut + 1) ** s) * (1 - W))
    return tot + iv.mpf([0, tail.b])

# Section 2.5. Insert the applicable lower bounds for j/c and d=c/q.

def cert_E_phase_case(alpha_b, S_b, W_b, n_min_b, j_over_c_min, inv_gq4_max, inv_g2q5_max, inv_g2q4_max, label):
    C_sh_b = (iv.mpf(49) / 96) / (1 - (iv.mpf(49) / 96) * (alpha_b ** 2))
    gam_up_b = 1 / (iv.cos(alpha_b) ** 2)
    sinc_q_b = iv.sin(alpha_b / 4) / (alpha_b / 4)
    gam_lo_b = sinc_q_b * (iv.cos(alpha_b) ** 2)

    # The linear drift and cubic phase coefficients after extracting
    # (c*q*kap)^2/(d*q^2) from the phase.

    K_B1 = C_sh_b / (2 * PI * (S_b ** 4) * j_over_c_min)
    K_B3 = (iv.mpf(4) / 3) * gam_up_b / (2 * PI * (S_b ** 2) * j_over_c_min * sinc_q_b * iv.cos(alpha_b))

    U0_num = iv.mpf('9.0')
    eta_U0 = U0_num / (S_b * iv.sqrt(n_min_b))
    v_U0 = (2 / n_min_b) * gam_up_b * (U0_num ** 2)
    gam_g = (iv.log(1 + v_U0) / v_U0) * ((iv.sin(eta_U0 / 2) / (eta_U0 / 2)) ** 2) * gam_lo_b
    ag = gam_g * C2

    I_vals = {1: iv.sqrt(PI) / 2, 2: 3 * iv.sqrt(PI) / 4, 3: 15 * iv.sqrt(PI) / 8}
    M_vals = {1: (1 / e_iv), 2: (2 / e_iv) ** 2, 3: (3 / e_iv) ** 3}
    def mom_b(p):
        Li_int = polylog_iv(iv.mpf(p) - iv.mpf('0.5'), W_b)
        Li_dsc = polylog_iv(iv.mpf(p - 1), W_b) if p >= 2 else W_b / (1 - W_b)
        t_int = inv_gq4_max * (C2 ** 4) * Li_int * I_vals[p] / (ag ** (p + iv.mpf('0.5')))
        t_dsc = 2 * inv_g2q5_max * (C2 ** 4) * Li_dsc * M_vals[p] / (ag ** p)
        return t_int + t_dsc

    # Reflection in the log series gives the quadratic bound on the
    # entire grid. Keep a conservative extra factor >= 1 computed
    # with the pointwise moment estimates in the inner region.

    def pt_mom_b(p):
        Li_dsc = polylog_iv(iv.mpf(p - 1), W_b) if p >= 2 else W_b / (1 - W_b)
        return inv_g2q4_max * (C2 ** 4) * Li_dsc * M_vals[p] / (ag ** p)
    Delta_max = (K_B1 ** 2) * pt_mom_b(1) + 2 * K_B1 * K_B3 * pt_mom_b(2) + (K_B3 ** 2) * pt_mom_b(3)
    _check(Delta_max.a >= 0 and Delta_max.b < iv.mpf("0.05").a)
    log_fac = 1 / (1 - Delta_max)
    Ep_main = iv.mpf('0.5') * (
        (K_B1 ** 2) * mom_b(1) + 2 * K_B1 * K_B3 * mom_b(2) + (K_B3 ** 2) * mom_b(3)
    )
    # Tail |u_k| > U0_num / sqrt(tau_q):
    M_t = n_min_b / 2
    _check(eta_U0.b < PI.a and M_t.a > 4)
    b_t = (4 / (PI ** 2)) * gam_lo_b
    def t_mom(p):
        base_d = (1 + b_t * (U0_num ** 2) / M_t) ** (-(M_t - p - 1))
        val_int = 2 * ((M_t / b_t) ** p) * (M_t / (2 * b_t * U0_num * (M_t - p - 1))) * base_d
        val_pt = 2 * ((M_t / b_t) ** p) * ((1 + b_t * (U0_num ** 2) / M_t) ** (-(M_t - p)))
        return inv_gq4_max * (C2 ** 4) * (val_int / (C2 ** (p + iv.mpf('0.5'))) + val_pt / (C2 ** p))
    Ep_tail = (W_b / (2 * ((1 - W_b) ** 2))) * (
        (K_B1 ** 2) * t_mom(1) + 2 * K_B1 * K_B3 * t_mom(2) + (K_B3 ** 2) * t_mom(3)
    )
    Ep = log_fac * (Ep_main + Ep_tail)
    print(f"  [{label}] K_B1<={float(K_B1.b):.4f}, K_B3<={float(K_B3.b):.4f}, Delta_max<={float(Delta_max.b):.5f} => E_phase <= {float(Ep.b):.6f} (tail={float(Ep_tail.b):.2e})")
    return Ep

print("\n[Step 5] Conjugate-pair quadratic phase error:")
# Case q = 1 (g = c >= 2, j >= 2c => j/c >= 2, 1/(g*q^4) <= 1/2, 1/(g^2*q^5) <= 1/4, 1/(g^2*q^4) <= 1/4, R_nonq == 0!):
E_phase_q1 = cert_E_phase_case(alpha_all, S_all, W_max_all, n_min_q1, iv.mpf(2), iv.mpf('0.5'), iv.mpf('0.25'), iv.mpf('0.25'), "q = 1")
# Case q >= 2 (g >= 1, j >= c+1 => j/c >= 1, 1/(g*q^4) <= 1/16, 1/(g^2*q^5) <= 1/32, 1/(g^2*q^4) <= 1/16):
E_phase_q2 = cert_E_phase_case(alpha_q2, S_q2, W_max_q2, n_min_q2, iv.mpf(1), iv.mpf(1)/16, iv.mpf(1)/32, iv.mpf(1)/16, "q >= 2")

# ------------------------------------------------------------------------------
# STEP 6: EXPLICIT CUBIC PERTURBATION E_cubic ON |w| = lam_* < 1 & FINAL MARGINS!
# ------------------------------------------------------------------------------
# Inside c*q*kap <= 0.90: c*kap^2 <= C2^2/2 = 0.405, n >= n_min >= 525, alpha_1 <= alpha_all <= 0.07169!
# Stretched-exponential bound on R_z/R_y inside c*kap^2 <= 0.405:
#   K_2C = (0.405 / (2*pi^4*S_all^4))^{1/3}, c_se_2C = 2*((alpha_all/2)*cot(alpha_all/2)) / K_2C >= 15.6!
#   Since 1 - W_0^{1/q} >= (-log W_0)*W_0/q >= (-log W_0)*W_0/n, summing over all n roots yields factor n^2:
#   For ALL n >= n_min: n^2 * (R_z/R_y)^{1 - 1/n} is strictly decreasing for n > (6 / c_se_eff)^3!
C1_2C = (C2 ** 2) / 2
K_2C = (C1_2C / (2 * (PI ** 4) * (S_all ** 4))) ** (iv.mpf(1) / 3)
xcot_2C = (alpha_all / 2) * iv.cos(alpha_all / 2) / iv.sin(alpha_all / 2)
c_se_2C = 2 * xcot_2C / K_2C
c_se_2C_eff = c_se_2C * ((n_min - 1) / n_min)
_check(((6 / c_se_2C_eff) ** 3).b < n_min.a)
RzRy_se_2C = iv.exp(-c_se_2C * (n_min ** (iv.mpf(1) / 3)))
E_cubic_2C = 20 * (n_min ** 2) * (RzRy_se_2C ** ((n_min - 1) / n_min)) / ((-iv.log(W_max_all)) * W_max_all)
_check(E_cubic_2C.b < iv.mpf("6.90e-48").a)
qn_max = RzRy_se_2C ** ((n_min - 1) / n_min)
qn_coeff = iv.mpf("1.002") / iv.cos(alpha_all)
_check((qn_coeff / (1 - qn_coeff * qn_max)).b < iv.mpf("1.01").a)

err_q1 = iv.exp(E_phase_q1 + E_cubic_2C) - 1
err_q2 = iv.exp(R_nonq_bound + E_phase_q2 + E_cubic_2C) - 1
margin_q1 = iv.mpf(rat_main_cert) - err_q1
margin_q2 = iv.mpf(rat_main_cert) - err_q2

print("\n==========================================================================")
print(f"[FINAL LEMMA R2.3 CERTIFICATION (ALL c*q*kap <= 0.90, n >= 132, c >= 2)]:")
print(f"  Explicit cubic perturbation: c_se_2C >= {float(c_se_2C.a):.4f} => E_cubic <= {float(E_cubic_2C.b):.3e}")
print(f"  rat_main (3-line Polya-Szego, H_q >= 0.544) >= {float(rat_main_cert):.6f}")
print(f"  Case q = 1 (R_nonq = 0):  E_phase <= {float(E_phase_q1.b):.6f} => exp(E)-1 <= {float(err_q1.b):.6f} => MARGIN >= {float(margin_q1.a):+.6f}!!")
print(f"  Case q >= 2: |R_nonq| <= {float(R_nonq_bound.b):.6f}, E_phase <= {float(E_phase_q2.b):.6f} => exp(E)-1 <= {float(err_q2.b):.6f} => MARGIN >= {float(margin_q2.a):+.6f}!!")
print("==========================================================================")
for value, cap in (
    (E_phase_q1, "0.03182"), (E_phase_q2, "0.01412"), (R_nonq_bound, "0.17443"),
):
    _check(value.b < iv.mpf(cap).a, f"Upper bound {cap} failed for {value}")
_check(margin_q1.a > iv.mpf("0.4414").b and margin_q2.a > iv.mpf("0.2663").b)

# Outward endpoints for comparison with the printed bounds.
print("margin_q1.a", margin_q1.a)
print("margin_q2.a", margin_q2.a)
print("rat_main_cert", rat_main_cert)
print("rat_ge5.a", rat_ge5.a)
print("E_phase_q1.b", E_phase_q1.b)
print("E_phase_q2.b", E_phase_q2.b)
print("R_nonq_bound.b", R_nonq_bound.b)
print("E_cubic_2C.b", E_cubic_2C.b)
