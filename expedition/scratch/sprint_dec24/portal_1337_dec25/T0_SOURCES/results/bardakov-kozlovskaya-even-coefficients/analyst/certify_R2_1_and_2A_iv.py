"""Interval bounds for R2.1 and sub-regime 2A.

See REGIME2_DERIVATIONS.md, Section 1, for the pointwise factors, mirror
identity, lattice sums and the normalization of the boundary error.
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
N0 = iv.mpf(132)
KAP0 = iv.mpf('2.5')

print("==========================================================================")
print("LEMMA R2.1: UNIVERSAL REGIME 2 PERTURBATION (n >= 132, kappa < 2.5)")
print("==========================================================================")
# 1. Angle bounds: sin(alpha_1) < kap0 / (2*pi)
alpha_max = iv.mpf('0.409284')
_check((iv.sin(alpha_max) - KAP0 / (2 * PI)).a > 0)
theta_c_max = alpha_max / 2
cos_2jc_min = iv.cos(2 * alpha_max)
S_a = iv.sin(alpha_max) / alpha_max

# 2. Universal R_z, R_y, R_z/R_y bounds:
# (a) R_z: since j >= c+1 => alpha_1 > 2*theta_c => r_3/r_1 < sin(theta_c)/sin(2*theta_c) = 1/(2*cos(theta_c))
r3_r1_max = 1 / (2 * iv.cos(theta_c_max))
Rz_max = r3_r1_max ** N0
# (b) R_y <= exp(-2*pi*cot(alpha_max))
cot_alpha = iv.cos(alpha_max) / iv.sin(alpha_max)
Ry_max = iv.exp(-2 * PI * cot_alpha)
# (c) R_z / R_y <= exp(-(j-c)*pi*cot(alpha_1/2)) <= exp(-pi*cot(alpha_max/2))
cot_half_alpha = iv.cos(alpha_max / 2) / iv.sin(alpha_max / 2)
Rz_Ry_max = iv.exp(-PI * cot_half_alpha)

# (d) Universal kappa-exponential bound on R_z / R_y:
#     Recall: sin(alpha_1) < kap / (2*pi) => alpha_1 < kap / (2*pi*S_a)
#     Since x*cot(x) is decreasing on (0, pi/2), for x = alpha_1/2 <= alpha_max/2:
#       pi * cot(alpha_1 / 2) = (2*pi / alpha_1) * ((alpha_1/2)*cot(alpha_1/2))
#         >= (4*pi^2 * S_a / kap) * ((alpha_max/2)*cot(alpha_max/2)) =: C_exp / kap!
xcot_half = (alpha_max / 2) * cot_half_alpha
C_exp = 4 * (PI ** 2) * S_a * xcot_half
_check(C_exp.a > iv.mpf("37.8480").b)

# (e) Universal bound on (1/theta_c) * (R_z/R_y) AND (1/theta_c) * (R_z/R_y)^2 for ALL n >= 132, kap < 2.5!
#     Split psi_j <= 2*theta_c vs psi_j > 2*theta_c:
#     - If psi_j <= 2*theta_c: alpha_1 = psi_j + theta_c <= 3*theta_c => alpha_1/2 <= 1.5*theta_c
#       => pi*cot(alpha_1/2) >= (2*pi*xcot_half) / (3*theta_c) =: c_th / theta_c!
#       Since y*exp(-c_th*y) is strictly decreasing for y >= 1/c_th (and y = 1/theta_c >= 1/theta_c_max > 4.8 > 1/c_th):
#       (1/theta_c)*(R_z/R_y) <= (1/theta_c_max) * exp(-c_th / theta_c_max)!
#     - If psi_j > 2*theta_c: r_3/r_2 < sin(theta_c)/sin(2*theta_c) <= r3_r1_max => R_z/R_y < r3_r1_max^n,
#       while 1/theta_c = n/(c*pi) <= n/(2*pi), and (n/(2*pi))*r3_r1_max^n is decreasing for n >= 132!
c_th = 2 * PI * xcot_half / 3
_check((1 / theta_c_max).a > (1 / c_th).b)
inv_th_RzRy_case1 = (1 / theta_c_max) * iv.exp(-c_th / theta_c_max)
inv_th_RzRy_case2 = (N0 / (2 * PI)) * (r3_r1_max ** N0)
inv_th_RzRy_max = iv.mpf(max(inv_th_RzRy_case1.b, inv_th_RzRy_case2.b))

print(f"  alpha_max <= {float(alpha_max.b):.6f}, S_a >= {float(S_a.a):.6f}, cos(2*alpha_max) >= {float(cos_2jc_min.a):.6f}")
print(f"  R_z       <= {float(Rz_max.b):.3e}  (from r3/r1 <= {float(r3_r1_max.b):.5f})")
print(f"  R_y       <= {float(Ry_max.b):.3e}")
print(f"  R_z / R_y <= {float(Rz_Ry_max.b):.3e}, AND R_z/R_y <= exp(-{float(C_exp.a):.4f} / kap)!!")
print(f"  (1/theta_c) * (R_z/R_y) <= {float(inv_th_RzRy_max.b):.3e} (UNIFORMLY FOR ALL n >= 132!)")

# 3. Rouché & Holomorphic Bounds on |w| = 1 (ALL kap < 2.5, n >= 132):
#    On |w| = 1: |1 - t| >= 1 - Ry_max >= 0.999999.
#    Choose rho_x = 1e-40 (note R_y * R_z <= 1.6e-45 << rho_x*(1-rho_x)*(1-Ry_max-rho_x)),
#    and u_y = 1.001 * R_z/R_y (<= 2.7e-7)!
rho_x_1 = iv.mpf('1e-40')
_check((rho_x_1 * (1 - rho_x_1) * (1 - Ry_max - rho_x_1) - Ry_max * Rz_max).a > 0)
u_y_1 = iv.mpf('1.001') * Rz_Ry_max
_check((u_y_1 * (1 - u_y_1) * (1 - Ry_max - u_y_1 * Ry_max) - Rz_Ry_max).a > 0)
# Isolate with the uniform disks, then extract the variable factor T=Rz/Ry.
# It can be arbitrarily small even at a fixed uniform disk radius.
dx_local = 1 / ((1 - rho_x_1) * (1 - Ry_max - rho_x_1))
uy_local = 1 / ((1 - u_y_1) * (1 - Ry_max - u_y_1 * Ry_max))
c_dx_u = iv.mpf('3e-13')
_check(dx_local.b < iv.mpf('1.001').a and (iv.mpf('1.001') * Ry_max ** 2).b < c_dx_u.a)
_check(uy_local.b < iv.mpf('1.0001').a)
dy_local = (iv.mpf('1.0001') + c_dx_u) / (1 - rho_x_1)
dz_local = (1 / ((1 - c_dx_u * Rz_Ry_max) ** 3 * (1 - dy_local * Rz_Ry_max)) - 1) / Rz_Ry_max
log_local = -iv.log(1 - dy_local * Rz_Ry_max) / Rz_Ry_max
_check(max(dy_local.b, dz_local.b, log_local.b) < iv.mpf('1.0002').a)
bar_dy_1 = (u_y_1 + rho_x_1) / (1 - rho_x_1)
L_dy_1 = -iv.log(1 - bar_dy_1)
bar_dz_1 = 1 / (((1 - rho_x_1) ** 3) * (1 - bar_dy_1)) - 1
# Also (r_2/r_3) * L_dy: recall r_2/r_3 = (R_y/R_z)^{1/n}, so
#   (r_2/r_3) * L_dy <= 1.002 * (R_z/R_y)^{1 - 1/N0} <= 1.002 * exp(-((N0-1)/N0) * C_exp / kap)!
C_exp_pert = ((N0 - 1) / N0) * C_exp # >= 37.56!
eta_pert_1_max = iv.mpf('1.002') * (Rz_Ry_max ** ((N0 - 1) / N0))
eps_bdy_1 = iv.exp(eta_pert_1_max) - 1
# Bound F_1, F_2, Delta_B on |w| = 1:
# Use |delta_x| <= dx_local * R_y * R_z and decreasing n*r3_r1_max^n.
t_1_max = 2 * N0 * Ry_max * Rz_max
#   t_2 <= |L_sum - c| * L_dy + (1/n sum |a_k| + 1/n sum |a_k|^2) * L_dy^2 / (2*(1 - eta_pert/N0))
#   Recall |L_sum - c| <= (j - c) + 0.5 + 2*(r_2/r_3)!
#   Check (j - c) * (R_z/R_y) <= (j - c) * exp(-(j - c) * pi * cot(alpha_max/2)):
#     decreasing for j - c >= 1 since pi*cot(alpha_max/2) > 15.1 > 1! So max at j - c = 1!
#   And (1/n sum |a_k|^2) <= (1/(2*pi)) * cot(theta_c/2) <= 1 / (pi * theta_c),
#     and (1/n sum |a_k|) <= (1/pi)*log(4/theta_c) <= 1 / (pi * theta_c) (since log(4/x) < 1/x for x <= 0.21)!
#   Multiply by L_dy^2 <= 1.003 * (R_z/R_y)^2: <= (2/pi) * (1/theta_c) * (R_z/R_y) * (1.003 * R_z/R_y)!
_check((log_local * Rz_Ry_max).b < L_dy_1.a)
_check((log_local ** 2).b < iv.mpf('1.003').a)
t_2_max = (iv.mpf('1.5') * L_dy_1 + 2 * eta_pert_1_max
           + (2 / PI) * inv_th_RzRy_max * iv.mpf('1.003') * Rz_Ry_max / (2 * (1 - eta_pert_1_max / N0)))
R_bdy_1 = bar_dz_1 + 2 * eps_bdy_1 + ((1 + eps_bdy_1) ** 2) * ((1 + rho_x_1) ** 3) * (1 + bar_dy_1) - 1

print(f"  On |w| = 1 (ALL kap < 2.5): t_1 <= {float(t_1_max.b):.3e}, t_2 <= {float(t_2_max.b):.3e},")
print(f"    eta_pert <= {float(eta_pert_1_max.b):.3e}, R_bdy <= {float(R_bdy_1.b):.3e}")

# 4. Stretched exponential decay inside c*kap^2 < 42:
C1 = iv.mpf(42)
K_jc = (C1 / (2 * (PI ** 4) * (S_a ** 4))) ** (iv.mpf(1) / 3)
c_se = 2 * xcot_half / K_jc
n_dec_thresh = (3 / c_se) ** 3
_check(n_dec_thresh.b < N0.a)
n_RzRy_42 = N0 * iv.exp(-c_se * (N0 ** (iv.mpf(1) / 3)))
# The other circles have separate perturbation estimates in their regimes.

print(f"  Inside c*kap^2 < 42: c_se >= {float(c_se.a):.5f}, n*(R_z/R_y) <= {float(n_RzRy_42.b):.3e}")

print("\n==========================================================================")
print("LEMMA R2.2: SUB-REGIME 2A (c*kap^2 >= 42, kap < 2.5, n >= 132)")
print("==========================================================================")
# 1. Exact pairing phase bound B_2A < pi/2 (already verified; repeat cleanly):
gam_ext = iv.sin(alpha_max / 4) / (alpha_max / 4)
gam_z = (alpha_max / 2) / iv.sin(alpha_max / 2)
L_min = C1 / KAP0  # 16.8
# Rigorous 50-digit iv enclosure of zeta(3) via partial sum M=2000 + monotone integral sandwich:
#   int_{M+1}^inf x^{-3} dx = 1/(2*(M+1)^2) < sum_{m=M+1}^inf m^{-3} < int_M^inf x^{-3} dx = 1/(2*M^2)
M_z3 = 2000
z3_part = sum(iv.mpf(1) / (iv.mpf(m) ** 3) for m in range(1, M_z3 + 1))
z3_tail = iv.mpf([(iv.mpf(1) / (2 * (iv.mpf(M_z3 + 1) ** 2))).a, (iv.mpf(1) / (2 * (iv.mpf(M_z3) ** 2))).b])
zeta3_iv = z3_part + z3_tail
t0_iv = iv.mpf(['1.59362426', '1.59362427'])
_check(((2 - iv.mpf(t0_iv.a))*iv.exp(iv.mpf(t0_iv.a)) - 2).a > 0)
_check(((2 - iv.mpf(t0_iv.b))*iv.exp(iv.mpf(t0_iv.b)) - 2).b < 0)
M_g_iv = (t0_iv ** 2) / (iv.exp(t0_iv) - 1)

f = iv.mpf('0.26')
a1 = gam_ext * (1 - f)
S1 = 4 * gam_z * (2 * zeta3_iv / (C1 * (a1 ** 3)) + M_g_iv / (L_min * (a1 ** 2)))
cA = gam_ext * f * (1 - f)
b_slope = gam_ext * (iv.mpf('0.5') - f)
A_min = cA * L_min
S2 = (4 / (1 - iv.exp(-A_min))) * (iv.exp(-A_min) + (L_min * iv.exp(-A_min)) / (C1 * b_slope))
S_mid = -iv.log(1 - iv.exp(-gam_ext * L_min / 4))
c_int = 2 / PI
x_half = (c_int * L_min) / N0
a_half = (1 + x_half) ** (-N0 / 2)
int_tail = (L_min / C1) * (N0 / (2 * c_int * (N0 / 2 - 1))) * ((1 + x_half) ** (-(N0 / 2 - 1)))
S_int = (2 / (1 - a_half)) * (a_half + int_tail)
B_2A = S1 + S2 + S_mid + S_int
cos_B_2A = iv.cos(B_2A)
_check(B_2A.b < (PI / 2).a)
_check(A_min.a > 1 and (c_int * L_min * (N0 / 2 - 2) / N0).a > 1)
_check((2 * alpha_max).b < (PI / 2).a)

# Relative off-boundary error on the unit circle (Section 1.4).
# Sum r/(1-r) over the two envelopes. After including Q, each term
# increases with kappa on this interval.
_check(C_exp_pert.a > (2 * KAP0).b)

C_sm_2 = 8 / (gam_ext ** 2)
c_lg_a = (PI * N0) / (2 * (N0 / 2 - 1))
S_denom_25 = (C_sm_2 / (KAP0 ** 2)) + 2 * ((PI + KAP0) / KAP0) * (1 + c_lg_a / KAP0)
eta_3_coeff = iv.mpf('1.005') / iv.cos(alpha_max) + iv.mpf('1.005')
q_max = Rz_Ry_max ** ((N0 - 1) / N0)
alg_coeff = iv.mpf('1.002') / iv.cos(alpha_max)
z_coeff = iv.mpf('1.0002')
log_coeff = alg_coeff / (1 - alg_coeff * q_max / N0) + z_coeff / (1 - z_coeff * q_max)
_check(((iv.exp(log_coeff * q_max) - 1) / q_max).b < eta_3_coeff.a)
eta_3_25 = eta_3_coeff * iv.exp(-C_exp_pert / KAP0)
# Check (S_denom * eta_3) is small so |Delta_3| <= exp(S_denom * eta_3) - 1!
W_3_max = S_denom_25 * eta_3_25
Delta_123_max = iv.exp(t_1_max + t_2_max + W_3_max) - 1

# Two exponential envelopes and the sum of log(coth(t/2)).
# See Section 1.4 for the cutoff at n/6 and the constant tails.

a1_max = a1 * KAP0
c_log_sm = a1_max * iv.log(1 + 2 / a1_max)
C_osc_sm = 2 * (c_log_sm + (PI ** 2) / 4) / a1
osc_const_sm = 2 * (S2 + S_mid)

s6 = 3 / PI # sinc(pi/6) = 3/pi >= 0.9549
v6 = KAP0 / PI
a_lg1 = s6 * (iv.log(1 + v6) / v6) # >= 0.703!
alg1_max = a_lg1 * KAP0
c_log_lg1 = alg1_max * iv.log(1 + 2 / alg1_max)
C_osc_lg1 = 2 * (c_log_lg1 + (PI ** 2) / 4) / a_lg1

v_half = 2 * KAP0 / PI
a_lg2 = (2 / PI) * (iv.log(1 + v_half) / v_half) # >= 0.381!
# At m >= n/6 in 2A: a_lg2 * kap * m >= a_lg2 * (3*C1 / (6*KAP0)) = a_lg2 * C1 / (2*KAP0) =: T_lg2 >= 3.20!
T_lg2 = a_lg2 * C1 / (2 * KAP0)
# Tail sum for m >= n/6: 2 * [ log((1+e^{-T})/(1-e^{-T})) + (1/(a_lg2*kap)) * (2*e^{-T}/(1-e^{-T})) ]
# Note (1/kap) * e^{-T_lg2} -> even better: T_lg2 actually grows as 1/kap since n*kap >= 126/kap!
# So a_lg2 * kap * (n/6) >= a_lg2 * 21 / kap => (1/kap) * exp(-21*a_lg2/kap) is INCREASING in kap <= 2.5 => max at kap = 2.5!!
osc_const_lg2 = 2 * (iv.log((1 + iv.exp(-T_lg2)) / (1 - iv.exp(-T_lg2)))
                     + (2 / (a_lg2 * KAP0)) * iv.exp(-T_lg2) / (1 - iv.exp(-T_lg2)))

C_osc_tot = C_osc_sm + C_osc_lg1
osc_const_tot = osc_const_sm + osc_const_lg2
_check(C_osc_tot.b < C_exp_pert.a and T_lg2.a > 1)

# Bounds proportional to Q. All quotients by Q have nonnegative
# power series, so evaluate each quotient at q_max.
c_dy_u = iv.mpf('1.001')
c_dz_u = (1 / ((1 - c_dx_u * q_max) ** 3 * (1 - c_dy_u * q_max)) - 1) / q_max
c_eta_u = -iv.log(1 - c_dy_u * q_max) / q_max
c_eps_u = (iv.exp(c_eta_u * q_max) - 1) / q_max
_check(c_eta_u.a > log_local.b)
R_bdy_coeff = c_dz_u + 2 * c_eps_u + (
    (1 + c_eps_u * q_max) ** 2 * (1 + c_dx_u * q_max) ** 3 * (1 + c_dy_u * q_max) - 1
) / q_max

bdy_ratio_max = (R_bdy_coeff / 2) * iv.exp(osc_const_tot) * iv.exp(-(C_exp_pert - C_osc_tot) / KAP0)

# Final certified margin of Sub-regime 2A (FULL EXACT INTEGRAL!):
#   Re(int (1 + Delta_123) * ((2-2cos) + Delta_B) * F_3^pure) / (int (2-2cos) |F_3^pure|)
#     >= cos(B_2A) - Delta_123_max - (1 + Delta_123_max) * bdy_ratio_max!!
margin_2A = cos_B_2A - Delta_123_max - (1 + Delta_123_max) * bdy_ratio_max

print(f"  B_2A <= {float(B_2A.b):.6f} < pi/2 => cos(B_2A) >= {float(cos_B_2A.a):.6f}")
print(f"  Delta_123 (F_1*F_2*F_3/F_3^pure - 1) <= {float(Delta_123_max.b):.3e}")
print(f"  Oscillation exponent: C_osc_tot <= {float(C_osc_tot.b):.3f} << C_exp_pert >= {float(C_exp_pert.a):.3f} (margin {float((C_exp_pert - C_osc_tot).a):.2f}/kap!)")
print(f"  osc_const_tot <= {float(osc_const_tot.b):.4f} => Delta_B ratio <= {float(bdy_ratio_max.b):.3e}")
print(f"  FINAL 50-DIGIT CERTIFIED SUB-REGIME 2A MARGIN: >= {float(margin_2A.a):+.6f} > 0 !!")
# Directed comparisons for the bounds in PROOF.md.
for value, cap in (
    (Rz_max, '2.971e-39'), (Ry_max, '5.122e-7'), (Rz_Ry_max, '2.669e-7'),
    (inv_th_RzRy_max, '2.026e-4'), (t_1_max, '4.017e-43'), (t_2_max, '1.001e-6'),
    (eta_pert_1_max, '2.999e-7'), (R_bdy_1, '1.734e-6'), (R_bdy_coeff, '6.0061'),
    (eta_3_coeff, '2.1005'), (n_RzRy_42, '1.305e-5'), (B_2A, '1.332946'),
    (Delta_123_max, '8.246e-6'), (C_osc_tot, '21.175'), (osc_const_tot, '1.2549'),
    (bdy_ratio_max, '0.014994'),
):
    _check(value.b < iv.mpf(cap).a, f"Upper bound {cap} failed for {value}")
for value, floor in (
    (S_a, '0.972314'), (cos_2jc_min, '0.683267'), (C_exp_pert, '37.5613'),
    (c_se, '3.16793'), (cos_B_2A, '0.235614'), (margin_2A, '0.220613'),
):
    _check(value.a > iv.mpf(floor).b, f"Lower bound {floor} failed for {value}")

# Outward endpoints for comparison with the printed bounds.
print("margin_2A.a", margin_2A.a)
print("B_2A.b", B_2A.b)
print("cos_B_2A.a", cos_B_2A.a)
print("Delta_123_max.b", Delta_123_max.b)
print("bdy_ratio_max.b", bdy_ratio_max.b)
