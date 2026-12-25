r"""
50-DIGIT mpmath.iv BOUNDS OF PIECE G2 (D = 0 MAJOR ARCS)
=======================================================================================
Domain (Box G2):
  Even n >= 132, 2 <= c <= floor((n-3)/3), j in J_{n,c} (j >= c + 1),
  kap < 2.5, c*kap^2 < 42, d = gcd(c, j) >= 2, q = c/d >= 1,
  q^2 * kap <= K_G2_q1 := 2.5 (for q = 1) and q^2 * kap <= K_G2 := 2.0 (for q >= 2),
  c * q * kap = d * q^2 * kap >= 0.85.

Original proof framework by Atharvsinh Jadav. See REGIME2_DERIVATIONS.md §3,
G2-4-ROOT-BOUND.md and G2-7-ANNULUS.md for the revisions with OpenAI Codex.
  - Part A checks numerical inequalities used by the analytic proof.
  - Lemma G2.1: Explicit iv certification Q(0.060*n) > 0.20 (q >= 2) and Q(0.050*n) > 0.20 (q = 1),
    plus exact 2-line global bound |u''(x)| <= C_u2 * (2*q*kap/c) on ALL x in [0, n/2] and UHP y >= 0!
  - Lemma G2.2: ZERO hardcoded disc_M / disc_H constants — 100% certified 2nd-order Euler-Maclaurin
    bounds computed directly in 50-digit iv on every T-bin & T >= 14 tail; Lam*tail_sum_Q20 everywhere!
  - Lemma G2.3 (q = 1): Dropped min(1, ...) & certified P^2-monotone outer tails (valid as d -> inf, X -> 0!)
    plus exact T-independent [8.8, 0.40*T] + decreasing [0, sqrt(0.20)] split on T >= 22 inner tail!
  - Lemmas G2.3 (q >= 2), G2.4, G2.5: see G2-4-ROOT-BOUND.md. Both
    signs of the Fourier frequency are bounded through a common inverse
    series. The far arc compares a whole product on a single residue class.
  - Lemma G2.6: Exact P_exact(psi) positive-root Hayman at Lam_tilde + fixed AM-GM far-tail proof for q = 1!
  - Lemma G2.7: Exact Multiplicative Pigeonhole-Annulus Lemma certifying E_cubic <= 1.9e-12 (q=1) and
    <= 1.7e-31 (q>=2) for ALL n >= 132 (using j - c = d*(p0 - q) >= d >= 2)!
  - Part B: Floating-point finite-n cross-check across all 4 parity cases of (d, q).
"""
import cmath
import math
import time
import mpmath as mp
from mpmath import iv


def _check(cond, msg=""):
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}" if msg else "VERIFICATION FAILED")


t_start = time.time()
mp.mp.dps = 50
iv.dps = 50

PI = iv.pi
TWO = iv.mpf(2)
ONE = iv.mpf(1)
ZERO = iv.mpf(0)
HALF = iv.mpf('0.5')

# Pure mpf/iv interval helpers (ZERO float64 truncation!):
def iv_ub(x): return iv.mpf(x.b)
def iv_lb(x): return iv.mpf(x.a)
def iv_box(x, y): return iv.mpf([x.a, y.b])
def iv_max_ub(x, y): return iv.mpf(max(x.b, y.b))
def iv_min_ub(x, y): return iv.mpf(min(x.b, y.b))
def iv_min_lb(x, y): return iv.mpf(min(x.a, y.a))
def iv_max_lb(x, y): return iv.mpf(max(x.a, y.a))
def iv_abs_ub(x): return iv.mpf(max(abs(x.a), abs(x.b)))
def fmt_hi(x, d=5): return mp.nstr(mp.mpf(x.b), d + 1)
def fmt_lo(x, d=5): return mp.nstr(mp.mpf(x.a), d + 1)

def sinh_iv(u): return HALF * (iv.exp(u) - iv.exp(-u))
def cosh_iv(u): return HALF * (iv.exp(u) + iv.exp(-u))
def sig_iv(u): return ONE / (ONE + iv.exp(-u))
def h_iv(u):
    eu = iv.exp(u)
    return eu / ((ONE + eu) ** 2)
def h_min_on_box(u_iv):
    # h(u) is symmetric unimodal peaking at 0 -> minimum on [a, b] is ALWAYS at one endpoint!
    return iv.mpf(min(h_iv(iv_lb(u_iv)).a, h_iv(iv_ub(u_iv)).a))
def h_max_on_box(u_iv):
    if u_iv.a <= 0 <= u_iv.b:
        return iv.mpf('0.25')
    return iv.mpf(max(h_iv(iv_lb(u_iv)).b, h_iv(iv_ub(u_iv)).b))
def sig2_abs_iv(u):
    # |sigma''(u)| = h(u) * |1 - e^u| / (1 + e^u) = h(u) * |tanh(u/2)|
    return h_iv(u) * iv_abs_ub((ONE - iv.exp(u)) / (ONE + iv.exp(u)))
def h1_abs_iv(u):
    # |h'(u)| = h(u) * |tanh(u/2)| = |sigma''(u)|!
    return sig2_abs_iv(u)
def h2_abs_iv(u):
    # |h''(u)| = h(u) * |1 - 6*h(u)|!
    hv = h_iv(u)
    return hv * iv_abs_ub(ONE - iv.mpf(6) * hv)

print("==========================================================================")
print("  50-DIGIT mpmath.iv BOUNDS OF PIECE G2 (D = 0 MAJOR ARCS)")
print("==========================================================================", flush=True)

# ==========================================================================
# LEMMA G2.1: Universal Regime 2 Geometry, Modulus, Q_min & Curvature Laws
# ==========================================================================
kap_max = iv.mpf('2.5')
K_G2 = iv.mpf('2.0')
K_G2_q1 = kap_max  # Covers ALL of Regime 2 (kap < 2.5) for q = 1, eliminating the q=1, kap in (2.0, 2.5) seam crevice!
N0 = iv.mpf(132)
Q_cut = iv.mpf('0.20')

alp1_max = iv.mpf('0.13032') * PI
_check(iv.sin(alp1_max).a > (kap_max / (TWO * PI)).b)
thc_max = alp1_max / TWO
sinc_thc = iv.sin(thc_max) / thc_max
sinc_thc2 = iv.sin(thc_max / TWO) / (thc_max / TWO)
cos_alp1 = iv.cos(alp1_max)
u_Q0_max = (kap_max / PI) * (iv.sin(thc_max / TWO) / iv.cos(thc_max / TWO))

c_in_lo = iv_lb(sinc_thc * sinc_thc2)
c_in_hi = iv_ub((-iv.log(ONE - u_Q0_max) / u_Q0_max) / sinc_thc)
c_out_hi = iv_ub(ONE / sinc_thc)
slope_in_max = iv_ub(ONE / (ONE - u_Q0_max))

# Universal Q(x) >= 8*cos(thc)*sin(pi*rho + thc/2)*sin(pi*rho - thc/2) (since psi_j >= thc, alp1 >= 2*thc):
Q_dead_min = iv.mpf(8) * iv.cos(thc_max) * iv.sin(iv.mpf('0.10') * PI + HALF * thc_max) * iv.sin(iv.mpf('0.10') * PI - HALF * thc_max)
dead_log_min = (N0 / TWO) * iv.log(ONE + Q_dead_min)
_check(Q_dead_min.a > mp.mpf('0.264') and dead_log_min.a > mp.mpf('15.48'))
tail_sum_Q20 = iv_ub(N0 * ((ONE + Q_cut) ** (-N0 / TWO)))
# For ALL Regime 2, Q(x) < 0.20 implies x < 0.10*n!
c_out_lo = iv_lb((iv.log(ONE + Q_cut) / Q_cut) * (iv.sin(iv.mpf('0.10') * PI + HALF * thc_max) / (iv.mpf('0.10') * PI + HALF * thc_max))
                 * (iv.sin(iv.mpf('0.10') * PI - HALF * thc_max) / (iv.mpf('0.10') * PI - HALF * thc_max)))

r3_sum_max = ONE + ONE / (TWO * iv.cos(thc_max))
A_in = iv_ub(TWO * r3_sum_max / (PI * (cos_alp1 ** 3) * (sinc_thc ** 2)))
A_out = iv_ub(TWO * r3_sum_max / (PI * (sinc_thc ** 2)))
C_psi = iv_ub(A_in / iv.mpf(12))

# Sharper constants for q >= 2 (kap <= K_G2/4 = 0.50):
kap_q2_max = K_G2 / iv.mpf(4)
alp1_q2 = iv.mpf('0.02537') * PI
_check(iv.sin(alp1_q2).a > (kap_q2_max / (TWO * PI)).b)
thc_q2 = alp1_q2 / TWO
sinc_thc_q2 = iv.sin(thc_q2) / thc_q2
sinc_thc2_q2 = iv.sin(thc_q2 / TWO) / (thc_q2 / TWO)
cos_alp1_q2 = iv.cos(alp1_q2)
u_Q0_q2 = (kap_q2_max / PI) * (iv.sin(thc_q2 / TWO) / iv.cos(thc_q2 / TWO))
c_in_lo_q2 = iv_lb(sinc_thc_q2 * sinc_thc2_q2)
c_in_hi_q2 = iv_ub((-iv.log(ONE - u_Q0_q2) / u_Q0_q2) / sinc_thc_q2)
c_out_hi_q2 = iv_ub(ONE / sinc_thc_q2)
slope_in_q2 = iv_ub(ONE / (ONE - u_Q0_q2))
# FIX #74 item 4: Explicit iv certification of Q(0.060*n) > Q_cut = 0.20 for ALL q >= 2!
rho_q2 = iv.mpf('0.060')
Q_min_q2 = iv.mpf(8) * iv.cos(thc_q2) * iv.sin(rho_q2 * PI + HALF * thc_q2) * iv.sin(rho_q2 * PI - HALF * thc_q2)
_check((Q_min_q2.a > Q_cut.b), (f"Q_min_q2 = {fmt_lo(Q_min_q2)} <= 0.20!"))
xp_q2 = rho_q2 * PI + HALF * thc_q2
xm_q2 = rho_q2 * PI - HALF * thc_q2
c_out_lo_q2 = iv_lb((iv.log(ONE + Q_cut) / Q_cut) * (iv.sin(xp_q2) / xp_q2) * (iv.sin(xm_q2) / xm_q2))
r3_sum_q2 = ONE + ONE / (TWO * iv.cos(thc_q2))
A_in_q2 = iv_ub(TWO * r3_sum_q2 / (PI * (cos_alp1_q2 ** 3) * (sinc_thc_q2 ** 2)))
A_out_q2 = iv_ub(TWO * r3_sum_q2 / (PI * (sinc_thc_q2 ** 2)))
C_psi_q2 = iv_ub(A_in_q2 / iv.mpf(12))
rho_psi_q2 = iv_ub((A_in_q2 / iv.mpf(6)) / (TWO * c_in_lo_q2))
# Exact global 2nd-derivative constant C_u2 for |u''(x)| <= C_u2*(2*q*kap/c) on ALL x in [0, n/2] and UHP y >= 0:
#   |beta'(z)| <= |beta'(0)| = (2*kap/c) * ((thc/2)/sin(thc/2)) * cos(thc/2) / cos^2((alp1+psi_j)/2) <= (2*kap/c) / (sinc(thc/2)*cos^2(alp1))!
C_u2_q2 = iv_ub(ONE / (sinc_thc2_q2 * (cos_alp1_q2 ** 2)))

# Sharper constants for q = 1 in Box G2 (c = d | j, j >= c+1 => j >= 2*c, kap <= K_G2_q1 = 2.5):
alp1_q1 = iv.mpf('0.065') * PI
thc_q1 = alp1_q1 / iv.mpf(3)
_check(iv.sin(alp1_q1).a > (K_G2_q1 / (iv.mpf(4) * PI * iv.cos(thc_q1))).b)
sinc_thc_q1 = iv.sin(thc_q1) / thc_q1
sinc_thc2_q1 = iv.sin(thc_q1 / TWO) / (thc_q1 / TWO)
cos_alp1_q1 = iv.cos(alp1_q1)
u_Q0_q1 = (K_G2_q1 / PI) * (iv.sin(thc_q1 / TWO) / iv.cos(thc_q1 / TWO))
c_in_lo_q1 = iv_lb(sinc_thc_q1 * sinc_thc2_q1)
c_in_hi_q1 = iv_ub((-iv.log(ONE - u_Q0_q1) / u_Q0_q1) / sinc_thc_q1)
c_out_hi_q1 = iv_ub(ONE / sinc_thc_q1)
slope_in_q1 = iv_ub(ONE / (ONE - u_Q0_q1))
# FIX #74 item 4: Explicit iv certification of Q(0.050*n) > Q_cut = 0.20 for ALL q = 1 (j >= 2c)!
rho_q1 = iv.mpf('0.050')
Q_min_q1 = (iv.mpf(4) * (iv.mpf(3) - iv.mpf(4) * (iv.sin(thc_q1) ** 2)) * (TWO * iv.cos(thc_q1))
            * iv.sin(rho_q1 * PI + HALF * thc_q1) * iv.sin(rho_q1 * PI - HALF * thc_q1))
_check((Q_min_q1.a > Q_cut.b), (f"Q_min_q1 = {fmt_lo(Q_min_q1)} <= 0.20!"))
xp_q1 = rho_q1 * PI + HALF * thc_q1
xm_q1 = rho_q1 * PI - HALF * thc_q1
c_out_lo_q1 = iv_lb((iv.log(ONE + Q_cut) / Q_cut) * (iv.sin(xp_q1) / xp_q1) * (iv.sin(xm_q1) / xm_q1))
r3_sum_q1 = ONE / (TWO * iv.cos(thc_q1)) + ONE / (iv.mpf(3) - iv.mpf(4) * (iv.sin(thc_q1) ** 2))
A_in_q1 = iv_ub(TWO * r3_sum_q1 / (PI * (cos_alp1_q1 ** 3) * (sinc_thc_q1 ** 2)))
A_out_q1 = iv_ub(TWO * r3_sum_q1 / (PI * (sinc_thc_q1 ** 2)))
C_psi_q1 = iv_ub(A_in_q1 / iv.mpf(12))
rho_psi_q1 = iv_ub((A_in_q1 / iv.mpf(6)) / (TWO * c_in_lo_q1))
C_u2_q1 = iv_ub(ONE / (sinc_thc2_q1 * (cos_alp1_q1 ** 2)))

print("[Lemma G2.1] PASS (explicit Q_min > 0.20 certified for both q=1 and q>=2!)", flush=True)
print(f"  q =  1 (rho=0.050, Q>={fmt_lo(Q_min_q1,3)}): c_in=[{fmt_lo(c_in_lo_q1)},{fmt_hi(c_in_hi_q1)}], c_out=[{fmt_lo(c_out_lo_q1)},{fmt_hi(c_out_hi_q1)}], C_psi={fmt_hi(C_psi_q1)}, C_u2={fmt_hi(C_u2_q1)}")
print(f"  q >= 2 (rho=0.060, Q>={fmt_lo(Q_min_q2,3)}): c_in=[{fmt_lo(c_in_lo_q2)},{fmt_hi(c_in_hi_q2)}], c_out=[{fmt_lo(c_out_lo_q2)},{fmt_hi(c_out_hi_q2)}], C_psi={fmt_hi(C_psi_q2)}, C_u2={fmt_hi(C_u2_q2)}", flush=True)

# ==========================================================================
# LEMMA G2.2: Saddle Lambda_* & Curvature H_q+ (ZERO Hardcoded disc_M/disc_H!)
# ==========================================================================
# Exact 2nd-order Euler-Maclaurin integrals for g in {sigma, h}:
#   Sum and integral over the full period. Stop the derivative integral at Q(L)=.20.
#   |sum/q - int/q| <= (1/(6*q)) * int_0^L |g''(u)*u'^2 + g'(u)*u''| dx + Lam*tail_sum_Q20.
#   Term 1 <= (C_u2/6) * kap * [ int_{-inf}^inf |g''(u)| du + sqrt(2/(cout_l*T)) * J_sqrt(g; lL) ]
#   where J_sqrt(g; lL) := int_0^inf sqrt(s) * |g''(lL - s)| ds!
# Precompute certified 50-digit iv upper bounds on J_sqrt(sigma) and J_sqrt(h) over ALL lL in [-0.75, +0.90]!
def cert_J_sqrt_iv(g2_fn, lL_lo_iv, lL_hi_iv):
    # Split [lL_lo, lL_hi] into 16 bins, integrate s in [0, 18] in 180 bins + analytic tail s >= 18:
    mx = ZERO
    for iL in range(16):
        la = lL_lo_iv + (lL_hi_iv - lL_lo_iv) * iv.mpf(iL) / iv.mpf(16)
        lb = lL_lo_iv + (lL_hi_iv - lL_lo_iv) * iv.mpf(iL + 1) / iv.mpf(16)
        lL_box = iv_box(la, lb)
        s_val = ZERO
        ds = iv.mpf('0.10')
        for k in range(180):
            sa = ds * iv.mpf(k); sb = ds * iv.mpf(k + 1)
            u_box = lL_box - iv_box(sa, sb)
            # Bound |g''(u)| on u_box:
            # For both sigma'' and h'', |g''(u)| <= h_max(u_box) (since |tanh|<=1 and |1-6h|<=1)!
            s_val += iv.sqrt(sb) * g2_fn(u_box) * ds
        # Analytic tail s >= 18 (u = lL - s <= 0.90 - 18 = -17.1 < 0 => |g''(u)| <= exp(u) = exp(lL - s)!):
        # int_{18}^inf sqrt(s) e^{-s} ds <= sqrt(18) * (1 + 1/36) * e^{-18} (actually <= int_{18}^inf (s/sqrt(18))*e^{-s} ds = (19/sqrt(18))*e^{-18}!)
        s_val += iv.exp(lb - iv.mpf(18)) * (iv.mpf(19) / iv.sqrt(iv.mpf(18)))
        mx = iv_max_ub(mx, s_val)
    return iv_ub(mx)

def sig2_box_ub(u_box):
    # |sigma''(u)| = h(u)*|tanh(u/2)| <= h_max(u_box) * max(|tanh(a/2)|, |tanh(b/2)|)
    th_a = iv_abs_ub((ONE - iv.exp(iv_lb(u_box))) / (ONE + iv.exp(iv_lb(u_box))))
    th_b = iv_abs_ub((ONE - iv.exp(iv_ub(u_box))) / (ONE + iv.exp(iv_ub(u_box))))
    return h_max_on_box(u_box) * iv_max_ub(th_a, th_b)

def h2_box_ub(u_box):
    # |h''(u)| = h(u)*|1 - 6*h(u)| <= h_max(u_box) * max(|1 - 6*h_min|, |1 - 6*h_max|)
    h_lo = h_min_on_box(u_box); h_hi = h_max_on_box(u_box)
    fac = iv_max_ub(iv_abs_ub(ONE - iv.mpf(6) * h_lo), iv_abs_ub(ONE - iv.mpf(6) * h_hi))
    return h_hi * fac

INT_SIG2_TOT = HALF                                   # Exact: int_{-inf}^inf |sigma''(u)| du = 2*sigma'(0) = 1/2!
INT_H2_TOT = TWO / (iv.mpf(3) * iv.sqrt(iv.mpf(3)))   # Exact: int_{-inf}^inf |h''(u)| du = 4/(6*sqrt(3)) = 2/(3*sqrt(3))!
J_SQRT_SIG = cert_J_sqrt_iv(sig2_box_ub, iv.mpf('-0.75'), iv.mpf('0.90'))
J_SQRT_H   = cert_J_sqrt_iv(h2_box_ub,   iv.mpf('-0.75'), iv.mpf('0.90'))

print(f"\n[Lemma G2.2-EM] Certified 2nd-order Euler-Maclaurin constants: J_sqrt(sig) <= {fmt_hi(J_SQRT_SIG,4)}, J_sqrt(h) <= {fmt_hi(J_SQRT_H,4)}", flush=True)

# 2a. Direct discrete-sum certification for q = 1, c = d in {2..10} (covers ALL q=1 with kap >= sqrt(42/11) ~ 1.954!):
print("[Lemma G2.2a] Direct discrete-sum certification for q=1, c=d in {2..10}:", flush=True)
min_H_2a = iv.mpf(999); min_L_2a = iv.mpf(999); max_L_2a = ZERO
for c_int in [2, 3, 4, 5, 6, 7, 8, 9, 10]:
    c_iv = iv.mpf(c_int)
    kap_lo = iv.mpf('0.85') / c_iv
    kap_hi = iv_min_ub(K_G2_q1, iv.sqrt(iv.mpf(42) / c_iv))
    N_k = 10
    c_min_H = iv.mpf(999)
    shift_iv = ZERO if (c_int % 2 == 0) else HALF
    for ik in range(N_k):
        ka = iv_lb(kap_lo + (kap_hi - kap_lo) * iv.mpf(ik) / iv.mpf(N_k))
        kb = iv_ub(kap_lo + (kap_hi - kap_lo) * iv.mpf(ik + 1) / iv.mpf(N_k))
        k_iv = iv_box(ka, kb)
        def M_disc(Lam):
            lL = iv.log(Lam); Ml = ZERO; Mh = ZERO
            for m in range(0, 30):
                x = iv.mpf(m) + shift_iv
                wt = ONE if (m == 0 and c_int % 2 == 0) else TWO
                if 2 * m + (0 if c_int % 2 == 0 else 1) <= c_int:
                    ul = lL + c_in_lo_q1 * (ka / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                    uh = lL + c_in_hi_q1 * (kb / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                else:
                    ul = lL - c_out_hi_q1 * (kb / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
                    uh = lL - c_out_lo_q1 * (ka / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
                Ml += wt * sig_iv(ul); Mh += wt * sig_iv(uh)
            xl = iv.mpf('29.5')
            tt = TWO * Lam * iv.exp(-c_out_lo_q1 * (ka / c_iv) * (xl * xl - c_iv * c_iv / iv.mpf(4))) / (ONE - iv.exp(-c_out_lo_q1 * ka * TWO * xl / c_iv))
            # FIX #74 item 4: multiply tail_sum_Q20 by Lam!
            return Ml, Mh + tt + Lam * tail_sum_Q20
        a_s, b_s = iv.mpf('0.45'), iv.mpf('1.80')
        for _ in range(14):
            mid = HALF * (a_s + b_s)
            if M_disc(mid)[1].b < c_iv.a: a_s = iv_lb(mid)
            else: b_s = iv_ub(mid)
        L_lo = a_s
        a_s, b_s = L_lo, iv.mpf('1.95')
        for _ in range(14):
            mid = HALF * (a_s + b_s)
            if M_disc(mid)[0].a > c_iv.b: b_s = iv_ub(mid)
            else: a_s = iv_lb(mid)
        L_hi = b_s
        _check(M_disc(L_lo)[1].b < c_iv.a and M_disc(L_hi)[0].a > c_iv.b)
        min_L_2a = iv_min_lb(min_L_2a, L_lo); max_L_2a = iv_max_ub(max_L_2a, L_hi)
        lL_iv = iv.log(iv_box(L_lo, L_hi))
        H_lo = ZERO
        for m in range(0, 20):
            x = iv.mpf(m) + shift_iv
            wt = ONE if (m == 0 and c_int % 2 == 0) else TWO
            if 2 * m + (0 if c_int % 2 == 0 else 1) <= c_int:
                u_iv = lL_iv + iv_box(c_in_lo_q1, c_in_hi_q1) * (k_iv / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
            else:
                u_iv = lL_iv - iv_box(c_out_lo_q1, c_out_hi_q1) * (k_iv / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
            H_lo += wt * h_min_on_box(u_iv)
        c_min_H = iv_min_lb(c_min_H, H_lo); min_H_2a = iv_min_lb(min_H_2a, H_lo)
    print(f"  q=1, c=d={c_int}: CERTIFIED H_1+ >= {fmt_lo(c_min_H, 4)}", flush=True)
_check(min_H_2a.a > mp.mpf('0.65'))
_check(iv.log(max_L_2a).b < iv.mpf('.89').a)

# Exact 2nd-order Euler-Maclaurin discretization error functions (ZERO hardcoded numbers!):
def compute_em_disc_iv(Ta, Tb, d_floor_int, q_min_int, kap_cap_iv, X_cap_iv, C_u2, cin_l, cin_h, cout_l, cout_h, lL_box):
    """
    Returns certified 50-digit iv upper bounds (disc_M_over_d, disc_H) for T in [Ta, Tb]:
      |M_q^+ - M_cont| / d <= disc_M_over_d,   |H_q^+ - H_cont| <= disc_H!
    """
    X_bin_cap = iv_min_ub(X_cap_iv, iv.mpf(21) / Ta) if q_min_int == 1 else X_cap_iv
    d_min = iv_max_lb(iv.mpf(d_floor_int), TWO * Ta / X_bin_cap)  # since d = 2*T/X >= 2*Ta/X_bin_cap and d >= d_floor!
    q2_min = iv.mpf(q_min_int * q_min_int)
    # Exact upper bound on kap = X/q^2 <= min(kap_cap, 2*Tb/(d_floor*q^2), (21/Ta if q==1)):
    kap_hi = iv_min_ub(kap_cap_iv, (TWO * Tb) / (iv.mpf(d_floor_int) * q2_min))
    if q_min_int == 1:
        kap_hi = iv_min_ub(kap_hi, iv.mpf(21) / Ta)
    # Also exact upper bound on kap / d = (2*T)/(d^2*q^2) <= min(kap_hi/d_min, 2*Tb/(d_min^2*q^2)):
    kap_over_d = iv_min_ub(kap_hi / d_min, (TWO * Tb) / (d_min * d_min * q2_min))
    T_box = iv_box(Ta, Tb)
    # Term 1: (C_u2/6) * kap * [ INT_G2_TOT + sqrt(2/(cout_l*Ta)) * J_SQRT_G ]
    sfac = iv.sqrt(TWO / (cout_l * Ta))
    em1_M_over_d = (C_u2 / iv.mpf(6)) * kap_over_d * (INT_SIG2_TOT + sfac * J_SQRT_SIG)
    em1_H        = (C_u2 / iv.mpf(6)) * kap_hi     * (INT_H2_TOT   + sfac * J_SQRT_H)
    # Term 2: (C_u2/6) * kap * int_0^inf |g'(u(t))| dt!
    #   For g = sigma: |g'(u)| = h(u);  for g = h: |g'(u)| = |h'(u)| = |sigma''(u)| <= h(u)!
    #   Integrate upper bound on int_0^1 h(u(t)) dt + int_1^inf h(u(t)) dt in 32 bins + exact tail!
    I_g1_M = ZERO; I_g1_H = ZERO
    for k in range(16):
        a = iv.mpf(k) / iv.mpf(16); b = iv.mpf(k + 1) / iv.mpf(16)
        u_iv = lL_box + iv_box(cin_l, cin_h) * (T_box / TWO) * iv_box(ONE - b * b, ONE - a * a)
        I_g1_M += h_max_on_box(u_iv) * (b - a)
        I_g1_H += sig2_box_ub(u_iv) * (b - a)
    tc = iv.sqrt(ONE + iv.mpf(18) / Ta)
    for k in range(24):
        a = ONE + (tc - ONE) * iv.mpf(k) / iv.mpf(24)
        b = ONE + (tc - ONE) * iv.mpf(k + 1) / iv.mpf(24)
        u_iv = lL_box - iv_box(cout_l, cout_h) * (T_box / TWO) * iv_box(a * a - ONE, b * b - ONE)
        I_g1_M += h_max_on_box(u_iv) * (b - a)
        I_g1_H += sig2_box_ub(u_iv) * (b - a)
    tail_t = iv.exp(iv_ub(lL_box) - cout_l * (Ta / TWO) * (tc * tc - ONE)) / (cout_l * Ta * tc)
    I_g1_M += tail_t; I_g1_H += tail_t
    em2_M_over_d = (C_u2 / iv.mpf(6)) * kap_over_d * I_g1_M
    em2_H        = (C_u2 / iv.mpf(6)) * kap_hi     * I_g1_H
    # Both endpoint terms plus the dead sum/integral difference, see §3.2.
    bdy_M = iv.exp(iv_ub(lL_box)) * tail_sum_Q20 / d_min
    bdy_H = iv.exp(iv_ub(lL_box)) * tail_sum_Q20
    return iv_ub(em1_M_over_d + em2_M_over_d + bdy_M), iv_ub(em1_H + em2_H + bdy_H)

def certify_cont_branch(label, d_floor, q_min_int, kap_cap_iv, X_cap_iv, C_u2, cin_l, cin_h, cout_l, cout_h, sl_in, sc_t, rho_cut, T_edges):
    min_H = iv.mpf(999); min_L = iv.mpf(999); max_L = ZERO
    max_disc_H = ZERO
    bin_Lam_table = []  # (Ta, Tb, L_lo, L_hi) for downstream Lemma G2.4 & G2.5!
    lL_prior = iv.mpf([mp.mpf('-0.75'), mp.mpf('0.90')])  # verified self-consistently at end!
    for idx in range(len(T_edges) - 1):
        Ta, Tb = T_edges[idx], T_edges[idx + 1]
        T_iv = iv_box(Ta, Tb)
        disc_M_d, disc_H_bin = compute_em_disc_iv(Ta, Tb, d_floor, q_min_int, kap_cap_iv, X_cap_iv, C_u2, cin_l, cin_h, cout_l, cout_h, lL_prior)
        tc_M = iv.sqrt(ONE + iv.mpf(18) / Ta)
        def Jh(Lv):
            lL = iv.log(Lv); s = ZERO
            for k in range(20):
                a = iv.mpf(k) / iv.mpf(20); b = iv.mpf(k + 1) / iv.mpf(20)
                s += sig_iv(lL + cin_h * (Tb / TWO) * (ONE - a * a)) * (b - a)
            for k in range(36):
                a = ONE + (tc_M - ONE) * iv.mpf(k) / iv.mpf(36); b = ONE + (tc_M - ONE) * iv.mpf(k + 1) / iv.mpf(36)
                s += sig_iv(lL - cout_l * (Ta / TWO) * (a * a - ONE)) * (b - a)
            # FIX #74 item 4: multiply tail_sum_Q20 by Lv!
            return s + Lv * iv.exp(-cout_l * (Ta / TWO) * (tc_M * tc_M - ONE)) / (cout_l * Ta * tc_M) + Lv * tail_sum_Q20
        def Jl(Lv):
            lL = iv.log(Lv); s = ZERO
            for k in range(20):
                a = iv.mpf(k) / iv.mpf(20); b = iv.mpf(k + 1) / iv.mpf(20)
                s += sig_iv(lL + cin_l * (Ta / TWO) * (ONE - b * b)) * (b - a)
            for k in range(36):
                a = ONE + (tc_M - ONE) * iv.mpf(k) / iv.mpf(36); b = ONE + (tc_M - ONE) * iv.mpf(k + 1) / iv.mpf(36)
                s += sig_iv(lL - cout_h * (Tb / TWO) * (b * b - ONE)) * (b - a)
            return s
        a_s, b_s = iv.mpf('0.35'), iv.mpf('1.50')
        for _ in range(13):
            mid = HALF * (a_s + b_s)
            if (Jh(mid) + disc_M_d).b < ONE.a: a_s = iv_lb(mid)
            else: b_s = iv_ub(mid)
        L_lo = a_s
        a_s, b_s = L_lo, iv.mpf('2.45')
        for _ in range(13):
            mid = HALF * (a_s + b_s)
            if (Jl(mid) - disc_M_d).a > ONE.b: b_s = iv_ub(mid)
            else: a_s = iv_lb(mid)
        L_hi = b_s
        _check(iv.log(L_lo).a >= lL_prior.a and iv.log(L_hi).b <= lL_prior.b)
        _check((Jh(L_lo) + disc_M_d).b < ONE.a and (Jl(L_hi) - disc_M_d).a > ONE.b,
               "continuum saddle bracket")
        # Recompute tight disc_H_bin using THIS bin's EXACT [log L_lo, log L_hi]!
        _, disc_H_bin = compute_em_disc_iv(Ta, Tb, d_floor, q_min_int, kap_cap_iv, X_cap_iv, C_u2, cin_l, cin_h, cout_l, cout_h, iv.log(iv_box(L_lo, L_hi)))
        max_disc_H = iv_max_ub(max_disc_H, disc_H_bin)
        min_L = iv_min_lb(min_L, L_lo); max_L = iv_max_ub(max_L, L_hi)
        bin_Lam_table.append((Ta, Tb, L_lo, L_hi))

        X_bin_cap = iv_min_ub(X_cap_iv, iv.mpf(21) / Ta) if q_min_int == 1 else X_cap_iv
        d_min = iv_max_lb(iv.mpf(d_floor), TWO * Ta / X_bin_cap)
        d_over_T = iv_max_lb(TWO / X_bin_cap, iv.mpf(d_floor) / Tb)
        best_H = iv.mpf(999)
        N_L = 10
        tc_H = ONE + iv_min_ub(iv.mpf(8), iv.mpf(6) / iv.sqrt(Ta))
        for iL in range(N_L):
            la = L_lo + (L_hi - L_lo) * iv.mpf(iL) / iv.mpf(N_L)
            lb = L_lo + (L_hi - L_lo) * iv.mpf(iL + 1) / iv.mpf(N_L)
            lL = iv.log(iv_box(la, lb))
            I_lo = ZERO
            for k in range(24):
                a = iv.mpf(k) / iv.mpf(24); b = iv.mpf(k + 1) / iv.mpf(24)
                u_iv = lL + iv_box(cin_l, cin_h) * (T_iv / TWO) * iv_box(ONE - b * b, ONE - a * a)
                I_lo += h_min_on_box(u_iv) * (b - a)
            for k in range(28):
                a = ONE + (tc_H - ONE) * iv.mpf(k) / iv.mpf(28); b = ONE + (tc_H - ONE) * iv.mpf(k + 1) / iv.mpf(28)
                u_iv = lL - iv_box(cout_l, cout_h) * (T_iv / TWO) * iv_box(a * a - ONE, b * b - ONE)
                I_lo += h_min_on_box(u_iv) * (b - a)
            H_t = d_min * I_lo
            H_ftc = ZERO
            if Ta.a >= mp.mpf('1.2'):
                s_in_max = cin_l * (Ta / TWO); inner = ZERO
                for k in range(18):
                    sa = s_in_max * iv.mpf(k) / iv.mpf(18); sb = s_in_max * iv.mpf(k + 1) / iv.mpf(18)
                    h_min = h_min_on_box(lL + iv_box(sa, sb))
                    den = (sl_in / sc_t) * iv.sqrt(ONE - TWO * sa / (cin_h * Tb))
                    inner += (h_min / den) * (sb - sa)
                outer = ZERO
                for k in range(22):
                    sa = iv.mpf(6) * iv.mpf(k) / iv.mpf(22); sb = iv.mpf(6) * iv.mpf(k + 1) / iv.mpf(22)
                    h_min = h_min_on_box(lL - iv_box(sa, sb))
                    den = cout_h * iv.sqrt(ONE + TWO * sb / (cout_l * Ta))
                    outer += (h_min / den) * (sb - sa)
                H_ftc = d_over_T * (inner + outer)
            H_net_val = iv_max_lb(H_t, H_ftc) - disc_H_bin
            best_H = iv_min_lb(best_H, H_net_val)
        min_H = iv_min_lb(min_H, best_H)

    # Analytic T >= T_end = 14.0 tail (ZERO hardcoded disc_T_coeff or T_Ig1_ub!):
    T_end = T_edges[-1]
    X_tail_cap = iv_min_ub(X_cap_iv, iv.mpf(21) / T_end) if q_min_int == 1 else X_cap_iv
    kap_tail = iv_min_ub(kap_cap_iv, iv.mpf(21) / T_end) if q_min_int == 1 else kap_cap_iv
    _check((TWO / X_tail_cap).a >= ONE.b)  # Guarantees d/T = 2/X >= 1 on T >= T_end!
    sfac_e = iv.sqrt(TWO / (cout_l * T_end))
    # Exact certified 50-digit iv FTC upper bound on T * int_0^{2*L/c} |g'(u(t))| dt <= T * int h(u(t)) dt for ALL T >= T_end:
    #   - Outer t in [1, 2*L/c] (Q < 0.20): -U'(x,0) >= (sinc(2*pi*rho_cut)/1.20)*(2*kap/c)*x => -u'(t) >= c_sl_out*T*t >= c_sl_out*T,
    #     so T * int_1^{...} h(u(t)) dt <= (1/c_sl_out) * int_{-inf}^{lL} h(u) du <= 1 / c_sl_out!
    #   - Inner t in [0.5, 1]: -U'(x,0) >= sinc(th_c)*(2*kap/c)*x => -u'(t) >= 0.5*sc_t*T,
    #     so T * int_{0.5}^1 h(u(t)) dt <= (2/sc_t) * int_{lL}^inf h(u) du <= 2 / sc_t!
    #   - Inner t in [0, 0.5]: u(t) >= lL_prior.a + (3/8)*cin_l*T, h(u) <= exp(-u),
    #     so T * int_0^{0.5} h(u(t)) dt <= 0.5 * T * exp(-lL_prior.a - 0.375*cin_l*T) (decreasing for T >= 14 since 0.375*cin_l > 1/14)!
    _check((iv.mpf('0.375') * cin_l * T_end).a > ONE.b)
    c_sl_out = iv_lb((iv.sin(TWO * PI * rho_cut) / (TWO * PI * rho_cut)) / (ONE + Q_cut))
    T_Ig1_ub = iv_ub(ONE / c_sl_out + TWO / sc_t + HALF * T_end * iv.exp(-iv_lb(lL_prior) - iv.mpf('0.375') * cin_l * T_end))
    # Note T/d = (1/2)*X <= (1/2)*X_tail_cap <= 1.0!
    disc_T_coeff = iv_ub((C_u2 / iv.mpf(6)) * kap_tail * (INT_SIG2_TOT + sfac_e * J_SQRT_SIG + T_Ig1_ub / T_end)
                         + iv.mpf('2.6') * (HALF * X_tail_cap) * tail_sum_Q20)
    disc_H_tail  = iv_ub((C_u2 / iv.mpf(6)) * kap_tail * (INT_H2_TOT   + sfac_e * J_SQRT_H   + T_Ig1_ub / T_end)
                         + iv.mpf('2.6') * tail_sum_Q20)
    max_disc_H = iv_max_ub(max_disc_H, disc_H_tail)

    # Bound the part s >= .35*cin_l*T_end for every T >= T_end, see §3.2.
    cut = iv.mpf('.35') * cin_l * T_end
    _check((TWO * (ONE + iv.exp(-cut)) / (iv.sqrt(iv.mpf('.30')) * cin_l * T_end)).b
           < iv.mpf('.60').a)
    def tail_hi_gap(Lv):
        lL = iv.log(Lv)
        pos_hi = ZERO
        for k in range(20):
            sa = iv.mpf(6) * iv.mpf(k) / iv.mpf(20); sb = iv.mpf(6) * iv.mpf(k + 1) / iv.mpf(20)
            pos_hi += sig_iv(lL - sb) / (cout_h * iv.sqrt(ONE + TWO * sb / (cout_l * T_end))) * (sb - sa)
        neg_hi = ZERO
        s_cut = cut
        for k in range(20):
            sa = s_cut * iv.mpf(k) / iv.mpf(20); sb = s_cut * iv.mpf(k + 1) / iv.mpf(20)
            neg_hi += sig_iv(-lL - sa) / (cin_l * iv.sqrt(ONE - TWO * sb / (cin_l * T_end))) * (sb - sa)
        neg_hi += T_end * iv.mpf('0.60') * sig_iv(-lL - s_cut)
        return (pos_hi - neg_hi - disc_T_coeff).a

    def tail_lo_gap(Lv):
        lL = iv.log(Lv)
        pos_lo = ZERO
        s_in = cin_l * T_end / TWO
        for k in range(20):
            sa = s_in * iv.mpf(k) / iv.mpf(20); sb = s_in * iv.mpf(k + 1) / iv.mpf(20)
            pos_lo += sig_iv(-lL - sb) / (sl_in / sc_t) * (sb - sa)
        # FIX #74 item 4: Lv * T_end * tail_sum_Q20!
        neg_lo = iv.log(ONE + Lv) / cout_l + Lv * T_end * tail_sum_Q20
        return (pos_lo - neg_lo - disc_T_coeff).a

    ah, bh = iv.mpf(1), iv.mpf('2.60')
    for _ in range(15):
        mid = HALF * (ah + bh)
        if tail_hi_gap(mid) > mp.mpf('0.005'): bh = iv_ub(mid)
        else: ah = iv_lb(mid)
    L_e_hi = bh
    al, bl = iv.mpf('0.35'), iv.mpf(1)
    for _ in range(15):
        mid = HALF * (al + bl)
        if tail_lo_gap(mid) > mp.mpf('0.005'): al = iv_lb(mid)
        else: bl = iv_ub(mid)
    L_e_lo = al
    _check(tail_hi_gap(L_e_hi) > 0 and tail_lo_gap(L_e_lo) > 0)
    _check(L_e_hi.a >= ONE.b and iv.log(L_e_hi).b <= lL_prior.b
           and iv.log(L_e_lo).a >= lL_prior.a, "tail saddle bracket")

    best_H_cont_end = iv.mpf(999)
    for iL in range(16):
        la = L_e_lo + (L_e_hi - L_e_lo) * iv.mpf(iL) / iv.mpf(16)
        lb = L_e_lo + (L_e_hi - L_e_lo) * iv.mpf(iL + 1) / iv.mpf(16)
        lL = iv.log(iv_box(la, lb))
        s_in_max = cin_l * (T_end / TWO); inner = ZERO
        for k in range(20):
            sa = s_in_max * iv.mpf(k) / iv.mpf(20); sb = s_in_max * iv.mpf(k + 1) / iv.mpf(20)
            inner += (h_min_on_box(lL + iv_box(sa, sb)) / (sl_in / sc_t)) * (sb - sa)
        outer = ZERO
        for k in range(24):
            sa = iv.mpf(6) * iv.mpf(k) / iv.mpf(24); sb = iv.mpf(6) * iv.mpf(k + 1) / iv.mpf(24)
            den = cout_h * iv.sqrt(ONE + TWO * sb / (cout_l * T_end))
            outer += (h_min_on_box(lL - iv_box(sa, sb)) / den) * (sb - sa)
        best_H_cont_end = iv_min_lb(best_H_cont_end, inner + outer)
    H_end_net = iv_lb(best_H_cont_end - disc_H_tail)
    min_H = iv_min_lb(min_H, H_end_net)
    min_L = iv_min_lb(min_L, L_e_lo); max_L = iv_max_ub(max_L, L_e_hi)
    print(f"  {label}: Lam_* in [{fmt_lo(min_L,3)}, {fmt_hi(max_L,3)}] (tail [{fmt_lo(L_e_lo,3)},{fmt_hi(L_e_hi,3)}]), "
          f"H_cont_end >= {fmt_lo(best_H_cont_end,4)}, max_disc_H <= {fmt_hi(max_disc_H,4)} => H_q+ >= {fmt_lo(min_H,4)}", flush=True)
    return min_H, min_L, max_L, L_e_lo, L_e_hi, best_H_cont_end, max_disc_H, bin_Lam_table

print("\n[Lemma G2.2b & G2.2c] Exact 2nd-Order Euler-Maclaurin + Narrow-bin t-integral / FTC:", flush=True)
T_edges_fine = [iv.mpf(s) for s in ['0.425', '0.47', '0.52', '0.58', '0.65', '0.72', '0.80', '0.89', '0.99',
                                    '1.10', '1.22', '1.35', '1.50', '1.66', '1.84', '2.04', '2.26', '2.50',
                                    '2.78', '3.10', '3.45', '3.85', '4.30', '4.85', '5.50', '6.30', '7.30',
                                    '8.50', '10.0', '12.0', '14.0']]
kap_cap_2b = iv_ub(iv.sqrt(iv.mpf(42) / iv.mpf(11)))  # Since c >= 11 and c*kap^2 < 42 => kap < sqrt(42/11) < 1.9541 < 2.0!
H_2b, L_lo_2b, L_hi_2b, Le_lo_2b, Le_hi_2b, Hend_2b, discH_2b, bins_2b = certify_cont_branch(
    "[2b] q=1, c>=11", 11, 1, kap_cap_2b, kap_cap_2b, C_u2_q1, c_in_lo_q1, c_in_hi_q1, c_out_lo_q1, c_out_hi_q1, slope_in_q1, sinc_thc_q1, rho_q1, T_edges_fine)
H_2c, L_lo_2c, L_hi_2c, Le_lo_2c, Le_hi_2c, Hend_2c, discH_2c, bins_2c = certify_cont_branch(
    "[2c] q>=2, d>=2", 2, 2, kap_q2_max, K_G2, C_u2_q2, c_in_lo_q2, c_in_hi_q2, c_out_lo_q2, c_out_hi_q2, slope_in_q2, sinc_thc_q2, rho_q2, T_edges_fine)
_check(H_2b.a > mp.mpf('0.55') and H_2c.a > mp.mpf('0.55'))

# Pre-widen ALL Lambda intervals by exp(+-eps_rad_shift) so Lemmas G2.3, G2.4, G2.5 hold LITERALLY at the
# Pigeonhole-Annulus radius lam_tilde in [lam_*(1 - eps_rad/n), lam_*(1 + eps_rad/n)] (Lemma G2.7)!
# Since q <= c <= n/3 and eps_rad = 1e-4: |log(Lam_tilde / Lam_*)| = q*|log(1 +- eps_rad/n)| <= 0.34*eps_rad!
eps_rad = iv.mpf('1e-4')
dl_rad = iv_ub(iv.mpf('0.35') * eps_rad)
_check((-(N0 / iv.mpf(3)) * iv.log(ONE - eps_rad / N0)).b < dl_rad.a)
rad_dn = iv_lb(iv.exp(-dl_rad)); rad_up = iv_ub(iv.exp(dl_rad))
L_lo_2b = iv_lb(L_lo_2b * rad_dn); L_hi_2b = iv_ub(L_hi_2b * rad_up)
L_lo_2c = iv_lb(L_lo_2c * rad_dn); L_hi_2c = iv_ub(L_hi_2c * rad_up)
Le_lo_2c = iv_lb(Le_lo_2c * rad_dn); Le_hi_2c = iv_ub(Le_hi_2c * rad_up)
bins_2c = [(Ta, Tb, iv_lb(Ll * rad_dn), iv_ub(Lh * rad_up)) for (Ta, Tb, Ll, Lh) in bins_2c]
# Also shift H_min by exp(-dl_rad) (since |h'(u)/h(u)| = |tanh(u/2)| < 1 => H_q^+(Lam_tilde) >= exp(-dl_rad)*H_q^+(Lam_*)!):
H_2a_tilde = iv_lb(min_H_2a * rad_dn)
H_2b_tilde = iv_lb(H_2b * rad_dn)
H_2c_tilde = iv_lb(H_2c * rad_dn)
Hend_2c_tilde = iv_lb(Hend_2c * rad_dn)

# ==========================================================================
# LEMMA G2.3: Conjugate-Pair Phase Factor (FIX #74 item 2: P^2-monotone!)
# ==========================================================================
def certify_E_phase_iv(q_min_int, d_min_int, rho_in, C_p, A_o, cin_l, cin_h, cout_l, cos2_min, L_lo_iv, L_hi_iv):
    q_min_iv = iv.mpf(q_min_int); d_min_iv = iv.mpf(d_min_int)
    q2_iv = q_min_iv * q_min_iv; q4_iv = q2_iv * q2_iv
    E_tot_max = ZERO; Delta_max = ZERO
    T_bins_ph = [iv.mpf(s) for s in ['0.425', '0.50', '0.60', '0.72', '0.88', '1.08', '1.35', '1.70', '2.15', '2.75',
                                     '3.40', '4.10', '4.90', '5.80', '6.80', '7.90', '9.20', '10.7', '12.4', '14.3',
                                     '16.5', '19.0', '22.0']]
    # Refine the q=1 quadrature without moving its endpoints.
    T_bins_ph = [v for a, b in zip(T_bins_ph, T_bins_ph[1:])
                 for v in (a, HALF * (a + b))] + [T_bins_ph[-1]]
    lL_lo = iv_lb(iv.log(L_lo_iv)); lL_hi = iv_ub(iv.log(L_hi_iv))
    _check(q_min_int == 1 and lL_lo.a >= iv.mpf('-.75').b and lL_hi.b <= iv.mpf('.90').a)
    _check((A_o / 4) ** 2 >= C_p * A_o / 6, "unimodal outer majorant")
    w_max = iv.mpf(20)
    for ib in range(len(T_bins_ph) - 1):
        Ta, Tb = T_bins_ph[ib], T_bins_ph[ib + 1]
        # Exact upper bound on X = q^2*kap in this T-bin:
        X_cap_ph = kap_cap_2b if q_min_int == 1 else K_G2
        q2k_hi = iv_min_ub(X_cap_ph, TWO * Tb / d_min_iv)
        if q_min_int == 1:
            q2k_hi = iv_min_ub(q2k_hi, iv.mpf(21) / Ta)  # c*kap^2 = 2*T*kap < 42 => kap < 21/T!
        # FIX #74 item 2: NEVER drop X^2 via min(1, ...) — keep pure P^2 proportional to X^2 so (1/X)*P^2 is LINEAR in X!
        # Inner [0, c/2]: (1/X) * (0.5*rho_in*(X/q^2)*v)^2 = X * (0.5*rho_in/q^2 * v)^2!
        s_in = ZERO; pk_in = ZERO
        N_in = 80
        for k in range(N_in):
            ta = iv.mpf(k) / iv.mpf(N_in); tb = iv.mpf(k + 1) / iv.mpf(N_in)
            v_lo = cin_l * (Ta / TWO) * (ONE - tb * tb)
            v_hi = cin_h * (Tb / TWO) * (ONE - ta * ta)
            s_sh = ZERO if (v_lo + lL_lo).a <= 0 else (sinh_iv(HALF * (v_lo + lL_lo)) ** 2)
            coeff_in = (HALF * rho_in * tb * v_hi / q2_iv) ** 2
            val_over_X = coeff_in / (s_sh + cos2_min)
            s_in += Tb * q2k_hi * val_over_X * (tb - ta)
            pk_in = iv_max_ub(pk_in, (q2k_hi ** 2) * val_over_X)
        e_in_bin = s_in + pk_in / q_min_iv

        # Outer [c/2, L]: exact w = 2*T*y*(1+y), P_hi = (X/q^2) * Q_w -> (1/X)*P^2 = X * (Q_w/q^2)^2 (strictly increasing in X!)
        N_out = 200; dw = w_max / iv.mpf(N_out)
        s_out = ZERO; pk_out = ZERO
        for k in range(N_out):
            wa = dw * iv.mpf(k); wb = dw * iv.mpf(k + 1)
            v_lo = cout_l * wa
            s_sh = ZERO if (v_lo - lL_hi).a <= 0 else (sinh_iv(HALF * (v_lo - lL_hi)) ** 2)
            sq_a = iv.sqrt(ONE + TWO * wb / Ta); sq_b = iv.sqrt(ONE + TWO * wb / Tb)
            Ty_hi = wb / (ONE + sq_b)
            Ty2_hi = (wb / TWO) * (sq_a - ONE) / (sq_a + ONE)
            Ty3_hi = Ty2_hi * HALF * (sq_a - ONE)
            Q_w = (C_p * Ty_hi + A_o * (Ty2_hi / iv.mpf(4) + Ty3_hi / iv.mpf(6))) / q2_iv
            val_over_X = (Q_w ** 2) / (s_sh + cos2_min)
            jac_o = ONE / iv.sqrt(ONE + TWO * wa / Tb)
            s_out += q2k_hi * jac_o * val_over_X * dw
            pk_out = iv_max_ub(pk_out, (q2k_hi ** 2) * val_over_X)
        # FIX #74 item 2: P^2-monotone outer tail w >= w_max = 20 (NO sin^2 <= 1 dropping X^2!!):
        # For w >= 20: Ty <= w/2, Ty^2 <= w/2, Ty^3 <= w^(3/2)/(2*sqrt(2*Ta)) => Q_w <= (c1*w + c2*w^(3/2)) / q^2!
        # And sinh^2(0.5*(cout_l*w - lL_hi)) >= 0.25*exp(cout_l*w - lL_hi)*(1 - exp(-(cout_l*20 - lL_hi)))^2!
        c1_t = (HALF * C_p + A_o / iv.mpf(8)) / q2_iv
        c2_t = (A_o / (iv.mpf(12) * iv.sqrt(TWO * Ta))) / q2_iv
        # (c1*w + c2*w^1.5)^2 <= 2*(c1^2*w^2 + c2^2*w^3), integrated against 4*exp(lL_hi - cout_l*w) dw on [20, inf):
        e_w20 = iv.exp(lL_hi - cout_l * w_max)
        sh_fac = ONE / ((ONE - e_w20) ** 2)
        I_w2 = (w_max ** 2 / cout_l + TWO * w_max / (cout_l ** 2) + TWO / (cout_l ** 3)) * e_w20
        I_w3 = (w_max ** 3 / cout_l + iv.mpf(3) * (w_max ** 2) / (cout_l ** 2) + iv.mpf(6) * w_max / (cout_l ** 3) + iv.mpf(6) / (cout_l ** 4)) * e_w20
        tail_o = iv.mpf(4) * sh_fac * q2k_hi * TWO * ((c1_t ** 2) * I_w2 + (c2_t ** 2) * I_w3)
        # On w >= 20 both w^2 exp(-cout_l*w) and w^3 exp(-cout_l*w) decrease.
        pk_out = iv_max_ub(pk_out, 4 * sh_fac * e_w20 * q2k_hi ** 2
                           * (c1_t * w_max + c2_t * w_max ** iv.mpf('1.5')) ** 2)
        e_out_bin = s_out + pk_out / q_min_iv + tail_o
        E_tot_max = iv_max_ub(E_tot_max, e_in_bin + e_out_bin)
        Delta_max = iv_max_ub(Delta_max, iv_max_ub(pk_in, pk_out))

    # Analytic T >= 22.0 tail (FIX #74 item 2: exact T-independent [8.8, 0.40*T] + decreasing [0, sqrt(0.20)]!):
    T_t = iv.mpf(22)
    q2k_t = iv_min_ub(K_G2_q1, iv.mpf(21) / T_t) if q_min_int == 1 else K_G2
    dw = iv.mpf('0.10'); s_in_t = ZERO; s_out_t = ZERO; pk_i_t = ZERO; pk_o_t = ZERO
    # Inner w in [0, 8.8] (so 2*w/T <= 17.6/22 = 0.80 => jac <= sqrt(5) for ALL T >= 22!):
    for k in range(88):
        wa = dw * iv.mpf(k); wb = dw * iv.mpf(k + 1)
        v_lo_i = cin_l * wa; v_hi_i = cin_h * wb
        s_sh_i = ZERO if (v_lo_i + lL_lo).a <= 0 else (sinh_iv(HALF * (v_lo_i + lL_lo)) ** 2)
        val_over_X = ((HALF * rho_in * v_hi_i / q2_iv) ** 2) / (s_sh_i + cos2_min)
        jac_i = ONE / iv.sqrt(ONE - TWO * wb / T_t)
        s_in_t += q2k_t * jac_i * val_over_X * dw
        pk_i_t = iv_max_ub(pk_i_t, (q2k_t ** 2) * val_over_X)
    # Inner middle w in [8.8, 0.40*T]: 1/sqrt(1 - 2w/T) <= sqrt(5) INDEPENDENT OF T!
    # Integrate w^2 * exp(-cin_l*w) from w = 8.8 to inf (strictly valid for ALL T >= 22!):
    w_88 = iv.mpf('8.8')
    e_i88 = iv.exp(-(cin_l * w_88 + lL_lo))
    sh_i88 = ONE / ((ONE - e_i88) ** 2)
    I_i88_w2 = (w_88 ** 2 / cin_l + TWO * w_88 / (cin_l ** 2) + TWO / (cin_l ** 3)) * e_i88
    s_in_mid = iv.mpf(4) * sh_i88 * iv.sqrt(iv.mpf(5)) * q2k_t * ((HALF * rho_in * cin_h / q2_iv) ** 2) * I_i88_w2
    # Inner core t in [0, sqrt(0.20)]: v >= 0.40*cin_l*T, v_hi <= 0.50*cin_h*T!
    # Integrand <= sqrt(0.20) * T * q2k_t * (0.25*rho_in*cin_h*T / q^2)^2 * 4 * exp(-(0.40*cin_l*T + lL_lo)) / (1 - e^{-8.8})^2!
    # Check T^3 * exp(-0.40*cin_l*T) is STRICTLY DECREASING for ALL T >= 22 (d/dT log = 3/T - 0.40*cin_l < 0!):
    _check((iv.mpf(3) / T_t - iv.mpf('0.40') * cin_l).b < 0)
    s_in_core = (iv.sqrt(iv.mpf('0.20')) * T_t * q2k_t * ((iv.mpf('0.25') * rho_in * cin_h * T_t / q2_iv) ** 2)
                 * iv.mpf(4) * sh_i88 * iv.exp(-(iv.mpf('0.40') * cin_l * T_t + lL_lo)))
    # Also check peak on w >= 8.8: w^2 * exp(-cin_l*w) is strictly decreasing for w >= 2/cin_l (~2.1 < 8.8!), so max at w = 8.8:
    pk_i_t = iv_max_ub(pk_i_t, (q2k_t ** 2) * ((HALF * rho_in * cin_h * w_88 / q2_iv) ** 2) * iv.mpf(4) * sh_i88 * e_i88)
    s_in_t += s_in_mid + s_in_core

    # Outer w in [0, 20] + P^2-monotone tail w >= 20:
    for k in range(200):
        wa = dw * iv.mpf(k); wb = dw * iv.mpf(k + 1)
        v_lo_o = cout_l * wa
        s_sh_o = ZERO if (v_lo_o - lL_hi).a <= 0 else (sinh_iv(HALF * (v_lo_o - lL_hi)) ** 2)
        sq_a = iv.sqrt(ONE + TWO * wb / T_t)
        Ty_hi = wb / TWO; Ty2_hi = (wb / TWO) * (sq_a - ONE) / (sq_a + ONE); Ty3_hi = Ty2_hi * HALF * (sq_a - ONE)
        Q_w = (C_p * Ty_hi + A_o * (Ty2_hi / iv.mpf(4) + Ty3_hi / iv.mpf(6))) / q2_iv
        val_over_X = (Q_w ** 2) / (s_sh_o + cos2_min)
        s_out_t += q2k_t * val_over_X * dw
        pk_o_t = iv_max_ub(pk_o_t, (q2k_t ** 2) * val_over_X)
    c1_t = (HALF * C_p + A_o / iv.mpf(8)) / q2_iv
    c2_t = (A_o / (iv.mpf(12) * iv.sqrt(TWO * T_t))) / q2_iv
    e_w20 = iv.exp(lL_hi - cout_l * w_max)
    sh_fac = ONE / ((ONE - e_w20) ** 2)
    I_w2 = (w_max ** 2 / cout_l + TWO * w_max / (cout_l ** 2) + TWO / (cout_l ** 3)) * e_w20
    I_w3 = (w_max ** 3 / cout_l + iv.mpf(3) * (w_max ** 2) / (cout_l ** 2) + iv.mpf(6) * w_max / (cout_l ** 3) + iv.mpf(6) / (cout_l ** 4)) * e_w20
    tail_ot = iv.mpf(4) * sh_fac * q2k_t * TWO * ((c1_t ** 2) * I_w2 + (c2_t ** 2) * I_w3)
    pk_o_t = iv_max_ub(pk_o_t, 4 * sh_fac * e_w20 * q2k_t ** 2
                       * (c1_t * w_max + c2_t * w_max ** iv.mpf('1.5')) ** 2)
    e_tail = (s_in_t + pk_i_t / q_min_iv) + (s_out_t + pk_o_t / q_min_iv + tail_ot)
    E_tot_max = iv_max_ub(E_tot_max, e_tail)
    Delta_max = iv_max_ub(Delta_max, iv_max_ub(pk_i_t, pk_o_t))
    return iv_ub(E_tot_max), iv_ub(Delta_max)

def certify_E_phase_q1_small(cos2_min):
    mx = ZERO; dmax = ZERO
    for c_int in [2, 3, 4, 5, 6, 7, 8, 9, 10]:
        c_iv = iv.mpf(c_int)
        kap_lo = iv.mpf('0.85') / c_iv
        kap_hi_c = iv_min_ub(K_G2_q1, iv.sqrt(iv.mpf(42) / c_iv))
        shift_iv = ZERO if (c_int % 2 == 0) else HALF
        N_k = 28
        for ik in range(N_k):
            ka = iv_lb(kap_lo + (kap_hi_c - kap_lo) * iv.mpf(ik) / iv.mpf(N_k))
            kb = iv_ub(kap_lo + (kap_hi_c - kap_lo) * iv.mpf(ik + 1) / iv.mpf(N_k))
            def M_d(Lam):
                lL = iv.log(Lam); Ml = ZERO; Mh = ZERO
                for m in range(0, 32):
                    x = iv.mpf(m) + shift_iv; wt = ONE if (m == 0 and c_int % 2 == 0) else TWO
                    if 2 * m + (0 if c_int % 2 == 0 else 1) <= c_int:
                        ul = lL + c_in_lo_q1 * (ka / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                        uh = lL + c_in_hi_q1 * (kb / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                    else:
                        ul = lL - c_out_hi_q1 * (kb / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
                        uh = lL - c_out_lo_q1 * (ka / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
                    Ml += wt * sig_iv(ul); Mh += wt * sig_iv(uh)
                xl = iv.mpf('31.5')
                tt = TWO * Lam * iv.exp(-c_out_lo_q1 * (ka / c_iv) * (xl * xl - c_iv * c_iv / iv.mpf(4))) / (ONE - iv.exp(-c_out_lo_q1 * ka * TWO * xl / c_iv))
                return Ml, Mh + tt + Lam * tail_sum_Q20
            a_s, b_s = iv.mpf('0.45'), iv.mpf('1.80')
            for _ in range(12):
                mid = HALF * (a_s + b_s)
                if M_d(mid)[1].b < c_iv.a: a_s = iv_lb(mid)
                else: b_s = iv_ub(mid)
            lL_lo_b = iv_lb(iv.log(a_s) - dl_rad)
            a_s2, b_s2 = a_s, iv.mpf('1.95')
            for _ in range(12):
                mid = HALF * (a_s2 + b_s2)
                if M_d(mid)[0].a > c_iv.b: b_s2 = iv_ub(mid)
                else: a_s2 = iv_lb(mid)
            lL_hi_b = iv_ub(iv.log(b_s2) + dl_rad)
            _check(M_d(a_s)[1].b < c_iv.a and M_d(b_s2)[0].a > c_iv.b,
                   "small q=1 phase saddle bracket")
            _check(lL_hi_b.b < iv.mpf('.90').a)
            tot = ZERO
            for m in range(0, 32):
                x = iv.mpf(m) + shift_iv
                if x.a == 0: continue
                if 2 * m + (0 if c_int % 2 == 0 else 1) <= c_int:
                    v_lo = c_in_lo_q1 * (ka / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                    v_hi = c_in_hi_q1 * (kb / c_iv) * (c_iv * c_iv / iv.mpf(4) - x * x)
                    s_sh = ZERO if (v_lo + lL_lo_b).a <= 0 else (sinh_iv(HALF * (v_lo + lL_lo_b)) ** 2)
                    arg = (rho_psi_q1 * kb * v_hi * x / c_iv) ** 2
                else:
                    dm = x - c_iv / TWO
                    v_lo = c_out_lo_q1 * (ka / c_iv) * (x * x - c_iv * c_iv / iv.mpf(4))
                    s_sh = ZERO if (v_lo - lL_hi_b).a <= 0 else (sinh_iv(HALF * (v_lo - lL_hi_b)) ** 2)
                    dpsi_hi = C_psi_q1 * kb * kb * dm + A_out_q1 * (kb * kb / (c_iv * c_iv)) * (c_iv * dm * dm / iv.mpf(4) + (dm ** 3) / iv.mpf(6))
                    arg = (HALF * dpsi_hi) ** 2
                term = arg / (s_sh + cos2_min)
                tot += term; dmax = iv_max_ub(dmax, term)
            v32 = c_out_lo_q1 * (ka / c_iv) * (iv.mpf(1024) - c_iv * c_iv / iv.mpf(4))
            step32 = c_out_lo_q1 * ka * iv.mpf(64) / c_iv
            e32 = iv.exp(-(v32 - lL_hi_b))
            _check(e32.b < mp.mpf('0.2'))
            tail32 = iv.mpf(4) * e32 / (((ONE - e32) ** 2) * (ONE - iv.exp(-step32)))
            dmax = iv_max_ub(dmax, 4 * e32 / (ONE - e32) ** 2)
            tot += tail32
            mx = iv_max_ub(mx, tot)
    return iv_ub(mx), iv_ub(dmax)

# The q >= 2 branch uses the real-axis estimate in G2-4-ROOT-BOUND.md.
# This includes Q >= .20 separately and holds along phase interpolation.
def certify_paired_phase_q2_iv():
    _check(alp1_q2.b < iv.mpf('.08').a and K_G2.b <= TWO.a)
    _check(c_out_lo_q2.a > iv.mpf('.90').b and c_in_lo_q2.a > iv.mpf('.99966').b)
    _check(c_in_hi_q2.b < iv.mpf('1.00186').a)
    _check(iv.log(L_lo_2c).a > iv.mpf('-.60').b and iv.log(L_hi_2c).b < iv.mpf('.60').a)
    amax = iv.mpf('.08')
    sinc = iv.sin(amax) / amax
    geom = TWO / (PI * (sinc * iv.cos(amax)) ** 3)
    # q = 2 forces p >= 3/2, while q >= 3 allows p > 1.
    _check((geom * (TWO / 3 + TWO / 5)).b < iv.mpf('.70').a)
    _check((geom * (ONE + HALF) * 4 / 9).b < iv.mpf('.70').a)
    k = iv.mpf(7) / 480
    b = iv.mpf('.90')
    ce = 4 * iv.exp(iv.mpf('.60')) / 3
    scale = ce * (k ** 2)
    m2 = (TWO / b) ** 2 * iv.exp(-TWO)
    m3 = (iv.mpf(3) / b) ** 3 * iv.exp(iv.mpf(-3))
    pk_i = scale * 4 * m2
    pk_o = scale * 4 * (m2 + m3)
    integral = scale * (9 / (b ** 3) + 3 / (b ** 4))
    # All dead-zone samples together, even before pairing and q normalization.
    decay = iv.log(ONE + Q_cut)
    _check((N0 * decay).a > ONE.b)
    dead = 4 * ce * N0 * iv.exp(-N0 * decay)
    total = iv_ub(integral + (pk_i + pk_o) / TWO + dead)
    peak = iv_ub(pk_o + dead)
    _check(total.b < iv.mpf('.014').a and peak.b < iv.mpf('.006').a)
    return total, peak


eps_ph_q2, dmax_q2 = certify_paired_phase_q2_iv()
cos2_q1_pk = iv.cos(iv.mpf('0.875')) ** 2
_check(cos2_q1_pk.a > iv.mpf('.40').b)
# The outer Gaussian majorant is only used up to Q=.20. Pay for the
# remaining positive samples separately for both denominators in §3.3.
K_min_q1 = (3 - 4 * iv.sin(thc_q1) ** 2) * TWO * iv.cos(thc_q1)
_check(Q_min_q1.a > iv.mpf('.50').b)
_check((4 * PI * iv.sqrt(Q_cut * K_min_q1) * iv.cos(PI * rho_q1) / 3).a > 4)
e_dead_q1 = iv.exp(iv.mpf('.90')) * (ONE + Q_cut) ** (-N0 / TWO)
dead_phase_q1 = iv_ub(4 * (e_dead_q1 / (ONE - iv.exp(-iv.mpf(4)))
                          + iv.exp(iv.mpf('.90')) * N0 * iv.mpf('1.5') ** (-N0 / TWO))
                      / (ONE - e_dead_q1) ** 2)
_check(dead_phase_q1.b < iv.mpf('.000061').a)
q1_pk_sm, dm_pk_sm = certify_E_phase_q1_small(cos2_q1_pk)
q1_pk_lg, dm_pk_lg = certify_E_phase_iv(1, 11, rho_psi_q1, C_psi_q1, A_out_q1, c_in_lo_q1, c_in_hi_q1, c_out_lo_q1, cos2_q1_pk, L_lo_2b, L_hi_2b)
q1_amgm_sm, _ = certify_E_phase_q1_small(ONE)
q1_amgm_lg, _ = certify_E_phase_iv(1, 11, rho_psi_q1, C_psi_q1, A_out_q1, c_in_lo_q1, c_in_hi_q1, c_out_lo_q1, ONE, L_lo_2b, L_hi_2b)
dm_pk_q1 = iv_max_ub(dead_phase_q1, iv_max_ub(dm_pk_sm, dm_pk_lg))
_check(dmax_q2.b < mp.mpf('0.50') and dm_pk_q1.b < mp.mpf('0.50'))
eps_ph_q2_log = iv_ub(eps_ph_q2 / (ONE - dmax_q2))
_check(eps_ph_q2_log.b < iv.mpf(".015").a)
eps_ph_q1_pk_log = iv_ub((iv_max_ub(q1_pk_sm, q1_pk_lg) + dead_phase_q1) / (ONE - dm_pk_q1))
S_amgm_q1 = iv_ub(iv_max_ub(q1_amgm_sm, q1_amgm_lg) + dead_phase_q1)
eps_ph_q1_md_log = iv_ub(HALF * S_amgm_q1)
eps_far_q1 = S_amgm_q1
print(f"\n[Lemma G2.3] PASS (50-digit iv P^2-monotone E_phase, certified Delta_max < 1, ALL T >= 0.425):", flush=True)
print(f"  q >= 2 (|psi| <= 2pi/3): Delta_max <= {fmt_hi(dmax_q2,4)}, |(1/q) log E_phase| <= {fmt_hi(eps_ph_q2_log)}")
print(f"  q =  1 (|psi| <= 1.75):  Delta_max <= {fmt_hi(dm_pk_q1,4)}, |log E_phase| <= {fmt_hi(eps_ph_q1_pk_log)}")
print(f"  q =  1 AM-GM (cos2=1):   S_amgm <= {fmt_hi(S_amgm_q1)} => eps_mid <= {fmt_hi(eps_ph_q1_md_log)}, eps_far <= {fmt_hi(eps_far_q1)}", flush=True)

# ==========================================================================
# LEMMA G2.4: Both signs of the Fourier frequency via local inversion
# ==========================================================================
# See G2-4-ROOT-BOUND.md for the analytic estimates, choice of branches,
# filtering of the q-lattice, residue counts and monotonicity reductions.
def _g24_major(r):
    return 8 * (-iv.log(ONE - r / TWO) - r / TWO) / (r ** 2)


def _g24_model(A):
    c = iv.mpf('1.61')
    return PI * A * iv.sqrt(TWO / (iv.sqrt(c ** 2 + A ** 2) + c))


def _g24_cost(A):
    return -TWO * iv.log(ONE - iv.exp(-iv.mpf('.91') * _g24_model(A)))


def certify_both_signs_iv():
    D = iv.mpf
    S0, h0, L0 = D('.997'), D('.086'), D(73)
    sinc = iv.sin(D('.08')) / D('.08')
    _check((sinc ** 2).a > S0.b and (ONE / (3 * sinc)).b < D('.34').a)
    _check(((D(16) / 15) / (8 * PI * S0)).b < D('.043').a)
    _check(((D(3) / 2) / (18 * PI * S0)).b < D('.043').a)
    _check((TWO * PI / h0).a > L0.b)
    _check((4 * PI ** 2 * S0 / 9).a > D('4.37').b)
    _check((4 * D('4.37') ** 2).a > D(75).b)
    delta = D('.17') * h0 ** 2
    _check((TWO - delta).a > D('1.99').b)
    _check(_g24_major(delta).b < D('1.001').a)
    _check((c_in_lo_q2 / TWO - D('1.001') * (D('.17') * h0) ** 2 / (TWO * S0)).a > D('.499').b)
    _check((c_in_hi_q2 / TWO).b < D('.501').a)
    # Near roots have |H t| < .24 and |r| < .4.
    x, y = D('.242'), D('.314')
    _check((D('.24') + delta).b < x.a)
    _check(_g24_major(x).b < D('1.09').a)
    _check((((ONE + x / TWO) * cosh_iv(x / 6)) ** (-2)).a > D('.79').b)
    _check(((h0 ** 2) * D('1.602')).b < D('.0119').a)
    num = x ** 2 * D('1.09') + D('.0119')
    _check((num / 4).b < D('.0191').a)
    _check(((iv.exp(D('.0191')) - ONE) / D('.0191')).b < D('1.01').a)
    _check((D('1.01') * num / D('.79')).b < ((6 * iv.sin(y / 6)) ** 2).a)
    _check((x ** 2 + y ** 2).b < (D('.4') ** 2).a)
    # Rouché disk, the two inverse series and their first coefficients.
    rho, rad = D('1.2'), D('.86')
    dmin = rho ** 2 * (3 - ONE / 9) / 24
    dmax = rho ** 2 / 8
    _check((8 * dmin ** 2).a > (D('.4') ** 2).b)
    _check((ONE - dmax - (D('.4') ** 2) / (8 * dmax)).a > D('.704').b)
    _check((_g24_major(rho) - ONE - rho / 3 - dmax).b < D('.178').a)
    _check((rho ** 2 * D('.526')).a > (rad ** 2).b)
    _check((_g24_major(D('.4')) - ONE).b < D('.158').a)
    _check((D('.4') * iv.sqrt(D('1.158'))).b < D('.431').a)
    _check((ONE / iv.sqrt(D('.842')) - ONE).b < D('.091').a)
    # Low labels, or B >= A.
    u0 = D('.23')
    _check((h0 ** 2 * (D('1.602') + 5 * PI / 3)).b < (u0 ** 2).a)
    _check((h0 ** 2 * iv.sqrt(TWO) * D('1.602')).b < (u0 ** 2).a)
    _check((h0 ** 2 * D('1.002')).b < (u0 ** 2).a)
    _check((TWO * iv.sqrt(ONE + (D('1.8') / PI) ** 2)).b < D('2.31').a)
    tail_d = (rho / rad) * ((u0 / rad) ** 4) / (ONE - u0 / rad)
    _check((3 * u0 ** 2 / 108 + 4 * u0 ** 3 / 2160 + tail_d).b < D('.012').a)
    _check((D('.60') * u0 / PI).b < D('.044').a)
    _check((ONE - D('2.31') * D('.012') - D('.044')).a > D('.92').b)
    _check((D('.92') * iv.sqrt(S0)).a > D('.91').b)
    # High labels with B < A.
    a5 = 5 * PI / 3
    _check((TWO * a5 * S0 * D('.499') / (a5 + D('.60'))).a > (D('.94') ** 2).b)
    _check(((ONE - ONE / iv.sqrt(TWO)) / TWO).a > (D('.382') ** 2).b)
    _check((ONE - D('.091') / D('.382') - D('.17') * h0 / D('.382') / D('.94')).a > D('.72').b)
    weak = D('.72') * iv.sqrt(S0)
    _check((weak * _g24_model(a5)).a > (D('.91') * _g24_model(PI)).b)
    _check((weak * _g24_model(TWO * PI)).a > (D('2.75') * iv.sqrt(TWO * PI)).b)
    # Aggregate of all positive and negative labels beyond the first two.
    v = D('2.75') * iv.sqrt(TWO * PI)
    hi = 4 * iv.exp(-v) / (ONE - iv.exp(-v)) * (ONE + TWO * (v + ONE) / (v ** 2))
    # At most q*N distant residues. On either horizontal line use
    # 2*N logarithmic derivative summands per ray, N <= L^3/75.
    N = L0 ** 3 / 75
    _check((L0 * D('.24')).a > D('3.5').b and (L0 * D('.56')).a > D(7).b)
    far = iv.sqrt(L0 / 13) * N * iv.exp(-D('.24') * L0) / (ONE - iv.exp(-D('.24') * L0))
    lines = 4 * N * (ONE + 50 * L0 * (N + ONE)) * iv.exp(-D('.56') * L0) / (ONE - iv.exp(-D('.56') * L0))
    # Both endpoint jumps and both vertical sides.
    _check((ONE / (TWO * iv.cos(D('.08') / TWO))).b < D('.502').a)
    _check((D('.502') * iv.exp(D('.33'))).b < D('.70').a)
    _check((-N0 * iv.log(D('.70'))).a > D(3).b)
    side = 12 * N0 ** 3 * iv.exp(D('.30')) * D('.70') ** N0
    _check(side.b < D('1e-10').a)
    _check((hi + far + lines + side).b < D('.007').a)
    return D('.007')


R_remainder = certify_both_signs_iv()
R_other = iv_ub(_g24_cost(PI) + R_remainder)


def R_nonq_lookup_iv(psi_iv):
    # Increasing up to the boundary. Use the actual upper endpoint.
    return iv_ub(_g24_cost(PI - iv_ub(psi_iv)) + R_other)


R_peak = R_nonq_lookup_iv(iv.mpf('1.25'))
R_mid = R_nonq_lookup_iv(TWO * PI / 3)
_check(R_peak.b < iv.mpf('.07').a and R_mid.b < iv.mpf('.25').a)
print("\n[Lemma G2.4] Both Fourier signs and both contour shifts", flush=True)
print("  |R_nonq| < 0.07 on |psi| <= 1.25 and < 0.25 on |psi| <= 2pi/3", flush=True)


# ==========================================================================
# LEMMA G2.5: Replace the full product on one residue class
# ==========================================================================
def certify_far_fold_iv():
    D = iv.mpf
    k, b, W = D(7) / 480, D('.90'), D(6)
    _check((TWO * k * W * iv.sqrt(ONE + W)).b < (PI / 6).a)
    _check((b * W).a > D(3).b)
    _check((N0 * iv.log(ONE + Q_cut) - D('.60')).a > D('4.8').b)
    ce = TWO * (6 * k / PI) ** 2 * iv.exp(D('.60')) / ((ONE - iv.exp(-D('4.8'))) ** 2)
    fac = iv.exp(-b * W)
    I2 = fac * (W ** 2 / b + TWO * W / b ** 2 + TWO / b ** 3)
    I3 = fac * (W ** 3 / b + 3 * W ** 2 / b ** 2 + 6 * W / b ** 3 + 6 / b ** 4)
    peaks = 4 * W ** 2 * (TWO + W) * fac
    integ = TWO * (TWO * I2 + I3)
    dead = 3 * N0 * iv.exp(D('.60') - N0 * iv.log(ONE + Q_cut))
    _check((TWO / ((ONE - iv.exp(-D('4.8'))) ** 2)).b < D(3).a)
    disc = iv_ub(TWO * ce * (peaks + integ) + dead)
    _check(disc.b < D('.10').a)
    return disc


eps_far_disc = certify_far_fold_iv()
R_far = iv_ub(R_mid + TWO * R_other)
c_far_val = iv.mpf('1.5')
_check(R_far.b < iv.mpf('.29').a)
print("\n[Lemma G2.5] Whole-product replacement on one class", flush=True)
print("  |R_far| < 0.29, additional log error < 0.10, curvature coefficient = 1.5", flush=True)

# ==========================================================================
# LEMMA G2.7: Exact 50-Digit iv Multiplicative Pigeonhole-Annulus Lemma
# ==========================================================================
# On |w| = |z_var| = lam_tilde in [lam_*(1 - eps_rad/n), lam_*(1 + eps_rad/n)] (lam_tilde <= w_rad_max = 2.40):
#   1. Exact multiplicative factorization of ALL n roots (c-1 small + 2 boundary + n-c-1 large) from Theorem 4.2:
#        F_full(w) / F_pure(w) = F_1(w) * F_2(w) * F_pref(w) * prod_{k=0}^{n-1} ((1 - tilde_a_k z_var)/(1 - a_k z_var))!
#      ZERO additive Delta_B term and ZERO oscillation ratio max|F_3|/min|F_3|!!
#   2. Stretched-exp bound inside c*kap^2 < 42:
#        sin^2(alp1) <= sqrt(42)*sqrt(c)/n  AND  sin^2(alp1) <= 42/(4*pi^2*c)
#        => sin(alp1) <= (441/pi^2)^{1/6} * n^{-1/3} => 2*pi*cot(alp1/2) >= c_se_g2 * n^{1/3} (c_se_g2 > 6.50).
#   3. Pigeonhole circle lam_tilde avoids all n root moduli {|a_k|^{-1}} by >= eps_rad*lam_*/(n*(n+1)),
#      so |a_k| cancels identically in |(1 - tilde_a_k z_var)/(1 - a_k z_var) - 1| <= (lam_tilde/lam_*)*(n*(n+1)/eps_rad)*eta_root!
#   4. Exact shift Lam_* -> Lam_tilde: |log(Lam_tilde/Lam_*)| <= dl_rad (already absorbed into G2.3-G2.5!),
#      H_q^+(Lam_tilde) >= exp(-dl_rad)*H_q^+(Lam_*), and |M_q^+(Lam_tilde) - d| <= -N0*log(1 - eps_rad/N0)/4.
#      Multiply by pi for the linear phase drift on [-pi, pi].
w_rad_max = iv_ub(iv_max_ub(max_L_2a * rad_up, iv_max_ub(L_hi_2b, L_hi_2c)) * (ONE + eps_rad / N0))
_check(w_rad_max.b < mp.mpf('2.40'))
sin_se_coeff = (iv.mpf(441) / (PI * PI)) ** (ONE / iv.mpf(6))
# In Box G2, d = gcd(c, j) >= 2 and j > c => j - c = d*(p0 - q) >= d >= 2!
# Hence by Lemma 4.1(2): R_z/R_y <= exp(-(j-c)*pi*cot(alp1/2)) <= exp(-2*pi*cot(alp1/2)) <= exp(-c_se_g2 * n^{1/3})!
c_se_g2 = iv_lb(iv.mpf(4) * PI * iv.cos(HALF * alp1_q1) * (iv.sin(alp1_q1) / alp1_q1) / sin_se_coeff)
_check(c_se_g2.a > iv.mpf('6.50').b)
c_se_eff = iv_lb(c_se_g2 * (N0 - ONE) / N0)
_check((c_se_eff * (N0 ** (ONE / iv.mpf(3)))).a > iv.mpf(9).b)

def cert_E_cubic_branch_iv(alp1_br, n_sw_int):
    # Constant bounds on R_y and R_z/R_y inside this branch (using j - c >= d >= 2!):
    Ry_br = iv_ub(iv.exp(-TWO * PI * iv.cos(alp1_br) / iv.sin(alp1_br)))
    RzRy_br = iv_ub(iv.exp(-TWO * PI * iv.cos(HALF * alp1_br) / iv.sin(HALF * alp1_br)))
    # Universal Rouché on |w| <= w_rad_max (Lemma 4.2 with w_rad_max * R_z):
    #   rho_x = (w_rad_max + 0.1)*Ry*Rz, u_y = (w_rad_max + 0.1)*(Rz/Ry)
    c_R = iv_ub(w_rad_max + iv.mpf('0.10'))
    u_y_max = iv_ub(c_R * RzRy_br)
    rho_x_max = iv_ub(c_R * Ry_br * Ry_br * RzRy_br)
    _check((u_y_max * (ONE - u_y_max) * (ONE - Ry_br - u_y_max * Ry_br) - w_rad_max * RzRy_br).a > 0)
    _check((rho_x_max * (ONE - rho_x_max) * (ONE - Ry_br - rho_x_max) - w_rad_max * Ry_br * Ry_br * RzRy_br).a > 0)
    # Linear coefficients relative to q_pow := (R_z/R_y)^{1 - 1/N0}:
    q_pow_max = iv_ub(RzRy_br ** ((N0 - ONE) / N0))
    c_dy = iv_ub((c_R + rho_x_max / q_pow_max) / (ONE - rho_x_max))
    c_Ldy = iv_ub((-iv.log(ONE - c_dy * q_pow_max)) / q_pow_max)
    c_dz = iv_ub((ONE / (((ONE - rho_x_max) ** 3) * (ONE - c_dy * q_pow_max)) - ONE) / q_pow_max)
    # The algebraic factor in G2-7-ANNULUS.md satisfies |a_k^alg| <= (R_y/R_z)^{1/n} / cos(alp1_br), so n*|a_k^alg*eps_s| <= (c_Ldy/cos(alp1_br)) * q_pow!
    # FIX #83 polish: exact (1 - eta/n)^{-n} <= exp(eta / (1 - eta/N0)) inside c_eta_root!
    c_eta_all = iv_ub(c_Ldy / iv.cos(alp1_br))
    _check((c_eta_all * q_pow_max).b < ONE.a)
    eta_over_1m = iv_ub((c_eta_all * q_pow_max) / (ONE - c_eta_all * q_pow_max / N0))
    c_eta_root = iv_ub(((ONE + c_dz * q_pow_max) * iv.exp(eta_over_1m) - ONE) / q_pow_max)
    # Bound n^3 * q_pow across ALL n >= 132 (split at n_sw):
    n_sw = iv.mpf(n_sw_int)
    # Note n^k * exp(-c_se_eff * n^{1/3}) is decreasing for n^{1/3} > 3*k/c_se_eff (for k=3: 9/3.28 = 2.75 < 132^{1/3}=5.09)!
    n3_qpow = iv_max_ub((n_sw ** 3) * q_pow_max,
                        (n_sw ** 3) * iv.exp(-c_se_eff * (n_sw ** (ONE / iv.mpf(3)))))
    n1_qpow = iv_ub(n3_qpow / (N0 * N0))
    # G2-7-ANNULUS.md combines the three prefactors exactly.
    # The 3*c_Ldy term alone covers their error after cancellation.
    # The separated root product is bounded by log_roots below.
    log_F12p = iv_ub(n1_qpow * (c_R * Ry_br * Ry_br + iv.mpf(3) * c_Ldy + (c_Ldy * c_Ldy * q_pow_max) / (PI * PI)
                                + c_dz + c_eta_all / (ONE - c_eta_all * q_pow_max / N0)))
    log_roots = iv_ub(((ONE + eps_rad / N0) * ((N0 + ONE) / N0) / eps_rad) * c_eta_root * n3_qpow)
    return iv_ub(iv.exp(log_F12p + log_roots) - ONE)

E_cubic_q1 = cert_E_cubic_branch_iv(alp1_q1, 2200)
E_cubic_q2 = cert_E_cubic_branch_iv(alp1_q2, 100000)
_check(E_cubic_q1.b < mp.mpf('0.0005') and E_cubic_q2.b < mp.mpf('1e-10'))
# Exact linear phase shift |M_q^+(Lam_tilde) * psi| <= (pi/4) * (-N0*log(1 - eps_rad/N0)) (FIX #83 polish!):
eps_shift = iv_ub((PI / iv.mpf(4)) * (-N0 * iv.log(ONE - eps_rad / N0)))

# ==========================================================================
# LEMMA G2.6: 50-Digit iv Certification of Positive-Root Hayman (+ E_cubic!)
# ==========================================================================
def certify_hayman_iv(H_min_iv, eps_ph_0, eps_ph_1, eps_far, c_far, E_cub_iv, use_R_nonq=False):
    c3 = ONE / iv.mpf(6)
    H_grid = [iv.mpf(s) for s in ['0.50', '0.55', '0.61', '0.68', '0.76', '0.86', '0.98', '1.15', '1.35', '1.60', '1.95',
                                  '2.50', '3.30', '4.60', '7.0', '12.0', '25.0', '60.0']]
    min_rat = ONE
    psi_end = TWO * PI / iv.mpf(3)
    for idx in range(len(H_grid) - 1):
        if H_grid[idx + 1].b <= H_min_iv.a: continue
        H_lo = iv_max_lb(H_grid[idx], H_min_iv); H_hi = H_grid[idx + 1]
        H_iv = iv_box(H_lo, H_hi)
        p_cap = iv.mpf('1.92') if use_R_nonq else iv.mpf('1.75')
        e_est = eps_ph_0 + (iv.mpf('0.14') if use_R_nonq else ZERO)
        psi0_raw = ((iv.mpf('1.36') - e_est) / (H_hi / iv.mpf(6))) ** (ONE / iv.mpf(3))
        psi0 = iv_min_ub(p_cap, psi0_raw)
        M = 48; I_pos = ZERO; I_up = ZERO
        for k in range(M):
            a = psi0 * iv.mpf(k) / iv.mpf(M); b = psi0 * iv.mpf(k + 1) / iv.mpf(M)
            p_iv = iv_box(a, b); s2 = iv.sin(p_iv / TWO) ** 2
            gam_loc = -iv.log(iv.cos(b / TWO) ** 2) / (iv.sin(b / TWO) ** 2)
            eps_loc = eps_ph_0 + (R_nonq_lookup_iv(b) if use_R_nonq else ZERO)
            if b.b <= (PI / TWO).a:
                P_ph = b - iv.sin(b)
            else:
                P_ph = (PI / TWO - ONE) - iv.log(TWO * (iv.cos(b / TWO) ** 2))
            ph = H_hi * P_ph + eps_loc + eps_shift
            _check((ph.b < (PI / TWO).a), (f"Phase exceeded pi/2 at H={fmt_hi(H_hi,3)}, b={fmt_hi(b,3)}: ph={fmt_hi(ph,4)}"))
            I_pos += iv.exp(-eps_loc - TWO * gam_loc * H_iv * s2) * iv.cos(ph) * (b - a)
            I_up += iv.exp(eps_loc - TWO * H_iv * s2) * (b - a)
        I_mid = ZERO
        for k in range(M):
            a = psi0 + (psi_end - psi0) * iv.mpf(k) / iv.mpf(M)
            b = psi0 + (psi_end - psi0) * iv.mpf(k + 1) / iv.mpf(M)
            p_iv = iv_box(a, b); s2 = iv.sin(p_iv / TWO) ** 2
            eps_mid_loc = eps_ph_1 + (R_nonq_lookup_iv(b) if use_R_nonq else ZERO)
            I_mid += iv.exp(eps_mid_loc - TWO * H_iv * s2) * (b - a)
        I_far = iv.exp(eps_far - c_far * H_iv) * (PI / iv.mpf(3))
        rat = (I_pos - I_mid - I_far) / (I_up + I_mid + I_far) - E_cub_iv
        _check((rat.a > 0), (f"Hayman failed at H in [{fmt_lo(H_lo,3)}, {fmt_hi(H_hi,3)}]: {fmt_lo(rat)}"))
        min_rat = iv_min_lb(min_rat, rat)
    # Analytic H >= 60 tail:
    H_tail = iv.mpf(60); u0 = iv.mpf('1.6')
    psi0_max = u0 / iv.sqrt(H_tail)
    gam_t = -iv.log(iv.cos(psi0_max / TWO) ** 2) / (iv.sin(psi0_max / TWO) ** 2)
    eps_0_t = eps_ph_0 + (R_nonq_lookup_iv(psi0_max) if use_R_nonq else ZERO)
    eps_1_t = eps_ph_1 + (R_mid if use_R_nonq else ZERO)
    ph_t = c3 * (u0 ** 3) / iv.sqrt(H_tail) + eps_0_t + eps_shift
    _check(ph_t.b < (PI / TWO).a, "scaled phase bound")
    I_pos_t = ZERO; I_up_t = ZERO
    c_up_t = iv_lb(HALF * ((iv.sin(psi0_max / TWO) / (psi0_max / TWO)) ** 2))
    for k in range(40):
        a = u0 * iv.mpf(k) / iv.mpf(40); b = u0 * iv.mpf(k + 1) / iv.mpf(40)
        u_iv = iv_box(a, b)
        I_pos_t += iv.exp(-eps_0_t - HALF * gam_t * (u_iv ** 2)) * iv.cos(ph_t) * (b - a)
        I_up_t += iv.exp(eps_0_t - c_up_t * (u_iv ** 2)) * (b - a)
    c_sin_2p3 = iv.mpf(27) / (iv.mpf(8) * PI * PI)
    I_mid_t = iv.exp(eps_1_t - c_sin_2p3 * (u0 ** 2)) / (TWO * c_sin_2p3 * u0)
    I_far_t = iv.sqrt(H_tail) * iv.exp(eps_far - c_far * H_tail) * (PI / iv.mpf(3))
    rat_t = (I_pos_t - I_mid_t - I_far_t) / (I_up_t + I_mid_t + I_far_t) - E_cub_iv
    _check(rat_t.a > 0)
    return iv_min_lb(min_rat, rat_t)

eps_far_q2 = iv_ub(R_far + eps_ph_q2_log + eps_far_disc)
rat_q2 = certify_hayman_iv(H_2c_tilde, eps_ph_q2_log, eps_ph_q2_log, eps_far_q2, c_far_val, E_cubic_q2, use_R_nonq=True)
# For q = 1 on far tail |psi| in [2pi/3, pi] (exact AM-GM proof):
#   |(1 + u e^{i(psi+d)})(1 + u e^{i(psi-d)})|/(1+u)^2 <= 1 - 2*h(u)*(1 - cos(psi)*cos(d)).
#   Since cos(psi) in [-1, -1/2] and cos(d) = 1 - 2*sin^2(d/2):
#     1 - cos(psi)*cos(d) = 1 - cos(psi) + 2*cos(psi)*sin^2(d/2) >= 1.5 - 2*sin^2(d/2)  for ALL d in R!
#   Hence log(1 - 2*h*(1.5 - 2*sin^2(d/2))) <= -3*h + 4*h*sin^2(d/2) <= -3*h + sin^2(d/2) (-1.5*h per root + 1.0*S_amgm_q1!).
rat_q1 = certify_hayman_iv(iv_min_lb(H_2a_tilde, H_2b_tilde), eps_ph_q1_pk_log, eps_ph_q1_md_log, eps_far_q1, iv.mpf('1.50'), E_cubic_q1, use_R_nonq=False)

print("\n[Lemma G2.6 & G2.7] Endpoints of the 50-digit interval bounds", flush=True)
print(f"  Upper endpoints of E_cubic for q = 1 and q >= 2: {E_cubic_q1.b}, {E_cubic_q2.b}")
print(f"  Lower endpoints of H for q = 1 and q >= 2: {iv_min_lb(H_2a_tilde,H_2b_tilde).a}, {H_2c_tilde.a}")
print(f"  Lower endpoints of I_full / L1 for q = 1 and q >= 2: {rat_q1.a}, {rat_q2.a}", flush=True)
# Compare the proposed decimals with the full outward interval endpoints.
for value, floor in (
    (Q_dead_min, '.2644'), (Q_min_q1, '.55479'), (Q_min_q2, '.27749'),
    (c_in_lo_q1, '.999035'), (c_out_lo_q1, '.903783'),
    (c_in_lo_q2, '.999669'), (c_out_lo_q2, '.900742'),
    (min_H_2a, '.68924'), (L_lo_2b, '.5716'), (L_lo_2c, '.5518'),
    (Hend_2b, '.84276'), (Hend_2c, '.85843'), (Hend_2c_tilde, '.85840'),
):
    _check(value.a > iv.mpf(floor).b, f"Lower bound {floor} fails for {value}")
for value, cap in (
    (tail_sum_Q20, '.000785'), (c_in_hi_q1, '1.01458'), (c_out_hi_q1, '1.000773'),
    (C_psi_q1, '.0473395'), (C_u2_q1, '1.04309'),
    (c_in_hi_q2, '1.001855'), (c_out_hi_q2, '1.000265'),
    (C_psi_q2, '.080405'), (C_u2_q2, '1.00645'),
    (J_SQRT_SIG, '.49970'), (J_SQRT_H, '.41159'),
    (L_hi_2b, '2.163'), (L_hi_2c, '1.804'), (discH_2b, '.24292'), (discH_2c, '.095148'),
    (dm_pk_q1, '.03552'), (eps_ph_q1_pk_log, '.077274'),
    (S_amgm_q1, '.052736'), (eps_ph_q1_md_log, '.026368'), (dead_phase_q1, '.000061'),
):
    _check(value.b < iv.mpf(cap).a, f"Upper bound {cap} fails for {value}")

_check(iv_min_lb(min_H_2a, H_2b).a > iv.mpf('.62019').b)
_check(H_2c.a > iv.mpf('.59427').b)
_check(iv_min_lb(H_2a_tilde, H_2b_tilde).a > iv.mpf('.62017').b)
_check(H_2c_tilde.a > iv.mpf('.59425').b)
_check(E_cubic_q1.b < iv.mpf('1.8182e-12').a)
_check(E_cubic_q2.b < iv.mpf('1.61581e-31').a)
_check(rat_q1.a > iv.mpf('.26264').b, "q = 1 floor failed")
_check(rat_q2.a > iv.mpf('.22820').b, "q >= 2 floor failed")
print("  Checked floors relative to the pure L1 norm: q = 1 > 0.26264, q >= 2 > 0.22820.", flush=True)

# ==========================================================================
# PART B: FLOATING-POINT FINITE-n SANITY CROSS-CHECK ACROSS ALL 4 PARITY CASES OF BOX G2
# ==========================================================================
print("\n[Part B] Floating-point finite-n sanity cross-check across Box G2 (all 4 parity cases of (d, q)):", flush=True)
tested = 0; min_rat_ex = 1.0
for d, q, p0, q2k in [
    (2, 1, 2, 0.45), (2, 1, 2, 1.95), (2, 1, 4, 2.31), (3, 1, 2, 0.35), (3, 1, 2, 1.95), (3, 1, 2, 2.48),
    (6, 1, 2, 0.25), (6, 1, 2, 2.40), (7, 1, 2, 1.80), (7, 1, 2, 2.35), (20, 1, 2, 1.20),
    (2, 2, 3, 0.45), (2, 2, 3, 1.95), (3, 2, 3, 0.45), (3, 2, 3, 1.95),
    (4, 2, 3, 1.50), (5, 2, 3, 1.95), (10, 2, 3, 1.80),
    (2, 3, 4, 0.45), (2, 3, 4, 1.95), (3, 3, 4, 0.45), (3, 3, 4, 1.95),
    (4, 3, 4, 1.50), (5, 3, 4, 1.95), (2, 4, 5, 1.95), (3, 4, 5, 1.95),
    (2, 5, 6, 1.95), (3, 5, 6, 1.95),
]:
    c = d * q; j = d * p0; kt = q2k / (q * q)
    if d * q2k < 0.85 or kt >= 2.49 or c * kt * kt >= 41.9: continue
    n = max(132, int(round(2.0 * (math.pi ** 2) * j * (j + c) / (c * kt))) // 2 * 2)
    th_c = c * math.pi / n; psi_j = j * math.pi / n; alp1 = (j + c) * math.pi / n
    r1, r2, r3 = math.sin(alp1), math.sin(psi_j), math.sin(th_c)
    s = r2 / r1; log_Rz = n * math.log(r3 / r1); shift = 0.0 if (c % 2 == 0) else 0.5
    u_small = []; u_large = []; lrs = []
    for k in range(-n // 2, n // 2 + 1):
        x = k + shift
        if x <= -n / 2 + 1e-9 or x > n / 2 + 1e-9: continue
        eta = 2.0 * math.pi * x / n
        z = complex(1.0 - s * math.cos(eta), -s * math.sin(eta))
        lr = n * math.log(abs(z)) - log_Rz
        ang = n * math.atan2(z.imag, z.real) + (math.pi if j % 2 else 0.0)
        if lr < 50.0: lrs.append(-lr)
        if abs(abs(x) - c / 2.0) < 1e-9: continue
        if abs(x) < c / 2.0: u_small.append((lr, ang))
        elif lr < 50.0: u_large.append((lr, ang))
    lx = 0.0
    for _ in range(40):
        val = -float(d); der = 0.0
        for lr in lrs:
            lmq = q * (lr + lx)
            if lmq < -45.0: continue
            elif lmq > 45.0: val += 1.0 / q
            else:
                eu = math.exp(lmq); t = eu / (1.0 + eu); val += t / q; der += t / (1.0 + eu)
        if abs(val) < 1e-13: break
        lx -= val / der
    lam = math.exp(lx)
    _check(0.50 <= lam ** q <= 2.45)
    N_phi = 80; dpsi = 2.0 * math.pi / N_phi; num = 0.0; den = 0.0
    for ip in range(N_phi):
        psi = -math.pi + (ip + 0.5) * dpsi
        zv = lam * cmath.exp(1j * (math.pi + psi) / q)
        Z = 1.0 / zv
        val = (-1.0 / Z) * ((1.0 - Z) ** 2)
        for lr, ang in u_small: val *= (1.0 - cmath.exp(complex(lr, ang)) * Z)
        for lr, ang in u_large: val *= (1.0 - zv * cmath.exp(complex(-lr, -ang)))
        num += val.real * dpsi; den += abs(val) * dpsi
    rat_ex = num / den
    _check(rat_ex > float((rat_q2 if q >= 2 else rat_q1).a))
    min_rat_ex = min(min_rat_ex, rat_ex); tested += 1
print(f"  All {tested} sampled finite-n Box G2 corners passed. Min sampled I_pure/L1 = +{min_rat_ex:.5f} (total time {time.time() - t_start:.1f}s)")
print("==========================================================================")
print("  Piece G2 numerical inequalities and finite-n diagnostics passed.")
print("==========================================================================")
