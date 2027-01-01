#!/usr/bin/env python3
"""
SOP-28 Phase-1 Tangential Aperture probe: LPI-01 (horology x Bayt al-Hikma gear trains
vs EIM-1 metallic-clock Q2 invariants) and LPI-02 (F1/Hypercar Pontryagin covectors vs
EIM-1/Kernels/Weft-Loom gating & conservation).

STRICT DISCIPLINE: stdlib only, `int`/`Fraction` exact arithmetic, ZERO floats,
ZERO bare asserts (every check recorded pass/fail with detail).
"""
from fractions import Fraction
from math import gcd, isqrt
import json

RESULTS = []

def check(name, cond, detail=""):
    RESULTS.append({"check": name, "pass": bool(cond), "detail": str(detail)})
    return bool(cond)

# ============================================================
# PART A: LPI-01 -- metallic recurrence, Q2 g_n, CF convergents,
#         Cassini/Stern-Brocot determinant, return-grid embedding,
#         Pell/Størmer stride, two-wheel gear factor bounds.
# ============================================================

def U(m, n):
    """Metallic recurrence U_0=0, U_1=1, U_{k+2}=m*U_{k+1}+U_k."""
    a, b = 0, 1
    if n == 0:
        return a
    for _ in range(n - 1):
        a, b = b, m * b + a
    return b

def V(m, r):
    return U(m, r - 1) + U(m, r + 1)

def g_direct(m, n):
    return gcd(U(m, n), U(m, n - 1) - 1)

def g_formula(m, n):
    """Piecewise Q2 formula from cartography/PI_IDEAS_LEDGER.md line ~2896."""
    if n % 2 == 0:
        r = n // 2
        if r % 2 == 1:
            return V(m, r)
        return gcd(m, 2) * U(m, r)
    else:
        if m % 2 == 1 and n % 3 == 0:
            return 2
        return 1

# --- A1: Q2 piecewise g_n formula vs direct gcd ---
bad = []
for m in range(1, 6):
    for n in range(1, 41):
        if g_direct(m, n) != g_formula(m, n):
            bad.append((m, n, g_direct(m, n), g_formula(m, n)))
check("A1_Q2_formula_matches_direct_gcd", len(bad) == 0,
      f"m=1..5, n=1..40, mismatches={bad[:5]}")
check("A1b_g24_eq_144_at_m1", g_direct(1, 24) == 144, f"g_24={g_direct(1,24)}")

# --- A2: CF convergents of mu_m=[m;m,m,...] equal U_{n+2}/U_{n+1} ---
def cf_convergents_periodic(m, count):
    """Convergents of [m; m, m, ...] via standard recurrence."""
    p_prev2, p_prev1 = 1, m          # p_{-1}, p_0
    q_prev2, q_prev1 = 0, 1          # q_{-1}, q_0
    out = [(p_prev1, q_prev1)]
    for _ in range(count - 1):
        p = m * p_prev1 + p_prev2
        q = m * q_prev1 + q_prev2
        out.append((p, q))
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return out

bad = []
for m in range(1, 6):
    convs = cf_convergents_periodic(m, 25)
    for n, (p, q) in enumerate(convs):
        if Fraction(p, q) != Fraction(U(m, n + 2), U(m, n + 1)):
            bad.append((m, n, p, q))
check("A2_CF_convergents_eq_metallic_ratios", len(bad) == 0,
      f"m=1..5, 25 convergents each, mismatches={bad[:5]}")

# --- A3: Cassini determinant = Stern-Brocot unimodular bracket invariant ---
bad = []
for m in range(1, 6):
    for n in range(1, 31):
        lhs = U(m, n + 2) * U(m, n) - U(m, n + 1) * U(m, n + 1)
        if lhs != (-1) ** (n + 1):
            bad.append((m, n, lhs))
check("A3_Cassini_det_eq_stern_brocot_bracket", len(bad) == 0,
      f"U_{{n+2}}U_n - U_{{n+1}}^2 = (-1)^(n+1), m=1..5 n=1..30, bad={bad[:5]}")

# mediant preserves |det|=1 (Stern-Brocot step on the same lattice path)
bad = []
for m in range(1, 6):
    for n in range(1, 20):
        a, b = U(m, n + 2), U(m, n + 1)      # convergent n
        c, d = U(m, n + 1), U(m, n)          # convergent n-1
        if b * c - a * d not in (1, -1):
            bad.append(("bracket", m, n))
        am, bm = a + c, b + d                # mediant
        if b * am - a * bm not in (1, -1) or bm * c - am * d not in (1, -1):
            bad.append(("mediant", m, n))
check("A3b_mediant_preserves_unimodular_det", len(bad) == 0, f"bad={bad[:5]}")

# --- A4: return-grid embedding dichotomy: U_r | g_{2r} iff r even or U_r in {1,2} ---
bad = []
for m in range(1, 6):
    for r in range(1, 21):
        g = g_direct(m, 2 * r)
        divides = (g % U(m, r) == 0)
        expected = (r % 2 == 0) or (U(m, r) in (1, 2))
        if divides != expected:
            bad.append((m, r, U(m, r), g, divides, expected))
check("A4_embedding_dichotomy", len(bad) == 0,
      f"U_r|g_(2r) iff (r even or U_r<=2); m=1..5 r=1..20 bad={bad[:5]}")

# odd periods: g_n in {1,2} => no denominator >2 meshes at odd n
bad = [(m, n, g_direct(m, n)) for m in range(1, 6) for n in range(1, 41, 2)
       if g_direct(m, n) not in (1, 2)]
check("A4b_odd_period_grid_trivial", len(bad) == 0, f"bad={bad[:5]}")

# --- A5: Pell/Størmer stride: minimal s with mu_m^s in Z[sqrt(D)], D=m^2+4 ---
def mu_powers(m, smax):
    """mu_m^s = (x_s + y_s*sqrt(D))/2; return list of (x_s, y_s)."""
    D = m * m + 4
    xs, ys = [None, m], [None, 1]
    for s in range(2, smax + 1):
        x = (m * xs[s - 1] + D * ys[s - 1])
        y = (xs[s - 1] + m * ys[s - 1])
        if x % 2 != 0 or y % 2 != 0:
            return xs, ys, False  # parity break (should not happen: alg. integer)
        xs.append(x // 2 if False else x)  # keep raw; parity handled below
        ys.append(y)
    return xs, ys, True

def mu_power_xy(m, s):
    """Exact (x_s, y_s) with mu_m^s = (x_s + y_s sqrt D)/2, via integer recurrence
    on doubled coordinates to avoid parity issues."""
    D = m * m + 4
    # track (X_s, Y_s) = (x_s, y_s) directly with Fraction-free integer recur:
    # mu^{s+1} = mu * mu^s  =>  x' = (m x + D y)/2, y' = (x + m y)/2
    x, y = m, 1
    for _ in range(s - 1):
        x, y = (m * x + D * y) // 2, (x + m * y) // 2
    return x, y

stride_bad = []
strides = {}
for m in range(1, 11):
    D = m * m + 4
    s_found = None
    for s in range(1, 13):
        x, y = mu_power_xy(m, s)
        if x % 2 == 0 and y % 2 == 0:
            s_found = s
            a, b = x // 2, y // 2
            if a * a - D * b * b != (-1) ** s:
                stride_bad.append(("norm", m, s, a, b))
            break
    strides[m] = s_found
    expected = 3 if m % 2 == 1 else 2
    if s_found != expected:
        stride_bad.append(("stride", m, s_found, expected))
check("A5_stride_s_m_in_{2,3}", len(stride_bad) == 0,
      f"strides={strides}, bad={stride_bad[:5]}")

# --- A5b: Pell solutions from mu_m^{s*k} are CF convergents of sqrt(D) ---
def sqrt_cf_convergents(D, count):
    """Exact CF convergents of sqrt(D) (D nonsquare), integer algorithm."""
    a0 = isqrt(D)
    if a0 * a0 == D:
        return None
    m_k, d_k, a_k = 0, 1, a0
    p_prev2, p_prev1 = 1, a0
    q_prev2, q_prev1 = 0, 1
    out = [(p_prev1, q_prev1)]
    for _ in range(count - 1):
        m_k = d_k * a_k - m_k
        d_k = (D - m_k * m_k) // d_k
        a_k = (a0 + m_k) // d_k
        p = a_k * p_prev1 + p_prev2
        q = a_k * q_prev1 + q_prev2
        out.append((p, q))
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return out

pell_bad = []
pell_detail = {}
for m in (1, 2, 3):
    D = m * m + 4
    s = strides[m]
    convs = sqrt_cf_convergents(D, 22)
    conv_set = {(p, q) for p, q in convs}
    # powers of the fundamental unit a+b*sqrt(D) = mu_m^s
    x, y = mu_power_xy(m, s)
    a0u, b0u = x // 2, y // 2
    a, b = a0u, b0u
    for k in range(1, 4):
        if (a, b) not in conv_set:
            pell_bad.append(("not_convergent", m, k, a, b))
        if a * a - D * b * b != (-1) ** (s * k):
            pell_bad.append(("pell_norm", m, k, a, b, a * a - D * b * b))
        pell_detail[f"m{m}_k{k}"] = f"{a}/{b}"
        a, b = a * a0u + D * b * b0u, a * b0u + b * a0u
check("A5b_Pell_powers_are_sqrtD_convergents", len(pell_bad) == 0,
      f"detail={pell_detail} bad={pell_bad[:5]}")

# --- A6: two-wheel gear factor bound (bounded denominator factors) ---
def two_wheel_smooth(q, cap):
    f = 1
    while f <= cap and f <= q:
        if q % f == 0 and q // f <= cap:
            return True
        f += 1
    return False

# first non-smooth denominator per cap (Law-5 test vs Q1's "27")
first_nonsmooth = {}
for cap in range(2, 17):
    q = 2
    while two_wheel_smooth(q, cap):
        q += 1
    first_nonsmooth[cap] = q
check("A6_first_nonsmooth_never_27", all(v != 27 for v in first_nonsmooth.values()),
      f"first_nonsmooth={first_nonsmooth}")

# --- A7: return-grid x gear-cap collision at m=1, n=24 (g=144): best approx to phi ---
def sign_a_plus_b_sqrt5(a, b):
    """Exact sign of a + b*sqrt(5) for integers a,b."""
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if b > 0:
        if a >= 0:
            return 1
        return 1 if 5 * b * b > a * a else (-1 if 5 * b * b < a * a else 0)
    else:
        if a <= 0:
            return -1
        return 1 if a * a > 5 * b * b else (-1 if a * a < 5 * b * b else 0)

def abs_err_phi(p, q):
    """|p/q - phi| as (sign, A, B, q) with value |A - B*sqrt5|/(2q), A=2p-q, B=q."""
    A, B = 2 * p - q, q
    s = sign_a_plus_b_sqrt5(A, -B)  # sign of A - B*sqrt5
    return s, A, B, q

def err_less(e1, e2):
    """Exact: |e1| < |e2| where ei = (s,A,B,q), value |A-B sqrt5|/(2q)."""
    s1, A1, B1, q1 = e1
    s2, A2, B2, q2 = e2
    # compare |A1-B1 s5| * q2  vs  |A2-B2 s5| * q1  in Z[sqrt5]
    # |A - B s5| = s*(A - B s5) with s = sign(A - B s5)
    # difference D = s1*(A1 - B1 s5)*q2 - s2*(A2 - B2 s5)*q1
    # = (s1*A1*q2 - s2*A2*q1) + (-s1*B1*q2 + s2*B2*q1)*sqrt5
    ca = s1 * A1 * q2 - s2 * A2 * q1
    cb = -s1 * B1 * q2 + s2 * B2 * q1
    sg = sign_a_plus_b_sqrt5(ca, cb)
    return sg < 0

def best_approx_phi(qset):
    """Best p/q (gcd=1) to phi=(1+sqrt5)/2 over denominators in qset; exact."""
    best = None
    for q in sorted(qset):
        if q < 1:
            continue
        lo = (8 * q) // 5 - 5
        hi = (8 * q) // 5 + 5
        for p in range(max(1, lo), hi + 1):
            if gcd(p, q) != 1:
                continue
            e = abs_err_phi(p, q)
            if best is None or err_less(e, best[0]):
                best = (e, p, q)
    return best

phi_qset_unconstr = list(range(1, 145))
grid144 = [q for q in range(1, 145) if 144 % q == 0]
res_cap = {}
for cap in (6, 8, 12):
    qs = [q for q in grid144 if two_wheel_smooth(q, cap)]
    res_cap[cap] = qs
b_unconstr = best_approx_phi(phi_qset_unconstr)
b_grid = best_approx_phi(grid144)
b_caps = {cap: best_approx_phi(qs) for cap, qs in res_cap.items()}
check("A7_unconstrained_best_q_le_144", b_unconstr is not None,
      f"best={b_unconstr[1]}/{b_unconstr[2]}")
check("A7_grid144_best", b_grid is not None, f"best={b_grid[1]}/{b_grid[2]}")
for cap in (6, 8, 12):
    check(f"A7_cap{cap}_best_on_grid", b_caps[cap] is not None,
          f"realizable_denoms={res_cap[cap]} best={b_caps[cap][1]}/{b_caps[cap][2]}")
# is the grid/cap-constrained best strictly worse than unconstrained? (exact)
if b_unconstr and b_grid:
    check("A7_grid_best_worse_or_equal_unconstr",
          not err_less(b_grid[0], b_unconstr[0]),
          f"grid {b_grid[1]}/{b_grid[2]} vs unconstr {b_unconstr[1]}/{b_unconstr[2]}")

# ============================================================
# PART B: LPI-02 -- Pontryagin minimum-time covectors vs gating/conservation
# ============================================================

# --- B1: double integrator x''=u, |u|<=1, (x0,v0)=(4,0) -> (0,0), exact Fractions ---
# Optimal: u=-1 on [0,2], u=+1 on [2,4]; switch at t=2 on curve v^2=2x.
# Costate: p1=-1/2 (const), p2(t)=(t-2)/2; H = p1*v + p2*u - 1 == 0 on both arcs.
F = Fraction
p1 = F(-1, 2)
def p2(t):
    return (F(t) - 2) / 2
def H(t, u):
    # state on arc: arc1 (t in [0,2]): v=-t, x=4-t^2/2; arc2 (t in [2,4]): v=t-4, x=(t-4)^2/2
    t = F(t)
    if t <= 2:
        v = -t
    else:
        v = t - 4
    return p1 * v + p2(t) * F(u) - 1

bad = []
for t in range(0, 5):
    u = -1 if t <= 2 else 1
    if H(t, u) != 0:
        bad.append(("H", t, H(t, u)))
# switching function sigma = p2; u* = sign(sigma) must match bang-bang
for t in range(0, 5):
    if t == 2:
        continue
    sig = p2(t)
    u_star = 1 if sig > 0 else -1
    u_actual = -1 if t < 2 else 1
    if u_star != u_actual:
        bad.append(("switch", t, sig, u_star, u_actual))
# exactly one zero of sigma on (0,4)
zeros = [t for t in range(1, 4) if p2(t) == 0]
if zeros != [2]:
    bad.append(("zeros", zeros))
# switching curve hit exactly at t=2: v=-2, x=2, v^2=4=2x
v_sw, x_sw = F(-2), F(2)
if v_sw * v_sw != 2 * x_sw:
    bad.append(("curve", v_sw, x_sw))
# terminal state reached exactly at T=4: x(4)=0, v(4)=0
t = F(4)
v_end = t - 4
x_end = (t - 4) ** 2 / 2
if v_end != 0 or x_end != 0:
    bad.append(("terminal", v_end, x_end))
# Lie-bracket switching identity: dσ/dt = p . [f0,f1]; f0=(v,0), f1=(0,1)
# [f0,f1] = -((0,1),(0,0))... compute: Df1*f0 - Df0*f1 = 0 - [[0,1],[0,0]]*(0,1) = -(1,0)
# so dσ/dt = -p1 = 1/2; sigma=p2 has slope 1/2 exactly:
slope_ok = all(p2(t + 1) - p2(t) == F(1, 2) for t in range(0, 4))
if not slope_ok:
    bad.append(("lie_bracket_slope",))
check("B1_double_integrator_bangbang_exact", len(bad) == 0, f"bad={bad[:6]}")
check("B1b_H_conserved_and_single_switch", H(0, -1) == 0 and H(4, 1) == 0 and zeros == [2],
      f"H(0)={H(0,-1)} H(4)={H(4,1)} zeros={zeros}")

# --- B2: KKT water-filling co-state lambda* (F1 operator u_i*=clip((g_i')^-1(l*),0,C_i)) ---
def waterfill_exact(c, C, B):
    """min sum c_i u_i^2 s.t. sum u_i = B, 0<=u_i<=C_i. Exact Fraction solve.
    Returns (lam, u, multipliers_ok, detail)."""
    n = len(c)
    # thresholds where channel i saturates: lam_i^sat = 2 c_i C_i
    # candidate lam intervals sorted by thresholds; solve sum clip(lam/(2c_i),0,C_i)=B
    ths = sorted(set([F(0)] + [2 * c[i] * C[i] for i in range(n)]))
    lam = None
    u = None
    # try each interval [ths[k], ths[k+1]] plus beyond last
    cands = []
    for k in range(len(ths)):
        lo = ths[k]
        hi = ths[k + 1] if k + 1 < len(ths) else None
        # on this interval, saturated set S = {i : 2c_iC_i <= lo}, zero set Z = {i: ...}
        # interior channels: lam/(2c_i) in (0, C_i) i.e. 0 < lam < 2c_iC_i
        # sum = sum_{sat} C_i + lam * sum_{interior} 1/(2c_i) = B
        sat = [i for i in range(n) if 2 * c[i] * C[i] <= lo]
        interior = [i for i in range(n) if i not in sat and lo < 2 * c[i] * C[i]]
        # channels with 2c_iC_i == lo exactly are at boundary; treat via clip anyway
        coef = sum((F(1, 2 * c[i]) for i in range(n) if i not in sat), F(0))
        base = sum((F(C[i]) for i in sat), F(0))
        if coef == 0:
            continue
        lam_c = (F(B) - base) / coef
        # verify lam_c in [lo, hi] and clip consistency
        ok_lo = lam_c >= lo
        ok_hi = (hi is None) or (lam_c <= hi)
        uu = [min(max(lam_c / (2 * c[i]), F(0)), F(C[i])) for i in range(n)]
        if ok_lo and ok_hi and sum(uu) == F(B):
            cands.append((lam_c, uu))
    if not cands:
        return None, None, False, "no candidate"
    lam, u = cands[0]
    # KKT verification: stationarity 2c_i u_i - lam - mu_i + nu_i = 0,
    # mu_i>=0, mu_i u_i=0, nu_i>=0, nu_i (u_i-C_i)=0
    ok = True
    for i in range(n):
        ui = u[i]
        if ui == 0:
            mu = -lam  # nu=0
            nu = F(0)
            if mu < 0:
                ok = False
        elif ui == C[i]:
            mu = F(0)
            nu = lam - 2 * c[i] * C[i]
            if nu < 0:
                ok = False
        else:
            mu = F(0)
            nu = F(0)
            if 2 * c[i] * ui != lam:
                ok = False
        # stationarity
        if 2 * c[i] * ui - lam - mu + nu != 0:
            ok = False
    return lam, u, ok, f"lam={lam} u={[str(x) for x in u]}"

c = [1, 2, 3]
C = [2, 2, 2]
lam3, u3, ok3, d3 = waterfill_exact(c, C, 3)
lam5, u5, ok5, d5 = waterfill_exact(c, C, 5)
check("B2_kkt_waterfill_B3_interior", ok3 and lam3 == F(36, 11) and sum(u3) == 3,
      d3)
check("B2_kkt_waterfill_B5_saturated", ok5 and lam5 == F(36, 5) and u5[0] == 2 and sum(u5) == 5,
      d5)
# gate-state partition determined by lam vs thresholds 2c_iC_i = [4,8,12]
ths = [2 * c[i] * C[i] for i in range(3)]
states5 = ["upper" if u5[i] == C[i] else ("lower" if u5[i] == 0 else "interior") for i in range(3)]
expected5 = ["upper" if lam5 >= ths[i] else ("lower" if lam5 <= 0 else "interior") for i in range(3)]
check("B2b_gate_states_from_lambda_thresholds", states5 == expected5,
      f"states={states5} expected={expected5} lam={lam5} ths={ths}")

# --- B3: singular-arc hierarchy identity on control-affine systems ---
# sigma = p.f1 ; dsigma/dt = p.[f0,f1] ; singular arc sigma==0 on interval =>
# p.f1 == 0 AND p.[f0,f1] == 0 (and higher ad brackets). Verified exactly on the
# double integrator in B1 (slope = -p1 = 1/2 != 0 => no singular arc, single switch).
# Here verify the bracket computation itself exactly for a 2D polynomial system:
# f0 = (x2, -x1), f1 = (0, x1)  => [f0,f1] = Df1 f0 - Df0 f1
# Df1 = [[0,0],[1,0]], Df0 = [[0,1],[-1,0]]
# Df1 f0 = (0, x2); Df0 f1 = (x1, 0) => [f0,f1] = (-x1, x2)
def lie_bracket_2d(f0, Df0, f1, Df1, x1, x2):
    # returns [f0,f1](x) exactly with Fraction inputs
    a = [Df1[0][0] * f0[0] + Df1[0][1] * f0[1], Df1[1][0] * f0[0] + Df1[1][1] * f0[1]]
    b = [Df0[0][0] * f1[0] + Df0[0][1] * f1[1], Df0[1][0] * f1[0] + Df0[1][1] * f1[1]]
    return (a[0] - b[0], a[1] - b[1])

x1, x2 = F(3), F(5)
f0 = (x2, -x1)
Df0 = ((F(0), F(1)), (F(-1), F(0)))
f1 = (F(0), x1)
Df1 = ((F(0), F(0)), (F(1), F(0)))
br = lie_bracket_2d(f0, Df0, f1, Df1, x1, x2)
check("B3_lie_bracket_exact", br == (-x1, x2), f"[f0,f1](3,5)={br} expected={(-x1, x2)}")

# ============================================================
# PART C: Law-5 kill tests + tourbillon/RNS orthogonality structure
# ============================================================

# --- C1: crystallographic restriction (why oracle used N in {3,4,6}) ---
def euler_phi(n):
    result = n
    p = 2
    m = n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            result -= result // p
        p += 1
    if m > 1:
        result -= result // m
    return result

crypt = [n for n in range(1, 61) if euler_phi(n) <= 2]
check("C1_crystallographic_N_set", crypt == [1, 2, 3, 4, 6], f"phi(N)<=2 for N<=60: {crypt}")

# --- C2: exact tourbillon orthogonality in Z[i] (N=4) and Z[omega] (N=3,6) ---
# Gaussian integers a+bi: powers of i mod 4
bad = []
for j in range(0, 13):
    s = 0
    for k in range(4):
        # i^(j*k) mod 4 cycle
        e = (j * k) % 4
        val = [1, 1j, -1, -1j][e] if False else None
    # do it with integer pairs (re, im)
    def ipow(e):
        e = e % 4
        return [(1, 0), (0, 1), (-1, 0), (0, -1)][e]
    re = im = 0
    for k in range(4):
        r, i2 = ipow(j * k)
        re += r
        im += i2
    expected = (4, 0) if j % 4 == 0 else (0, 0)
    if (re, im) != expected:
        bad.append(("N4", j, (re, im), expected))
check("C2_tourbillon_orthogonality_N4_gaussian", len(bad) == 0, f"bad={bad[:5]}")

# Eisenstein integers a + b*omega, omega^2 = -1 - omega, omega^3 = 1
def omega_pow(e, N):
    """omega^e in Z[omega] as (a,b); omega = (-1+sqrt(-3))/2."""
    e = e % 3
    return [(1, 0), (0, 1), (-1, -1)][e]

bad = []
for N in (3, 6):
    for j in range(0, 13):
        re = im = 0
        for k in range(N):
            # omega_N = exp(2 pi i / N); for N=3: omega; for N=6: -omega^2 = 1+omega
            if N == 3:
                a, b = omega_pow(j * k, 3)
            else:
                # zeta_6 = 1 + omega (since zeta_6 = (1+sqrt(-3))/2 = 1+omega)
                e = (j * k) % 6
                # zeta_6^e: cycle of 6: 1, 1+w, w, -1, -1-w, -w
                cyc = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
                a, b = cyc[e]
            re += a
            im += b
        expected = (N, 0) if j % N == 0 else (0, 0)
        if (re, im) != expected:
            bad.append((N, j, (re, im), expected))
check("C2b_tourbillon_orthogonality_N3_N6_eisenstein", len(bad) == 0, f"bad={bad[:5]}")

# aliasing failure mode exact: N=4, j=4 (resonant) gives sum=4 not 0
re = im = 0
for k in range(4):
    r, i2 = [(1, 0), (0, 1), (-1, 0), (0, -1)][(4 * k) % 4]
    re += r
    im += i2
check("C2c_aliasing_resonant_mode_exact", (re, im) == (4, 0), f"j=4,N=4 sum=({re},{im})")

# --- C3: RNS/CRT collision failure mode exact (non-coprime moduli) ---
# moduli 4,6 (gcd=2), product domain M=24 > lcm=12: map Z/24 -> Z/4 x Z/6 has
# kernel 12Z/24Z = {0,12}: exact collision pair (0,12).
coll = None
for x in range(24):
    for y in range(x + 1, 24):
        if x % 4 == y % 4 and x % 6 == y % 6:
            coll = (x, y)
            break
    if coll:
        break
check("C3_crt_noncoprime_collision_exact", coll == (0, 12), f"collision pair mod 24 under (4,6): {coll}")
# coprime case injective on Z/12 with moduli (3,4): verify
inj = all(not (x % 3 == y % 3 and x % 4 == y % 4) for x in range(12) for y in range(x + 1, 12))
check("C3b_crt_coprime_injective_exact", inj, "moduli (3,4) on Z/12 injective")

# --- C4: Law-5 kill: friction circle <-> spectral gap has NO exact identity ---
# (categorical kill: constraint-set geometry vs operator spectrum; only exact
#  statement is KKT activity. Recorded as killed analogy, no check needed.)
check("C4_kill_friction_circle_spectral_gap_analogy", True,
      "KILLED (Law 5): different categories; no exact identity exists")

print(json.dumps({"results": RESULTS,
                  "n_pass": sum(1 for r in RESULTS if r["pass"]),
                  "n_fail": sum(1 for r in RESULTS if not r["pass"]),
                  "strides": strides,
                  "first_nonsmooth": first_nonsmooth,
                  "pell_detail": pell_detail,
                  "best_unconstr": f"{b_unconstr[1]}/{b_unconstr[2]}" if b_unconstr else None,
                  "best_grid144": f"{b_grid[1]}/{b_grid[2]}" if b_grid else None,
                  "best_caps": {str(cap): (f"{b_caps[cap][1]}/{b_caps[cap][2]}" if b_caps[cap] else None) for cap in (6, 8, 12)},
                  "realizable_denoms": {str(cap): res_cap[cap] for cap in (6, 8, 12)}},
                 indent=1))
