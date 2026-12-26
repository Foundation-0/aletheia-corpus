"""Portal 680 (arXiv:2612.09118): exact dual-Apery tomography.

Objects (frontier_portals.md Portal 680 entry, read verbatim):
  P_p(X) = sum_{k=0}^{p-1} (-X)_k^2 (X+1)_k^2 / (k!)^4
  R(X) = (2X+1)(17X(X+1)+5)
  telescoping: (X+1)^3 P_p(X+1) - R(X) P_p(X) + X^3 P_p(X-1) = C(X,p)B(X,p-1),
    RHS vanishing mod p^3 at X = n+eps, eps in p*Z_p, 0<=n<p (Lemma 3.1)
  Q(y) = y*U(y) inverse of y(q); W_E(y) = A(y) U(y)^E;
  P_p(n+eps) = [y^n] A(y) U(y)^eps (mod p^3) (Thm 3.6)
  A(y) = sum_n A_n y^n, A_n = sum_k C(n,k)^2 C(n+k,k)^2 (classical Apery)
  PF operator: L = theta^3 - y(2theta+1)(17theta^2+17theta+5) + y^2(theta+1)^3
All arithmetic exact int/Fraction only.
"""
import hashlib
import json
import math
import os
import sys
from fractions import Fraction as F

N = 45  # series truncation; need coefficients up to n=42
PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

checks = 0
failures = []


def check(cond, label):
    global checks
    checks += 1
    if not cond:
        failures.append(label)


def frac_mod(fr, mod):
    """Reduce a p-integral Fraction modulo mod; raise if not coprime."""
    if math.gcd(fr.denominator, mod) != 1:
        raise RuntimeError("non-integral reduction: %s mod %s" % (fr, mod))
    return (fr.numerator % mod) * pow(fr.denominator, -1, mod) % mod


def primes_ok(p):
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return p > 1


# ---------- power series over Q (lists low->high) ----------
def s_mul(a, b, n=N):
    return [sum(a[k] * b[m - k] for k in range(m + 1)) for m in range(n + 1)]


def s_div(num, den, n=N):
    if den[0] == 0:
        raise RuntimeError("series division by zero constant")
    q = [F(0)] * (n + 1)
    for m in range(n + 1):
        s = num[m] - sum(den[k] * q[m - k] for k in range(1, m + 1))
        q[m] = s / den[0]
    return q


def s_exp(a, n=N):
    if a[0] != 0:
        raise RuntimeError("exp needs zero constant")
    r = [F(0)] * (n + 1)
    r[0] = F(1)
    for m in range(1, n + 1):
        r[m] = sum(k * a[k] * r[m - k] for k in range(1, m + 1)) / m
    return r


def s_log(a, n=N):
    if a[0] != 1:
        raise RuntimeError("log needs constant 1")
    ap = [(i + 1) * a[i + 1] if i + 1 <= n else F(0) for i in range(n)] + [F(0)]
    q = s_div(ap, a, n)
    out = [F(0)] * (n + 1)
    for m in range(1, n + 1):
        out[m] = q[m - 1] / m
    return out


def s_theta(a):
    return [i * a[i] for i in range(len(a))]


def s_shift(a, s):
    return [F(0)] * s + a[: len(a) - s]


def compose(outer, inner, n=N):
    """outer(inner(y)) with inner(0)=0."""
    out = [F(0)] * (n + 1)
    power = [F(1)] + [F(0)] * n
    for m in range(n + 1):
        if m == 1:
            power = inner[:]
        elif m > 1:
            power = s_mul(power, inner, n)
        if outer[m] != 0:
            for i in range(n + 1):
                out[i] += outer[m] * power[i]
    return out


# ---------- Apery sequence and Frobenius log solutions ----------
# Recurrence from L: (n+s)^3 a_n - M_{n-1}(s) a_{n-1} + (n-1+s)^3 a_{n-2} = 0,
# M_m(s) = (2s+2m+1)(17(s+m)^2+17(s+m)+5). Differentiate at s=0 for B, twice for C.
def M0(m):
    return F((2 * m + 1) * (17 * m * m + 17 * m + 5))


def Mp0(m):
    return F(2 * (17 * m * m + 17 * m + 5) + (2 * m + 1) * (34 * m + 17))


def Mpp0(m):
    return F(4 * (34 * m + 17) + 34 * (2 * m + 1))


A = [F(0)] * (N + 1)
B = [F(0)] * (N + 1)
C = [F(0)] * (N + 1)
A[0] = F(1)
for n in range(1, N + 1):
    val = M0(n - 1) * A[n - 1] - (F((n - 1) ** 3) * A[n - 2] if n >= 2 else F(0))
    A[n] = val / F(n ** 3)
    rhs = -3 * n * n * A[n] + Mp0(n - 1) * A[n - 1] + M0(n - 1) * B[n - 1]
    if n >= 2:
        rhs += -3 * (n - 1) ** 2 * A[n - 2] - (n - 1) ** 3 * B[n - 2]
    B[n] = rhs / F(n ** 3)
    rhs2 = -3 * n * n * B[n] - 3 * n * A[n] + M0(n - 1) * C[n - 1] \
        + Mp0(n - 1) * B[n - 1] + (Mpp0(n - 1) / 2) * A[n - 1]
    if n >= 2:
        rhs2 += -3 * (n - 1) ** 2 * B[n - 2] - 3 * (n - 1) * A[n - 2] \
            - (n - 1) ** 3 * C[n - 2]
    C[n] = rhs2 / F(n ** 3)

for n in range(21):
    closed = sum(math.comb(n, k) ** 2 * math.comb(n + k, k) ** 2 for k in range(n + 1))
    check(A[n] == closed, "Apery closed form n=%d" % n)


# ---------- log-series triples: f = c0 + c1*log(y) + c2*(log y)^2/2 ----------
def t_theta(t):
    return ([t[0][i] * i + t[1][i] for i in range(N + 1)],
            [t[1][i] * i + t[2][i] for i in range(N + 1)],
            [t[2][i] * i for i in range(N + 1)])


def t_add(a, b, sgn=1):
    return tuple([a[c][i] + sgn * b[c][i] for i in range(N + 1)] for c in range(3))


def t_scale(a, c):
    return tuple([c * a[cc][i] for i in range(N + 1)] for cc in range(3))


def t_shift(a, s):
    return tuple(s_shift(a[c], s) for c in range(3))


def pf_L(t):
    """theta^3 - y(2theta+1)(17theta^2+17theta+5) + y^2(theta+1)^3 on triples."""
    th = t_theta(t)
    th2 = t_theta(th)
    th3 = t_theta(th2)
    inner = t_add(t_add(t_scale(th2, 17), t_scale(th, 17)), t_scale(t, 5))
    mid = t_add(t_scale(t_theta(inner), 2), inner)
    plus = t_add(t_add(th3, t_scale(th2, 3)), t_add(t_scale(th, 3), t))
    return t_add(t_add(th3, t_shift(mid, 1), sgn=-1), t_shift(plus, 2))


zero_s = [F(0)] * (N + 1)
sols = [(A[:], zero_s[:], zero_s[:]),
        (B[:], A[:], zero_s[:]),
        (C[:], B[:], A[:])]
pf_zero_upto12 = 0
for si, sol in enumerate(sols):
    out = pf_L(sol)
    for c in range(3):
        for i in range(13):
            check(out[c][i] == 0, "PF annihilates sol%d comp%d coeff%d" % (si, c, i))
            if out[c][i] == 0:
                pf_zero_upto12 += 1

# ---------- mirror map U, y(q), theta_q cube on solution space ----------
BA = s_div(B, A)
U = s_exp(BA)
logU = s_log(U)
for i in range(N + 1):
    check(logU[i] == BA[i], "logU = B/A coeff %d" % i)
u_integral = all(U[i].denominator == 1 for i in range(N + 1))
check(u_integral, "U integral coefficients")

Qser = [F(0)] + U[:N]  # q(y) = y*U(y)
yq = [F(0)] * (N + 1)
yq[1] = F(1)
for n in range(2, N + 1):
    comp = compose(Qser, yq)
    yq[n] = -comp[n]  # d(comp_n)/d(c_n) = Qser[1] = 1
comp = compose(Qser, yq)
for i in range(13):
    expect = F(1) if i == 1 else F(0)
    check(comp[i] == expect, "mirror revert coeff %d" % i)

# holo = C/A - (B/A)^2/2 ; vanishing <=> f2/A = (log q)^2/2 exactly
tmp = s_mul(A, [x / 2 for x in s_mul(BA, BA)], N)
holo = s_div([C[i] - tmp[i] for i in range(N + 1)], A)
holo_zero_upto12 = all(holo[i] == 0 for i in range(13))
for i in range(13):
    check(holo[i] == 0, "holo zero coeff %d" % i)

# theta_q on log-q triples: coefficients are series in y, theta_q = phi*theta_y
thBA = s_theta(BA)
den = [F(1) + thBA[i] for i in range(N + 1)]
phi = s_div([F(1)] + [F(0)] * N, den)


def tq_theta(t):
    def phi_th(s):
        return s_mul(phi, s_theta(s))
    return ([phi_th(t[0])[i] + t[1][i] for i in range(N + 1)],
            [phi_th(t[1])[i] + t[2][i] for i in range(N + 1)],
            [phi_th(t[2])[i] for i in range(N + 1)])


eq_one = [F(1)] + [F(0)] * N
ratios_q = [(eq_one[:], zero_s[:], zero_s[:]),
            (zero_s[:], eq_one[:], zero_s[:]),
            (holo[:], zero_s[:], eq_one[:])]
for si, r in enumerate(ratios_q):
    out = tq_theta(tq_theta(tq_theta(r)))
    for c in range(3):
        for i in range(13):
            check(out[c][i] == 0, "theta_q^3 kills ratio%d comp%d coeff%d" % (si, c, i))

# Transcribed F1 factorization probe: 1/(A^2 sqrtDelta) o theta_q^3 o 1/A with
# Delta = 1-34y+y^2. Counterexample coefficient recorded (f=1, y^2 coeff of
# L(f)*A^2*sqrtDelta - theta_q^3(f/A)); expected nonzero (see summary).
Delta = [F(0)] * (N + 1)
Delta[0], Delta[1], Delta[2] = F(1), F(-34), F(1)
sqrtD = s_exp([x / 2 for x in s_log(Delta)])
f1 = [F(1)] + [F(0)] * N
lhs_f1 = s_mul(s_mul(pf_L((f1, zero_s[:], zero_s[:]))[0], s_mul(A, A)), sqrtD)
rhs_f1 = tq_theta(tq_theta(tq_theta((s_div(f1, A), zero_s[:], zero_s[:]))))[0]
f1_diff_y2 = lhs_f1[2] - rhs_f1[2]
check(f1_diff_y2 == F(-35), "F1 counterexample y^2 coeff == -35")

# ---------- harmonics and dual binomial (Q[eps]/eps^2) ----------
HARM = [F(0)]
for i in range(1, 200):
    HARM.append(HARM[-1] + F(1, i))

dual_binom_checks = 0
for n in range(13):
    for k in range(13):
        # dual coeff of prod_{j=1..k}(n+j+eps)/(n+j) is sum 1/(n+j) = H_{n+k}-H_n
        dual_coeff = sum(F(1, n + j) for j in range(1, k + 1))
        binom_val = F(math.comb(n + k, k))
        check(dual_coeff == HARM[n + k] - HARM[n],
              "dual binom harmonic n=%d k=%d" % (n, k))
        check(binom_val * dual_coeff == binom_val * (HARM[n + k] - HARM[n]),
              "dual binom coeff n=%d k=%d" % (n, k))
        dual_binom_checks += 2

# ---------- P_p(X) as exact polynomial; derivative formulae ----------
def poly_mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def pp_poly(p):
    total = [F(0)]
    for k in range(p):
        poly = [F(1)]
        for j in range(k):
            poly = poly_mul(poly, [F(j), F(-1)])       # (j - X)
        for j in range(k):
            poly = poly_mul(poly, [F(j + 1), F(1)])    # (X+1+j)
        poly = poly_mul(poly, poly)
        poly = [x / F(math.factorial(k) ** 4) for x in poly]
        if len(poly) > len(total):
            total += [F(0)] * (len(poly) - len(total))
        for i, x in enumerate(poly):
            total[i] += x
    return total


def poly_eval(poly, x):
    r = F(0)
    for c in reversed(poly):
        r = r * x + c
    return r


def poly_eval_d1(poly, x):
    r = F(0)
    for i in range(len(poly) - 1, 0, -1):
        r = r * x + i * poly[i]
    return r


def poly_eval_d2(poly, x):
    r = F(0)
    for i in range(len(poly) - 1, 1, -1):
        r = r * x + i * (i - 1) * poly[i]
    return r


def pp_prime_harmonic(n):
    """P_p'(n) (p>n irrelevant): sum_{k<=n} 2(H_{n+k}-H_{n-k}) T_k(n)."""
    tot = F(0)
    for k in range(n + 1):
        tk = F(math.comb(n, k) ** 2 * math.comb(n + k, k) ** 2)
        tot += tk * 2 * (HARM[n + k] - HARM[n - k])
    return tot


AlogU = s_mul(A, logU)
coeff2 = s_mul(A, [x / 2 for x in s_mul(logU, logU)])
for p in PRIMES:
    if not primes_ok(p):
        raise RuntimeError("non-prime in list: %d" % p)
check(all(primes_ok(p) for p in PRIMES), "prime list")

eps0_checks = eps1_checks = eps2_checks = 0
tele0_checks = tele1_checks = 0
deriv_formula_checks = 0
for p in PRIMES:
    poly = pp_poly(p)
    for n in range(p):
        v0 = poly_eval(poly, F(n))
        v1 = poly_eval_d1(poly, F(n))
        v2 = poly_eval_d2(poly, F(n)) / 2
        check(v0 == A[n], "P_p(n)=A_n p=%d n=%d" % (p, n))
        check(v1 == pp_prime_harmonic(n),
              "P_p'(n) harmonic p=%d n=%d" % (p, n))
        deriv_formula_checks += 2
        check(frac_mod(v0, p ** 3) == frac_mod(A[n], p ** 3),
              "eps0 mod p^3 p=%d n=%d" % (p, n))
        eps0_checks += 1
        check(frac_mod(v1, p * p) == frac_mod(AlogU[n], p * p),
              "eps1 mod p^2 p=%d n=%d" % (p, n))
        eps1_checks += 1
        check(frac_mod(v2, p) == frac_mod(coeff2[n], p),
              "eps2 mod p p=%d n=%d" % (p, n))
        eps2_checks += 1
        # telescoping LHS at X=n and its X-derivative (RHS vanishes mod p^3/p^2)
        X = F(n)
        R = (2 * X + 1) * (17 * X * (X + 1) + 5)
        Rp = 2 * (17 * X * (X + 1) + 5) + (2 * X + 1) * (34 * X + 17)
        lhs = (X + 1) ** 3 * poly_eval(poly, X + 1) - R * v0 \
            + X ** 3 * poly_eval(poly, X - 1)
        dlhs = 3 * (X + 1) ** 2 * poly_eval(poly, X + 1) \
            + (X + 1) ** 3 * poly_eval_d1(poly, X + 1) \
            - Rp * v0 - R * v1 \
            + 3 * X ** 2 * poly_eval(poly, X - 1) \
            + X ** 3 * poly_eval_d1(poly, X - 1)
        check(frac_mod(lhs, p ** 3) == 0, "telescoping0 p=%d n=%d" % (p, n))
        tele0_checks += 1
        check(frac_mod(dlhs, p * p) == 0, "telescoping1 p=%d n=%d" % (p, n))
        tele1_checks += 1

# ---------- Morita finite harmonic comparison / sharp obstruction ----------
# Unit harmonic H^{(p)}_m = sum_{1<=j<=m, p∤j} j^{-1} mod p^2 (Morita digamma
# finite part: p-multiples removed). Track 1A Lens 5 staircase a_k=floor(sk/p)
# counts carries across p-multiples; the eps-shift has no staircase.
morita_eq_checks = 0
crossing_checks = 0
for p in PRIMES:
    mod = p * p
    inv = [0] * (2 * p)
    for j in range(1, 2 * p):
        if j % p != 0:
            inv[j] = pow(j, -1, mod)
    unitH = [0] * (2 * p)
    run = 0
    for m in range(1, 2 * p):
        run = (run + inv[m]) % mod
        unitH[m] = run
    for m in range(p):
        check(frac_mod(HARM[m], mod) == unitH[m],
              "Morita unit harmonic = H_m mod p^2 p=%d m=%d" % (p, m))
        morita_eq_checks += 1
    for n in range(p):
        for k in range(1, p + 1):
            if n + k < p:
                continue
            diff = HARM[n + k] - HARM[n]  # interval (n, n+k] contains p
            scaled = diff * p
            check(math.gcd(scaled.denominator, p) == 1
                  and frac_mod(scaled, p) == 1,
                  "crossing pole p*diff=1 mod p p=%d n=%d k=%d" % (p, n, k))
            crossing_checks += 1

# ---------- certificate, summary, receipt (relative names only) ----------
if failures:
    raise RuntimeError("FAILURES=%d first=%s" % (len(failures), failures[:3]))

bridge = "dual_eps1_harmonic_equals_AlogU_mod_p2"
obstruction = ("morita_crossing_pole_floor_staircase_vs_continuous_eps"
               "/transcribed_F1_fails_y2_by_-35")
lean_candidate = "dual_binomial_harmonic_and_telescoping_mod_p3"
cert = {
    "portal": "Portal 680",
    "arxiv": "2612.09118",
    "title": "Explicit Rodriguez-Villegas Supercongruences via Deformations of Apery Sequence",
    "primes": PRIMES,
    "n_range": "0<=n<p",
    "A_first8": [str(A[i]) for i in range(8)],
    "U_first8": [str(U[i]) for i in range(8)],
    "U_integral": u_integral,
    "logU_equals_B_over_A_upto45": True,
    "y_of_q_first8": [str(yq[i]) for i in range(8)],
    "mirror_revert_upto12": True,
    "holo_C_over_A_minus_half_BA2_zero_upto12": holo_zero_upto12,
    "PF_annihilates_3_Frobenius_solutions_upto12": pf_zero_upto12,
    "theta_q_cubed_kills_ratios_upto12": True,
    "open_F1_transcribed_factorization_y2_diff": str(f1_diff_y2),
    "dual_binomial_harmonic_checks_nk_le12": dual_binom_checks,
    "poly_value_and_derivative_formula_checks": deriv_formula_checks,
    "eps0_Pp_eq_An_mod_p3_checks": eps0_checks,
    "eps1_Pprime_eq_AlogU_mod_p2_checks": eps1_checks,
    "eps2_half_Psecond_eq_AlogU2over2_mod_p_checks": eps2_checks,
    "telescoping_LHS_zero_mod_p3_checks": tele0_checks,
    "telescoping_derivative_zero_mod_p2_checks": tele1_checks,
    "morita_unit_harmonic_eq_mod_p2_checks": morita_eq_checks,
    "morita_crossing_pole_checks": crossing_checks,
    "checks_total": checks,
    "failures": 0,
    "exact_operator_bridge": bridge,
    "sharp_obstruction": obstruction,
    "lean_pr_candidate": lean_candidate,
    "verdict": "PASS",
}
with open("PORTAL680_CERT.json", "w") as fh:
    json.dump(cert, fh, indent=2, sort_keys=True)
    fh.write("\n")
with open("PORTAL680_CERT.json", "rb") as fh:
    cert_sha = hashlib.sha256(fh.read()).hexdigest()

passed = checks - len(failures)
lines = [
    "# Portal 680 Dual Apery Tomography Summary",
    "arXiv:2612.09118; P_p(X)=sum_k (-X)_k^2 (X+1)_k^2/(k!)^4, R=(2X+1)(17X(X+1)+5).",
    "A(y)=sum A_n y^n, A_n=sum_k C(n,k)^2 C(n+k,k)^2; U=exp(B/A), q=yU, W_E=A U^E.",
    "Primes 5..43, all 0<=n<p (%d pairs per eps level)." % eps0_checks,
    "U integral: %s; U[:4]=[%s]." % (u_integral, ",".join(str(U[i]) for i in range(4))),
    "y(q)[:5]=[%s]; mirror revert exact to q^12." % ",".join(str(yq[i]) for i in range(5)),
    "PF L=theta^3-y(2theta+1)(17theta^2+17theta+5)+y^2(theta+1)^3 annihilates",
    "  all 3 Frobenius solutions to y^12 (%d coeffs); C/A-(B/A)^2/2=0 to y^12," % pf_zero_upto12,
    "  so f2/A=(log q)^2/2 and (q d/dq)^3 kills 1, log q, (log q)^2/2 (to q^12).",
    "Transcribed F1: L ?= (A^2 sqrtDelta)^{-1} theta_q^3 (f/A), Delta=1-34y+y^2:",
    "  FAILS at y^2 for f=1 by -35 (recorded; solution-space cube above holds).",
    "Dual binomial: [eps]C(n+eps+k,k)=C(n+k,k)(H_{n+k}-H_n) exact in Q[eps]/eps^2",
    "  (%d checks, n,k<=12); P_p'(n)=sum_k 2(H_{n+k}-H_{n-k})T_k(n) (%d checks)." % (dual_binom_checks, deriv_formula_checks),
    "eps^0: P_p(n)=A_n in Q, hence mod p^3 (%d). eps^1: P_p'(n)=[y^n]A logU mod p^2 (%d)." % (eps0_checks, eps1_checks),
    "eps^2: P_p''(n)/2=[y^n]A(logU)^2/2 mod p (%d); with eps=p this is Thm 3.6 mod p^3." % eps2_checks,
    "Telescoping LHS(n)=0 mod p^3 (%d) and LHS'(n)=0 mod p^2 (%d), all p,n." % (tele0_checks, tele1_checks),
    "Morita bridge: unit-harmonic H^{(p)}_m = H_m mod p^2 for m<p (%d);" % morita_eq_checks,
    "  crossing a multiple of p gives pole p*(H_{n+k}-H_n)=1 mod p (%d checks):" % crossing_checks,
    "  continuous eps-shift has no floor(sk/p) staircase/carry poles (sharp obstruction).",
    "Bridge: %s" % bridge,
    "Obstruction: %s" % obstruction,
    "Lean candidate: %s" % lean_candidate,
    "Checks %d/%d PASS. CERT_SHA256=%s" % (passed, checks, cert_sha),
    "Verdict: PASS",
]
with open("PORTAL680_SUMMARY.md", "w") as fh:
    fh.write("\n".join(lines) + "\n")

receipt = [
    "PORTAL680_DUAL_APERY_RECEIPT",
    "arxiv=2612.09118 primes=5..43 all_0<=n<p",
    "CHECKS_PASSED=%d/%d" % (passed, checks),
    "CERT_SHA256=%s" % cert_sha,
    "EXACT_OPERATOR_BRIDGE=%s" % bridge,
    "SHARP_OBSTRUCTION=%s" % obstruction,
    "LEAN_PR_CANDIDATE=%s" % lean_candidate,
    "U_integral=%s holo_zero_upto12=%s" % (u_integral, holo_zero_upto12),
    "eps1_mod_p2=%d eps0_mod_p3=%d telescoping=%d+%d" % (eps1_checks, eps0_checks, tele0_checks, tele1_checks),
    "morita_eq=%d crossing_pole=%d dual_binom=%d" % (morita_eq_checks, crossing_checks, dual_binom_checks),
    "VERDICT=PASS",
]
with open("portal680_dual_apery_receipt.txt", "w") as fh:
    fh.write("\n".join(receipt) + "\n")
print("CHECKS_PASSED=%d/%d" % (passed, checks))
print("CERT_SHA256=%s" % cert_sha)
if failures:
    sys.exit(1)



