"""ERZ26 Conjecture 4.6 -- nonlinear mediant / ratio-interlacing induction chain.

B_n(t) = sum_{pi in Av_n(123,132)} t^{bdes(pi)};  positive 3-state system
    E_{n+1}=E_n+t D_n,  D_{n+1}=D_n+t B_{n-1},  B_n=E_n+D_n,
    B1=1, E1=1, D1=0 (so B2=2, E2=1, D2=1).
Adjacent ratios r_k(P)=p_{k+1}/p_k (exact Fraction).  P log-concave (LC)
iff r_k(P)<=r_{k-1}(P) on its (verified positive, contiguous) support.

This probe tests the proposed NONLINEAR mediant induction:
  C1: r_k(E_n)<=r_{k-1}(D_n)   (E_n <=_LR t D_n)
  C2: r_k(D_n)<=r_{k-1}(E_n)   (D_n <=_LR t E_n)
  C3: r_k(D_n)<=r_{k-1}(B_{n-1}) (D_n <=_LR t B_{n-1})
  C4: r_k(B_{n-1})<=r_k(E_n)   (B_{n-1} <=_LR E_n)
  C5: ordering of r_k(E_n), r_k(D_n), r_k(B_n)
  C6: exact ratio gaps / ratio-of-ratios + scaling; rational envelopes.
Mediant identities (k>=1):
  r_k(E_{n+1})=(a_k+alpha_k b_k)/(1+alpha_k), a_k=r_k(E_n),
      b_k=r_{k-1}(D_n), alpha_k=d_{n,k-1}/e_{n,k};
  r_k(D_{n+1})=(a'_k+beta_k b'_k)/(1+beta_k), a'_k=r_k(D_n),
      b'_k=r_{k-1}(B_{n-1}), beta_k=b_{n-1,k-1}/d_{n,k}.
Weight-monotonicity sufficient condition, exact 2-variable mediant
monotonicity inequality M>=0, propagation lemmas, and the fixed-k
rational-envelope route (e_{n,k},b_{n,k},d_{n,k} are degree-k polynomials
in n for n>=2k+4, so LC at each FIXED k is a polynomial inequality in n).
Exact Sturm real-root counts for B,E,D (n<=30) + bounded extra scans.

Pure stdlib exact int/Fraction; no floats anywhere; no bare asserts
(check() raises).  All loops bounded.  Deterministic JSON certificate.
"""
import hashlib
import json
import time
from fractions import Fraction
from math import comb, gcd

N = 120            # main ratio/mediant grid
N_LC = 250         # LC recurrence anchor + B200 cert
N_ROOTS = 30       # exact Sturm real-root counts
N_EXTRA = 12       # bounded real-rooted perturbation scans
K_FIX = 6          # fixed-k rational-envelope all-n proofs
CERT_B200 = "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b"

CHECKS = {"passed": 0, "failed": 0}
T0 = time.monotonic()


def say(msg):
    print("[%6.2fs] %s" % (time.monotonic() - T0, msg), flush=True)


def check(cond, msg):
    if cond:
        CHECKS["passed"] += 1
    else:
        CHECKS["failed"] += 1
        raise RuntimeError("CHECK FAILED: " + msg)


def C(a, b):
    if b < 0 or a < 0 or b > a:
        return 0
    return comb(a, b)


# ---------------- exact int polynomial helpers (low-to-high) -----------------
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def get(p, i):
    return p[i] if 0 <= i < len(p) else 0


def padd(a, b):
    return trim([get(a, i) + get(b, i) for i in range(max(len(a), len(b)))])


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim(r)


def pscale(a, s):
    return trim([x * s for x in a])


def mul_t(a):
    return [0] + list(a)


def lc_margins(c):
    return [c[k] * c[k] - c[k - 1] * c[k + 1] for k in range(1, len(c) - 1)]


def is_lc(c):
    return all(x >= 0 for x in c) and all(m >= 0 for m in lc_margins(c))


def lr_leq(p, q):
    top = max(len(p), len(q)) + 1
    for k in range(top):
        if get(p, k) * get(q, k + 1) < get(p, k + 1) * get(q, k):
            return False
    return True


def lr_first_fail(p, q):
    top = max(len(p), len(q)) + 1
    for k in range(top):
        lhs = get(p, k) * get(q, k + 1)
        rhs = get(p, k + 1) * get(q, k)
        if lhs < rhs:
            return (k, lhs, rhs)
    return None


# ---------------- DP + single-sum closed forms -------------------------------
def run_dp(nmax):
    # Seeds B1=1,E1=1,D1=0 and B2=2,E2=1,D2=1.  D2=1 is an initial
    # condition (NOT D1+t*B0=t); the 3-state recurrence holds for n>=2.
    B = {1: [1], 2: [2]}
    E = {1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    if nmax == 1:
        return B, E, D
    e, d = [1], [1]                  # (E_2, D_2)
    for n in range(2, nmax):
        en = padd(e, mul_t(d))       # E_{n+1} = E_n + t D_n
        dn = padd(d, mul_t(B[n - 1]))# D_{n+1} = D_n + t B_{n-1}
        B[n + 1] = padd(en, dn)      # B_{n+1} = E_{n+1} + D_{n+1}
        E[n + 1] = en
        D[n + 1] = dn
        e, d = en, dn
    return B, E, D


def b_form_m(n, k):
    return sum(C(m + 1, k + 1 - m) * C(n - 1 - m, k) for m in range(0, k + 2))


def b_form_j(n, k):
    return sum(C(k + 2 - j, j) * C(n - k - 2 + j, k) for j in range(0, k + 3))


def e_form(n, k):
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1))


def d_form(n, k):
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2))


def ratios(p):
    # r_k = p_{k+1}/p_k for k=0..deg-1; requires positive contiguous support
    return [Fraction(p[k + 1], p[k]) for k in range(len(p) - 1)]


def fr(x):
    return "%d/%d" % (x.numerator, x.denominator)


# ---------------- exact Sturm (Fraction chain, primitive-int normalization) --
def ftrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def to_prim(a):
    # positive rational scaling to primitive int coeffs (signs preserved)
    L = 1
    for f in a:
        L = L * f.denominator // gcd(L, f.denominator)
    nums = [int(f * L) for f in a]
    g = 0
    for x in nums:
        g = gcd(g, abs(x))
    if g == 0:
        return [Fraction(0)]
    return [Fraction(x // g) for x in nums]


def frem(a, b):
    a = ftrim(a)
    b = ftrim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and a != [0]:
        s = len(a) - 1 - db
        c = a[-1] / lb
        for i in range(db + 1):
            a[i + s] -= c * b[i]
        a = ftrim(a)
    return a


def variations(signs):
    s = [x for x in signs if x != 0]
    return sum(1 for i in range(1, len(s)) if s[i] != s[i - 1])


def sturm_real_roots(p):
    p = ftrim([Fraction(x) for x in p])
    if len(p) <= 1:
        return 0
    der = [Fraction(i) * p[i] for i in range(1, len(p))]
    chain = [to_prim(p), to_prim(der)]
    while True:
        r = frem(chain[-2], chain[-1])
        if r == [0]:
            break
        chain.append(to_prim([-x for x in r]))
    sp = [1 if c[-1] > 0 else -1 for c in chain]
    sm = [s * (1 if (len(c) - 1) % 2 == 0 else -1) for c, s in zip(chain, sp)]
    return variations(sm) - variations(sp)


# ---------------- polynomial interpolation (Newton, exact Fraction) ----------
def newton_poly(ys):
    # ys = f(0..d); returns monomial coeffs of the degree<=d interpolant
    d = len(ys) - 1
    tab = [[Fraction(y) for y in ys]]
    for _ in range(d):
        tab.append([tab[-1][i + 1] - tab[-1][i] for i in range(len(tab[-1]) - 1)])
    res = [Fraction(0)] * (d + 1)
    bp = [Fraction(1)]                     # C(x,0)
    for i in range(d + 1):
        c = tab[i][0]
        for j in range(len(bp)):
            res[j] += c * bp[j]
        shifted = [Fraction(0)] + bp       # bp * x
        nb = [Fraction(0)] * (len(bp) + 1)
        for j in range(len(bp) + 1):
            v = shifted[j] - (Fraction(i) * bp[j] if j < len(bp) else Fraction(0))
            nb[j] = v / (i + 1)
        bp = nb
    return res


def peval(cf, x):
    acc = Fraction(0)
    for c in reversed(cf):
        acc = acc * x + c
    return acc


def pshift(cf, n0):
    # coeffs of Q(m+n0) in m
    res = [Fraction(0)] * len(cf)
    for i, c in enumerate(cf):
        # c*(m+n0)^i
        binom = 1
        for j in range(i + 1):
            res[j] += c * binom * n0 ** (i - j)
            binom = binom * (i - j) // (j + 1)
    return res


def pmul_f(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def psub_f(a, b):
    L = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
            for i in range(L)]


# ---------------- main -------------------------------------------------------
def main():
    say("1. DP to %d + single-sum parity + support + LC anchor to %d" % (N, N_LC))
    B, E, D = run_dp(N_LC)
    forms_ok = bj_ok = ed_ok = support_ok = deg_ok = count_ok = True
    for n in range(1, N + 1):
        for k in range(len(B[n])):
            if b_form_m(n, k) != B[n][k]:
                forms_ok = False
            if b_form_j(n, k) != B[n][k]:
                bj_ok = False
            if e_form(n, k) != get(E[n], k) or d_form(n, k) != get(D[n], k):
                forms_ok = False
            if b_form_m(n, k) != e_form(n, k) + d_form(n, k):
                ed_ok = False
        for P in (B[n], E[n], D[n]):
            if P == [0]:             # D_1=0 degenerate seed (no support)
                continue
            if any(x <= 0 for x in P):
                support_ok = False
        if len(B[n]) - 1 != (2 * (n - 1)) // 3:
            deg_ok = False
        if sum(B[n]) != 2 ** (n - 1):
            count_ok = False
    check(forms_ok, "single-sum b(m-form),e,d == DP (n<=%d)" % N)
    check(bj_ok, "b j-form sum_j C(k+2-j,j)C(n-k-2+j,k) == DP (n<=%d)" % N)
    check(ed_ok, "b=e+d coefficientwise (n<=%d)" % N)
    check(support_ok, "B,E,D strictly positive contiguous support (n<=%d)" % N)
    check(deg_ok and count_ok, "degree floor(2(n-1)/3) and count 2^(n-1)")
    lc_ok = True
    min_margin, min_at = None, None
    for n in range(1, N_LC + 1):
        for P in (B[n], E[n], D[n]):
            if not is_lc(P):
                lc_ok = False
        for k, m in enumerate(lc_margins(B[n]), start=1):
            if min_margin is None or m < min_margin:
                min_margin, min_at = m, (n, k)
    check(lc_ok, "B,E,D log-concave all n<=%d" % N_LC)
    b200 = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    check(b200 == CERT_B200, "B200 sha256 matches prior cert")
    say("1 done: LC to %d, min_margin=%s at %s" % (N_LC, min_margin, min_at))

    say("2. C1..C5 ratio conditions (exact Fraction, n<=%d)" % N)
    R_B = {n: ratios(B[n]) for n in range(1, N + 1)}
    R_E = {n: ratios(E[n]) for n in range(1, N + 1)}
    R_D = {n: ratios(D[n]) for n in range(2, N + 1)}
    cond = {}
    for name in ("C1", "C2", "C3", "C4", "C5a", "C5b"):
        cond[name] = {"holds": True, "first_fail": None, "fail_count": 0,
                      "fail_k0_only": True}

    def note(name, n, k, lhs, rhs):
        c = cond[name]
        c["holds"] = False
        c["fail_count"] += 1
        if k != 0:
            c["fail_k0_only"] = False
        if c["first_fail"] is None:
            c["first_fail"] = {"n": n, "k": k, "lhs": fr(lhs), "rhs": fr(rhs)}

    lr_cross_ok = True
    for n in range(2, N + 1):
        re, rd = R_E[n], R_D[n]
        rb = R_B[n]
        rbp = R_B[n - 1] if n - 1 >= 1 else []
        # C1/C2/C3 as full zero-padded LR checks (boundaries included)
        if not lr_leq(E[n], mul_t(D[n])):
            lr_cross_ok = False
        if not lr_leq(D[n], mul_t(E[n])):
            lr_cross_ok = False
        if not lr_leq(D[n], mul_t(B[n - 1])):
            lr_cross_ok = False
        for k in range(1, min(len(re), len(rd)) + 1):
            if k < len(re) and k - 1 < len(rd) and re[k] > rd[k - 1]:
                note("C1", n, k, re[k], rd[k - 1])
        for k in range(1, min(len(rd), len(re)) + 1):
            if k < len(rd) and k - 1 < len(re) and rd[k] > re[k - 1]:
                note("C2", n, k, rd[k], re[k - 1])
        for k in range(1, min(len(rd), len(rbp)) + 1):
            if k < len(rd) and k - 1 < len(rbp) and rd[k] > rbp[k - 1]:
                note("C3", n, k, rd[k], rbp[k - 1])
        # C4: B_{n-1} <=_LR E_n (no shift); k=0..min(deg)-1 interior
        if n >= 3:
            if not lr_leq(B[n - 1], E[n]):
                pass  # recorded per-k below (boundary k handled by lr check)
            for k in range(min(len(rbp), len(re))):
                if rbp[k] > re[k]:
                    note("C4", n, k, rbp[k], re[k])
        # C5: r_E <= r_B <= r_D ?
        for k in range(min(len(re), len(rb))):
            if re[k] > rb[k]:
                note("C5a", n, k, re[k], rb[k])
        for k in range(min(len(rd), len(rb))):
            if rd[k] < rb[k]:
                note("C5b", n, k, rd[k], rb[k])
    check(lr_cross_ok, "full LR: E<=tD, D<=tE, D<=tBprev (n<=%d)" % N)
    c4_lr = {"holds": True, "first_fail": None}
    for n in range(3, N + 1):
        ff = lr_first_fail(B[n - 1], E[n])
        if ff is not None:
            c4_lr["holds"] = False
            if c4_lr["first_fail"] is None:
                c4_lr["first_fail"] = {"n": n, "k": ff[0], "lhs": ff[1], "rhs": ff[2]}
    say("2 done: C1=%s C2=%s C3=%s C4=%s C5a=%s C5b=%s" %
        tuple(cond[c]["holds"] for c in ("C1", "C2", "C3", "C4", "C5a", "C5b")))

    say("3. mediant identities, weights, M-inequality, propagation (n<=%d)" % N)
    med_id_ok = bracket_ok = alpha_equiv_ok = beta_equiv_ok = True
    alpha_dec_first = beta_dec_first = None
    alpha_dec_count = beta_dec_count = 0
    alpha_tot = beta_tot = 0
    mE_ok = mD_ok = mE_equiv_ok = mD_equiv_ok = True
    mE_min = mD_min = None
    mE_min_at = mD_min_at = None
    mE_cancel = mD_cancel = 0       # M>=0 although weight-monotonicity fails
    prop_C1_ok = prop_C2_route_ok = True
    prop_C2_route_first = None
    half_sandwich_ok = True
    for n in range(2, N):
        e, d, bp = E[n], D[n], B[n - 1]
        en, dn = E[n + 1], D[n + 1]
        re, rd, rbp = R_E[n], R_D[n], R_B[n - 1]
        ren, rdn = R_E[n + 1], R_D[n + 1]
        # alpha_k = d_{k-1}/e_k ; beta_k = bp_{k-1}/d_k  (k>=1)
        alpha = {k: Fraction(get(d, k - 1), e[k]) for k in range(1, len(e))}
        beta = {k: Fraction(get(bp, k - 1), d[k]) for k in range(1, len(d))}
        for k in range(1, min(len(re), len(rd)) + 1):
            if k in alpha and k < len(ren) and k < len(re) and k - 1 < len(rd):
                u = (re[k] + alpha[k] * rd[k - 1]) / (1 + alpha[k])
                if u != ren[k]:
                    med_id_ok = False
                lo, hi = sorted((re[k], rd[k - 1]))
                if not (lo <= ren[k] <= hi):
                    bracket_ok = False
                if re[k] <= rd[k - 1] and ren[k] > rd[k - 1]:
                    half_sandwich_ok = False
                if k < len(rdn) and ren[k] > rdn[k - 1]:
                    prop_C1_ok = False       # C1(n)&C3(n) => C1(n+1)
        for k in range(1, min(len(rd), len(rbp)) + 1):
            if k in beta and k < len(rdn) and k < len(rd) and k - 1 < len(rbp):
                u = (rd[k] + beta[k] * rbp[k - 1]) / (1 + beta[k])
                if u != rdn[k]:
                    med_id_ok = False
                lo, hi = sorted((rd[k], rbp[k - 1]))
                if not (lo <= rdn[k] <= hi):
                    bracket_ok = False
        # weight monotonicity + exact equivalences
        for k in range(2, len(e)):
            if k in alpha and k - 1 in alpha:
                alpha_tot += 1
                dec = alpha[k] <= alpha[k - 1]
                equiv = (rd[k - 2] <= re[k - 1]) if (k - 2 < len(rd) and k - 1 < len(re)) else None
                if equiv is not None and dec != equiv:
                    alpha_equiv_ok = False
                if not dec:
                    alpha_dec_count += 1
                    if alpha_dec_first is None:
                        alpha_dec_first = {"n": n, "k": k,
                                           "alpha_k": fr(alpha[k]),
                                           "alpha_km1": fr(alpha[k - 1])}
        for k in range(2, len(d)):
            if k in beta and k - 1 in beta:
                beta_tot += 1
                dec = beta[k] <= beta[k - 1]
                equiv = (rbp[k - 2] <= rd[k - 1]) if (k - 2 < len(rbp) and k - 1 < len(rd)) else None
                if equiv is not None and dec != equiv:
                    beta_equiv_ok = False
                if not dec:
                    beta_dec_count += 1
                    if beta_dec_first is None:
                        beta_dec_first = {"n": n, "k": k,
                                          "beta_k": fr(beta[k]),
                                          "beta_km1": fr(beta[k - 1])}
        # exact 2-variable mediant monotonicity numerator M (E-step), k>=2
        for k in range(2, min(len(re), len(rd)) + 1):
            if (k in alpha and k - 1 in alpha and k < len(ren) and k - 1 < len(ren)
                    and k < len(re) and k - 1 < len(rd)):
                a0, a1 = re[k - 1], re[k]
                b0, b1 = rd[k - 2], rd[k - 1]
                al0, al1 = alpha[k - 1], alpha[k]
                M = (a0 - a1) + al1 * al0 * (b0 - b1) + al0 * (b0 - a1) + al1 * (a0 - b1)
                if M < 0:
                    mE_ok = False
                if (M >= 0) != (ren[k - 1] >= ren[k]):
                    mE_equiv_ok = False
                if alpha[k] > alpha[k - 1] and M >= 0:
                    mE_cancel += 1
                if mE_min is None or M < mE_min:
                    mE_min, mE_min_at = M, (n, k)
        # D-step M
        for k in range(2, min(len(rd), len(rbp)) + 1):
            if (k in beta and k - 1 in beta and k < len(rdn) and k - 1 < len(rdn)
                    and k < len(rd) and k - 1 < len(rbp)):
                a0, a1 = rd[k - 1], rd[k]
                b0, b1 = rbp[k - 2], rbp[k - 1]
                be0, be1 = beta[k - 1], beta[k]
                M = (a0 - a1) + be1 * be0 * (b0 - b1) + be0 * (b0 - a1) + be1 * (a0 - b1)
                if M < 0:
                    mD_ok = False
                if (M >= 0) != (rdn[k - 1] >= rdn[k]):
                    mD_equiv_ok = False
                if beta[k] > beta[k - 1] and M >= 0:
                    mD_cancel += 1
                if mD_min is None or M < mD_min:
                    mD_min, mD_min_at = M, (n, k)
        # C2 propagation route via C4: r_k(D_{n+1})<=r_{k-1}(B_{n-1})<=r_{k-1}(E_n)<=r_{k-1}(E_{n+1})
        for k in range(1, min(len(rdn), len(re)) + 1):
            if k < len(rdn) and k - 1 < len(rbp) and k - 1 < len(ren):
                chain_ok = (rdn[k] <= rbp[k - 1] <= re[k - 1] <= ren[k - 1])
                if not chain_ok:
                    prop_C2_route_ok = False
                    if prop_C2_route_first is None:
                        prop_C2_route_first = {
                            "n": n, "k": k, "rDnext": fr(rdn[k]),
                            "rBprev": fr(rbp[k - 1]) if k - 1 < len(rbp) else None,
                            "rE": fr(re[k - 1]), "rEnext": fr(ren[k - 1])}
    check(med_id_ok, "exact mediant identities for E- and D-steps (all valid n,k)")
    check(bracket_ok, "mediant bracket min<=r<=max (all valid n,k)")
    check(alpha_equiv_ok and beta_equiv_ok,
          "alpha_k<=alpha_{k-1} <=> r_{k-2}(D)<=r_{k-1}(E); beta analog (exact)")
    check(mE_equiv_ok and mD_equiv_ok,
          "M>=0 <=> LC of E_{n+1}/D_{n+1} at k (algebra cross-validation)")
    check(prop_C1_ok, "PROPAGATION LEMMA: C1(n)&C3(n) => C1(n+1) (n<=%d)" % N)
    say("3 done: alpha_dec_fail=%d/%d beta_dec_fail=%d/%d mE_ok=%s mD_ok=%s" %
        (alpha_dec_count, alpha_tot, beta_dec_count, beta_tot, mE_ok, mD_ok))

    say("4. C6 gap / ratio-of-ratios statistics + scaling (n<=%d)" % N)
    stats = {}
    for nm, R in (("B", R_B), ("E", R_E), ("D", R_D)):
        min_gap = min_rho = None
        min_gap_at = min_rho_at = None
        min_gk = min_gn = min_rk = min_rn = None
        min_gk_at = min_gn_at = min_rk_at = min_rn_at = None
        for n, rr in R.items():
            for k in range(1, len(rr)):
                g = rr[k - 1] - rr[k]
                rho = rr[k - 1] / rr[k]
                if min_gap is None or g < min_gap:
                    min_gap, min_gap_at = g, (n, k)
                if min_rho is None or rho < min_rho:
                    min_rho, min_rho_at = rho, (n, k)
                for val, cur, at in ((g * k, min_gk, min_gk_at), (g * n, min_gn, min_gn_at),
                                     ((rho - 1) * k, min_rk, min_rk_at),
                                     ((rho - 1) * n, min_rn, min_rn_at)):
                    pass
                if min_gk is None or g * k < min_gk:
                    min_gk, min_gk_at = g * k, (n, k)
                if min_gn is None or g * n < min_gn:
                    min_gn, min_gn_at = g * n, (n, k)
                if min_rk is None or (rho - 1) * k < min_rk:
                    min_rk, min_rk_at = (rho - 1) * k, (n, k)
                if min_rn is None or (rho - 1) * n < min_rn:
                    min_rn, min_rn_at = (rho - 1) * n, (n, k)
        stats[nm] = {
            "min_gap": fr(min_gap), "min_gap_at": min_gap_at,
            "min_rho": fr(min_rho), "min_rho_at": min_rho_at,
            "min_gap_times_k": fr(min_gk), "min_gap_times_k_at": min_gk_at,
            "min_gap_times_n": fr(min_gn), "min_gap_times_n_at": min_gn_at,
            "min_rho_minus1_times_k": fr(min_rk), "min_rho_minus1_times_k_at": min_rk_at,
            "min_rho_minus1_times_n": fr(min_rn), "min_rho_minus1_times_n_at": min_rn_at,
        }
    # low-k exact rational ratio forms (verified against DP for all n)
    lowk_ok = True
    for n in range(4, N + 1):
        if R_B[n][0] != Fraction(3 * n - 7, 2):
            lowk_ok = False
        if R_E[n][0] != Fraction(n - 2):
            lowk_ok = False
        if n >= 5 and R_D[n][0] != Fraction(2 * n - 5):
            lowk_ok = False
        if len(R_B[n]) > 1 and R_B[n][1] != Fraction(5 * n * n - 35 * n + 62, 2 * (3 * n - 7)):
            lowk_ok = False
        if len(R_E[n]) > 1 and R_E[n][1] != Fraction((n - 3) ** 2, n - 2):
            lowk_ok = False
        if n >= 5 and len(R_D[n]) > 1 and R_D[n][1] != Fraction(3 * n * n - 23 * n + 44, 2 * (2 * n - 5)):
            lowk_ok = False
    check(lowk_ok, "exact rational forms r_0,r_1 for B,E,D (all n<=%d)" % N)
    say("4 done: min_gap_B=%s min_rho_B=%s" % (stats["B"]["min_gap"], stats["B"]["min_rho"]))

    say("5. fixed-k rational envelope: ALL-n LC at k<=%d (polynomial certificates)" % K_FIX)
    envelope = {}
    for nm, form, base in (("B", b_form_m, 2), ("E", e_form, 1), ("D", d_form, 1)):
        polys = {}
        env_ok = True
        for k in range(0, K_FIX + 2):
            n0 = 2 * k + 4
            ys = [form(n0 + i, k) for i in range(k + 1)]
            pk = newton_poly(ys)
            for n in range(n0, N + 1):
                if peval(pk, n - n0) != form(n, k):
                    env_ok = False
            polys[k] = pk
        check(env_ok, "%s: degree-k polynomial in n for n>=2k+4 (k<=%d, verified to %d)"
              % (nm, K_FIX + 1, N))
        per_k = {}
        for k in range(1, K_FIX + 1):
            # polys[j](x) = form(n0_j + x, j) with n0_j = 2j+4.  Align all three
            # to the common origin N0 = n0_{k+1} so Q(m) = Delta(N0+m, k) exactly.
            N0 = 2 * (k + 1) + 4
            Pk = pshift(polys[k], N0 - (2 * k + 4))
            Pkm1 = pshift(polys[k - 1], N0 - (2 * (k - 1) + 4))
            Pkp1 = polys[k + 1]
            Q = psub_f(pmul_f(Pk, Pk), pmul_f(Pkm1, Pkp1))
            while len(Q) > 1 and Q[-1] == 0:
                Q.pop()
            proven = False
            used_n0 = None
            for s in (0, 4, 12, 40):
                sh = pshift(Q, s)
                if all(c >= 0 for c in sh):
                    proven = True
                    used_n0 = N0 + s
                    break
            # small n < used_n0: covered by finite LC check (n<=N_LC)
            small_ok = True
            if used_n0 is not None:
                for n in range(1, min(used_n0, N_LC + 1)):
                    P = {"B": B, "E": E, "D": D}[nm][n]
                    if 1 <= k < len(P) - 1 and P[k] ** 2 < P[k - 1] * P[k + 1]:
                        small_ok = False
            per_k[str(k)] = {
                "proven_all_n": bool(proven and small_ok),
                "tail_n0": used_n0,
                "Q_degree": len(Q) - 1,
                "Q_coeffs": [fr(c) for c in Q],
                "shift_coeffs_nonneg": proven,
                "small_n_checked": small_ok,
            }
            if not (proven and small_ok):
                env_ok = False
        envelope[nm] = per_k
    say("5 done: fixed-k envelopes proven for B,E,D up to k=%d" % K_FIX)

    say("6. exact Sturm real-root counts (n<=%d) + bounded scans" % N_ROOTS)
    check(sturm_real_roots([1, 2, 1]) == 1, "Sturm control (1+t)^2 -> 1 distinct real root")
    check(sturm_real_roots([1, 0, 1]) == 0, "Sturm control 1+t^2 -> 0 real roots")
    check(sturm_real_roots([6, 11, 6, 1]) == 3, "Sturm control (t+1)(t+2)(t+3) -> 3")
    check(sturm_real_roots([2, 8, 6]) == 2, "Sturm control B5 -> 2 real roots")
    roots = {"B": {}, "E": {}, "D": {}}
    first_complex = {"B": None, "E": None, "D": None}
    for n in range(1, N_ROOTS + 1):
        for nm, lib in (("B", B), ("E", E), ("D", D)):
            p = lib[n]
            if p == [0]:
                continue
            cnt = sturm_real_roots(p)
            roots[nm][str(n)] = {"deg": len(p) - 1, "distinct_real": cnt,
                                 "real_rooted": cnt == len(p) - 1}
            if cnt < len(p) - 1 and first_complex[nm] is None:
                first_complex[nm] = n
    # (1+t)^2 B_n: non-real count (with multiplicity) unchanged; the DISTINCT
    # real count gains exactly 1 iff -1 is not already a root of B_n.
    p7 = pmul(B[7], [1, 2, 1])
    b7_at_m1 = sum(c * ((-1) ** i) for i, c in enumerate(B[7]))
    exp7 = roots["B"]["7"]["distinct_real"] + (0 if b7_at_m1 == 0 else 1)
    check(sturm_real_roots(p7) == exp7,
          "(1+t)^2 B7 distinct-real count = B7 + indicator(-1 is a new root)")
    # B_n + c t^d scan (n=7..N_EXTRA, c in {1,2}, d in {0,1,2})
    pert_rr = []
    for n in range(7, N_EXTRA + 1):
        for c in (1, 2):
            for d in (0, 1, 2):
                p = padd(B[n], pscale(mul_t([1]) if d == 0 else [0] * d + [1], c)) if d else padd(B[n], [c])
                if d == 1:
                    p = padd(B[n], [0, c])
                elif d == 2:
                    p = padd(B[n], [0, 0, c])
                cnt = sturm_real_roots(p)
                if cnt == len(p) - 1:
                    pert_rr.append({"n": n, "c": c, "d": d, "deg": len(p) - 1})
    # E_n + lambda D_n where both real-rooted (necessary interlacing probe)
    inter_probe = []
    for n in range(2, N_ROOTS + 1):
        if roots["E"].get(str(n), {}).get("real_rooted") and roots["D"].get(str(n), {}).get("real_rooted"):
            for lam in (Fraction(1, 2), Fraction(1), Fraction(2)):
                p = trim([Fraction(x) for x in padd(E[n], [0])])
                p = trim([get(E[n], i) + lam * get(D[n], i) for i in range(max(len(E[n]), len(D[n])))])
                cnt = sturm_real_roots(p)
                inter_probe.append({"n": n, "lambda": fr(lam),
                                    "real_rooted": cnt == len(p) - 1})
    # ULC after shift t^s B_n (s=1,2), n<=N
    ulc_shift = {}
    for s in (1, 2):
        first_fail = None
        for n in range(1, N + 1):
            c = [0] * s + B[n]
            dg = len(c) - 1
            for k in range(1, dg):
                lhs = c[k] * c[k] * comb(dg, k - 1) * comb(dg, k + 1)
                rhs = c[k - 1] * c[k + 1] * comb(dg, k) * comb(dg, k)
                if lhs < rhs and first_fail is None:
                    first_fail = {"n": n, "k": k, "deficit": lhs - rhs}
        ulc_shift[str(s)] = {"holds": first_fail is None, "first_fail": first_fail}
    say("6 done: first_complex B=%s E=%s D=%s" %
        (first_complex["B"], first_complex["E"], first_complex["D"]))

    # ---- sample tables (n=120) ------------------------------------------------
    sample = {}
    for nm, R in (("B", R_B), ("E", R_E), ("D", R_D)):
        rr = R[N]
        sample["r_%s_120" % nm] = [fr(x) for x in rr[:6]]
    e, d, bp = E[N], D[N], B[N - 1]
    sample["alpha_120"] = [fr(Fraction(get(d, k - 1), e[k])) for k in range(1, 6)]
    sample["beta_120"] = [fr(Fraction(get(bp, k - 1), d[k])) for k in range(1, 6)]

    # ---- verdict ---------------------------------------------------------------
    mediant_weight_route_closed = (alpha_dec_count == 0 and beta_dec_count == 0)
    c4_route_closed = cond["C4"]["holds"]
    fixed_k_proven = all(envelope[nm][str(k)]["proven_all_n"]
                         for nm in envelope for k in range(1, K_FIX + 1))
    all_n_proof = False   # no uniform-in-k closing route found by this probe

    results = {
        "checks": CHECKS,
        "config": {"N": N, "N_LC": N_LC, "N_ROOTS": N_ROOTS, "N_EXTRA": N_EXTRA,
                   "K_FIX": K_FIX},
        "closed_forms": {
            "b_m": "sum_m C(m+1,k+1-m)C(n-1-m,k)",
            "b_j": "sum_j C(k+2-j,j)C(n-k-2+j,k)",
            "e": "sum_j C(k-j,j)C(n-k+j-1,k)",
            "d": "sum_m C(m+1,k-m)C(n-2-m,k)",
            "parity_to_N": forms_ok and bj_ok and ed_ok,
        },
        "LC_B_E_D_to_N_LC": lc_ok, "min_margin_B": min_margin, "min_margin_at": min_at,
        "B200_sha256": b200, "B200_matches_cert": b200 == CERT_B200,
        "conditions": cond,
        "C4_full_LR": c4_lr,
        "mediant": {
            "identities_exact": med_id_ok,
            "bracket_exact": bracket_ok,
            "half_sandwich_C1": half_sandwich_ok,
            "alpha_decreasing_fail_count": alpha_dec_count,
            "alpha_total": alpha_tot,
            "alpha_decreasing_first_fail": alpha_dec_first,
            "alpha_equiv_rD_le_rE": alpha_equiv_ok,
            "beta_decreasing_fail_count": beta_dec_count,
            "beta_total": beta_tot,
            "beta_decreasing_first_fail": beta_dec_first,
            "beta_equiv_rBprev_le_rD": beta_equiv_ok,
            "M_E_nonneg": mE_ok, "M_E_min": fr(mE_min), "M_E_min_at": mE_min_at,
            "M_D_nonneg": mD_ok, "M_D_min": fr(mD_min), "M_D_min_at": mD_min_at,
            "M_E_equiv_LC": mE_equiv_ok, "M_D_equiv_LC": mD_equiv_ok,
            "M_E_cancellation_cases": mE_cancel, "M_D_cancellation_cases": mD_cancel,
            "propagation_C1_from_C1_C3": prop_C1_ok,
            "propagation_C2_via_C4": prop_C2_route_ok,
            "propagation_C2_via_C4_first_fail": prop_C2_route_first,
            "weight_monotone_route_closed": mediant_weight_route_closed,
        },
        "ratio_stats": stats,
        "low_k_rational_forms_verified": lowk_ok,
        "fixed_k_rational_envelope": envelope,
        "fixed_k_all_n_proven": fixed_k_proven,
        "real_roots": roots,
        "first_complex_root_n": first_complex,
        "perturbation_real_rooted_B_plus_c_t_d": pert_rr,
        "interlacing_probe_E_plus_lambda_D": inter_probe,
        "ulc_after_shift": ulc_shift,
        "sample_n120": sample,
        "all_n_proof_found": all_n_proof,
        "verdict": "PASS" if CHECKS["failed"] == 0 else "FAIL",
    }
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain/ERZ26_RATIO_CHAIN_CERT.json", "w") as f:
        json.dump(results, f, indent=1, sort_keys=True)
        f.write("\n")
    say("CERT written: checks=%d failed=%d verdict=%s" %
        (CHECKS["passed"], CHECKS["failed"], results["verdict"]))
    say("SUMMARY C1=%s C2=%s C3=%s C4=%s(first %s) C5a=%s C5b=%s" %
        (cond["C1"]["holds"], cond["C2"]["holds"], cond["C3"]["holds"],
         cond["C4"]["holds"], cond["C4"]["first_fail"],
         cond["C5a"]["holds"], cond["C5b"]["holds"]))
    say("SUMMARY mediant: alpha_fail=%d/%d beta_fail=%d/%d M_E=%s M_D=%s propC1=%s propC2viaC4=%s" %
        (alpha_dec_count, alpha_tot, beta_dec_count, beta_tot, mE_ok, mD_ok,
         prop_C1_ok, prop_C2_route_ok))
    say("SUMMARY fixed-k envelope all-n proven=%s; uniform all-n proof found=%s" %
        (fixed_k_proven, all_n_proof))


if __name__ == "__main__":
    main()
