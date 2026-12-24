"""ERZ26 Conjecture 4.6 -- two-pronged TP / Newton-basis follow-up.

Prong 1 (Total Positivity):
  * Exact column generating functions B_k(x)=x^k Phi_{k+2}(x)/(1-x)^{k+1},
    E_k(x)=x^{k+1} Phi_k(x)/(1-x)^{k+1}, D_k=B_k-E_k, where
    Phi_m(x)=sum_j C(m-j,j) x^{m-j} (reciprocal Fibonacci polynomial,
    Phi_m=x(Phi_{m-1}+Phi_{m-2}), Phi_0=1, Phi_1=x).
  * Phi_m(x)=x^{ceil(m/2)} Q_m(x); the nonzero roots of Phi_m are exactly
    -4 cos^2(j pi/(m+1)), j=1..floor(m/2) (Chebyshev U_m lemma).  Hence every
    column sequence (b_{n,k})_n is a Polya-frequency PF_infty sequence
    (Aissen-Schoenberg-Whitney): numerator real-rooted nonpositive, denominator
    (1-x)^{k+1}.  Certified by EXACT rational Sturm root counts in (-4,0).
    Consequence: column-Toeplitz matrices are TP_infty and columns are
    log-concave in n.  This is a genuine ALL-n, ALL-k theorem.
  * Array (b_{n,k}) TP2/TP3/TP4/TP5 finite minor scans (exact).
  * Production matrix J=M^{-1} M_shift of the support-start lower-triangular
    submatrix M_{r,c}=b_{ceil(3r/2)+1,c}: EXACT obstruction (negative entries).
  * TP2 of the (n,k)-array does NOT imply row log-concavity (logical
    independence; exact 2x3 witness).  Per-point rational-cone membership is
    vacuous; a fixed-coefficient minor-template identity is tested and fails.

Prong 2 (Newton-basis all-n positivity):
  * b_{n,k}=P_k(n) as an exact degree-k polynomial for ALL n>=k+2.
  * Delta_k(n)=P_k(n)^2-P_{k-1}(n)P_{k+1}(n) valid for n>=k+3.
  * Minimal Newton shift n0(k)=k+3: Delta_k(n)=sum_m c_{k,m} C(n-(k+3),m)
    with c_{k,m} INTEGERS >=0 for every k<=60 (verified).  Vandermonde /
    Chu product-to-sum linearization reproduces c_{k,m} exactly.
  * Boundary strip ceil(3k/2)+1<=n<2k+4 and trivial region checked exactly;
    head n=2..k+2 checked exactly => Conjecture 4.6 PROVED for all n at each
    fixed k<=60.
  * Support-closure failures at k=1,3 in the prior cert are pure low-n
    polynomial-extrapolation artifacts (offset below k+3), NOT LC failures.
  * Remaining bottleneck (general k): uniform-in-k nonnegativity of c_{k,m}.

Pure stdlib exact int/Fraction; ZERO floats; no bare asserts (check() raises).
All loops bounded.  Deterministic sort_keys JSON certificate.
"""
import hashlib
import json
import time
from fractions import Fraction as F
from math import comb

N_FORM = 120
N_DP = 220
N_GF = 60
K_GF = 12
M_STURM = 62          # Phi_m real-rootedness, m=2..M_STURM
N_TP2 = 90
N_TP3 = 28
N_TP4 = 12
N_TP5 = 9
K_PROD = 20
K_NEWTON = 60
K_LIN = 20
K_ALC = 30
CERT_B200 = "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b"
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/TP_NEWTON_CERT.json"

CHECKS = {"passed": 0, "failed": 0}
T0 = time.monotonic()


def say(m):
    print("[%6.2fs] %s" % (time.monotonic() - T0, m), flush=True)


def check(cond, msg):
    if cond:
        CHECKS["passed"] += 1
    else:
        CHECKS["failed"] += 1
        raise RuntimeError("CHECK FAILED: " + msg)


def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def ceildiv(a, b):
    return -(-a // b)


def get(p, i):
    return p[i] if 0 <= i < len(p) else 0


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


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


def mul_t(a):
    return [0] + list(a)


# ---------------- Fraction polynomial helpers --------------------------------
def fget(p, i):
    return p[i] if 0 <= i < len(p) else F(0)


def ftrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def pmul_f(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return r


def psub_f(a, b):
    L = max(len(a), len(b))
    return [fget(a, i) - fget(b, i) for i in range(L)]


def peval_f(cf, x):
    acc = F(0)
    for c in reversed(cf):
        acc = acc * x + c
    return acc


def fall_poly(offset, j):
    p = [F(1)]
    for i in range(j):
        q = [F(0)] * (len(p) + 1)
        for t, c in enumerate(p):
            q[t] += c * F(offset - i)
            q[t + 1] += c
        p = q
    return p


def b_poly(k):
    acc = [F(0)]
    fact = 1
    for q in range(1, k + 1):
        fact *= q
    for r in range((k + 2) // 2 + 1):
        co = C(k + 2 - r, r)
        if not co:
            continue
        for t, c in enumerate(fall_poly(-k - 2 + r, k)):
            while len(acc) <= t:
                acc.append(F(0))
            acc[t] += F(co) * c / fact
    return acc


def newton_coeffs(P, a, deg):
    vals = [peval_f(P, a + i) for i in range(deg + 1)]
    return [sum(((-1) ** (m - i)) * C(m, i) * vals[i] for i in range(m + 1))
            for m in range(deg + 1)]


def linmul(A, B):
    # binomial-basis product: C(x,a)C(x,b)=sum_m C(m,a)C(a,a+b-m) C(x,m)
    R = [F(0)] * (len(A) + len(B) - 1)
    for a, ca in enumerate(A):
        if not ca:
            continue
        for b, cb in enumerate(B):
            if not cb:
                continue
            for m in range(max(a, b), a + b + 1):
                R[m] += ca * cb * F(C(m, a) * C(a, a + b - m))
    return R


# ---------------- closed forms / DP ------------------------------------------
def b_form(n, k):
    return sum(C(k + 2 - j, j) * C(n - k - 2 + j, k) for j in range(k + 3))


def e_form(n, k):
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(k + 1))


def d_form(n, k):
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(k + 2))


def run_dp(nmax):
    B = {1: [1], 2: [2]}
    E = {1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    e, d = [1], [1]
    for n in range(2, nmax):
        en = padd(e, mul_t(d))
        dn = padd(d, mul_t(B[n - 1]))
        B[n + 1] = padd(en, dn)
        E[n + 1] = en
        D[n + 1] = dn
        e, d = en, dn
    return B, E, D


def Phi(m):
    p = [F(0)] * (m + 1)
    for j in range(m // 2 + 1):
        p[m - j] += F(C(m - j, j))
    return p


def series_rat(num, denpow, N):
    inv = [F(C(denpow + i - 1, i)) for i in range(N + 1)]
    out = [F(0)] * (N + 1)
    for i, a in enumerate(num):
        if a:
            for j in range(N + 1 - i):
                out[i + j] += a * inv[j]
    return out


# ---------------- exact Sturm ------------------------------------------------
def deriv(p):
    return ftrim([F(i) * p[i] for i in range(1, len(p))]) or [F(0)]


def prem(a, b):
    a = list(a)
    b = ftrim(b)
    while len(a) >= len(b) and any(a):
        d = len(a) - len(b)
        lc = a[-1] / b[-1]
        for i in range(len(b)):
            a[d + i] -= lc * b[i]
        a = ftrim(a)
        if len(a) < len(b):
            break
    return a


def sturm_seq(p):
    p = ftrim(p)
    seq = [p, deriv(p)]
    while True:
        r = prem(seq[-2], seq[-1])
        if not any(r):
            break
        seq.append(ftrim([-x for x in r]))
    return seq


def sign_var(seq, x):
    vals = []
    for p in seq:
        v = peval_f(p, x)
        if v != 0:
            vals.append(1 if v > 0 else -1)
    return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])


# ---------------- exact linear algebra ---------------------------------------
def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    s = 0
    for j in range(n):
        minor = [[M[r][c] for c in range(n) if c != j] for r in range(1, n)]
        s += ((-1) ** j) * M[0][j] * det(minor)
    return s


def inv_lower(M):
    n = len(M)
    Inv = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        Inv[i][i] = 1 / M[i][i]
        for j in range(i):
            Inv[i][j] = -sum(M[i][t] * Inv[t][j] for t in range(j, i)) / M[i][i]
    return Inv


def solve_lin(A, b):
    # exact Gaussian elimination over Q; returns (solution or None, consistent)
    n = len(A[0])
    Aug = [[F(x) for x in row] + [F(bb)] for row, bb in zip(A, b)]
    m = len(Aug)
    piv = []
    r = 0
    for c in range(n):
        pr = None
        for i in range(r, m):
            if Aug[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        Aug[r], Aug[pr] = Aug[pr], Aug[r]
        pv = Aug[r][c]
        Aug[r] = [x / pv for x in Aug[r]]
        for i in range(m):
            if i != r and Aug[i][c] != 0:
                f = Aug[i][c]
                Aug[i] = [Aug[i][j] - f * Aug[r][j] for j in range(n + 1)]
        piv.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if all(Aug[i][j] == 0 for j in range(n)) and Aug[i][n] != 0:
            return None, False
    sol = [F(0)] * n
    for i, c in enumerate(piv):
        sol[c] = Aug[i][n]
    return sol, True


def main():
    say("0. DP + closed forms + recurrence + B200")
    B, E, D = run_dp(N_DP)
    forms_ok = ed_ok = True
    for n in range(1, N_FORM + 1):
        for k in range(len(B[n])):
            if b_form(n, k) != B[n][k]:
                forms_ok = False
            if e_form(n, k) != get(E[n], k) or d_form(n, k) != get(D[n], k):
                forms_ok = False
            if b_form(n, k) != e_form(n, k) + d_form(n, k):
                ed_ok = False
    check(forms_ok, "closed forms b,e,d == DP (n<=%d)" % N_FORM)
    check(ed_ok, "b=e+d coefficientwise (n<=%d)" % N_FORM)
    rec_ok = True
    for n in range(3, N_FORM):
        rhs = padd(padd(pmul(B[n], [2]), pmul(B[n - 1], [-1, 1])),
                   pmul(B[n - 2], [0, -1, 1]))
        if B[n + 1] != rhs:
            rec_ok = False
    check(rec_ok, "scalar recurrence B_{n+1}=2B_n+(t-1)B_{n-1}+t(t-1)B_{n-2}")
    b200 = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    check(b200 == CERT_B200, "B200 sha256 matches prior cert")
    say("0 done")

    # ================= PRONG 1 =================
    say("1a. column generating functions (rational, exact series parity)")
    gf_ok = True
    for k in range(1, K_GF + 1):
        numB = [F(0)] * k + Phi(k + 2)
        sB = series_rat(numB, k + 1, N_GF)
        numE = [F(0)] * (k + 1) + Phi(k)
        sE = series_rat(numE, k + 1, N_GF)
        for n in range(2, N_GF + 1):
            if sB[n] != F(b_form(n, k)):
                gf_ok = False
            if sE[n] != F(e_form(n, k)):
                gf_ok = False
            if sB[n] - sE[n] != F(d_form(n, k)):
                gf_ok = False
    check(gf_ok, "B_k=x^k Phi_{k+2}/(1-x)^{k+1}, E_k=x^{k+1}Phi_k/(1-x)^{k+1}, D=B-E (k<=%d,n<=%d)" % (K_GF, N_GF))
    # Phi recurrence
    phi_rec = True
    for m in range(2, M_STURM + 1):
        lhs = Phi(m)
        rhs = [F(0)] + [fget(Phi(m - 1), i) + fget(Phi(m - 2), i) for i in range(m)]
        if ftrim(lhs) != ftrim(rhs):
            phi_rec = False
    check(phi_rec, "Phi_m=x(Phi_{m-1}+Phi_{m-2}) (m<=%d)" % M_STURM)
    say("1a done")

    say("1b. Sturm real-rootedness of Phi_m => columns PF_infty (m=2..%d)" % M_STURM)
    sturm = {}
    pf_ok = True
    for m in range(2, M_STURM + 1):
        ph = Phi(m)
        z = ceildiv(m, 2)
        Q = ftrim(ph[z:])
        deg = len(Q) - 1
        seq = sturm_seq(Q)
        roots = sign_var(seq, F(-4)) - sign_var(seq, F(0))
        sturm[str(m)] = {"deg": deg, "roots_in_minus4_0": roots}
        if roots != deg:
            pf_ok = False
    check(pf_ok, "all nonzero roots of Phi_m real in (-4,0) => PF_infty columns (m<=%d)" % M_STURM)
    # consequence: column log-concavity in n (exact, large grid)
    col_lc = True
    for k in range(0, 30):
        for n in range(3, N_DP):
            if b_form(n, k) ** 2 < b_form(n - 1, k) * b_form(n + 1, k):
                col_lc = False
    check(col_lc, "column LC in n: b_{n,k}^2>=b_{n-1,k}b_{n+1,k} (k<30,n<%d)" % N_DP)
    say("1b done")

    say("1c. array TP2/TP3/TP4/TP5 minor scans")
    minors = {}
    for nm, lib in (("b", B), ("e", E), ("d", D)):
        first = None
        cnt = 0
        for n2 in range(3, N_TP2 + 1):
            if first:
                break
            for n1 in range(2, n2):
                if first:
                    break
                r1, r2 = lib[n1], lib[n2]
                top = max(len(r1), len(r2))
                for k1 in range(top):
                    if first:
                        break
                    for k2 in range(k1 + 1, top):
                        a, b = get(r1, k1), get(r1, k2)
                        c, d = get(r2, k1), get(r2, k2)
                        if a == 0 and b == 0:
                            continue
                        cnt += 1
                        if a * d - b * c < 0:
                            first = {"n1": n1, "n2": n2, "k1": k1, "k2": k2,
                                     "minor": a * d - b * c}
                            break
        minors[nm + "_TP2"] = {"all_nonneg": first is None, "first_neg": first,
                               "scanned": cnt, "n_cap": N_TP2}

    def scan_order(order, ncap):
        rows = list(range(2, ncap + 1))
        first = None
        cnt = 0
        idx = list(range(len(rows)))

        def rec(sel):
            nonlocal first, cnt
            if first:
                return
            if len(sel) == order:
                ns = [rows[i] for i in sel]
                top = max(len(B[n]) for n in ns)
                cols = list(range(top))
                cidx = list(range(len(cols)))

                def crec(cs):
                    nonlocal first, cnt
                    if first:
                        return
                    if len(cs) == order:
                        ks = [cols[i] for i in cs]
                        M = [[get(B[n], k) for k in ks] for n in ns]
                        cnt += 1
                        if det(M) < 0:
                            first = {"rows": ns, "cols": ks, "det": det(M)}
                        return
                    start = cs[-1] + 1 if cs else 0
                    for i in range(start, len(cidx)):
                        crec(cs + [i])
                        if first:
                            return
                crec([])
                return
            start = sel[-1] + 1 if sel else 0
            for i in range(start, len(idx)):
                rec(sel + [i])
                if first:
                    return
        rec([])
        return {"all_nonneg": first is None, "first_neg": first,
                "scanned": cnt, "n_cap": ncap}

    minors["b_TP3"] = scan_order(3, N_TP3)
    minors["b_TP4"] = scan_order(4, N_TP4)
    minors["b_TP5"] = scan_order(5, N_TP5)
    check(minors["b_TP2"]["all_nonneg"] and minors["e_TP2"]["all_nonneg"]
          and minors["d_TP2"]["all_nonneg"], "array TP2 b,e,d (n<=%d)" % N_TP2)
    say("1c done: b.TP2=%s e.TP2=%s d.TP2=%s TP3=%s TP4=%s TP5=%s" %
        (minors["b_TP2"]["all_nonneg"], minors["e_TP2"]["all_nonneg"],
         minors["d_TP2"]["all_nonneg"], minors["b_TP3"]["all_nonneg"],
         minors["b_TP4"]["all_nonneg"], minors["b_TP5"]["all_nonneg"]))

    say("1d. production matrix of support-start submatrix (exact)")
    M = [[F(b_form(ceildiv(3 * r, 2) + 1, c)) for c in range(K_PROD + 1)]
         for r in range(K_PROD + 2)]
    lt = all(M[r][c] == 0 for r in range(K_PROD + 1) for c in range(r + 1, K_PROD + 1))
    pd = all(M[r][r] > 0 for r in range(K_PROD + 1))
    check(lt and pd, "support-start submatrix lower-triangular positive diagonal")
    Minv = inv_lower([row[:] for row in M[:K_PROD + 1]])
    J = [[sum(Minv[r][t] * M[t + 1][c] for t in range(K_PROD + 1))
          for c in range(K_PROD + 1)] for r in range(K_PROD + 1)]
    jneg = [(r, c, str(J[r][c])) for r in range(K_PROD + 1)
            for c in range(K_PROD + 1) if J[r][c] < 0]
    jtri = all(J[r][c] == 0 for r in range(K_PROD + 1)
               for c in range(K_PROD + 1) if c > r + 1 or c < r - 1)
    prod = {"lower_tri": lt, "pos_diag": pd, "J_nonneg": not jneg,
            "J_tridiagonal": jtri, "J_first_neg": jneg[:6],
            "J_neg_count": len(jneg), "K": K_PROD}
    say("1d done: J_nonneg=%s J_tridiagonal=%s (neg_count=%d)" %
        (not jneg, jtri, len(jneg)))

    say("1e. TP2 =/> row-LC independence + fixed-template cone test")
    # exact 2x3 TP2 array whose second row is NOT log-concave
    W = [[1, 1, 2], [2, 3, 7]]
    w_tp2 = all(W[0][i] * W[1][j] - W[0][j] * W[1][i] >= 0
                for i in range(3) for j in range(i + 1, 3))
    w_row_lc = W[1][1] ** 2 >= W[1][0] * W[1][2]
    check(w_tp2 and not w_row_lc, "TP2 array with non-LC row exists (independence witness)")
    independence = {"witness": W, "TP2": w_tp2, "row2_LC": w_row_lc}
    # fixed-coefficient template: Delta(n,k)=c1*M1+c2*M2, M adjacent-row minors
    def M1(n, k):
        return get(B[n - 1], k - 1) * get(B[n], k) - get(B[n - 1], k) * get(B[n], k - 1)

    def M2(n, k):
        return get(B[n], k - 1) * get(B[n + 1], k) - get(B[n], k) * get(B[n + 1], k - 1)

    pts = [(n, k) for n in range(6, 30) for k in range(2, 8)
           if 1 <= k < len(B[n]) - 1]
    A = [[F(M1(n, k)), F(M2(n, k))] for n, k in pts]
    bb = [F(get(B[n], k) ** 2 - get(B[n], k - 1) * get(B[n], k + 1)) for n, k in pts]
    sol, consistent = solve_lin(A, bb)
    template = {"consistent": consistent,
                "solution": [str(x) for x in sol] if sol else None,
                "nonneg": bool(sol and all(x >= 0 for x in sol))}
    say("1e done: template consistent=%s nonneg=%s" % (consistent, template["nonneg"]))

    # ================= PRONG 2 =================
    say("2. Newton-basis positivity (k<=%d)" % K_NEWTON)
    bp = {k: b_poly(k) for k in range(0, K_NEWTON + 3)}
    regime_ok = True
    for k in range(0, K_NEWTON + 2):
        for n in range(k + 2, k + 2 + 2 * k + 6):
            if peval_f(bp[k], n) != F(b_form(n, k)):
                regime_ok = False
    check(regime_ok, "b_{n,k}=P_k(n) polynomial for ALL n>=k+2 (k<=%d)" % (K_NEWTON + 1))
    newton = {}
    head_fail = []
    strip_fail = []
    for k in range(1, K_NEWTON + 1):
        Dk = ftrim(psub_f(pmul_f(bp[k], bp[k]), pmul_f(bp[k - 1], bp[k + 1])))
        deg = len(Dk) - 1
        a = k + 3
        cs = newton_coeffs(Dk, a, deg)
        nonneg = all(c >= 0 for c in cs)
        integ = all(c.denominator == 1 for c in cs)
        # n0=k+3 is the validity-minimal shift (P_{k+1} needs n>=k+3); confirm
        # it is also the smallest VALID offset with all-nonneg Newton coeffs.
        min_valid = None
        for aa in range(k + 3, 2 * k + 5):
            if all(c >= 0 for c in newton_coeffs(Dk, aa, deg)):
                min_valid = aa
                break
        minimal = (min_valid == k + 3)
        # exact head n=2..k+2 and boundary strip and trivial region
        head_ok = True
        for n in range(2, k + 3):
            dv = b_form(n, k) ** 2 - b_form(n, k - 1) * b_form(n, k + 1)
            if dv < 0:
                head_ok = False
                head_fail.append((n, k, dv))
        sup = ceildiv(3 * k, 2) + 1
        strip_ok = True
        for n in range(sup, 2 * k + 4):
            dv = b_form(n, k) ** 2 - b_form(n, k - 1) * b_form(n, k + 1)
            if dv < 0:
                strip_ok = False
                strip_fail.append((n, k, dv))
        triv_ok = all(b_form(n, k) == 0 and b_form(n, k + 1) == 0
                      for n in range(2, sup))
        newton[str(k)] = {
            "deg": deg, "shift_n0": a, "all_nonneg": nonneg, "all_integer": integ,
            "min_valid_nonneg_shift": min_valid, "shift_is_validity_minimal": minimal,
            "head_ok": head_ok, "strip_ok": strip_ok,
            "trivial_ok": triv_ok,
            "proven_all_n": bool(nonneg and head_ok and triv_ok),
            "c": [str(c) for c in cs] if k <= 6 else None,
        }
    check(not head_fail, "exact head Delta>=0 for n=2..k+2 (k<=%d)" % K_NEWTON)
    check(not strip_fail, "boundary strip Delta>=0 (k<=%d)" % K_NEWTON)
    nn_count = sum(newton[str(k)]["all_nonneg"] for k in range(1, K_NEWTON + 1))
    int_count = sum(newton[str(k)]["all_integer"] for k in range(1, K_NEWTON + 1))
    proven_count = sum(newton[str(k)]["proven_all_n"] for k in range(1, K_NEWTON + 1))
    min_count = sum(newton[str(k)]["shift_is_validity_minimal"] for k in range(1, K_NEWTON + 1))
    check(nn_count == K_NEWTON, "Newton nonneg at shift k+3 for all k<=%d" % K_NEWTON)
    check(int_count == K_NEWTON, "Newton coefficients all integers (k<=%d)" % K_NEWTON)
    say("2 done: nonneg=%d/%d integer=%d/%d minimal=%d/%d proven_all_n=%d/%d" %
        (nn_count, K_NEWTON, int_count, K_NEWTON, min_count, K_NEWTON,
         proven_count, K_NEWTON))

    say("2b. Vandermonde linearization identity (k<=%d)" % K_LIN)
    lin_ok = True
    for k in range(1, K_LIN + 1):
        a = k + 3
        Ak = newton_coeffs(bp[k], a, k)
        Ak1 = newton_coeffs(bp[k - 1], a, k - 1)
        Akp1 = newton_coeffs(bp[k + 1], a, k + 1)
        sq = linmul(Ak, Ak)
        cr = linmul(Ak1, Akp1)
        L = max(len(sq), len(cr))
        cs = [fget(sq, i) - fget(cr, i) for i in range(L)]
        Dk = ftrim(psub_f(pmul_f(bp[k], bp[k]), pmul_f(bp[k - 1], bp[k + 1])))
        direct = newton_coeffs(Dk, a, len(Dk) - 1)
        if cs[:len(direct)] != direct:
            lin_ok = False
    check(lin_ok, "Chu-Vandermonde linearization == finite-diff Newton (k<=%d)" % K_LIN)

    say("2c. A_{k,m} pointwise LC candidate lemma (k<=%d)" % K_ALC)
    alc_ok = True
    alc_first = None
    for k in range(2, K_ALC + 1):
        Ak = newton_coeffs(bp[k], k + 2, k)
        Ak1 = newton_coeffs(bp[k - 1], k + 1, k - 1)
        Akp1 = newton_coeffs(bp[k + 1], k + 3, k + 1)
        # align at common offset k+3 for a fair pointwise test
        Ak_s = newton_coeffs(bp[k], k + 3, k)
        Ak1_s = newton_coeffs(bp[k - 1], k + 3, k - 1)
        Akp1_s = newton_coeffs(bp[k + 1], k + 3, k + 1)
        L = max(len(Ak_s), len(Ak1_s), len(Akp1_s))
        for m in range(L):
            if fget(Ak_s, m) ** 2 < fget(Ak1_s, m) * fget(Akp1_s, m):
                alc_ok = False
                if alc_first is None:
                    alc_first = (k, m)
    say("2c done: A pointwise LC (common offset k+3)=%s first_fail=%s" % (alc_ok, alc_first))

    # ================= verdict =================
    results = {
        "checks": CHECKS,
        "config": {"N_FORM": N_FORM, "N_DP": N_DP, "N_GF": N_GF, "K_GF": K_GF,
                   "M_STURM": M_STURM, "N_TP2": N_TP2, "N_TP3": N_TP3,
                   "N_TP4": N_TP4, "N_TP5": N_TP5, "K_PROD": K_PROD,
                   "K_NEWTON": K_NEWTON, "K_LIN": K_LIN, "K_ALC": K_ALC},
        "B200_sha256": b200, "B200_matches_cert": b200 == CERT_B200,
        "prong1": {
            "column_GF": "B_k=x^k Phi_{k+2}/(1-x)^{k+1}; E_k=x^{k+1}Phi_k/(1-x)^{k+1}; D=B-E",
            "columns_PF_infty": pf_ok, "sturm_m_cap": M_STURM,
            "column_LC_in_n": col_lc, "array_minors": minors,
            "production_matrix": prod,
            "TP2_implies_rowLC": False, "independence_witness": independence,
            "fixed_template_cone": template,
        },
        "prong2": {
            "polynomial_regime": "b_{n,k}=P_k(n) for n>=k+2; Delta_k valid n>=k+3",
            "minimal_shift_n0": "k+3", "newton": newton,
            "newton_nonneg_count": nn_count, "newton_integer_count": int_count,
            "newton_minimal_count": min_count,
            "fixed_k_all_n_proven_count": proven_count,
            "fixed_k_all_n_proven_k_le": K_NEWTON if proven_count == K_NEWTON else None,
            "vandermonde_linearization_ok": lin_ok,
            "A_pointwise_LC": alc_ok, "A_pointwise_LC_first_fail": alc_first,
            "support_closure_failure_explanation":
                "k=1 (c0=-11 at offset 2) and k=3 (c0=-6 at offset 5) are "
                "polynomial-extrapolation artifacts below n=k+3; true support "
                "start ceil(3k/2)+1; head+trivial checks cover those n exactly.",
        },
        "remaining_bottleneck":
            "Uniform-in-k nonnegativity of the Newton coefficients c_{k,m} of "
            "Delta_k at shift n0=k+3 (verified integer>=0 for k<=60). No "
            "manifestly-nonneg closed form / general Vandermonde-dominance proof "
            "found for arbitrary k; this single lemma closes Conjecture 4.6.",
        "all_n_all_k_proof_found": False,
        "verdict": "PASS" if CHECKS["failed"] == 0 else "FAIL",
    }
    with open(OUT, "w") as f:
        json.dump(results, f, indent=1, sort_keys=True)
        f.write("\n")
    sha = hashlib.sha256(open(OUT, "rb").read()).hexdigest()
    say("CERT written: checks=%d failed=%d verdict=%s sha256=%s" %
        (CHECKS["passed"], CHECKS["failed"], results["verdict"], sha))
    say("SUMMARY: PF_infty=%s | TP2 b/e/d=%s/%s/%s TP5=%s | prodJ_nonneg=%s | "
        "Newton nonneg=%d/%d proven_all_n=%d/%d | bottleneck=uniform c_{k,m}>=0" %
        (pf_ok, minors["b_TP2"]["all_nonneg"], minors["e_TP2"]["all_nonneg"],
         minors["d_TP2"]["all_nonneg"], minors["b_TP5"]["all_nonneg"],
         not jneg, nn_count, K_NEWTON, proven_count, K_NEWTON))


if __name__ == "__main__":
    main()
