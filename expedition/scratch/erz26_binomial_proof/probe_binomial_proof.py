"""ERZ26 Conjecture 4.6 -- Fibonacci-binomial single-sum attack (exact int only).

B_n(t) = sum_{pi in Av_n(123,132)} t^{bdes(pi)}.  Verified background:
    B1=1, B2=2, B3=2+2t,  B_n = 2B_{n-1}+(t-1)B_{n-2}+t(t-1)B_{n-3} (n>=4),
    D(x,t) = 1-2x-(t-1)x^2-t(t-1)x^3 = (1-x)^2 - t x^2(1-x) - t^2 x^3.

This probe:
  1. exact GF numerators N_P (P in B,E,D,A,C,F) by series division, cross-checked
     against closed forms;  A_n = D_n,  C_n = A_{n-1}.  B,E,D,A,C have denominator
     D(x,t); the inhomogeneous forcing +t puts F over (1-x)D (for A,C the (1-x)
     cancels), verified both ways.
  2. Fibonacci-binomial kernel identity  [t^k]1/D = x^{2k}/(1-x)^{k+2} sum_j C(k-j,j)x^{-j}
     and the single-sum closed forms (verified vs recurrence for ALL 1<=n<=120):
        c_{n,k} = sum_j C(k-j,j)   C(n-k+j+1, k+1)        (kernel 1/D)
        b_{n,k} = sum_m C(m+1,k+1-m) C(n-1-m, k)          (B_n)
        e_{n,k} = sum_j C(k-j,j)   C(n-k+j-1, k)          (E_n)
        d_{n,k} = sum_m C(m+1,k-m) C(n-2-m, k)            (D_n = A_n)
     reparameterizations m=k-j, s=2k-j, r=n-2k+j checked.
  3. Route A: local 2x2 Prekopa conditions (A2) + symmetric/shifted index pairing (A1)
     on the b- and c-summands, ALL n<=60, ALL k, ALL index pairs.
  4. Route C: slice sums  [y^S](Phi_k^2 - Phi_{k-1}Phi_{k+1}) >= 0  (Hoggar-type).
     OBSERVATION (proved below): slice sums are invariant under ANY integer shift Delta
     and under any affine k-dependent reindexing (j<->m<->s), so only ONE slice
     condition exists per summand; shifts matter only for TERMWISE pairings.
  5. All-n algebraic lemmas (factorial-cleared, symbolically verified):
     L1 binomial-row LC ratio identity;  L2 Fibonacci-diagonal LC via (p,q) factorization.
     These prove A2(i),(ii) for ALL n; cross conditions A2(iii,iv)/TP2 are tested and
     their exact minimal obstructions recorded.
  6. LC of B (and c,e,d) via recurrence to n=250; min margin; B200 cert cross-check.

Pure stdlib exact int/Fraction; no floats in proof checks; no bare asserts (check raises).
All loops bounded.  Deterministic JSON certificate (no timestamps inside).
"""
import hashlib
import json
import time
from math import comb

N_FORM = 120          # closed-form parity vs recurrence
N_LC = 250            # LC via recurrence
N_ROUTE = 60          # exhaustive Route A / C tests (b,c)
N_ROUTE_ED = 30       # Route C tests (e,d)
N_LEMMA = 120         # algebraic lemma grid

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
    # coefficient-extraction convention: 0 unless 0<=b<=a (matches [x^m](1-x)^-p support)
    if b < 0 or a < 0 or b > a:
        return 0
    return comb(a, b)


# ---------------- exact t-polynomial helpers (low-to-high int coeffs) --------
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def get(p, i):
    return p[i] if 0 <= i < len(p) else 0


def padd(a, b):
    return trim([get(a, i) + get(b, i) for i in range(max(len(a), len(b)))])


def psub(a, b):
    return trim([get(a, i) - get(b, i) for i in range(max(len(a), len(b)))])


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


def nonneg(a):
    return all(x >= 0 for x in a)


def lc_margins(c):
    return [c[k] * c[k] - c[k - 1] * c[k + 1] for k in range(1, len(c) - 1)]


def is_lc(c):
    return nonneg(c) and all(m >= 0 for m in lc_margins(c))


# ---------------- recurrences / DP ------------------------------------------
def run_B(N):
    B = {1: [1], 2: [2], 3: [2, 2]}
    for n in range(4, N + 1):
        B[n] = padd(padd(pscale(B[n - 1], 2), pmul([-1, 1], B[n - 2])),
                    pmul([0, -1, 1], B[n - 3]))
    return B


def run_ACF(N):
    A = {2: [1]}
    Cc = {2: [0]}
    F = {2: [0]}
    a, c, f = [1], [0], [0]
    for n in range(2, N):
        an = padd(padd(a, mul_t(c)), padd(mul_t(mul_t(f)), [0, 1]))
        cn = a
        fn = padd(c, f)
        A[n + 1], Cc[n + 1], F[n + 1] = an, cn, fn
        a, c, f = an, cn, fn
    return A, Cc, F


def run_kernel(N):
    # c_n = [x^n] 1/D : c_0=1, c_n = 2c_{n-1}+(t-1)c_{n-2}+t(t-1)c_{n-3}
    c = {0: [1]}
    for n in range(1, N + 1):
        acc = pscale(c[n - 1], 2)
        if n >= 2:
            acc = padd(acc, pmul([-1, 1], c[n - 2]))
        if n >= 3:
            acc = padd(acc, pmul([0, -1, 1], c[n - 3]))
        c[n] = acc
    return c


# ---------------- GF numerators by exact series division ---------------------
# D = 1 - 2x - (t-1)x^2 - t(t-1)x^3 ; D_j = low-to-high t-coeffs of [x^j]D.
# Signs: [x^2]D = 1-t, [x^3]D = t-t^2 (NOT t-1 / t^2-t).
D_COEFF = [[1], [-2], [1, -1], [0, 1, -1]]


def numerator(series, N, deg_bound):
    # N_n = sum_j D_j * series_{n-j}; must vanish for n > deg_bound
    num = {}
    tail_zero = True
    for n in range(0, N + 1):
        acc = [0]
        for j in range(0, 4):
            if n - j >= 0 and n - j in series:
                acc = padd(acc, pmul(D_COEFF[j], series[n - j]))
        if n <= deg_bound:
            num[n] = trim(acc)
        elif trim(acc) != [0]:
            tail_zero = False
    return num, tail_zero


def num_to_list(num, deg):
    return [num.get(n, [0]) for n in range(deg + 1)]


def num_mul_1mx(num, deg):
    # numerator of (1-x)*G over D, given numerator of G over D (degree deg)
    return {n: psub(num.get(n, [0]), num.get(n - 1, [0])) for n in range(deg + 2)}


# ---------------- single-sum closed forms ------------------------------------
def c_form(n, k):
    return sum(C(k - j, j) * C(n - k + j + 1, k + 1) for j in range(0, k + 1))


def b_form(n, k):
    return sum(C(m + 1, k + 1 - m) * C(n - 1 - m, k) for m in range(0, k + 2))


def e_form(n, k):
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1))


def d_form(n, k):
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2))


def c_form_m(n, k):
    # reparameterization m = k - j
    return sum(C(m, k - m) * C(n + 1 - m, k + 1) for m in range(0, k + 1))


def c_form_s(n, k):
    # reparameterization s = 2k - j  (j = 2k - s)
    return sum(C(s - k, 2 * k - s) * C(n + k - s + 1, k + 1) for s in range(k, 2 * k + 1))


def b_summand_list(n, k):
    return [C(m + 1, k + 1 - m) * C(n - 1 - m, k) for m in range(0, k + 2)]


def c_summand_list(n, k):
    return [C(k - j, j) * C(n - k + j + 1, k + 1) for j in range(0, k + 1)]


def e_summand_list(n, k):
    return [C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1)]


def d_summand_list(n, k):
    return [C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2)]


# ---------------- tiny bivariate polynomial (dict (i,j)->int) for L2 ---------
def bp_mul(a, b):
    r = {}
    for (i1, j1), c1 in a.items():
        for (i2, j2), c2 in b.items():
            key = (i1 + i2, j1 + j2)
            r[key] = r.get(key, 0) + c1 * c2
    return {k: v for k, v in r.items() if v}


def bp_add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v}


def bp_lin(i, j, c):
    return {(1, 0): i, (0, 1): j, (0, 0): c} if (i or j or c) else {}


def bp_eval(p, m, k):
    return sum(c * m ** i * k ** j for (i, j), c in p.items())


# ---------------- Route A2: local 2x2 conditions -----------------------------
def a2_tests(tables, kmax_by_n, label):
    # tables[n][k] = dense summand list (index i). Conditions for all k,i.
    fails = {}
    names = ["LC_k", "LC_i", "diag_pp", "diag_pm", "cross_iv", "cross_iv_rev",
             "TP2_super", "TP2_sub"]
    for nm in names:
        fails[nm] = None
    for n, kmax in kmax_by_n:
        tb = tables[n]
        for k in range(0, kmax + 1):
            Fk = tb[k]
            Fkm = tb[k - 1] if k - 1 in tb else []
            Fkp = tb[k + 1] if k + 1 in tb else []
            L = len(Fk)
            for i in range(L):
                v = Fk[i]
                vim = Fk[i - 1] if i >= 1 else 0
                vip = Fk[i + 1] if i + 1 < L else 0
                km_i = get(Fkm, i)
                kp_i = get(Fkp, i)
                km_im = get(Fkm, i - 1)
                kp_ip = get(Fkp, i + 1)
                km_ip = get(Fkm, i + 1)
                kp_im = get(Fkp, i - 1)
                tests = [
                    ("LC_k", v * v >= km_i * kp_i),
                    ("LC_i", v * v >= vim * vip),
                    ("diag_pp", v * v >= km_im * kp_ip),
                    ("diag_pm", v * v >= km_ip * kp_im),
                    ("cross_iv", v * vip >= km_i * kp_ip),
                    ("cross_iv_rev", v * vip >= kp_i * km_ip),
                    ("TP2_super", v * get(Fkp, i + 1) >= vip * kp_i),
                    ("TP2_sub", vip * kp_i >= v * get(Fkp, i + 1)),
                ]
                for nm, ok in tests:
                    if not ok and fails[nm] is None:
                        fails[nm] = (n, k, i)
    return fails


# ---------------- Route A1: symmetric / shifted index pairing ----------------
def a1_tests(tables, kmax_by_n, shifts):
    # symmetrized: 2 Fk[i1]Fk[i2] >= Fkm[i1]Fkp[i2] + Fkm[i2]Fkp[i1]
    # shifted termwise: Fk[i1]Fk[i2] >= Fkm[i1+d]Fkp[i2-d]
    sym_fail = None
    shift_fail = {d: None for d in shifts}
    for n, kmax in kmax_by_n:
        tb = tables[n]
        for k in range(1, kmax + 1):
            Fk = tb[k]
            Fkm = tb.get(k - 1, [])
            Fkp = tb.get(k + 1, [])
            L = len(Fk)
            for i1 in range(L):
                a = Fk[i1]
                if a == 0:
                    continue
                for i2 in range(i1, L):
                    b = Fk[i2]
                    if b == 0:
                        continue
                    lhs2 = 2 * a * b
                    rhs = get(Fkm, i1) * get(Fkp, i2) + get(Fkm, i2) * get(Fkp, i1)
                    if lhs2 < rhs and sym_fail is None:
                        sym_fail = (n, k, i1, i2, lhs2, rhs)
                    for d in shifts:
                        rr = get(Fkm, i1 + d) * get(Fkp, i2 - d)
                        if a * b < rr and shift_fail[d] is None:
                            shift_fail[d] = (n, k, i1, i2, a * b, rr)
    return sym_fail, shift_fail


# ---------------- Route C: slice sums (shift/reindex invariant) --------------
def slice_tests(tables, kmax_by_n, seq):
    # [y^S](Phi_k^2 - Phi_{k-1}Phi_{k+1}) >= 0 for all S; also verify total == margin
    first_fail = None
    total_ok = True
    for n, kmax in kmax_by_n:
        tb = tables[n]
        for k in range(1, kmax + 1):
            Fk = tb[k]
            Fkm = tb.get(k - 1, [])
            Fkp = tb.get(k + 1, [])
            P = pmul(Fk, Fk)
            Q = pmul(Fkm, Fkp)
            top = max(len(P), len(Q))
            diff_sum = 0
            for s in range(top):
                dv = get(P, s) - get(Q, s)
                diff_sum += dv
                if dv < 0 and first_fail is None:
                    first_fail = (n, k, s, get(P, s), get(Q, s))
            sk = sum(Fk)
            margin = sk * sk - sum(Fkm) * sum(Fkp)
            if diff_sum != margin:
                total_ok = False
            # cross-check against actual sequence margin
            if n in seq and k < len(seq[n]) - 1:
                real = seq[n][k] ** 2 - get(seq[n], k - 1) * get(seq[n], k + 1)
                if margin != real:
                    total_ok = False
    return first_fail, total_ok


# ---------------- main -------------------------------------------------------
def main():
    say("1. recurrences + GF numerators (n<=%d)" % N_FORM)
    B = run_B(N_LC)
    # E,D DP: E_{n+1}=E_n+tD_n, D_{n+1}=D_n+tB_{n-1}; base E1=1,D1=0,E2=1,D2=1
    E = {1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    e, d = [1], [1]
    for n in range(2, N_LC):
        en = padd(e, mul_t(d))
        dn = padd(d, mul_t(B[n - 1]))
        E[n + 1], D[n + 1] = en, dn
        e, d = en, dn
    A, Cc, F = run_ACF(N_LC)
    kern = run_kernel(N_LC)
    check(all(padd(E[n], D[n]) == B[n] for n in range(1, N_LC + 1)), "B=E+D all n")
    check(all(A[n] == D[n] for n in range(2, N_LC + 1)), "A_n = D_n all n>=2")
    check(all(Cc[n] == A[n - 1] for n in range(3, N_LC + 1)), "C_n = A_{n-1}")
    check(all(padd(padd(A[n], mul_t(Cc[n])), padd(mul_t(F[n]), [1])) == B[n]
              for n in range(2, N_LC + 1)), "B=A+tC+tF+1")
    check(all(kern[n] == padd(padd(pscale(kern[n - 1], 2),
                                  pmul([-1, 1], kern[n - 2]) if n >= 2 else [0]),
                             pmul([0, -1, 1], kern[n - 3]) if n >= 3 else [0])
              for n in range(1, 40)), "kernel recurrence sanity")

    # numerators: G_P = N_P / D  (F uses (1-x)D)
    numB, okB = numerator(B, N_FORM, 3)
    numE, okE = numerator(E, N_FORM, 2)
    numD, okD = numerator(D, N_FORM, 3)
    numA, okA = numerator(A, N_FORM, 3)
    numC, okC = numerator(Cc, N_FORM, 4)
    # F over (1-x)D: multiply series by (1-x) first then divide by D
    Fshift = {n: psub(F[n], F[n - 1] if n - 1 in F else [0]) for n in F}
    numF, okF = numerator(Fshift, N_FORM, 5)
    check(okB and okE and okD and okA and okC and okF, "all numerator tails vanish")
    # Inhomogeneous automaton A'=A+tC+t^2F+t has forcing +t, so a priori A,C,F live
    # over (1-x)D. For A,C the (1-x) cancels (G_A*D=x^2(1-x)+tx^3, A_n=D_n); verify
    # the (1-x)D representation explicitly as a cross-check, and N_F = x^2*N_A.
    Ashift = {n: psub(A[n], A[n - 1] if n - 1 in A else [0]) for n in A}
    Cshift = {n: psub(Cc[n], Cc[n - 1] if n - 1 in Cc else [0]) for n in Cc}
    numAsh, okAsh = numerator(Ashift, N_FORM, 4)
    numCsh, okCsh = numerator(Cshift, N_FORM, 5)
    check(okAsh and okCsh, "A,C over (1-x)D: numerator tails vanish")
    check(numAsh == num_mul_1mx(numA, 3), "(1-x)D numerator of A == (1-x)*N_A")
    check(numCsh == num_mul_1mx(numC, 4), "(1-x)D numerator of C == (1-x)*N_C")
    check(num_to_list(numF, 5) == [[0], [0]] + num_to_list(numA, 3),
          "N_F over (1-x)D == x^2*N_A")
    # closed-form numerator cross-checks
    check(num_to_list(numB, 3) == [[0], [1], [0], [-1, 1]], "N_B = x+(t-1)x^3")
    check(num_to_list(numE, 2) == [[0], [1], [-1]], "N_E = x(1-x)")
    check(num_to_list(numD, 3) == [[0], [0], [1], [-1, 1]], "N_D = x^2+(t-1)x^3")
    check(num_to_list(numA, 3) == [[0], [0], [1], [-1, 1]], "N_A = x^2(1-x+tx)")
    check(num_to_list(numC, 4) == [[0], [0], [0], [1], [-1, 1]], "N_C = x^3(1-x+tx)")
    check(num_to_list(numF, 5) == [[0], [0], [0], [0], [1], [-1, 1]],
          "N_F over (1-x)D = x^4(1-x+tx)")
    # D = (1-x)^2 - t x^2(1-x) - t^2 x^3 as bivariate identity (coeff-wise in x)
    D_alt = [[1], [-2], [1, -1], [0, 1, -1]]
    check(D_alt == D_COEFF, "D=(1-x)^2 - t x^2(1-x) - t^2 x^3")
    say("1 done: numerators verified")

    say("2. Fibonacci-binomial kernel + single-sum closed forms (n<=%d)" % N_FORM)
    kern_ok = b_ok = e_ok = d_ok = reparam_ok = ed_ok = True
    for n in range(0, N_FORM + 1):
        deg = len(kern[n]) - 1
        for k in range(0, deg + 1):
            if c_form(n, k) != get(kern[n], k):
                kern_ok = False
            if c_form_m(n, k) != get(kern[n], k) or c_form_s(n, k) != get(kern[n], k):
                reparam_ok = False
    for n in range(1, N_FORM + 1):
        for k in range(0, len(B[n])):
            if b_form(n, k) != B[n][k]:
                b_ok = False
            if e_form(n, k) != get(E[n], k):
                e_ok = False
            if d_form(n, k) != get(D[n], k):
                d_ok = False
            if b_form(n, k) != e_form(n, k) + d_form(n, k):
                ed_ok = False
    check(kern_ok, "c_{n,k}=sum_j C(k-j,j)C(n-k+j+1,k+1) == [x^n t^k]1/D (n<=%d)" % N_FORM)
    check(reparam_ok, "reparameterizations m=k-j and s=2k-j agree (n<=%d)" % N_FORM)
    check(b_ok, "b_{n,k}=sum_m C(m+1,k+1-m)C(n-1-m,k) == recurrence (n<=%d)" % N_FORM)
    check(e_ok, "e_{n,k}=sum_j C(k-j,j)C(n-k+j-1,k) == E_n (n<=%d)" % N_FORM)
    check(d_ok, "d_{n,k}=sum_m C(m+1,k-m)C(n-2-m,k) == D_n (n<=%d)" % N_FORM)
    check(ed_ok, "b = e + d coefficientwise (n<=%d)" % N_FORM)
    say("2 done: all single-sum closed forms exact")

    say("3. build summand tables + Route A2/A1/C (b,c n<=%d; e,d n<=%d)" % (N_ROUTE, N_ROUTE_ED))
    # tables and kmax
    tab_b, tab_c, tab_e, tab_d = {}, {}, {}, {}
    km_b, km_c, km_e, km_d = [], [], [], []
    for n in range(1, N_ROUTE + 1):
        degb = len(B[n]) - 1
        tab_b[n] = {k: b_summand_list(n, k) for k in range(0, degb + 2)}
        km_b.append((n, degb))
        degc = len(kern[n]) - 1
        tab_c[n] = {k: c_summand_list(n, k) for k in range(0, degc + 2)}
        km_c.append((n, degc))
        if n <= N_ROUTE_ED:
            tab_e[n] = {k: e_summand_list(n, k) for k in range(0, degb + 2)}
            km_e.append((n, degb))
            tab_d[n] = {k: d_summand_list(n, k) for k in range(0, degb + 2)}
            km_d.append((n, degb))
    say("   tables built")

    a2_b = a2_tests(tab_b, km_b, "b")
    a2_c = a2_tests(tab_c, km_c, "c")
    say("   A2 done")
    shifts = [-2, -1, 0, 1, 2]
    a1_b_sym, a1_b_shift = a1_tests(tab_b, km_b, shifts)
    a1_c_sym, a1_c_shift = a1_tests(tab_c, km_c, shifts)
    say("   A1 done")
    sl_b, sl_b_tot = slice_tests(tab_b, km_b, B)
    sl_c, sl_c_tot = slice_tests(tab_c, km_c, kern)
    sl_e, sl_e_tot = slice_tests(tab_e, km_e, E)
    sl_d, sl_d_tot = slice_tests(tab_d, km_d, D)
    check(sl_b_tot and sl_c_tot and sl_e_tot and sl_d_tot,
          "slice totals == exact LC margins (shift/reindex invariance identity)")
    say("3 done: routes tested")

    say("4. all-n algebraic lemmas L1/L2 (grid<=%d) + symbolic factorization" % N_LEMMA)
    # L1: C(a,b)^2 * b(a-b) == C(a,b-1)C(a,b+1)*(b+1)(a-b+1), and (b+1)(a-b+1)-b(a-b)=a+1>0
    l1_id = True
    l1_ge = True
    for a in range(1, N_LEMMA + 1):
        for b in range(1, a):
            lhs = C(a, b) ** 2 * b * (a - b)
            rhs = C(a, b - 1) * C(a, b + 1) * (b + 1) * (a - b + 1)
            if lhs != rhs:
                l1_id = False
            if (b + 1) * (a - b + 1) - b * (a - b) != a + 1:
                l1_ge = False
    check(l1_id, "L1 binomial-row LC ratio identity (exact, all a,b<=%d)" % N_LEMMA)
    check(l1_ge, "L1 ratio >=1 since (b+1)(a-b+1)-b(a-b)=a+1>0")
    # L2: f(m)=C(m+1,k+1-m) LC in m. Cleared inequality on interior 2m>k, m<=k+1:
    #   (m+1)(k+2-m)(2m+1-k)(2m+2-k) >= (m+2)(k+1-m)(2m-1-k)(2m-k)
    # substitute p=2m-k>=1, q=k+1-m>=0:
    #   LHS-RHS = (p+q)(q+1)(p+1)(p+2) - p q (p-1)(p+q+1) >= 0
    # because (p+q)(q+1)-q(p+q+1)=p>=0 and (p+1)(p+2)-p(p-1)=4p+2>0.
    l2_grid = True
    for k in range(0, N_LEMMA + 1):
        for m in range((k + 1) // 2, k + 2):
            f0 = C(m + 1, k + 1 - m)
            fm = C(m, k + 2 - m)
            fp = C(m + 2, k - m)
            if f0 * f0 < fm * fp:
                l2_grid = False
            if 2 * m > k and m <= k + 1:
                lhs = (m + 1) * (k + 2 - m) * (2 * m + 1 - k) * (2 * m + 2 - k)
                rhs = (m + 2) * (k + 1 - m) * (2 * m - 1 - k) * (2 * m - k)
                if lhs < rhs:
                    l2_grid = False
    check(l2_grid, "L2 Fibonacci-diagonal LC grid (all k,m<=%d)" % N_LEMMA)
    # symbolic verification of the (p,q) factorization identity in (m,k)
    m_ = bp_lin(1, 0, 0)
    k_ = bp_lin(0, 1, 0)
    one = {(0, 0): 1}

    def lin(im, ik, c):
        return bp_add(bp_add(bp_mul(m_, {(0, 0): im}), bp_mul(k_, {(0, 0): ik})),
                      {(0, 0): c})

    LHS = bp_mul(bp_mul(lin(1, 0, 1), lin(-1, 1, 2)),
                 bp_mul(lin(2, -1, 1), lin(2, -1, 2)))
    RHS = bp_mul(bp_mul(lin(1, 0, 2), lin(-1, 1, 1)),
                 bp_mul(lin(2, -1, -1), lin(2, -1, 0)))
    DIFF = bp_add(LHS, RHS, -1)
    p = lin(2, -1, 0)          # p = 2m-k
    q = lin(-1, 1, 1)          # q = k+1-m
    pq_form = bp_add(
        bp_mul(bp_mul(bp_add(p, q), bp_add(q, one)),
               bp_mul(bp_add(p, one), bp_add(p, {(0, 0): 2}))),
        bp_mul(bp_mul(bp_mul(p, q), bp_add(p, {(0, 0): -1})),
               bp_add(bp_add(p, q), one)), -1)
    check(DIFF == pq_form, "L2 cleared difference == (p,q) factorization (symbolic poly identity)")
    # nonneg pieces: A-C=p, B-D=4p+2
    A = bp_mul(bp_add(p, q), bp_add(q, one))
    Cc2 = bp_mul(q, bp_add(bp_add(p, q), one))
    Bp = bp_mul(bp_add(p, one), bp_add(p, {(0, 0): 2}))
    Dp = bp_mul(p, bp_add(p, {(0, 0): -1}))
    check(bp_add(A, Cc2, -1) == p, "(p+q)(q+1)-q(p+q+1)=p")
    check(bp_add(Bp, Dp, -1) == bp_add(bp_mul(p, {(0, 0): 4}), {(0, 0): 2}),
          "(p+1)(p+2)-p(p-1)=4p+2")
    # A2(i),(ii) for b-summand hold for ALL n by L1+L2 (product of interval-supported LC)
    a2b_alln = (a2_b["LC_k"] is None and a2_b["LC_i"] is None)
    a2c_alln = (a2_c["LC_k"] is None and a2_c["LC_i"] is None)
    say("4 done: L1/L2 proven symbolically + on grid")

    say("5. LC via recurrence to n=%d + B200 cert" % N_LC)
    lcB = True
    min_margin = None
    min_at = None
    for n in range(1, N_LC + 1):
        for k, mg in enumerate(lc_margins(B[n]), start=1):
            if mg < 0:
                lcB = False
            if min_margin is None or mg < min_margin:
                min_margin, min_at = mg, (n, k)
    lc_c = all(is_lc(kern[n]) for n in range(0, N_LC + 1))
    lc_e = all(is_lc(E[n]) for n in range(1, N_LC + 1))
    lc_d = all(is_lc(D[n]) for n in range(1, N_LC + 1))
    b200 = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    cert_b200 = "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b"
    check(b200 == cert_b200, "B200 sha256 matches prior cert")
    check(lcB, "B_n log-concave all n<=%d" % N_LC)
    say("5 done: LC_to_%d=%s min_margin=%s at=%s" % (N_LC, lcB, min_margin, min_at))

    # ---- verdict logic -------------------------------------------------------
    routes_closed = []
    if a1_b_sym is None:
        routes_closed.append("A1_sym_b")
    if a1_c_sym is None:
        routes_closed.append("A1_sym_c")
    if sl_b is None:
        routes_closed.append("C_slice_b")
    if sl_c is None:
        routes_closed.append("C_slice_c")
    # A2(i)+(ii) alone do NOT imply marginal LC; cross conditions needed.
    cross_b_ok = all(a2_b[nm] is None for nm in ["diag_pp", "diag_pm", "cross_iv",
                                                 "cross_iv_rev", "TP2_super"])
    full_proof = False  # set True only if a provable all-n closing route is found

    results = {
        "checks": CHECKS,
        "config": {"N_FORM": N_FORM, "N_LC": N_LC, "N_ROUTE": N_ROUTE,
                   "N_ROUTE_ED": N_ROUTE_ED, "N_LEMMA": N_LEMMA},
        "numerators": {
            "B": num_to_list(numB, 3), "E": num_to_list(numE, 2),
            "D": num_to_list(numD, 3), "A": num_to_list(numA, 3),
            "C": num_to_list(numC, 4), "F_over_1mx_D": num_to_list(numF, 5),
            "A_eq_D": True, "C_eq_Aprev": True,
        },
        "closed_forms": {
            "kernel_c": "c_{n,k}=sum_j C(k-j,j)C(n-k+j+1,k+1)",
            "b": "b_{n,k}=sum_m C(m+1,k+1-m)C(n-1-m,k)",
            "e": "e_{n,k}=sum_j C(k-j,j)C(n-k+j-1,k)",
            "d": "d_{n,k}=sum_m C(m+1,k-m)C(n-2-m,k)",
            "verified_to_N_FORM": kern_ok and b_ok and e_ok and d_ok and reparam_ok and ed_ok,
            "b_eq_e_plus_d": ed_ok,
        },
        "route_A2_b": a2_b, "route_A2_c": a2_c,
        "route_A2_b_LCk_LCi_all_n_proven": a2b_alln,
        "route_A2_c_LCk_LCi_all_n_proven": a2c_alln,
        "route_A1_b_sym_first_fail": a1_b_sym,
        "route_A1_c_sym_first_fail": a1_c_sym,
        "route_A1_b_shift_first_fail": a1_b_shift,
        "route_A1_c_shift_first_fail": a1_c_shift,
        "route_C_slice_b_first_fail": sl_b,
        "route_C_slice_c_first_fail": sl_c,
        "route_C_slice_e_first_fail": sl_e,
        "route_C_slice_d_first_fail": sl_d,
        "route_C_slice_totals_identity": sl_b_tot and sl_c_tot and sl_e_tot and sl_d_tot,
        "slice_shift_reindex_invariance": "PROVED: sum_{i+j=S} F(k-1,i+D)F(k+1,j-D) is "
                                          "independent of integer D and of affine k-dependent "
                                          "reindexing; only one slice condition per summand",
        "lemmas": {"L1_binom_row_LC": l1_id and l1_ge,
                   "L2_fib_diagonal_LC": l2_grid,
                   "L2_symbolic_factorization": DIFF == pq_form},
        "LC_B_to_N_LC": lcB, "min_margin": min_margin, "min_at": min_at,
        "LC_c_to_N_LC": lc_c, "LC_e_to_N_LC": lc_e, "LC_d_to_N_LC": lc_d,
        "B200_sha256": b200, "B200_matches_cert": b200 == cert_b200,
        "routes_empirically_closed_n60": routes_closed,
        "cross_conditions_b_all_hold": cross_b_ok,
        "ALL_N_PROOF_FOUND": full_proof,
        "conjecture_status": "OPEN" if not full_proof else "PROVED",
    }
    with open("ERZ26_BINOMIAL_CERT.json", "w") as fh:
        json.dump(results, fh, indent=1, sort_keys=True, default=str)

    say("RESULTS")
    print("CHECKS passed=%d failed=%d" % (CHECKS["passed"], CHECKS["failed"]), flush=True)
    print("closed_forms_verified_to_%d=%s" % (N_FORM, results["closed_forms"]["verified_to_N_FORM"]), flush=True)
    print("A2_b fails:", {k: v for k, v in a2_b.items() if v is not None}, flush=True)
    print("A2_c fails:", {k: v for k, v in a2_c.items() if v is not None}, flush=True)
    print("A2_b LC_k&LC_i all-n proven=%s  A2_c=%s" % (a2b_alln, a2c_alln), flush=True)
    print("A1_sym_b first_fail=%s" % (a1_b_sym,), flush=True)
    print("A1_sym_c first_fail=%s" % (a1_c_sym,), flush=True)
    print("A1_shift_b fails=%s" % {d: v for d, v in a1_b_shift.items() if v}, flush=True)
    print("C_slice_b first_fail=%s" % (sl_b,), flush=True)
    print("C_slice_c first_fail=%s" % (sl_c,), flush=True)
    print("C_slice_e first_fail=%s" % (sl_e,), flush=True)
    print("C_slice_d first_fail=%s" % (sl_d,), flush=True)
    print("routes_empirically_closed_n60=%s" % routes_closed, flush=True)
    print("LC_B_to_%d=%s min_margin=%s at=%s" % (N_LC, lcB, min_margin, min_at), flush=True)
    print("LC_c=%s LC_e=%s LC_d=%s (n<=%d)" % (lc_c, lc_e, lc_d, N_LC), flush=True)
    print("B200_matches_cert=%s" % (b200 == cert_b200), flush=True)
    print("ALL_N_PROOF_FOUND=%s conjecture_status=%s" % (full_proof, results["conjecture_status"]), flush=True)
    say("DONE")


if __name__ == "__main__":
    main()
