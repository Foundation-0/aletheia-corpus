"""ERZ26 Conjecture 4.6 -- second attack, building on the repaired ratio-chain.

Object: B_n(t)=sum_{pi in Av_n(123,132)} t^{bdes(pi)}.  Claim: B_n log-concave
for ALL n>=2, ALL k>=1 (coefficients b_{n,k}).  Exact closed forms (certified):
    b_{n,k}=sum_j C(k+2-j,j) C(n-k-2+j,k) = e_{n,k}+d_{n,k}
    e_{n,k}=sum_j C(k-j,j) C(n-k+j-1,k)
    d_{n,k}=sum_m C(m+1,k-m) C(n-2-m,k)
Positive 3-state system (n>=2): E_{n+1}=E_n+tD_n, D_{n+1}=D_n+tB_{n-1},
B_n=E_n+D_n; seeds B1=1,E1=1,D1=0,B2=2,E2=1,D2=1.

NEW mechanisms tested here (not in the prior cone-closure attack):
  C. Newton/binomial-basis sign test of Delta(n,k)=b_{n,k}^2-b_{n,k-1}b_{n,k+1}.
     For n>=2k+4, Delta is a degree-2k polynomial P_k(n).  Expand in the basis
     C(n-a,m) at the support start a=floor(3k/2)+1 (and at a=2k+4).  If ALL
     Newton coefficients are >=0 then P_k(n)>=0 for every n>=a; combined with a
     finite head check this proves LC at that fixed k for ALL n.
  B. Total positivity / 2x2 minors of the arrays (b_{n,k}),(e_{n,k}),(d_{n,k}).
     A planar LGV network would force ALL 2x2 minors >=0; a single negative
     minor is an exact obstruction witness.
  A. Ratio-chain propagation: C1(n)&C3(n)=>C1(n+1); C3(n)&(B_{n-1}<=_LR B_n)
     =>C3(n+1); C2 propagation requires the FALSE C4 (B_{n-1}<=_LR E_n).
     Plus extended fixed-k rational envelopes (all-n polynomial certificates).

Pure stdlib exact int/Fraction; ZERO floats; no bare asserts (check() raises).
All loops bounded.  Deterministic sort_keys JSON certificate.
"""
import hashlib
import json
import time
from fractions import Fraction
from math import comb

N_DP = 250          # DP / LC anchor
N_FORM = 120        # closed-form parity grid
N_MINOR = 100       # 2x2-minor scan (mechanism B)
K_NEWTON = 40       # Newton-basis sign test (mechanism C)
K_ENV = 14          # extended fixed-k envelopes (mechanism A)
N_PROP = 150        # ratio-chain propagation grid
N_TP3 = 40          # 3x3-minor spot check (mechanism B, bounds full TP)
N_TP4 = 15          # 4x4-minor spot check (mechanism B)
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


# ---------------- Fraction polynomial helpers --------------------------------
def ftrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def fget(p, i):
    return p[i] if 0 <= i < len(p) else Fraction(0)


def pmul_f(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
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
    acc = Fraction(0)
    for c in reversed(cf):
        acc = acc * x + c
    return acc


def pshift_f(cf, s):
    # coeffs of Q(m+s) in m (exact, s integer)
    res = [Fraction(0)] * len(cf)
    for i, c in enumerate(cf):
        binom = 1
        for j in range(i + 1):
            res[j] += c * binom * s ** (i - j)
            binom = binom * (i - j) // (j + 1)
    return res


# ---------------- DP + closed forms ------------------------------------------
def run_dp(nmax):
    B = {1: [1], 2: [2]}
    E = {1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    if nmax == 1:
        return B, E, D
    e, d = [1], [1]
    for n in range(2, nmax):
        en = padd(e, mul_t(d))
        dn = padd(d, mul_t(B[n - 1]))
        B[n + 1] = padd(en, dn)
        E[n + 1] = en
        D[n + 1] = dn
        e, d = en, dn
    return B, E, D


def b_form(n, k):
    return sum(C(k + 2 - j, j) * C(n - k - 2 + j, k) for j in range(0, k + 3))


def e_form(n, k):
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1))


def d_form(n, k):
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2))


def ratios(p):
    return [Fraction(p[k + 1], p[k]) for k in range(len(p) - 1)]


def fr(x):
    return "%d/%d" % (x.numerator, x.denominator)


# ---------------- mechanism C: b_{n,j} as a polynomial in n ------------------
def fall_poly(offset, j):
    # prod_{i=0}^{j-1} (n + offset - i) as Fraction monomial coeffs low-to-high
    p = [Fraction(1)]
    for i in range(j):
        p = pmul_f(p, [Fraction(offset - i), Fraction(1)])
    return p


def b_poly(j):
    # degree-j polynomial in n equal to b_{n,j} for n>=2j+4 (j-form)
    acc = [Fraction(0)]
    fact = 1
    for q in range(1, j + 1):
        fact *= q
    for r in range(0, (j + 2) // 2 + 1):
        coef = C(j + 2 - r, r)
        if coef == 0:
            continue
        # C(n-j-2+r, j) = fall(n - j - 2 + r, j)/j!
        fp = fall_poly(-j - 2 + r, j)
        term = [coef * c / fact for c in fp]
        acc = [fget(acc, i) + fget(term, i) for i in range(max(len(acc), len(term)))]
    return acc


def newton_coeffs(P, a, deg):
    # c_m = (Delta^m P)(a) = sum_{i=0}^m (-1)^{m-i} C(m,i) P(a+i)
    vals = [peval_f(P, a + i) for i in range(deg + 1)]
    cs = []
    for m in range(deg + 1):
        s = Fraction(0)
        for i in range(m + 1):
            s += ((-1) ** (m - i)) * C(m, i) * vals[i]
        cs.append(s)
    return cs


def main():
    say("0. DP + closed-form parity + scalar recurrence + J0 identity")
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
    # scalar order-3 recurrence B_{n+1}=2B_n+(t-1)B_{n-1}+(t^2-t)B_{n-2}
    rec_ok = True
    tm1 = [-1, 1]
    t2mt = [0, -1, 1]
    for n in range(3, N_FORM):
        lhs = B[n + 1]
        rhs = padd(padd(pmul(B[n], [2]), pmul(B[n - 1], tm1)), pmul(B[n - 2], t2mt))
        if lhs != rhs:
            rec_ok = False
    check(rec_ok, "scalar recurrence B_{n+1}=2B_n+(t-1)B_{n-1}+t(t-1)B_{n-2} (3<=n<%d)" % N_FORM)
    # J0 identity: L_B(k)=L_E(k)+L_D(k)+J0(E,D)_k+J0(D,E)_k, J0(u,v)_k=u_k v_k-u_{k+1}v_{k-1}
    def J0(u, v, k):
        return get(u, k) * get(v, k) - get(u, k + 1) * get(v, k - 1)
    id_ok = True
    for n in range(2, N_FORM + 1):
        bb, ee, dd = B[n], E[n], D[n]
        for k in range(1, len(bb) - 1):
            LB = bb[k] * bb[k] - bb[k - 1] * bb[k + 1]
            LE = get(ee, k) ** 2 - get(ee, k - 1) * get(ee, k + 1)
            LD = get(dd, k) ** 2 - get(dd, k - 1) * get(dd, k + 1)
            if LB != LE + LD + J0(ee, dd, k) + J0(dd, ee, k):
                id_ok = False
    check(id_ok, "J0 identity L_B=L_E+L_D+J0(E,D)+J0(D,E) (n<=%d)" % N_FORM)
    lc_ok = all(is_lc(B[n]) and is_lc(E[n]) and is_lc(D[n]) for n in range(1, N_DP + 1))
    check(lc_ok, "B,E,D log-concave all n<=%d" % N_DP)
    b200 = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    check(b200 == CERT_B200, "B200 sha256 matches prior cert")
    say("0 done")

    # ---------------- mechanism C: Newton-basis signs -------------------------
    say("C. Newton-basis sign test of Delta(n,k), k<=%d" % K_NEWTON)
    newton = {}
    bpoly_cache = {}
    for j in range(0, K_NEWTON + 2):
        bpoly_cache[j] = b_poly(j)
    # validate b_poly against exact b_form in the polynomial regime
    bp_ok = True
    for j in range(0, K_NEWTON + 2):
        for n in range(2 * j + 4, 2 * j + 4 + j + 4):
            if peval_f(bpoly_cache[j], n) != b_form(n, j):
                bp_ok = False
    check(bp_ok, "b_poly(j) == b_form(n,j) for n>=2j+4 (j<=%d)" % (K_NEWTON + 1))
    for k in range(1, K_NEWTON + 1):
        Pk = psub_f(pmul_f(bpoly_cache[k], bpoly_cache[k]),
                    pmul_f(bpoly_cache[k - 1], bpoly_cache[k + 1]))
        Pk = ftrim(Pk)
        deg = len(Pk) - 1
        # validate Pk == exact Delta in the polynomial regime
        pk_ok = True
        for n in range(2 * k + 4, 2 * k + 4 + deg + 4):
            exact = b_form(n, k) ** 2 - b_form(n, k - 1) * b_form(n, k + 1)
            if peval_f(Pk, n) != exact:
                pk_ok = False
        a_sup = (3 * k) // 2 + 1
        a_reg = 2 * k + 4
        # head band: exact Delta>=0 for a_sup<=n<2k+4 (finite, offset-independent)
        head_ok = True
        head_first = None
        for n in range(a_sup, 2 * k + 4):
            dv = b_form(n, k) ** 2 - b_form(n, k - 1) * b_form(n, k + 1)
            if dv < 0:
                head_ok = False
                if head_first is None:
                    head_first = {"n": n, "Delta": dv}
        # trivial region n<a_sup: b_{n,k}=b_{n,k+1}=0 so Delta=0 (checked below)
        triv_ok = all(b_form(n, k) == 0 and b_form(n, k + 1) == 0
                      for n in range(2, a_sup))
        res = {"deg": deg, "Pk_matches_exact": pk_ok,
               "head_ok": head_ok, "head_first_fail": head_first,
               "trivial_region_ok": triv_ok}
        for tag, a in (("support", a_sup), ("regime", a_reg)):
            cs = newton_coeffs(Pk, a, deg)
            neg = [(m, fr(c)) for m, c in enumerate(cs) if c < 0]
            res[tag] = {
                "offset": a,
                "all_nonneg": not neg,
                "first_neg": neg[0] if neg else None,
                "neg_count": len(neg),
                "closes_all_n": (not neg) and head_ok and triv_ok and pk_ok,
            }
        # genuine all-n certificate: regime Newton (n>=2k+4) + head + trivial
        res["proven_all_n_via_regime_newton"] = (
            res["regime"]["all_nonneg"] and head_ok and triv_ok and pk_ok)
        newton[str(k)] = res
    say("C done: support closes=%s regime-nonneg=%s regime-all-n-proven=%s (k<=%d)" %
        (sum(newton[str(k)]["support"]["closes_all_n"] for k in range(1, K_NEWTON + 1)),
         sum(newton[str(k)]["regime"]["all_nonneg"] for k in range(1, K_NEWTON + 1)),
         sum(newton[str(k)]["proven_all_n_via_regime_newton"] for k in range(1, K_NEWTON + 1)),
         K_NEWTON))

    # ---------------- mechanism B: 2x2 minors / TP2 ---------------------------
    say("B. 2x2 minors of (b),(e),(d) arrays, n<=%d" % N_MINOR)
    minors = {}
    for nm, lib in (("b", B), ("e", E), ("d", D)):
        first_neg = None
        count = 0
        for n2 in range(3, N_MINOR + 1):
            if first_neg is not None:
                break
            for n1 in range(2, n2):
                if first_neg is not None:
                    break
                r1, r2 = lib[n1], lib[n2]
                top = max(len(r1), len(r2))
                for k1 in range(top):
                    if first_neg is not None:
                        break
                    for k2 in range(k1 + 1, top):
                        a, b = get(r1, k1), get(r1, k2)
                        c, d = get(r2, k1), get(r2, k2)
                        if a == 0 and b == 0:
                            continue
                        count += 1
                        minor = a * d - b * c
                        if minor < 0:
                            first_neg = {"n1": n1, "n2": n2, "k1": k1, "k2": k2,
                                         "minor": minor, "a": a, "b": b, "c": c, "d": d}
                            break
        minors[nm] = {"TP2": first_neg is None, "first_neg": first_neg,
                      "minors_scanned": count}
    # adjacent-row TP2 minor (standard sign): rows n<n+1, cols k-1<k
    adj_first = None
    for n in range(2, N_MINOR):
        for k in range(1, max(len(B[n]), len(B[n + 1]))):
            val = get(B[n], k - 1) * get(B[n + 1], k) - get(B[n], k) * get(B[n + 1], k - 1)
            if val < 0 and adj_first is None:
                adj_first = {"n": n, "k": k, "val": val}
    minors["b_adjacent_row_TP2"] = {"all_nonneg": adj_first is None, "first_neg": adj_first}
    # TP3 spot check: 3x3 minors of (b_{n,k}), rows/cols ascending, n<=N_TP3
    tp3_first = None
    tp3_count = 0
    rows = list(range(2, N_TP3 + 1))
    for i1 in range(len(rows)):
        if tp3_first is not None:
            break
        for i2 in range(i1 + 1, len(rows)):
            if tp3_first is not None:
                break
            for i3 in range(i2 + 1, len(rows)):
                if tp3_first is not None:
                    break
                n1, n2, n3 = rows[i1], rows[i2], rows[i3]
                top = max(len(B[n1]), len(B[n2]), len(B[n3]))
                for k1 in range(top):
                    if tp3_first is not None:
                        break
                    for k2 in range(k1 + 1, top):
                        if tp3_first is not None:
                            break
                        for k3 in range(k2 + 1, top):
                            M = [[get(B[n1], k1), get(B[n1], k2), get(B[n1], k3)],
                                 [get(B[n2], k1), get(B[n2], k2), get(B[n2], k3)],
                                 [get(B[n3], k1), get(B[n3], k2), get(B[n3], k3)]]
                            det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                                   - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                                   + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
                            tp3_count += 1
                            if det < 0:
                                tp3_first = {"rows": [n1, n2, n3], "cols": [k1, k2, k3],
                                             "det": det}
                                break
    minors["b_TP3_spot"] = {"all_nonneg": tp3_first is None, "first_neg": tp3_first,
                            "minors_scanned": tp3_count, "n_cap": N_TP3}

    def det3(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

    def det4(M):
        s = 0
        for j in range(4):
            minor = [[M[r][c] for c in range(4) if c != j] for r in range(1, 4)]
            s += ((-1) ** j) * M[0][j] * det3(minor)
        return s

    tp4_first = None
    tp4_count = 0
    rows4 = list(range(2, N_TP4 + 1))
    for q1 in range(len(rows4)):
        if tp4_first is not None:
            break
        for q2 in range(q1 + 1, len(rows4)):
            if tp4_first is not None:
                break
            for q3 in range(q2 + 1, len(rows4)):
                if tp4_first is not None:
                    break
                for q4 in range(q3 + 1, len(rows4)):
                    if tp4_first is not None:
                        break
                    ns = [rows4[q1], rows4[q2], rows4[q3], rows4[q4]]
                    top = max(len(B[n]) for n in ns)
                    for k1 in range(top):
                        if tp4_first is not None:
                            break
                        for k2 in range(k1 + 1, top):
                            if tp4_first is not None:
                                break
                            for k3 in range(k2 + 1, top):
                                if tp4_first is not None:
                                    break
                                for k4 in range(k3 + 1, top):
                                    ks = [k1, k2, k3, k4]
                                    M = [[get(B[n], k) for k in ks] for n in ns]
                                    det = det4(M)
                                    tp4_count += 1
                                    if det < 0:
                                        tp4_first = {"rows": ns, "cols": ks, "det": det}
                                        break
    minors["b_TP4_spot"] = {"all_nonneg": tp4_first is None, "first_neg": tp4_first,
                            "minors_scanned": tp4_count, "n_cap": N_TP4}
    say("B done: b.TP2=%s e.TP2=%s d.TP2=%s b.TP3=%s b.TP4=%s" %
        (minors["b"]["TP2"], minors["e"]["TP2"], minors["d"]["TP2"],
         minors["b_TP3_spot"]["all_nonneg"], minors["b_TP4_spot"]["all_nonneg"]))

    # ---------------- mechanism A: propagation + extended envelopes -----------
    say("A. ratio-chain propagation (n<=%d) + fixed-k envelopes (k<=%d)" % (N_PROP, K_ENV))
    R_B = {n: ratios(B[n]) for n in range(1, N_PROP + 1)}
    R_E = {n: ratios(E[n]) for n in range(1, N_PROP + 1)}
    R_D = {n: ratios(D[n]) for n in range(2, N_PROP + 1)}
    # C1,C2,C3 and Bprev<=LR B and C4 truth over the grid
    def cond_holds(getter):
        first = None
        cnt = 0
        for n in range(2, N_PROP + 1):
            ff = getter(n)
            if ff is not None:
                cnt += 1
                if first is None:
                    first = {"n": n, "k": ff[0], "lhs": ff[1], "rhs": ff[2]}
        return {"holds": first is None, "fail_count": cnt, "first_fail": first}
    C1 = cond_holds(lambda n: lr_first_fail(E[n], mul_t(D[n])))
    C2 = cond_holds(lambda n: lr_first_fail(D[n], mul_t(E[n])))
    C3 = cond_holds(lambda n: lr_first_fail(D[n], mul_t(B[n - 1])))
    C4 = cond_holds(lambda n: lr_first_fail(B[n - 1], E[n]) if n >= 3 else None)
    BprevB = cond_holds(lambda n: lr_first_fail(B[n - 1], B[n]) if n >= 3 else None)
    # propagation lemma checks (exact, per n,k)
    propC1_ok = True
    propC3_ok = True
    for n in range(2, N_PROP):
        re, rd = R_E[n], R_D[n]
        rbp, rb = R_B[n - 1], R_B[n]
        ren, rdn = R_E[n + 1], R_D[n + 1]
        # C1(n)&C3(n) => C1(n+1): r_k(E_{n+1})<=r_{k-1}(D_{n+1})
        for k in range(1, min(len(ren), len(rdn)) + 1):
            if k < len(ren) and k - 1 < len(rdn):
                c1n = (k >= len(re) or k - 1 >= len(rd) or re[k] <= rd[k - 1])
                c3n = (k >= len(rd) or k - 1 >= len(rbp) or rd[k] <= rbp[k - 1])
                if c1n and c3n and ren[k] > rdn[k - 1]:
                    propC1_ok = False
        # C3(n)&(B_{n-1}<=_LR B_n) => C3(n+1): r_k(D_{n+1})<=r_{k-1}(B_n)
        for k in range(1, min(len(rdn), len(rb)) + 1):
            if k < len(rdn) and k - 1 < len(rb):
                c3n = (k >= len(rd) or k - 1 >= len(rbp) or rd[k] <= rbp[k - 1])
                bpb = (k - 1 >= len(rbp) or k - 1 >= len(rb) or rbp[k - 1] <= rb[k - 1])
                if c3n and bpb and rdn[k] > rb[k - 1]:
                    propC3_ok = False
    check(propC1_ok, "PROPAGATION C1(n)&C3(n)=>C1(n+1) (n<=%d)" % N_PROP)
    check(propC3_ok, "PROPAGATION C3(n)&(Bprev<=LR B)=>C3(n+1) (n<=%d)" % N_PROP)
    # extended fixed-k envelopes (aligned-origin polynomial certificates)
    envelope = {}
    for nm, form in (("B", b_form), ("E", e_form), ("D", d_form)):
        polys = {}
        env_par = True
        for k in range(0, K_ENV + 2):
            n0 = 2 * k + 4
            ys = [form(n0 + i, k) for i in range(k + 1)]
            # monomial interpolant in variable x=n-n0 (Newton forward differences)
            pk = newton_to_monomial(ys)
            for n in range(n0, N_FORM + 1):
                if peval_f(pk, n - n0) != form(n, k):
                    env_par = False
            polys[k] = pk
        check(env_par, "%s: degree-k interpolant parity (k<=%d)" % (nm, K_ENV + 1))
        per_k = {}
        for k in range(1, K_ENV + 1):
            N0 = 2 * (k + 1) + 4
            Pk = pshift_f(polys[k], N0 - (2 * k + 4))
            Pkm1 = pshift_f(polys[k - 1], N0 - (2 * (k - 1) + 4))
            Pkp1 = polys[k + 1]
            Q = ftrim(psub_f(pmul_f(Pk, Pk), pmul_f(Pkm1, Pkp1)))
            proven = False
            used_n0 = None
            for s in (0, 4, 12, 40):
                sh = pshift_f(Q, s)
                if all(c >= 0 for c in sh):
                    proven = True
                    used_n0 = N0 + s
                    break
            small_ok = True
            if used_n0 is not None:
                for n in range(1, min(used_n0, N_DP + 1)):
                    P = {"B": B, "E": E, "D": D}[nm][n]
                    if 1 <= k < len(P) - 1 and P[k] ** 2 < P[k - 1] * P[k + 1]:
                        small_ok = False
            per_k[str(k)] = {"proven_all_n": bool(proven and small_ok),
                             "tail_n0": used_n0, "Q_degree": len(Q) - 1}
        envelope[nm] = per_k
    fixed_k_proven = all(envelope[nm][str(k)]["proven_all_n"]
                         for nm in envelope for k in range(1, K_ENV + 1))
    say("A done: C1=%s C2=%s C3=%s C4=%s BprevB=%s propC1=%s propC3=%s env_k%d=%s" %
        (C1["holds"], C2["holds"], C3["holds"], C4["holds"], BprevB["holds"],
         propC1_ok, propC3_ok, K_ENV, fixed_k_proven))

    # ---------------- verdict -------------------------------------------------
    newton_support_all = all(newton[str(k)]["support"]["closes_all_n"]
                             for k in range(1, K_NEWTON + 1))
    newton_regime_all = all(newton[str(k)]["regime"]["all_nonneg"]
                            for k in range(1, K_NEWTON + 1))
    regime_alln_count = sum(newton[str(k)]["proven_all_n_via_regime_newton"]
                            for k in range(1, K_NEWTON + 1))
    b_TP2 = minors["b"]["TP2"]
    results = {
        "checks": CHECKS,
        "config": {"N_DP": N_DP, "N_FORM": N_FORM, "N_MINOR": N_MINOR,
                   "K_NEWTON": K_NEWTON, "K_ENV": K_ENV, "N_PROP": N_PROP,
                   "N_TP3": N_TP3, "N_TP4": N_TP4},
        "B200_sha256": b200, "B200_matches_cert": b200 == CERT_B200,
        "mechanism_C_newton": newton,
        "mechanism_C_support_all_k_closed": newton_support_all,
        "mechanism_C_regime_all_k_nonneg": newton_regime_all,
        "mechanism_C_regime_all_n_proven_count": regime_alln_count,
        "mechanism_B_minors": minors,
        "mechanism_A": {
            "C1": C1, "C2": C2, "C3": C3, "C4": C4, "Bprev_le_B": BprevB,
            "propC1_ok": propC1_ok, "propC3_ok": propC3_ok,
            "fixed_k_envelope": envelope, "fixed_k_all_n_proven_k_le": K_ENV if fixed_k_proven else None,
        },
        "all_n_proof_found": False,
        "verdict": "PASS" if CHECKS["failed"] == 0 else "FAIL",
    }
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/CONJ46_ATTACK_CERT.json", "w") as f:
        json.dump(results, f, indent=1, sort_keys=True)
        f.write("\n")
    say("CERT written: checks=%d failed=%d verdict=%s" %
        (CHECKS["passed"], CHECKS["failed"], results["verdict"]))
    say("SUMMARY C: support_all=%s regime_all=%s | B: b.TP2=%s e.TP2=%s d.TP2=%s | A: env_k%d=%s" %
        (newton_support_all, newton_regime_all, b_TP2, minors["e"]["TP2"], minors["d"]["TP2"],
         K_ENV, fixed_k_proven))


def newton_to_monomial(ys):
    # monomial coeffs of the degree<=d interpolant of ys=f(0..d) (exact Fraction)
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
        shifted = [Fraction(0)] + bp
        nb = [Fraction(0)] * (len(bp) + 1)
        for j in range(len(bp) + 1):
            v = shifted[j] - (Fraction(i) * bp[j] if j < len(bp) else Fraction(0))
            nb[j] = v / (i + 1)
        bp = nb
    return res


if __name__ == "__main__":
    main()