"""Blinded independent exact verification: higher differences of signed sums at center -4.

Written from scratch from the statement in FINDINGS.md only; shares no code with the
audited scripts or the earlier draft.  Every check is routed through `check`, which
records failures; there are no bare assertion statements.  Exit status 1 on any failure.
"""
import sys
from fractions import Fraction as Fr
from math import comb

RESULTS = []


def check(tag, ok, info=""):
    RESULTS.append((tag, bool(ok), info))


def val(x, p):
    """p-adic valuation of a nonzero rational/int."""
    if x == 0:
        raise ValueError("valuation of zero")
    x = Fr(x)
    v, a, b = 0, x.numerator, x.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def val_mod(x, p, cap):
    x %= p ** cap
    if x == 0:
        return cap
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def sbin(top, k):
    """Falling-factorial binomial with signed top."""
    if k < 0:
        return 0
    if top >= 0:
        return comb(top, k)
    return (-1) ** k * comb(k - top - 1, k)


def V_exact(N, s, m):
    return sum(comb(N, k) * (-4) ** (N - k) * comb(2 * k, k) * sbin(m * N + s * k, s * k)
               for k in range(N + 1))


# ---------- p-adic engine: term-ratio recurrence with valuation bookkeeping ----------
def _split(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x


def V_padic(N, s, m, p, E):
    """V(N) mod p^E for p >= 5 via consecutive term ratios (never forms big binomials)."""
    q = p ** E
    v = 0
    P = pow(-4, N, q)          # numerator unit of current term
    D = 1                      # cumulative denominator unit
    acc = P                    # (partial sum) * D  mod q
    l = -m * N
    for k in range(N):
        num = [N - k, 2 * (2 * k + 1)]
        den = [(k + 1), (k + 1), -4]
        stop = False
        for i in range(1, s + 1):
            if m >= 0:
                num.append(m * N + s * k + i)
            else:
                t = s * k + i - l
                if t == 0:
                    stop = True
                    break
                num.append(t)
            den.append(s * k + i)
        if stop:
            break
        nu, de = 1, 1
        for a in num:
            e, u = _split(a, p)
            v += e
            nu = nu * u % q
        for a in den:
            e, u = _split(a, p)
            v -= e
            de = de * u % q
        P = P * nu % q
        D = D * de % q
        acc = acc * de % q
        if v < E:
            acc = (acc + pow(p, v, q) * P) % q
    return acc * pow(D, -1, q) % q


def deltas(p, n, s, m, R, E):
    Vs = [V_padic(n * p ** r, s, m, p, E) for r in range(R + 1)]
    return [0] + [(Vs[r] - Vs[r - 1]) for r in range(1, R + 1)]


def op(poly, seq):
    return [sum(c * seq[r - j] for j, c in enumerate(poly) if r - j >= 0) for r in range(len(seq))]


def D(j, p):
    return [1, -p ** j]


def Q(j, p, a):
    return [1, -a * p ** j, p ** (2 * j + 1)]


def trace(p, s):
    """a_p by Euler's criterion: a = -sum_x chi(f(x))."""
    tot = 0
    for x in range(p):
        f = (x ** 3 - x) % p if s == 4 else (x ** 3 + 1) % p
        if f:
            tot += 1 if pow(f, (p - 1) // 2, p) == 1 else -1
    return -tot


def leg(a, p):
    return 1 if pow(a % p, (p - 1) // 2, p) == 1 else -1


# ================= A. exact identities (Z / Q) =================
# A1 engine vs exact integer formula, incl. negative m and s up to 6
for (p, N, s, m) in [(5, 7, 1, -26), (5, 12, 2, 3), (7, 9, 3, -1), (5, 25, 4, -2), (11, 11, 6, -1),
                     (7, 14, 5, 2), (5, 10, 6, 0), (13, 13, 1, -5), (5, 5, 3, 1), (7, 21, 2, -50)]:
    E = 30
    check(f"A1 engine==exact p={p} N={N} s={s} m={m}", V_padic(N, s, m, p, E) == V_exact(N, s, m) % p ** E)

# A2 m=0: V(N)=(-1)^N C_N for all s
ok = all(V_exact(N, s, 0) == (-1) ** N * comb(2 * N, N) for N in range(0, 26) for s in (1, 2, 3, 4, 6))
check("A2 m=0 V(N)=(-1)^N C_N, N<=25, s in {1,2,3,4,6}", ok)


def gbin(top, j):
    """binomial with rational top."""
    r = Fr(1)
    for i in range(j):
        r = r * (Fr(top) - i) / (i + 1)
    return r


def A_terms(x, l, s):
    """Reflected summands for M=-l (m<0)."""
    M = -l
    out = []
    for k in range(x + 1):
        j = x - k
        base = Fr(sbin(M, s * k) * comb(2 * k, k))
        if s == 1:
            out.append(base * (-1) ** j * comb(2 * j, j))
        else:
            out.append(base * 4 ** j * gbin(Fr(M) - k - Fr(1, 2), j))
    return out


def shifts(x, l, s):
    if s == 1:
        return Fr(l), Fr(0), Fr(-x)
    return Fr(l, 2), Fr(l, 2), Fr(l)


# A3 reflected identity sum A_k = V(x), and ratio law (2); m<0 means l = |m| x
cnt = 0
bad = 0
for s in (1, 2):
    for x in range(1, 9):
        for mm in (1, 2, 3, 5):
            l = mm * x
            A = A_terms(x, l, s)
            if sum(A) != V_exact(x, s, -mm):
                bad += 1
            B, C, Dd = shifts(x, l, s)
            for k in range(x):
                lhs = (k + 1) ** 2 * A[k + 1] * (k + Fr(1, 2) + Dd)
                rhs = (k + B) * (k - x) * (k + Fr(1, 2) + C) * A[k]
                if lhs != rhs:
                    bad += 1
            cnt += 1
check("A3 reflected sum==V and ratio law (2), s=1,2", bad == 0, f"{cnt} (s,x,m) cases")

# A4 the s=2 closed form of the reflected summand
bad = 0
for x in range(1, 7):
    for l in (2, 4, 6, 10):  # l = |m| x need not matter for the identity; use even l
        A = A_terms(x, l, 2)
        for k in range(x + 1):
            alt = Fr((-1) ** (x - k) * l, l + 2 * k) * comb(l + 2 * k, 2 * k) * comb(2 * k, k) \
                * comb(2 * (x + l), x + l) * comb(x + l, x - k) / comb(2 * (k + l), k + l)
            if alt != A[k]:
                bad += 1
check("A4 s=2 closed form of reflected summand", bad == 0)

# A5 property (1): [k^b]_x in x^2 Z_p (b=2..4), and U_2=[k]_x/x p-integral
bad = 0
n_case = 0
for p in (5, 7):
    for s in (1, 2):
        for x in (p, 2 * p, p * p):
            for mm in (1, 2, 3):
                A = A_terms(x, mm * x, s)
                for b in (2, 3, 4):
                    mom = sum(a * k ** b for k, a in enumerate(A))
                    if mom != 0 and val(mom, p) < 2 * val(x, p):
                        bad += 1
                m1 = sum(a * k for k, a in enumerate(A)) / x
                m0 = sum(A)
                if (m1 != 0 and val(m1, p) < 0) or (m0 != 0 and val(m0, p) < 0):
                    bad += 1
                n_case += 1
check("A5 [k^b]_x in x^2 Z_p (b=2,3,4) and U integral", bad == 0, f"{n_case} cases")


# A6 digit transfer (3): R = A'_{pk}/A_k
def J(a, b, p):
    return Fr(comb(p * (a + b), p * a), comb(a + b, a))


bad = 0
for p in (5, 7):
    for s in (1, 2):
        for x in (1, 2, 3):
            for mm in (1, 2):
                l = mm * x
                A = A_terms(x, l, s)
                Ap = A_terms(p * x, p * l, s)
                for k in range(x + 1):
                    if A[k] == 0:
                        continue
                    R = Ap[p * k] / A[k]
                    T = lambda a: J(a, a, p)
                    if s == 1:
                        Rf = J(l, k, p) * T(k) * T(x - k)
                    else:
                        Rf = J(l, 2 * k, p) * T(k) * T(x + l) * J(x - k, k + l, p) / T(k + l)
                    if R != Rf:
                        bad += 1
check("A6 digit-transfer ratio formula (3), s=1,2", bad == 0)


# A7 discrete primitive q, reduction (6), q(1)=-h(0) for even h, loss e_b
def solve_q(b):
    """(k-1/2)q(k)-(k+1/2)q(k+1)=k^(b-2), q of degree b-2; returns coefficient list."""
    d = b - 2
    # unknowns c_0..c_d; equate coefficients of k^0..k^(d+1) via sample points
    pts = list(range(d + 2))
    rows = []
    for t in pts:
        row = []
        for i in range(d + 1):
            row.append((t - Fr(1, 2)) * Fr(t) ** i - (t + Fr(1, 2)) * Fr(t + 1) ** i)
        row.append(Fr(t) ** (b - 2))
        rows.append(row)
    # least squares not needed: system is consistent; Gaussian elimination on d+2 rows
    nrow, ncol = len(rows), d + 1
    piv_r = 0
    where = [-1] * ncol
    for c in range(ncol):
        sel = next((r for r in range(piv_r, nrow) if rows[r][c] != 0), None)
        if sel is None:
            continue
        rows[piv_r], rows[sel] = rows[sel], rows[piv_r]
        pv = rows[piv_r][c]
        rows[piv_r] = [z / pv for z in rows[piv_r]]
        for r in range(nrow):
            if r != piv_r and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [a - f * bb for a, bb in zip(rows[r], rows[piv_r])]
        where[c] = piv_r
        piv_r += 1
    coeffs = [rows[where[c]][-1] for c in range(ncol)]
    consistent = all(all(z == 0 for z in rows[r][:-1]) <= (rows[r][-1] == 0) for r in range(piv_r, nrow))
    return coeffs, consistent


def ev(c, t):
    return sum(ci * Fr(t) ** i for i, ci in enumerate(c))


bad = 0
loss_bad = 0
for b in range(2, 14):
    qc, cons = solve_q(b)
    if not cons:
        bad += 1
    for t in range(0, 6):
        if (t - Fr(1, 2)) * ev(qc, t) - (t + Fr(1, 2)) * ev(qc, t + 1) != Fr(t) ** (b - 2):
            bad += 1
    if (b - 2) % 2 == 0:
        h0 = 1 if b == 2 else 0
        if ev(qc, 1) != -h0:
            bad += 1
    for p in (5, 7, 11):
        e_b = 0
        while p ** (e_b + 1) <= b - 1:
            e_b += 1
        worst = max((-val(c, p) for c in qc if c != 0), default=0)
        if worst > e_b:
            loss_bad += 1
    # identity (6) on concrete reflected sums
    for s in (1, 2):
        for x in (3, 5):
            l = 2 * x
            A = A_terms(x, l, s)
            B, C, Dd = shifts(x, l, s)
            lhs = sum(a * Fr(k) ** b for k, a in enumerate(A))
            rhs = sum(a * (((k + B) * (k - x) * (k + Fr(1, 2) + C) - Fr(k) ** 2 * (k + Fr(1, 2))) * ev(qc, k + 1)
                           - Dd * Fr(k) ** 2 * ev(qc, k)) for k, a in enumerate(A))
            if lhs != rhs:
                bad += 1
check("A7 primitive q, q(1)=-h(0), telescoped reduction (6), b<=13", bad == 0)
check("A7 primitive q loses <= floor(log_p(b-1)) digits, p=5,7,11, b<=13", loss_bad == 0)

# ================= B. harmonic / ledger arithmetic =================
bad = 0
for p in [q for q in range(5, 110) if all(q % d for d in range(2, q))]:
    w = (p - 1) // 2
    inv = lambda t: Fr(1, t)
    H2 = sum(Fr(1, t * t) for t in range(1, p))
    S2 = sum(Fr(1, d * d) for d in range(1, w + 1))
    S3 = sum(Fr(1, d ** 3) for d in range(1, w + 1))
    h0 = 2 * S2 / p
    f = -H2 / (6 * p)
    Tst = sum(Fr(1, i * j * j) for j in range(1, p) for i in range(1, j))
    Bst = sum(Fr(1, i * d * d) for d in range(1, w + 1) for i in range(1, d))
    Ast = 2 * Bst - S3
    Ost = 2 * sum(Fr(1, d * d) * sum(1 / (i - Fr(1, 2)) for i in range(1, d + 1)) for d in range(1, w + 1))

    def z(e):
        return e == 0 or val(e, p) >= 1

    checks = [val(H2, p) >= 1, val(S2, p) >= 1 if S2 else True,
              z(Tst - 3 * H2 / (2 * p)), z(S3 + 2 * Tst), z(h0 - (H2 / p - 2 * S3)),
              z(Tst - (2 * Bst + S3)), z(Ast - (h0 - 3 * f)), z(Ost - 2 * (Bst - S3)), z(Ost - (Ast - 18 * f)),
              val(2 * S2, p) >= 1]
    # cubic-degree vanishing, both steps, generic l,x
    for (l, x) in [(3, 7), (11, 2), (5, 13)]:
        for s in (1, 2):
            B, C, Dd = shifts(x, l, s)
            first = f * (3 * l + 18 * x) if s == 1 else f * (-9 * l - 3 * x)
            checks.append(z(first + (B - x) * Ast + (C - Dd) * Ost - h0 * (B - x + C - Dd)))
    if not all(checks):
        bad += 1
check("B1 harmonic identities mod p and cubic vanishing, primes 5..109", bad == 0)

# B2 f unit at 5, and T(x)-1 == 6 p^3 f x^3 mod p^4 x^3
bad = 0
for p in (5, 7, 11):
    H2 = sum(Fr(1, t * t) for t in range(1, p))
    f = -H2 / (6 * p)
    if p == 5 and val(f, 5) != 0:
        bad += 1
    for x in (1, 2, p, p * p):
        T = Fr(comb(2 * p * x, p * x), comb(2 * x, x))
        e = T - 1 - 6 * p ** 3 * f * x ** 3
        if e != 0 and val(e, p) < 4 + 3 * val(x, p):
            bad += 1
check("B2 f unit at p=5; T(x)-1 = 6p^3 f x^3 mod p^4x^3", bad == 0)

# B3 elementary inequalities used in ledger and lift
bad = 0
for p in (5, 7, 11, 13):
    for b in range(9, 20000):
        lg = 0
        while p ** (lg + 1) <= b + 1:
            lg += 1
        if 3 * (b - 2 * lg) < 2 * (b + 1) + 1:
            bad += 1
        lg2 = 0
        while p ** (lg2 + 1) <= b - 1:
            lg2 += 1
        if -((-(2 * b + 1)) // 3) - 2 * lg2 < 5:
            bad += 1
    for j in range(4, 400):
        vj = sum(j // p ** i for i in range(1, 10))
        if vj > j - 3 or vj * (p - 1) > j - 1:
            bad += 1
check("B3 ledger inequalities (b>=9, d>=9 to 2e4) and v_p(j!)<=j-3 (j>=4)", bad == 0)


# B4 Faulhaber S_b loses <= floor(log_p(b+1)) digits
def faulhaber(b):
    # S_b(a)=sum_{i<a} i^b as polynomial in a, via Newton interpolation on a=0..b+1
    pts = [sum(i ** b for i in range(a)) for a in range(b + 2)]
    # Lagrange -> monomial coefficients
    n = b + 2
    coeffs = [Fr(0)] * n
    for i in range(n):
        basis = [Fr(1)]
        den = Fr(1)
        for j in range(n):
            if j == i:
                continue
            basis = [Fr(0)] + basis
            for t in range(len(basis) - 1):
                basis[t] -= j * basis[t + 1]
            den *= (i - j)
        for t in range(n):
            coeffs[t] += pts[i] * basis[t] / den
    return coeffs


bad = 0
for b in range(1, 26):
    cf = faulhaber(b)
    for p in (5, 7, 11):
        lg = 0
        while p ** (lg + 1) <= b + 1:
            lg += 1
        if max((-val(c, p) for c in cf if c != 0), default=0) > lg:
            bad += 1
check("B4 Faulhaber S_b denominators <= floor(log_p(b+1)), b<=25", bad == 0)

# ================= C. traces =================
tr = {(p, s): trace(p, s) for p in (5, 7, 11, 13) for s in (3, 4)}
check("C1 a_5(x^3+1)=0 (inert)", tr[5, 3] == 0, str(tr[5, 3]))
check("C2 a_5(x^3-x)=-2", tr[5, 4] == -2, str(tr[5, 4]))
check("C3 a_11(x^3+1)=0, a_7,a_11(x^3-x)=0", tr[11, 3] == 0 and tr[7, 4] == 0 and tr[11, 4] == 0)
check("C4 a_7(x^3+1)!=0 so step-6 traces split at 7", tr[7, 3] != 0 and leg(-1, 7) == -1, str(tr[7, 3]))

# ================= D. steps 1,2 proved bounds =================
grid_ct = 0
viol = []
slack = {}
for p, plist in ((5, [(1, 5), (2, 4), (5, 4)]), (7, [(1, 4), (7, 3)]), (11, [(1, 3)])):
    for (n, R) in plist:
        u = val(n, p)
        for s in (1, 2):
            for m in (-26, -7, -3, -1, 0, 1, 2, 5):
                E = 5 * (R + u) + 2
                d = deltas(p, n, s, m, R, E)
                d3 = op(D(3, p), d)
                d43 = op(D(4, p), d3)
                for r in range(1, R + 1):
                    h = r + u
                    for name, seq, bnd, start in (("base", d, 3 * h, 1), ("D3", d3, 4 * h - 1, 2),
                                                  ("D4D3", d43, 5 * h - 4, 3)):
                        if r < start:
                            continue
                        vv = val_mod(seq[r], p, E)
                        grid_ct += 1
                        key = (name, p)
                        slack[key] = min(slack.get(key, 99), vv - bnd)
                        if vv < bnd:
                            viol.append((p, s, m, n, r, name, vv, bnd))
check("D1 v(Delta)>=3h, v(D3)>=4h-1, v(D4D3)>=5h-4 on grid", not viol, f"{grid_ct} checks; viol={viol[:3]}")
check("D1b bound 5h-4 attained at p=5 (sharp)", slack.get(("D4D3", 5), 99) == 0,
      f"min slack p=5: {slack.get(('D4D3', 5))}, p=7: {slack.get(('D4D3', 7))}")

# D2 K=4 witness both steps
for s in (1, 2):
    d = deltas(5, 1, s, -26, 3, 16)
    d43 = op(D(4, 5), op(D(3, 5), d))
    vv = val_mod(d43[3], 5, 16)
    check(f"D2 witness p=5 m=-26 n=1 r=3 s={s}: v(D4D3)=11<12", vv == 11, f"v={vv}")

# D3 K=6 triangular target 7h-10 at p=7, r=5: search for a violation
found = []
for s in (1, 2):
    for m in (-1, -3, -50, 1):
        d = deltas(7, 1, s, m, 5, 30)
        z = op(D(6, 7), op(D(5, 7), op(D(4, 7), op(D(3, 7), d))))
        vv = val_mod(z[5], 7, 30)
        if vv < 25:
            found.append((s, m, vv))
check("D3 p=7 K=6 triangular target 25 fails for some (s,m), r=5", bool(found), f"failures={found}")

# ================= E. m=0, p=5 central ratio and slope obstruction =================
p, E, Rmax = 5, 30, 8
q = p ** E
# unit factorial checkpoints by one pass
need = sorted({p ** j for j in range(Rmax + 1)} | {2 * p ** j for j in range(Rmax + 1)})
Pchk = {}
acc = 1
top = need[-1]
nxt = 0
for i in range(1, top + 1):
    if i % p:
        acc = acc * i % q
    if i == need[nxt]:
        Pchk[i] = acc
        nxt += 1


def ufact(nn):
    r = 1
    while nn:
        r = r * Pchk[nn] % q if nn in Pchk else None
        nn //= p
    return r


def vfact(nn):
    return sum(nn // p ** i for i in range(1, 40))


def Cmod(N):
    if N == 0:
        return 1
    vv = vfact(2 * N) - 2 * vfact(N)
    return pow(p, vv, q) * ufact(2 * N) * pow(ufact(N) ** 2, -1, q) % q


Vz = [(-1) ** (p ** r) * Cmod(p ** r) for r in range(Rmax + 1)]
dz = [0] + [(Vz[r] - Vz[r - 1]) % q for r in range(1, Rmax + 1)]
# cross-check against exact binomials for r<=5 and against engine for s=3, r<=4
check("E0 p-adic central binomials == exact (r<=5)",
      all(Cmod(p ** r) == comb(2 * p ** r, p ** r) % q for r in range(6)))
check("E0b engine m=0,s=3 equals central-binomial sequence (r<=4)",
      all(V_padic(p ** r, 3, 0, p, E) == Vz[r] % q for r in range(5)))
vals = [val_mod(dz[r], p, E) for r in range(1, Rmax + 1)]
check("E1 v5(Delta_r)=3r, r=1..8", vals == [3 * r for r in range(1, Rmax + 1)], str(vals))
resid = {(dz[r] // p ** (3 * r)) % p for r in range(1, Rmax + 1)}
check("E2 Delta_r/5^(3r) constant nonzero mod 5", len(resid) == 1 and 0 not in resid, str(resid))
for s_, a in ((3, 0), (4, -2)):
    F1 = op(Q(1, p, a), dz)
    F2 = op(Q(2, p, a), F1)
    F3 = op(Q(3, p, a), F2)
    F4 = op(D(2, p), F3)
    G = op(D(3, p), F3)
    v1 = [val_mod(F1[r], p, E) - (3 * r - 3) for r in range(3, Rmax + 1)]
    v2 = [val_mod(F2[r], p, E) - (3 * r - 4) for r in range(5, Rmax + 1)]
    v3 = [val_mod(F3[r], p, E) - (3 * r - 4) for r in range(7, Rmax + 1)]
    v4 = [val_mod(F4[r], p, E) - (3 * r - 5) for r in range(8, Rmax + 1)]
    v5 = [val_mod(G[r], p, E) - (4 * r - 10) for r in range(7, Rmax + 1)]
    check(f"E3 step{s_} a={a}: v(Q1)=3r-3 (r>=3)", all(t == 0 for t in v1), str(v1))
    check(f"E4 step{s_}: v(Q2Q1)=3r-4 exactly (r>=5)", all(t == 0 for t in v2), str(v2))
    check(f"E5 step{s_}: v(Q3Q2Q1)=3r-4 (r>=7), no slope gain", all(t == 0 for t in v3), str(v3))
    check(f"E6 step{s_}: v(D2Q3Q2Q1)=3r-5 (r=8)", all(t == 0 for t in v4), str(v4))
    check(f"E7 step{s_}: v(D3Q3Q2Q1)>=4r-10 (r=7,8, m=0)", all(t >= 0 for t in v5), str(v5))

# E8 r=4 sharpness via m=n=1 at step 3
d = deltas(5, 1, 3, 1, 4, 14)
vv = val_mod(op(Q(2, 5, 0), op(Q(1, 5, 0), d))[4], 5, 14)
check("E8 step3 m=n=1 p=5: v(Q2Q1 Delta_4)=8=3r-4", vv == 8, f"v={vv}")

# ================= F. open conjecture empirics (support only, not proof) =================
conj_ct = 0
cviol = []
stair_ct = 0
sviol = []
for p, Rp in ((5, 5), (7, 4), (11, 3)):
    for s in (3, 4, 6):
        a = tr[p, 3] if s in (3, 6) else tr[p, 4]
        if s == 6 and leg(-1, p) * a != a:
            continue  # unequal traces: single-trace operator not claimed
        for m in (-3, -1, 1, 2):
            for n in ((1, 2) if p == 5 else (1,)):
                R = Rp if n == 1 else Rp - 1
                E = 3 * R + 2
                d = deltas(p, n, s, m, R, E)
                F1 = op(Q(1, p, a), d)
                F2 = op(Q(2, p, a), F1)
                for r in range(4, R + 1):
                    vv = val_mod(F2[r], p, E)
                    conj_ct += 1
                    if vv < 3 * r - 4:
                        cviol.append((p, s, m, n, r, vv))
                if a == 0:
                    for r in range(2, R + 1):
                        vv = val_mod(F1[r], p, E)
                        stair_ct += 1
                        if vv < (5 * r) // 2 - 2:
                            sviol.append((p, s, m, n, r, vv))
check("F1 v(Q2Q1 Delta_r)>=3r-4 (r>=4) steps 3,4,6 [empirical]", not cviol, f"{conj_ct} checks {cviol[:3]}")
check("F2 inert staircase v(Q1 Delta_r)>=floor(5r/2)-2 [empirical]", not sviol, f"{stair_ct} checks {sviol[:3]}")

# F3 p | n edge: p=5, n=5, step 3, inert: Q2Q1 at r=4,5
d = deltas(5, 5, 3, -1, 4, 20)
F2 = op(Q(2, 5, 0), op(Q(1, 5, 0), d))
v4 = val_mod(F2[4], 5, 20)
check("F3 p|n (n=5,m=-1,s=3): v(Q2Q1 Delta_4)>=3r-4", v4 >= 8, f"v={v4} (shifted 3h-4={3 * 5 - 4})")

# F4 D3Q3Q2Q1 >= 4r-10 at r=7, m=-1, steps 3 and 4
for s in (3, 4):
    a = tr[5, s]
    d = deltas(5, 1, s, -1, 7, 22)
    G = op(D(3, 5), op(Q(3, 5, a), op(Q(2, 5, a), op(Q(1, 5, a), d))))
    vv = val_mod(G[7], 5, 22)
    check(f"F4 step{s} m=-1: v(D3Q3Q2Q1 Delta_7)>=18", vv >= 18, f"v={vv}")

# F5 step 6 split traces at (7,-1,1,4): single-trace double product order 5
a = tr[7, 3]
d = deltas(7, 1, 6, -1, 4, 14)
vs6 = {}
for lab, aa in (("a", a), ("(-1|p)a", leg(-1, 7) * a)):
    vs6[lab] = val_mod(op(Q(2, 7, aa), op(Q(1, 7, aa), d))[4], 7, 14)
check("F5 step6 p=7 m=-1 r=4: a single-trace Q2Q1 has order 5 < 8", 5 in vs6.values(), str(vs6))

# ================= G. Lean index bookkeeping (exponent arithmetic only) =================
ok = True
for t in range(0, 60):
    ok &= (3 + 5 * t == (5 * (2 * t + 2)) // 2 - 2) and (5 + 5 * t == (5 * (2 * t + 3)) // 2 - 2)
for i in range(0, 60):
    ok &= (8 + 3 * i == 3 * (i + 4) - 4) and (3 + 3 * i == 3 * (i + 2) - 3)
    ok &= (3 + 6 * (i // 2) + 5 <= 8 + 3 * i) if i % 2 == 0 else (5 + 6 * (i // 2) + 5 <= 8 + 3 * i)
for k in (1, 2):
    ok &= (6 >= 2 * k + 1) and (3 + k >= 2 * k + 1)
check("G1 Lean exponents match floor(5r/2)-2, 3r-4, 3r-3 and Q_k loss 5-2k", ok)

# ---------------- report ----------------
nf = 0
for tag, ok, info in RESULTS:
    print(("PASS " if ok else "FAIL ") + tag + (f" | {info}" if info else ""))
    nf += (not ok)
print(f"TOTAL {len(RESULTS)} PASS {len(RESULTS) - nf} FAIL {nf}")
sys.exit(1 if nf else 0)
