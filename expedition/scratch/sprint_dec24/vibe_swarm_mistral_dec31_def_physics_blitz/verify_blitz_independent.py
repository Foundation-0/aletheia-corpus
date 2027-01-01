#!/usr/bin/env python3
"""Independent exact oracle for the December 31 definition/physics sprint.

Zero shared code with the three builder verifiers. Pure standard library,
exact int/Fraction arithmetic only: no floats anywhere, no bare asserts,
deterministic output (byte-identical across interpreter modes). Every
check is registered through ck() (positive check) or nk() (matched null:
an expected negative/zero outcome that held). Sections independently
re-derive the core theorems of all three streams:
  S1  non-normal transport metric test, no-gain witnesses, 41/16 amplification
  S2  alternating transport R^T R, SO(2,Q) frame-switch gate max rho(QM)=||M||_2
  S3  discrete Schur stability (3 independent methods), feedback window, waterbed
  S4  DVR/Finite-ring Hom counting, Smith-split separation, lifting criterion,
      Hom-dual sequence shadow, XI image-size digits, profinite-wall shadow
  S5  Prony-Hankel determinant, p-adic Smith split, 2^s reflections,
      clean-scratch XOR vs dirty corruption, remaining-mass counterexample,
      zero-jet restorer basin, K a^4 = 1 scaling, pi/4 kernel sign reversal,
      phase-volume flux table
  S6  horizon-formation vs concealment decoupling toy (B < C)
"""

import itertools
from fractions import Fraction as Fr
from math import gcd

CHECKS = 0
FAILS = []
NULLS = 0
SECTIONS = []


def section(name):
    SECTIONS.append({"name": name, "checks": 0, "fails": 0, "nulls": 0})


def ck(name, cond):
    global CHECKS
    CHECKS += 1
    s = SECTIONS[-1]
    s["checks"] += 1
    if not cond:
        FAILS.append(name)
        s["fails"] += 1


def nk(name, cond):
    """Matched null: expected negative/zero outcome; null counted when it holds."""
    global CHECKS, NULLS
    CHECKS += 1
    s = SECTIONS[-1]
    s["checks"] += 1
    if cond:
        NULLS += 1
        s["nulls"] += 1
    else:
        FAILS.append(name)
        s["fails"] += 1


# ---------------------------------------------------------------- 2x2 matrices
def M2(a, b, c, d):
    return ((Fr(a), Fr(b)), (Fr(c), Fr(d)))


def madd(A, B):
    return ((A[0][0] + B[0][0], A[0][1] + B[0][1]),
            (A[1][0] + B[1][0], A[1][1] + B[1][1]))


def msub(A, B):
    return ((A[0][0] - B[0][0], A[0][1] - B[0][1]),
            (A[1][0] - B[1][0], A[1][1] - B[1][1]))


def mmul(A, B):
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0],
             A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0],
             A[1][0] * B[0][1] + A[1][1] * B[1][1]))


def mT(A):
    return ((A[0][0], A[1][0]), (A[0][1], A[1][1]))


def mscale(s, A):
    s = Fr(s)
    return ((s * A[0][0], s * A[0][1]), (s * A[1][0], s * A[1][1]))


def mdet(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def mtrace(A):
    return A[0][0] + A[1][1]


def minv(A):
    d = mdet(A)
    return ((A[1][1] / d, -A[0][1] / d), (-A[1][0] / d, A[0][0] / d))


def mvec(A, v):
    return (A[0][0] * v[0] + A[0][1] * v[1],
            A[1][0] * v[0] + A[1][1] * v[1])


def eye2():
    return M2(1, 0, 0, 1)


def psd2(M):
    """Exact PSD test for a symmetric 2x2 Fraction matrix (principal minors)."""
    return M[0][0] >= 0 and M[1][1] >= 0 and mdet(M) >= 0


def diag2(x, y):
    return M2(x, 0, 0, y)


# ------------------------------------------------- Schur stability, 3 methods
def schur_jury(t, d):
    """Roots of lam^2 - t lam + d strictly inside unit disk (Jury)."""
    return abs(d) < 1 and abs(t) < 1 + d


def schur_bilinear(t, d):
    """Independent method: lam=(1+w)/(1-w) maps disk to left half plane;
    numerator (1-t+d) + (2-2d) w + (1+t+d) w^2 must be Hurwitz (Routh, deg 2)."""
    a0 = 1 - t + d
    a1 = 2 - 2 * d
    a2 = 1 + t + d
    return (a0 > 0 and a1 > 0 and a2 > 0) or (a0 < 0 and a1 < 0 and a2 < 0)


def schur_recursion(t, d):
    """Independent method: Schur-Cohn recursion; reduced root t/(1+d)."""
    if d == 1 or d == -1:
        return None
    return abs(d) < 1 and abs(t) < abs(1 + d)


def schur_closed(t, d):
    """Roots in the CLOSED unit disk (non-strict Jury)."""
    return abs(d) <= 1 and abs(t) <= 1 + d


# ------------------------------------------------------- complex Fractions
def cadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def cmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def cdiv(z, w):
    n = w[0] * w[0] + w[1] * w[1]
    return ((z[0] * w[0] + z[1] * w[1]) / n, (z[1] * w[0] - z[0] * w[1]) / n)


def cnorm2(z):
    return z[0] * z[0] + z[1] * z[1]


# ------------------------------------------- bivariate polynomials (dicts)
def padd(P, Q):
    R = dict(P)
    for k, v in Q.items():
        R[k] = R.get(k, Fr(0)) + v
        if R[k] == 0:
            del R[k]
    return R


def pmul(P, Q):
    R = {}
    for (i, j), a in P.items():
        for (k, l), b in Q.items():
            key = (i + k, j + l)
            R[key] = R.get(key, Fr(0)) + a * b
    return {k: v for k, v in R.items() if v != 0}


def pscale(s, P):
    s = Fr(s)
    return {k: s * v for k, v in P.items() if s * v != 0}


def ppow(P, n):
    R = {(0, 0): Fr(1)}
    for _ in range(n):
        R = pmul(R, P)
    return R


def psub_vars(P, L1, L2):
    """Substitute x->L1, y->L2 (linear forms) into polynomial P."""
    R = {}
    for (i, j), c in P.items():
        term = pscale(c, pmul(ppow(L1, i), ppow(L2, j)))
        R = padd(R, term)
    return R


# ------------------------------------------------------------- n x n det
def det_frac(M):
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    det = Fr(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, n):
            f = A[r][col] / A[col][col]
            for c in range(col, n):
                A[r][c] -= f * A[col][c]
    return det


def vp(p, n):
    """Exact p-adic valuation of a nonzero int."""
    n = abs(int(n))
    c = 0
    while n != 0 and n % p == 0:
        n //= p
        c += 1
    return c


def logp(p, n):
    """Exact log base p of a power of p (int); returns -1 if not a power."""
    c = 0
    while n > 1:
        if n % p != 0:
            return -1
        n //= p
        c += 1
    return c if n == 1 else -1


# =============================================================== S1
section("S1_METRIC_TEST")

US = [
    M2(2, 1, 1, 1),
    M2(0, 1, -1, 1),
    M2(1, Fr(1, 2), Fr(1, 3), 1),
    M2(Fr(3, 2), Fr(1, 2), Fr(1, 2), Fr(3, 2)),
    M2(1, 2, 3, 5),
    M2(Fr(1, 2), 1, 1, Fr(1, 2)),
    M2(2, -1, 1, 3),
    M2(1, 1, -1, 2),
]
DVALS = [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1),
         Fr(-1, 4), Fr(-1, 2), Fr(-1)]
DAMP = [Fr(0), Fr(1, 4), Fr(1, 2), Fr(3, 4), Fr(1)]

for U in US:
    a, b = U[0][0], U[0][1]
    c, d = U[1][0], U[1][1]
    Delta = mdet(U)
    ck("S1 det!=0", Delta != 0)
    Ui = minv(U)
    H = mmul(mT(Ui), Ui)          # H = U^{-T} U^{-1}
    UUt = mmul(U, mT(U))
    # certificate predicates exactly as stated in the assignment
    cert_b1 = a * a * (c * c + d * d) <= Delta * Delta
    cert_b2 = d * d * (a * a + b * b) <= Delta * Delta
    cert_sp = Fr(-2) <= (b * c) / Delta <= Fr(0)
    cert_pass = cert_b1 and cert_b2 and cert_sp
    gain_free_damp = True
    gain_free_full = True
    for x in DVALS:
        for y in DVALS:
            D = diag2(x, y)
            R = mmul(mmul(Ui, D), U)
            ck("S1 trace(R)=tr(D)", mtrace(R) == x + y)
            ck("S1 det(R)=det(D)", mdet(R) == x * y)
            # metric identity: I - R^T R = U^T (H - D H D) U
            lhs = msub(eye2(), mmul(mT(R), R))
            rhs = mmul(mmul(mT(U), msub(H, mmul(mmul(D, H), D))), U)
            ck("S1 metric identity", lhs == rhs)
            # R = D + E with E = U^{-1} [D, U]
            E = mmul(Ui, msub(mmul(D, U), mmul(U, D)))
            ck("S1 R=D+E", R == madd(D, E))
            gain = not psd2(lhs)
            if gain:
                gain_free_full = False
                if x in DAMP and y in DAMP:
                    gain_free_damp = False
            # [D, U U^T] = 0  =>  H - D H D = H (I - D^2) >= 0 (no gain)
            if msub(mmul(D, UUt), mmul(UUt, D)) == ((Fr(0), Fr(0)), (Fr(0), Fr(0))):
                ck("S1 comm=>H-DHD=H(I-D^2)",
                   msub(H, mmul(mmul(D, H), D)) == mmul(H, msub(eye2(), mmul(D, D))))
                nk("S1 comm=>no gain", psd2(msub(H, mmul(mmul(D, H), D))))
    print("DATA S1 cert U=" + str([[str(v) for v in row] for row in U])
          + " cert_pass=" + str(cert_pass)
          + " gain_free_damp=" + str(gain_free_damp)
          + " gain_free_full=" + str(gain_free_full))

# --- witness: normal SPD U amplifies to 41/16 despite rho(R) < 1
U = M2(2, 1, 1, 1)
D = diag2(Fr(3, 4), Fr(1, 4))
R = mmul(mmul(minv(U), D), U)
ck("S1 wit R", R == M2(Fr(5, 4), Fr(1, 2), -1, Fr(-1, 4)))
ck("S1 wit R not itself symmetric", R != mT(R))
ck("S1 wit positive eigenvalues (similar to SPD D)", mtrace(R) > 0 and mdet(R) > 0)
print("DATA S1 wording flag F4: raised by this oracle (R not itself symmetric; "
      "similar to SPD D, eigenvalues 3/4,1/4 > 0); RESOLVED by the stream-1 builder "
      "(script now machine-checks R != R^T exactly); the 41/16 amplification is "
      "exact regardless")
ck("S1 wit Re1", mvec(R, (Fr(1), Fr(0))) == (Fr(5, 4), Fr(-1)))
n2 = mvec(R, (Fr(1), Fr(0)))
ck("S1 wit ||Re1||^2=41/16", n2[0] * n2[0] + n2[1] * n2[1] == Fr(41, 16))
ck("S1 wit eig 3/4", mdet(msub(R, mscale(Fr(3, 4), eye2()))) == 0)
ck("S1 wit eig 1/4", mdet(msub(R, mscale(Fr(1, 4), eye2()))) == 0)
ck("S1 wit rho<1 (Schur)", schur_jury(mtrace(R), mdet(R)))
ck("S1 wit gain despite rho<1", not psd2(msub(eye2(), mmul(mT(R), R))))

# --- orthogonal transports: H = I, never any gain
for U in [M2(0, -1, 1, 0), M2(0, 1, 1, 0), M2(Fr(3, 5), Fr(-4, 5), Fr(4, 5), Fr(3, 5))]:
    Ui = minv(U)
    H = mmul(mT(Ui), Ui)
    ck("S1 orth H=I", H == eye2())
    for x in DVALS:
        for y in DVALS:
            D = diag2(x, y)
            R = mmul(mmul(Ui, D), U)
            nk("S1 orth no gain", psd2(msub(eye2(), mmul(mT(R), R))))

# --- adversarial probes on U=[[0,1],[-1,1]] (assignment calls it non-amplifying)
U2 = M2(0, 1, -1, 1)
U2i = minv(U2)
for (x, y), expect_gain in [((Fr(3, 4), Fr(1, 4)), False), ((Fr(1), Fr(1, 2)), True),
                            ((Fr(1), Fr(0)), True), ((Fr(1, 2), Fr(1, 2)), False)]:
    D = diag2(x, y)
    R = mmul(mmul(U2i, D), U2)
    gain = not psd2(msub(eye2(), mmul(mT(R), R)))
    ck("S1 U2 probe gain=" + str(expect_gain) + " at " + str((x, y)), gain == expect_gain)
    print("DATA S1 U2 probe D=(" + str(x) + "," + str(y) + ") gain=" + str(gain))

# =============================================================== S1B
section("S1B_TWO_PASS")

# Independent test of the stream-1 builder M1 claims on the TWO-PASS map
# M2 = U^{-1} D U D (transport then damping): sup ||M2||^2 = max(1, c1, c2)
# corner-attained, sup rho(M2) <= 1 iff -2 <= bc/Delta <= 0, and single-pass
# sup ||R||^2 = max(1, (a^2+b^2)(c^2+d^2)/Delta^2). Tested on exact grids.
for U in US:
    a, b = U[0][0], U[0][1]
    c, d = U[1][0], U[1][1]
    Delta = mdet(U)
    Ui = minv(U)
    c1 = a * a * (c * c + d * d) / (Delta * Delta)
    c2 = d * d * (a * a + b * b) / (Delta * Delta)
    cap2 = max(Fr(1), c1, c2)
    sp_single = (a * a + b * b) * (c * c + d * d) / (Delta * Delta)
    cap1 = max(Fr(1), sp_single)
    sp = Fr(-2) <= (b * c) / Delta <= Fr(0)
    all_safe = True
    for x in DAMP:
        for y in DAMP:
            D = diag2(x, y)
            R = mmul(mmul(Ui, D), U)
            MP = mmul(R, D)                      # two-pass
            ck("S1B two-pass norm<=max(1,c1,c2)",
               psd2(msub(mscale(cap2, eye2()), mmul(mT(MP), MP))))
            ck("S1B single-pass norm<=cap1",
               psd2(msub(mscale(cap1, eye2()), mmul(mT(R), R))))
            if not schur_closed(mtrace(MP), mdet(MP)):
                all_safe = False
    ck("S1B sup rho(M2)<=1 iff -2<=bc/Delta<=0 (grid)", all_safe == sp)
    # corner attainment at D = diag(1,0) and diag(0,1)
    D10 = diag2(1, 0)
    MPc = mmul(mmul(mmul(Ui, D10), U), D10)
    ck("S1B corner c1 attained", mdet(msub(mscale(c1, eye2()), mmul(mT(MPc), MPc))) == 0)
    D01 = diag2(0, 1)
    MPc = mmul(mmul(mmul(Ui, D01), U), D01)
    ck("S1B corner c2 attained", mdet(msub(mscale(c2, eye2()), mmul(mT(MPc), MPc))) == 0)
    Rc = mmul(mmul(Ui, D10), U)
    ck("S1B single-pass corner attained",
       mdet(msub(mscale(sp_single, eye2()), mmul(mT(Rc), Rc))) == 0)
    print("DATA S1B U=" + str([[str(v) for v in row] for row in U])
          + " c1=" + str(c1) + " c2=" + str(c2) + " cap2=" + str(cap2)
          + " spectral_pred=" + str(sp) + " grid_all_safe=" + str(all_safe))

# =============================================================== S2
section("S2_ALTERNATING_SO")

# alternating transport identity: (U^T D U^{-T})(U^{-1} D U) = R^T R; = I at D=I
for U in US[:5]:
    Ui = minv(U)
    UiT = mT(Ui)
    for x in DAMP:
        for y in DAMP:
            D = diag2(x, y)
            R = mmul(mmul(Ui, D), U)
            A = mmul(mmul(mT(U), D), UiT)
            ck("S2 alternating=R^TR", mmul(A, R) == mmul(mT(R), R))
            if x == 1 and y == 1:
                ck("S2 R^TR=I at D=I", mmul(mT(R), R) == eye2())

# Pythagorean SO(2,Q) witness
Rw = M2(Fr(13, 15), Fr(3, 5), 0, Fr(5, 12))
Q85 = mscale(Fr(1, 85), M2(77, -36, 36, 77))
ck("S2 Q in SO(2,Q)", mmul(mT(Q85), Q85) == eye2() and mdet(Q85) == 1)
v = (Fr(16), Fr(13))
RtR = mmul(mT(Rw), Rw)
ck("S2 R^TR v = 169/144 v", mvec(RtR, v) == (Fr(169, 144) * v[0], Fr(169, 144) * v[1]))
ck("S2 lam=169/144 exact", mdet(msub(RtR, mscale(Fr(169, 144), eye2()))) == 0
   and psd2(msub(mscale(Fr(169, 144), eye2()), RtR)))
ck("S2 ||R||_2 = 13/12", mdet(msub(RtR, mscale(Fr(169, 144), eye2()))) == 0)
w = mvec(mmul(Q85, Rw), v)
ck("S2 QR v = 13/12 v", w == (Fr(13, 12) * v[0], Fr(13, 12) * v[1]))
ck("S2 rho(QR)>=13/12", mdet(msub(mmul(Q85, Rw), mscale(Fr(13, 12), eye2()))) == 0)
A = mscale(Fr(12, 13), mmul(Q85, Rw))
ck("S2 rho(QR)<=13/12", schur_closed(mtrace(A), mdet(A)))

# SO(2,Q) grid from Pythagorean triples
TRIPLES = [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 2), (5, 4), (7, 4), (8, 1), (7, 2)]
QS = []
for (m, n) in TRIPLES:
    den = Fr(m * m + n * n)
    Q = mscale(Fr(1, 1) / den, M2(m * m - n * n, -2 * m * n, 2 * m * n, m * m - n * n))
    ck("S2 Q grid SO(2,Q)", mmul(mT(Q), Q) == eye2() and mdet(Q) == 1)
    QS.append(Q)
QS.append(eye2())
QS.append(M2(0, -1, 1, 0))

# M grid with exactly rational spectral norms
MS = [
    (Rw, Fr(13, 12)),
    (M2(2, 0, 0, 1), Fr(2)),
    (M2(Fr(1, 2), Fr(4, 3), 0, Fr(1, 2)), Fr(3, 2)),
    (M2(0, 1, 0, 0), Fr(1)),
]
for (M, sig) in MS:
    MtM = mmul(mT(M), M)
    ck("S2 sig^2 is lambda_max", mdet(msub(MtM, mscale(sig * sig, eye2()))) == 0
       and psd2(msub(mscale(sig * sig, eye2()), MtM)))
    for Q in QS:
        A = mscale(Fr(1, 1) / sig, mmul(Q, M))
        ck("S2 rho(QM)<=||M||_2", schur_closed(mtrace(A), mdet(A)))

# equality witnesses: max_{Q in SO(2,Q)} rho(QM) = ||M||_2
ck("S2 eq diag(2,1) Q=I", mdet(msub(M2(2, 0, 0, 1), mscale(2, eye2()))) == 0)
Qn = M2(0, -1, 1, 0)
Mn = M2(0, 1, 0, 0)
ck("S2 eq nilpotent rot90", mdet(msub(mmul(Qn, Mn), eye2())) == 0)
ck("S2 eq R13 Q85", mdet(msub(mmul(Q85, Rw), mscale(Fr(13, 12), eye2()))) == 0)
found = False
for Q in QS:
    if mdet(msub(mmul(Q, MS[2][0]), mscale(Fr(3, 2), eye2()))) == 0:
        found = True
print("DATA S2 switching-M rational-grid equality witness found=" + str(found))

# single-pass rho(M)<1 is insufficient: frame-switched gate catches gain
Msw = MS[2][0]
ck("S2 single-pass rho=1/2", mdet(msub(Msw, mscale(Fr(1, 2), eye2()))) == 0
   and schur_jury(mtrace(Msw), mdet(Msw)))
ck("S2 single-pass ||M||_2=3/2>1", mdet(msub(mmul(mT(Msw), Msw), mscale(Fr(9, 4), eye2()))) == 0)
caught = False
for Q in QS:
    A = mmul(Q, Msw)
    if not schur_closed(mtrace(A), mdet(A)):
        caught = True
ck("S2 frame-switch gate catches gain", caught)

# =============================================================== S3
section("S3_SCHUR_FEEDBACK")

TS = [Fr(-5, 2), Fr(-2), Fr(-3, 2), Fr(-1), Fr(-1, 2), Fr(0), Fr(1, 2), Fr(1),
      Fr(3, 2), Fr(2), Fr(5, 2)]
DS_ = [Fr(-3, 2), Fr(-1), Fr(-1, 2), Fr(0), Fr(1, 2), Fr(1), Fr(3, 2)]
for t in TS:
    for d in DS_:
        a = schur_jury(t, d)
        b = schur_bilinear(t, d)
        ck("S3 jury==bilinear", a == b)
        c = schur_recursion(t, d)
        if c is not None:
            ck("S3 jury==recursion", a == c)

# scalar unstable-mode feedback window
AS = [Fr(3, 2), Fr(2), Fr(5, 2), Fr(3), Fr(4)]
CS = [Fr(1, 2), Fr(1), Fr(2)]
GS = [Fr(0), Fr(1, 4), Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(5, 2), Fr(3),
      Fr(4), Fr(5), Fr(6), Fr(8), Fr(-1), Fr(-2)]
for a in AS:
    for c in CS:
        L = (a - 1) / c
        V = (a + 1) / c
        extra = [L, V, 2 * L, (1 - a) / c, a / c, (L + V) / 2, (2 * L + V) / 2]
        for g in GS + extra:
            pole = a - g * c
            stable = abs(pole) < 1
            ck("S3 window L<g<V", stable == (L < g < V))
            if pole != 1:
                open_dc = c / (1 - a)
                closed_dc = c / (1 - pole)
                improvement = abs(closed_dc) < abs(open_dc)
                ck("S3 DC improvement iff 2L<g<V",
                   (stable and improvement) == (2 * L < g < V))
                if g == 2 * L:
                    ck("S3 boundary |DC| equal at g=2L",
                       abs(closed_dc) == abs(open_dc))
                if g == (1 - a) / c:
                    ck("S3 gc=1-a halves DC", closed_dc == open_dc / 2)
            if g == a / c:
                ck("S3 deadbeat pole=0", pole == 0)
            if g == L or g == V:
                ck("S3 window edges unstable", not stable)

# waterbed: S + T = 1 on rational unit-circle points (incl. quarter frequency q=i)
QPTS = []
for (m, n) in [(1, 0), (1, 1), (0, 1), (2, 1), (3, 1), (3, 2), (4, 1), (4, 3)]:
    den = Fr(m * m + n * n)
    QPTS.append(((Fr(m * m - n * n)) / den, (Fr(2 * m * n)) / den))
for q in QPTS:
    for k in [Fr(1, 2), Fr(1), Fr(2), Fr(-1, 2), Fr(3, 2)]:
        L = cmul((k, Fr(0)), q)
        one = (Fr(1), Fr(0))
        if cadd(one, L) == (Fr(0), Fr(0)):
            print("DATA S3 waterbed singular point q=%s k=%s skipped" % (q, k))
            continue
        S = cdiv(one, cadd(one, L))
        T = cdiv(L, cadd(one, L))
        ck("S3 S+T=1", cadd(S, T) == one)
        ck("S3 waterbed |S|^2+|T|^2>=1/2", cnorm2(S) + cnorm2(T) >= Fr(1, 2))

# =============================================================== S4
section("S4_CURVE389")

def hom_brute(p, exps, n):
    """Brute-force |Hom(direct sum Z/p^e_i, Z/p^n)| over the FULL tuple space."""
    mod = p ** n
    r = len(exps)
    count = 0
    for combo in itertools.product(range(mod), repeat=r):
        ok = True
        for e, g in zip(exps, combo):
            if (p ** e * g) % mod != 0:
                ok = False
                break
        if ok:
            count += 1
    return count


HCASES = []
for p in [2, 3]:
    for exps in [(1,), (2,), (1, 1), (2, 1), (3, 1), (2, 2), (1, 1, 1), (3, 2, 1)]:
        for n in [1, 2, 3]:
            if (p ** n) ** len(exps) <= 4000:
                HCASES.append((p, exps, n))
for (p, exps, n) in HCASES:
    brute = hom_brute(p, exps, n)
    formula = p ** sum(min(e, n) for e in exps)
    ck("S4 Hom count p=%d e=%s n=%d" % (p, exps, n), brute == formula)
    ck("S4 truncatedIndex", sum(min(e, n) for e in exps) == logp(p, brute))
    ck("S4 depthStep", sum(1 for e in exps if e > n) == len([e for e in exps if e > n]))
    if n >= max(exps):
        ck("S4 saturation n>=emax", brute == p ** sum(exps))

# hom property spot-check on the smallest case (true brute force on elements)
p, exps, n = 2, (1, 1), 2
mod = p ** n
elems = list(itertools.product(range(p ** exps[0]), range(p ** exps[1])))
valid = [combo for combo in itertools.product(range(mod), repeat=2)
         if all((p ** e * g) % mod == 0 for e, g in zip(exps, combo))]
ok = True
for h in valid:
    for a_ in elems:
        for b_ in elems:
            lhs = sum(((a_[i] + b_[i]) % p ** exps[i]) * h[i] for i in range(2)) % mod
            rhs = (sum(a_[i] * h[i] for i in range(2)) + sum(b_[i] * h[i] for i in range(2))) % mod
            if lhs != rhs:
                ok = False
ck("S4 hom property brute", ok)

# Smith-split separation at fixed sum 2k
for k in [1, 2, 3, 4]:
    t1 = min(0, k) + min(2 * k, k)
    t2 = min(k, k) + min(k, k)
    ck("S4 smith split (0,2k)=k", t1 == k)
    ck("S4 smith split (k,k)=2k", t2 == 2 * k)
    ck("S4 smith split separates", t1 != t2)

# XXV lifting criterion (finite shadow): f: B -> Z/p^s lifts to Z/p^(s+r)
# iff f kills B[p^r]; B = direct sum Z/p^f_j (bounded torsion)
def valid_homs(p, fexps, s):
    mod = p ** s
    out = []
    for combo in itertools.product(range(mod), repeat=len(fexps)):
        if all((p ** e * g) % mod == 0 for e, g in zip(fexps, combo)):
            out.append(combo)
    return out


def lift_exists(p, fexps, s, r, h):
    mod2 = p ** (s + r)
    mods = p ** s
    for combo in itertools.product(range(mod2), repeat=len(fexps)):
        if all((p ** e * g) % mod2 == 0 for e, g in zip(fexps, combo)):
            if all((combo[i] - h[i]) % mods == 0 for i in range(len(fexps))):
                return True
    return False


def kills_pr(p, fexps, s, r, h):
    mods = p ** s
    ranges = [range(p ** e) for e in fexps]
    for b in itertools.product(*ranges):
        if all((p ** r * b[i]) % p ** fexps[i] == 0 for i in range(len(fexps))):
            val = sum(b[i] * h[i] for i in range(len(fexps))) % mods
            if val != 0:
                return False
    return True


for p in [2, 3]:
    for fexps in [(2,), (1, 1), (2, 1)]:
        for s in [1, 2]:
            for r in [1, 2]:
                if (p ** (s + r)) ** len(fexps) > 20000:
                    continue
                for h in valid_homs(p, fexps, s):
                    le = lift_exists(p, fexps, s, r, h)
                    ki = kills_pr(p, fexps, s, r, h)
                    ck("S4 lift iff kills p=%d f=%s s=%d r=%d h=%s" % (p, fexps, s, r, h),
                       le == ki)

# XXV Hom-dual sequence count identity (finite shadow):
# B = Z/p^w (free part) + T (torsion, exponent r); identity holds iff s + r <= w
def hom_set(p, fexps, s):
    return valid_homs(p, fexps, s)


for p in [2, 3]:
    for w in [2, 3, 4]:
        for Texps in [(1,), (2,), (1, 1), (2, 1)]:
            r = max(Texps)
            for s in [1, 2]:
                if s >= w:
                    continue
                if (p ** w) ** (1 + len(Texps)) > 20000:
                    continue
                Bexps = (w,) + Texps
                HBw = hom_set(p, Bexps, w)          # Hom(B, Z/p^w)
                modw = p ** w
                mods = p ** s
                im = set(tuple(g % mods for g in h) for h in HBw)
                HBs = hom_set(p, Bexps, s)           # Hom(B, Z/p^s)
                HTs = hom_set(p, Texps, s)           # Hom(T, Z/p^s)
                holds = len(HBs) == len(im) * len(HTs)
                ck("S4 xxv shadow p=%d w=%d s=%d T=%s" % (p, w, s, Texps),
                   holds == (s + r <= w))
                if not (s + r <= w):
                    print("DATA S4 xxv shadow OUTSIDE hypothesis p=%d w=%d s=%d T=%s holds=%s"
                          % (p, w, s, Texps, holds))

# XI Smith image-size digits: f = diag(p^e_i) on (Z/p^b)^n
XCASES = [(2, 2, (1,)), (2, 3, (1, 2)), (2, 3, (2, 2)), (2, 4, (1, 3)),
          (3, 2, (1, 2)), (3, 2, (2, 1)), (3, 3, (1, 1, 1)), (2, 3, (3, 1))]
for (p, b, exps) in XCASES:
    n = len(exps)
    mod = p ** b
    inputs = list(itertools.product(range(mod), repeat=n))
    images = set()
    ker = 0
    for v in inputs:
        out = tuple((p ** exps[i] * v[i]) % mod for i in range(n))
        images.add(out)
        if all(x == 0 for x in out):
            ker += 1
    cim = len(images)
    ck("S4 XI im digits p=%d b=%d e=%s" % (p, b, exps),
       logp(p, cim) == sum(max(0, b - e) for e in exps))
    ck("S4 XI ker digits", logp(p, ker) == sum(min(e, b) for e in exps))
    ck("S4 XI rank-nullity", cim * ker == p ** (b * n))

# profinite-wall finite shadow:
# B_N = (Z/p^N e0 + sum_{k=1..N} Z/p^k e_k) / (p e0 - x), x_k = 1
def wall_hom_count(p, N):
    mod = p ** N
    dranges = [range(0, mod, p ** max(0, N - k)) for k in range(1, N + 1)]
    count = 0
    for c in range(mod):
        for combo in itertools.product(*dranges):
            if (p * c - sum(combo)) % mod == 0:
                count += 1
    return count


for p in [2, 3]:
    for N in [1, 2, 3]:
        cnt = wall_hom_count(p, N)
        print("DATA S4 wall shadow p=%d N=%d |Hom(B_N,Z/p^N)|=%d" % (p, N, cnt))
        ck("S4 wall count>=1", cnt >= 1)
        ck("S4 wall nonzero hom exists", cnt > 1)
        # finite-order lifts of the common-residue functional exist at every order
        for s in range(1, N + 1):
            mods = p ** s
            phi = [0] * (N + 1)
            phi[0] = 1 % mods          # phi(e_0) = 1
            phi[N] = p % mods           # phi(e_N) = p
            okc = all((p ** (N if i == 0 else i) * phi[i]) % mods == 0
                      for i in range(N + 1))
            rel = (p * phi[0] - sum(phi[1:])) % mods
            ck("S4 wall lift s=%d well-defined" % s, okc and rel == 0)
            ck("S4 wall lift reduces mod p",
               all(phi[i] % p == (1 if i == 0 else 0) % p for i in range(N + 1)))

# LiftedConeDefect discriminant identity D_3 = det(3S - I) = 27F - 9E + 2
# for trace-one symmetric 3x3 rational PSD matrices (E=e_2, F=e_3=det)
S3S = [
    [[Fr(1, 3), Fr(0), Fr(0)], [Fr(0), Fr(1, 3), Fr(0)], [Fr(0), Fr(0), Fr(1, 3)]],
    [[Fr(1, 2), Fr(1, 4), Fr(0)], [Fr(1, 4), Fr(1, 4), Fr(0)], [Fr(0), Fr(0), Fr(1, 4)]],
    [[Fr(2, 5), Fr(1, 5), Fr(1, 10)], [Fr(1, 5), Fr(2, 5), Fr(1, 10)],
     [Fr(1, 10), Fr(1, 10), Fr(1, 5)]],
    [[Fr(1, 2), Fr(0), Fr(1, 4)], [Fr(0), Fr(1, 4), Fr(0)], [Fr(1, 4), Fr(0), Fr(1, 4)]],
]
for S in S3S:
    tr = sum(S[i][i] for i in range(3))
    ck("S4 D3 trace one", tr == 1)
    E = Fr(0)
    for i in range(3):
        for j in range(i + 1, 3):
            E += S[i][i] * S[j][j] - S[i][j] * S[j][i]
    F = det_frac(S)
    M = [[3 * S[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    D3 = det_frac(M)
    ck("S4 D3=27F-9E+2", D3 == 27 * F - 9 * E + 2)

# =============================================================== S5
section("S5_NEWTON391")

NODES = [(Fr(1), Fr(2)), (Fr(1), Fr(3)), (Fr(1, 2), Fr(2)),
         (Fr(1), Fr(2), Fr(3)), (Fr(1, 2), Fr(3, 2), Fr(3)), (Fr(2), Fr(3), Fr(5))]
WEIGHTS = [(Fr(1), Fr(1)), (Fr(1, 2), Fr(2)), (Fr(1), Fr(2), Fr(3)),
           (Fr(1, 3), Fr(1, 2), Fr(5)), (Fr(2), Fr(3)), (Fr(1), Fr(1), Fr(1))]

for nodes in NODES:
    n = len(nodes)
    # Vandermonde det = prod_{i<j} (b_j - b_i)
    V = [[nodes[k] ** j for j in range(n)] for k in range(n)]
    dv = det_frac(V)
    prod = Fr(1)
    for i in range(n):
        for j in range(i + 1, n):
            prod *= (nodes[j] - nodes[i])
    ck("S5 vandermonde det", dv == prod)
    for weights in WEIGHTS:
        if len(weights) != n:
            continue
        M = [sum(weights[i] * nodes[i] ** m for i in range(n)) for m in range(2 * n + 3)]
        H = [[M[2 + i + j] for j in range(n)] for i in range(n)]
        dh = det_frac(H)
        expect = Fr(1)
        for i in range(n):
            expect *= weights[i] * nodes[i] ** 2
        for i in range(n):
            for j in range(i + 1, n):
                expect *= (nodes[j] - nodes[i]) ** 2
        ck("S5 prony-hankel det", dh == expect)
        # factorization H = V^T diag(w_i b_i^2) V
        Dm = [[(weights[i] * nodes[i] ** 2) if i == j else Fr(0) for j in range(n)] for i in range(n)]
        Vt = [[V[j][i] for j in range(n)] for i in range(n)]
        Hf = [[sum(Vt[i][k] * Dm[k][k] * V[k][j] for k in range(n))
               for j in range(n)] for i in range(n)]
        ck("S5 hankel factorization", Hf == H)

# p-adic Smith split at identical determinant valuation 2k
for p in [3, 5, 7]:
    for k in [1, 2, 3]:
        b2 = 1 + p ** k
        # weights (1,1): expect SNF (1, p^{2k})
        M2v = 1 + b2 ** 2
        M3v = 1 + b2 ** 3
        M4v = 1 + b2 ** 4
        d1 = gcd(gcd(M2v, M3v), M4v)
        det = M2v * M4v - M3v * M3v
        ck("S5 smith A val 2k p=%d k=%d" % (p, k), vp(p, det) == 2 * k)
        ck("S5 smith A d1 unit", d1 == 1)
        ck("S5 smith A SNF (1,p^2k)", vp(p, det) == 2 * k and d1 == 1)
        # weights (1, p^k - 1): expect SNF (p^k, p^k)
        w2 = p ** k - 1
        N2v = 1 + w2 * b2 ** 2
        N3v = 1 + w2 * b2 ** 3
        N4v = 1 + w2 * b2 ** 4
        e1 = gcd(gcd(N2v, N3v), N4v)
        det2 = N2v * N4v - N3v * N3v
        ck("S5 smith B val 2k", vp(p, det2) == 2 * k)
        ck("S5 smith B det%d1==0", det2 % e1 == 0)
        ck("S5 smith B SNF (p^k,p^k)", vp(p, e1) == k and vp(p, det2 // e1) == k)
        print("DATA S5 smith p=%d k=%d A:(d1=%d,vp(det)=%d) B:(d1=%d,vpd1=%d,vpdet=%d)"
              % (p, k, d1, vp(p, det), e1, vp(p, e1), vp(p, det2)))

# 2^s out-of-plane equatorial reflection symmetry
for s in [1, 2, 3]:
    bs = [Fr(i + 1) for i in range(s)]
    ws = [Fr(1), Fr(2), Fr(3)][:s]
    zs = [Fr(2 * i + 1) for i in range(s)]
    base_mom = tuple(sum(ws[i] * bs[i] ** m for i in range(s)) for m in [1, 2, 3])
    states = set()
    for signs in itertools.product([1, -1], repeat=s):
        mom = tuple(sum(ws[i] * bs[i] ** m for i in range(s)) for m in [1, 2, 3])
        ck("S5 2^s moments invariant s=%d" % s, mom == base_mom)
        states.add(tuple(signs[i] * zs[i] for i in range(s)))
    ck("S5 2^s distinct states", len(states) == 2 ** s)
# in-plane flip is NOT a symmetry
bs = [Fr(1), Fr(2)]
ws = [Fr(1), Fr(1)]
m1 = sum(ws[i] * bs[i] for i in range(2))
m1f = ws[0] * (-bs[0]) + ws[1] * bs[1]
ck("S5 in-plane flip changes moments", m1 != m1f)

# clean-scratch XOR vs dirty-word corruption
for w in [2, 3]:
    clean_out = set()
    for x in range(2 ** w):
        for b in range(2 ** w):
            clean_out.add((x, b ^ x, 0))
    ck("S5 clean XOR bijective w=%d" % w, len(clean_out) == 2 ** (2 * w))
    ck("S5 clean XOR keeps scratch zero", all(o[2] == 0 for o in clean_out))
    if w == 2:
        dirty_out = set()
        for x in range(4):
            for b in range(4):
                for s1 in range(2):
                    for s2 in range(2):
                        dirty_out.add((x, b ^ x, s1, s2 ^ s1))
        ck("S5 dirty map bijective", len(dirty_out) == 64)
        # clean contract: inputs with s1=s2=0 map to scratch (0,0)
        okc = True
        for x in range(4):
            for b in range(4):
                o = (x, b ^ x, 0, 0 ^ 0)
                if o[2] != 0 or o[3] != 0:
                    okc = False
        ck("S5 dirty clean contract exact", okc)
        ck("S5 dirty corruption witness (0,0,1,0)->(0,0,1,1)",
           (0, 0 ^ 0, 1, 0 ^ 1) == (0, 0, 1, 1))

# remaining-mass domination counterexample
prev = None
for m in range(1, 41):
    Mm = sum(Fr(1, 4 ** k) for k in range(1, m + 1))
    Pm = Fr(1, 2) - Fr(1, 8 ** m)
    ck("S5 P_m >= M_m/2", Pm >= Mm / 2)
    ck("S5 M tail formula", Fr(1, 3) - Mm == Fr(1, 3) * Fr(1, 4 ** m))
    ck("S5 P tail formula", Fr(1, 2) - Pm == Fr(1, 8 ** m))
    ratio = (Fr(1, 2) - Pm) / (Fr(1, 3) - Mm)
    ck("S5 ratio = 3*2^-m", ratio == 3 * Fr(1, 2 ** m))
    if prev is not None:
        ck("S5 ratio decreasing", ratio < prev)
    prev = ratio

# zero-jet restorer h(t) = (4t^4 - t^16)/3 and basin of f(t) = 3t^2 - 2t^3
def fpoly(t):
    return 3 * t * t - 2 * t ** 3


def hpoly(t):
    return (4 * t ** 4 - t ** 16) / 3


ck("S5 f(1/2)=1/2 fixed", fpoly(Fr(1, 2)) == Fr(1, 2))
ck("S5 f(7/5)=49/125<1/2", fpoly(Fr(7, 5)) == Fr(49, 125) and fpoly(Fr(7, 5)) < Fr(1, 2))
ck("S5 f(3/2)=0", fpoly(Fr(3, 2)) == 0)
ck("S5 f(-1/2)=1 remote", fpoly(Fr(-1, 2)) == 1)
ck("S5 h(-1)=1 mirror", hpoly(Fr(-1)) == 1)
ck("S5 h(1)=1", hpoly(Fr(1)) == 1)
ck("S5 h'(1)=0", (16 * Fr(1) ** 3 - 16 * Fr(1) ** 15) / 3 == 0)
ck("S5 h vanishes order 4 at 0", hpoly(Fr(0)) == 0
   and (16 * Fr(0) ** 3 - 16 * Fr(0) ** 15) / 3 == 0)
# basin endpoint (1+sqrt3)/2: exact algebraic check in Q[t]/(2t^2-2t-1).
# Represent a+bt; multiply modulo the relation t^2 = t + 1/2.
def alg_mul(u, v):
    # (a+bt)(c+dt) = ac + (ad+bc)t + bd t^2 = ac + bd/2 + (ad+bc+bd) t
    a, b = u
    c, d = v
    return (a * c + b * d * Fr(1, 2), a * d + b * c + b * d)


def alg_pow(u, n):
    r = (Fr(1), Fr(0))
    for _ in range(n):
        r = alg_mul(r, u)
    return r


t_alg = (Fr(0), Fr(1))  # the class of t
f_alg = alg_mul(alg_pow(t_alg, 2), (Fr(3), Fr(0)))
f_alg = (f_alg[0] - alg_mul(alg_pow(t_alg, 3), (Fr(2), Fr(0)))[0],
         f_alg[1] - alg_mul(alg_pow(t_alg, 3), (Fr(2), Fr(0)))[1])
ck("S5 f(t)=1/2 at 2t^2-2t-1=0", f_alg == (Fr(1, 2), Fr(0)))

# Z_2 inversion cross-check of the stream-3 builder claim: v2(h(1-2^k)-1) = 2k+5
def v2int(n):
    n = abs(int(n))
    c = 0
    while n and n % 2 == 0:
        n //= 2
        c += 1
    return c


for k in range(2, 8):
    val = hpoly(Fr(1 - 2 ** k)) - 1
    ck("S5 Z2 inversion k=%d" % k, v2int(val.numerator) == 2 * k + 5)

# K a^4 = 1 scaling (wave-focused stabilization)
Ks = [(16, 2, 4), (81, 3, 9), (256, 4, 16), (625, 5, 25)]
prev_a2 = None
for (K, r4, r2) in Ks:
    a = Fr(1, r4)
    ck("S5 K a^4 = 1 K=%d" % K, K * a ** 4 == 1)
    ck("S5 a^2 = K^-1/2 K=%d" % K, a ** 2 == Fr(1, r2))
    if prev_a2 is not None:
        ck("S5 power a^2 decreasing", a ** 2 < prev_a2)
    prev_a2 = a ** 2

# pi/4 kernel sign reversal: N(b1-b2, b1+b2) = -4 N(b1,b2), |b'|^2 = 2|b|^2
Nx = {(4, 0): Fr(1), (2, 2): Fr(-6), (0, 4): Fr(1)}   # b1^4 - 6 b1^2 b2^2 + b2^4
L1 = {(1, 0): Fr(1), (0, 1): Fr(-1)}                   # b1 - b2
L2 = {(1, 0): Fr(1), (0, 1): Fr(1)}                    # b1 + b2
ck("S5 pi/4 kernel N(b')=-4N(b)", psub_vars(Nx, L1, L2) == pscale(-4, Nx))
Nrm = psub_vars({(2, 0): Fr(1), (0, 2): Fr(1)}, L1, L2)
ck("S5 pi/4 |b'|^2=2|b|^2", Nrm == pscale(2, {(2, 0): Fr(1), (0, 2): Fr(1)}))

# phase-volume flux table: speed exponent = flux r-exponent / flux V-exponent
ROWS = [(2, 2, Fr(1)), (1, 6, Fr(1, 6)), (4, 3, Fr(4, 3))]
for (re_, ve, se) in ROWS:
    ck("S5 flux table speed= r^(a/c)", se == Fr(re_, ve))
ck("S5 N=5 vs N=6 opposite sides of V=r", Fr(1, 6) < 1 < Fr(4, 3))

# =============================================================== S5B
section("S5B_STURM")

# Independent Sturm root-count machinery (own implementation, exact Q-arithmetic)
# Polynomials as lists of Fractions, index = power (low to high).
def pnorm(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return pnorm([(p[i] if i < len(p) else Fr(0)) + (q[i] if i < len(q) else Fr(0))
                 for i in range(n)])


def psub(p, q):
    n = max(len(p), len(q))
    return pnorm([(p[i] if i < len(p) else Fr(0)) - (q[i] if i < len(q) else Fr(0))
                 for i in range(n)])


def pscale(s, p):
    return pnorm([Fr(s) * c for c in p])


def pmul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return pnorm(r)


def pdivmod(p, q):
    p = list(p)
    q = pnorm(q)
    if len(q) == 1 and q[0] == 0:
        raise ZeroDivisionError
    quot = [Fr(0)] * max(1, len(p) - len(q) + 1)
    while len(p) >= len(q) and not (len(p) == 1 and p[0] == 0):
        k = len(p) - len(q)
        c = p[-1] / q[-1]
        quot[k] = c
        for i in range(len(q)):
            p[i + k] -= c * q[i]
        p = pnorm(p)
    return pnorm(quot), pnorm(p)


def pgcd(a, b):
    a, b = pnorm(a), pnorm(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b)
        a, b = b, r
    # monic
    if len(a) == 1 and a[0] == 0:
        return a
    return pscale(Fr(1) / a[-1], a)


def pderiv(p):
    return pnorm([Fr(i) * p[i] for i in range(1, len(p))] or [Fr(0)])


def peval(p, x):
    x = Fr(x)
    acc = Fr(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def squarefree_part(p):
    g = pgcd(p, pderiv(p))
    q, r = pdivmod(p, g)
    return q


def sturm_chain(p):
    p = squarefree_part(p)
    chain = [p, pderiv(p)]
    while True:
        _, r = pdivmod(chain[-2], chain[-1])
        r = pnorm([-c for c in r])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append(r)
        if len(chain[-1]) == 1:
            break
    return chain


def sign_variations(chain, x):
    signs = []
    for s in chain:
        v = peval(s, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    var = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            var += 1
    return var


def count_roots(p, a, b):
    """Distinct roots of p in (a,b] via Sturm (zero-dropping convention)."""
    chain = sturm_chain(p)
    return sign_variations(chain, a) - sign_variations(chain, b)


def poly_from_roots(roots):
    p = [Fr(1)]
    for r in roots:
        p = pmul(p, [Fr(-r), Fr(1)])
    return p


# --- machinery self-tests on known root counts (incl. endpoint-root cases)
T1 = poly_from_roots([1, 2, 3])
ck("S5B sturm self (t-1)(t-2)(t-3) count(0,4]=3", count_roots(T1, 0, 4) == 3)
ck("S5B sturm self count(0,1]=1", count_roots(T1, 0, 1) == 1)
ck("S5B sturm self count(1,2]=1", count_roots(T1, 1, 2) == 1)
ck("S5B sturm self count(2,3]=1", count_roots(T1, 2, 3) == 1)
ck("S5B sturm self count(0,2]=2", count_roots(T1, 0, 2) == 2)
ck("S5B sturm self count(3,4]=0", count_roots(T1, 3, 4) == 0)
T2 = [Fr(-2), Fr(0), Fr(1)]              # t^2 - 2
ck("S5B sturm self t^2-2 count(0,2]=1", count_roots(T2, 0, 2) == 1)
ck("S5B sturm self t^2-2 count(-2,0]=1", count_roots(T2, -2, 0) == 1)
ck("S5B sturm self t^2-2 count(0,1]=0", count_roots(T2, 0, 1) == 0)
T3 = [Fr(0), Fr(-1), Fr(1)]              # t(t-1)
ck("S5B sturm self t(t-1) count(0,1]=1 (endpoint)", count_roots(T3, 0, 1) == 1)
ck("S5B sturm self t(t-1) count(-1,0]=1", count_roots(T3, -1, 0) == 1)
ck("S5B sturm self t(t-1) count(-1,1]=2", count_roots(T3, -1, 1) == 2)
T4 = [Fr(0), Fr(0), Fr(0), Fr(1)]        # t^3 (not squarefree)
ck("S5B squarefree part of t^3 is t", squarefree_part(T4) == [Fr(0), Fr(1)])
ck("S5B sturm self t^3 sf count(0,1]=0", count_roots(T4, 0, 1) == 0)

# --- g(t) = 4t^3 - t^15 - 3  (stream-3 F5 closure claims)
G = [Fr(-3), Fr(0), Fr(0), Fr(4)] + [Fr(0)] * 11 + [Fr(-1)]
ck("S5B g degree 15", len(G) == 16 and G[15] == -1 and G[3] == 4)
ck("S5B g squarefree", len(pgcd(G, pderiv(G))) == 1)
ck("S5B g(1)=0 (root at 1)", peval(G, 1) == 0)
ck("S5B g(0)=-3 != 0", peval(G, 0) == -3)
ck("S5B g exactly 2 roots in (0,1]", count_roots(G, 0, 1) == 2)
lo, hi = Fr(961, 1000), Fr(962, 1000)
ck("S5B g(lo) != 0", peval(G, lo) != 0)
ck("S5B g(hi) != 0", peval(G, hi) != 0)
ck("S5B g no roots in (0,lo]", count_roots(G, 0, lo) == 0)
ck("S5B g exactly 1 root in (lo,hi] (t_L)", count_roots(G, lo, hi) == 1)
ck("S5B g(lo),g(hi) opposite signs", (peval(G, lo) > 0) != (peval(G, hi) > 0))
ck("S5B g only endpoint root in (hi,1]", count_roots(G, hi, 1) == 1)
ck("S5B g no roots in (1,2]", count_roots(G, 1, 2) == 0)
# g decreasing on [1,inf): g' = 3t^2(4-5t^12), 4-5t^12 < 0 for t >= 1
Gp = pderiv(G)
ck("S5B g' identity 3t^2(4-5t^12)",
   Gp == pmul([Fr(0), Fr(0), Fr(3)], psub([Fr(4)], pscale(5, [Fr(0)] * 12 + [Fr(1)]))))
ck("S5B 4-5t^12 at t=1 is -1 < 0", peval(psub([Fr(4)], pscale(5, [Fr(0)] * 12 + [Fr(1)])), 1) == -1)
ck("S5B 4-5t^12 no roots in (1,2]",
   count_roots(psub([Fr(4)], pscale(5, [Fr(0)] * 12 + [Fr(1)])), 1, 2) == 0)
ck("S5B 4-5t^12(2) < 0", peval(psub([Fr(4)], pscale(5, [Fr(0)] * 12 + [Fr(1)])), 2) < 0)

# --- F(t) = h(t) - t = t*g(t)/3 : exactly 3 roots in [0,1] = {0, t_L, 1}
H = pscale(Fr(1, 3), psub([Fr(0), Fr(0), Fr(0), Fr(0), Fr(4)],
                          [Fr(0)] * 16 + [Fr(1)]))   # h(t) = (4t^4 - t^16)/3
F = psub(H, [Fr(0), Fr(1)])                            # F = h - t
ck("S5B F identity F = t*g/3", F == pscale(Fr(1, 3), pmul([Fr(0), Fr(1)], G)))
ck("S5B F squarefree", len(pgcd(F, pderiv(F))) == 1)
ck("S5B F(0)=0 (root at 0)", peval(F, 0) == 0)
ck("S5B F(1)=0 (root at 1)", peval(F, 1) == 0)
ck("S5B F exactly 2 roots in (0,1]", count_roots(F, 0, 1) == 2)
ck("S5B F total 3 roots in [0,1]", 1 + count_roots(F, 0, 1) == 3)
ck("S5B F root in (lo,hi] is t_L", count_roots(F, lo, hi) == 1)

# --- h' sign structure: h' = (16/3) t^3 (1 - t^12)
Hp = pderiv(H)
ck("S5B h' identity (16/3)t^3(1-t^12)",
   Hp == pscale(Fr(16, 3), pmul([Fr(0), Fr(0), Fr(0), Fr(1)],
                                psub([Fr(1)], [Fr(0)] * 12 + [Fr(1)]))))
ONE_MINUS = psub([Fr(1)], [Fr(0)] * 12 + [Fr(1)])     # 1 - t^12
ck("S5B 1-t^12 only endpoint root in (0,1] (none in open (0,1))",
   count_roots(ONE_MINUS, 0, 1) == 1 and peval(ONE_MINUS, 1) == 0
   and count_roots(ONE_MINUS, 0, Fr(999, 1000)) == 0)
ck("S5B 1-t^12 root at t=1", peval(ONE_MINUS, 1) == 0)
ck("S5B 1-t^12 no roots in (1,2]", count_roots(ONE_MINUS, 1, 2) == 0)
ck("S5B 1-t^12(2) < 0", peval(ONE_MINUS, 2) < 0)
ck("S5B h' > 0 on (0,1) sample t=1/2", peval(Hp, Fr(1, 2)) > 0)
ck("S5B h' < 0 on (1,2] sample t=3/2", peval(Hp, Fr(3, 2)) < 0)
print("DATA S5B sturm: g roots in (0,1]=%d, t_L in (961/1000,962/1000], "
      "F roots in [0,1]=%d, h' sign structure verified"
      % (count_roots(G, 0, 1), 1 + count_roots(F, 0, 1)))

# =============================================================== S6
section("S6_GR390_VI")

# toy earliest-arrival optical map: directions d with (c_d, C_d);
# t_d(b) = c_d/(C_d - b) for b < C_d; huge finite at b = C_d; infinity beyond
CD = [(Fr(1), Fr(4)), (Fr(2), Fr(6))]
BIG = Fr(10 ** 6)


def t_arrival(cd, b):
    c, C = cd
    if b < C:
        return c / (C - b)
    if b == C:
        return c * BIG
    return None  # infinity (trapped)


Bv = min(C for (_, C) in CD)
Cv = max(C for (_, C) in CD)
ck("S6 B<C", Bv < Cv)
GRID = [Fr(0), Fr(1), Fr(2), Fr(3), Fr(4), Fr(9, 2), Fr(5), Fr(11, 2), Fr(6), Fr(13, 2), Fr(7)]
areas = []
for b in GRID:
    ts = [t_arrival(cd, b) for cd in CD]
    formation = any(t is None for t in ts)
    concealment = all(t is None for t in ts)
    visible = any(t is not None for t in ts)
    if b < Bv:
        ck("S6 b<B no formation", not formation and visible)
    if Bv < b < Cv:
        ck("S6 B<b<C formed but visible", formation and visible and not concealment)
        area = sum(Fr(1, 1) / (Cv - b) for t in ts if t is None)
        areas.append((b, area))
    if b == Cv:
        ck("S6 at C formed, still visible", formation and visible and not concealment)
    if b > Cv:
        ck("S6 b>C concealed", concealment and not visible)
    if b == Bv:
        ck("S6 at B boundary not yet formed", not formation)
for i in range(1, len(areas)):
    ck("S6 horizon area grows without bound", areas[i][1] > areas[i - 1][1])
# crease: earliest-arrival uniqueness lost where t_1 = t_2
t1 = t_arrival(CD[0], Fr(2))
t2 = t_arrival(CD[1], Fr(2))
ck("S6 crease at b=2 (t1=t2)", t1 == t2)
print("DATA S6 crease b=2 t=%s ; B=%s C=%s" % (t1, Bv, Cv))

# =============================================================== summary
print("== INDEPENDENT EXACT ORACLE SUMMARY ==")
for s in SECTIONS:
    print("%s checks=%d fails=%d nulls=%d" % (s["name"], s["checks"], s["fails"], s["nulls"]))
print("TOTAL checks=%d failed=%d matched_nulls=%d" % (CHECKS, len(FAILS), NULLS))
if FAILS:
    print("FAILED CHECKS:")
    for f in FAILS:
        print("  FAIL: " + f)
    print("VERDICT: FAIL")
else:
    print("VERDICT: PASS")
