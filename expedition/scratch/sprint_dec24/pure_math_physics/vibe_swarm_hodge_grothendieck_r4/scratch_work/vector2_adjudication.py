"""V2 adjudication recheck for board seq 52 items. Fresh code, pure stdlib.

Part 1: independent direct scan confirmation of the 2C R1 thresholds
        (70 / 10 / 524 / 101, both-pass 70 / 524) under the stated
        definitions (shifted Pascal background, all 2x2 minors + log
        concavity strict, R1 = Hdg_1 and PD).
Part 2: 2B minimal countermodel under the NON-VACUOUS constraint
        (phi non-scalar, q > 1, q_G > 1): is det G = -1 achievable?
        Exhaustive over phi boxes; canonical minimal datum search.
Part 3: demonstrate that scalar phi = 2I makes the similitude conditions
        vacuous (q = 4 for every matrix), explaining the adversary box
        result det G = -1 / -8.
Part 4: bridge enumeration counts under stated definitions.
"""

from fractions import Fraction
from math import comb


def check(cond, msg):
    if not cond:
        raise ValueError("check failed: " + msg)


def frec(x):
    f = Fraction(x)
    check(f != 0, "reciprocal of zero")
    return Fraction(f.denominator, f.numerator)


def fdiv(a, b):
    return Fraction(a) * frec(b)


def matmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]


def matT(A):
    return [list(r) for r in zip(*A)]


def matscale(A, s):
    return [[x * s for x in row] for row in A]


def mateq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A))
               for j in range(len(A[0])))


def det_frac(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det = det * pv
        for r in range(col + 1, n):
            factor = fdiv(A[r][col], pv)
            for c in range(col, n):
                A[r][c] = A[r][c] - factor * A[col][c]
    return det


def is_pd(M):
    n = len(M)
    for k in range(1, n + 1):
        if det_frac([row[:k] for row in M[:k]]) <= 0:
            return False
    return True


def similitude_q(phi, M):
    L = matmul(matT(phi), matmul(M, phi))
    q = None
    for i in range(len(M)):
        for j in range(len(M)):
            if M[i][j] != 0:
                qq = fdiv(L[i][j], M[i][j])
                if q is None:
                    q = qq
                elif q != qq:
                    return None
            else:
                if L[i][j] != 0:
                    return None
    if q is None:
        return None
    if not mateq(L, matscale(M, q)):
        return None
    return q


def rational_eigs(phi):
    t = phi[0][0] + phi[1][1]
    d = phi[0][0] * phi[1][1] - phi[0][1] * phi[1][0]
    disc = t * t - 4 * d
    if disc < 0:
        return []
    from math import isqrt
    tn = disc.numerator
    td = disc.denominator
    rn = isqrt(tn)
    rd = isqrt(td)
    if rn * rn != tn or rd * rd != td:
        return []
    return [fdiv(t + s * Fraction(rn, rd), 2) for s in (1, -1)]


# ---------------- Part 1: 2C direct scan ----------------

def tp_mul(P, Q):
    R = {}
    for (i, j), a in P.items():
        for (s, t), b in Q.items():
            key = (i + s, j + t)
            R[key] = R.get(key, 0) + a * b
    return {k: v for k, v in R.items() if v != 0}


def build_G(S):
    G = {(0, 0): 1}
    for f in [{(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): -1},
              {(0, 0): 1, (1, 1): -1},
              {(2, 0): 1, (1, 1): -2, (0, 2): 1}]:
        G = tp_mul(G, f)
    for s in S:
        G = tp_mul(G, {(0, 0): 1, (s, 1): -1})
        G = tp_mul(G, {(0, 0): 1, (1, s): -1})
    return G


def table_of(G):
    w = max(max(i, j) for (i, j) in G)
    T = [[0] * (w + 1) for _ in range(w + 1)]
    for (i, j), v in G.items():
        T[i][j] = v
    return T


def split_pm(T):
    n = len(T)
    return ([[max(T[i][j], 0) for j in range(n)] for i in range(n)],
            [[max(-T[i][j], 0) for j in range(n)] for i in range(n)])


def hdg1_min(T):
    n = len(T)
    mm = None
    for i in range(n):
        for k in range(i + 1, n):
            for j in range(n):
                for l in range(j + 1, n):
                    d = T[i][j] * T[k][l] - T[i][l] * T[k][j]
                    if mm is None or d < mm:
                        mm = d
    ml = None
    for i in range(n):
        for j in range(1, n - 1):
            g = T[i][j] * T[i][j] - T[i][j - 1] * T[i][j + 1]
            if ml is None or g < ml:
                ml = g
    for j in range(n):
        for i in range(1, n - 1):
            g = T[i][j] * T[i][j] - T[i - 1][j] * T[i + 1][j]
            if ml is None or g < ml:
                ml = g
    return mm, ml


def part1():
    print("== Part 1: independent direct 2C R1 scan (fresh code) ==")
    for (name, S) in (("empty", []), ("s2", [2])):
        G = build_G(S)
        T = table_of(G)
        n = len(T)
        Ap, Am = split_pm(T)
        M = [[comb(i + j + 2, i + 1) for j in range(n)] for i in range(n)]
        first = {}
        for (lbl, A) in (("A+", Ap), ("A-", Am)):
            fh = None
            fr1 = None
            for b in range(0, 601):
                Tb = [[b * M[i][j] + A[i][j] for j in range(n)]
                      for i in range(n)]
                mm, ml = hdg1_min(Tb)
                h1 = (mm > 0 and ml > 0)
                if h1 and fh is None:
                    fh = b
                if h1 and is_pd(Tb) and fr1 is None:
                    fr1 = b
            first[lbl] = (fh, fr1)
            print("  %s %s: first Hdg_1 pass b=%s, first R1 pass b=%s"
                  % (name, lbl, fh, fr1))
        both = None
        for b in range(0, 601):
            ok = True
            for A in (Ap, Am):
                Tb = [[b * M[i][j] + A[i][j] for j in range(n)]
                      for i in range(n)]
                mm, ml = hdg1_min(Tb)
                if not (mm > 0 and ml > 0 and is_pd(Tb)):
                    ok = False
                    break
            if ok:
                both = b
                break
        print("  %s: first BOTH-pass b=%s" % (name, both))
        # separation window check: between min and max of the two R1 starts
        lo = min(first["A+"][1], first["A-"][1])
        hi = max(first["A+"][1], first["A-"][1])
        win = []
        for b in range(lo, hi):
            res = []
            for A in (Ap, Am):
                Tb = [[b * M[i][j] + A[i][j] for j in range(n)]
                      for i in range(n)]
                mm, ml = hdg1_min(Tb)
                res.append(mm > 0 and ml > 0 and is_pd(Tb))
            if res[0] != res[1]:
                win.append((b, res))
        print("  %s: separation window size=%d first=%s last=%s"
              % (name, len(win), win[0] if win else None,
                 win[-1] if win else None))


# ---------------- Part 2: 2B non-scalar minimal search ----------------

def pd_family(rng):
    fam = []
    for a in rng:
        for b in rng:
            for c in rng:
                M = [[Fraction(a), Fraction(b)], [Fraction(b), Fraction(c)]]
                if is_pd(M):
                    fam.append(((a, b, c), M))
    return fam


def datum_exists(G, phis, Qs, CFs, qmin):
    """Find any full datum for G with non-scalar phi, q > qmin, q_G > qmin."""
    Gf = [[Fraction(x) for x in row] for row in G]
    for (pI, phi) in phis:
        qG = similitude_q(phi, Gf)
        if qG is None or qG <= qmin:
            continue
        for (qI, Qm) in Qs:
            q = similitude_q(phi, Qm)
            if q is None or q <= qmin:
                continue
            for (cI, CF) in CFs:
                if mateq(matmul(phi, CF), matmul(CF, phi)):
                    return (pI, phi, qI, Qm, q, cI, CF, qG)
    return None


def part2():
    print("== Part 2: 2B minimal countermodel, non-scalar phi, q>1 ==")
    Qs = pd_family(range(-3, 4))
    CFs = pd_family(range(-3, 4))
    print("  PD family size (entries in [-3,3]):", len(Qs))
    phis = []
    for p11 in range(-3, 4):
        for p12 in range(-3, 4):
            for p21 in range(-3, 4):
                for p22 in range(-3, 4):
                    if p11 == p22 and p12 == 0 and p21 == 0:
                        continue
                    phis.append(((p11, p12, p21, p22),
                                 [[Fraction(p11), Fraction(p12)],
                                  [Fraction(p21), Fraction(p22)]]))
    print("  non-scalar phi count (entries in [-3,3]):", len(phis))
    # det = -1 regulator grams with positive diagonal in [-3,3]
    detm1 = []
    for a in range(1, 4):
        for b in range(-3, 4):
            for c in range(1, 4):
                if a * c - b * b == -1:
                    detm1.append(((a, b, c),
                                  [[Fraction(a), Fraction(b)],
                                   [Fraction(b), Fraction(c)]]))
    print("  det=-1 positive-diagonal G in box:", [g[0] for g in detm1])
    for (gI, G) in detm1:
        d = datum_exists(G, phis, Qs, CFs, 1)
        print("  det=-1 G=%s: non-scalar datum with q>1 exists: %s"
              % (gI, d is not None))
        if d:
            print("    datum:", d[0], d[2], d[4], d[6], "q=", d[4], "qG=", d[7])
    # canonical minimal search ordered by (max entry, |det G|)
    cands = []
    for a in range(1, 4):
        for b in range(-3, 4):
            for c in range(1, 4):
                d = a * c - b * b
                if d < 0:
                    key = (max(abs(a), abs(b), abs(c)), abs(d), a + c)
                    cands.append((key, (a, b, c),
                                  [[Fraction(a), Fraction(b)],
                                   [Fraction(b), Fraction(c)]]))
    cands.sort(key=lambda x: x[0])
    print("  candidate G count:", len(cands), "first keys:",
          [c[0] for c in cands[:6]])
    found = None
    for (key, gI, G) in cands:
        d = datum_exists(G, phis, Qs, CFs, 1)
        if d:
            found = (key, gI, d)
            break
    if found:
        (key, gI, d) = found
        print("  CANONICAL MINIMAL datum: key=%s G=%s" % (key, gI))
        print("    phi=%s q=%s q_G=%s" % (d[0], d[4], d[7]))
        print("    Q=%s C_F=%s" % (d[2], d[5]))
        Gf = [[Fraction(x) for x in row] for row in
              [[gI[0], gI[1]], [gI[1], gI[2]]]]
        check(det_frac(Gf) < 0, "minimal G not indefinite")
        check(Gf[0][0] > 0 and Gf[1][1] > 0, "block signs")
        lams = rational_eigs(d[1])
        print("    phi rational eigenvalues:", [str(x) for x in lams],
              "squares:", [str(x * x) for x in lams], "q =", d[4])
        for lam in lams:
            check(lam * lam == d[4], "bridge conclusion on minimal datum")
    else:
        print("  no datum found in box")


# ---------------- Part 3: scalar phi vacuity ----------------

def part3():
    print("== Part 3: scalar phi = 2I makes conditions vacuous ==")
    phi = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]
    for M in ([[Fraction(1), Fraction(-2)], [Fraction(-2), Fraction(3)]],
              [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(2)]],
              [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]]):
        q = similitude_q(phi, M)
        print("  phi=2I on M=%s gives q=%s (vacuous: 4M for every M)"
              % ([[str(x) for x in row] for row in M], q))
        check(q == 4, "scalar phi similitude not 4")
    G = [[Fraction(1), Fraction(-2)], [Fraction(-2), Fraction(3)]]
    print("  adversary box example G=[[1,-2],[-2,3]] det=%s with phi=2I: q_G=%s"
          % (det_frac(G), similitude_q(phi, G)))
    check(det_frac(G) == -1, "adversary G det")


# ---------------- Part 4: bridge counts ----------------

def part4():
    print("== Part 4: bridge enumeration counts under stated definitions ==")
    Qs5 = [[[2, 1], [1, 2]], [[1, 0], [0, 1]], [[3, 1], [1, 3]],
           [[2, 0], [0, 3]], [[5, 2], [2, 1]]]
    cnt = 0
    for Q in Qs5:
        Qf = [[Fraction(x) for x in row] for row in Q]
        for p11 in range(-2, 3):
            for p12 in range(-2, 3):
                for p21 in range(-2, 3):
                    for p22 in range(-2, 3):
                        phi = [[Fraction(p11), Fraction(p12)],
                               [Fraction(p21), Fraction(p22)]]
                        q = similitude_q(phi, Qf)
                        if q is None or q <= 0:
                            continue
                        for lam in rational_eigs(phi):
                            check(lam * lam == q, "bridge lemma violated")
                        cnt += 1
    print("  exhaustive phi in [-2,2]^4 x 5 fixed Q: %d pairs (V2 claimed 108)"
          % cnt)
    Qfam = pd_family(range(-2, 3))
    cnt2 = 0
    for (qI, Qm) in Qfam:
        for p11 in range(-2, 3):
            for p12 in range(-2, 3):
                for p21 in range(-2, 3):
                    for p22 in range(-2, 3):
                        phi = [[Fraction(p11), Fraction(p12)],
                               [Fraction(p21), Fraction(p22)]]
                        q = similitude_q(phi, Qm)
                        if q is None or q <= 0:
                            continue
                        for lam in rational_eigs(phi):
                            check(lam * lam == q, "bridge lemma violated")
                        cnt2 += 1
    print("  exhaustive phi in [-2,2]^4 x PD family [-2,2] (%d Q's): %d pairs"
          % (len(Qfam), cnt2))
    print("  (adversary 101 came from a seeded RANDOM sample of 400 phi per Q,"
          " not an exhaustive enumeration)")


def main():
    part1()
    part2()
    part3()
    part4()
    print("ADJUDICATION RECHECK COMPLETE")


main()
