#!/usr/bin/env python3
"""vector1_selfattack.py — proactive self-attack addendum for VECTOR1 (Round 2).
NEW file; sealed deliverables (VECTOR1_MOTIVES_POSITIVITY.md sha 7007710a...,
vector1_oracle.py sha a0f3a1d4...) are NOT modified (hash-drift discipline, seq 72).

Pre-empts likely oracle attack lines:
  SA1  V1.T1 at witness level: h(x,y)=S(Cx,ybar) Hermitian definiteness on H^{1,0}
       computed DIRECTLY over Q(i) (not just inertia of Q_S on V_R).
  SA2  Strike-3 rank J_D = 29 at a SECOND seeded generic point (not only T1).
  SA3  Independent charpoly via direct det(xI - M) polynomial determinant
       (permutation expansion) vs the oracle's Faddeev-LeVerrier, for W3/W4/W5.
Stdlib only, int+Fraction, zero floats, fail-closed checks."""
import sys
from fractions import Fraction
from itertools import permutations
sys.path.insert(0, '.')

HALF = Fraction(1, 2)
CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise ValueError("FAIL: " + name)


# ---- import sealed oracle machinery read-only (no modification) ----
import vector1_oracle as O          # groups A-D machinery, J4, S_A, S_B, ci_* helpers
import explore_strike3 as E          # J3(O) ops (module-level prints guarded)
import rank_strike3 as R             # jacobian, rank_frac, coords, uncoords, dataset_full

# ============================================================ SA1: h on H^{1,0} over Q(i)
def ci_conj(a):
    return (a[0], -a[1])


def herm_matrix(S, J, basis_qi):
    """M_ab = h(e_a, e_b) = S(J e_a, conj(e_b)) over Q(i); S,J real matrices."""
    n = len(basis_qi)
    M = [[None] * n for _ in range(n)]
    ZERO = (Fraction(0), Fraction(0))
    for a in range(n):
        # Ja = J * e_a as a Q(i) vector (J real)
        Ja = []
        for i in range(4):
            acc = ZERO
            for j in range(4):
                acc = O.ci_add(acc, O.ci_scale(J[i][j], basis_qi[a][j]))
            Ja.append(acc)
        for b in range(n):
            cb = [ci_conj(x) for x in basis_qi[b]]
            acc = ZERO
            for i in range(4):
                for j in range(4):
                    if S[i][j] != 0:
                        term = O.ci_mul(Ja[i], cb[j])
                        acc = O.ci_add(acc, O.ci_scale(S[i][j], term))
            M[a][b] = acc
    return M


def hermLeadingMinors(M):
    """Leading principal minors of a Hermitian Q(i) matrix (must be real)."""
    out = []
    for k in range(1, len(M) + 1):
        sub = [[M[i][j] for j in range(k)] for i in range(k)]
        d = ci_det(sub)
        check("hermitian minor real", d[1] == 0)
        out.append(d[0])
    return out


def ci_det(M):
    n = len(M)
    total = (Fraction(0), Fraction(0))
    for p in permutations(range(n)):
        sign = 1
        # count inversions
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        if inv % 2:
            sign = -1
        prod = (Fraction(sign), Fraction(0))
        for i in range(n):
            prod = O.ci_mul(prod, M[i][p[i]])
        total = O.ci_add(total, prod)
    return total


def sa1():
    # H^{1,0} = ker(J - iI) over Q(i)^4; for J = J0 (+) J0 a basis is
    # e1 = (1, -i, 0, 0), e2 = (0, 0, 1, -i)  (J0(1,-i) = (i,1) = i(1,-i)).
    I = (Fraction(0), Fraction(1))
    NI = (Fraction(0), Fraction(-1))
    ONE = (Fraction(1), Fraction(0))
    ZERO = (Fraction(0), Fraction(0))
    e1 = [ONE, NI, ZERO, ZERO]
    e2 = [ZERO, ZERO, ONE, NI]
    bas = [e1, e2]
    # verify these really span ker(J - iI): J e = i e
    for e in bas:
        Je = [sum(O.J4[i][j] * e[j][0] for j in range(4)) for i in range(4)]  # real part
        # full Q(i) product:
        Jef = []
        for i in range(4):
            acc = ZERO
            for j in range(4):
                acc = O.ci_add(acc, O.ci_scale(O.J4[i][j], e[j]))
            Jef.append(acc)
        check("SA1: basis vector in +i eigenspace",
              all(O.ci_sub(Jef[i], O.ci_mul(I, e[i])) == ZERO for i in range(4)))
    # h on H^{1,0} for S_B (polarized witness): expect positive definite Hermitian
    MB = herm_matrix(O.S_B, O.J4, bas)
    # Hermitian symmetry: M_ab = conj(M_ba)
    check("SA1: h Hermitian (S_B)",
          all(MB[a][b] == ci_conj(MB[b][a]) for a in range(2) for b in range(2)))
    minsB = hermLeadingMinors(MB)
    check("SA1: h positive definite on H^{1,0} for S_B (minors > 0)",
          all(m > 0 for m in minsB))
    # h on H^{1,0} for S_A (unpolarized witness): expect INDEFINITE (det < 0)
    MA = herm_matrix(O.S_A, O.J4, bas)
    check("SA1: h Hermitian (S_A)",
          all(MA[a][b] == ci_conj(MA[b][a]) for a in range(2) for b in range(2)))
    minsA = hermLeadingMinors(MA)
    check("SA1: h indefinite on H^{1,0} for S_A (det < 0)", minsA[-1] < 0)
    # cross-check: h(w,w) = Q_S(w,w) on real points, via two independent routes
    w = [Fraction(1), Fraction(2), Fraction(3), Fraction(1)]
    Jw = [sum(O.J4[i][j] * w[j] for j in range(4)) for i in range(4)]
    # route 1 (direct Fractions): Q_S(w,w) = S(Jw, w)
    q_direct = O.bilinear(O.S_B, Jw, w)
    # route 2 (Q(i) arithmetic): h(w,w) = S(Jw, conj(w)) with w real
    ZERO = (Fraction(0), Fraction(0))
    wq = [(x, Fraction(0)) for x in w]
    Jwq = []
    for i in range(4):
        acc = ZERO
        for j in range(4):
            acc = O.ci_add(acc, O.ci_scale(O.J4[i][j], wq[j]))
        Jwq.append(acc)
    acc = ZERO
    for i in range(4):
        for j in range(4):
            if O.S_B[i][j] != 0:
                acc = O.ci_add(acc, O.ci_scale(O.S_B[i][j], O.ci_mul(Jwq[i], ci_conj(wq[j]))))
    check("SA1: h(w,w) = Q_S(w,w) on real points (two independent routes)",
          acc == (q_direct, Fraction(0)))


# ============================================================ SA2: rank at second generic point
def sa2():
    import random
    rng = random.Random(20261231)

    def rnd():
        return E.mk([Fraction(rng.randint(-1, 1)) for _ in range(3)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)])
    A, B, C = rnd(), rnd(), rnd()
    p = R.coords(A, B, C)
    J = R.jacobian(p, R.dataset_full, 6)
    r = R.rank_frac(J)
    check("SA2: rank J_D = 29 at second seeded generic point", r == 29)
    Jq = R.jacobian(p, lambda A, B, C: (E.Q8(A, B, C),), 9)
    check("SA2: dQ8 in row span at second generic point (rank stays 29)",
          R.rank_frac(J + [Jq[0]]) == 29)


# ============================================================ SA3: independent charpoly
def poly_det_xI_minus(M):
    """det(xI - M) by permutation expansion with polynomial entries (low-to-high)."""
    n = len(M)
    # entry (i,j): x*delta_ij - M_ij  -> polynomial [ -M_ij, delta_ij ]
    def entry(i, j):
        return [-M[i][j], Fraction(1 if i == j else 0)]
    total = [Fraction(0)] * (n + 1)
    for p in permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        sign = Fraction(-1 if inv % 2 else 1)
        prod = [Fraction(1)]
        for i in range(n):
            prod = O.poly_mul(prod, entry(i, p[i]))
        for k, c in enumerate(prod):
            total[k] += sign * c
    return total


def sa3():
    phi = [[Fraction(x) for x in r] for r in
           [[Fraction(5, 3), 0, Fraction(4, 3), 0],
            [0, Fraction(5, 3), 0, Fraction(4, 3)],
            [Fraction(4, 3), 0, Fraction(5, 3), 0],
            [0, Fraction(4, 3), 0, Fraction(5, 3)]]]
    phiB = [[Fraction(x) for x in r] for r in
            [[Fraction(3, 5), 0, Fraction(4, 5), 0],
             [0, Fraction(3, 5), 0, Fraction(4, 5)],
             [Fraction(-4, 5), 0, Fraction(3, 5), 0],
             [0, Fraction(-4, 5), 0, Fraction(3, 5)]]]
    phiN = [[Fraction(2), 0, 0, 0], [0, Fraction(1, 2), 0, 0],
            [0, 0, Fraction(1), 0], [0, 0, 0, Fraction(1)]]
    for name, M, roots in (
        ("W3 phi", phi, [Fraction(3), Fraction(3), Fraction(1, 3), Fraction(1, 3)]),
        ("W4 phiB", phiB, None),
        ("W5 phiN", phiN, [Fraction(2), Fraction(1, 2), Fraction(1), Fraction(1)]),
    ):
        cp_direct = poly_det_xI_minus(M)
        cp_fl = O.charpoly(M)
        check("SA3: direct det(xI-M) == Faddeev-LeVerrier (%s)" % name, cp_direct == cp_fl)
        if roots is not None:
            check("SA3: charpoly == product (x - root) (%s)" % name,
                  cp_direct == O.poly_from_roots(roots))
    # W4 roots on the unit circle: x^2 - 6/5 x + 1 has roots (3+-4i)/5, |lambda|^2 = 1
    cpB = poly_det_xI_minus(phiB)
    quad = [Fraction(1), Fraction(-6, 5), Fraction(1)]
    check("SA3: W4 charpoly = (x^2 - 6x/5 + 1)^2", cpB == O.poly_mul(quad, quad))
    check("SA3: W4 purity |(3+4i)/5|^2 = 1 = q", Fraction(9 + 16, 25) == 1)


def main():
    sa1()
    sa2()
    sa3()
    npass = sum(1 for _, ok in CHECKS if ok)
    print("SELF-ATTACK SUMMARY: %d PASS, %d FAIL" % (npass, len(CHECKS) - npass))
    if npass != len(CHECKS):
        raise ValueError("failures present")
    print("RESULT: ALL SELF-ATTACK CHECKS PASS")
    import hashlib
    print("SHA256-SELF: " + hashlib.sha256(open(__file__, "rb").read()).hexdigest())


if __name__ == "__main__":
    main()
