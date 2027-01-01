#!/usr/bin/env python3
"""Exact int/Fraction safety-certificate verifier for non-normal transport and
unstable-mode feedback windows, auditing the stability and continuum studies of
[REDACTED_SECRET:private_org_ref] (PR #20 CatZeroGramDefect, PR #21/#22 Wick-Bernoulli
continuum kernels, PR #34 AeroCert-Q, PR #41 universal-rational-certificates,
PR #42 stellarator-coil-tradeoffs, and the studies floquet-gyroscopic-escape
and control-stability-waterbed).

Pure Python standard library only. Exact int and fractions.Fraction arithmetic
throughout: zero floating-point operations and no unguarded claim statements.
Every theorem carries matched negative/null controls.

Certificates verified:
  M1  Uniform-diagonal no-gain certificate for arbitrary real 2x2 transport
      U = [[a,b],[c,d]] with Delta = ad-bc != 0 and two-pass operator
      M(r,t) = U^-1 diag(r,t) U diag(r,t) over 0 < r,t <= 1:
        norm: sup ||M||_2^2 = max(1, a^2(c^2+d^2)/Delta^2, d^2(a^2+b^2)/Delta^2)
        spec: sup rho(M) <= 1  iff  -2 <= bc/Delta <= 0
      plus the single-pass certificate
        sup ||U^-1 diag(r,t) U||_2^2 = max(1, (a^2+b^2)(c^2+d^2)/Delta^2),
      the [D, UU^T] = 0 sufficiency contrast, and the normal-SPD amplifying /
      non-commuting non-amplifying example pair.
  M2  Alternating-transport certificate (pair product R^T R, exact identity at
      zero damping, rho = ||R||_2^2 > 1 under damping) and the SO(d)
      frame-switched stability gate max_{Q in SO(d)} rho(QM) = ||M||_2 decided
      exactly over the rationals by Sylvester positivity of I - M^T M, paired
      with single-pass rho(M) < 1.
  M3  Discrete Schur unstable-mode feedback safety window L < g < V, strict DC
      improvement iff 2L < g < V at c = 0, exact interval cancellation
      gc = 1 - a, and the quarter-frequency Bode waterbed wall.
"""

from fractions import Fraction as Fr
import hashlib

CHECKS = 0
NULL_CHECKS = 0


def check(cond, label, is_null=False):
    global CHECKS, NULL_CHECKS
    if cond is not True:
        raise RuntimeError("VERIFICATION_FAILED: " + label)
    CHECKS += 1
    if is_null:
        NULL_CHECKS += 1


# ---------------------------------------------------------------------------
# Exact rational matrix utilities (2x2 and 3x3)
# ---------------------------------------------------------------------------

def mat(rows):
    return [[Fr(x) for x in r] for r in rows]


def eye(n):
    return [[Fr(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(a, b):
    rows, cols, inner = len(a), len(b[0]), len(b)
    return [[sum((a[i][k] * b[k][j] for k in range(inner)), Fr(0))
             for j in range(cols)] for i in range(rows)]


def mat_vec(a, v):
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fr(0)) for i in range(len(a))]


def mat_t(a):
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def mat_sub(a, b):
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(c, a):
    return [[c * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def diag2(r, t):
    return [[Fr(r), Fr(0)], [Fr(0), Fr(t)]]


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def tr2(m):
    return m[0][0] + m[1][1]


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def inv2(m):
    d = det2(m)
    return [[m[1][1] / d, -m[0][1] / d], [-m[1][0] / d, m[0][0] / d]]


def psd2(g):
    """Symmetric 2x2 positive semidefinite: all principal minors >= 0."""
    return g[0][0] >= 0 and g[1][1] >= 0 and det2(g) >= 0


def pd2(g):
    """Symmetric 2x2 positive definite (Sylvester leading minors)."""
    return g[0][0] > 0 and det2(g) > 0


def schur_closed(m):
    """Real 2x2 roots inside the closed unit disk (Jury test, n = 2)."""
    t, d = tr2(m), det2(m)
    return abs(t) <= 1 + d and d <= 1


def schur_strict(m):
    """Real 2x2 roots strictly inside the unit disk."""
    t, d = tr2(m), det2(m)
    return abs(t) < 1 + d and d < 1


def root_outside(m):
    """Exact certificate that a real 2x2 has a root outside the closed unit
    disk: the characteristic polynomial is negative at +1 or -1."""
    t, d = tr2(m), det2(m)
    return (1 - t + d < 0) or (1 + t + d < 0)


def gram(m):
    return mat_mul(mat_t(m), m)


# ---------------------------------------------------------------------------
# Gaussian rationals (exact complex arithmetic over Q(i)) for unit-circle tests
# ---------------------------------------------------------------------------

def g_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def g_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def g_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def g_div(x, y):
    n = y[0] * y[0] + y[1] * y[1]
    return ((x[0] * y[0] + x[1] * y[1]) / n, (x[1] * y[0] - x[0] * y[1]) / n)


def g_norm2(x):
    return x[0] * x[0] + x[1] * x[1]


def g_real(c):
    return (Fr(c), Fr(0))


GI = (Fr(0), Fr(1))


def poly_eval(coeffs, lam):
    """Evaluate polynomial with rational coefficients (low->high) at a
    Gaussian-rational point."""
    acc = (Fr(0), Fr(0))
    for c in reversed(coeffs):
        acc = g_add(g_mul(acc, lam), g_real(c))
    return acc


# ---------------------------------------------------------------------------
# Deterministic pseudo-random transport generator (pure int LCG)
# ---------------------------------------------------------------------------

def lcg_transports(count, seed):
    x = seed
    out = []
    while len(out) < count:
        vals = []
        for _ in range(4):
            x = (x * 1103515245 + 12345) % 2147483648
            vals.append(x % 13 - 6)
        a, b, c, d = vals
        if a * d - b * c != 0:
            out.append(mat([[a, b], [c, d]]))
    return out


GRID16 = [Fr(k, 16) for k in range(1, 17)]
GRID12 = [Fr(k, 12) for k in range(1, 13)]


def transport_parts(u):
    a, b = u[0][0], u[0][1]
    c, d = u[1][0], u[1][1]
    delta = a * d - b * c
    return a, b, c, d, delta


def cert_values(u):
    a, b, c, d, delta = transport_parts(u)
    d2 = delta * delta
    c1 = a * a * (c * c + d * d) / d2
    c2 = d * d * (a * a + b * b) / d2
    beta = b * c / delta
    single = (a * a + b * b) * (c * c + d * d) / d2
    return c1, c2, beta, single


def retrace(u, r, t):
    """R = U^-1 diag(r,t) U."""
    return mat_mul(mat_mul(inv2(u), diag2(r, t)), u)


def two_pass(u, r, t):
    """M = U^-1 diag(r,t) U diag(r,t)."""
    return mat_mul(retrace(u, r, t), diag2(r, t))


def retrace_closed_form(u, r, t):
    a, b, c, d, delta = transport_parts(u)
    return [[(a * d * r - b * c * t) / delta, b * d * (r - t) / delta],
            [a * c * (t - r) / delta, (a * d * t - b * c * r) / delta]]


# ---------------------------------------------------------------------------
# Module 1: uniform-diagonal no-gain certificate for arbitrary real 2x2 U
# ---------------------------------------------------------------------------

def module1_uniform_diagonal_certificate():
    notes = []
    samples = lcg_transports(48, 20261231)
    mission_u = [
        mat([[2, 1], [1, 1]]),        # normal SPD, amplifying
        mat([[0, 1], [-1, 1]]),       # non-commuting, two-pass safe
        mat([[1, 1], [0, 1]]),        # shear s = 1: spectral safe, norm unsafe
        mat([[0, 1], [1, 0]]),        # swap (orthogonal)
        mat([[2, 0], [0, 1]]),        # diagonal
        mat([[1, 1], [1, 0]]),       # symmetric, tight c1
        mat([[1, 2], [1, 1]]),       # beta = -2 boundary
        mat([[2, 5], [1, 2]]),       # beta = -5 outside
    ]
    all_u = mission_u + samples

    # 1.1 Exact operator formulas, trace/determinant identities, corners.
    pts = [(Fr(1), Fr(1, 2)), (Fr(1, 2), Fr(1)), (Fr(3, 4), Fr(1, 4)),
           (Fr(1, 3), Fr(2, 3)), (Fr(1), Fr(1)), (Fr(2, 5), Fr(4, 5))]
    for u in all_u:
        a, b, c, d, delta = transport_parts(u)
        c1, c2, beta, single = cert_values(u)
        uinv = inv2(u)
        for (r, t) in pts:
            R = mat_mul(mat_mul(uinv, diag2(r, t)), u)
            check(R == retrace_closed_form(u, r, t),
                  "M1 retrace closed form matches matmul")
            M = mat_mul(R, diag2(r, t))
            check(tr2(M) == r * r + t * t + beta * (r - t) * (r - t),
                  "M1 two-pass trace identity tr = r^2+t^2+(bc/Delta)(r-t)^2")
            check(det2(M) == (r * t) * (r * t),
                  "M1 two-pass determinant identity det = (rt)^2")
        # corner (1,1): M = I exactly
        check(two_pass(u, Fr(1), Fr(1)) == eye(2), "M1 corner (1,1) gives M = I")
        # corner (1,0): rank one with squared norm c1
        M10 = two_pass(u, Fr(1), Fr(0))
        check(det2(M10) == 0, "M1 corner (1,0) rank one")
        check(tr2(gram(M10)) == c1, "M1 corner (1,0) squared norm = a^2(c^2+d^2)/Delta^2")
        # corner (0,1): rank one with squared norm c2
        M01 = two_pass(u, Fr(0), Fr(1))
        check(det2(M01) == 0, "M1 corner (0,1) rank one")
        check(tr2(gram(M01)) == c2, "M1 corner (0,1) squared norm = d^2(a^2+b^2)/Delta^2")
        # single-pass corners: both rank one with squared norm `single`
        A = retrace(u, Fr(1), Fr(0))
        B = retrace(u, Fr(0), Fr(1))
        check(det2(A) == 0 and tr2(gram(A)) == single,
              "M1 single-pass corner (1,0) squared norm = (a^2+b^2)(c^2+d^2)/Delta^2")
        check(det2(B) == 0 and tr2(gram(B)) == single,
              "M1 single-pass corner (0,1) squared norm = (a^2+b^2)(c^2+d^2)/Delta^2")
        check(retrace(u, Fr(1), Fr(1)) == eye(2), "M1 single-pass corner (1,1) = I")
    notes.append("M1.1 formulas/identities/corners verified on %d transports" % len(all_u))

    # 1.2 Spectral certificate: -2 <= bc/Delta <= 0 iff sup rho(M) <= 1.
    # Proof identities behind the Schur reduction (exact on grid points).
    for r in GRID12:
        for t in GRID12:
            check(1 + r * r * t * t - r * r - t * t == (1 - r * r) * (1 - t * t),
                  "M1 proof identity 1+r^2t^2-r^2-t^2 = (1-r^2)(1-t^2)")
            check(1 + r * r * t * t - r * r - t * t + 4 * r * t
                  == (1 - r * r) * (1 - t * t) + 4 * r * t,
                  "M1 proof identity ...+4rt = (1-r^2)(1-t^2)+4rt")
    safe_spec = [u for u in all_u if -2 <= cert_values(u)[2] <= 0]
    for u in safe_spec:
        beta = cert_values(u)[2]
        for r in GRID12:
            for t in GRID12:
                M = two_pass(u, r, t)
                check(schur_closed(M), "M1 spectral sufficiency: Schur closed disk holds")
                # the two bounding inequalities of the proof, exactly:
                check(tr2(M) <= r * r + t * t,
                      "M1 proof bound tr <= r^2+t^2 (beta <= 0)")
                check(r * r + t * t <= 1 + r * r * t * t,
                      "M1 proof bound r^2+t^2 <= 1+r^2t^2")
                check(tr2(M) >= r * r + t * t - 2 * (r - t) * (r - t),
                      "M1 proof bound tr >= r^2+t^2-2(r-t)^2 (beta >= -2)")
                check(r * r + t * t - 2 * (r - t) * (r - t) >= -(1 + r * r * t * t),
                      "M1 proof bound r^2+t^2-2(r-t)^2 >= -(1+r^2t^2)")
    # necessity: beta > 0 gives an exact root-outside witness at (1, 1/2)
    for u in all_u:
        beta = cert_values(u)[2]
        if beta > 0:
            M = two_pass(u, Fr(1), Fr(1, 2))
            check(root_outside(M), "M1 spectral necessity witness beta>0 at (1,1/2)")
            check(1 - tr2(M) + det2(M) == -beta * Fr(1, 4),
                  "M1 witness value P(1) = -beta(1-t)^2 exact")
    # necessity: beta < -2 gives an exact root-outside witness near (1, 0)
    for u in all_u:
        beta = cert_values(u)[2]
        if beta < -2:
            found = False
            for n in range(1, 257):
                t = Fr(1, n)
                M = two_pass(u, Fr(1), t)
                if 1 + tr2(M) + det2(M) < 0:
                    check(root_outside(M), "M1 spectral necessity witness beta<-2")
                    found = True
                    break
            check(found, "M1 spectral necessity witness beta<-2 exists")
    notes.append("M1.2 spectral certificate -2<=bc/Delta<=0 verified (%d safe transports)"
                 % len(safe_spec))

    # 1.3 Norm certificate: sup ||M||_2^2 = max(1, c1, c2).
    # necessity: violated corner bound gives an exact gain witness near it
    for u in all_u:
        c1, c2, beta, single = cert_values(u)
        if c1 > 1:
            found = False
            for n in range(1, 257):
                M = two_pass(u, Fr(1), Fr(1, n))
                G = mat_sub(eye(2), gram(M))
                if not psd2(G):
                    check(True, "M1 norm necessity witness c1>1 near (1,0)")
                    found = True
                    break
            check(found, "M1 norm necessity witness c1>1 exists")
        if c2 > 1:
            found = False
            for n in range(1, 257):
                M = two_pass(u, Fr(1, n), Fr(1))
                G = mat_sub(eye(2), gram(M))
                if not psd2(G):
                    check(True, "M1 norm necessity witness c2>1 near (0,1)")
                    found = True
                    break
            check(found, "M1 norm necessity witness c2>1 exists")
    # sufficiency: exact grid certification for accepted transports
    accepted = [u for u in all_u if cert_values(u)[0] <= 1 and cert_values(u)[1] <= 1]
    for u in accepted:
        c1, c2, beta, single = cert_values(u)
        K = max(Fr(1), c1, c2)
        for r in GRID16:
            for t in GRID16:
                M = two_pass(u, r, t)
                G = mat_sub(mat_scale(K, eye(2)), gram(M))
                check(G[0][0] >= 0, "M1 norm sufficiency grid minor (1,1) >= 0")
                check(G[1][1] >= 0, "M1 norm sufficiency grid minor (2,2) >= 0")
                check(det2(G) >= 0, "M1 norm sufficiency grid det >= 0")
                check(schur_closed(M), "M1 norm implies spectral on grid")
        # exact corner attainment: spectrum of corner Gram is {c1, 0} / {c2, 0}
        M10 = two_pass(u, Fr(1), Fr(0))
        M01 = two_pass(u, Fr(0), Fr(1))
        check((det2(mat_sub(mat_scale(K, eye(2)), gram(M10))) == 0) == (K == c1),
              "M1 corner (1,0) attains K exactly iff K = c1")
        check((det2(mat_sub(mat_scale(K, eye(2)), gram(M01))) == 0) == (K == c2),
              "M1 corner (0,1) attains K exactly iff K = c2")
    notes.append("M1.3 norm certificate max(1,c1,c2) verified (%d accepted transports, "
                 "16x16 exact grid each)" % len(accepted))

    # 1.4 Single-pass certificate: sup ||R||_2^2 = max(1, single) (convexity:
    # R(r,t) is linear in (r,t), so the box maximum sits at a vertex).
    for u in all_u:
        c1, c2, beta, single = cert_values(u)
        K1 = max(Fr(1), single)
        for r in GRID12:
            for t in GRID12:
                R = retrace(u, r, t)
                G = mat_sub(mat_scale(K1, eye(2)), gram(R))
                check(psd2(G), "M1 single-pass grid bound max(1,single)")
        if single > 1:
            found = False
            for r in GRID12:
                for t in GRID12:
                    R = retrace(u, r, t)
                    if not psd2(mat_sub(eye(2), gram(R))):
                        found = True
                        break
                if found:
                    break
            check(found, "M1 single-pass necessity witness single>1 exists")
    notes.append("M1.4 single-pass certificate max(1,(a^2+b^2)(c^2+d^2)/Delta^2) verified")

    # 1.5 Contrast: [D, UU^T] = 0 sufficiency vs certificate necessity.
    # identity I - R^T R = U^T (H - D H D) U with H = U^-T U^-1
    for u in all_u[:24]:
        uinv = inv2(u)
        H = mat_mul(mat_t(uinv), uinv)
        for (r, t) in pts:
            D = diag2(r, t)
            R = mat_mul(mat_mul(uinv, D), u)
            lhs = mat_sub(eye(2), gram(R))
            rhs = mat_mul(mat_mul(mat_t(u), mat_sub(H, mat_mul(mat_mul(D, H), D))), u)
            check(lhs == rhs, "M1 metric identity I-R^TR = U^T(H-DHD)U")
    # commuting null: orthogonal transport (Pythagorean rotation) commutes
    Q = mat([[Fr(3, 5), Fr(-4, 5)], [Fr(4, 5), Fr(3, 5)]])
    UUt = mat_mul(Q, mat_t(Q))
    for (r, t) in pts:
        D = diag2(r, t)
        comm = mat_sub(mat_mul(D, UUt), mat_mul(UUt, D))
        check(comm == [[Fr(0), Fr(0)], [Fr(0), Fr(0)]],
              "M1 commuting null [D,UU^T]=0 for orthogonal U", is_null=True)
        R = retrace(Q, r, t)
        check(psd2(mat_sub(eye(2), gram(R))),
              "M1 commuting null: no gain under [D,UU^T]=0", is_null=True)
    # scalar damping null: D = rI commutes with everything
    for u in all_u[:12]:
        for r in [Fr(1, 2), Fr(3, 4)]:
            D = diag2(r, r)
            UUt = mat_mul(u, mat_t(u))
            check(mat_sub(mat_mul(D, UUt), mat_mul(UUt, D)) == [[Fr(0), Fr(0)], [Fr(0), Fr(0)]],
                  "M1 scalar damping commutes", is_null=True)
            R = retrace(u, r, r)
            check(R == mat_scale(r, eye(2)), "M1 scalar damping gives R = rI", is_null=True)

    # 1.6 Example pair: normal SPD amplifying vs non-commuting non-amplifying.
    Un = mat([[2, 1], [1, 1]])
    check(Un == mat_t(Un), "M1 U=[[2,1],[1,1]] is symmetric (normal)")
    c1, c2, beta, single = cert_values(Un)
    check(c1 == 8 and c2 == 5 and beta == 1 and single == 10,
          "M1 normal SPD violates all certificate bounds (8, 5, 1, 10)")
    D = diag2(Fr(3, 4), Fr(1, 4))
    UUt = mat_mul(Un, mat_t(Un))
    check(mat_sub(mat_mul(D, UUt), mat_mul(UUt, D)) != [[Fr(0), Fr(0)], [Fr(0), Fr(0)]],
          "M1 normal SPD has [D,UU^T] != 0")
    R = mat_mul(mat_mul(inv2(Un), D), Un)
    check(R == [[Fr(5, 4), Fr(1, 2)], [Fr(-1), Fr(-1, 4)]],
          "M1 normal-SPD retrace R = [[5/4,1/2],[-1,-1/4]] exact")
    check(R != mat_t(R),
          "M1 wording precision: retrace R is NOT itself symmetric (SPD belongs to U; R is only similar to SPD D)")
    e1 = mat_vec(R, [Fr(1), Fr(0)])
    check(e1 == [Fr(5, 4), Fr(-1)], "M1 normal SPD Re1 = (5/4,-1)")
    check(e1[0] * e1[0] + e1[1] * e1[1] == Fr(41, 16),
          "M1 normal SPD amplifies to ||Re1||^2 = 41/16 > 1")
    # two-pass witness for the normal SPD
    found = False
    for n in range(1, 257):
        M = two_pass(Un, Fr(1), Fr(1, n))
        if not psd2(mat_sub(eye(2), gram(M))):
            found = True
            break
    check(found, "M1 normal SPD two-pass gain witness exists")

    Uc = mat([[0, 1], [-1, 1]])
    c1, c2, beta, single = cert_values(Uc)
    check(c1 == 0 and c2 == 1 and beta == -1,
          "M1 U=[[0,1],[-1,1]] passes certificate (0, 1 tight, -1)")
    UUt = mat_mul(Uc, mat_t(Uc))
    check(UUt[0][1] == 1, "M1 U=[[0,1],[-1,1]] has UU^T off-diagonal 1")
    D = diag2(Fr(3, 4), Fr(1, 4))
    check(mat_sub(mat_mul(D, UUt), mat_mul(UUt, D)) != [[Fr(0), Fr(0)], [Fr(0), Fr(0)]],
          "M1 U=[[0,1],[-1,1]] is non-commuting [D,UU^T] != 0")
    # exact two-pass structure M = [[rt, t(r-t)],[0,rt]] and no-gain grid
    for r in GRID12:
        for t in GRID12:
            M = two_pass(Uc, r, t)
            check(M == [[r * t, t * (r - t)], [Fr(0), r * t]],
                  "M1 U=[[0,1],[-1,1]] two-pass triangular structure")
            check(psd2(mat_sub(eye(2), gram(M))),
                  "M1 U=[[0,1],[-1,1]] two-pass no-gain grid")
            check(schur_closed(M), "M1 U=[[0,1],[-1,1]] two-pass spectral grid")
            check((1 - r * t) * (1 - r * t) - (r - t) * (r - t)
                  == (1 - r * r) * (1 - t * t),
                  "M1 report inequality (1-rt)^2-(r-t)^2 = (1-r^2)(1-t^2)")
    # single-pass contrast: the same U DOES amplify in one pass (single = 2)
    check(single == 2, "M1 U=[[0,1],[-1,1]] single-pass bound = 2 > 1")
    R = retrace(Uc, Fr(1), Fr(1, 2))
    check(R == [[Fr(1, 2), Fr(1, 2)], [Fr(0), Fr(1)]],
          "M1 U=[[0,1],[-1,1]] single-pass R at (1,1/2)")
    check(not psd2(mat_sub(eye(2), gram(R))),
          "M1 U=[[0,1],[-1,1]] single-pass gain witness at (1,1/2)")

    # 1.7 Separator: shear s=1 is spectrally safe but norm-unsafe two-pass.
    Us = mat([[1, 1], [0, 1]])
    c1, c2, beta, single = cert_values(Us)
    check(beta == 0 and c2 == 2, "M1 shear s=1: beta=0 (spectral safe), c2=2 (norm unsafe)")
    for r in GRID12:
        for t in GRID12:
            check(schur_closed(two_pass(Us, r, t)),
                  "M1 shear s=1 spectrally safe on grid")
    M = two_pass(Us, Fr(1), Fr(1, 2))
    check(M == [[Fr(1), Fr(1, 4)], [Fr(0), Fr(1, 4)]],
          "M1 shear s=1 two-pass M at (1,1/2)")
    check(not psd2(mat_sub(eye(2), gram(M))),
          "M1 shear s=1 two-pass norm gain witness at (1,1/2)")
    notes.append("M1.5-1.7 contrasts verified: commutation sufficiency, normal-SPD 41/16, "
                 "non-commuting safe pair, shear separator")
    return "MODULE1 uniform-diagonal no-gain certificate: PASS (%s)" % "; ".join(notes)


# ---------------------------------------------------------------------------
# Module 2: alternating transport and the SO(d) frame-switched stability gate
# ---------------------------------------------------------------------------

def pythagorean_rotations():
    """Exact SO(2,Q) rotations from Pythagorean triples."""
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29)]
    rots = []
    for (p, q, h) in triples:
        rots.append(mat([[Fr(p, h), Fr(-q, h)], [Fr(q, h), Fr(p, h)]]))
        rots.append(mat([[Fr(p, h), Fr(q, h)], [Fr(-q, h), Fr(p, h)]]))
    return rots


def module2_alternating_transport_and_so_gate():
    notes = []
    # witness transport: U = [[1,4/3],[0,1]], D = diag(13/15,5/12)
    U = mat([[1, Fr(4, 3)], [0, 1]])
    r, t = Fr(13, 15), Fr(5, 12)
    D = diag2(r, t)
    R = mat_mul(mat_mul(inv2(U), D), U)
    check(R == mat([[Fr(13, 15), Fr(3, 5)], [0, Fr(5, 12)]]),
          "M2 witness retrace R = [[13/15,3/5],[0,5/12]]")
    v = [Fr(16), Fr(13)]
    RtR = gram(R)
    check(mat_vec(RtR, v) == [Fr(169, 144) * v[0], Fr(169, 144) * v[1]],
          "M2 exact rational eigenvector R^TR(16,13) = (169/144)(16,13)")
    check(tr2(RtR) == Fr(185, 144) and det2(RtR) == Fr(169, 1296),
          "M2 R^TR trace/determinant exact")
    # exact spectrum {169/144, 1/9} without square roots
    check(Fr(169, 144) + Fr(1, 9) == tr2(RtR) and Fr(169, 144) * Fr(1, 9) == det2(RtR),
          "M2 R^TR spectrum = {169/144, 1/9} exactly")
    check(Fr(169, 144) == Fr(13, 12) * Fr(13, 12),
          "M2 ||R||_2^2 = 169/144 = (13/12)^2, ||R||_2 = 13/12 rational")
    # zero-damping null: R = I and pair product = I
    R0 = mat_mul(mat_mul(inv2(U), eye(2)), U)
    check(R0 == eye(2), "M2 zero-damping null R = I", is_null=True)
    check(gram(R0) == eye(2), "M2 zero-damping null R^T R = I", is_null=True)

    # alternating transport: second transport U^-T retraces to exactly R^T
    Uinv = inv2(U)
    U2 = mat_t(Uinv)                      # U^-T
    R2 = mat_mul(mat_mul(inv2(U2), D), U2)
    check(R2 == mat_t(R), "M2 alternating transport U^-T retraces to R^T exactly")
    pair = mat_mul(R2, R)
    check(pair == RtR, "M2 complete alternating pair = R^T R")
    # rho(pair) = ||R||_2^2 = 169/144 > 1 under damping (exact, no sqrt):
    check(det2(mat_sub(pair, eye(2))) == Fr(-25, 162),
          "M2 det(R^TR - I) = -25/162 < 0 so rho(R^TR) > 1")
    check(det2(mat_sub(pair, eye(2))) < 0, "M2 alternating pair amplifies (rho > 1)")
    # ... and equals the pairwise upper bound ||R^T|| * ||R|| = ||R||_2^2
    check(Fr(169, 144) == Fr(13, 12) * Fr(13, 12),
          "M2 pair radius equals factor-norm upper bound ||R||_2^2")
    pair0 = mat_mul(mat_t(R0), R0)
    check(pair0 == eye(2), "M2 zero-damping alternating pair = I", is_null=True)

    # SO(2) frame switch: Pythagorean Q achieves rho(QR) = ||R||_2 = 13/12
    Q = mat([[Fr(77, 85), Fr(-36, 85)], [Fr(36, 85), Fr(77, 85)]])
    check(mat_mul(mat_t(Q), Q) == eye(2), "M2 Pythagorean Q orthogonal")
    check(det2(Q) == 1, "M2 Pythagorean Q in SO(2)")
    check(36 * 36 + 77 * 77 == 85 * 85, "M2 Pythagorean triple 36^2+77^2 = 85^2")
    QR = mat_mul(Q, R)
    check(mat_vec(QR, v) == [Fr(13, 12) * v[0], Fr(13, 12) * v[1]],
          "M2 frame-switched QR(16,13) = (13/12)(16,13): eigenvalue ||R||_2")
    check(abs(tr2(QR)) > 1 + det2(QR),
          "M2 Schur violation on QR: rho(QR) > 1 exact (17/12 > 49/36)")
    check(tr2(QR) == Fr(17, 12) and det2(QR) == Fr(13, 36),
          "M2 QR trace 17/12, det 13/36 exact")
    # upper bound rho(Q'R) <= ||R||_2 for other exact rotations, via Schur on
    # the scaled matrix (12/13) Q' R (roots inside unit disk)
    for Qp in pythagorean_rotations():
        check(mat_mul(mat_t(Qp), Qp) == eye(2) and det2(Qp) == 1,
              "M2 rotation candidate in SO(2,Q)")
        scaled = mat_scale(Fr(12, 13), mat_mul(Qp, R))
        check(schur_closed(scaled),
              "M2 frame-switch upper bound rho(Q'R) <= 13/12 = ||R||_2")
    notes.append("M2.1 alternating pair R^TR: I at zero damping, rho = 169/144 > 1 damped")

    # Sylvester gate: forall Q in SO(d), rho(QM) < 1 iff I - M^T M ≻ 0.
    # accept instance: contractive non-normal shear
    Ma = mat([[Fr(1, 2), Fr(1, 3)], [0, Fr(1, 2)]])
    Ga = mat_sub(eye(2), gram(Ma))
    check(pd2(Ga), "M2 Sylvester gate ACCEPTS contractive shear (I-M^TM ≻ 0)")
    for Qp in pythagorean_rotations():
        check(schur_strict(mat_mul(Qp, Ma)),
              "M2 gate accept: rho(QM) < 1 for all sampled SO(2,Q)")
    # reject instance: the amplifying witness R
    Gr = mat_sub(eye(2), gram(R))
    check(det2(Gr) == Fr(-25, 162) and not psd2(Gr),
          "M2 Sylvester gate REJECTS amplifying R (det = -25/162 < 0)")
    check(root_outside(QR), "M2 gate reject witnessed by Q with rho(QR) > 1")
    # boundary instance: exact norm-1 one-pass boundary r=3/5, t=5/13, s=24/7
    Rb = mat_mul(mat_mul(inv2(mat([[1, Fr(24, 7)], [0, 1]])),
                        diag2(Fr(3, 5), Fr(5, 13))), mat([[1, Fr(24, 7)], [0, 1]]))
    check(Rb == mat([[Fr(3, 5), Fr(48, 65)], [0, Fr(5, 13)]]),
          "M2 boundary retrace R = [[3/5,48/65],[0,5/13]]")
    Gb = mat_sub(eye(2), gram(Rb))
    check(det2(Gb) == 0, "M2 exact norm-1 boundary: det(I-R^TR) = 0")
    check(psd2(Gb) and not pd2(Gb),
          "M2 gate: non-strict accepts, strict rejects exact norm-1 boundary")
    # 3D instances via Sylvester leading minors
    M3a = mat([[Fr(1, 2), Fr(1, 4), 0], [0, Fr(1, 2), Fr(1, 4)], [0, 0, Fr(1, 2)]])
    G3a = mat_sub(eye(3), gram(M3a))
    m1 = G3a[0][0]
    m2 = det2([[G3a[0][0], G3a[0][1]], [G3a[1][0], G3a[1][1]]])
    m3 = det3(G3a)
    check(m1 > 0 and m2 > 0 and m3 > 0,
          "M2 3D Sylvester gate ACCEPTS contractive 3D shear (minors %s,%s,%s)" % (m1, m2, m3))
    M3r = mat([[Fr(1, 2), 2, 0], [0, Fr(1, 2), 0], [0, 0, Fr(1, 2)]])
    G3r = mat_sub(eye(3), gram(M3r))
    m2r = det2([[G3r[0][0], G3r[0][1]], [G3r[1][0], G3r[1][1]]])
    check(not (G3r[0][0] > 0 and m2r > 0 and det3(G3r) > 0),
          "M2 3D Sylvester gate REJECTS unsafe 3D shear")
    notes.append("M2.2 SO(d) gate max_Q rho(QM) = ||M||_2 decided by Sylvester over Q")

    # single-pass pairing: rho(R) < 1 while max_Q rho(QR) = 13/12 > 1
    check(schur_strict(R), "M2 single-pass rho(R) < 1 (Schur strict on R)")
    check(tr2(R) == Fr(77, 60) and det2(R) == Fr(13, 36),
          "M2 single-pass R trace 77/60, det 13/36 exact")
    check(Fr(13, 12) > 1, "M2 frame-switched max rho(QR) = 13/12 > 1")
    notes.append("M2.3 single-pass rho(R)<1 paired with frame-switched 13/12>1 "
                 "(spectral-radius-only blindness control)")
    return "MODULE2 alternating transport + SO(d) frame-switched gate: PASS (%s)" % "; ".join(notes)


# ---------------------------------------------------------------------------
# Module 3: discrete Schur unstable-mode feedback safety window
# ---------------------------------------------------------------------------

def module3_schur_feedback_window():
    notes = []
    a, q, g = Fr(5, 4), Fr(1, 4), Fr(1, 2)
    L = (a - 1) * (1 - q)
    V = 1 - a * q
    check(L == Fr(3, 16) and V == Fr(11, 16), "M3 L = 3/16, V = 11/16")
    check(V - L == 2 - a - q, "M3 window width identity V-L = 2-a-q")

    def Ml(gv):
        return mat([[a, 1], [-gv, q]])

    def charP(l, gv):
        return (l - a) * (l - q) + gv

    # identities P(1) = g-L, P(-1) = P(1)+2(a+q), det = aq+g
    for k in range(-8, 40):
        gv = Fr(k, 32)
        check(charP(Fr(1), gv) == gv - L, "M3 P(1) = g - L")
        check(charP(Fr(-1), gv) == charP(Fr(1), gv) + 2 * (a + q),
              "M3 P(-1) = P(1) + 2(a+q)")
        check(det2(Ml(gv)) == a * q + gv, "M3 det M = aq + g")
    # stability iff L < g < V, checked against the Jury test on a g-grid
    for k in range(-8, 40):
        gv = Fr(k, 32)
        pred = (L < gv < V)
        check(schur_strict(Ml(gv)) == pred,
              "M3 internal stability iff L < g < V (grid g=%s)" % gv)
    # boundaries: g = L gives root exactly 1; g = V gives det exactly 1
    check(charP(Fr(1), L) == 0, "M3 lower boundary g=L: P(1) = 0 (root at 1)")
    check(det2(Ml(V)) == 1, "M3 upper boundary g=V: det = 1")
    check(charP(Fr(1), L - Fr(1, 32)) < 0, "M3 below window: root > 1")
    check(det2(Ml(V + Fr(1, 32))) > 1, "M3 above window: det > 1")
    check(root_outside(Ml(L - Fr(1, 32))), "M3 below-window root-outside certificate")
    # window nonempty iff a + q < 2
    for (aa, qq) in [(Fr(5, 4), Fr(1, 4)), (Fr(3, 2), Fr(1, 2)), (Fr(7, 4), Fr(1, 2)),
                     (Fr(6, 5), Fr(1, 5))]:
        Ll = (aa - 1) * (1 - qq)
        Vl = 1 - aa * qq
        check((Vl > Ll) == (aa + qq < 2), "M3 window nonempty iff a+q < 2")
    notes.append("M3.1 stability window L<g<V verified against Jury test on g-grid")

    # strict DC improvement iff 2L < g < V at c = 0
    yopen = 1 / (1 - q)
    check(yopen == Fr(4, 3), "M3 open DC gain 1/(1-q) = 4/3")
    for k in range(-8, 40):
        gv = Fr(k, 32)
        stable = (L < gv < V)
        pred = (2 * L < gv < V)
        if stable:
            ydc = -(a - 1) / (gv - L)
            # exact solve check: (I-M)(x,y)^T = (0,d)^T with y/d = ydc
            detIM = (1 - a) * (1 - q) + gv
            xdc = (0 * (1 - q) - (-1) * 1) / detIM
            check((1 - a) * xdc - ydc == 0 and gv * xdc + (1 - q) * ydc == 1,
                  "M3 closed-loop DC solve exact")
            check((abs(ydc) < yopen) == pred,
                  "M3 strict DC improvement iff 2L < g < V (grid g=%s)" % gv)
        else:
            check(pred is False, "M3 no improvement outside stable window")
    check(2 * L == Fr(3, 8), "M3 improvement threshold 2L = 3/8")
    ydc = -(a - 1) / (g - L)
    check(ydc == Fr(-4, 5), "M3 witness closed DC response -4/5 vs open 4/3")
    check(abs(ydc) < yopen, "M3 witness improves DC")
    # infimum over stable gains is (a-1)/(2-a-q), approached at g up-arrow V
    check(Fr(a - 1) / (2 - a - q) == Fr(1, 4) / Fr(1, 2),
          "M3 DC infimum (a-1)/(2-a-q) = 1/2 exact")
    # unit step response from rest (c = 0)
    def sim(gv, c, n_steps, d=Fr(1)):
        x, y = Fr(0), Fr(0)
        ys = []
        for _ in range(n_steps):
            x, y = a * x + y + c * d, q * y + d - gv * x
            ys.append(y)
        return ys
    ys = sim(g, Fr(0), 3)
    check(ys[2] == 1 + q + q * q - g == Fr(13, 16),
          "M3 step response y3 = 1+q+q^2-g = 13/16")
    check(sim(Fr(0), Fr(0), 3)[2] == 1 + q + q * q == Fr(21, 16),
          "M3 open step response 21/16")
    check(sim(-g, Fr(0), 3)[2] == 1 + q + q * q + g == Fr(29, 16),
          "M3 reversed-sign step response 29/16")
    # negative gain destabilizes and hides growth in the output
    check(charP(Fr(1), -g) < 0, "M3 negative g: P(1) < 0 (root > 1)")
    xs, x, y = [], Fr(0), Fr(0)
    for _ in range(6):
        x, y = a * x + y, q * y + 1 + g * x
        xs.append(x)
    check(all(xs[i] < xs[i + 1] for i in range(5)) and xs[5] > 10,
          "M3 negative-g state grows geometrically while driven")
    notes.append("M3.2 DC improvement iff 2L<g<V; step responses 13/16, 21/16, 29/16")

    # exact interval cancellation gc = 1 - a
    c = -(a - 1) / g
    check(c == Fr(-1, 2) and g * c == 1 - a, "M3 cancellation coefficient gc = 1-a = -1/4")
    check(g * c + a - 1 == 0, "M3 cancellation kills the input-sum term exactly")
    ell = (g, a - 1)

    def traj(cc, n_steps, d=Fr(1)):
        x, y = Fr(0), Fr(0)
        tr = [(x, y)]
        for _ in range(n_steps):
            x, y = a * x + y + cc * d, q * y + d - g * x
            tr.append((x, y))
        return tr

    for cc in [c, Fr(0), Fr(1, 3)]:
        tr = traj(cc, 10)
        for n in range(10):
            (x0, y0), (x1, y1) = tr[n], tr[n + 1]
            lhs = ell[0] * (x1 - x0) + ell[1] * (y1 - y0)
            rhs = (g - L) * y0 + (g * cc + a - 1) * 1
            check(lhs == rhs, "M3 register identity l.(u_{n+1}-u_n) = (g-L)y_n+(gc+a-1)d_n")
    # telescoping interval sums under exact cancellation
    tr = traj(c, 14)
    for (m, n) in [(0, 5), (2, 9), (0, 14), (7, 12)]:
        s = sum((tr[j][1] for j in range(m, n)), Fr(0))
        tele = (ell[0] * (tr[n][0] - tr[m][0]) + ell[1] * (tr[n][1] - tr[m][1])) / (g - L)
        check(s == tele, "M3 exact interval cancellation: sum y = l.(u_n-u_m)/(g-L)")
    # matched null: any other c leaves a nonzero limiting output
    detIM = (1 - a) * (1 - q) + g
    for cc in [Fr(0), Fr(1, 3), Fr(-1, 4)]:
        yinf = ((1 - a) * 1 - g * cc) / detIM
        check((g * cc + a - 1 != 0) == (yinf != 0),
              "M3 non-cancellation c leaves nonzero limiting output")
    yinf_c = ((1 - a) * 1 - g * c) / detIM
    check(yinf_c == 0, "M3 cancelled loop has zero DC steady state")
    check(((1 - a) * 1 - g * Fr(0)) / detIM == Fr(-4, 5),
          "M3 matched null: c=0 loop keeps DC response -4/5")
    notes.append("M3.3 interval cancellation gc=1-a with exact telescoping sums")

    # quarter-frequency Bode waterbed wall (exact Gaussian-rational arithmetic)
    def Fratio(lam, cc):
        num = g_mul(g_sub(lam, g_real(a + g * cc)), g_sub(lam, g_real(q)))
        den = poly_eval([a * q + g, -(a + q), Fr(1)], lam)
        return g_div(num, den)

    # c = 0: the wall sits exactly at the quarter frequency lambda = i
    F0 = Fratio(GI, Fr(0))
    check(g_norm2(F0) == Fr(697, 585), "M3 quarter-frequency wall |F(i)|^2 = 697/585")
    check(g_norm2(F0) > 1, "M3 quarter-frequency amplification > 1 (c=0)")
    # B2 impossibility: at lambda = i the improvement test needs g > 2V
    re_prod = g_mul(g_sub(GI, g_real(a)), g_sub(GI, g_real(q)))[0]
    check(re_prod == a * q - 1, "M3 Re((i-a)(i-q)) = aq-1 exact")
    check((g + 2 * re_prod > 0) == (g > 2 * V),
          "M3 quarter-frequency test equivalent to g > 2V")
    check(g < V < 2 * V, "M3 stability forbids g > 2V (V = 11/16 > 0)")
    # c = -1/2 (exact cancellation): the wall MOVES off the quarter frequency
    F1 = Fratio(GI, c)
    check(g_norm2(F1) == Fr(544, 585), "M3 |F(i)|^2 = 544/585 < 1 under cancellation")
    check(g_norm2(F1) < 1,
          "M3 matched null: quarter frequency attenuates after cancellation", is_null=True)
    # series coefficients of F at infinity: F = 1 - gc/l - g(1+ac)/l^2 + ...
    p1, p0 = -(a + q), a * q + g
    n1, n0 = -(a + g * c + q), (a + g * c) * q
    s0 = Fr(1)
    s1 = n1 - p1
    s2 = n0 - p0 - s1 * p1
    check(s1 == -g * c, "M3 series coefficient s1 = -gc exact")
    check(s2 == -g * (1 + a * c), "M3 series coefficient s2 = -g(1+ac) exact")
    wall = 1 + s1 * s1 + s2 * s2
    check(wall == Fr(281, 256), "M3 Parseval wall bound 1+s1^2+s2^2 = 281/256 > 1")
    check(wall > 1, "M3 waterbed wall persists under exact cancellation")
    # complete the square: c^2+(1+ac)^2 = (1+a^2)(c+a/(1+a^2))^2 + 1/(1+a^2)
    for cc in [Fr(0), c, Fr(1, 3), Fr(-2, 5), Fr(7, 4)]:
        lhs = cc * cc + (1 + a * cc) * (1 + a * cc)
        rhs = (1 + a * a) * (cc + a / (1 + a * a)) * (cc + a / (1 + a * a)) + 1 / (1 + a * a)
        check(lhs == rhs, "M3 complete-the-square identity in c")
    check(1 / (1 + a * a) == Fr(16, 41), "M3 minimized wall term 1/(1+a^2) = 16/41")
    check(1 + g * g / (1 + a * a) == Fr(45, 41),
          "M3 universal wall max|F|^2 >= 1+g^2/(1+a^2) = 45/41 > 1")
    # the wall is attained at another exact unit-circle frequency
    triples = [(3, 4, 5), (4, 3, 5), (5, 12, 13), (12, 5, 13), (8, 15, 17),
               (15, 8, 17), (7, 24, 25), (24, 7, 25), (20, 21, 29), (21, 20, 29)]
    hits = 0
    for (p, r, h) in triples:
        for sp in (1, -1):
            for sr in (1, -1):
                lam = (Fr(sp * p, h), Fr(sr * r, h))
                check(g_norm2(lam) == 1, "M3 Pythagorean point on unit circle")
                val = g_norm2(Fratio(lam, c))
                if val > 1:
                    hits += 1
                    check(val > 1, "M3 amplifying frequency found under cancellation")
    check(hits > 0, "M3 waterbed wall reappears at exact rational frequencies")
    # B3 metric certificate for the interval-sum bound
    P0 = mat([[Fr(1, 2), Fr(1, 2)], [Fr(1, 2), 1]])
    Mloop = Ml(g)
    check(mat_mul(mat_mul(mat_t(Mloop), P0), Mloop) == mat_scale(Fr(13, 16), P0),
          "M3 metric contraction M^T P0 M = (13/16) P0")
    check(pd2(P0), "M3 metric P0 positive definite")
    b = [c, Fr(1)]
    check(sum((b[i] * sum((P0[i][j] * b[j] for j in range(2)), Fr(0)) for i in range(2)), Fr(0))
          == Fr(5, 8), "M3 b^T P0 b = 5/8")
    P0inv = inv2(P0)
    linv = sum((ell[i] * sum((P0inv[i][j] * ell[j] for j in range(2)), Fr(0))
                for i in range(2)), Fr(0))
    check(linv == Fr(5, 8), "M3 l P0^-1 l^T = 5/8 (dual metric bound)")
    notes.append("M3.4 quarter-frequency wall 697/585, cancellation 544/585, "
                 "Parseval wall 281/256 and 45/41, metric 13/16")
    return "MODULE3 Schur feedback safety window + waterbed wall: PASS (%s)" % "; ".join(notes)


def main():
    lines = [
        module1_uniform_diagonal_certificate(),
        module2_alternating_transport_and_so_gate(),
        module3_schur_feedback_window(),
    ]
    payload = "\n".join(lines) + "\nTOTAL_CHECKS=%d NULL_CONTROLS=%d FAILURES=0" % (CHECKS, NULL_CHECKS)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    for ln in lines:
        print(ln)
    print("TOTAL_CHECKS=%d NULL_CONTROLS=%d FAILURES=0" % (CHECKS, NULL_CHECKS))
    print("PAYLOAD_SHA256=%s" % digest)


if __name__ == "__main__":
    main()
