#!/usr/bin/env python3
"""Exact stdlib oracle: RMSNorm radial/tangent split for normalized flows.

Theorem (Radial-Tangent Split). Let x in R^d \\ {0}, epsilon >= 0, and
    rho^2 = epsilon + ||x||^2 / d.
The RMSNorm map y = x / rho has Jacobian
    J = rho^{-1} I - x x^T / (d rho^3),
equivalently d rho^3 J = (||x||^2 + d epsilon) I - x x^T.
For every ambient vector w = w_parallel + w_perp,
    J w = (epsilon / rho^3) w_parallel + (1 / rho) w_perp.
Thus:
  (a) epsilon = 0 annihilates exactly span{x}. Tangent score/velocity is kept,
      scaled by 1/rho. On the Euclidean unit sphere this is I - z z^T, and
      (1/2) D(BeforeProjection.response) = z z^T is the complementary radial
      stiffness. The spin acceleration -(3/4) z lies in that kernel.
  (b) epsilon > 0 restores the radial line with gain epsilon/rho^3 and does not
      enlarge the kernel. The leak is conservative when the gain is isotropic:
      J stays symmetric, and a radial gradient pushed by J stays curl-free.
      A diagonal anisotropic gain gamma produces the exact curl
        rho^3 (J_ik - J_ki) = -(gamma_i - gamma_k) x_i x_k / d  (i != k).
      The 3D BeforeProjection spin-torque is pointwise tangential (x · F = 0)
      with nonzero curl, so RMSNorm only rescales it; finite epsilon does not
      "recover" it and does not cancel its curl. The 5D Sym^2_0 summand is
      globally invisible to the observer, before any Jacobian acts.
  (c) The scale-free factor P = I - x x^T / (||x||^2 + d epsilon) is the
      Sherman-Morrison resolvent (I + x x^T / (d epsilon))^{-1}. That is the
      same rank-one Woodbury step as a Gaussian precision update along x.
      It is orthogonally equivariant. The Alike mirror hypothesis G 1 = lambda 1
      and the PR #10 frozen-pivot hypothesis (cross-block = 0) are different.
      A consensus spike along 1 preserves constant row sums. A spike along e_0,
      or an orthogonal remix that commutes with J, does not preserve the pivot
      certificate. Ideal RMSNorm is not a license to skip the Schur downdate.

Every identity below is an equality in fractions.Fraction. Residual 0.
"""

import math
from fractions import Fraction as Q


def eye(n):
    return [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_copy(A):
    return [row[:] for row in A]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(A, s):
    return [[s * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_vec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def outer(u, v):
    return [[u[i] * v[j] for j in range(len(v))] for i in range(len(u))]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def mat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_inv(A):
    n = len(A)
    M = [row[:] + [Q(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [v / d for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def rank_frac(A):
    """Exact rank of a rational matrix by fraction Gaussian elimination."""
    if not A or not A[0]:
        return 0
    M = mat_copy(A)
    n, m = len(M), len(M[0])
    r = 0
    for c in range(m):
        if r == n:
            break
        piv = next((i for i in range(r, n) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        d = M[r][c]
        for i in range(r + 1, n):
            if M[i][c] != 0:
                f = M[i][c] / d
                M[i] = [M[i][j] - f * M[r][j] for j in range(m)]
        r += 1
    return r


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


# ---------------------------------------------------------------------------
# Complex arithmetic as pairs of Fractions, and the EightCurrent chart.
# ---------------------------------------------------------------------------

def C(re, im=0):
    return (Q(re), Q(im))


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cscale(a, s):
    return (a[0] * s, a[1] * s)


def cconj(a):
    return (a[0], -a[1])


def cabs2(a):
    return a[0] * a[0] + a[1] * a[1]


def czero():
    return (Q(0), Q(0))


def ceye2():
    z, o = czero(), C(1)
    return [[o, z], [z, o]]


def cmat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = [[czero() for _ in range(p)] for _ in range(n)]
    for i in range(n):
        for j in range(p):
            s = czero()
            for k in range(m):
                s = cadd(s, cmul(A[i][k], B[k][j]))
            out[i][j] = s
    return out


def cmat_dag(A):
    return [[cconj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def cmat_vec(A, v):
    return [cadd(cmul(A[i][0], v[0]), cmul(A[i][1], v[1])) if len(v) == 2
            else None for i in range(len(A))]


def cmat_vec_n(A, v):
    n, m = len(A), len(v)
    out = []
    for i in range(n):
        s = czero()
        for j in range(m):
            s = cadd(s, cmul(A[i][j], v[j]))
        out.append(s)
    return out


def cmat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def cmat_zero(n, m):
    return [[czero() for _ in range(m)] for _ in range(n)]


# clifford 0, 1, 2 as in EightCurrent
I = C(0, 1)
CL = [
    [[I, C(0)], [C(0), C(0, -1)]],
    [[C(0), C(1)], [C(-1), C(0)]],
    [[C(0), I], [I, C(0)]],
]


def low(D):
    """low(D) = -sum_{a,b} D_ab clifford_a clifford_b^dag. D real 3x3."""
    res = cmat_zero(2, 2)
    for a in range(3):
        for b in range(3):
            if D[a][b] == 0:
                continue
            prod = cmat_mul(CL[a], cmat_dag(CL[b]))
            for r in range(2):
                for c in range(2):
                    res[r][c] = csub(res[r][c], cmul(C(D[a][b]), prod[r][c]))
    return res


def K_mat(D):
    """K(D) = block_diag(D, low(D), D) inside M_8(C). Trace zero."""
    M = cmat_zero(8, 8)
    L = low(D)
    for a in range(3):
        for b in range(3):
            M[a][b] = C(D[a][b])
            M[5 + a][5 + b] = C(D[a][b])
    for a in range(2):
        for b in range(2):
            M[3 + a][3 + b] = L[a][b]
    return M


def mate(z):
    # mate(z0, z1) = (-conj z1, conj z0)
    return (cscale(cconj(z[1]), -1), cconj(z[0]))


def T_mat(r, z):
    """2 x 8 chart: cols r*cl_k*z, I_2, r*cl_k*mate(z)."""
    mz = mate(z)
    cols = []
    for k in range(3):
        v = cmat_vec_n(CL[k], z)
        cols.append([cmul(r, v[0]), cmul(r, v[1])])
    cols.append([C(1), C(0)])
    cols.append([C(0), C(1)])
    for k in range(3):
        v = cmat_vec_n(CL[k], mz)
        cols.append([cmul(r, v[0]), cmul(r, v[1])])
    return [[cols[j][i] for j in range(8)] for i in range(2)]


def observe(M, r, z):
    T = T_mat(r, z)
    return cmat_mul(cmat_mul(T, M), cmat_dag(T))


def realify_L(L):
    """Real 4x4 matrix of C^2 -> C^2, coordinates (re z0, im z0, re z1, im z1)."""
    # Multiplication by p+iq on one complex coordinate: [[p, -q], [q, p]]
    def block(p):
        return [[p[0], -p[1]], [p[1], p[0]]]

    A = [[Q(0) for _ in range(4)] for _ in range(4)]
    for i in range(2):
        for j in range(2):
            B = block(L[i][j])
            for a in range(2):
                for b in range(2):
                    A[2 * i + a][2 * j + b] = B[a][b]
    return A


def response_jac(A, x):
    """Jacobian of F(x) = (1 - ||x||^2) A x.
    d/dx_j F = -2 x_j (A x) + (1 - ||x||^2) A e_j,
    so J = -2 (A x) x^T + (1 - ||x||^2) A.
    (x (Ax)^T is the transpose and is correct only if Ax is parallel to x.)
    """
    r2 = dot(x, x)
    Ax = mat_vec(A, x)
    return mat_add(mat_scale(outer(Ax, x), -2), mat_scale(A, 1 - r2))


def antisym(J):
    return [[(J[i][j] - J[j][i]) / 2 for j in range(len(J))] for i in range(len(J))]


def frob2(A):
    return sum(A[i][j] * A[i][j] for i in range(len(A)) for j in range(len(A[0])))


def pack_real(M):
    """Flatten an 8x8 complex matrix to 128 rationals (re, im)."""
    out = []
    for i in range(8):
        for j in range(8):
            out.append(M[i][j][0])
            out.append(M[i][j][1])
    return out


# ---------------------------------------------------------------------------
# (a)(b) RMSNorm Jacobian, kernel, curl, anisotropic leak
# ---------------------------------------------------------------------------

def scaled_J(x, eps):
    """Return d * rho^2 and the rational matrix d rho^3 J = d rho^2 I - x x^T."""
    d = len(x)
    s = dot(x, x)
    dr2 = s + d * eps  # = d rho^2
    return dr2, mat_sub(mat_scale(eye(d), dr2), outer(x, x))


def section_rmsnorm_split():
    print("=== A. RMSNorm kernel and radial leak ===")
    x = [Q(1), Q(2), Q(2)]  # ||x||^2 = 9, d = 3
    d = 3
    s = dot(x, x)
    assert s == 9
    tangents = [[Q(2), Q(-1), Q(0)], [Q(2), Q(2), Q(-3)]]
    for v in tangents:
        assert dot(x, v) == 0

    for eps in (Q(0), Q(1, 10), Q(1, 2), Q(3)):
        dr2, dr3J = scaled_J(x, eps)
        assert dr2 == s + d * eps
        # Radial: d rho^3 J x = d eps x, so eigenvalue of J on span{x} is eps/rho^3.
        assert mat_vec(dr3J, x) == [d * eps * xi for xi in x]
        # Tangent: d rho^3 J v = d rho^2 v, so eigenvalue of J is 1/rho.
        for v in tangents:
            assert mat_vec(dr3J, v) == [dr2 * vi for vi in v]
        # Isotropic J is symmetric, hence the normalization map is curl-free.
        assert mat_eq(dr3J, mat_T(dr3J))
        if eps == 0:
            assert mat_vec(dr3J, x) == [Q(0), Q(0), Q(0)]
            # ker is exactly span{x}: dr3J w = 0 iff w parallel to x.
            # On the plane x^perp the eigenvalue d rho^2 = s = 9 != 0.
            assert dr2 == s and s != 0
        else:
            # ker trivial: radial gain d*eps != 0 and tangent gain dr2 != 0.
            assert d * eps != 0 and dr2 != 0

    # Leakage factor of P = I - xx^T / (d rho^2) on the radial line is
    # d eps / (||x||^2 + d eps), strictly between 0 and 1 for eps > 0,
    # and monotone in eps.
    leaks = []
    for k in range(0, 6):
        eps = Q(0) if k == 0 else Q(1, 10 ** k)
        leak = (d * eps) / (s + d * eps)
        leaks.append(leak)
    assert leaks[0] == 0
    assert all(leaks[i] > leaks[i + 1] for i in range(1, 5))
    assert leaks[-1] < Q(1, 1000)

    # Sherman-Morrison: (I + xx^T / (d eps))^{-1} = I - xx^T / (s + d eps) = P.
    eps = Q(1, 2)
    wood = mat_add(eye(d), mat_scale(outer(x, x), 1 / (d * eps)))
    P = mat_sub(eye(d), mat_scale(outer(x, x), 1 / (s + d * eps)))
    assert mat_eq(mat_mul(wood, P), eye(d))
    assert mat_eq(mat_mul(P, wood), eye(d))
    # P is not a projector when eps > 0. Defect is exact.
    # P^2 = P - (eps / (rho^2 * (something))) ... check the D2 identity:
    # P^2 = P - xx^T * eps / (d rho^2 * rho^2) but rho^2 = eps + s/d,
    # d rho^2 = s + d eps, rho^2 = dr2/d, so d rho^2 * rho^2 = dr2 * dr2 / d.
    # eps / (d * rho^2 * rho^2) = eps * d / dr2^2 ? Let's just multiply.
    rho2 = eps + s / d
    defect = mat_scale(outer(x, x), eps / (d * rho2 * rho2))
    assert mat_eq(mat_mul(P, P), mat_sub(P, defect))
    # Radial shrinkage of P: P x = (eps / rho^2) x.
    assert mat_vec(P, x) == [eps / rho2 * xi for xi in x]

    # Unit-sphere complement, bridge C7. z = (3/5, 4/5), ||z|| = 1.
    # Here J_RMS(eps=0) means the Euclidean projector I - z z^T
    # (BEDROCK evaluated at rms-unit vectors agrees with this projector).
    z = [Q(3, 5), Q(4, 5)]
    assert dot(z, z) == 1
    zzT = outer(z, z)
    J_unit = mat_sub(eye(2), zzT)
    assert mat_eq(mat_add(zzT, J_unit), eye(2))
    spin = [-(Q(3, 4)) * zi for zi in z]
    assert mat_vec(J_unit, spin) == [Q(0), Q(0)]
    assert mat_vec(zzT, spin) == spin  # the whole force is radial stiffness
    # Honeycomb at shipped beta=3/4 is not the complement.
    beta = Q(3, 4)
    H = mat_add(mat_scale(eye(2), 1 - beta), mat_scale(zzT, beta))
    # eigenvalues: H z = z, and on u=(-4/5, 3/5), H u = (1/4) u.
    u = [Q(-4, 5), Q(3, 5)]
    assert dot(z, u) == 0 and dot(u, u) == 1
    assert mat_vec(H, z) == z
    assert mat_vec(H, u) == [ui / 4 for ui in u]
    assert H != zzT

    # Orthogonal equivariance: J(Qx) = Q J(x) Q^T.
    # Rational 3-4-5 rotation on R^2, checked at a non-unit vector.
    Qm = [[Q(3, 5), Q(-4, 5)], [Q(4, 5), Q(3, 5)]]
    assert mat_eq(mat_mul(mat_T(Qm), Qm), eye(2))
    x2 = [Q(1), Q(2)]
    eps = Q(1, 7)
    _, jx = scaled_J(x2, eps)
    Qx = mat_vec(Qm, x2)
    _, jqx = scaled_J(Qx, eps)
    assert mat_eq(jqx, mat_mul(mat_mul(Qm, jx), mat_T(Qm)))
    # Same rho, because the rotation preserves the Euclidean norm.
    assert dot(Qx, Qx) == dot(x2, x2)

    # Anisotropic per-channel gain. y_i = gamma_i x_i / rho.
    # rho^3 (J_ik - J_ki) = -(gamma_i - gamma_k) x_i x_k / d for i != k.
    # Isotropic gamma kills the curl exactly. Anisotropic gamma does not,
    # and the curl is already present at epsilon = 0.
    gamma_iso = [Q(2), Q(2), Q(2)]
    gamma_an = [Q(1), Q(2), Q(5)]
    x = [Q(1), Q(-2), Q(3)]
    d = 3
    for eps in (Q(0), Q(1, 4)):
        dr2, _ = scaled_J(x, eps)  # d rho^2
        # rho^2 = dr2 / d, rho^3 J_ik = gamma_i * (rho^2 delta_ik - x_i x_k / d)
        # so d rho^3 J_ik = gamma_i * (dr2 delta_ik - x_i x_k)
        def d_rho3_J(gamma):
            M = [[Q(0) for _ in range(d)] for _ in range(d)]
            for i in range(d):
                for k in range(d):
                    M[i][k] = gamma[i] * ((dr2 if i == k else Q(0)) - x[i] * x[k])
            return M

        for gamma, expect_curl in ((gamma_iso, False), (gamma_an, True)):
            M = d_rho3_J(gamma)
            curl_max = Q(0)
            for i in range(d):
                for k in range(d):
                    if i == k:
                        assert M[i][k] - M[k][i] == 0
                        continue
                    got = M[i][k] - M[k][i]
                    # d * rho^3 (J_ik - J_ki) = -(gamma_i - gamma_k) x_i x_k
                    pred = -(gamma[i] - gamma[k]) * x[i] * x[k]
                    assert got == pred
                    if got != 0:
                        curl_max = max(curl_max, abs(got))
            assert (curl_max > 0) == expect_curl

    print("  ker J(eps=0) = span{x}; ker J(eps>0) = {0}.")
    print("  radial eigenvalue eps/rho^3; tangent eigenvalue 1/rho.")
    print("  P = (I + xx^T/(d eps))^{-1} exactly (Sherman-Morrison).")
    print("  isotropic J symmetric; anisotropic curl = -(γ_i-γ_k) x_i x_k / (d rho^3).")
    print("  unit sphere: zz^T + (I - zz^T) = I, spin -(3/4)z in the kernel.")
    print("  honeycomb beta=3/4 has transverse eigenvalue 1/4, not 0.")
    print("  J(Qx) = Q J(x) Q^T for the 3-4-5 rotation.")


# ---------------------------------------------------------------------------
# BeforeProjection: 1 radial conservative + 3 spin torque + 5 invisible
# ---------------------------------------------------------------------------

def sym0_basis():
    return [
        [[Q(1), Q(0), Q(0)], [Q(0), Q(-1), Q(0)], [Q(0), Q(0), Q(0)]],
        [[Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(0)], [Q(0), Q(0), Q(-1)]],
        [[Q(0), Q(1), Q(0)], [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(0)]],
        [[Q(0), Q(0), Q(1)], [Q(0), Q(0), Q(0)], [Q(1), Q(0), Q(0)]],
        [[Q(0), Q(0), Q(0)], [Q(0), Q(0), Q(1)], [Q(0), Q(1), Q(0)]],
    ]


def skew_basis():
    out = []
    for a, b in ((0, 1), (0, 2), (1, 2)):
        D = [[Q(0) for _ in range(3)] for _ in range(3)]
        D[a][b] = Q(1)
        D[b][a] = Q(-1)
        out.append(D)
    return out


def trace_D():
    return [[Q(1 if i == j else 0) for j in range(3)] for i in range(3)]


def section_before_projection():
    print("=== B. BeforeProjection 9 = 1 + 3 + 5 and curl split ===")
    # low(I) = -3 I_2, low|Sym0 = 0, low on the 3 skews is injective.
    Ltr = low(trace_D())
    assert cmat_eq(Ltr, [[C(-3), C(0)], [C(0), C(-3)]])
    for D in sym0_basis():
        assert cmat_eq(low(D), cmat_zero(2, 2))
    skew_lows = [low(D) for D in skew_basis()]
    # Pack 2x2 complex as 8 reals and demand rank 3, and each nonzero.
    rows = []
    for L in skew_lows:
        flat = []
        for i in range(2):
            for j in range(2):
                flat.append(L[i][j][0])
                flat.append(L[i][j][1])
        assert any(v != 0 for v in flat)
        rows.append(flat)
    assert rank_frac(rows) == 3

    # K on the 9 real basis matrices is linearly independent over R
    # inside M_8(C) ~= R^{128}, and each has trace zero.
    basis = [trace_D()] + skew_basis() + sym0_basis()
    assert len(basis) == 9
    packed = []
    for D in basis:
        M = K_mat(D)
        tr = czero()
        for i in range(8):
            tr = cadd(tr, M[i][i])
        assert tr == czero()
        packed.append(pack_real(M))
    assert rank_frac(packed) == 9

    # Observation identity: observe(K(D), r, z) = (1 - |r|^2 |z|^2) low(D).
    samples = [
        (C(1), [C(3, 5), C(4, 5)]),             # |z|=1, |r|=1, on the chart sphere
        (C(2), [C(3, 5), C(4, 5)]),             # |z|=1, |r|!=1
        (C(1, 2), [C(1, 3), C(1, 5)]),          # generic rational
        (C(3, 5), [C(0), C(0)]),                # z = 0
    ]
    for r, z in samples:
        pref = 1 - cabs2(r) * (cabs2(z[0]) + cabs2(z[1]))
        for D in basis:
            obs = observe(K_mat(D), r, z)
            L = low(D)
            expect = [[cscale(L[i][j], pref) for j in range(2)] for i in range(2)]
            assert cmat_eq(obs, expect)

    # On |r|=|z|=1 the whole 9D family is silent.
    # Off that locus, image rank is 4 (trace + skew); Sym0 stays silent.
    r_off, z_off = C(2), [C(1, 2), C(1, 3)]
    pref = 1 - cabs2(r_off) * (cabs2(z_off[0]) + cabs2(z_off[1]))
    assert pref != 0
    vis = []
    for D in [trace_D()] + skew_basis():
        obs = observe(K_mat(D), r_off, z_off)
        flat = []
        for i in range(2):
            for j in range(2):
                flat.extend(obs[i][j])
        vis.append(flat)
    assert rank_frac(vis) == 4
    for D in sym0_basis():
        assert cmat_eq(observe(K_mat(D), r_off, z_off), cmat_zero(2, 2))

    # Real vector fields on R^4. Trace response is the energy gradient.
    # Skew responses are pointwise orthogonal to x and have independent curls.
    x = [Q(3, 5), Q(3, 10), Q(-1, 2), Q(1, 5)]
    r2 = dot(x, x)
    assert r2 == Q(37, 50) and r2 != 1

    A_tr = realify_L(low(trace_D()))
    assert A_tr == mat_scale(eye(4), -3)  # low(I) = -3 I
    # BeforeProjection uses the normalized hidden axis, response = (|z|^2-1) z,
    # which is the k-direction whose low-image is -I, not -3I.
    # The trace line is the same direction: F_tr = (r^2 - 1) x = grad energy,
    # energy = (r^2 - 1)^2 / 4.
    J_tr = response_jac(mat_scale(eye(4), -1), x)  # F = (1-r^2)(-x) = (r^2-1)x
    assert frob2(antisym(J_tr)) == 0
    # And J_tr equals the Hessian of energy, checked against the closed form
    # d^2 energy = 2 x x^T + (r^2 - 1) I.
    H_energy = mat_add(mat_scale(outer(x, x), 2), mat_scale(eye(4), r2 - 1))
    assert mat_eq(J_tr, H_energy)

    curls = []
    for D in skew_basis():
        A = realify_L(low(D))
        Ax = mat_vec(A, x)
        # Pointwise tangential: x · A x = 0, hence x · F = 0 everywhere this holds
        # identically (proved below on a second point and by the 2-form).
        assert dot(x, Ax) == 0
        J = response_jac(A, x)
        Omega = antisym(J)
        assert frob2(Omega) > 0
        flat = [Omega[i][j] for i in range(4) for j in range(i)]
        curls.append(flat)
    assert rank_frac(curls) == 3

    # The tangential identity is algebraic, not a single-point accident.
    # For each skew generator, x |-> x · A x is the zero quadratic form.
    probe = [
        [Q(1), Q(0), Q(0), Q(0)],
        [Q(0), Q(1), Q(0), Q(0)],
        [Q(0), Q(0), Q(1), Q(0)],
        [Q(0), Q(0), Q(0), Q(1)],
        [Q(1), Q(1), Q(0), Q(0)],
        [Q(1), Q(0), Q(1), Q(0)],
        [Q(1), Q(0), Q(0), Q(1)],
        [Q(0), Q(1), Q(1), Q(0)],
        [Q(0), Q(1), Q(0), Q(1)],
        [Q(0), Q(0), Q(1), Q(1)],
        [Q(2, 3), Q(-1, 5), Q(4, 7), Q(-3, 2)],
    ]
    for D in skew_basis():
        A = realify_L(low(D))
        for p in probe:
            assert dot(p, mat_vec(A, p)) == 0

    # Push both fields through J_eps.
    # Trace (pure radial gradient): killed at eps=0, restored by eps/rho^3,
    # and the restored field stays curl-free.
    # Skew (pure tangent, curl nonzero): J F = F/rho exactly, and the curl of
    # the pushed field stays nonzero at eps=0 and at eps>0.
    def push_curl_scaled(F_at, JF, eps):
        """Rational matrix rho^3 Omega(G) for G = F / rho.
        rho^3 Omega(G)_ij = rho^2 Omega(F)_ij + (x_i F_j - x_j F_i) / (2 d).
        Omega = (DJ - DJ^T)/2 and grad(rho^{-1}) = -x / (d rho^3).
        """
        d = 4
        dr2, _ = scaled_J(x, eps)  # d rho^2
        rho2 = dr2 / d
        Om = antisym(JF)
        out = [[Q(0) for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(4):
                wedge = (x[i] * F_at[j] - x[j] * F_at[i]) / (2 * d)
                out[i][j] = rho2 * Om[i][j] + wedge
        return out

    # Trace field F = (r^2 - 1) x, Jacobian H_energy, value at x:
    F_tr = [(r2 - 1) * xi for xi in x]
    for eps in (Q(0), Q(1, 8), Q(2)):
        dr2, dr3J = scaled_J(x, eps)
        # d rho^3 J F = d rho^2 F - x (x·F)   because d rho^3 J = dr2 I - xx^T
        # and for a radial vector F = alpha x, this equals d * eps * F / alpha * alpha... 
        pushed = mat_vec(dr3J, F_tr)
        # Expected: d rho^3 * (eps / rho^3) F = d eps F.
        assert pushed == [d_eps * fi for d_eps, fi in zip([4 * eps] * 4, F_tr)]
        OmG = push_curl_scaled(F_tr, H_energy, eps)
        assert frob2(OmG) == 0

    for D in skew_basis():
        A = realify_L(low(D))
        F = mat_scale_vec = mat_vec(A, x)
        F = [(1 - r2) * fi for fi in F]
        JF = response_jac(A, x)
        assert dot(x, F) == 0
        for eps in (Q(0), Q(1, 8)):
            dr2, dr3J = scaled_J(x, eps)
            # J F = F / rho, i.e. d rho^3 J F = d rho^2 F.
            assert mat_vec(dr3J, F) == [dr2 * fi for fi in F]
            OmG = push_curl_scaled(F, JF, eps)
            assert frob2(OmG) > 0

    # Float cross-check of the product rule, one torque and the trace mode.
    # The certificate above is rational; this only guards the 1/2 in the wedge.
    def fd_antisym(field, x0, h=1e-7):
        n = len(x0)
        Jf = [[0.0] * n for _ in range(n)]
        for k in range(n):
            xp = x0[:]
            xm = x0[:]
            xp[k] += h
            xm[k] -= h
            fp, fm = field(xp), field(xm)
            for i in range(n):
                Jf[i][k] = (fp[i] - fm[i]) / (2 * h)
        return [[0.5 * (Jf[i][j] - Jf[j][i]) for j in range(n)] for i in range(n)]

    def max_abs_diff(A, B):
        return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))

    x_f = [float(v) for v in x]
    A0 = realify_L(low(skew_basis()[0]))
    A0f = [[float(A0[i][j]) for j in range(4)] for i in range(4)]

    def F_skew(p):
        r = sum(t * t for t in p)
        Ap = [sum(A0f[i][j] * p[j] for j in range(4)) for i in range(4)]
        return [(1.0 - r) * Ap[i] for i in range(4)]

    def G_of(eps_f):
        def field(p):
            r = sum(t * t for t in p)
            rho = math.sqrt(eps_f + r / 4.0)
            return [fi / rho for fi in F_skew(p)]
        return field

    for eps in (Q(0), Q(1, 8)):
        Fv = [(1 - r2) * fi for fi in mat_vec(A0, x)]
        JF = response_jac(A0, x)
        OmG = push_curl_scaled(Fv, JF, eps)
        rho2 = float((dot(x, x) + 4 * eps) / 4)
        rho3 = rho2 * math.sqrt(rho2)
        fd = fd_antisym(G_of(float(eps)), x_f)
        pred = [[float(OmG[i][j]) / rho3 for j in range(4)] for i in range(4)]
        assert max_abs_diff(fd, pred) < 1e-8
    # Trace push stays at numerical curl ~ 0.
    def G_tr(p):
        r = sum(t * t for t in p)
        rho = math.sqrt(float(Q(1, 8)) + r / 4.0)
        return [(r - 1.0) * p[i] / rho for i in range(4)]
    assert max(abs(v) for row in fd_antisym(G_tr, x_f) for v in row) < 1e-8

    print("  low(Sym^2_0) = 0, low(I) = -3 I, rank low(skew) = 3.")
    print("  rank_R K(M_3) = 9, each trace 0.")
    print("  observe(K(D)) = (1-|r|^2|z|^2) low(D) on rational samples.")
    print("  on the chart sphere the 9D family is silent; off it, rank 4.")
    print("  trace response = grad((|x|^2-1)^2/4), curl 0, purely radial.")
    print("  3 skew responses are pointwise tangential with independent curls.")
    print("  eps=0 kills the trace mode everywhere and only rescales the torque.")
    print("  pushed torque curl stays nonzero at eps=0 and eps>0; trace stays 0.")


# ---------------------------------------------------------------------------
# (c) Woodbury / Schur / Alike row-sum coupling
# ---------------------------------------------------------------------------

def update(c, k, scale, noise):
    pivot = noise + scale ** 2 * c[k][k]
    after = tuple(
        tuple(c[i][j] - scale ** 2 * c[i][k] * c[k][j] / pivot for j in range(2))
        for i in range(2)
    )
    return pivot, after


def scan(order, stale=False, cross=Q(1, 5)):
    A, U = Q(3, 5), Q(4, 5)
    B = Q(5, 13)
    scale = B / A
    beta = 1 - scale ** 2
    c = (
        (A * A * 2 + U * U, A * A * cross),
        (A * A * cross, A * A * 1 + U * U),
    )
    d = ((U * U, Q(0)), (Q(0), U * U))
    initial = c
    prod = Q(1)
    for k in order:
        p, c = update(initial if stale else c, k, scale, beta)
        q, d = update(d, k, scale, beta)
        prod *= p / q
    return prod


def row_sums(G):
    return [sum(row) for row in G]


def constant_row_sums(G):
    rs = row_sums(G)
    return all(v == rs[0] for v in rs)


def precision_spike(G, v, c):
    """(G^{-1} + c v v^T)^{-1}."""
    Ginv = mat_inv(G)
    prec = mat_add(Ginv, mat_scale(outer(v, v), c))
    return mat_inv(prec)


def section_schur_coupling():
    print("=== C. Woodbury-Schur coupling and Alike row-sum kernel ===")
    live = scan((0, 1), stale=False)
    swapped = scan((1, 0), stale=False)
    stale = scan((0, 1), stale=True)
    diag_live = scan((0, 1), stale=False, cross=Q(0))
    diag_stale = scan((0, 1), stale=True, cross=Q(0))
    assert live == swapped == Q(32761, 20736)
    assert stale - live == Q(25, 20736)
    assert diag_live == diag_stale == Q(16393, 10368)
    # Cross 0 is the frozen-pivot certificate. Cross 1/5 is not.
    assert live != diag_live

    # Alike kernel is constant row sums, not equicorrelation.
    # Block-diagonal SPD Gram, a=1/2 on two disjoint pairs, zeros elsewhere.
    a = Q(1, 2)
    G = [
        [Q(1), a, Q(0), Q(0)],
        [a, Q(1), Q(0), Q(0)],
        [Q(0), Q(0), Q(1), a],
        [Q(0), Q(0), a, Q(1)],
    ]
    assert constant_row_sums(G)
    assert G[0][1] != G[0][2]  # not equicorrelated
    # Leading minors positive.
    assert G[0][0] > 0
    assert det2([G[0][:2], G[1][:2]]) == Q(3, 4)
    # Consensus spike along 1 preserves the eigen-direction, hence row sums.
    ones = [Q(1), Q(1), Q(1), Q(1)]
    G_cons = precision_spike(G, ones, Q(1, 3))
    assert constant_row_sums(G_cons)
    # A radial spike along e_0 (an RMS kernel direction that is not 1) breaks it.
    e0 = [Q(1), Q(0), Q(0), Q(0)]
    G_mis = precision_spike(G, e0, Q(1, 3))
    assert not constant_row_sums(G_mis)
    # And e0 is not parallel to 1, so ker J at a latent x=e0 is not the Alike line.
    assert not all(e0[i] * ones[0] == e0[0] * ones[i] for i in range(4))

    # Orthogonal remix commutes with J (section A) but moves a Gram cross term.
    # Prior [[2, 1/5], [1/5, 1]] rotated by the 3-4-5 matrix changes the off-diagonal
    # and is a different matrix, so a "cross = 0" reading is not rotation-invariant.
    R = [[Q(3, 5), Q(-4, 5)], [Q(4, 5), Q(3, 5)]]
    Sigma = [[Q(2), Q(1, 5)], [Q(1, 5), Q(1)]]
    Sig_R = mat_mul(mat_mul(R, Sigma), mat_T(R))
    assert Sig_R[0][1] != Sigma[0][1]
    assert Sig_R != Sigma
    # Euclidean norm of each column is preserved as a quadratic form on vectors:
    v = [Q(1), Q(0)]
    Rv = mat_vec(R, v)
    assert dot(Rv, Rv) == dot(v, v)

    # Diagonal occupation Gram (cross 0) DOES make the frozen pivot exact,
    # already asserted. A Hadamard-type remix of that diagonal Gram creates cross.
    D0 = [[Q(2), Q(0)], [Q(0), Q(1)]]
    D_rot = mat_mul(mat_mul(R, D0), mat_T(R))
    assert D_rot[0][1] != 0

    print(f"  live Schur det gain {live} = reverse order; stale overshoot {stale - live}.")
    print(f"  cross 0: live = stale = {diag_live}.")
    print("  constant-row-sum Gram, not equicorrelated: consensus spike keeps G 1 ∥ 1.")
    print("  spike along e_0 breaks constant row sums.")
    print("  3-4-5 remix preserves RMSNorm (norm) and changes the Gram cross term.")


def main():
    section_rmsnorm_split()
    section_before_projection()
    section_schur_coupling()
    print("ORACLE_RMSNORM_RADIAL_SPLIT=PASS")
    print("RESIDUAL=0")
    print("ARITHMETIC=fractions.Fraction")


if __name__ == "__main__":
    main()
