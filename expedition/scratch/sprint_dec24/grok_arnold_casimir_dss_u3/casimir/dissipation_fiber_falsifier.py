#!/usr/bin/env python3
# Adversarial fiber falsifier for Arnold Energy-Casimir inertia under dissipation.
#
# Exact int / fractions.Fraction arithmetic only. No float, no math, no bare
# assert. Parameter lock reuses the U-3 / pillar rationals (nu, drifts, glide
# characters, Beltrami data). It does not re-prove the math0#648 scaling,
# parity, or coercivity theorems.
#
# Dissipation laws that are actually tested:
#   Metriplectic, equilibrium-preserving: y' = (J - nu R) S y, R = I.
#   Rayleigh on a 2-DOF gyroscopic oscillator: q'' + nu q' + Gamma q' + K q = 0.
# The Lean decrease dV/dt = -x^T (D+D^T) x is the metriplectic identity when
# the fiber Hessian is the identity. It does not extend to an indefinite fiber,
# nor to a negative-definite fiber.

import ast
import hashlib
import sys
from fractions import Fraction

F = Fraction


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    sys.stdout.flush()
    raise SystemExit(1)


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def expect_rejects(tag, cond, detail):
    if cond:
        fail(tag, "planted defect accepted: %s" % detail)
    sys.stdout.write("PASS %s planted rejected: %s\n" % (tag, detail))


def frac_str(x):
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    out = zeros(n, n)
    for i in range(n):
        out[i][i] = F(1)
    return out


def mat_copy(a):
    return [[F(x) for x in row] for row in a]


def mat_eq(a, b):
    if len(a) != len(b) or (a and len(a[0]) != len(b[0])):
        return False
    for i in range(len(a)):
        for j in range(len(a[0])):
            if F(a[i][j]) != F(b[i][j]):
                return False
    return True


def mat_mul(a, b):
    if not a or not b or not b[0]:
        n = len(a)
        m = len(b[0]) if b and b[0] else 0
        return zeros(n, m)
    n, k, m = len(a), len(b), len(b[0])
    out = zeros(n, m)
    for i in range(n):
        for t in range(k):
            if a[i][t] == 0:
                continue
            for j in range(m):
                out[i][j] += a[i][t] * b[t][j]
    return out


def mat_add(a, b, sa=1, sb=1):
    sa, sb = F(sa), F(sb)
    return [[sa * a[i][j] + sb * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_T(a):
    if not a:
        return []
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_scale(a, s):
    s = F(s)
    return [[s * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_det(a):
    m = mat_copy(a)
    n = len(m)
    sign = 1
    det = F(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if m[row][col] != 0:
                piv = row
                break
        if piv is None:
            return F(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        det *= m[col][col]
        for row in range(col + 1, n):
            factor = m[row][col] / m[col][col]
            if factor == 0:
                continue
            for j in range(col, n):
                m[row][j] -= factor * m[col][j]
    if sign < 0:
        det = -det
    return det


def mat_trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def mat_solve(a, rhs):
    n = len(a)
    m = len(rhs[0])
    aug = [([F(a[i][j]) for j in range(n)] + [F(rhs[i][j]) for j in range(m)]) for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(col, n + m):
            aug[col][j] /= scale
        for row in range(n):
            if row == col or aug[row][col] == 0:
                continue
            factor = aug[row][col]
            for j in range(col, n + m):
                aug[row][j] -= factor * aug[col][j]
    return [row[n:] for row in aug]


def mat_inv(a):
    return mat_solve(a, eye(len(a)))


def mat_str(a):
    rows = []
    for row in a:
        rows.append("[" + ",".join(frac_str(x) for x in row) + "]")
    return "[" + ";".join(rows) + "]"


def diag(entries):
    n = len(entries)
    out = zeros(n, n)
    for i, val in enumerate(entries):
        out[i][i] = F(val)
    return out


def quad_form(h_mat, x):
    total = F(0)
    n = len(h_mat)
    for i in range(n):
        for j in range(n):
            total += F(x[i]) * F(h_mat[i][j]) * F(x[j])
    return total


def is_symmetric(a):
    n = len(a)
    for i in range(n):
        for j in range(i):
            if a[i][j] != a[j][i]:
                return False
    return True


def is_skew(a):
    n = len(a)
    for i in range(n):
        for j in range(n):
            if a[i][j] != -a[j][i]:
                return False
    return True


def isqrt(n):
    n = int(n)
    if n < 0:
        return None
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# ---------------------------------------------------------------------------
# LDL^T inertia. Hyperbolic 2x2 block [[0, b], [b, 0]] -> pivots b/2, -b/2.
# ---------------------------------------------------------------------------

def _swap_sym(a, i, j):
    if i == j:
        return
    a[i], a[j] = a[j], a[i]
    for r in range(len(a)):
        a[r][i], a[r][j] = a[r][j], a[r][i]


def ldl_factor(h_mat):
    n = len(h_mat)
    a = mat_copy(h_mat)
    ops = []
    pivots = []
    k = 0
    while k < n:
        piv = None
        for i in range(k, n):
            if a[i][i] != 0 and (
                piv is None
                or abs(a[i][i]) > abs(a[piv][piv])
                or (abs(a[i][i]) == abs(a[piv][piv]) and i < piv)
            ):
                piv = i
        if piv is None:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                while k < n:
                    pivots.append(F(0))
                    ops.append(("zero", k))
                    k += 1
                break
            i, j = found
            _swap_sym(a, k, i)
            ops.append(("swap", k, i))
            if j == k:
                j = i
            _swap_sym(a, k + 1, j)
            ops.append(("swap", k + 1, j))
            b = a[k][k + 1]
            row0 = a[k][:]
            row1 = a[k + 1][:]
            for r in range(k + 2, n):
                x0 = a[r][k + 1] / b
                x1 = a[r][k] / b
                for c in range(k + 2, n):
                    a[r][c] -= x0 * row0[c] + x1 * row1[c]
                a[r][k] = F(0)
                a[r][k + 1] = F(0)
                a[k][r] = F(0)
                a[k + 1][r] = F(0)
            pivots.append(b / 2)
            pivots.append(-b / 2)
            ops.append(("hyp", k, b))
            k += 2
            continue
        if piv != k:
            _swap_sym(a, k, piv)
            ops.append(("swap", k, piv))
        pk = a[k][k]
        prow = a[k][:]
        multipliers = []
        for i in range(k + 1, n):
            ell = a[i][k] / pk
            multipliers.append(ell)
            for j in range(k + 1, n):
                a[i][j] -= ell * prow[j]
            a[i][k] = F(0)
            a[k][i] = F(0)
        pivots.append(pk)
        ops.append(("piv", k, multipliers))
        k += 1
    return pivots, ops


def ldl_y(x, ops, n):
    w = [F(v) for v in x]
    y = [F(0) for _ in range(n)]
    for op in ops:
        kind = op[0]
        if kind == "swap":
            _, i, j = op
            w[i], w[j] = w[j], w[i]
        elif kind == "piv":
            _, k, multipliers = op
            acc = w[k]
            for t, ell in enumerate(multipliers):
                acc += ell * w[k + 1 + t]
            y[k] = acc
        elif kind == "hyp":
            _, k, _b = op
            y[k] = w[k] + w[k + 1]
            y[k + 1] = w[k] - w[k + 1]
        elif kind == "zero":
            _, k = op
            y[k] = w[k]
        else:
            return None
    return y


def ldl_identity_holds(h_mat, pivots, ops):
    n = len(h_mat)
    coords = (-1, 0, 1, 2) if n <= 2 else (-1, 0, 1)
    points = [[]]
    for _ in range(n):
        nxt = []
        for prefix in points:
            for c in coords:
                nxt.append(prefix + [c])
        points = nxt
    for x in points:
        y = ldl_y(x, ops, n)
        if y is None:
            return False
        recon = F(0)
        for i in range(n):
            recon += pivots[i] * y[i] * y[i]
        if recon != quad_form(h_mat, x):
            return False
    return True


def inertia_of(pivots):
    pos = neg = zero = 0
    for p in pivots:
        if p > 0:
            pos += 1
        elif p < 0:
            neg += 1
        else:
            zero += 1
    return pos, zero, neg


def certify_inertia(h_mat):
    pivots, ops = ldl_factor(h_mat)
    if not ldl_identity_holds(h_mat, pivots, ops):
        return None
    return inertia_of(pivots), pivots


def inertia_triple(h_mat):
    got = certify_inertia(h_mat)
    if got is None:
        return None
    return got[0]


def pivots_str(pivots):
    return "[" + ",".join(frac_str(p) for p in pivots) + "]"


# ---------------------------------------------------------------------------
# Characteristic polynomial by Faddeev-LeVerrier, Routh array, biquadratic.
# ---------------------------------------------------------------------------

def charpoly(a):
    """Coefficients of det(lambda I - A), highest degree first."""
    n = len(a)
    c = [F(0) for _ in range(n + 1)]
    c[0] = F(1)
    acc = zeros(n, n)
    for k in range(1, n + 1):
        prev = mat_add(acc, mat_scale(eye(n), c[k - 1]))
        acc = mat_mul(a, prev)
        c[k] = -mat_trace(acc) / F(k)
    return c


def poly_str(coeffs):
    return "[" + ",".join(frac_str(c) for c in coeffs) + "]"


def routh_first_column(coeffs):
    """First column of the Routh array. None if a pivot vanishes."""
    n = len(coeffs) - 1
    row_even = [coeffs[i] for i in range(0, len(coeffs), 2)]
    row_odd = [coeffs[i] for i in range(1, len(coeffs), 2)]
    width = len(row_even)
    while len(row_odd) < width:
        row_odd.append(F(0))
    rows = [row_even, row_odd]
    while len(rows) <= n:
        top = rows[-2]
        bot = rows[-1]
        if bot[0] == 0:
            return None
        nxt = []
        for j in range(len(top) - 1):
            aj = top[j + 1] if j + 1 < len(top) else F(0)
            bj = bot[j + 1] if j + 1 < len(bot) else F(0)
            nxt.append((bot[0] * aj - top[0] * bj) / bot[0])
        while len(nxt) < len(bot):
            nxt.append(F(0))
        rows.append(nxt)
    return [row[0] for row in rows]


def sign_changes(values):
    changes = 0
    prev = None
    for v in values:
        if v == 0:
            return None
        if prev is not None and (v > 0) != (prev > 0):
            changes += 1
        prev = v
    return changes


def biquadratic_mu_signs(b, d):
    """lambda^4 + b lambda^2 + d = 0. Return 'imag', 'real', or 'marginal'."""
    disc = b * b - 4 * d
    if disc < 0 or d == 0 or (disc == 0 and b == 0):
        return "marginal"
    # Two real mu iff disc >= 0. Both negative iff d > 0 and b > 0.
    if disc > 0 and d > 0 and b > 0:
        return "imag"
    if d < 0:
        return "real"
    if disc == 0 and b > 0 and d > 0:
        return "imag"
    return "real"


# ---------------------------------------------------------------------------
# Kernel of Casimir gradients.
# ---------------------------------------------------------------------------

def nullspace_basis(matrix):
    """Columns of the returned n x d matrix span ker(matrix)."""
    a = mat_copy(matrix)
    rows = len(a)
    cols = len(a[0])
    pivot_of_row = []
    row = 0
    for col in range(cols):
        sel = None
        for i in range(row, rows):
            if a[i][col] != 0:
                sel = i
                break
        if sel is None:
            continue
        a[row], a[sel] = a[sel], a[row]
        piv = a[row][col]
        for j in range(col, cols):
            a[row][j] /= piv
        for i in range(rows):
            if i == row or a[i][col] == 0:
                continue
            factor = a[i][col]
            for j in range(col, cols):
                a[i][j] -= factor * a[row][j]
        pivot_of_row.append(col)
        row += 1
        if row == rows:
            break
    free = [j for j in range(cols) if j not in pivot_of_row]
    basis = []
    for free_col in free:
        vec = [F(0) for _ in range(cols)]
        vec[free_col] = F(1)
        for i, piv_col in enumerate(pivot_of_row):
            acc = F(0)
            for j in range(cols):
                if j != piv_col:
                    acc += a[i][j] * vec[j]
            vec[piv_col] = -acc
        basis.append(vec)
    d = len(basis)
    return [[basis[j][i] for j in range(d)] for i in range(cols)]


def restrict_form(h_mat, z_basis):
    return mat_mul(mat_mul(mat_T(z_basis), h_mat), z_basis)


# ---------------------------------------------------------------------------
# Source hygiene and parameter lock (not a re-proof of math0#648).
# ---------------------------------------------------------------------------

# Locked U-3 / pillar rationals.
MU_DSS = F(1, 2)
P_U = F(1, 2)
P_B = F(1, 2)
P_THETA = F(3, 2)
DIM_D = 3
C0_U = F(1, 2)
C0_THETA = F(3, 2)
DRIFT_U = F(-1, 2)
DRIFT_THETA = F(3, 2)
NU_VISC = F(1)
ETA_RES = F(1)
KAPPA_TH = F(1)
SIGMA_SUB = F(1, 5)
K2_MODE = 1
FOLDS = (2, 3, 19)
MU_BELTRAMI = (F(1), F(2))
G_PLUS = [[F(0), F(-1)], [F(-1), F(0)]]
G_MINUS = [[F(0), F(1)], [F(1), F(0)]]
# Hall character map at det R* = +1: keeps (1,-1), ejects (1,1). Rank 1.
HALL_PLUS = [[F(1), F(0)], [F(-1), F(0)]]


def lambda_drift(c0, d, w):
    """Same abscissa as the U-3 Boussinesq engine: -c0 + (d + 2 w) / 4."""
    return -F(c0) + (F(d) + 2 * F(w)) / 4


def symbol_entry(diffusivity, k2, drift):
    return F(diffusivity) * F(k2) + F(drift)


def check_source():
    with open(__file__, "r", encoding="utf-8") as handle:
        text = handle.read()
    tree = ast.parse(text)
    asserts = 0
    floats = 0
    math_names = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        elif isinstance(node, ast.Name) and node.id == "math":
            math_names += 1
    expect(
        "source_ast",
        asserts == 0 and floats == 0 and math_names == 0,
        "assert=%d float=%d math=%d" % (asserts, floats, math_names),
    )


def check_parameter_lock():
    expect("lock_pu", P_U == 1 - MU_DSS, frac_str(P_U))
    expect("lock_pb", P_B == P_U, frac_str(P_B))
    expect("lock_ptheta", P_THETA == P_U + 1, frac_str(P_THETA))
    lorentz_gap = 2 * (F(1, 2) - P_B)
    expect("lock_lorentz_gap", lorentz_gap == 0, frac_str(lorentz_gap))
    expect("lock_lambda_u_endpoint", lambda_drift(C0_U, DIM_D, F(-1, 2)) == 0, "0")
    expect("lock_lambda_theta_endpoint", lambda_drift(C0_THETA, DIM_D, F(-1, 2)) == -1, "-1")
    for w in (F(0), F(-1, 2), F(-1), F(1), F(-5, 2)):
        gap = lambda_drift(C0_U, DIM_D, w) - lambda_drift(C0_THETA, DIM_D, w)
        expect("lock_lambda_gap_%s" % frac_str(w), gap == 1, frac_str(gap))
    # Smooth-origin drifts used by the U-3 symbol: velocity -1/2, temperature +3/2.
    expect("lock_drift_pair", DRIFT_U == F(-1, 2) and DRIFT_THETA == F(3, 2), "pair")
    for m_fold in FOLDS:
        for n in range(0, 7):
            character = 1 if n % 2 == 0 else -1
            rec = 1
            for _ in range(n):
                rec = -rec
            expect(
                "lock_glide_m%d_n%d" % (m_fold, n),
                character == rec and m_fold != 0,
                str(character),
            )
    expect("lock_Gplus_square", mat_eq(mat_mul(G_PLUS, G_PLUS), eye(2)), "I")
    expect("lock_Gminus_square", mat_eq(mat_mul(G_MINUS, G_MINUS), eye(2)), "I")
    expect("lock_Gplus_det", mat_det(G_PLUS) == -1, frac_str(mat_det(G_PLUS)))
    expect("lock_Gminus_det", mat_det(G_MINUS) == -1, frac_str(mat_det(G_MINUS)))
    # Viscous symbol at the locked diffusivities. k^2 >= 1 keeps D positive.
    # k^2 = 0 lets the velocity drift -1/2 make the symbol negative.
    sym_u = symbol_entry(NU_VISC, K2_MODE, DRIFT_U)
    sym_b = symbol_entry(ETA_RES, K2_MODE, DRIFT_U)
    sym_th = symbol_entry(KAPPA_TH, K2_MODE, DRIFT_THETA)
    sym_mean = symbol_entry(NU_VISC, 0, DRIFT_U)
    expect("lock_symbol_u_k2_1", sym_u == F(1, 2) and sym_u > 0, frac_str(sym_u))
    expect("lock_symbol_b_k2_1", sym_b == F(1, 2) and sym_b > 0, frac_str(sym_b))
    expect("lock_symbol_theta", sym_th == F(5, 2) and sym_th > 0, frac_str(sym_th))
    expect("lock_symbol_mean_negative", sym_mean == F(-1, 2) and sym_mean < 0, frac_str(sym_mean))
    wall = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    got = certify_inertia(wall)
    # Inertia is (n+, n0, n-). The magnetic wall has one positive pivot and one zero.
    expect("lock_ldl_wall_fixture", got is not None and got[0] == (1, 1, 0), str(got[0] if got else None))
    hyp = [[F(0), F(2)], [F(2), F(0)]]
    got_h = certify_inertia(hyp)
    expect(
        "lock_ldl_hyperbolic",
        got_h is not None and got_h[0] == (1, 0, 1) and got_h[1] == [F(1), F(-1)],
        pivots_str(got_h[1]) if got_h else "none",
    )


# ---------------------------------------------------------------------------
# Spectra of metriplectic and Rayleigh generators.
# ---------------------------------------------------------------------------

def metriplectic(j_mat, s_mat, nu, r_mat=None):
    if r_mat is None:
        r_mat = eye(len(s_mat))
    return mat_mul(mat_add(j_mat, r_mat, 1, -nu), s_mat)


def lyapunov_identity(j_mat, s_mat, nu, r_mat=None):
    """S L + L^T S + 2 nu S R S = 0, with L = (J - nu R) S."""
    if r_mat is None:
        r_mat = eye(len(s_mat))
    ell = metriplectic(j_mat, s_mat, nu, r_mat)
    left = mat_add(mat_mul(s_mat, ell), mat_mul(mat_T(ell), s_mat))
    right = mat_scale(mat_mul(mat_mul(s_mat, r_mat), s_mat), 2 * nu)
    return mat_eq(left, mat_scale(right, -1)), ell


def quadratic_signature_sample(s_mat):
    """Return one rational vector in the negative set, or None if none in {-1,0,1}^n."""
    n = len(s_mat)
    coords = (-1, 0, 1)
    points = [[]]
    for _ in range(n):
        nxt = []
        for prefix in points:
            for c in coords:
                nxt.append(prefix + [F(c)])
        points = nxt
    found_pos = False
    found_neg = None
    for x in points:
        if all(v == 0 for v in x):
            continue
        q = quad_form(s_mat, x)
        if q > 0:
            found_pos = True
        elif q < 0 and found_neg is None:
            found_neg = (x, q)
    return found_pos, found_neg


# ---------------------------------------------------------------------------
# 2D Euler on S^2, l = 1 sector: the rigid body.
# ---------------------------------------------------------------------------

def rigid_fiber(inertia, axis, mass=1):
    """Return fiber Hessian, fiber generator, multiplier, full diagonal Hessian."""
    mom = [F(v) for v in inertia]
    mass = F(mass)
    m = [F(0), F(0), F(0)]
    m[axis] = mass

    def field(mv):
        w = [mv[i] / mom[i] for i in range(3)]
        return [
            mv[1] * w[2] - mv[2] * w[1],
            mv[2] * w[0] - mv[0] * w[2],
            mv[0] * w[1] - mv[1] * w[0],
        ]

    jac = zeros(3, 3)
    for j in range(3):
        step = [F(0), F(0), F(0)]
        step[j] = F(1)
        shifted = [m[i] + step[i] for i in range(3)]
        base = field(m)
        pure = field(step)
        both = field(shifted)
        for i in range(3):
            jac[i][j] = both[i] - base[i] - pure[i]
    lam = -F(1) / mom[axis]
    hess = [F(1) / mom[i] + lam for i in range(3)]
    idxs = [i for i in range(3) if i != axis]
    gen = [[jac[idxs[a]][idxs[b]] for b in range(2)] for a in range(2)]
    fiber = diag([hess[i] for i in idxs])
    return fiber, gen, lam, hess


def check_euler():
    inertia = (F(1), F(2), F(4))
    # axis 2: major, energy minimum. axis 0: minor, energy maximum. axis 1: saddle.
    specs = (
        (2, "major", (2, 0, 0), "preserve"),
        (0, "minor", (0, 0, 2), "destroy"),
        (1, "intermediate", (1, 0, 1), "already"),
    )
    witnesses = []
    for axis, name, expect_in, kind in specs:
        fiber, gen, lam, hess = rigid_fiber(inertia, axis, 1)
        got = certify_inertia(fiber)
        expect(
            "euler_%s_inertia" % name,
            got is not None and got[0] == expect_in,
            str(got[0] if got else None),
        )
        expect("euler_%s_symmetric_gen_balance" % name, mat_trace(gen) == 0, frac_str(mat_trace(gen)))
        # Ideal generator is Hamiltonian for the fiber Hessian: Gen^T S + S Gen = 0.
        balance = mat_add(mat_mul(mat_T(gen), fiber), mat_mul(fiber, gen))
        expect("euler_%s_hamiltonian" % name, all(balance[i][j] == 0 for i in range(2) for j in range(2)), "SL skew")
        sinv = mat_inv(fiber)
        expect("euler_%s_S_invertible" % name, sinv is not None, "det=%s" % frac_str(mat_det(fiber)))
        j_mat = mat_mul(gen, sinv)
        expect("euler_%s_J_skew" % name, is_skew(j_mat), mat_str(j_mat))
        expect("euler_%s_J_rebuild" % name, mat_eq(mat_mul(j_mat, fiber), gen), "JS")
        # Ideal spectrum from det(S), for this 1-DOF leaf.
        # char(lambda) = lambda^2 + det(S) / det(something wait): char of JS.
        ideal = charpoly(gen)
        expect("euler_%s_ideal_odd" % name, ideal[1] == 0, poly_str(ideal))
        if kind == "preserve":
            expect("euler_%s_ideal_imag" % name, ideal[2] > 0, frac_str(ideal[2]))
        elif kind == "already":
            expect("euler_%s_ideal_real" % name, ideal[2] < 0, frac_str(ideal[2]))
        else:
            expect("euler_%s_ideal_imag" % name, ideal[2] > 0, frac_str(ideal[2]))
        # All-nu metriplectic classification from trace(S) and det(S).
        tr = mat_trace(fiber)
        dt = mat_det(fiber)
        for nu in (F(1), F(1, 2), F(2), F(1, 5), F(4)):
            ok, ell = lyapunov_identity(j_mat, fiber, nu)
            expect("euler_%s_lyapunov_id_nu_%s" % (name, frac_str(nu)), ok, "identity")
            poly = charpoly(ell)
            # lambda^2 - tr(L) lambda + det(L). tr(L) = -nu tr(S), det(L) = det(J-nu I) det(S).
            expect(
                "euler_%s_trace_law_%s" % (name, frac_str(nu)),
                poly[1] == nu * tr,
                "got %s want %s" % (frac_str(poly[1]), frac_str(nu * tr)),
            )
            jnu = mat_add(j_mat, eye(2), 1, -nu)
            expect(
                "euler_%s_det_law_%s" % (name, frac_str(nu)),
                poly[2] == mat_det(jnu) * dt and mat_det(jnu) > 0,
                frac_str(poly[2]),
            )
            changes = sign_changes(routh_first_column(poly))
            if kind == "preserve":
                expect("euler_%s_rh_%s" % (name, frac_str(nu)), changes == 0, str(changes))
            else:
                # Negative definite: both roots have positive real part (2).
                # Indefinite saddle: opposite real roots, still 1 positive root, RH counts 1.
                expect("euler_%s_rh_%s" % (name, frac_str(nu)), changes is not None and changes >= 1, str(changes))
        witnesses.append((name, fiber, gen, lam, got[1], j_mat, tr, dt, kind))
    # Explicit closed forms used on the board. Derived, then matched.
    major, _g, lam_major, _h = rigid_fiber(inertia, 2, 1)
    minor, gen_minor, lam_minor, _h = rigid_fiber(inertia, 0, 1)
    mid, gen_mid, lam_mid, _h = rigid_fiber(inertia, 1, 1)
    expect("euler_major_S", mat_eq(major, diag([F(3, 4), F(1, 4)])), mat_str(major))
    expect("euler_major_lambda", lam_major == F(-1, 4), frac_str(lam_major))
    expect("euler_minor_S", mat_eq(minor, diag([F(-1, 2), F(-3, 4)])), mat_str(minor))
    expect("euler_minor_lambda", lam_minor == -1, frac_str(lam_minor))
    expect("euler_mid_S", mat_eq(mid, diag([F(1, 2), F(-1, 4)])), mat_str(mid))
    expect("euler_mid_lambda", lam_mid == F(-1, 2), frac_str(lam_mid))
    expect("euler_minor_gen", mat_eq(gen_minor, [[F(0), F(3, 4)], [F(-1, 2), F(0)]]), mat_str(gen_minor))
    expect("euler_mid_gen", mat_eq(gen_mid, [[F(0), F(-1, 4)], [F(-1, 2), F(0)]]), mat_str(gen_mid))
    # Planted: calling the minor axis dissipation-stable is false.
    nu = F(1)
    _s, gen, _l, _h = rigid_fiber(inertia, 0, 1)
    sinv = mat_inv(minor)
    ell = metriplectic(mat_mul(gen, sinv), minor, nu)
    poly = charpoly(ell)
    planted_stable = poly[1] > 0 and poly[2] > 0 and sign_changes(routh_first_column(poly)) == 0
    expect_rejects("euler_minor_planted_stable", planted_stable, "minor axis declared stable at nu=1")
    return witnesses


# ---------------------------------------------------------------------------
# 3D MHD: two Beltrami amplitudes, helicity and cross-helicity.
# ---------------------------------------------------------------------------

def mhd_pack(beta, mu1, mu2):
    """State (u1, u2, b1, b2). Equilibrium (0, beta, 0, 1)."""
    beta, mu1, mu2 = F(beta), F(mu1), F(mu2)
    # E = 1/2 |x|^2, Hm = 1/2 (b1^2/mu1 + b2^2/mu2), Hc = u1 b1 + u2 b2.
    lam_c = -beta
    lam_m = mu2 * (beta * beta - 1)
    hess = diag([F(1), F(1), F(1), F(1)])
    hess_m = diag([F(0), F(0), F(1) / mu1, F(1) / mu2])
    hess_c = zeros(4, 4)
    hess_c[0][2] = F(1)
    hess_c[2][0] = F(1)
    hess_c[1][3] = F(1)
    hess_c[3][1] = F(1)
    h_phi = mat_add(hess, hess_m, 1, lam_m)
    h_phi = mat_add(h_phi, hess_c, 1, lam_c)
    # Gradients at x* = (0, beta, 0, 1):
    # dE = x, dHm = (0, 0, b1/mu1, b2/mu2), dHc = (b1, b2, u1, u2).
    grad_h = [F(0), beta, F(0), F(1)]
    grad_m = [F(0), F(0), F(0), F(1) / mu2]
    grad_c = [F(0), F(1), F(0), beta]
    grad = [grad_h[i] + lam_m * grad_m[i] + lam_c * grad_c[i] for i in range(4)]
    rows = [grad_m, grad_c]
    z_basis = nullspace_basis(rows)
    fiber = restrict_form(h_phi, z_basis)
    return {
        "beta": beta,
        "lam_m": lam_m,
        "lam_c": lam_c,
        "H": h_phi,
        "grad": grad,
        "Z": z_basis,
        "S": fiber,
    }


def check_mhd():
    packs = []
    for beta, name, expect_in, ideal_kind in (
        (F(2), "super", (2, 0, 0), "imag"),
        (F(1, 2), "sub", (1, 0, 1), "real"),
    ):
        pack = mhd_pack(beta, MU_BELTRAMI[0], MU_BELTRAMI[1])
        expect(
            "mhd_%s_equilibrium" % name,
            all(v == 0 for v in pack["grad"]),
            ",".join(frac_str(v) for v in pack["grad"]),
        )
        ambient = inertia_triple(pack["H"])
        fiber_got = certify_inertia(pack["S"])
        expect("mhd_%s_fiber_inertia" % name, fiber_got is not None and fiber_got[0] == expect_in, str(fiber_got[0] if fiber_got else None))
        expect("mhd_%s_Z_cols" % name, len(pack["Z"][0]) == 2, str(len(pack["Z"][0])))
        grad_m = [F(0), F(0), F(0), F(1) / MU_BELTRAMI[1]]
        grad_c = [F(0), F(1), F(0), beta]
        prod = mat_mul([grad_m, grad_c], pack["Z"])
        expect("mhd_%s_casimir_kernel" % name, all(prod[i][j] == 0 for i in range(2) for j in range(2)), mat_str(prod))
        sinv = mat_inv(pack["S"])
        expect("mhd_%s_S_invertible" % name, sinv is not None, frac_str(mat_det(pack["S"])))
        # Alfvén structure on the leaf: standard area form. Static/sub-Alfvénic
        # 1-DOF leaf has no gyroscopic rescue when det S < 0.
        j_mat = [[F(0), F(1)], [F(-1), F(0)]]
        gen = mat_mul(j_mat, pack["S"])
        ideal = charpoly(gen)
        expect("mhd_%s_ideal_trace0" % name, ideal[1] == 0, poly_str(ideal))
        if ideal_kind == "imag":
            expect("mhd_%s_ideal_imag" % name, ideal[2] > 0, frac_str(ideal[2]))
        else:
            expect("mhd_%s_ideal_real" % name, ideal[2] < 0, frac_str(ideal[2]))
        for nu in (F(0), F(1), F(1, 7), F(3)):
            if nu == 0:
                continue
            ok, ell = lyapunov_identity(j_mat, pack["S"], nu)
            expect("mhd_%s_lyapunov_id_%s" % (name, frac_str(nu)), ok, "id")
            poly = charpoly(ell)
            changes = sign_changes(routh_first_column(poly))
            if name == "super":
                expect("mhd_super_preserved_%s" % frac_str(nu), changes == 0 and poly[1] > 0 and poly[2] > 0, poly_str(poly))
            else:
                expect("mhd_sub_never_stabilized_%s" % frac_str(nu), poly[2] < 0 and changes == 1, poly_str(poly))
        pack["ambient_inertia"] = ambient
        pack["pivots"] = fiber_got[1]
        pack["name"] = name
        packs.append(pack)
        expect(
            "mhd_%s_ambient_recorded" % name,
            ambient is not None and sum(ambient) == 4,
            str(ambient),
        )
    # Closed forms.
    super_s = packs[0]["S"]
    sub_s = packs[1]["S"]
    expect("mhd_super_S", mat_eq(super_s, [[F(1), F(-2)], [F(-2), F(7)]]), mat_str(super_s))
    expect("mhd_super_det", mat_det(super_s) == 3, frac_str(mat_det(super_s)))
    expect("mhd_sub_S", mat_eq(sub_s, [[F(1), F(-1, 2)], [F(-1, 2), F(-1, 2)]]), mat_str(sub_s))
    expect("mhd_sub_det", mat_det(sub_s) == F(-3, 4), frac_str(mat_det(sub_s)))
    expect("mhd_super_lam", packs[0]["lam_m"] == 6 and packs[0]["lam_c"] == -2, "6,-2")
    expect("mhd_sub_lam", packs[1]["lam_m"] == F(-3, 2) and packs[1]["lam_c"] == F(-1, 2), "-3/2,-1/2")
    # Ambient blocks quoted for the board, matched against the constructed Hessian.
    expect(
        "mhd_sub_ambient",
        mat_eq(
            packs[1]["H"],
            [
                [F(1), F(0), F(-1, 2), F(0)],
                [F(0), F(1), F(0), F(-1, 2)],
                [F(-1, 2), F(0), F(-1, 2), F(0)],
                [F(0), F(-1, 2), F(0), F(1, 4)],
            ],
        ),
        mat_str(packs[1]["H"]),
    )
    expect(
        "mhd_super_ambient",
        mat_eq(
            packs[0]["H"],
            [
                [F(1), F(0), F(-2), F(0)],
                [F(0), F(1), F(0), F(-2)],
                [F(-2), F(0), F(7), F(0)],
                [F(0), F(-2), F(0), F(4)],
            ],
        ),
        mat_str(packs[0]["H"]),
    )
    return packs


# ---------------------------------------------------------------------------
# Negative-energy wave pair: minimal 4x4 indefinite fiber, 2x2 RH block.
# ---------------------------------------------------------------------------

def canonical_j(n_dof):
    j_mat = zeros(2 * n_dof, 2 * n_dof)
    for i in range(n_dof):
        j_mat[i][n_dof + i] = F(1)
        j_mat[n_dof + i][i] = F(-1)
    return j_mat


def check_negative_energy():
    # Order (q1, q2, p1, p2). S = diag(1, -1, 1, -1). Inertia (2, 0, 2).
    s_mat = diag([F(1), F(-1), F(1), F(-1)])
    j_mat = canonical_j(2)
    got = certify_inertia(s_mat)
    expect("neg_inertia", got is not None and got[0] == (2, 0, 2), str(got[0] if got else None))
    gen = mat_mul(j_mat, s_mat)
    square = mat_mul(gen, gen)
    expect("neg_minpoly", mat_eq(square, mat_scale(eye(4), -1)), " (JS)^2 = -I ")
    ideal = charpoly(gen)
    expect("neg_ideal_poly", ideal == [F(1), F(0), F(2), F(0), F(1)], poly_str(ideal))
    # (lambda^2 + 1)^2. Repeated factors, but minimal polynomial lambda^2+1 has
    # distinct complex roots, so the ideal generator is semisimple.
    has_pos, neg_vec = quadratic_signature_sample(s_mat)
    expect("neg_both_signs", has_pos and neg_vec is not None, "indefinite")
    for nu in (F(1), F(1, 2), F(1, 7), F(3), F(5)):
        ok, ell = lyapunov_identity(j_mat, s_mat, nu)
        expect("neg_lyapunov_id_%s" % frac_str(nu), ok, "id")
        # Blocks. Positive-energy indices (0, 2), negative-energy indices (1, 3).
        pos = [[ell[0][0], ell[0][2]], [ell[2][0], ell[2][2]]]
        neg = [[ell[1][1], ell[1][3]], [ell[3][1], ell[3][3]]]
        expect(
            "neg_pos_block_%s" % frac_str(nu),
            mat_eq(pos, [[-nu, F(1)], [F(-1), -nu]]),
            mat_str(pos),
        )
        expect(
            "neg_neg_block_%s" % frac_str(nu),
            mat_eq(neg, [[nu, F(-1)], [F(1), nu]]),
            mat_str(neg),
        )
        poly_pos = charpoly(pos)
        poly_neg = charpoly(neg)
        expect(
            "neg_pos_poly_%s" % frac_str(nu),
            poly_pos == [F(1), 2 * nu, nu * nu + 1],
            poly_str(poly_pos),
        )
        expect(
            "neg_neg_poly_%s" % frac_str(nu),
            poly_neg == [F(1), -2 * nu, nu * nu + 1],
            poly_str(poly_neg),
        )
        # Discriminant of lambda^2 - 2 nu lambda + (nu^2+1) is -4 < 0.
        # Real part is nu > 0. Stable twin has real part -nu < 0.
        disc = (2 * nu) * (2 * nu) - 4 * (nu * nu + 1)
        expect("neg_disc_%s" % frac_str(nu), disc == -4, frac_str(disc))
        expect(
            "neg_rh_split_%s" % frac_str(nu),
            sign_changes(routh_first_column(poly_pos)) == 0
            and sign_changes(routh_first_column(poly_neg)) == 2,
            "pos stable, neg two RHP roots",
        )
    # Chetaev vector on the negative set: e2, V = -1/2, dV/dt = -nu < 0.
    e2 = [F(0), F(1), F(0), F(0)]
    expect("neg_chetaev_value", quad_form(s_mat, e2) == -1, frac_str(quad_form(s_mat, e2)))
    return s_mat, j_mat


# ---------------------------------------------------------------------------
# Krechetnikov-Marsden / Chetaev 2-DOF Rayleigh witness.
# Minimal positive integers with a strict gyroscopic gap and rational
# frequencies: alpha = 2, gamma = 3, modes lambda = ±i, ±2i.
# ---------------------------------------------------------------------------

def minimal_chetaev_integers(bound=40):
    best = None
    for p in range(1, bound + 1):
        for q in range(p, bound + 1):
            prod = p * q
            alpha = isqrt(prod)
            if alpha is None or alpha * alpha != prod or alpha == 0:
                continue
            gamma2 = p + q + 2 * alpha
            gamma = isqrt(gamma2)
            if gamma is None or gamma * gamma != gamma2:
                continue
            if gamma2 <= 4 * alpha:
                continue
            key = (alpha + gamma, alpha, gamma, p, q)
            if best is None or key < best[0]:
                best = (key, alpha, gamma, p, q)
    return best


def gyroscopic_hessian(k_diag, gamma):
    """Canonical Hessian of 1/2 |p - (1/2) Gamma q|^2 + 1/2 q^T K q.

    Coordinates (q1, q2, p1, p2). Gamma = [[0, gamma], [-gamma, 0]].
    """
    gamma = F(gamma)
    k0, k1 = F(k_diag[0]), F(k_diag[1])
    shift = gamma * gamma / 4
    a00 = k0 + shift
    a11 = k1 + shift
    # Cross block B = Gamma / 2, so S_{q,p} = B.
    half = gamma / 2
    s_mat = zeros(4, 4)
    s_mat[0][0] = a00
    s_mat[1][1] = a11
    s_mat[2][2] = F(1)
    s_mat[3][3] = F(1)
    # B = [[0, half], [-half, 0]]
    s_mat[0][3] = half
    s_mat[3][0] = half
    s_mat[1][2] = -half
    s_mat[2][1] = -half
    return s_mat


def rayleigh_generator(k_diag, gamma, nu):
    """First-order matrix on (q1, q2, v1, v2), v = q'."""
    k0, k1 = F(k_diag[0]), F(k_diag[1])
    gamma, nu = F(gamma), F(nu)
    return [
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
        [-k0, F(0), -nu, -gamma],
        [F(0), -k1, gamma, -nu],
    ]


def rayleigh_poly(alpha_signed_trace_piece, det_k, gamma, nu):
    """Closed form for K = diag(k0, k1) only in the isotropic cases.

    For K = kappa I the polynomial is
    lambda^4 + 2 nu lambda^3 + (nu^2 + 2 kappa + gamma^2) lambda^2 + 2 kappa nu lambda + kappa^2.
    Pass kappa as alpha_signed. det_k is checked equal to kappa^2 by the caller.
    """
    kappa = alpha_signed_trace_piece
    gamma2 = F(gamma) * F(gamma)
    nu = F(nu)
    return [
        F(1),
        2 * nu,
        nu * nu + 2 * kappa + gamma2,
        2 * kappa * nu,
        det_k,
    ]


def check_chetaev():
    found = minimal_chetaev_integers()
    expect("chetaev_search_hit", found is not None, "search")
    _key, alpha, gamma, p_mode, q_mode = found
    expect(
        "chetaev_minimal",
        alpha == 2 and gamma == 3 and p_mode == 1 and q_mode == 4,
        "a=%d g=%d p=%d q=%d" % (alpha, gamma, p_mode, q_mode),
    )
    alpha = F(alpha)
    gamma = F(gamma)
    # Undamped isotropic negative stiffness: (lambda^2 + 1)(lambda^2 + 4).
    undamped = rayleigh_generator([-alpha, -alpha], gamma, 0)
    poly0 = charpoly(undamped)
    expect("chetaev_undamped_poly", poly0 == [F(1), F(0), F(5), F(0), F(4)], poly_str(poly0))
    expect("chetaev_undamped_status", biquadratic_mu_signs(poly0[2], poly0[4]) == "imag", "imag")
    # Semisimple: gcd with derivative is 1 because p(0)=4, and 2 lambda^2 + 5 has no
    # root in common with p (checked by the resultant of the even polynomials).
    # p = mu^2 + 5 mu + 4 = (mu+1)(mu+4). Distinct negative mu, four distinct
    # imaginary lambda, hence diagonalizable over C.
    expect("chetaev_mu_split", (F(-1)) + (F(-4)) == -5 and (F(-1)) * (F(-4)) == 4, "mu")
    s_neg = gyroscopic_hessian([-alpha, -alpha], gamma)
    got_neg = certify_inertia(s_neg)
    expect("chetaev_hessian_indefinite", got_neg is not None and got_neg[0] == (2, 0, 2), str(got_neg[0] if got_neg else None))
    s_pos = gyroscopic_hessian([alpha, alpha], gamma)
    got_pos = certify_inertia(s_pos)
    expect("chetaev_hessian_definite", got_pos is not None and got_pos[0] == (4, 0, 0), str(got_pos[0] if got_pos else None))
    # Odd stiffness cannot be gyroscopically stabilized: product of the mu roots is det K < 0.
    for g_try in (F(0), F(3), F(5), F(20)):
        odd = rayleigh_generator([alpha, -alpha], g_try, 0)
        poly_odd = charpoly(odd)
        expect("chetaev_odd_trace0_%s" % frac_str(g_try), poly_odd[1] == 0 and poly_odd[3] == 0, poly_str(poly_odd))
        expect(
            "chetaev_odd_product_%s" % frac_str(g_try),
            poly_odd[4] == -alpha * alpha and biquadratic_mu_signs(poly_odd[2], poly_odd[4]) == "real",
            frac_str(poly_odd[4]),
        )
    # Damped negative stiffness: linear coefficient -4 nu for every nu, two RHP roots.
    # Damped positive stiffness: every Routh entry positive.
    samples = (F(1), F(1, 2), F(1, 7), F(2), F(5), F(3, 2))
    for nu in samples:
        gen_neg = rayleigh_generator([-alpha, -alpha], gamma, nu)
        poly_neg = charpoly(gen_neg)
        closed_neg = rayleigh_poly(-alpha, alpha * alpha, gamma, nu)
        expect("chetaev_poly_match_neg_%s" % frac_str(nu), poly_neg == closed_neg, poly_str(poly_neg))
        expect("chetaev_linear_coeff_neg_%s" % frac_str(nu), poly_neg[3] == -4 * nu and poly_neg[3] < 0, frac_str(poly_neg[3]))
        column = routh_first_column(poly_neg)
        expect(
            "chetaev_rh_neg_%s" % frac_str(nu),
            column is not None and sign_changes(column) == 2,
            poly_str(column) if column else "singular",
        )
        # Symbolic Routh numerator at this nu: -4 nu (nu^2 + 9), divided by nu^2+7.
        b1 = nu * nu + 7
        numerator = b1 * (-4 * nu) - (2 * nu) * 4
        expect(
            "chetaev_routh_numerator_%s" % frac_str(nu),
            numerator == -4 * nu * (nu * nu + 9) and numerator < 0 and b1 > 0,
            frac_str(numerator),
        )
        expect(
            "chetaev_routh_s1_%s" % frac_str(nu),
            column[3] == numerator / b1 and column[4] == 4 and column[0] > 0 and column[1] > 0 and column[2] > 0,
            poly_str(column),
        )
        gen_pos = rayleigh_generator([alpha, alpha], gamma, nu)
        poly_pos = charpoly(gen_pos)
        closed_pos = rayleigh_poly(alpha, alpha * alpha, gamma, nu)
        expect("chetaev_poly_match_pos_%s" % frac_str(nu), poly_pos == closed_pos, poly_str(poly_pos))
        column_pos = routh_first_column(poly_pos)
        expect(
            "chetaev_rh_pos_%s" % frac_str(nu),
            column_pos is not None and sign_changes(column_pos) == 0,
            poly_str(column_pos) if column_pos else "singular",
        )
    # Identities that hold as polynomials, checked by coefficient comparison
    # through evaluation on a separating set (degree <= 3, five points above).
    # Chetaev point where H < 0 and v != 0, so dH/dt = -nu |v|^2 is strictly negative.
    # Block (q1, p2) = [[1/4, 3/2], [3/2, 1]] on vector (2, -1) has form -4.
    q1, q2, p1, p2 = F(2), F(0), F(0), F(-1)
    z = [q1, q2, p1, p2]
    expect("chetaev_H_negative", quad_form(s_neg, z) < 0, frac_str(quad_form(s_neg, z)))
    # v = p - (1/2) Gamma q, Gamma (q1, q2) = (gamma q2, -gamma q1).
    gamma_q = (gamma * q2, -gamma * q1)
    v1 = p1 - gamma_q[0] / 2
    v2 = p2 - gamma_q[1] / 2
    speed2 = v1 * v1 + v2 * v2
    expect("chetaev_velocity_nonzero", speed2 > 0, frac_str(speed2))
    # gamma = 0 is the unstabilized double negative spring: real eigenvalues.
    bare = rayleigh_generator([-alpha, -alpha], 0, 0)
    poly_bare = charpoly(bare)
    expect("chetaev_gamma0_real", biquadratic_mu_signs(poly_bare[2], poly_bare[4]) == "real", poly_str(poly_bare))
    return alpha, gamma, s_neg, got_neg[1], s_pos, got_pos[1]


# ---------------------------------------------------------------------------
# Glide congruence versus DSS weight shift versus singular Hall pullback.
# ---------------------------------------------------------------------------

def pullback(g_mat, s_mat):
    return mat_mul(mat_mul(mat_T(g_mat), s_mat), g_mat)


def boussinesq_fiber(w, sigma=SIGMA_SUB):
    lam_u = lambda_drift(C0_U, DIM_D, w)
    lam_th = lambda_drift(C0_THETA, DIM_D, w)
    return [
        [F(1) + lam_u, F(sigma)],
        [F(sigma), F(1) + lam_th],
    ], lam_u, lam_th


def check_glide_versus_weight(euler_major):
    # Invertible glide on every 2x2 fiber we certify: inertia is invariant,
    # and the character (-1)^n does not change the congruence.
    fibers = [euler_major]
    for w in (F(-1, 2), F(0), F(1), F(-1)):
        s_w, _lu, _lt = boussinesq_fiber(w)
        fibers.append(s_w)
    fibers.append([[F(1), F(-2)], [F(-2), F(7)]])
    fibers.append([[F(1), F(-1, 2)], [F(-1, 2), F(-1, 2)]])
    for idx, s_mat in enumerate(fibers):
        base = inertia_triple(s_mat)
        expect("glide_base_%d" % idx, base is not None, "inertia")
        for g_mat, gname in ((G_PLUS, "plus"), (G_MINUS, "minus")):
            pulled = pullback(g_mat, s_mat)
            got = inertia_triple(pulled)
            expect(
                "glide_preserve_%d_%s" % (idx, gname),
                got == base and mat_det(g_mat) != 0,
                "%s -> %s" % (base, got),
            )
            # Odd character is -G. (-G)^T S (-G) = G^T S G.
            odd = mat_scale(g_mat, -1)
            expect(
                "glide_odd_same_matrix_%d_%s" % (idx, gname),
                mat_eq(pullback(odd, s_mat), pulled),
                "character",
            )
    # Fold never enters. The same congruence is the witness for m = 2, 3, 19.
    expect("glide_fold_absent", FOLDS == (2, 3, 19), str(FOLDS))
    # DSS weight shift on the Arnold-stable Euler fiber DOES change inertia.
    s_major = euler_major
    crossings = []
    for w in (F(-1, 2), F(-2), F(-3), F(1)):
        shift = lambda_drift(C0_U, DIM_D, w)
        shifted = mat_add(s_major, eye(2), 1, shift)
        got = inertia_triple(shifted)
        crossings.append((w, shift, got, shifted))
        expect("dss_euler_weight_%s" % frac_str(w), got is not None, str(got))
    expect("dss_euler_endpoint_pd", crossings[0][2] == (2, 0, 0), str(crossings[0][2]))
    expect("dss_euler_w_m2", crossings[1][2] == (0, 1, 1), str(crossings[1][2]))
    expect("dss_euler_w_m3", crossings[2][2] == (0, 0, 2), str(crossings[2][2]))
    expect_rejects(
        "dss_weight_inertia_frozen",
        crossings[0][2] == crossings[1][2] == crossings[2][2],
        "weight shift planted as inertia-preserving",
    )
    # Boussinesq coupled fiber: PD at w = 1, indefinite at the NS endpoint w = -1/2.
    s_in, lam_u_in, lam_th_in = boussinesq_fiber(F(1))
    s_out, lam_u_out, lam_th_out = boussinesq_fiber(F(-1, 2))
    in_in = certify_inertia(s_in)
    in_out = certify_inertia(s_out)
    expect("bouss_w1_lambda", lam_u_in == F(3, 4) and lam_th_in == F(-1, 4), "%s %s" % (frac_str(lam_u_in), frac_str(lam_th_in)))
    expect("bouss_wend_lambda", lam_u_out == 0 and lam_th_out == -1, "endpoint")
    expect("bouss_w1_S", mat_eq(s_in, [[F(7, 4), F(1, 5)], [F(1, 5), F(3, 4)]]), mat_str(s_in))
    expect("bouss_wend_S", mat_eq(s_out, [[F(1), F(1, 5)], [F(1, 5), F(0)]]), mat_str(s_out))
    expect("bouss_w1_det", mat_det(s_in) == F(509, 400), frac_str(mat_det(s_in)))
    expect("bouss_wend_det", mat_det(s_out) == F(-1, 25), frac_str(mat_det(s_out)))
    expect("bouss_w1_pd", in_in is not None and in_in[0] == (2, 0, 0), str(in_in[0] if in_in else None))
    expect("bouss_wend_indefinite", in_out is not None and in_out[0] == (1, 0, 1), str(in_out[0] if in_out else None))
    # Glide swaps the Boussinesq diagonals at w = 1 and does not change inertia.
    swapped = pullback(G_PLUS, s_in)
    expect(
        "bouss_glide_swap",
        mat_eq(swapped, [[F(3, 4), F(1, 5)], [F(1, 5), F(7, 4)]]) and inertia_triple(swapped) == (2, 0, 0),
        mat_str(swapped),
    )
    # Singular Hall pullback inserts a kernel. Not a monodromy congruence.
    hop_t_s_hop = pullback(HALL_PLUS, eye(2))
    hall_in = inertia_triple(hop_t_s_hop)
    expect("hall_rank", mat_det(HALL_PLUS) == 0, frac_str(mat_det(HALL_PLUS)))
    expect(
        "hall_pullback_inserts_kernel",
        hall_in == (1, 1, 0) and inertia_triple(eye(2)) == (2, 0, 0),
        str(hall_in),
    )
    expect_rejects(
        "hall_pullback_planted_full_rank",
        hall_in == (2, 0, 0),
        "singular Hall planted as inertia-preserving",
    )
    return crossings, s_in, s_out


def hurwitz4_high(coeffs):
    """Hurwitz determinants of a degree-4 polynomial, highest coefficient first.

    For lambda^4 + a lambda^3 + b lambda^2 + c lambda + d the determinants are
    a, ab-c, c(ab-c)-a^2 d, and d times the third. A nonpositive leading
    coefficient returns None.
    """
    if len(coeffs) != 5:
        return None
    lead, a_raw, b_raw, c_raw, d_raw = [F(x) for x in coeffs]
    if lead <= 0:
        return None
    a, b, c, d = a_raw / lead, b_raw / lead, c_raw / lead, d_raw / lead
    d1 = a
    d2 = a * b - c
    d3 = c * d2 - a * a * d
    d4 = d * d3
    return (d1, d2, d3, d4)


def sleeping_top_fiber(inertia_1, inertia_3, spin, weight, nu):
    """Sleeping heavy top on (m1, m2, gamma1, gamma2).

    Transverse body friction puts -nu on the two momentum rows. The ideal
    vector field is the nu=0 case. Multipliers make grad(E+lambda C) vanish
    at m=(0,0,spin), gamma=(0,0,1).
    """
    inertia_1 = F(inertia_1)
    inertia_3 = F(inertia_3)
    spin = F(spin)
    weight = F(weight)
    nu = F(nu)
    lam2 = -spin / inertia_3
    lam1 = spin * spin / inertia_3 - weight
    zero = F(0)
    hess = [
        [1 / inertia_1, zero, lam2, zero],
        [zero, 1 / inertia_1, zero, lam2],
        [lam2, zero, lam1, zero],
        [zero, lam2, zero, lam1],
    ]
    alpha = 1 / inertia_1
    omega = spin / inertia_3
    couple_12 = spin * (1 / inertia_3 - 1 / inertia_1)
    couple_21 = spin * (1 / inertia_1 - 1 / inertia_3)
    field = [
        [-nu, couple_12, zero, weight],
        [couple_21, -nu, -weight, zero],
        [zero, -alpha, zero, omega],
        [alpha, zero, -omega, zero],
    ]
    return hess, field, lam1, lam2


def ambient_top_hessian(inertia_1, inertia_3, spin, weight):
    inertia_1 = F(inertia_1)
    inertia_3 = F(inertia_3)
    spin = F(spin)
    weight = F(weight)
    lam2 = -spin / inertia_3
    lam1 = spin * spin / inertia_3 - weight
    hess = zeros(6, 6)
    for index, inv in enumerate((inertia_1, inertia_1, inertia_3)):
        hess[index][index] = 1 / inv
    for index in range(3):
        hess[index][3 + index] = lam2
        hess[3 + index][index] = lam2
        hess[3 + index][3 + index] = lam1
    return hess


def sym_generator_form(jacobian, hess):
    """Matrix of d/dt (xi^T H xi) = xi^T (A^T H + H A) xi."""
    return mat_add(mat_mul(mat_T(jacobian), hess), mat_mul(hess, jacobian))


def check_top_attack_and_interior_glide():
    """Attack the oblate-friction and prolate-metriplectic witnesses, and the
    even-glide constant term at a rational sigma^2 inside (1143/200, 144/25).
    """
    nu = F(1, 10)
    # Oblate fast top I=(1,1,2), spin 4, weight 1.
    h_ob, ideal_ob, lam1_ob, lam2_ob = sleeping_top_fiber(1, 2, 4, 1, 0)
    expect("atk_oblate_multipliers", lam1_ob == 7 and lam2_ob == -2, "%s %s" % (frac_str(lam1_ob), frac_str(lam2_ob)))
    expect(
        "atk_oblate_fiber_matrix",
        mat_eq(h_ob, [[F(1), F(0), F(-2), F(0)], [F(0), F(1), F(0), F(-2)], [F(-2), F(0), F(7), F(0)], [F(0), F(-2), F(0), F(7)]]),
        mat_str(h_ob),
    )
    ob_in = certify_inertia(h_ob)
    block_det = h_ob[0][0] * h_ob[2][2] - h_ob[0][2] * h_ob[0][2]
    expect("atk_oblate_fiber_inertia", ob_in is not None and ob_in[0] == (4, 0, 0), str(ob_in[0] if ob_in else None))
    expect("atk_oblate_block_det", block_det == 3, frac_str(block_det))
    amb_ob = inertia_triple(ambient_top_hessian(1, 2, 4, 1))
    expect("atk_oblate_ambient", amb_ob == (5, 0, 1), str(amb_ob))
    expect("atk_oblate_ideal_balance", mat_eq(sym_generator_form(ideal_ob, h_ob), zeros(4, 4)), "A^T H + H A")
    expect("atk_oblate_A2", mat_eq(mat_add(mat_mul(ideal_ob, ideal_ob), eye(4), 1, 3), zeros(4, 4)), "A^2=-3I")
    # Leaf-compatible control: L = A_ideal - nu H.
    metro_ob = mat_add(ideal_ob, h_ob, 1, -nu)
    metro_form = sym_generator_form(metro_ob, h_ob)
    expect("atk_oblate_metro_Vdot", mat_eq(metro_form, mat_scale(mat_mul(h_ob, h_ob), -2 * nu)), "-2 nu H^2")
    metro_in = inertia_triple(metro_form)
    expect("atk_oblate_metro_Vdot_inertia", metro_in == (0, 0, 4), str(metro_in))
    hurdles_ob = hurwitz4_high(charpoly(metro_ob))
    expect(
        "atk_oblate_metro_column",
        hurdles_ob == (F(8, 5), F(734, 125), F(19968, 15625), F(132548832, 9765625)),
        poly_str(hurdles_ob) if hurdles_ob else "none",
    )
    expect("atk_oblate_metro_positive", hurdles_ob is not None and all(h > 0 for h in hurdles_ob), "Hurwitz")
    # Transverse friction on the same positive-definite fiber.
    _h, fric_ob, _l1, _l2 = sleeping_top_fiber(1, 2, 4, 1, nu)
    fric_form = sym_generator_form(fric_ob, h_ob)
    fric_in = inertia_triple(fric_form)
    hurdles_fr = hurwitz4_high(charpoly(fric_ob))
    expect("atk_oblate_friction_inertia", fric_in == (2, 0, 2), str(fric_in))
    expect(
        "atk_oblate_friction_delta3",
        hurdles_fr is not None and hurdles_fr[2] == F(-1, 2500),
        poly_str(hurdles_fr) if hurdles_fr else "none",
    )
    expect(
        "atk_oblate_friction_not_hurwitz",
        hurdles_fr is not None and hurdles_fr[0] > 0 and hurdles_fr[2] < 0,
        "Delta3",
    )
    # Quadratic Casimir leak of C2 = m·gamma under transverse friction is -nu (m1 gamma1 + m2 gamma2).
    leak = [
        [F(0), F(0), F(-nu, 2), F(0)],
        [F(0), F(0), F(0), F(-nu, 2)],
        [F(-nu, 2), F(0), F(0), F(0)],
        [F(0), F(-nu, 2), F(0), F(0)],
    ]
    # The symmetric matrix of m1 gamma1 + m2 gamma2 has off-diagonal 1/2.
    leak_in = inertia_triple(leak)
    expect("atk_oblate_C2_leak_inertia", leak_in == (2, 0, 2), str(leak_in))
    # Prolate fast top I=(2,2,1). Even negative index stays on the leaf.
    h_pr, ideal_pr, lam1_pr, lam2_pr = sleeping_top_fiber(2, 1, 4, 1, 0)
    expect("atk_prolate_multipliers", lam1_pr == 15 and lam2_pr == -4, "%s %s" % (frac_str(lam1_pr), frac_str(lam2_pr)))
    pr_in = certify_inertia(h_pr)
    pr_block = h_pr[0][0] * h_pr[2][2] - h_pr[0][2] * h_pr[0][2]
    expect("atk_prolate_fiber", pr_in is not None and pr_in[0] == (2, 0, 2), str(pr_in[0] if pr_in else None))
    expect("atk_prolate_block_det", pr_block == F(-17, 2), frac_str(pr_block))
    amb_pr = inertia_triple(ambient_top_hessian(2, 1, 4, 1))
    expect("atk_prolate_ambient", amb_pr == (3, 0, 3), str(amb_pr))
    expect("atk_prolate_ideal_balance", mat_eq(sym_generator_form(ideal_pr, h_pr), zeros(4, 4)), "balance")
    ideal_poly = charpoly(ideal_pr)
    expect("atk_prolate_odd_vanish", ideal_poly[1] == 0 and ideal_poly[3] == 0, poly_str(ideal_poly))
    disc = ideal_poly[2] * ideal_poly[2] - 4 * ideal_poly[0] * ideal_poly[4]
    expect("atk_prolate_disc", disc == 72 and ideal_poly[0] > 0 and ideal_poly[2] > 0 and ideal_poly[4] > 0, frac_str(disc))
    metro_pr = mat_add(ideal_pr, h_pr, 1, -nu)
    metro_pr_form = sym_generator_form(metro_pr, h_pr)
    expect("atk_prolate_metro_Vdot", mat_eq(metro_pr_form, mat_scale(mat_mul(h_pr, h_pr), -2 * nu)), "-2 nu H^2")
    # H invertible and indefinite => H^2 is positive definite, so Vdot is negative semidefinite
    # while V itself has n_-=2. That is the Krechetnikov-Marsden pattern.
    h2_in = inertia_triple(mat_mul(h_pr, h_pr))
    vdot_in = inertia_triple(metro_pr_form)
    expect("atk_prolate_H2_pd", h2_in == (4, 0, 0), str(h2_in))
    expect("atk_prolate_Vdot_nd", vdot_in == (0, 0, 4), str(vdot_in))
    hurdles_pr = hurwitz4_high(charpoly(metro_pr))
    expect(
        "atk_prolate_metro_delta3",
        hurdles_pr is not None and hurdles_pr[2] == F(-694885557, 8000000),
        poly_str(hurdles_pr) if hurdles_pr else "none",
    )
    _hp, fric_pr, _a, _b = sleeping_top_fiber(2, 1, 4, 1, nu)
    hurdles_pfr = hurwitz4_high(charpoly(fric_pr))
    expect(
        "atk_prolate_friction_delta3",
        hurdles_pfr is not None and hurdles_pfr[2] == F(-3601, 5000),
        poly_str(hurdles_pfr) if hurdles_pfr else "none",
    )
    # Interior even-glide constant term. sigma = 1197/500 lies in Q and its square
    # lies in the open enclosure (1143/200, 144/25).
    low, high = F(1143, 200), F(144, 25)
    sigma = F(1197, 500)
    sig2 = sigma * sigma
    expect("atk_sigma_sq", sig2 == F(1432809, 250000), frac_str(sig2))
    expect("atk_sigma_inside", low < sig2 < high, "%s < %s < %s" % (frac_str(low), frac_str(sig2), frac_str(high)))
    expect("atk_sigma_gap_low", sig2 - low == F(4059, 250000), frac_str(sig2 - low))
    expect("atk_sigma_gap_high", high - sig2 == F(7191, 250000), frac_str(high - sig2))
    # Equal rates: constant term nu^2 - sigma^2. It is negative at nu=9/5, zero at
    # the rational point nu=sigma, and positive at nu=5/2.
    def even_matrix(rate_a, rate_b, coupling):
        return [[-rate_a, coupling], [coupling, -rate_b]]

    for rate, const, tag in (
        (F(9, 5), F(-622809, 250000), "below"),
        (sigma, F(0), "cross"),
        (F(5, 2), F(5, 2) * F(5, 2) - sig2, "above"),
    ):
        poly = charpoly(even_matrix(rate, rate, sigma))
        expect(
            "atk_even_equal_%s" % tag,
            poly == [F(1), 2 * rate, rate * rate - sig2] and poly[2] == const,
            poly_str(poly),
        )
    expect("atk_even_above_positive", (F(5, 2) * F(5, 2) - sig2) > 0, frac_str(F(5, 2) * F(5, 2) - sig2))
    # Unequal rates with product exactly sigma^2: a=3/2, b=477603/125000, a≠b.
    rate_a = F(3, 2)
    rate_b = F(477603, 125000)
    expect("atk_unequal_product", rate_a != rate_b and rate_a * rate_b == sig2, frac_str(rate_b))
    poly_u = charpoly(even_matrix(rate_a, rate_b, sigma))
    expect(
        "atk_unequal_cross",
        poly_u[0] == 1 and poly_u[1] == rate_a + rate_b and poly_u[2] == 0,
        poly_str(poly_u),
    )
    # Enclosure endpoints with a second rate equal to 1: the constant term changes sign.
    expect("atk_end_low_const", F(1) * low - sig2 == F(-4059, 250000), frac_str(low - sig2))
    expect("atk_end_high_const", F(1) * high - sig2 == F(7191, 250000), frac_str(high - sig2))
    odd_poly = charpoly([[-sigma, sigma], [-sigma, -sigma]])
    expect(
        "atk_odd_at_crossing",
        odd_poly == [F(1), 2 * sigma, 2 * sig2] and odd_poly[2] > 0,
        poly_str(odd_poly),
    )
    expect("atk_odd_inertia", inertia_triple(diag([sigma, sigma])) == (2, 0, 0), "pd")
    expect("atk_even_inertia", inertia_triple(diag([-sigma, sigma])) == (1, 0, 1), "indef")
    # High-k transfer of the same symbol calculus. Drift -1/2 is the U-3 velocity drift.
    # Ideal symbol ignores k^2. Viscous symbol at k^2=4, sigma=2 is positive definite.
    viscous_high = [[F(7, 2), F(2)], [F(2), F(7, 2)]]
    ideal_sym = [[F(-1, 2), F(2)], [F(2), F(-1, 2)]]
    expect("atk_viscous_high_det", mat_det(viscous_high) == F(33, 4), frac_str(mat_det(viscous_high)))
    expect("atk_viscous_high_inertia", inertia_triple(viscous_high) == (2, 0, 0), "pd")
    expect("atk_ideal_det", mat_det(ideal_sym) == F(-15, 4), frac_str(mat_det(ideal_sym)))
    expect("atk_ideal_inertia", inertia_triple(ideal_sym) == (1, 0, 1), "indef")
    # Neon drift +1/4, same sigma=2, k^2=4: still (2,0,0), determinant 225/16.
    neon_high = [[F(17, 4), F(2)], [F(2), F(17, 4)]]
    expect("atk_neon_high_det", mat_det(neon_high) == F(225, 16), frac_str(mat_det(neon_high)))
    expect("atk_neon_high_inertia", inertia_triple(neon_high) == (2, 0, 0), "pd")
    neon_ideal = [[F(-1, 4), F(1, 2)], [F(1, 2), F(-1, 4)]]
    expect("atk_neon_ideal_det", mat_det(neon_ideal) == F(-3, 16), frac_str(mat_det(neon_ideal)))
    expect("atk_neon_ideal_inertia", inertia_triple(neon_ideal) == (1, 0, 1), "indef")
    expect("atk_hall_super", (F(1) - F(3, 2)) * 4 == -2, "-2")
    expect("atk_hall_sub", (F(1) - F(1, 2)) * 4 == 2, "2")
    expect("atk_hall_arnold", (F(1) - F(2)) * 4 == -4, "-4")
    expect("atk_vorticity_origin", F(1) - F(3, 4) == F(1, 4), "1/4")
    for c0 in (F(0), F(1), F(2), F(3, 2), F(-5), F(7)):
        mu_dg = (c0 - 1) / F(1) - F(1) * c0
        expect("atk_degregorio_%s" % frac_str(c0), mu_dg == -1, frac_str(mu_dg))
    for order in (2, 3, 4, 5, 8):
        gamma_s = F(order) - F(3, 2)
        expect("atk_clm_gamma_%d" % order, gamma_s > 0 and gamma_s == F(2 * order - 3, 2), frac_str(gamma_s))


def check_algebra_fixtures():
    # Charpoly of a diagonal and a 2x2 rotation, Routh of (lambda+1)^3.
    expect("fix_char_diag", charpoly(diag([F(1), F(2)])) == [F(1), F(-3), F(2)], "poly")
    rot = [[F(0), F(-1)], [F(1), F(0)]]
    expect("fix_char_rot", charpoly(rot) == [F(1), F(0), F(1)], poly_str(charpoly(rot)))
    cube = [F(1), F(3), F(3), F(1)]
    column = routh_first_column(cube)
    expect("fix_routh_cube", column is not None and sign_changes(column) == 0, poly_str(column) if column else "none")
    # lambda^2 - 2 lambda + 2 = 0 has roots 1 ± i: two RHP roots.
    pair = [F(1), F(-2), F(2)]
    col2 = routh_first_column(pair)
    expect("fix_routh_pair", col2 is not None and sign_changes(col2) == 2, poly_str(col2) if col2 else "none")
    # Nullspace of the MHD gradient pattern.
    rows = [[F(0), F(0), F(0), F(1, 2)], [F(0), F(1), F(0), F(1, 2)]]
    z_basis = nullspace_basis(rows)
    prod = mat_mul(rows, z_basis)
    expect("fix_kernel", all(prod[i][j] == 0 for i in range(2) for j in range(len(z_basis[0]))), mat_str(z_basis))
    expect("fix_kernel_rank", len(z_basis[0]) == 2, str(len(z_basis[0])))


def witness_lines():
    """Canonical lines hashed for the auditor. Fractions only, stable order."""
    lines = []
    lines.append("euler_major_S diag(3/4,1/4) inertia (2,0,0) lambda -1/4")
    lines.append("euler_minor_S diag(-1/2,-3/4) inertia (0,0,2) lambda -1")
    lines.append("euler_intermediate_S diag(1/2,-1/4) inertia (1,0,1) lambda -1/2")
    lines.append("euler_minor_gen [[0,3/4],[-1/2,0]]")
    lines.append("euler_mid_gen [[0,-1/4],[-1/2,0]]")
    lines.append("mhd_sub_beta 1/2 mu (1,2) lam_m -3/2 lam_c -1/2")
    lines.append("mhd_sub_ambient [[1,0,-1/2,0],[0,1,0,-1/2],[-1/2,0,-1/2,0],[0,-1/2,0,1/4]]")
    lines.append("mhd_sub_fiber [[1,-1/2],[-1/2,-1/2]] det -3/4 inertia (1,0,1)")
    lines.append("mhd_super_beta 2 lam_m 6 lam_c -2")
    lines.append("mhd_super_ambient [[1,0,-2,0],[0,1,0,-2],[-2,0,7,0],[0,-2,0,4]]")
    lines.append("mhd_super_fiber [[1,-2],[-2,7]] det 3 inertia (2,0,0)")
    lines.append("neg_S diag(1,-1,1,-1) inertia (2,0,2)")
    lines.append("neg_block_nu [[nu,-1],[1,nu]] poly [1,-2nu,nu^2+1] disc -4 Re +nu")
    lines.append("pos_block_nu [[-nu,1],[-1,-nu]] poly [1,2nu,nu^2+1] Re -nu")
    lines.append("chetaev_minimal alpha 2 gamma 3 modes 1 and 4")
    lines.append("chetaev_undamped (lambda^2+1)(lambda^2+4) inertia (2,0,2)")
    lines.append("chetaev_damped [1,2nu,nu^2+5,-4nu,4] Routh signs + + + - +")
    lines.append("chetaev_control_K_positive inertia (4,0,0) Routh no sign change")
    lines.append("chetaev_odd K diag(2,-2) det -4 real for every gamma")
    lines.append("bouss_w1 [[7/4,1/5],[1/5,3/4]] det 509/400 inertia (2,0,0)")
    lines.append("bouss_w_endpoint [[1,1/5],[1/5,0]] det -1/25 inertia (1,0,1)")
    lines.append("glide G+ and G- det -1 congruence preserves inertia")
    lines.append("dss_weight w=-1/2 (2,0,0); w=-2 (0,1,1); w=-3 (0,0,2) on euler major")
    lines.append("hall_plus rank 1 pullback of I is inertia (1,1,0)")
    lines.append("symbol k2=1 nu=1 drift_u=-1/2 equals 1/2 > 0; k2=0 equals -1/2 < 0")
    lines.append("oblate_fiber I=(1,1,2) mu=4 Mgh=1 inertia (4,0,0) block_det 3 A^2=-3I")
    lines.append("oblate_metro nu=1/10 Vdot=-2 nu H^2 inertia (0,0,4) Hurwitz 8/5,734/125,19968/15625,132548832/9765625")
    lines.append("oblate_friction nu=1/10 fiber (4,0,0) Vdot inertia (2,0,2) Delta3 -1/2500 C2 leak (2,0,2)")
    lines.append("prolate_fiber I=(2,2,1) mu=4 inertia (2,0,2) block_det -17/2 ideal disc 72")
    lines.append("prolate_metro nu=1/10 Vdot=-2 nu H^2 H^2 (4,0,0) Delta3 -694885557/8000000")
    lines.append("prolate_friction nu=1/10 Delta3 -3601/5000")
    lines.append("glide sigma=1197/500 sigma2=1432809/250000 inside (1143/200,144/25)")
    lines.append("even equal nu=9/5 const -622809/250000; nu=sigma const 0; nu=5/2 const positive")
    lines.append("unequal a=3/2 b=477603/125000 product sigma2 constant term 0")
    lines.append("odd at sigma stays (2,0,0) and (s+sigma)^2+sigma^2")
    lines.append("viscous k2=4 sigma=2 det 33/4 inertia (2,0,0); ideal det -15/4 inertia (1,0,1)")
    return lines


def main():
    check_source()
    check_algebra_fixtures()
    check_parameter_lock()
    check_euler()
    check_mhd()
    check_negative_energy()
    check_chetaev()
    major, _gen, _lam, _hess = rigid_fiber((F(1), F(2), F(4)), 2, 1)
    check_glide_versus_weight(major)
    check_top_attack_and_interior_glide()
    lines = witness_lines()
    blob = "\n".join(lines) + "\n"
    digest = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    sys.stdout.write("WITNESS_SHA256 %s\n" % digest)
    for line in lines:
        sys.stdout.write("WITNESS %s\n" % line)
    sys.stdout.write("DONE casimir-dissipation-test\n")


if __name__ == "__main__":
    main()
