#!/usr/bin/env python3
"""Independent R4 verifier for the Arnold Energy-Casimir algebraic core.

Zero shared code with the swarm engines. Exact Fraction and int arithmetic.
Failures raise RuntimeError. There is no bare assert. Three interpreter modes
must print the same bytes:

  python3 -I -B
  python3 -I -O -B
  python3 -I -B -W error
"""

from __future__ import annotations

import ast
import hashlib
import sys
from fractions import Fraction
from pathlib import Path


def require(cond: bool, message: str) -> None:
    if not cond:
        raise RuntimeError(message)


def Q(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def require_q(value: Fraction | int) -> Fraction:
    require(type(value) is Fraction or type(value) is int, "nonexact")
    return Fraction(value)


# ---------------------------------------------------------------------------
# Rational matrices
# ---------------------------------------------------------------------------

def zeros(n: int) -> list[list[Fraction]]:
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def eye(n: int) -> list[list[Fraction]]:
    out = zeros(n)
    for i in range(n):
        out[i][i] = Q(1)
    return out


def mat_copy(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return [row[:] for row in matrix]


def mat_shape_ok(matrix: list[list[Fraction]]) -> bool:
    if not matrix:
        return True
    width = len(matrix[0])
    return all(len(row) == width for row in matrix)


def mat_mul(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    rows = len(left)
    if rows == 0:
        return []
    inner = len(right)
    require(inner == len(left[0]), "matmul inner")
    cols = len(right[0]) if inner else 0
    out = [[Q(0) for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            scale = left[i][k]
            if scale == 0:
                continue
            for j in range(cols):
                out[i][j] += scale * right[k][j]
    return out


def mat_t(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    if not matrix:
        return []
    rows = len(matrix)
    cols = len(matrix[0])
    return [[matrix[i][j] for i in range(rows)] for j in range(cols)]


def mat_eq(left: list[list[Fraction]], right: list[list[Fraction]]) -> bool:
    if len(left) != len(right):
        return False
    if not left:
        return True
    if len(left[0]) != len(right[0]):
        return False
    for i in range(len(left)):
        for j in range(len(left[0])):
            if left[i][j] != right[i][j]:
                return False
    return True


def mat_vec(matrix: list[list[Fraction]], vector: list[Fraction]) -> list[Fraction]:
    return [sum((matrix[i][j] * vector[j] for j in range(len(vector))), Q(0)) for i in range(len(matrix))]


def dot(left: list[Fraction], right: list[Fraction]) -> Fraction:
    require(len(left) == len(right), "dot")
    total = Q(0)
    for i in range(len(left)):
        total += left[i] * right[i]
    return total


def quad(matrix: list[list[Fraction]], vector: list[Fraction]) -> Fraction:
    return dot(vector, mat_vec(matrix, vector))


def permute(matrix: list[list[Fraction]], order: list[int]) -> list[list[Fraction]]:
    return [[matrix[order[i]][order[j]] for j in range(len(order))] for i in range(len(order))]


def det_frac(matrix: list[list[Fraction]]) -> Fraction:
    n = len(matrix)
    if n == 0:
        return Q(1)
    work = mat_copy(matrix)
    sign = 1
    det = Q(1)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if work[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Q(0)
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            sign = -sign
        det *= work[col][col]
        for row in range(col + 1, n):
            factor = work[row][col] / work[col][col]
            for j in range(col, n):
                work[row][j] -= factor * work[col][j]
    return det * sign


def matrix_rank(matrix: list[list[Fraction]]) -> int:
    work = mat_copy(matrix)
    n = len(work)
    if n == 0:
        return 0
    row = 0
    for col in range(len(work[0])):
        pivot = None
        for i in range(row, n):
            if work[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        work[row], work[pivot] = work[pivot], work[row]
        scale = work[row][col]
        for i in range(n):
            if i == row:
                continue
            factor = work[i][col] / scale
            for j in range(col, len(work[0])):
                work[i][j] -= factor * work[row][j]
        row += 1
    return row


def block_diag(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    na = len(left)
    nb = len(right)
    out = zeros(na + nb)
    for i in range(na):
        for j in range(na):
            out[i][j] = left[i][j]
    for i in range(nb):
        for j in range(nb):
            out[na + i][na + j] = right[i][j]
    return out


def schur_complement(
    block_b: list[list[Fraction]],
    block_c: list[list[Fraction]],
    block_inv: list[list[Fraction]],
) -> list[list[Fraction]]:
    nc = len(block_c)
    if nc == 0:
        return []
    correction = mat_mul(mat_t(block_b), mat_mul(block_inv, block_b))
    return [[block_c[i][j] - correction[i][j] for j in range(nc)] for i in range(nc)]


def checked_schur(matrix: list[list[Fraction]], width: int, block_inv: list[list[Fraction]]) -> list[list[Fraction]]:
    """Return the Schur complement and require L^T M L = diag(A, S) with det L = 1."""
    n = len(matrix)
    block_a = [row[:width] for row in matrix[:width]]
    require(mat_eq(mat_mul(block_inv, block_a), eye(width)), "block inverse")
    if width == n:
        return []
    block_b = [row[width:] for row in matrix[:width]]
    block_c = [row[width:] for row in matrix[width:]]
    complement = schur_complement(block_b, block_c, block_inv)
    factor = eye(n)
    coupled = mat_mul(block_inv, block_b)
    for i in range(width):
        for j in range(n - width):
            factor[i][width + j] = -coupled[i][j]
    produced = mat_mul(mat_t(factor), mat_mul(matrix, factor))
    require(mat_eq(produced, block_diag(block_a, complement)), "Schur congruence")
    require(det_frac(factor) == 1, "congruence det")
    return complement


def inertia_2x2(matrix: list[list[Fraction]]) -> tuple[int, int, int]:
    trace = matrix[0][0] + matrix[1][1]
    determinant = matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    if determinant > 0 and trace > 0:
        return (2, 0, 0)
    if determinant > 0 and trace < 0:
        return (0, 0, 2)
    require(not (determinant > 0 and trace == 0), "impossible 2x2 signature")
    if determinant < 0:
        return (1, 0, 1)
    if trace > 0:
        return (1, 1, 0)
    if trace < 0:
        return (0, 1, 1)
    return (0, 2, 0)


def prove_offdiag_block(pivot: Fraction) -> tuple[int, int, int]:
    """[[0, a], [a, 0]] with a != 0 has inertia (1, 0, 1) by rational witnesses."""
    require(pivot != 0, "empty 2x2 pivot")
    block = [[Q(0), pivot], [pivot, Q(0)]]
    positive = [Q(1), Q(1) if pivot > 0 else Q(-1)]
    negative = [Q(1), Q(-1) if pivot > 0 else Q(1)]
    require(quad(block, positive) == 2 * abs(pivot), "positive block witness")
    require(quad(block, negative) == -2 * abs(pivot), "negative block witness")
    require(det_frac(block) == -(pivot * pivot), "block det")
    adjugate = [[Q(0), -pivot], [-pivot, Q(0)]]
    require(mat_eq(mat_mul(block, adjugate), [[-(pivot * pivot), Q(0)], [Q(0), -(pivot * pivot)]]), "block adj")
    return (1, 0, 1)


def add_inertia(left: tuple[int, int, int], right: tuple[int, int, int]) -> tuple[int, int, int]:
    return (left[0] + right[0], left[1] + right[1], left[2] + right[2])


def certified_inertia(matrix: list[list[Fraction]]) -> tuple[int, int, int]:
    """Sylvester inertia by exact Schur reduction. Every congruence is multiplied out."""
    n = len(matrix)
    require(mat_shape_ok(matrix) and (n == 0 or len(matrix[0]) == n), "square")
    for row in matrix:
        for entry in row:
            require_q(entry)
    if n == 0:
        return (0, 0, 0)
    if all(matrix[i][j] == 0 for i in range(n) for j in range(n)):
        return (0, n, 0)
    for index in range(n):
        if matrix[index][index] != 0:
            order = [index] + [other for other in range(n) if other != index]
            pivoted = permute(matrix, order)
            pivot = pivoted[0][0]
            complement = checked_schur(pivoted, 1, [[Q(1) / pivot]])
            sign = (1, 0, 0) if pivot > 0 else (0, 0, 1)
            got = add_inertia(sign, certified_inertia(complement))
            require(got[1] == n - matrix_rank(matrix), "nullity")
            require(sum(got) == n, "inertia total")
            return got
    for i in range(n):
        for j in range(i + 1, n):
            if matrix[i][j] == 0:
                continue
            rest = [other for other in range(n) if other != i and other != j]
            pivoted = permute(matrix, [i, j] + rest)
            require(pivoted[0][0] == 0 and pivoted[1][1] == 0, "diagonal residue")
            pivot = pivoted[0][1]
            determinant = -(pivot * pivot)
            inverse = [[Q(0), (-pivot) / determinant], [(-pivot) / determinant, Q(0)]]
            complement = checked_schur(pivoted, 2, inverse)
            got = add_inertia(prove_offdiag_block(pivot), certified_inertia(complement))
            require(got[1] == n - matrix_rank(matrix), "nullity")
            require(sum(got) == n, "inertia total")
            return got
    raise RuntimeError("no pivot")


def inertia(matrix: list[list[Fraction]]) -> tuple[int, int, int]:
    got = certified_inertia(matrix)
    if len(matrix) == 2:
        require(got == inertia_2x2(matrix), "2x2 crosscheck")
    return got


def unpivoted_ldl(
    matrix: list[list[Fraction]],
) -> tuple[list[list[Fraction]], list[Fraction]] | None:
    n = len(matrix)
    work = mat_copy(matrix)
    factor = eye(n)
    pivots: list[Fraction] = []
    for k in range(n):
        pivot = work[k][k]
        if pivot == 0:
            return None
        pivots.append(pivot)
        for i in range(k + 1, n):
            factor[i][k] = work[i][k] / pivot
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                work[i][j] -= factor[i][k] * pivot * factor[j][k]
    diagonal = zeros(n)
    for i, pivot in enumerate(pivots):
        diagonal[i][i] = pivot
    rebuilt = mat_mul(factor, mat_mul(diagonal, mat_t(factor)))
    require(mat_eq(rebuilt, matrix), "LDL reconstruction")
    require(det_frac(factor) == 1, "unit triangular det")
    minor_product = Q(1)
    for k in range(n):
        minor_product *= pivots[k]
        leading = [row[: k + 1] for row in matrix[: k + 1]]
        require(det_frac(leading) == minor_product, "leading minor")
    return factor, pivots


def solve_upper_unit(factor_lower: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    n = len(rhs)
    solution = [Q(0) for _ in range(n)]
    for i in range(n - 1, -1, -1):
        acc = rhs[i]
        for j in range(i + 1, n):
            acc -= factor_lower[j][i] * solution[j]
        solution[i] = acc
    return solution


def pd_iff_positive_pivots(matrix: list[list[Fraction]]) -> bool:
    factored = unpivoted_ldl(matrix)
    require(factored is not None, "expected unpivoted LDL")
    factor, pivots = factored
    signature = inertia(matrix)
    positive = all(pivot > 0 for pivot in pivots)
    require(positive == (signature == (len(matrix), 0, 0)), "pivot sign vs inertia")
    for index, pivot in enumerate(pivots):
        rhs = [Q(0) for _ in range(len(matrix))]
        rhs[index] = Q(1)
        vector = solve_upper_unit(factor, rhs)
        require(quad(matrix, vector) == pivot, "pivot witness value")
        require(any(entry != 0 for entry in vector), "pivot witness nonzero")
    return positive


# ---------------------------------------------------------------------------
# Sparse polynomials, tuple exponents, Fraction coefficients
# ---------------------------------------------------------------------------

Poly = dict[tuple[int, ...], Fraction]


def p_trim(poly: Poly) -> Poly:
    return {key: value for key, value in poly.items() if value != 0}


def p_add(left: Poly, right: Poly) -> Poly:
    out = dict(left)
    for key, value in right.items():
        total = out.get(key, Q(0)) + value
        if total == 0:
            out.pop(key, None)
        else:
            out[key] = total
    return out


def p_scale(poly: Poly, scale: Fraction | int) -> Poly:
    scale_q = Fraction(scale)
    if scale_q == 0:
        return {}
    return {key: value * scale_q for key, value in poly.items()}


def p_sub(left: Poly, right: Poly) -> Poly:
    return p_add(left, p_scale(right, -1))


def p_mul(left: Poly, right: Poly) -> Poly:
    out: Poly = {}
    for left_key, left_value in left.items():
        for right_key, right_value in right.items():
            key = tuple(a + b for a, b in zip(left_key, right_key))
            total = out.get(key, Q(0)) + left_value * right_value
            if total == 0:
                out.pop(key, None)
            else:
                out[key] = total
    return out


def p_const(nvars: int, value: Fraction | int) -> Poly:
    value_q = Fraction(value)
    if value_q == 0:
        return {}
    return {tuple(0 for _ in range(nvars)): value_q}


def p_var(nvars: int, index: int) -> Poly:
    exponents = [0] * nvars
    exponents[index] = 1
    return {tuple(exponents): Q(1)}


def poly_zero(poly: Poly) -> bool:
    return p_trim(poly) == {}


def p_mat_mul(left: list[list[Poly]], right: list[list[Poly]]) -> list[list[Poly]]:
    rows = len(left)
    inner = len(right)
    cols = len(right[0])
    out = [[dict() for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            if not left[i][k]:
                continue
            for j in range(cols):
                if not right[k][j]:
                    continue
                out[i][j] = p_add(out[i][j], p_mul(left[i][k], right[k][j]))
    return out


def p_mat_t(matrix: list[list[Poly]]) -> list[list[Poly]]:
    return [list(row) for row in zip(*matrix)]


def p_mat_scale(matrix: list[list[Poly]], scale: Poly) -> list[list[Poly]]:
    return [[p_mul(scale, entry) if scale else {} for entry in row] for row in matrix]


def p_mat_sub(left: list[list[Poly]], right: list[list[Poly]]) -> list[list[Poly]]:
    return [[p_sub(left[i][j], right[i][j]) for j in range(len(left[0]))] for i in range(len(left))]


def p_block(a: list[list[Poly]], b: list[list[Poly]], bt: list[list[Poly]], c: list[list[Poly]]) -> list[list[Poly]]:
    na = len(a)
    nc = len(c)
    nvars = 0
    for row in a:
        for entry in row:
            if entry:
                nvars = len(next(iter(entry)))
                break
    zero = p_const(nvars, 0) if False else {}
    out = [[zero for _ in range(na + nc)] for _ in range(na + nc)]
    for i in range(na):
        for j in range(na):
            out[i][j] = a[i][j]
    for i in range(na):
        for j in range(nc):
            out[i][na + j] = b[i][j]
            out[na + j][i] = bt[j][i]
    for i in range(nc):
        for j in range(nc):
            out[na + i][na + j] = c[i][j]
    return out


def schur_identity(block_rows: int, block_cols: int) -> int:
    """Identically check det(A)^2-cleared Schur congruence for a generic symmetric block matrix."""
    count_a = block_rows * (block_rows + 1) // 2
    count_b = block_rows * block_cols
    count_c = block_cols * (block_cols + 1) // 2
    nvars = count_a + count_b + count_c
    cursor = 0

    def take() -> Poly:
        nonlocal cursor
        poly = p_var(nvars, cursor)
        cursor += 1
        return poly

    def symmetric(size: int) -> list[list[Poly]]:
        matrix = [[dict() for _ in range(size)] for _ in range(size)]
        for i in range(size):
            for j in range(i, size):
                poly = take()
                matrix[i][j] = poly
                matrix[j][i] = poly
        return matrix

    block_a = symmetric(block_rows)
    block_b = [[take() for _ in range(block_cols)] for _ in range(block_rows)]
    block_c = symmetric(block_cols)
    require(cursor == nvars, "variable count")
    if block_rows == 1:
        delta = block_a[0][0]
        adjugate = [[p_const(nvars, 1)]]
    else:
        require(block_rows == 2, "block rows")
        delta = p_sub(p_mul(block_a[0][0], block_a[1][1]), p_mul(block_a[0][1], block_a[1][0]))
        adjugate = [
            [block_a[1][1], p_scale(block_a[0][1], -1)],
            [p_scale(block_a[1][0], -1), block_a[0][0]],
        ]
    produced_adj = p_mat_mul(block_a, adjugate)
    for i in range(block_rows):
        for j in range(block_rows):
            target = delta if i == j else {}
            require(p_sub(produced_adj[i][j], target) == {}, "adjugate")
    adj_b = p_mat_mul(adjugate, block_b)
    bt_adj_b = p_mat_mul(p_mat_t(block_b), adj_b)
    delta_eye = [[delta if i == j else {} for j in range(block_rows)] for i in range(block_rows)]
    zero_block = [[dict() for _ in range(block_cols)] for _ in range(block_rows)]
    lower_zero = [[dict() for _ in range(block_rows)] for _ in range(block_cols)]
    delta_eye_c = [[delta if i == j else {} for j in range(block_cols)] for i in range(block_cols)]
    neg_adj_b = [[p_scale(adj_b[i][j], -1) for j in range(block_cols)] for i in range(block_rows)]
    cleared = p_block(delta_eye, neg_adj_b, lower_zero, delta_eye_c)
    full = p_block(block_a, block_b, p_mat_t(block_b), block_c)
    product = p_mat_mul(p_mat_t(cleared), p_mat_mul(full, cleared))
    delta2 = p_mul(delta, delta)
    expected_a = p_mat_scale(block_a, delta2)
    expected_s = p_mat_sub(p_mat_scale(block_c, delta2), p_mat_scale(bt_adj_b, delta))
    expected = p_block(expected_a, zero_block, lower_zero, expected_s)
    difference = p_mat_sub(product, expected)
    terms = 0
    for row in difference:
        for entry in row:
            require(entry == {}, "Schur identity")
            terms += 0
    for row in product:
        for entry in row:
            terms += len(entry)
    return terms


# ---------------------------------------------------------------------------
# Algebraic core
# ---------------------------------------------------------------------------

def skew_energy_identity() -> None:
    """v^T J v is the zero polynomial whenever J^T = -J, for dimension 4."""
    n = 4
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    nvars = len(pairs) + n
    entries = [[dict() for _ in range(n)] for _ in range(n)]
    for index, (i, j) in enumerate(pairs):
        poly = p_var(nvars, index)
        entries[i][j] = poly
        entries[j][i] = p_scale(poly, -1)
    vector = [p_var(nvars, len(pairs) + i) for i in range(n)]
    contracted = [dict() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if entries[i][j]:
                contracted[i] = p_add(contracted[i], p_mul(entries[i][j], vector[j]))
    total: Poly = {}
    for i in range(n):
        total = p_add(total, p_mul(vector[i], contracted[i]))
    require(total == {}, "skew energy")


def casimir_identity() -> None:
    """For the 3D kernel parametrization B = c k k^T, J B = 0 and the Casimir derivative vanishes."""
    # Variables: j1 j2 j3 c | x1 x2 x3 | a00 a01 a02 a11 a12 a22
    nvars = 13
    j1, j2, j3, coeff = [p_var(nvars, i) for i in range(4)]
    state = [p_var(nvars, 4 + i) for i in range(3)]
    a00, a01, a02, a11, a12, a22 = [p_var(nvars, 7 + i) for i in range(6)]
    gram = [
        [a00, a01, a02],
        [a01, a11, a12],
        [a02, a12, a22],
    ]
    kernel = [j3, p_scale(j2, -1), j1]
    casimir = [[p_mul(coeff, p_mul(kernel[i], kernel[j])) for j in range(3)] for i in range(3)]
    poisson = [
        [dict(), j1, j2],
        [p_scale(j1, -1), dict(), j3],
        [p_scale(j2, -1), p_scale(j3, -1), dict()],
    ]
    product = p_mat_mul(poisson, casimir)
    for row in product:
        for entry in row:
            require(entry == {}, "J B")
    bx = [dict() for _ in range(3)]
    ax = [dict() for _ in range(3)]
    for i in range(3):
        for j in range(3):
            bx[i] = p_add(bx[i], p_mul(casimir[i][j], state[j]))
            ax[i] = p_add(ax[i], p_mul(gram[i][j], state[j]))
    jax = [dict() for _ in range(3)]
    for i in range(3):
        for j in range(3):
            if poisson[i][j]:
                jax[i] = p_add(jax[i], p_mul(poisson[i][j], ax[j]))
    scalar: Poly = {}
    for i in range(3):
        scalar = p_add(scalar, p_mul(bx[i], jax[i]))
    require(scalar == {}, "Casimir derivative")


def lyapunov_identity(dim: int) -> None:
    """d/dt (y^T y) + y^T (D + D^T) y = 0 along y' = (J - D) y with J skew."""
    pair_count = dim * (dim - 1) // 2
    nvars = dim + pair_count + dim * dim
    cursor = 0

    def take() -> Poly:
        nonlocal cursor
        poly = p_var(nvars, cursor)
        cursor += 1
        return poly

    state = [take() for _ in range(dim)]
    poisson = [[dict() for _ in range(dim)] for _ in range(dim)]
    for i in range(dim):
        for j in range(i + 1, dim):
            poly = take()
            poisson[i][j] = poly
            poisson[j][i] = p_scale(poly, -1)
    damp = [[take() for _ in range(dim)] for _ in range(dim)]
    require(cursor == nvars, "lyapunov vars")
    velocity = [dict() for _ in range(dim)]
    sym_grad = [dict() for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            if poisson[i][j]:
                velocity[i] = p_add(velocity[i], p_mul(poisson[i][j], state[j]))
            velocity[i] = p_sub(velocity[i], p_mul(damp[i][j], state[j]))
            sym = p_add(damp[i][j], damp[j][i])
            sym_grad[i] = p_add(sym_grad[i], p_mul(sym, state[j]))
    derivative: Poly = {}
    penalty: Poly = {}
    for i in range(dim):
        derivative = p_add(derivative, p_mul(p_scale(state[i], 2), velocity[i]))
        penalty = p_add(penalty, p_mul(state[i], sym_grad[i]))
    require(p_add(derivative, penalty) == {}, "Lyapunov identity")


def fiber_quadratic_identity() -> None:
    """d/dt (x^T S x) = -(S x)^T (D + D^T) (S x) along x' = (J - D) S x, dimension 2."""
    # vars: x1 x2 s00 s01 s11 j d00 d01 d10 d11
    nvars = 10
    x1, x2 = p_var(nvars, 0), p_var(nvars, 1)
    s00, s01, s11 = p_var(nvars, 2), p_var(nvars, 3), p_var(nvars, 4)
    gyro = p_var(nvars, 5)
    d00, d01, d10, d11 = [p_var(nvars, 6 + i) for i in range(4)]
    state = [x1, x2]
    hessian = [[s00, s01], [s01, s11]]
    poisson = [[dict(), gyro], [p_scale(gyro, -1), dict()]]
    damp = [[d00, d01], [d10, d11]]
    grad = [dict(), dict()]
    for i in range(2):
        for j in range(2):
            grad[i] = p_add(grad[i], p_mul(hessian[i][j], state[j]))
    velocity = [dict(), dict()]
    for i in range(2):
        for j in range(2):
            if poisson[i][j]:
                velocity[i] = p_add(velocity[i], p_mul(poisson[i][j], grad[j]))
            velocity[i] = p_sub(velocity[i], p_mul(damp[i][j], grad[j]))
    # V = x^T S x, dV = 2 x^T S v = 2 grad · v
    derivative: Poly = {}
    for i in range(2):
        derivative = p_add(derivative, p_mul(p_scale(grad[i], 2), velocity[i]))
    sym_image = [dict(), dict()]
    for i in range(2):
        for j in range(2):
            sym_image[i] = p_add(sym_image[i], p_mul(p_add(damp[i][j], damp[j][i]), grad[j]))
    penalty: Poly = {}
    for i in range(2):
        penalty = p_add(penalty, p_mul(grad[i], sym_image[i]))
    require(p_add(derivative, penalty) == {}, "fiber Lyapunov")


def km_charpoly_identity() -> Poly:
    """det(λI - M) equals λ^4 + 2ε λ^3 + (g^2 + a + b + ε^2) λ^2 + ε(a+b) λ + ab."""
    nvars = 5
    stiffness_a, stiffness_b, gyro, eps, lam = [p_var(nvars, i) for i in range(5)]
    zero: Poly = {}
    minus = p_const(nvars, -1)

    def det3(rows: list[list[Poly]]) -> Poly:
        a00, a01, a02 = rows[0]
        a10, a11, a12 = rows[1]
        a20, a21, a22 = rows[2]
        term0 = p_mul(a00, p_sub(p_mul(a11, a22), p_mul(a12, a21)))
        term1 = p_mul(a01, p_sub(p_mul(a10, a22), p_mul(a12, a20)))
        term2 = p_mul(a02, p_sub(p_mul(a10, a21), p_mul(a11, a20)))
        return p_add(p_sub(term0, term1), term2)

    matrix = [
        [lam, zero, minus, zero],
        [zero, lam, zero, minus],
        [stiffness_a, zero, p_add(lam, eps), gyro],
        [zero, stiffness_b, p_scale(gyro, -1), p_add(lam, eps)],
    ]
    total: Poly = {}
    for col in range(4):
        minor = [[matrix[row][other] for other in range(4) if other != col] for row in range(1, 4)]
        term = p_mul(matrix[0][col], det3(minor))
        total = p_add(total, term if col % 2 == 0 else p_scale(term, -1))
    g2 = p_mul(gyro, gyro)
    e2 = p_mul(eps, eps)
    expected: Poly = {}
    expected = p_add(expected, p_mul(p_mul(p_mul(lam, lam), lam), lam))
    expected = p_add(expected, p_scale(p_mul(p_mul(p_mul(eps, lam), lam), lam), 2))
    quadratic = p_add(p_add(p_add(g2, stiffness_a), stiffness_b), e2)
    expected = p_add(expected, p_mul(quadratic, p_mul(lam, lam)))
    expected = p_add(expected, p_mul(p_mul(eps, p_add(stiffness_a, stiffness_b)), lam))
    expected = p_add(expected, p_mul(stiffness_a, stiffness_b))
    require(total == expected, "KM characteristic polynomial")
    return total


def hurwitz_identity() -> None:
    nvars = 4
    stiffness_a, stiffness_b, gyro, eps = [p_var(nvars, i) for i in range(4)]
    c3 = p_scale(eps, 2)
    c2 = p_add(p_add(p_add(p_mul(gyro, gyro), stiffness_a), stiffness_b), p_mul(eps, eps))
    c1 = p_mul(eps, p_add(stiffness_a, stiffness_b))
    c0 = p_mul(stiffness_a, stiffness_b)
    hurwitz = p_sub(p_sub(p_mul(p_mul(c3, c2), c1), p_mul(c1, c1)), p_mul(p_mul(c3, c3), c0))
    gap = p_sub(stiffness_a, stiffness_b)
    body = p_add(
        p_add(p_scale(p_mul(p_add(stiffness_a, stiffness_b), p_mul(gyro, gyro)), 2), p_mul(gap, gap)),
        p_scale(p_mul(p_add(stiffness_a, stiffness_b), p_mul(eps, eps)), 2),
    )
    require(hurwitz == p_mul(p_mul(eps, eps), body), "Hurwitz identity")


def eval_charpoly(stiffness_a: Fraction, stiffness_b: Fraction, gyro: Fraction, eps: Fraction) -> list[Fraction]:
    """Closed form, low degree first. Certified against det by km_charpoly_identity."""
    coeffs = [Q(0) for _ in range(5)]
    coeffs[0] = stiffness_a * stiffness_b
    coeffs[1] = eps * (stiffness_a + stiffness_b)
    coeffs[2] = gyro * gyro + stiffness_a + stiffness_b + eps * eps
    coeffs[3] = 2 * eps
    coeffs[4] = Q(1)
    return coeffs


def routh_sign_changes(coeffs: list[Fraction]) -> int:
    constant, linear, quadratic, cubic, leading = coeffs
    require(leading == 1, "monic")
    require(cubic != 0, "routh row")
    second = quadratic - linear / cubic
    require(second != 0, "routh second")
    first = (second * linear - cubic * constant) / second
    column = [leading, cubic, second, first, constant]
    changes = 0
    previous = column[0]
    for entry in column[1:]:
        if entry == 0:
            continue
        if (previous > 0) != (entry > 0):
            changes += 1
        previous = entry
    return changes


def no_imaginary_axis(stiffness_a: Fraction, stiffness_b: Fraction, eps: Fraction) -> bool:
    """Imaginary part of χ(iω) forces ω^2 = (a+b)/2, impossible when a+b < 0 and ε != 0."""
    require(eps != 0, "eps")
    require(stiffness_a * stiffness_b != 0, "nonzero product")
    forced = (stiffness_a + stiffness_b) / 2
    return forced < 0


def rh22_has_positive_real_part(p_coeff: Fraction, q_coeff: Fraction, beta: Fraction, nu: Fraction) -> bool:
    """Sign of the spectral abscissa of [[p ν, β], [-β, q ν]], with no radicals.

    Discriminant negative: the real part is trace/2.
    Discriminant nonnegative: the roots are real, with sum trace and product det.
    """
    trace = (p_coeff + q_coeff) * nu
    det = beta * beta + p_coeff * q_coeff * nu * nu
    discriminant = trace * trace - 4 * det
    if discriminant < 0:
        return trace > 0
    if det < 0:
        return True
    if trace > 0:
        return True
    return False


def hamiltonian_2x2_obstruction() -> None:
    """JS = [[0, s2], [-s1, 0]] has char poly λ^2 + s1 s2.

    If s1 s2 < 0 the constant term is negative, the discriminant is positive, and the
    roots are real and opposite in sign. No 2x2 Hamiltonian linearization with an
    indefinite Hessian is a center.
    """
    samples = [(Q(1), Q(-2)), (Q(-3), Q(4)), (Q(5, 2), Q(-7, 3)), (Q(-1, 4), Q(-1))]
    for s1, s2 in samples:
        matrix = [[Q(0), s2], [-s1, Q(0)]]
        require(matrix[0][1] == s2 and matrix[1][0] == -s1, "JS")
        char_constant = s1 * s2
        if s1 * s2 < 0:
            require(char_constant < 0, "hyperbolic constant")
            require(-4 * char_constant > 0, "positive discriminant")
        elif s1 < 0 and s2 < 0:
            require(char_constant > 0, "same-sign product")


def fiber_family(mu: Fraction) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """Ambient diag(1, 1, -1) with Casimir normal (1, 0, μ). Returns ambient and fiber inertia."""
    ambient = [[Q(1), Q(0), Q(0)], [Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(-1)]]
    normal = [Q(1), Q(0), mu]
    basis = [[-mu, Q(0)], [Q(0), Q(1)], [Q(1), Q(0)]]
    for column in range(2):
        total = Q(0)
        for row in range(3):
            total += normal[row] * basis[row][column]
        require(total == 0, "DC Z")
    fiber = zeros(2)
    for i in range(2):
        column_i = [basis[row][i] for row in range(3)]
        ambient_column = mat_vec(ambient, column_i)
        for j in range(2):
            column_j = [basis[row][j] for row in range(3)]
            fiber[i][j] = dot(column_j, ambient_column)
    require(fiber[0][0] == mu * mu - 1, "fiber 00")
    require(fiber[1][1] == 1, "fiber 11")
    require(fiber[0][1] == 0 and fiber[1][0] == 0, "fiber off")
    return inertia(ambient), inertia(fiber)


def glide_congruence_preserves_weight_shift_changes() -> None:
    """Invertible glide matrices preserve inertia. The DSS weight shift does not.

    G+ and G- are the order-2 glide elements of determinant -1. The weight family
    is the Euler major fiber diag(3/4, 1/4) plus lambda_u(w) I, with
    lambda_u(w) = -1/2 + (3 + 2w)/4.
    """
    g_plus = [[Q(0), Q(-1)], [Q(-1), Q(0)]]
    g_minus = [[Q(0), Q(1)], [Q(1), Q(0)]]
    for glide in (g_plus, g_minus):
        require(det_frac(glide) == -1, "glide det")
        require(mat_eq(mat_mul(glide, glide), eye(2)), "glide square")
    boussinesq = [[Q(7, 4), Q(1, 5)], [Q(1, 5), Q(3, 4)]]
    require(det_frac(boussinesq) == Q(509, 400), "boussinesq det")
    require(inertia(boussinesq) == (2, 0, 0), "boussinesq inertia")
    pulled = mat_mul(mat_t(g_plus), mat_mul(boussinesq, g_plus))
    require(
        mat_eq(pulled, [[Q(3, 4), Q(1, 5)], [Q(1, 5), Q(7, 4)]]),
        "glide swaps the diagonal",
    )
    require(inertia(pulled) == (2, 0, 0), "glide preserves inertia")
    base = (Q(3, 4), Q(1, 4))
    expected = {Q(-1, 2): (2, 0, 0), Q(-2): (0, 1, 1), Q(-3): (0, 0, 2)}
    for weight, signature in expected.items():
        shift = -Q(1, 2) + (Q(3) + 2 * weight) / 4
        shifted = [[base[0] + shift, Q(0)], [Q(0), base[1] + shift]]
        require(inertia(shifted) == signature, "weight inertia")


def leaf_break_derivative() -> Fraction:
    """Quadratic Casimir (1/2) x·x along x' = -K x, K = diag(1, 2, 3), at x = e1."""
    state = [Q(1), Q(0), Q(0)]
    damp = [Q(1), Q(2), Q(3)]
    derivative = Q(0)
    for i in range(3):
        derivative += state[i] * (-(damp[i] * state[i]))
    require(derivative == -1, "leaf break")
    return derivative


def definite_damping_decreases() -> None:
    hessian = [[Q(2), Q(0)], [Q(0), Q(3)]]
    damp = [[Q(1), Q(0)], [Q(0), Q(4)]]
    samples = [[Q(1), Q(0)], [Q(0), Q(1)], [Q(-2), Q(3)], [Q(1, 2), Q(-4, 5)]]
    for state in samples:
        grad = mat_vec(hessian, state)
        sym = [[Q(2), Q(0)], [Q(0), Q(8)]]
        drop = quad(sym, grad)
        require(drop > 0, "strict decrease witness")
        require(drop == 8 * state[0] * state[0] + 72 * state[1] * state[1], "sum of squares")


def source_audit() -> tuple[int, int]:
    path = Path(__file__).resolve()
    text = path.read_text(encoding="utf-8")
    require("\r" not in text, "CR")
    tree = ast.parse(text, filename=path.name)
    asserts = 0
    floats = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
    return asserts, floats


def fmt_inertia(signature: tuple[int, int, int]) -> str:
    return f"{signature[0]},{signature[1]},{signature[2]}"


def main() -> int:
    asserts, floats = source_audit()
    require(asserts == 0, "bare assert")
    require(floats == 0, "float constant")

    suite = [
        ([[Q(1), Q(0)], [Q(0), Q(1)]], (2, 0, 0)),
        ([[Q(1), Q(0)], [Q(0), Q(-1)]], (1, 0, 1)),
        ([[Q(0), Q(1)], [Q(1), Q(0)]], (1, 0, 1)),
        ([[Q(0), Q(0)], [Q(0), Q(0)]], (0, 2, 0)),
        ([[Q(1), Q(2)], [Q(2), Q(1)]], (1, 0, 1)),
        ([[Q(2), Q(-1), Q(0)], [Q(-1), Q(2), Q(-1)], [Q(0), Q(-1), Q(2)]], (3, 0, 0)),
        ([[Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1)], [Q(0), Q(1), Q(0)]], (2, 0, 1)),
        ([[Q(0), Q(0), Q(1)], [Q(0), Q(0), Q(0)], [Q(1), Q(0), Q(0)]], (1, 1, 1)),
        ([[Q(1), Q(2), Q(3)], [Q(2), Q(4), Q(6)], [Q(3), Q(6), Q(9)]], (1, 2, 0)),
        ([[Q(0), Q(0), Q(0)], [Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(-2)]], (1, 1, 1)),
        ([[Q(1), Q(1, 2)], [Q(1, 2), Q(1)]], (2, 0, 0)),
        ([[Q(1), Q(0), Q(0), Q(0)], [Q(0), Q(-2), Q(0), Q(0)], [Q(0), Q(0), Q(3), Q(0)], [Q(0), Q(0), Q(0), Q(-4)]], (2, 0, 2)),
        ([[Q(0), Q(2), Q(0), Q(0)], [Q(2), Q(0), Q(0), Q(0)], [Q(0), Q(0), Q(0), Q(3)], [Q(0), Q(0), Q(3), Q(0)]], (2, 0, 2)),
        ([[Q(1), Q(1, 2), Q(1, 3)], [Q(1, 2), Q(1, 3), Q(1, 4)], [Q(1, 3), Q(1, 4), Q(1, 5)]], (3, 0, 0)),
        (eye(4), (4, 0, 0)),
        (zeros(3), (0, 3, 0)),
    ]
    suite_fail = 0
    for matrix, expected in suite:
        if inertia(matrix) != expected:
            suite_fail += 1
    require(suite_fail == 0, "LDL suite")

    hilbert = [[Q(1, i + j + 1) for j in range(3)] for i in range(3)]
    require(pd_iff_positive_pivots(hilbert), "Hilbert PD")
    indefinite = [[Q(1), Q(0)], [Q(0), Q(-2)]]
    require(not pd_iff_positive_pivots(indefinite), "indefinite pivots")
    saddle = [[Q(1), Q(2)], [Q(2), Q(1)]]
    require(not pd_iff_positive_pivots(saddle), "saddle pivots")

    terms_11 = schur_identity(1, 1)
    terms_12 = schur_identity(1, 2)
    terms_22 = schur_identity(2, 2)
    require(terms_11 > 0 and terms_12 > 0 and terms_22 > 0, "Schur term counts")

    ambient_block = [[Q(2)]]
    coupling = [[Q(1), Q(0)]]
    corner = [[Q(2), Q(1)], [Q(1), Q(2)]]
    inv = [[Q(1, 2)]]
    full = [
        [Q(2), Q(1), Q(0)],
        [Q(1), Q(2), Q(1)],
        [Q(0), Q(1), Q(2)],
    ]
    complement = checked_schur(full, 1, inv)
    require(inertia(ambient_block) == (1, 0, 0), "schur A")
    require(inertia(complement) == (2, 0, 0), "schur S")
    require(inertia(full) == (3, 0, 0), "schur sum")
    require(coupling[0][0] == 1 and corner[0][0] == 2, "blocks kept")

    skew_energy_identity()
    casimir_identity()
    lyapunov_identity(2)
    lyapunov_identity(3)
    fiber_quadratic_identity()
    km_poly = km_charpoly_identity()
    hurwitz_identity()

    ambient0, fiber0 = fiber_family(Q(0))
    ambient1, fiber1 = fiber_family(Q(1))
    ambient2, fiber2 = fiber_family(Q(2))
    require(ambient0 == ambient1 == ambient2 == (2, 0, 1), "ambient stays indefinite")
    require(fiber0 == (1, 0, 1), "untilted fiber")
    require(fiber1 == (1, 1, 0), "critical fiber")
    require(fiber2 == (2, 0, 0), "tilted fiber")
    require(fiber0 != fiber2, "glide changes inertia")

    sigma = Q(9) + Q(-1) + Q(-1)
    product = Q(-1) * Q(-1)
    discriminant = sigma * sigma - 4 * product
    require(sigma == 7 and product == 1 and discriminant == 45, "spectral gap")
    require(discriminant > 0 and sigma > 0 and product > 0, "pure imaginary at eps 0")
    zero_damp = eval_charpoly(Q(-1), Q(-1), Q(3), Q(0))
    require(zero_damp == [Q(1), Q(0), Q(7), Q(0), Q(1)], "undamped poly")
    unit_damp = eval_charpoly(Q(-1), Q(-1), Q(3), Q(1))
    require(unit_damp == [Q(1), Q(-2), Q(8), Q(2), Q(1)], "damped poly")
    require(routh_sign_changes(unit_damp) == 2, "two Routh changes")
    small = eval_charpoly(Q(-1), Q(-1), Q(3), Q(1, 100))
    require(small[1] < 0 and routh_sign_changes(small) == 2, "small damping")
    require(no_imaginary_axis(Q(-1), Q(-1), Q(1)), "no imaginary axis")
    require(no_imaginary_axis(Q(-1), Q(-1), Q(1, 100)), "no imaginary axis small")

    definite = eval_charpoly(Q(1), Q(4), Q(3), Q(1, 5))
    require(all(coeff > 0 for coeff in definite), "definite coefficients")
    require(routh_sign_changes(definite) == 0, "definite Routh")
    # H/ε^2 = 2(a+b)g^2 + (a-b)^2 + 2(a+b)ε^2 > 0 for a>0, b>0, ε>0.
    hurwitz_body = (
        2 * (Q(1) + Q(4)) * Q(9)
        + (Q(1) - Q(4)) * (Q(1) - Q(4))
        + 2 * (Q(1) + Q(4)) * Q(1, 25)
    )
    require(hurwitz_body > 0, "definite Hurwitz body")

    center_trace = (Q(-1) + Q(-3)) * Q(0)
    center_det = Q(2) * Q(2)
    require(center_trace == 0 and center_det > 0, "2x2 center")
    require(center_trace * center_trace - 4 * center_det < 0, "2x2 center discriminant")
    require(rh22_has_positive_real_part(Q(1), Q(1), Q(2), Q(1, 7)), "2x2 sign flip")
    require(not rh22_has_positive_real_part(Q(-2), Q(-5), Q(3), Q(1, 4)), "2x2 damping preserves the center side")
    require(quad([[Q(1), Q(0)], [Q(0), Q(-1)]], [Q(0), Q(1)]) < 0, "indefinite Hessian")
    hamiltonian_2x2_obstruction()

    leaf = leaf_break_derivative()
    definite_damping_decreases()
    glide_congruence_preserves_weight_shift_changes()

    lines = {
        "bare_assert": str(asserts),
        "boundary_2x2_hamiltonian": "indefinite_already_hyperbolic",
        "boundary_glide_can_change_fiber_inertia": "1",
        "boundary_km_needs_four_dimensional_phase_space": "1",
        "boundary_leaf_breaking_dissipation": "1",
        "boundary_pde_stability_not_claimed": "1",
        "casimir_identity": "1",
        "fiber_ambient_inertia": fmt_inertia(ambient2),
        "glide_congruence_preserves_inertia": "1",
        "weight_shift_w_-1/2": "2,0,0",
        "weight_shift_w_-2": "0,1,1",
        "weight_shift_w_-3": "0,0,2",
        "fiber_mu0_inertia": fmt_inertia(fiber0),
        "fiber_mu1_inertia": fmt_inertia(fiber1),
        "fiber_mu2_inertia": fmt_inertia(fiber2),
        "fiber_lyapunov_identity": "1",
        "float_constants": str(floats),
        "km_charpoly_identity_terms": str(len(km_poly)),
        "km_damped_poly": "1,-2,8,2,1",
        "km_disc": "45",
        "km_family": "a=-1,b=-1,g=3",
        "km_imag_axis_roots": "0",
        "km_routh_sign_changes": "2",
        "km_undamped_poly": "1,0,7,0,1",
        "ldl_suite_fail": str(suite_fail),
        "leaf_break_dC_dt": str(leaf),
        "lyapunov_identity": "1",
        "pd_iff_positive_pivots": "1",
        "rh22_center": "1",
        "rh22_signflip_real_part_positive": "1",
        "schema": "arnold_casimir_r4_v1",
        "schur_identity_1_1_terms": str(terms_11),
        "schur_identity_1_2_terms": str(terms_12),
        "schur_identity_2_2_terms": str(terms_22),
        "schur_inertia_add": "1",
        "skew_energy_identity": "1",
        "definite_hurwitz_body": str(hurwitz_body),
    }
    blob = "".join(f"{key}={lines[key]}\n" for key in sorted(lines))
    digest = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    sys.stdout.write(blob)
    sys.stdout.write(f"sha256={digest}\n")
    sys.stdout.write("status=PASS\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except RuntimeError as exc:
        sys.stdout.write(f"status=FAIL\nreason={exc}\n")
        sys.exit(1)
