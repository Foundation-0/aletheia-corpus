"""Independent Wave-7 guillotine.

Zero imports from kdv_shtuka, motive_pillars, or foundry.
Zero bare asserts. Stdlib only.

This file is a pre-registered kill oracle. It proves the classical
reductions named in the attack protocol on an edge battery, and it
records minimal witnesses that falsify naive extensions of those
reductions. It does not promote any identity to N2.
"""

import ast
import itertools
import pathlib
import sys
from fractions import Fraction


ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCE = pathlib.Path(__file__).resolve()

POSTED_RELATIVE = (
    "kdv_shtuka/ANOMALY_LOG_KDV.md",
    "kdv_shtuka/mine_kdv_shtuka_anomalies.py",
    "motive_pillars/ANOMALY_LOG_MOTIVES.md",
    "motive_pillars/mine_motive_anomalies.py",
    "foundry/DEFINITION_FOUNDRY_WAVE7.md",
    "foundry/verify_foundry_wave7.py",
)

BAD_PRIMES = (2, 3, 5)
UNSEEN_PRIMES = (29, 31, 37, 41, 43)
HIGHER_POWERS = (4, 8, 16, 32, 9, 27, 25, 125)
PRIME_BATTERY = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


class AttackLog:
    def __init__(self):
        self.failures = []
        self.lines = []

    def add(self, line):
        self.lines.append(line)

    def check(self, name, ok, detail):
        status = "PASS" if ok else "FAIL"
        self.add("check %s %s %s" % (name, status, detail))
        if not ok:
            self.failures.append("%s: %s" % (name, detail))


def gcd(a, b):
    a, b = abs(int(a)), abs(int(b))
    while b:
        a, b = b, a % b
    return a


def gcd_many(values):
    g = 0
    for value in values:
        g = gcd(g, value)
    return g


def det(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    if any(len(row) != n for row in matrix):
        raise ValueError("det expects a square matrix")
    if n == 1:
        return int(matrix[0][0])
    if n == 2:
        return int(matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0])
    sign = 1
    total = 0
    for col in range(n):
        minor = [row[:col] + row[col + 1 :] for row in matrix[1:]]
        total += sign * int(matrix[0][col]) * det(minor)
        sign = -sign
    return total


def invariant_factors(matrix):
    """Positive SNF invariant factors via determinantal divisors.

    d_k = Delta_k / Delta_{k-1}, where Delta_k is the gcd of the k x k minors
    and Delta_0 = 1. Trailing zero divisors (rank defect) are omitted.
    """
    if not matrix or not matrix[0]:
        return []
    rows = len(matrix)
    cols = len(matrix[0])
    factors = []
    previous = 1
    for k in range(1, min(rows, cols) + 1):
        minors = []
        for row_idx in itertools.combinations(range(rows), k):
            for col_idx in itertools.combinations(range(cols), k):
                minor = [[matrix[i][j] for j in col_idx] for i in row_idx]
                minors.append(det(minor))
        delta = gcd_many(minors)
        if delta == 0:
            break
        if previous == 0 or delta % previous != 0:
            raise ValueError("determinantal divisors failed to divide")
        factors.append(delta // previous)
        previous = delta
    return factors


def delete_row_col(matrix, drop_row, drop_col):
    return [
        [matrix[i][j] for j in range(len(matrix)) if j != drop_col]
        for i in range(len(matrix))
        if i != drop_row
    ]


def delete_two(matrix, drop_rows, drop_cols):
    return [
        [matrix[i][j] for j in range(len(matrix)) if j not in drop_cols]
        for i in range(len(matrix))
        if i not in drop_rows
    ]


def dodgson_ok(matrix):
    """Desnanot-Jacobi: det(M) det(interior) = det(NW) det(SE) - det(NE) det(SW)."""
    n = len(matrix)
    if n < 2:
        return True, "n<2 skipped"
    interior = delete_two(matrix, {0, n - 1}, {0, n - 1})
    northwest = delete_row_col(matrix, n - 1, n - 1)
    southeast = delete_row_col(matrix, 0, 0)
    northeast = delete_row_col(matrix, n - 1, 0)
    southwest = delete_row_col(matrix, 0, n - 1)
    left = det(matrix) * det(interior)
    right = det(northwest) * det(southeast) - det(northeast) * det(southwest)
    return left == right, "n=%d lhs=%d rhs=%d" % (n, left, right)


def matmul(a, b):
    return [
        [
            a[0][0] * b[0][0] + a[0][1] * b[1][0],
            a[0][0] * b[0][1] + a[0][1] * b[1][1],
        ],
        [
            a[1][0] * b[0][0] + a[1][1] * b[1][0],
            a[1][0] * b[0][1] + a[1][1] * b[1][1],
        ],
    ]


def trace(a):
    return a[0][0] + a[1][1]


def sl2_inverse(a):
    if det(a) != 1:
        raise ValueError("inverse requested for a matrix outside SL_2")
    return [[a[1][1], -a[0][1]], [-a[1][0], a[0][0]]]


def fricke_pair(a, b):
    """Return (det(AB-BA), 2-tr(group commutator), tr identity value)."""
    ab = matmul(a, b)
    ba = matmul(b, a)
    commutator_matrix = [
        [ab[0][0] - ba[0][0], ab[0][1] - ba[0][1]],
        [ab[1][0] - ba[1][0], ab[1][1] - ba[1][1]],
    ]
    group = matmul(matmul(ab, sl2_inverse(a)), sl2_inverse(b))
    ta, tb, tab = trace(a), trace(b), trace(ab)
    trace_identity = ta * ta + tb * tb + tab * tab - ta * tb * tab - 2
    return det(commutator_matrix), 2 - trace(group), trace(group), trace_identity


def sl2_box(bound):
    found = []
    for a, b, c, d in itertools.product(range(-bound, bound + 1), repeat=4):
        if a * d - b * c == 1:
            found.append([[a, b], [c, d]])
    return found


def somos4_terms(length, alpha, beta, init=(1, 1, 1, 1)):
    """Somos-4 with coefficient functions alpha(n), beta(n). Exact rationals."""
    terms = [Fraction(value) for value in init]
    for n in range(len(init), length):
        den = terms[n - 4]
        if den == 0:
            return terms, n, "zero_denominator", None
        num = alpha(n) * terms[n - 1] * terms[n - 3] + beta(n) * terms[n - 2] ** 2
        value = num / den
        terms.append(value)
        if value.denominator != 1:
            return terms, n, "nonintegral", value
    return terms, None, "integral", None


def classical_somos4(length):
    terms = [1, 1, 1, 1]
    for n in range(4, length):
        den = terms[n - 4]
        num = terms[n - 1] * terms[n - 3] + terms[n - 2] * terms[n - 2]
        if den == 0 or num % den != 0:
            raise ValueError("classical Somos-4 left Z at n=%d" % n)
        terms.append(num // den)
    return terms


def classical_somos5(length):
    terms = [1, 1, 1, 1, 1]
    for n in range(5, length):
        den = terms[n - 5]
        num = terms[n - 1] * terms[n - 4] + terms[n - 2] * terms[n - 3]
        if den == 0 or num % den != 0:
            raise ValueError("classical Somos-5 left Z at n=%d" % n)
        terms.append(num // den)
    return terms


def hankel(seq, k, start=0):
    return [[seq[start + i + j] for j in range(k)] for i in range(k)]


def poly_pow_coeff(coeffs, exponent, index):
    """Coefficient of x^index in (sum coeffs[i] x^i)^exponent, over Z."""
    base = {i: coeffs[i] for i in range(len(coeffs)) if coeffs[i] != 0}
    result = {0: 1}
    exp = exponent
    while exp:
        if exp & 1:
            result = _poly_mul(result, base)
        base = _poly_mul(base, base)
        exp >>= 1
    return result.get(index, 0)


def _poly_mul(left, right):
    out = {}
    for i, c in left.items():
        if c == 0:
            continue
        for j, d in right.items():
            if d == 0:
                continue
            k = i + j
            out[k] = out.get(k, 0) + c * d
    return out


def vp(value, prime):
    if value == 0:
        return -1
    n = abs(int(value))
    v = 0
    while n % prime == 0:
        n //= prime
        v += 1
    return v


def count_short_weierstrass(a, b, p):
    """Affine points of y^2 = x^3 + a x + b over F_p, plus the point at infinity."""
    squares = {pow(y, 2, p) for y in range(p)}
    total = 1
    aa = a % p
    bb = b % p
    for x in range(p):
        rhs = (pow(x, 3, p) + aa * x + bb) % p
        if rhs == 0:
            total += 1
        elif rhs in squares:
            total += 2
    return total


def count_char3(a2, a4, a6):
    squares = {0, 1}
    total = 1
    for x in range(3):
        rhs = (pow(x, 3, 3) + a2 * pow(x, 2, 3) + a4 * x + a6) % 3
        if rhs == 0:
            total += 1
        elif rhs in squares:
            total += 2
    return total


def count_weierstrass_f2(a1, a2, a3, a4, a6):
    """Points of y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6 over F_2, plus infinity."""
    affine = 0
    singular = False
    for x in (0, 1):
        for y in (0, 1):
            fx = (y * y + a1 * x * y + a3 * y + x * x * x + a2 * x * x + a4 * x + a6) & 1
            dx = (a1 * y + x * x + a4) & 1
            dy = (a1 * x + a3) & 1
            if fx == 0:
                affine += 1
                if dx == 0 and dy == 0:
                    singular = True
    return affine + 1, singular


def short_discriminant(a, b):
    return -16 * (4 * a * a * a + 27 * b * b)


def hasse_coeff_z(a, b, p):
    exponent = (p - 1) // 2
    return poly_pow_coeff((b, a, 0, 1), exponent, p - 1)


def run_snf_oracle(log):
    samples = (
        ([[2, 0], [0, 4]], [2, 4]),
        ([[4, 2], [2, 4]], [2, 6]),
        ([[2, 4], [6, 12]], [2]),
        ([[2, 0, 0], [0, 4, 0], [0, 0, 8]], [2, 4, 8]),
        ([[0, 0], [0, 0]], []),
    )
    ok = True
    for matrix, expected in samples:
        got = invariant_factors(matrix)
        if got != expected:
            ok = False
            log.check("snf_definition", False, "got %s expected %s" % (got, expected))
    log.check("snf_definition", ok, "determinantal divisors match 5 fixed matrices")


def run_dodgson_oracle(log):
    somos = classical_somos4(12)
    matrices = []
    for n in range(2, 6):
        matrices.append([[(i + 1) * (j + 2) - 3 for j in range(n)] for i in range(n)])
        matrices.append([[(i == j) - 2 * (i + j == n - 1) for j in range(n)] for i in range(n)])
    matrices.append(hankel(somos, 4))
    matrices.append(hankel(somos, 5))
    matrices.append([[4, 2], [2, 4]])
    matrices.append([[9, 3, 0], [3, 27, 9], [0, 9, 81]])
    bad = 0
    for matrix in matrices:
        ok, _detail = dodgson_ok(matrix)
        if not ok:
            bad += 1
    log.check(
        "dodgson_desnanot_jacobi",
        bad == 0,
        "identity on %d matrices including Somos-4 Hankel windows; failures=%d"
        % (len(matrices), bad),
    )


def run_fricke_oracle(log):
    group = sl2_box(3)
    failures = 0
    residue_failures = {mod: 0 for mod in HIGHER_POWERS}
    witness = None
    for a, b in itertools.product(group, repeat=2):
        det_comm, two_minus_tr, tr_group, tr_formula = fricke_pair(a, b)
        if det_comm != two_minus_tr or tr_group != tr_formula:
            failures += 1
            if witness is None:
                witness = (a, b, det_comm, two_minus_tr, tr_group, tr_formula)
        for mod in HIGHER_POWERS:
            if det_comm % mod != two_minus_tr % mod:
                residue_failures[mod] += 1
    # Concrete glide: conjugate by a non-scalar sign matrix still in the SL_2 identity.
    sign = [[1, 0], [0, -1]]
    base = [[2, 1], [1, 1]]
    # sign has det -1. Use an SL_2 glide reflection proxy: [[0,-1],[1,0]] then a shear.
    glide = [[0, -1], [1, 1]]
    twisted = matmul(matmul(glide, base), sl2_inverse(glide))
    det_comm, two_minus_tr, tr_group, tr_formula = fricke_pair(base, twisted)
    glide_ok = det_comm == two_minus_tr and tr_group == tr_formula
    log.add(
        "witness FRICKE_UNIPOTENT A=[[1,1],[0,1]] B=[[1,0],[1,1]] det(AB-BA)=%d 2-tr([A,B])=%d"
        % fricke_pair([[1, 1], [0, 1]], [[1, 0], [1, 1]])[:2]
    )
    log.add(
        "witness FRICKE_GLIDE base=[[2,1],[1,1]] glide=[[0,-1],[1,1]] det=%d 2-tr=%d"
        % (det_comm, two_minus_tr)
    )
    log.check(
        "fricke_sl2",
        failures == 0 and glide_ok and all(v == 0 for v in residue_failures.values()),
        "SL2 box [-3,3] pairs=%d failures=%d glide_ok=%s residue_failures=%s"
        % (len(group) * len(group), failures, glide_ok, residue_failures),
    )
    if witness is not None:
        log.add("witness FRICKE_FAILURE %s" % (witness,))
    # sign is referenced so a future reader sees the det -1 element is not fed to Fricke.
    log.add("note sign_matrix_det %d excluded_from_SL2" % det(sign))


def run_somos_oracle(log):
    somos4 = classical_somos4(16)
    somos5 = classical_somos5(16)
    log.add("control SOMOS4_CLASSICAL %s" % somos4)
    log.add("control SOMOS5_CLASSICAL %s" % somos5)
    h5 = invariant_factors(hankel(somos4, 5))
    h6 = invariant_factors(hankel(somos4, 6))
    log.add("control SOMOS4_HANKEL_SNF k=5 %s det=%d" % (h5, det(hankel(somos4, 5))))
    log.add("control SOMOS4_HANKEL_SNF k=6 %s det=%d" % (h6, det(hankel(somos4, 6))))
    log.check(
        "somos_laurent_classical",
        h5 == [1, 1, 1, 1, 10] and somos4[4] == 2 and somos4[5] == 3 and somos5[5] == 2,
        "unit-initial constant Somos-4/5 stay in Z; untwisted Hankel already has d_i=10",
    )

    terms, index, kind, value = somos4_terms(
        12,
        lambda n: (2, 1, 1)[n % 3],
        lambda n: 1,
    )
    log.add(
        "witness SOMOS4_NONSYMMETRIC_ALPHA alpha=(2,1,1) periodic beta=1 init=(1,1,1,1) "
        "break=%s index=%s value=%s prefix=%s" % (kind, index, value, terms[: index + 1 if index else None])
    )
    integral_break = kind == "nonintegral" and index == 8 and value == Fraction(187, 2)
    zero_terms, zero_index, zero_kind, _zero_value = somos4_terms(
        8, lambda n: 1, lambda n: 1, init=(0, 1, 1, 1)
    )
    log.add(
        "witness SOMOS4_DEGENERATE_INIT init=(0,1,1,1) break=%s index=%s prefix=%s"
        % (zero_kind, zero_index, zero_terms)
    )
    log.check(
        "somos_twist_and_degenerate_edges",
        integral_break and zero_kind == "zero_denominator" and zero_index == 4,
        "period-3 alpha leaves Z at n=8 as 187/2; zero initial datum dies at n=4",
    )


def run_hasse_oracle(log):
    """Classical Hasse-Witt coefficient versus brute-force point counts."""
    smooth_fail = []
    singular_rows = []
    for p in PRIME_BATTERY:
        if p == 2:
            continue
        for a, b in ((0, 1), (1, 0), (1, 1), (-1, 1), (2, -1)):
            disc = short_discriminant(a, b)
            points = count_short_weierstrass(a, b, p)
            ap = p + 1 - points
            if p == 3:
                continue
            coeff = hasse_coeff_z(a, b, p)
            if disc % p == 0:
                singular_rows.append((p, a, b, points, ap, coeff % p))
                continue
            if coeff % p != ap % p:
                smooth_fail.append((p, a, b, points, ap, coeff))
            if abs(ap) > 2 * p:
                smooth_fail.append((p, a, b, "hasse_bound_screen", ap))
    # Exact Hasse bound on the same smooth sample, integer sqrt via multiplication.
    bound_fail = []
    for p in PRIME_BATTERY:
        if p <= 3:
            continue
        for a, b in ((0, 1), (1, 0), (1, 1), (-1, 1), (2, -1)):
            if short_discriminant(a, b) % p == 0:
                continue
            ap = p + 1 - count_short_weierstrass(a, b, p)
            if ap * ap > 4 * p:
                bound_fail.append((p, a, b, ap))
    log.check(
        "hasse_witt_smooth_p_gt_3",
        smooth_fail == [] and bound_fail == [],
        "c(x^{p-1}) ≡ a_p mod p and a_p^2 <= 4p on the smooth short-Weierstrass sample; "
        "congruence_failures=%d bound_failures=%d" % (len(smooth_fail), len(bound_fail)),
    )

    # Minimal integral-lift failure: congruence mod p, disagreement in Z, valuation exactly 1.
    p, a, b = 5, 1, 1
    points = count_short_weierstrass(a, b, p)
    ap = p + 1 - points
    coeff = hasse_coeff_z(a, b, p)
    log.add(
        "witness HASSE_LIFT_FAIL_P2 curve=y^2=x^3+x+1 p=5 N=%d a_p=%d c_Z=%d "
        "c-a_p=%d v_5=%d" % (points, ap, coeff, coeff - ap, vp(coeff - ap, 5))
    )
    log.check(
        "hasse_invariant_is_only_mod_p",
        points == 9 and ap == -3 and coeff == 2 and vp(coeff - ap, 5) == 1,
        "1x1 SNF (|c_Z|) is the classical polynomial coefficient, equal to a_p only mod p",
    )

    # Char 3: short model is a supersingular (or singular) subfamily. Ordinary needs x^2.
    short_p3 = count_short_weierstrass(2, 1, 3)  # y^2 = x^3 + 2x + 1
    ordinary_p3 = count_char3(1, 0, 1)  # y^2 = x^3 + x^2 + 1
    ordinary_coeff = poly_pow_coeff((1, 0, 1, 1), 1, 2)
    log.add(
        "witness CHAR3_SHORT y^2=x^3+2x+1 N=%d a_3=%d c_Z=%d"
        % (short_p3, 3 + 1 - short_p3, hasse_coeff_z(2, 1, 3))
    )
    log.add(
        "witness CHAR3_ORDINARY y^2=x^3+x^2+1 N=%d a_3=%d c_Z=%d"
        % (ordinary_p3, 3 + 1 - ordinary_p3, ordinary_coeff)
    )
    log.check(
        "char3_short_model_misses_ordinary",
        short_p3 == 7
        and (3 + 1 - short_p3) == -3
        and ordinary_p3 == 6
        and (3 + 1 - ordinary_p3) == -2
        and ordinary_coeff % 3 == (-2) % 3,
        "ordinary F_3 witness has a_3=-2; short Weierstrass sample at p=3 has a_3=-3",
    )

    # Char 2 ordinary vs supersingular models. Naive y^2=cubic is the wrong general model.
    ordinary_f2, singular_ord = count_weierstrass_f2(1, 0, 0, 0, 1)
    super_f2, singular_ss = count_weierstrass_f2(0, 0, 1, 0, 0)
    log.add(
        "witness CHAR2_ORDINARY y^2+xy=x^3+1 N=%d a_2=%d singular=%s"
        % (ordinary_f2, 2 + 1 - ordinary_f2, singular_ord)
    )
    log.add(
        "witness CHAR2_SUPERSINGULAR y^2+y=x^3 N=%d a_2=%d singular=%s"
        % (super_f2, 2 + 1 - super_f2, singular_ss)
    )
    log.check(
        "char2_ordinary_model",
        (not singular_ord)
        and (not singular_ss)
        and ordinary_f2 == 4
        and (2 + 1 - ordinary_f2) == -1
        and super_f2 == 3
        and (2 + 1 - super_f2) == 0,
        "p divides a_2 on y^2+y=x^3 and p does not divide a_2 on y^2+xy=x^3+1",
    )

    # Singular fibers: cuspidal count is p+1, nodal count is p or p+2 on this model.
    cusp_ok = True
    node_ok = True
    cusp_notes = []
    node_notes = []
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        cusp_n = count_short_weierstrass(0, 0, p)
        node_n = count_short_weierstrass(-3, 2, p)
        cusp_notes.append("%d:%d" % (p, cusp_n))
        node_notes.append("%d:%d" % (p, node_n))
        if cusp_n != p + 1:
            cusp_ok = False
        if node_n not in (p, p + 2):
            node_ok = False
    log.add("control SINGULAR_CUSP y^2=x^3 N=p+1 " + ",".join(cusp_notes))
    log.add("control SINGULAR_NODE y^2=x^3-3x+2 N in {p,p+2} " + ",".join(node_notes))
    log.check(
        "singular_counts_are_classical",
        cusp_ok and node_ok,
        "cusp N=p+1 and node N in {p,p+2} through the unseen primes",
    )
    if singular_rows:
        log.add("note singular_short_rows_kept_out_of_smooth_check %d" % len(singular_rows))


def run_source_and_inbox(log):
    tree = ast.parse(SOURCE.read_text(encoding="utf-8"), filename=str(SOURCE))
    assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    log.check("zero_bare_asserts", assert_nodes == [], "ast.Assert count=%d" % len(assert_nodes))
    posted = []
    for relative in POSTED_RELATIVE:
        path = ROOT / relative
        if path.is_file() and path.stat().st_size > 0:
            posted.append(relative)
    if posted:
        log.add("posted_artifacts " + ",".join(posted))
        log.add("status POSTED_CANDIDATES_PRESENT_NOT_IMPORTED")
    else:
        log.add("posted_artifacts NONE")
        log.add("status ARMED_NO_POSTED_CANDIDATES")
    log.add("survived_n2 WITHHELD")
    return posted


def main():
    log = AttackLog()
    log.add("guillotine wave7 independent")
    log.add("root %s" % ROOT)
    run_source_and_inbox(log)
    run_snf_oracle(log)
    run_dodgson_oracle(log)
    run_fricke_oracle(log)
    run_somos_oracle(log)
    run_hasse_oracle(log)
    log.add("failure_count %d" % len(log.failures))
    sys.stdout.write("\n".join(log.lines) + "\n")
    if log.failures:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
