#!/usr/bin/env python3
"""Exact, deterministic cross-pillar W_2(F_p) lift/cocycle verifier.

All arithmetic uses integers and Fraction.  The common engine records a
mod-p linearization J and a divided mod-p^2 defect K; its obstruction is
K + im(J).  Domain-specific adapters only construct those exact data.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
import sys

sys.dont_write_bytecode = True


class VerificationError(Exception):
    pass


COUNTS = defaultdict(int)
ACTIVE = "setup"
RESULTS = {}


def check(condition, label):
    COUNTS[ACTIVE] += 1
    if not condition:
        raise VerificationError(ACTIVE + ": " + label)


def run(name, function):
    global ACTIVE
    ACTIVE = name
    value = function()
    RESULTS[name + "_checks"] = COUNTS[name]
    return value


def vadd(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def vsub(a, b, p):
    return tuple((x - y) % p for x, y in zip(a, b))


def vscale(c, a, p):
    return tuple(c * x % p for x in a)


def rref(vectors, p):
    """Canonical reduced row basis; vectors and pivots are exact mod p."""
    rows = []
    for original in vectors:
        v = tuple(x % p for x in original)
        for pivot, row in rows:
            if v[pivot]:
                v = vsub(v, vscale(v[pivot], row, p), p)
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is None:
            continue
        v = vscale(pow(v[pivot], -1, p), v, p)
        updated = []
        for old_pivot, row in rows:
            if row[pivot]:
                row = vsub(row, vscale(row[pivot], v, p), p)
            updated.append((old_pivot, row))
        updated.append((pivot, v))
        rows = sorted(updated, key=lambda item: item[0])
    return tuple(rows)


def reduce_vector(vector, basis, p):
    v = tuple(x % p for x in vector)
    for pivot, row in basis:
        if v[pivot]:
            v = vsub(v, vscale(v[pivot], row, p), p)
    return v


def space_vectors(basis, p, dimension=0):
    width = len(basis[0][1]) if basis else dimension
    vectors = set()
    for coefficients in product(range(p), repeat=len(basis)):
        v = (0,) * width
        for c, (_, row) in zip(coefficients, basis):
            v = vadd(v, vscale(c, row, p), p)
        vectors.add(v)
    return vectors


def matrix_rank(matrix, p):
    if not matrix:
        return 0
    return len(rref([tuple(row) for row in matrix], p))


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mat_mul(A, B, modulus):
    return [
        [sum(x * y for x, y in zip(row, col)) % modulus for col in zip(*B)]
        for row in A
    ]


def mat_pow(A, exponent, modulus):
    C = identity(len(A))
    for _ in range(exponent):
        C = mat_mul(C, A, modulus)
    return C


def mat_vec(A, v, modulus):
    return tuple(sum(x * y for x, y in zip(row, v)) % modulus for row in A)


def mat_add(A, B, p):
    return [[(x + y) % p for x, y in zip(a, b)] for a, b in zip(A, B)]


def flatten(A):
    return tuple(x for row in A for x in row)


def matrix_columns(A, p):
    return [tuple(A[i][j] % p for i in range(len(A))) for j in range(len(A[0]))]


class W2Problem:
    """One abstract divided-return problem K + im(J) over F_p."""

    def __init__(self, p, tangent_columns, defect):
        self.p = p
        self.n = len(defect)
        self.J = rref(tangent_columns, p)
        self.K = tuple(x % p for x in defect)
        check(len(self.K) == self.n, "defect dimension")
        check(all(len(v) == self.n for v in tangent_columns), "tangent dimension")
        self.key = reduce_vector(self.K, self.J, p)
        self.obstructed = any(self.key)
        self.coker_dim = self.n - len(self.J)

    def quotient_key(self, defect):
        return reduce_vector(defect, self.J, self.p)

    def shifted(self, correction):
        return vadd(self.K, correction, self.p)


def check_gauge(problem, corrections, label):
    """Cohomological gauge invariance, tested on every supplied correction."""
    for correction in corrections:
        shifted = problem.shifted(correction)
        check(problem.quotient_key(shifted) == problem.key, label + " class")
        check(any(problem.quotient_key(shifted)) == problem.obstructed,
              label + " membership")


# ---------------------------------------------------------------------------
# Pillar A: binary tensor products, exact carry planes, and tangent masks.


def mask_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def tensor_col(d, term):
    u, v, w = term
    y = sum(w << (j * d[2]) for j in mask_bits(v))
    return sum(y << (i * d[1] * d[2]) for i in mask_bits(u))


def tensor_cols(d, term, mode=None):
    u, v, w = term
    if mode in (0, None):
        y = sum(w << (j * d[2]) for j in mask_bits(v))
        for i in range(d[0]):
            yield y << (i * d[1] * d[2])
    if mode in (1, None):
        y = sum(w << (i * d[1] * d[2]) for i in mask_bits(u))
        for j in range(d[1]):
            yield y << (j * d[2])
    if mode in (2, None):
        y = tensor_col(d, (u, v, 1))
        for h in range(d[2]):
            yield y << h


def replace(term, index, value):
    return term[:index] + (value,) + term[index + 1:]


def flip_term(i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    return replace(s, j, s[j] ^ t[j]), replace(t, k, s[k] ^ t[k])


def clean(terms):
    return tuple(term for term in terms if all(term))


def carry_planes(d, terms):
    low = 0
    high = 0
    for term in clean(terms):
        x = tensor_col(d, term)
        high ^= low & x
        low ^= x
    return low, high


def integer_tensor_sum(d, terms):
    values = [0] * (d[0] * d[1] * d[2])
    for term in clean(terms):
        for i in mask_bits(tensor_col(d, term)):
            values[i] += 1
    return values


def mask_vector(mask, n):
    return tuple((mask >> i) & 1 for i in range(n))


def tensor_tangent(d, terms):
    n = d[0] * d[1] * d[2]
    return [mask_vector(x, n) for term in clean(terms) for x in tensor_cols(d, term)]


def tensor_problem(d, terms, target_high=0):
    low, high = carry_planes(d, terms)
    n = d[0] * d[1] * d[2]
    defect = mask_vector(high ^ target_high, n)
    return W2Problem(2, tensor_tangent(d, terms), defect), low, high


def flip_law(d, i, s, t):
    j, k = (i + 1) % 3, (i + 2) % 3
    a, b = flip_term(i, s, t)
    check(a == replace(s, j, s[j] ^ t[j]) and
          b == replace(t, k, s[k] ^ t[k]), "flip definition")
    h = replace(s, j, t[j])
    return (tensor_col(d, h) ^
            tensor_col(d, replace(s, j, s[j] & t[j])) ^
            tensor_col(d, replace(t, k, s[k] & t[k])))


def ordered_flips(d):
    terms = list(product(*(range(1, 1 << size) for size in d)))
    for i in range(3):
        groups = defaultdict(list)
        for term in terms:
            groups[term[i]].append(term)
        for group in groups.values():
            for s, t in permutations(group, 2):
                a, b = flip_term(i, s, t)
                yield i, s, t, a, b


def pillar_a():
    # Exhaust every ordered two-term flip in 2,2,3, including merges.
    d = (2, 2, 3)
    pair_cases = 0
    for i, s, t, a, b in ordered_flips(d):
        pair_cases += 1
        old = (s, t)
        new = (a, b)
        old_low, _ = carry_planes(d, old)
        new_low, _ = carry_planes(d, new)
        check(old_low == new_low, "flip preserves mod-2 target")
        old_values = integer_tensor_sum(d, old)
        new_values = integer_tensor_sum(d, new)
        differences = [y - x for x, y in zip(old_values, new_values)]
        check(all(x % 2 == 0 for x in differences), "even flip difference")
        delta = sum(1 << j for j, x in enumerate(differences)
                    if (x // 2) % 2)
        check(delta == flip_law(d, i, s, t), "exact flip-carry law")
        old_problem, _, _ = tensor_problem(d, old)
        new_problem, _, _ = tensor_problem(d, new)
        check(old_problem.obstructed == new_problem.obstructed,
              "canonical two-term non-switch")
    check(pair_cases == 3024, "exhaustive ordered pair count")

    # Length two suffices for a general integral target in 2,2,2.
    d = (2, 2, 2)
    s, t = (1, 1, 1), (1, 2, 2)
    a, b = flip_term(0, s, t)
    old = (s, t)
    new = (a, b)
    target_high = tensor_col(d, (2, 3, 1))
    integer_old, low_old, high_old = tensor_problem(d, old, target_high)
    integer_new, low_new, high_new = tensor_problem(d, new, target_high)
    check((low_old, high_old, low_new, high_new) == (9, 0, 9, 4),
          "integer target planes")
    check(integer_old.obstructed and not integer_new.obstructed,
          "length-two integer destruction")
    check(len(clean(old)) == len(clean(new)) == 2, "integer witness length")

    # Length three is the canonical-bit target switch in 2,2,3.
    d = (2, 2, 3)
    s, t, g = (3, 3, 1), (3, 1, 3), (1, 3, 5)
    a, b = flip_term(0, s, t)
    old = (s, t, g)
    new = (a, b, g)
    bit_old, low_old, high_old = tensor_problem(d, old)
    bit_new, low_new, high_new = tensor_problem(d, new)
    check((low_old, high_old, len(bit_old.J)) == (679, 73, 11),
          "old bit certificate")
    check((low_new, high_new, len(bit_new.J)) == (679, 8, 12),
          "new bit certificate")
    check(bit_old.obstructed and not bit_new.obstructed,
          "length-three bit destruction")
    check(len(clean(old)) == len(clean(new)) == 3, "bit witness length")
    detector = (1 << 12) - 1
    check(detector == 4095, "detector mask")
    check(all((detector & x).bit_count() % 2 == 0
              for term in old for x in tensor_cols(d, term)),
          "detector annihilates old tangent")
    check((detector & high_old).bit_count() % 2 == 1,
          "detector pairs with old carry")

    # The same flipped pair without the third term does not switch.
    pair_old, _, _ = tensor_problem(d, (s, t))
    pair_new, _, _ = tensor_problem(d, (a, b))
    check(pair_old.obstructed == pair_new.obstructed,
          "pair-only test failure")

    # A persistent obstruction: destruction is not an automatic flip effect.
    d_persistent = (1, 3, 3)
    ps, pt = (1, 3, 3), (1, 5, 5)
    pa, pb = flip_term(0, ps, pt)
    persistent_old, _, _ = tensor_problem(d_persistent, (ps, pt))
    persistent_new, _, _ = tensor_problem(d_persistent, (pa, pb))
    check(persistent_old.obstructed and persistent_new.obstructed,
          "persistent obstruction")

    # Fixed-scheme gauge classes are invariant modulo im(J), exhaustively.
    for label, problem in (
        ("integer old", integer_old), ("integer new", integer_new),
        ("bit old", bit_old), ("bit new", bit_new),
        ("persistent old", persistent_old), ("persistent new", persistent_new),
    ):
        check_gauge(problem, space_vectors(problem.J, 2), "A " + label)

    RESULTS["A"] = {
        "pair_cases": pair_cases,
        "integer_old": integer_old.obstructed,
        "integer_new": integer_new.obstructed,
        "bit_old": bit_old.obstructed,
        "bit_new": bit_new.obstructed,
        "pair_old": pair_old.obstructed,
        "pair_new": pair_new.obstructed,
        "persistent_old": persistent_old.obstructed,
        "persistent_new": persistent_new.obstructed,
        "target": low_old,
        "carry_old": high_old,
        "carry_new": high_new,
        "rank_old": len(bit_old.J),
        "rank_new": len(bit_new.J),
    }


# ---------------------------------------------------------------------------
# Pillar B: M=[[0,1],[1,m]], exact Lucas powers and divided return carries.


def valuation(x, p):
    check(x != 0, "nonzero valuation input")
    result = 0
    while x % p == 0:
        x //= p
        result += 1
    return result


def lucas(m, n, modulus=0):
    a, b = 1, 0
    for bit in bin(n)[2:]:
        a, b = a * a + b * b, b * (2 * a + m * b)
        if bit == "1":
            a, b = b, a + m * b
        if modulus:
            a, b = a % modulus, b % modulus
    return a, b


def matrix_order(m, p):
    a, b = 1, 0
    for n in range(1, 4 * p + 1):
        a, b = b, (a + m * b) % p
        if (a, b) == (1, 0):
            return n
    raise VerificationError("matrix order bound")


def smith_valuations(D, p):
    d1 = gcd(gcd(abs(D[0][0]), abs(D[0][1])),
             gcd(abs(D[1][0]), abs(D[1][1])))
    determinant = D[0][0] * D[1][1] - D[0][1] * D[1][0]
    check(d1 > 0 and determinant != 0, "nonsingular Smith input")
    check(abs(determinant) % d1 == 0, "Smith divisor")
    d2 = abs(determinant) // d1
    check(d2 % d1 == 0, "Smith divisibility")
    return valuation(d1, p), valuation(d2, p)


def clock_data(m, p):
    pi = matrix_order(m, p)
    a, b = lucas(m, pi)
    D = [[a - 1, b], [b, a + m * b - 1]]
    check(all(x % p == 0 for row in D for x in row), "clock carry division")
    W = [[x // p % p for x in row] for row in D]
    symmetric = (W[0][0], W[0][1], W[1][1])
    rank = matrix_rank(W, p)
    smith = smith_valuations(D, p)
    check(rank == sum(x == 1 for x in smith), "rank/Smith agreement")
    return pi, D, W, symmetric, rank, smith


def direct_clock_returns(m, p, pi, rank):
    q = p * p
    a, b = lucas(m, pi, q)
    fixed = 0
    for x, y in product(range(q), repeat=2):
        xx = (a * x + b * y) % q
        yy = (b * x + (a + m * b) * y) % q
        fixed += (xx == x and yy == y)
    check(fixed == p ** (4 - rank), "exact p^(4-r) return law")
    check(lucas(m, pi * p, q) == (1, 0), "order divides pi*p")
    check((lucas(m, pi, q) == (1, 0)) == (rank == 0),
          "rank-zero order criterion")
    return fixed


def clock_lift_problem(m, p, age, base, correction):
    q = p * p
    a, b = lucas(m, age, q)
    P = [[a, b], [b, a + m * b]]
    J = [[(P[i][j] - int(i == j)) % p for j in range(2)] for i in range(2)]
    lift = tuple((base[i] + p * correction[i]) % q for i in range(2))
    returned = mat_vec(P, lift, q)
    difference = [(returned[i] - lift[i]) for i in range(2)]
    check(all(x % p == 0 for x in difference), "prescribed-age division")
    defect = tuple(x // p % p for x in difference)
    return W2Problem(p, matrix_columns(J, p), defect), J, difference


def pillar_b():
    expected = {
        (1, 2): (3, (0, 1, 1), 2, (1, 1), 4),
        (4, 2): (2, (0, 0, 0), 0, (2, 2), 16),
        (4, 3): (8, (0, 0, 0), 0, (2, 2), 81),
        (1, 5): (20, (1, 3, 4), 1, (1, 2), 125),
        (2, 13): (28, (0, 0, 0), 0, (2, 2), 28561),
    }
    returns = {}
    ranks = {}
    for (m, p), wanted in expected.items():
        pi, D, W, symmetric, rank, smith = clock_data(m, p)
        check((pi, symmetric, rank, smith) == wanted[:4], "clock witness data")
        fixed = direct_clock_returns(m, p, pi, rank)
        check(fixed == wanted[4], "clock witness return count")
        returns[m, p] = fixed
        ranks[m, p] = rank

    # Ramified rank-one witness and its exact kernel eigenline.
    pi, D, W, symmetric, rank, smith = clock_data(1, 5)
    check((1 * 1 + 4) % 5 == 0 and pi == 4 * 5, "ramified order")
    check(rank == 1 and smith == (1, 1 + valuation(5, 5)),
          "ramified Smith law")
    check(mat_vec(W, (2, 1), 5) == (0, 0), "ramified kernel line")
    check(returns[1, 5] == 5 ** 3, "ramified return")

    # Wall-Sun-Sun period-equality witness, minimal for m=2 among primes <=13.
    earlier = []
    for p in (2, 3, 5, 7, 11, 13):
        data = clock_data(2, p)
        earlier.append(data[4])
        if p < 13:
            check(data[4] != 0, "no earlier m=2 rank zero")
    check(earlier[-1] == 0 and returns[2, 13] == 13 ** 4,
          "Wall-Sun-Sun rank-zero witness")
    check((2 * 2 + 4) % 13 != 0, "unramified WSS discriminant")

    # At the shorter age four, test every lift over every fixed base vector.
    m, p, age = 1, 5, 4
    fixed_bases = []
    for base in product(range(p), repeat=2):
        a, b = lucas(m, age, p)
        P = [[a, b], [b, a + m * b]]
        if mat_vec(P, base, p) == base:
            fixed_bases.append(base)
    check(len(fixed_bases) == p, "age-four eigenline")
    gauge_checked = False
    for base in fixed_bases:
        keys = set()
        retained = 0
        first_problem = None
        for correction in product(range(p), repeat=2):
            problem, J, difference = clock_lift_problem(m, p, age, base, correction)
            keys.add(problem.key)
            retained += all(x == 0 for x in difference)
            if first_problem is None:
                first_problem = problem
        check(len(keys) == 1, "B lift-choice class invariance")
        check(retained in (0, p), "B retained-lift count")
        if any(base):
            check(retained == 0, "ramified shorter-period obstruction")
            if not gauge_checked:
                check_gauge(first_problem, space_vectors(first_problem.J, p),
                            "B age-four gauge")
                gauge_checked = True
    check(gauge_checked, "B gauge witness present")

    RESULTS["B"] = {
        "returns": returns,
        "ranks": ranks,
        "ramified": (pi, symmetric, rank, smith),
        "wss_rank": ranks[2, 13],
        "earlier_m2_ranks": tuple(earlier),
    }


# ---------------------------------------------------------------------------
# Pillar C: d=35 binary sign formula and normalized fixed-equation lifts.


def residue_orbit(d, p):
    check(gcd(d, p) == 1, "coprime orbit")
    result = []
    t = 1
    while True:
        result.append(t)
        t = t * p % d
        if t == 1:
            return result


def sign_count(d, a):
    H = residue_orbit(d, 2)
    return sum(d <= 4 * (t * a % d) < 2 * d for t in H)


def normalized_binary_return(d, A):
    epsilon = sum(sign_count(d, a) for a in A)
    return 1 + 2 * (epsilon % 2), epsilon


def exact_slope(d, A, p):
    H = residue_orbit(d, p)
    return len(A) - 1 - Fraction(
        sum(t * a % d for a in A for t in H), d * len(H))


def gauss_certificate(A, sign, trace_coefficients):
    q = 4096
    G = [1] + [0] * 34
    for a in A:
        G = [
            sum(c * G[(i - j * a) % 35] for j, c in enumerate(trace_coefficients))
            for i in range(35)
        ]
    G[0] -= sign * q ** 4
    check(all(G[i] - G[i - 5] - G[i - 7] + G[i - 12] == 0
              for i in range(35)), "independent Gauss-product identity")


def packet_lifts(sign):
    """Enumerate all 2^8 base classes and all 2^8 lifts of each class."""
    surviving = 0
    zero = (0,) * 8
    for base in product(range(2), repeat=8):
        defect = base if sign == 3 else zero
        problem = W2Problem(2, [], defect)
        check(problem.obstructed == (sign == 3 and any(base)),
              "packet engine obstruction")
        retained = 0
        for correction in product(range(2), repeat=8):
            lift = tuple(base[i] + 2 * correction[i] for i in range(8))
            retained += all((sign * x - x) % 4 == 0 for x in lift)
        expected = 256 if sign == 1 or not any(base) else 0
        check(retained == expected, "packet fixed-lift enumeration")
        surviving += retained > 0
        if base == zero or sum(base) == 1:
            check_gauge(problem, space_vectors(problem.J, 2, 8), "C packet gauge")
    return surviving


def pillar_c():
    d = 35
    minus = (1, 3, 8, 10, 26, 28, 31, 33)
    plus = (1, 6, 11, 16, 21, 26, 28, 31)
    check(len(residue_orbit(d, 2)) == 12, "degree-35 order")
    units = [t for t in range(1, d) if gcd(t, d) == 1]
    check(len(units) == 24, "degree-35 units")
    for A in (minus, plus):
        for t in units:
            check(sum(t * a % d for a in A) == 140, "balanced packet")
            check(exact_slope(d, A, t) == Fraction(3), "exact packet slope")
    counts_minus = tuple(sign_count(d, a) for a in minus)
    counts_plus = tuple(sign_count(d, a) for a in plus)
    check(counts_minus == (3, 3, 3, 4, 3, 3, 3, 3), "minus sign counts")
    check(counts_plus == (3, 3, 3, 3, 3, 3, 3, 3), "plus sign counts")
    return_minus, epsilon_minus = normalized_binary_return(d, minus)
    return_plus, epsilon_plus = normalized_binary_return(d, plus)
    check((return_minus, epsilon_minus) == (3, 25), "negative normalized return")
    check((return_plus, epsilon_plus) == (1, 24), "positive normalized return")
    check(return_minus % 2 == return_plus % 2 == 1, "mod-2 collapse")
    check(return_minus % 4 == 3 and return_plus % 4 == 1, "mod-4 separation")
    check(((return_minus % 2, (return_minus // 2) % 2),
           (return_plus % 2, (return_plus // 2) % 2)) == ((1, 1), (1, 0)),
          "second-Witt coordinates")

    # Independent F_4096 trace and integral Gauss-product certificates.
    q = 4096
    powers = [1]
    for _ in range(q - 2):
        a = powers[-1] << 1
        powers.append(a ^ 0x1053 if a >= q else a)
    check(len(set(powers)) == q - 1, "F_4096 primitive power list")
    check(powers[-1] == 0x1053 >> 1, "F_4096 cycle closure")
    trace = [0] * 35
    for j in range(q - 1):
        t = 0
        for s in range(12):
            t ^= powers[(j << s) % (q - 1)]
        check(t in (0, 1), "binary trace value")
        trace[j % 35] += 1 - 2 * t
    check(trace == [
        -27, -11, -11, 5, -11, 5, 5, 5, -11, -11,
        5, -11, 5, 5, 5, 21, -11, 5, -11, 5,
        5, 5, -11, -11, 5, 21, 5, 5, 5, -11,
        21, 5, -11, 5, 5,
    ], "trace coefficient vector")
    gauss_certificate(minus, -1, trace)
    gauss_certificate(plus, 1, trace)

    surviving_minus = packet_lifts(3)
    surviving_plus = packet_lifts(1)
    check(surviving_minus == 1 and surviving_plus == 256,
          "fixed-class image separation")
    check([x for x in range(4) if (-x - x) % 4 == 0] == [0, 2],
          "scalar minus-one fixed lifts")

    RESULTS["C"] = {
        "return_minus": return_minus,
        "return_plus": return_plus,
        "epsilon_minus": epsilon_minus,
        "epsilon_plus": epsilon_plus,
        "surviving_minus": surviving_minus,
        "surviving_plus": surviving_plus,
    }


# ---------------------------------------------------------------------------
# Pillar D: conductor, normalized Frobenius defect, and lift dependence.


def frobenius_defect(M, p, k):
    modulus = p ** k
    P = mat_pow(M, p, modulus)
    D = [[P[i][j] - int(i == j) for j in range(len(M))] for i in range(len(M))]
    check(all(x % p == 0 for row in D for x in row), "Frobenius defect division")
    return [[x // p % (p ** (k - 1)) for x in row] for row in D]


def semigroup_member(n):
    return any(2 * a + 3 * b == n
               for a in range(n // 2 + 1) for b in range(n // 3 + 1))


def shift_matrix(n):
    return [[int(j == i + 1) for j in range(n)] for i in range(n)]


def perturbed_translation(p, n, correction):
    N = shift_matrix(n)
    L = [[N[i][j] + p * correction[i][j] for j in range(n)]
         for i in range(n)]
    T = [[L[i][j] + int(i == j) for j in range(n)] for i in range(n)]
    return L, T


def bottom_left_correction(p, n, a):
    C = [[0] * n for _ in range(n)]
    if a is not None:
        C[n - 1][0] = p ** (a - 1)
    return C


def linearization_data(U, p):
    """Columns and evaluator of H -> sum_i U^i H U^(p-1-i)."""
    n = len(U)
    powers = [identity(n)]
    for _ in range(p):
        powers.append(mat_mul(powers[-1], U, p))

    def linearization(H):
        result = [[0] * n for _ in range(n)]
        for i in range(p):
            term = mat_mul(mat_mul(powers[i], H, p), powers[p - 1 - i], p)
            result = mat_add(result, term, p)
        return result

    columns = []
    for i, j in product(range(n), repeat=2):
        H = [[0] * n for _ in range(n)]
        H[i][j] = 1
        columns.append(flatten(linearization(H)))
    return columns, linearization


def determinant(A, modulus=0):
    n = len(A)
    if n == 0:
        return 1 % modulus if modulus else 1
    if n == 1:
        return A[0][0] % modulus if modulus else A[0][0]
    total = 0
    for j, x in enumerate(A[0]):
        minor = [row[:j] + row[j + 1:] for row in A[1:]]
        total += (-1) ** j * x * determinant(minor, modulus)
    return total % modulus if modulus else total


def smith_divisor_valuations(D, p, k):
    """Valuations of gcds of minors modulo p^k, capped at k."""
    n = len(D)
    modulus = p ** k
    result = [0]
    for size in range(1, n + 1):
        divisor = 0
        for rows in combinations(range(n), size):
            for cols in combinations(range(n), size):
                minor = [[D[i][j] for j in cols] for i in rows]
                divisor = gcd(divisor, determinant(minor, modulus))
        result.append(k if divisor == 0 else valuation(divisor, p))
    return tuple(result)


def check_smith_law(p, n, a, j, k):
    C = bottom_left_correction(p, n, a)
    L, T = perturbed_translation(p, n, C)
    det_l = determinant(L)
    if a is None:
        check(det_l == 0, "singular translation determinant")
    else:
        check(abs(det_l) == p ** a, "bottom-left determinant valuation")
    modulus = p ** k
    P = mat_pow(T, p ** (1 + j), modulus)
    D = [[(P[i][j] - int(i == j)) % modulus for j in range(n)]
         for i in range(n)]
    actual = smith_divisor_valuations(D, p, k)
    if a is None:
        factors = [1 + j] * (n - 1) + [None]
    else:
        factors = [1 + j] * (n - 1) + [1 + a + j]
    expected = [0]
    prefix = 0
    for factor in factors:
        if factor is None:
            expected.append(k)
        else:
            prefix += factor
            expected.append(min(k, prefix))
    check(actual == tuple(expected), "shifted Smith divisor law")
    return actual


def pillar_d():
    p, k, g = 3, 2, 1
    M = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    M2 = [[-2, 1, 0], [-3, 1, 1], [0, 0, 1]]
    check([[x % p for x in row] for row in M] ==
          [[x % p for x in row] for row in M2], "same residual Frobenius")
    check(mat_pow(M, p, p) == identity(3) and M != identity(3),
          "residual order three")
    E = frobenius_defect(M, p, k)
    E2 = frobenius_defect(M2, p, k)
    check(E == [[0, 1, 1], [0, 0, 1], [0, 0, 0]], "translation defect")
    check(E2 == [[0, 0, 0], [0, 0, 0], [0, 0, 0]], "finite-order defect")
    check(mat_pow(M2, p, p * p) == identity(3), "alternative finite order")
    rank_e = matrix_rank(E, p)
    rank_e2 = matrix_rank(E2, p)
    check((rank_e, rank_e2) == (2, 0), "lift-dependent raw ranks")

    # Fixed matrix + varying vector has J=0 at the full residual return.
    vector_gauge_cases = 0
    for matrix in (M, M2):
        residual = [[x % p for x in row] for row in matrix]
        residual_return = mat_pow(residual, p, p)
        check(residual_return == identity(3), "D full-return vector J=0")
        P = mat_pow(matrix, p, p * p)
        for base in product(range(p), repeat=3):
            keys = set()
            for correction in product(range(p), repeat=3):
                lift = tuple((base[i] + p * correction[i]) % (p * p)
                             for i in range(3))
                returned = mat_vec(P, lift, p * p)
                difference = [returned[i] - lift[i] for i in range(3)]
                check(all(x % p == 0 for x in difference),
                      "D fixed-matrix vector division")
                defect = tuple(x // p % p for x in difference)
                vector_problem = W2Problem(p, [], defect)
                keys.add(vector_problem.key)
                vector_gauge_cases += 1
            check(len(keys) == 1, "D fixed-matrix vector gauge invariance")
    check(vector_gauge_cases == 2 * p ** 6, "D vector gauge case count")

    # c_R=z^2R[z], gap rank one, and conductor colength two.
    for n in range(13):
        check(semigroup_member(n) == (n == 0 or n >= 2), "cusp semigroup")
    for a in range(9):
        in_conductor = all(semigroup_member(a + n) for n in range(13))
        check(in_conductor == (a >= 2 * g), "cusp conductor membership")
    gaps = [n for n in range(2 * g) if not semigroup_member(n)]
    nonconductor = [a for a in range(9)
                    if not all(semigroup_member(a + n) for n in range(13))]
    check(gaps == [1] and nonconductor == [0, 1], "gap and colength")

    # im(E)=span(f0,f1), and its N-annihilator is exactly (z^2).
    image = space_vectors(rref(matrix_columns(E, p), p), p)
    expected_image = space_vectors(rref([(1, 0, 0), (0, 1, 0)], p), p)
    check(image == expected_image, "defect image/conductor module")
    N = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
    N2 = mat_mul(N, N, p)
    annihilators = []
    for coefficients in product(range(p), repeat=3):
        action = [[(coefficients[0] * int(i == j) +
                    coefficients[1] * N[i][j] +
                    coefficients[2] * N2[i][j]) % p
                   for j in range(3)] for i in range(3)]
        kills = all(all(x == 0 for x in mat_vec(action, v, p)) for v in image)
        if kills:
            annihilators.append(coefficients)
        check(kills == (coefficients[0] == 0 and coefficients[1] == 0),
              "conductor annihilator")
    check(len(annihilators) == p, "annihilator ideal size")

    # The actual linearization for corrections M -> M+pH modulo p^2.
    U = [[x % p for x in row] for row in M]
    tangent, linearization = linearization_data(U, p)
    problem = W2Problem(p, tangent, flatten(E))
    problem2 = W2Problem(p, tangent, flatten(E2))
    check(len(problem.J) == 3 and problem.coker_dim == 6, "D linearization rank")
    check(problem.key == (0,) * 9 and problem2.key == (0,) * 9,
          "D coker classes both vanish")
    check_gauge(problem, space_vectors(problem.J, p), "D translation gauge")
    check_gauge(problem2, space_vectors(problem2.J, p), "D alternative gauge")
    correction = [[((M2[i][j] - M[i][j]) // p) % p for j in range(3)]
                  for i in range(3)]
    check(mat_add(E, linearization(correction), p) == E2,
          "exact lift-cocycle relation")

    RESULTS["D"] = {
        "rank_e": rank_e,
        "rank_e2": rank_e2,
        "rank_j": len(problem.J),
        "key_e": problem.key,
        "key_e2": problem2.key,
        "colength": 2 * g,
        "vector_gauge_cases": vector_gauge_cases,
    }


def pillar_d_countertests():
    # Derivative images are exactly span(N^j), p-n <= j < n.
    derivative_ranks = {}
    raw_ranks = {}
    for p, n in ((7, 3), (7, 5), (3, 3)):
        N = shift_matrix(n)
        U = [[N[i][j] + int(i == j) for j in range(n)] for i in range(n)]
        tangent, _ = linearization_data(U, p)
        actual_basis = rref(tangent, p)
        powers = [identity(n)]
        for _ in range(n):
            powers.append(mat_mul(powers[-1], N, p))
        expected_columns = [flatten(powers[j]) for j in range(p - n, n)]
        expected_basis = rref(expected_columns, p)
        check(space_vectors(actual_basis, p, n * n) ==
              space_vectors(expected_basis, p, n * n),
              "derivative image span law")
        derivative_ranks[p, n] = len(actual_basis)
        check(len(actual_basis) == {(7, 3): 0, (7, 5): 3, (3, 3): 3}[p, n],
              "derivative image rank")

        if (p, n) != (3, 3):
            defects = []
            for a in (1, 2, None):
                C = bottom_left_correction(p, n, a)
                _, T = perturbed_translation(p, n, C)
                defects.append(frobenius_defect(T, p, 2))
            ranks = tuple(matrix_rank(E, p) for E in defects)
            check(ranks == (n - 1,) * 3, "strict n<p raw rank law")
            raw_ranks[p, n] = ranks
            if n == 3:
                check(defects[0] == defects[1] == defects[2],
                      "frozen derivative countertest")
            else:
                check(len({flatten(E) for E in defects}) > 1,
                      "mutable derivative countertest")

    # At n=p=3, explicit lifts realize every raw defect rank 0,1,2,3.
    rank_examples = {}
    for wanted in (0, 1, 2, 3):
        C = [[0] * 3 for _ in range(3)]
        if wanted == 0:
            C[2][1] = C[2][2] = 2
        elif wanted == 1:
            C[2][1] = 2
        elif wanted == 3:
            C[2][0] = 1
        _, T = perturbed_translation(3, 3, C)
        E = frobenius_defect(T, 3, 2)
        rank = matrix_rank(E, 3)
        check(rank == wanted, "n=p all-rank countertest")
        rank_examples[wanted] = E
    check(set(rank_examples) == {0, 1, 2, 3}, "n=p rank spectrum")
    raw_ranks[3, 3] = tuple(sorted(rank_examples))

    # Requested B->D Smith transfer tests: n<p, two ages and two levels.
    smith_cases = 0
    for p, n in ((5, 3), (7, 5)):
        for a in (1, 2, None):
            for j in (0, 1):
                for k in (2, 3):
                    check_smith_law(p, n, a, j, k)
                    smith_cases += 1
    check(smith_cases == 24, "Smith transfer case count")

    # The strict exclusion n<p is necessary: (p,n,a)=(3,3,1) fails it.
    C = bottom_left_correction(3, 3, 1)
    _, T = perturbed_translation(3, 3, C)
    modulus = 3 ** 4
    P = mat_pow(T, 3, modulus)
    D = [[(P[i][j] - int(i == j)) % modulus for j in range(3)]
         for i in range(3)]
    excluded_actual = smith_divisor_valuations(D, 3, 4)
    check(excluded_actual == (0, 1, 2, 3), "n=p Smith counterexample")
    check(excluded_actual != (0, 1, 2, 4), "excluded n=p formula failure")

    RESULTS["D_extra"] = {
        "derivative_ranks": derivative_ranks,
        "raw_ranks": raw_ranks,
        "smith_cases": smith_cases,
        "excluded_actual": excluded_actual,
    }


# ---------------------------------------------------------------------------
# Adversarial claims: each FALSIFY line records an explicit counterexample.


def falsification_suite():
    A = RESULTS["A"]
    B = RESULTS["B"]
    C = RESULTS["C"]
    D = RESULTS["D"]
    check(A["integer_old"] != A["integer_new"], "integer move counterexample")
    check(A["bit_old"] != A["bit_new"], "bit move counterexample")
    check(A["pair_old"] == A["pair_new"], "pair-only counterexample")
    check(A["persistent_old"] and A["persistent_new"], "preservation counterexample")
    check(C["return_minus"] % 2 == C["return_plus"] % 2 and
          C["return_minus"] % 4 != C["return_plus"] % 4,
          "mod-p-only C counterexample")
    check(D["rank_e"] != D["rank_e2"], "raw D lift counterexample")
    check(D["key_e"] == D["key_e2"] == (0,) * 9,
          "D coker overclaim counterexample")
    check(set(B["ranks"].values()) == {0, 1, 2}, "B rank separation")
    check(RESULTS["D_extra"]["smith_cases"] == 24 and
          RESULTS["D_extra"]["excluded_actual"] == (0, 1, 2, 3),
          "Smith transfer and exclusion countertests")
    for (m, p), fixed in B["returns"].items():
        check(fixed == p ** (4 - B["ranks"][m, p]), "B falsification return law")
    RESULTS["falsifications"] = (
        "equivalence_move_invariance_A",
        "pair_only_flip_test_A",
        "mod_p_only_sufficiency_A_C_D",
        "raw_frobenius_lift_invariance_D",
        "noncanonical_coker_overclaim_D",
        "constant_rank_return_law_B",
        "smith_transfer_formula_at_n_eq_p",
    )


def main():
    run("A", pillar_a)
    run("B", pillar_b)
    run("C", pillar_c)
    run("D", pillar_d)
    run("D", pillar_d_countertests)
    run("F", falsification_suite)
    A = RESULTS["A"]
    B = RESULTS["B"]
    C = RESULTS["C"]
    D = RESULTS["D"]
    print("W2 universal split: exact int/Fraction; unified K+im(J) engine")
    print("A checks=%d min_integer=2 min_bit=3 pairs=%d target=%d carries=%d,%d ranks=%d,%d" %
          (RESULTS["A_checks"], A["pair_cases"], A["target"], A["carry_old"],
           A["carry_new"], A["rank_old"], A["rank_new"]))
    print("A switches integer=%s->%s bit=%s->%s persistent=%s->%s pair_only=%s->%s" %
          (A["integer_old"], A["integer_new"], A["bit_old"], A["bit_new"],
           A["persistent_old"], A["persistent_new"], A["pair_old"], A["pair_new"]))
    print("B checks=%d returns(1,2;4,2;4,3;1,5;2,13)=%d,%d,%d,%d,%d ranks=%d,%d,%d,%d,%d" %
          (RESULTS["B_checks"], B["returns"][1, 2], B["returns"][4, 2],
           B["returns"][4, 3], B["returns"][1, 5], B["returns"][2, 13],
           B["ranks"][1, 2], B["ranks"][4, 2], B["ranks"][4, 3],
           B["ranks"][1, 5], B["ranks"][2, 13]))
    print("B ramified(1,5): pi=20 rank=1 Smith=(1,2) fixed=125; WSS(2,13): pi=28 rank=0 Smith=(2,2) fixed=28561")
    print("C checks=%d d=35 p=2 epsilon=%d,%d mod2=1,1 mod4=%d,%d fixed_classes=%d,%d Gauss=2" %
          (RESULTS["C_checks"], C["epsilon_minus"], C["epsilon_plus"],
           C["return_minus"], C["return_plus"], C["surviving_minus"],
           C["surviving_plus"]))
    print("D checks=%d defect_ranks=%d,%d conductor_colength=%d rankJ=%d coker_nonzero=%d,%d" %
          (RESULTS["D_checks"], D["rank_e"], D["rank_e2"], D["colength"],
           D["rank_j"], any(D["key_e"]), any(D["key_e2"])))
    extra = RESULTS["D_extra"]
    print("D derivative rankJ(7,3;7,5;3,3)=%d,%d,%d raw_ranks(7,3)=%s (7,5)=%s (3,3)=%s" %
          (extra["derivative_ranks"][7, 3], extra["derivative_ranks"][7, 5],
           extra["derivative_ranks"][3, 3], extra["raw_ranks"][7, 3],
           extra["raw_ranks"][7, 5], extra["raw_ranks"][3, 3]))
    print("D Smith n<p cases=%d ages=p,p^2 levels=2,3; excluded(3,3,a=1) divisors=%s" %
          (extra["smith_cases"], extra["excluded_actual"]))
    print("HOLDS fixed-scheme gauge classes A/B/C modulo im(J); D coker classes also agree")
    print("HOLDS fixed-matrix varying-vector full-return J=0 in B/C/D; matrix-lift variation is external")
    for name in RESULTS["falsifications"]:
        print("FALSIFY " + name)
    total = sum(RESULTS[name + "_checks"] for name in ("A", "B", "C", "D", "F"))
    print("F checks=%d total_checks=%d status=PASS" % (RESULTS["F_checks"], total))


if __name__ == "__main__":
    main()
