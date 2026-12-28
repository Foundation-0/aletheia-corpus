"""Exact checker for certificates about binary codes, chain complexes, Tanner graphs and small matroids.

It reads JSON, computes with integers only, and gives one of three answers for each certificate: accepted, rejected with
a list of faults, or refused with a reason. It shares no code with the Lean proofs and uses other methods where there is
a choice: null spaces for ranks and boundaries, polynomials for the MacWilliams identity, permutations for determinants,
and supports of relations for matroids.

  python3 -I -B check_coding_homology.py certificates.json

The file holds three lists. `genuine` certificates must be accepted, `tampered` ones must be rejected with the listed
faults, and `malformed` texts must be refused with the listed reason. The exit status is 0 if all answers agree.
"""
import json
import sys
from itertools import combinations, permutations, product
from math import comb

LONG = 10 ** 60
WORK = 4096


class Refused(Exception):
    """The input does not fit the format."""


class Decimal:
    """Stands for a number that is not written as an integer."""


class Object:
    """A JSON object that still knows repeated keys."""

    def __init__(self, pairs):
        self.pairs = pairs


# ---------------------------------------------------------------- reading
def whole(text):
    """An integer. Very long ones are refused later, so only their sign matters."""
    if len(text) <= 100:
        return int(text)
    return -LONG if text.startswith("-") else LONG


def parse(text):
    try:
        return json.loads(text, object_pairs_hook=Object, parse_int=whole,
                          parse_float=lambda _: Decimal(), parse_constant=lambda _: Decimal())
    except (ValueError, RecursionError):
        raise Refused("notJson") from None


def scan(x):
    """Refuse decimal numbers and repeated keys, in the order of the text."""
    if isinstance(x, Decimal):
        raise Refused("floatNumber")
    if isinstance(x, list):
        for v in x:
            scan(v)
    if isinstance(x, Object):
        for _, v in x.pairs:
            scan(v)
        if len({k for k, _ in x.pairs}) != len(x.pairs):
            raise Refused("duplicateKey")


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def upto(top):
    def read(x):
        if not is_int(x) or x < 0:
            raise Refused("badNatural")
        if x > top:
            raise Refused("tooLarge")
        return x
    return read


natural = upto(64)
quantity = upto(10 ** 9)


def integer(x):
    if not is_int(x):
        raise Refused("badInteger")
    if abs(x) > 64:
        raise Refused("tooLarge")
    return x


def digit(b):
    def read(x):
        if not is_int(x) or not 0 <= x < b:
            raise Refused("badDigit")
        return x
    return read


def boolean(x):
    if not isinstance(x, bool):
        raise Refused("badBoolean")
    return x


def ceiling(x):
    if not isinstance(x, str) or x not in ("singleton", "hamming", "plotkin"):
        raise Refused("unknownWord")
    return x


def base(x):
    if not is_int(x) or x not in (2, 3):
        raise Refused("unknownWord")
    return x


def shape(ok):
    if not ok:
        raise Refused("badShape")


def limit(ok):
    if not ok:
        raise Refused("tooLarge")


def listing(item, x):
    shape(isinstance(x, list))
    limit(len(x) <= 32)
    return [item(v) for v in x]


def table(item, x):
    """At least one row and one column, and rows of equal length."""
    t = listing(lambda r: listing(item, r), x)
    shape(t and t[0] and all(len(r) == len(t[0]) for r in t))
    return t


def wide(x):
    return table(digit(2), x)


def fit(n, x):
    t = listing(lambda r: listing(digit(2), r), x)
    shape(t and all(len(r) == n for r in t))
    return t


def vector(n, x):
    v = listing(digit(2), x)
    shape(len(v) == n)
    return v


def small(q, x):
    t = table(digit(q), x)
    limit(len(t[0]) <= 7 and len(t) <= 4)
    return t


def reach(n, x):
    d = natural(x)
    limit(ball(n, d - 1) <= WORK)
    return d


# ---------------------------------------------------------------- binary vectors as lists of 0 and 1
def ball(n, t):
    """The number of vectors within distance t; for t below 0 the vector itself."""
    return sum(comb(n, k) for k in range(max(t, 0) + 1))


def weight(v):
    return sum(v)


def parity(r, v):
    return sum(a & b for a, b in zip(r, v)) % 2


def syndrome(H, v):
    return tuple(parity(r, v) for r in H)


def in_kernel(H, v):
    return not any(syndrome(H, v))


def null_space(rows, n):
    """A basis of the vectors orthogonal to all rows. Each row in turn cuts the space."""
    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    for r in rows:
        odd = [v for v in basis if parity(r, v)]
        if odd:
            first = odd[0]
            basis = [v if not parity(r, v) else [a ^ b for a, b in zip(v, first)] for v in basis if v is not first]
    return basis


def rank(rows, n):
    return n - len(null_space(rows, n))


def orthogonal(A, B):
    return all(parity(a, b) == 0 for a in A for b in B)


def vectors_of_weight(n, k):
    for places in combinations(range(n), k):
        v = [0] * n
        for p in places:
            v[p] = 1
        yield v


def lighter(n, d):
    """All vectors with weight below d, from light to heavy."""
    for k in range(min(d, n + 1)):
        yield from vectors_of_weight(n, k)


def heavy_words(H, n, d):
    return all(not any(v) or not in_kernel(H, v) for v in lighter(n, d))


def heavy_cycles(X, Z, n, d):
    """Every cycle lighter than d is a boundary: orthogonal to all cocycles."""
    cocycles = null_space(Z, n)
    return all(not in_kernel(X, v) or in_kernel(cocycles, v) for v in lighter(n, d))


def is_boundary(Z, v):
    return in_kernel(null_space(Z, len(v)), v)


def distance(v, w):
    return sum(a != b for a, b in zip(v, w))


def apart(words, d):
    return all(distance(v, w) >= d for v, w in combinations(words, 2))


# ---------------------------------------------------------------- codes
def check_code(c):
    H = wide(c["checks"])
    n = len(H[0])
    k, d, w = natural(c["dimension"]), reach(n, c["distance"]), vector(n, c["word"])
    yield rank(H, n) + k == n, "dimensionMismatch"
    yield heavy_words(H, n, d), "lighterWord"
    yield in_kernel(H, w), "notAWord"
    yield any(w), "zeroWord"
    yield weight(w) == d, "weightMismatch"


def check_dual(c):
    G = wide(c["generators"])
    n = len(G[0])
    H = fit(n, c["checks"])
    yield orthogonal(G, H), "notOrthogonal"
    yield rank(G, n) + rank(H, n) == n, "rankMismatch"


def check_self_dual(c):
    G = wide(c["generators"])
    n = len(G[0])
    yield orthogonal(G, G), "notOrthogonal"
    yield 2 * rank(G, n) == n, "rankMismatch"


def times(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def transform(weights):
    """The coefficients of the sum of A_i (1 + y)^(n - i) (1 - y)^i."""
    n = len(weights) - 1
    total = [0] * (n + 1)
    for i, a in enumerate(weights):
        term = [1]
        for k in range(n):
            term = times(term, [1, -1] if k < i else [1, 1])
        total = [s + a * t for s, t in zip(total, term)]
    return total


def check_weights(c):
    G = wide(c["generators"])
    n = len(G[0])
    limit(n <= 16 and len(G) <= 6)
    A = listing(quantity, c["weights"])
    shape(len(A) == n + 1)
    B = listing(quantity, c["dualWeights"])
    shape(len(B) == n + 1)
    yield rank(G, n) == len(G), "notIndependent"
    counts = [0] * (n + 1)
    for x in product((0, 1), repeat=len(G)):
        counts[sum(parity(column, x) for column in zip(*G))] += 1
    yield counts == A, "weightsMismatch"
    yield [2 ** len(G) * b for b in B] == transform(A), "dualWeightsMismatch"


def check_decode(c):
    H = wide(c["checks"])
    n = len(H[0])
    y, e = vector(n, c["received"]), vector(n, c["error"])
    limit(ball(n, weight(e) - 1) <= WORK)
    s = syndrome(H, e)
    yield s == syndrome(H, y), "syndromeMismatch"
    yield all(syndrome(H, v) != s for v in lighter(n, weight(e))), "lighterError"


def check_perfect(c):
    H = wide(c["checks"])
    n = len(H[0])
    t = natural(c["radius"])
    limit(len(H) <= 12 and ball(n, t) <= WORK)
    seen = [syndrome(H, v) for v in lighter(n, t + 1)]
    yield len(set(seen)) == len(seen), "syndromesCollide"
    yield ball(n, t) == 2 ** rank(H, n), "spaceLeft"


# ---------------------------------------------------------------- numbers of words
def applies(bound, n, d):
    return {"singleton": 1 <= d <= n + 1, "hamming": d >= 1, "plotkin": d <= n < 2 * d}[bound]


def most_words(bound, n, d):
    """The largest number of words that the bound allows. Outside its range the number has no meaning."""
    if bound == "singleton":
        return 2 ** max(n + 1 - d, 0)
    if bound == "hamming":
        return 2 ** n // ball(n, (d - 1) // 2)
    return 2 * (d // (2 * d - n)) if 2 * d > n else 0


def check_optimal(c):
    n, d = natural(c["length"]), natural(c["distance"])
    words, bound = fit(n, c["words"]), ceiling(c["bound"])
    yield apart(words, d), "tooClose"
    yield applies(bound, n, d), "boundNotApplicable"
    yield most_words(bound, n, d) <= len(words), "notTight"


def check_excluded(c):
    n, k, d, bound = natural(c["length"]), natural(c["dimension"]), natural(c["distance"]), ceiling(c["bound"])
    yield applies(bound, n, d), "boundNotApplicable"
    yield most_words(bound, n, d) < 2 ** k, "boundAllows"


def check_maximal(c):
    n = natural(c["length"])
    limit(n <= 8)
    d, words = natural(c["distance"]), fit(n, c["words"])
    yield d >= 1, "distanceZero"
    yield apart(words, d), "tooClose"
    yield all(min(distance(v, w) for w in words) <= max(d - 1, 0) for v in product((0, 1), repeat=n)), "uncovered"


# ---------------------------------------------------------------- complexes
def pair(c):
    X = wide(c["X"])
    return len(X[0]), X, fit(len(X[0]), c["Z"])


def check_complex(c):
    n, X, Z = pair(c)
    k = natural(c["dimension"])
    yield orthogonal(X, Z), "notComplex"
    yield rank(X, n) + rank(Z, n) + k == n, "homologyMismatch"


def check_distance(c):
    n, X, Z = pair(c)
    k = natural(c["dimension"])
    d, e = reach(n, c["cycleDistance"]), reach(n, c["cocycleDistance"])
    z, x = vector(n, c["cycle"]), vector(n, c["cocycle"])
    yield orthogonal(X, Z), "notComplex"
    yield rank(X, n) + rank(Z, n) + k == n, "homologyMismatch"
    yield heavy_cycles(X, Z, n, d), "lighterCycle"
    yield heavy_cycles(Z, X, n, e), "lighterCocycle"
    yield in_kernel(X, z), "notCycle"
    yield not is_boundary(Z, z), "trivialCycle"
    yield weight(z) == d, "cycleWeight"
    yield in_kernel(Z, x), "notCocycle"
    yield not is_boundary(X, x), "trivialCocycle"
    yield weight(x) == e, "cocycleWeight"


def check_nontrivial(c):
    n, X, Z = pair(c)
    z = vector(n, c["cycle"])
    yield in_kernel(X, z), "notCycle"
    yield not is_boundary(Z, z), "trivialCycle"


def check_filling(c):
    Z = wide(c["Z"])
    v, s = vector(len(Z[0]), c["vector"]), vector(len(Z), c["filling"])
    yield [parity(column, s) for column in zip(*Z)] == v, "fillingMismatch"


def check_basis(c):
    n, X, Z = pair(c)
    B = fit(n, c["cycles"])
    whole_rank, boundaries = rank(B + Z, n), rank(Z, n)
    yield orthogonal(X, Z), "notComplex"
    yield orthogonal(X, B), "notCycle"
    yield whole_rank == len(B) + boundaries, "notIndependent"
    yield whole_rank == len(null_space(X, n)), "notGenerating"


def check_clash(c):
    n, X, Z = pair(c)
    i, j = natural(c["row"]), natural(c["other"])
    inside = i < len(X) and j < len(Z)
    yield inside, "indexRange"
    yield inside and parity(X[i], Z[j]) == 1, "rowsCommute"


def product_rows(H1, H2):
    """The checks of the product, from edges between places: (a, b) for two places, (i, j) for two checks."""
    r1, n1, r2, n2 = len(H1), len(H1[0]), len(H2), len(H2[0])
    n = n1 * n2 + r1 * r2
    X, Z = [], []
    for i, b in product(range(r1), range(n2)):
        row = [0] * n
        for a in range(n1):
            row[a * n2 + b] = H1[i][a]
        for j in range(r2):
            row[n1 * n2 + i * r2 + j] = H2[j][b]
        X.append(row)
    for a, j in product(range(n1), range(r2)):
        row = [0] * n
        for b in range(n2):
            row[a * n2 + b] = H2[j][b]
        for i in range(r1):
            row[n1 * n2 + i * r2 + j] = H1[i][a]
        Z.append(row)
    return X, Z


def check_product(c):
    H1, H2 = wide(c["first"]), wide(c["second"])
    n = len(H1[0]) * len(H2[0]) + len(H1) * len(H2)
    limit(n <= 32)
    X, Z = fit(n, c["X"]), fit(n, c["Z"])
    k = natural(c["dimension"])
    trueX, trueZ = product_rows(H1, H2)
    yield X == trueX, "productXMismatch"
    yield Z == trueZ, "productZMismatch"
    yield k == n - rank(trueX, n) - rank(trueZ, n), "homologyMismatch"


# ---------------------------------------------------------------- Tanner graphs
def check_four_cycle(c):
    H = wide(c["checks"])
    i, j, a, b = natural(c["row"]), natural(c["other"]), natural(c["place"]), natural(c["otherPlace"])
    inside = i < len(H) and j < len(H) and a < len(H[0]) and b < len(H[0])
    yield inside, "indexRange"
    yield inside and i != j and a != b and all(H[r][p] for r in (i, j) for p in (a, b)), "notFourCycle"


def check_one_round(c):
    H = wide(c["checks"])
    t = natural(c["errors"])
    yield all(sum(p * q for p, q in zip(r, s)) <= 1 for r, s in combinations(H, 2)), "sharedPlaces"
    yield min(map(sum, zip(*H))) >= 2 * t, "degreeTooSmall"


def flips(H, y):
    """The places at which more than half of the checks fail."""
    s = syndrome(H, y)
    return [j for j, column in enumerate(zip(*H)) if 2 * sum(p * q for p, q in zip(column, s)) > sum(column)]


def check_stall(c):
    H = wide(c["checks"])
    n = len(H[0])
    d, e = reach(n, c["distance"]), vector(n, c["error"])
    yield heavy_words(H, n, d), "lighterWord"
    yield 2 * weight(e) < d, "tooManyErrors"
    yield not in_kernel(H, e) and not flips(H, e), "notStalled"


# ---------------------------------------------------------------- matroids
def subsets(n):
    for bits in range(2 ** n):
        yield frozenset(i for i in range(n) if bits >> i & 1)


def independent_sets(M, q):
    """The sets of columns that contain no support of a relation."""
    n = len(M[0])
    supports = {frozenset(i for i, a in enumerate(x) if a) for x in product(range(q), repeat=n)
                if any(x) and all(sum(a * b for a, b in zip(r, x)) % q == 0 for r in M)}
    circuits = [s for s in supports if not any(t < s for t in supports)]
    return {s for s in subsets(n) if not any(t <= s for t in circuits)}


def check_uniform(c):
    q = base(c["field"])
    M, r = small(q, c["matrix"]), natural(c["rank"])
    yield independent_sets(M, q) == {s for s in subsets(len(M[0])) if len(s) <= r}, "notUniform"


LINES = [frozenset(s) for s in ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5))]


def check_plane(c):
    q = base(c["field"])
    M = small(q, c["matrix"])
    shape(len(M[0]) == 7)
    lines = LINES if boolean(c["allLines"]) else LINES[:6]
    yield independent_sets(M, q) == {s for s in subsets(7) if len(s) <= 3 and s not in lines}, "notPlane"


def check_regular(c):
    M, N = small(2, c["binary"]), small(3, c["ternary"])
    shape(len(M[0]) == len(N[0]))
    yield independent_sets(M, 2) == independent_sets(N, 3), "matroidsDiffer"


def determinant(M):
    """The sum over all permutations."""
    total = 0
    for p in permutations(range(len(M))):
        term = -1 if sum(p[i] > p[j] for i, j in combinations(range(len(M)), 2)) % 2 else 1
        for i, j in enumerate(p):
            term *= M[i][j]
        total += term
    return total


def check_minor(c):
    M = table(integer, c["matrix"])
    rows, columns = listing(natural, c["rows"]), listing(natural, c["columns"])
    limit(len(rows) <= 5)
    det = integer(c["determinant"])

    def rising(top, places):
        return all(p < top for p in places) and all(p < q for p, q in zip(places, places[1:]))

    def entry(i, j):
        """Rows and columns outside the matrix count as 0, and a missing column number as column 0."""
        place = columns[j] if j < len(columns) else 0
        return M[rows[i]][place] if rows[i] < len(M) and place < len(M[0]) else 0

    size = range(len(rows))
    yield len(rows) == len(columns) and rising(len(M), rows) and rising(len(M[0]), columns), "notIncreasing"
    yield determinant([[entry(i, j) for j in size] for i in size]) == det, "determinantMismatch"
    yield abs(det) >= 2, "smallDeterminant"


# ---------------------------------------------------------------- answers
KINDS = {
    "code": (check_code, "checks dimension distance word"),
    "dual": (check_dual, "generators checks"),
    "selfDual": (check_self_dual, "generators"),
    "weights": (check_weights, "generators weights dualWeights"),
    "decode": (check_decode, "checks received error"),
    "perfect": (check_perfect, "checks radius"),
    "optimal": (check_optimal, "length distance words bound"),
    "excluded": (check_excluded, "length dimension distance bound"),
    "maximal": (check_maximal, "length distance words"),
    "complex": (check_complex, "X Z dimension"),
    "distance": (check_distance, "X Z dimension cycleDistance cocycleDistance cycle cocycle"),
    "nontrivial": (check_nontrivial, "X Z cycle"),
    "filling": (check_filling, "Z vector filling"),
    "basis": (check_basis, "X Z cycles"),
    "clash": (check_clash, "X Z row other"),
    "product": (check_product, "first second X Z dimension"),
    "fourCycle": (check_four_cycle, "checks row other place otherPlace"),
    "oneRound": (check_one_round, "checks errors"),
    "stall": (check_stall, "checks distance error"),
    "uniform": (check_uniform, "field matrix rank"),
    "plane": (check_plane, "field matrix allLines"),
    "regular": (check_regular, "binary ternary"),
    "minor": (check_minor, "matrix rows columns determinant"),
}


def judge(x):
    """The answer for parsed data: ("accepted", None), ("rejected", tags) or ("refused", reason)."""
    try:
        scan(x)
        if not isinstance(x, Object):
            raise Refused("notObject")
        fields = dict(x.pairs)
        kind = fields.get("kind")
        if not isinstance(kind, str) or kind not in KINDS:
            raise Refused("unknownKind")
        check, names = KINDS[kind]
        names = names.split()
        if any(name not in fields for name in names):
            raise Refused("missingField")
        if any(name not in names for name in fields if name != "kind"):
            raise Refused("unknownField")
        tags = [tag for ok, tag in check(fields) if not ok]
    except Refused as why:
        return "refused", str(why)
    return ("rejected", tags) if tags else ("accepted", None)


def verdict(text):
    """The answer for one certificate as JSON text."""
    try:
        x = parse(text)
    except Refused as why:
        return "refused", str(why)
    return judge(x)


def check_file(path):
    with open(path, encoding="utf-8") as source:
        data = json.load(source)
    wrong = 0
    for part, expected in (("genuine", "accepted"), ("tampered", "rejected"), ("malformed", "refused")):
        agreed = 0
        for entry in data[part]:
            text = entry["text"] if part == "malformed" else json.dumps(entry["certificate"])
            detail = {"genuine": None, "tampered": entry.get("faults"), "malformed": entry.get("reason")}[part]
            answer = verdict(text)
            agreed += answer == (expected, detail)
            if answer != (expected, detail):
                print(f"DIFFERS {part}/{entry['name']}: {answer[0]} {answer[1]}")
        wrong += len(data[part]) - agreed
        print(f"{part}: {agreed} of {len(data[part])} {expected} as listed")
    return 1 if wrong else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 -I -B check_coding_homology.py certificates.json")
    sys.exit(check_file(sys.argv[1]))
