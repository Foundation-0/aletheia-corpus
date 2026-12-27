"""Exact checker for certificates about linear feedback systems.

It reads JSON, computes with integers and Fractions only, and gives one of three answers for each certificate:
accepted, rejected with a list of faults, or refused with a reason. It shares no code with the Lean proofs and uses
other methods where there is a choice: principal minors for definiteness, simulation for inputs and step responses.

  python3 -I -B check_control_waterbed.py certificates.json

The file holds three lists. `genuine` certificates must be accepted, `tampered` ones must be rejected with the listed
faults, and `malformed` texts must be refused with the listed reason. The exit status is 0 if all answers agree.
"""
import json
import re
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd

LONG = 10 ** 60
FRACTION = re.compile(r"-?(?:0|[1-9][0-9]*)/(?:0|[1-9][0-9]*)", re.ASCII)


class Refused(Exception):
    """The input does not fit the format."""


class Decimal:
    """Stands for a number that is not written as an integer."""


class Ratio:
    """A string of the form p/q, before any test."""

    def __init__(self, p, q):
        self.p, self.q = p, q


class Object:
    """A JSON object that still knows repeated keys."""

    def __init__(self, pairs):
        self.pairs = pairs


# ---------------------------------------------------------------- reading
def whole(text):
    """An integer. Very long ones are refused later, so their value does not matter."""
    return int(text) if len(text) <= 100 else LONG


def convert(x):
    if isinstance(x, str) and FRACTION.fullmatch(x):
        p, q = x.split("/")
        return Ratio(whole(p), whole(q))
    if isinstance(x, list):
        return [convert(v) for v in x]
    if isinstance(x, Object):
        return Object([(k, convert(v)) for k, v in x.pairs])
    return x


def parse(text):
    try:
        return convert(json.loads(text, object_pairs_hook=Object, parse_int=whole,
                                  parse_float=lambda _: Decimal(), parse_constant=lambda _: Decimal()))
    except (ValueError, RecursionError):
        raise Refused("notJson") from None


def scan(x):
    """Refuse decimal numbers, long numbers and repeated keys, in the order of the text."""
    if isinstance(x, Decimal):
        raise Refused("floatNumber")
    if isinstance(x, int) and not isinstance(x, bool) and abs(x) >= LONG:
        raise Refused("tooLarge")
    if isinstance(x, Ratio) and (abs(x.p) >= LONG or x.q >= LONG):
        raise Refused("tooLarge")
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


def natural(x):
    if not is_int(x) or x < 0:
        raise Refused("badNatural")
    if x > 64:
        raise Refused("tooLarge")
    return x


def rational(x):
    if is_int(x):
        return Fraction(x)
    if not isinstance(x, Ratio) or x.q == 0:
        raise Refused("badRational")
    if x.q == 1 or gcd(abs(x.p), x.q) != 1:
        raise Refused("notReduced")
    return Fraction(x.p, x.q)


def boolean(x):
    if not isinstance(x, bool):
        raise Refused("badBoolean")
    return x


def regime(x):
    if x not in ("decays", "keeps", "grows"):
        raise Refused("unknownWord")
    return x


def shape(ok):
    if not ok:
        raise Refused("badShape")


def listing(item, x):
    shape(isinstance(x, list))
    if len(x) > 40:
        raise Refused("tooLarge")
    return [item(v) for v in x]


def row(x):
    return listing(rational, x)


def table(x):
    return listing(row, x)


def fit(m, n, x):
    t = table(x)
    shape(len(t) == m and all(len(r) == n for r in t))
    return t


def square(x):
    t = table(x)
    shape(t and all(len(r) == len(t) for r in t))
    return t


def wide(n, x):
    t = table(x)
    shape(len(t) == n and t[0] and all(len(r) == len(t[0]) for r in t))
    return t


def tall(n, x):
    t = table(x)
    shape(t and all(len(r) == n for r in t))
    return t


def vector(n, x):
    v = row(x)
    shape(len(v) == n)
    return v


def family(n, x):
    t = listing(lambda m: fit(n, n, m), x)
    shape(t)
    return t


def state(n, x):
    s = listing(lambda v: vector(n, v), x)
    shape(len(s) == 2)
    return s


# ---------------------------------------------------------------- exact linear algebra
def turned(M):
    return [list(c) for c in zip(*M)]


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Fraction(0))


def apply(M, x):
    return [dot(r, x) for r in M]


def times(M, N):
    columns = turned(N)
    return [[dot(r, c) for c in columns] for r in M]


def plus(x, y):
    return [a + b for a, b in zip(x, y)]


def scaled(c, x):
    return [c * a for a in x]


def combine(a, M, b, N):
    return [[a * p + b * q for p, q in zip(r, s)] for r, s in zip(M, N)]


def identity(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def determinant(M):
    M = [list(r) for r in M]
    value = Fraction(1)
    for i in range(len(M)):
        p = next((r for r in range(i, len(M)) if M[r][i] != 0), None)
        if p is None:
            return Fraction(0)
        if p != i:
            M[i], M[p], value = M[p], M[i], -value
        value *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return value


def minor(P, rows):
    return determinant([[P[i][j] + P[j][i] for j in rows] for i in rows])


def positive(P):
    """Positive on all nonzero vectors: the leading principal minors of P + P^T are positive."""
    return all(minor(P, range(k)) > 0 for k in range(1, len(P) + 1))


def nonnegative(P):
    """Nowhere negative: all principal minors of P + P^T are at least 0."""
    n = len(P)
    return all(minor(P, rows) >= 0 for k in range(1, n + 1) for rows in combinations(range(n), k))


def pulled(A, P):
    """A^T P A."""
    return times(turned(A), times(P, A))


def certifies(P, A):
    return positive(P) and positive(combine(1, P, -1, pulled(A, P)))


def contracting(A, P, r):
    return nonnegative(combine(r, P, -1, pulled(A, P)))


# ---------------------------------------------------------------- the 22 kinds: read, then list the faults
def reach(f):
    A = square(f["A"])
    n = len(A)
    B = wide(n, f["B"])
    inverse = fit(n * len(B[0]), n, f["inverse"])
    blocks, block = [], B
    for _ in range(n):
        blocks.append(block)
        block = times(A, block)
    whole_matrix = [sum((b[i] for b in blocks), []) for i in range(n)]
    yield times(whole_matrix, inverse) == identity(n), "notInverse"


def untouched(f):
    A = square(f["A"])
    B = wide(len(A), f["B"])
    v = vector(len(A), f["vector"])
    factor = rational(f["factor"])
    yield any(v), "zeroVector"
    yield apply(turned(A), v) == scaled(factor, v), "notEigen"
    yield not any(apply(turned(B), v)), "inputTouches"


def cancelled(f):
    A = square(f["A"])
    n = len(A)
    B = wide(n, f["B"])
    C = tall(n, f["C"])
    T = tall(n, f["reduction"])
    r = len(T)
    a, b, c = fit(r, r, f["smallA"]), fit(r, len(B[0]), f["smallB"]), fit(len(C), r, f["smallC"])
    form = fit(r, r, f["form"])
    rate = rational(f["rate"])
    mode = vector(n, f["mode"])
    factor = rational(f["factor"])
    yield times(T, A) == times(a, T), "stateMismatch"
    yield times(T, B) == b, "inputMismatch"
    yield C == times(c, T), "outputMismatch"
    yield positive(form), "formNotPositive"
    yield 0 <= rate < 1, "rateRange"
    yield contracting(a, form, rate), "rateTooFast"
    yield any(mode), "zeroVector"
    yield apply(A, mode) == scaled(factor, mode), "notEigen"
    yield not any(apply(T, mode)), "modeSeen"
    yield abs(factor) > 1, "modeNotGrowing"


def energy(f):
    A = square(f["A"])
    n = len(A)
    B = wide(n, f["B"])
    steps = natural(f["steps"])
    start, target, h = (vector(n, f[k]) for k in ("start", "target", "multiplier"))
    value = rational(f["energy"])
    duals = [h]
    for _ in range(steps):
        duals.append(apply(turned(A), duals[-1]))
    driven, free = start, start
    for k in range(steps):
        u = apply(turned(B), duals[steps - 1 - k])
        driven = plus(apply(A, driven), apply(B, u))
        free = apply(A, free)
    yield driven == target, "targetMissed"
    yield dot(h, target) - dot(h, free) == value, "energyMismatch"


def stein(f):
    A = square(f["A"])
    P, Q = fit(len(A), len(A), f["form"]), fit(len(A), len(A), f["loss"])
    rate = rational(f["rate"])
    yield positive(P), "formNotPositive"
    yield positive(Q), "lossNotPositive"
    yield combine(1, P, -1, pulled(A, P)) == Q, "steinMismatch"
    yield 0 < rate <= 1, "rateRange"
    yield contracting(A, P, 1 - rate), "rateTooFast"


def schur(f):
    A = fit(2, 2, f["A"])
    t, d = A[0][0] + A[1][1], determinant(A)
    yield boolean(f["stable"]) == (abs(t) < 1 + d and d < 1), "verdictMismatch"


def hurwitz(f):
    A = fit(2, 2, f["A"])
    yield boolean(f["stable"]) == (A[0][0] + A[1][1] < 0 < determinant(A)), "verdictMismatch"


def cayley(f):
    A = square(f["A"])
    n = len(A)
    P, Q = fit(n, n, f["form"]), fit(n, n, f["loss"])
    length = rational(f["length"])
    D = fit(n, n, f["step"])
    yield positive(P), "formNotPositive"
    yield positive(Q), "lossNotPositive"
    yield combine(-1, times(turned(A), P), -1, times(P, A)) == Q, "lyapunovMismatch"
    yield length > 0, "stepNotPositive"
    yield combine(1, D, -1, identity(n)) == times(scaled_matrix(length / 2, A), combine(1, D, 1, identity(n))), \
        "cayleyMismatch"


def scaled_matrix(c, M):
    return [scaled(c, r) for r in M]


def euler(f):
    decay, turn, length = (rational(f[k]) for k in ("decay", "turn", "length"))
    claimed = regime(f["regime"])
    if decay == turn == 0:
        # the limit is 0/0, which the Lean definition reads as 0
        side = length
    else:
        side = length * (decay * decay + turn * turn) - 2 * decay
    yield decay > 0, "dampingNotPositive"
    yield length > 0, "stepNotPositive"
    yield claimed == ("decays" if side < 0 else "keeps" if side == 0 else "grows"), "regimeMismatch"


def switching(f):
    A = square(f["first"])
    n = len(A)
    B, P, Q = (fit(n, n, f[k]) for k in ("second", "firstForm", "secondForm"))
    v = vector(n, f["vector"])
    factor = rational(f["factor"])
    yield certifies(P, A), "firstNotStable"
    yield certifies(Q, B), "secondNotStable"
    yield any(v), "zeroVector"
    yield apply(times(A, B), v) == scaled(factor, v), "notEigen"
    yield abs(factor) > 1, "modeNotGrowing"


def common(f):
    P = square(f["form"])
    modes = family(len(P), f["modes"])
    rate = rational(f["rate"])
    yield positive(P), "formNotPositive"
    yield 0 <= rate < 1, "rateRange"
    yield all(contracting(A, P, rate) for A in modes), "modeNotContracting"


def dwell(f):
    n = natural(f["size"])
    shape(n)
    modes, forms = family(n, f["modes"]), family(n, f["forms"])
    shape(len(modes) == len(forms))
    rate, jump = rational(f["rate"]), rational(f["jump"])
    stay = natural(f["stay"])
    yield all(map(positive, forms)), "formNotPositive"
    yield 0 <= rate <= 1, "rateRange"
    yield all(contracting(A, P, rate) for A, P in zip(modes, forms)), "modeNotContracting"
    yield jump >= 0 and all(nonnegative(combine(jump, P, -1, Q)) for P in forms for Q in forms), "jumpTooSmall"
    yield jump * rate ** stay < 1, "stayTooShort"


def complex_pair(x):
    z = row(x)
    shape(len(z) == 2)
    return z


def product(z, w):
    return [z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]]


def tradeoff(f):
    L, S, T = (complex_pair(f[k]) for k in ("loop", "sensitivity", "complement"))
    s, t = rational(f["first"]), rational(f["second"])
    yield plus(S, product(S, L)) == [1, 0], "sensitivityMismatch"
    yield T == product(L, S), "complementMismatch"
    yield s >= 0 and t >= 0, "boundNegative"
    yield dot(S, S) <= s * s, "firstBoundExceeded"
    yield dot(T, T) <= t * t, "secondBoundExceeded"


def waterbed(f):
    samples = row(f["samples"])
    band = listing(natural, f["band"])
    level = rational(f["level"])
    peak_at = natural(f["peakAt"])
    peak, forced = rational(f["peakSquare"]), rational(f["forced"])

    def power(k):
        """|S|^2 at i^k; the powers of i repeat after four steps."""
        part = [sum((s for j, s in enumerate(samples) if j * k % 4 == r), Fraction(0)) for r in range(4)]
        return (part[0] - part[2]) ** 2 + (part[1] - part[3]) ** 2

    quiet = [k for k in range(4) if k in band]
    loud = [k for k in range(4) if k not in band]
    yield samples[:1] == [1], "firstNotOne"
    yield len(samples) <= 4, "tooManySamples"
    yield level >= 0, "levelNegative"
    yield all(power(k) <= level * level for k in quiet), "bandNotQuiet"
    yield peak_at in loud, "peakInBand"
    yield power(peak_at) == peak and all(power(k) <= peak for k in loud), "peakMismatch"
    yield forced >= 0 and forced * len(loud) <= 4 - len(quiet) * level, "peakNotForced"


def undershoot(f):
    A = square(f["A"])
    n = len(A)
    b, c = vector(n, f["input"]), vector(n, f["output"])
    d = rational(f["direct"])
    P = fit(n, n, f["form"])
    z = rational(f["zero"])
    s, t = vector(n, f["zeroState"]), vector(n, f["steady"])
    time = natural(f["time"])
    x = [Fraction(0)] * n
    for _ in range(time):
        x = plus(apply(A, x), b)
    yield certifies(P, A), "firstNotStable"
    yield z > 1, "zeroNotBeyondOne"
    yield plus(apply(A, s), b) == scaled(z, s) and dot(c, s) + d == 0, "zeroMismatch"
    yield plus(apply(A, t), b) == t, "steadyMismatch"
    yield dot(c, t) + d > 0, "finalNotPositive"
    yield dot(c, x) + d < 0, "stepNotNegative"


def first_move(f):
    gain = rational(f["gain"])
    zeros = row(f["zeros"])
    wrong = boolean(f["wrongWay"])
    yield gain != 0, "gainZero"
    yield all(z > 1 for z in zeros), "zeroNotBeyondOne"
    yield wrong == (len(zeros) % 2 == 1), "verdictMismatch"


def delay(f):
    a, K = rational(f["plant"]), rational(f["gain"])
    d = natural(f["delay"])
    stable = boolean(f["stable"])
    yield d <= 2, "delayNotCovered"
    if d <= 2:
        inside = (abs(a - K) < 1, abs(a) < 1 + K and K < 1, abs(a - K) < 1 and K * (K + a) < 1)[d]
        yield stable == inside, "verdictMismatch"


def numbers(x):
    s = row(x)
    shape(len(s) == 4)
    return s


def small_gain(f):
    blocks = [numbers(f["first"]), numbers(f["second"])]
    p = [rational(f["firstStorage"]), rational(f["secondStorage"])]
    g = [rational(f["firstGain"]), rational(f["secondGain"])]

    def bounded(block, p, g):
        """p x^2 + g^2 u^2 - p x'^2 - y^2 is nowhere negative."""
        a, b, c, d = block
        after = combine(p, times([[a], [b]], [[a, b]]), 1, times([[c], [d]], [[c, d]]))
        return nonnegative(combine(1, [[p, 0], [0, g * g]], -1, after))

    yield min(p) >= 0, "storageNegative"
    yield min(g) >= 0, "gainNegative"
    yield bounded(blocks[0], p[0], g[0]), "firstGainExceeded"
    yield bounded(blocks[1], p[1], g[1]), "secondGainExceeded"
    yield g[0] * g[1] < 1, "productNotSmall"


def passive(f):
    blocks = [numbers(f["first"]), numbers(f["second"])]
    p = [rational(f["firstStorage"]), rational(f["secondStorage"])]
    q = rational(f["loss"])

    def supplied(block, p):
        """(1 - q) p x^2 + u y - p x'^2 is nowhere negative."""
        a, b, c, d = block
        return nonnegative(combine(1, [[(1 - q) * p, c], [0, d]], -p, times([[a], [b]], [[a, b]])))

    yield min(p) > 0, "storageNotPositive"
    yield 0 < q <= 1, "lossRange"
    yield supplied(blocks[0], p[0]), "firstNotPassive"
    yield supplied(blocks[1], p[1]), "secondNotPassive"
    large = all(s[0] != 1 for s in blocks)
    if large:
        (a, b, c, d), (e, g, h, i) = blocks
        large = abs((d + c * b / (1 - a)) * (i + h * g / (1 - e))) > 1
    yield large, "productNotLarge"


def loop_parts(f):
    A = square(f["A"])
    n = len(A)
    B = wide(n, f["B"])
    C = tall(n, f["C"])
    K, L = fit(len(B[0]), n, f["K"]), fit(n, len(C), f["L"])
    return A, B, C, K, L, fit(n, n, f["controllerForm"]), fit(n, n, f["observerForm"])


def loop_faults(A, B, C, K, L, P, R):
    yield certifies(P, combine(1, A, -1, times(B, K))), "controllerNotStable"
    yield certifies(R, combine(1, A, -1, times(L, C))), "observerNotStable"


def observer(f):
    yield from loop_faults(*loop_parts(f))


def saturation(f):
    parts = loop_parts(f)
    A, B, C, K, L = parts[:5]
    limit = rational(f["limit"])
    cycle = listing(lambda s: state(len(A), s), f["cycle"])
    shape(cycle)

    def cut(u):
        """The order of the two tests matters only for a negative limit, which is a fault of its own."""
        return -limit if u < -limit else limit if u > limit else u

    def after(x, z):
        push = apply(B, [cut(-u) for u in apply(K, z)])
        seen = plus(apply(C, x), scaled(-1, apply(C, z)))
        return [plus(apply(A, x), push), plus(plus(apply(A, z), push), apply(L, seen))]

    yield from loop_faults(*parts)
    yield limit > 0, "limitNotPositive"
    yield all(after(*s) == t for s, t in zip(cycle, cycle[1:] + cycle[:1])), "cycleBroken"
    yield any(cycle[0][0]), "startZero"


def runaway(f):
    a, limit, start = (rational(f[k]) for k in ("plant", "limit", "start"))
    yield a > 1, "plantNotGrowing"
    yield limit > 0, "limitNotPositive"
    yield (a - 1) * start > limit, "startInside"


KINDS = {
    "reach": (reach, "A B inverse"),
    "untouched": (untouched, "A B vector factor"),
    "cancelled": (cancelled, "A B C reduction smallA smallB smallC form rate mode factor"),
    "energy": (energy, "A B steps start target multiplier energy"),
    "stein": (stein, "A form loss rate"),
    "schur": (schur, "A stable"),
    "hurwitz": (hurwitz, "A stable"),
    "cayley": (cayley, "A form loss length step"),
    "euler": (euler, "decay turn length regime"),
    "switching": (switching, "first second firstForm secondForm vector factor"),
    "common": (common, "form modes rate"),
    "dwell": (dwell, "size modes forms rate jump stay"),
    "tradeoff": (tradeoff, "loop sensitivity complement first second"),
    "waterbed": (waterbed, "samples band level peakAt peakSquare forced"),
    "undershoot": (undershoot, "A input output direct form zero zeroState steady time"),
    "firstMove": (first_move, "gain zeros wrongWay"),
    "delay": (delay, "plant gain delay stable"),
    "smallGain": (small_gain, "first second firstStorage secondStorage firstGain secondGain"),
    "passive": (passive, "first second firstStorage secondStorage loss"),
    "observer": (observer, "A B C K L controllerForm observerForm"),
    "saturation": (saturation, "A B C K L controllerForm observerForm limit cycle"),
    "runaway": (runaway, "plant limit start"),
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
        sys.exit("usage: python3 -I -B check_control_waterbed.py certificates.json")
    sys.exit(check_file(sys.argv[1]))
