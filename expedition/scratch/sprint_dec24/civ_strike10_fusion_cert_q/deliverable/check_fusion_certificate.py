"""Independent verifier for FusionCert-Q certificates.

Shares no code with the generator. Every inequality is decided with integers
and rationals. METHODS.md states and proves the rules applied here.

Exit codes: 0 ACCEPT, 1 MATH_REJECT, 2 SCHEMA_REJECT, 3 BINDING_MISMATCH,
4 EXEC_ERROR, 5 ACCEPT_UNBOUND (mathematics holds, digest pins not consulted).
"""
import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
BRACKETS = ("bracket_adverse", "bracket_favorable", "bracket_nominal")
KINDS = ("baseline_basin",) + BRACKETS + ("linear_blindness", "recovery_upgrade")
# Digests of the reviewed statements. These are the trust anchor.
PINS = {
    "baseline_basin": "0654d7c621793e7063cdc39304a777c7eed1744576b6bfff2f2f58250cc6e61e",
    "bracket_adverse": "cb66de83571c71d62266d3df231f3f92f38826d503ceabbf2a25bf3eb9ccb43e",
    "bracket_favorable": "5817c0ec1a91b9e9070d063bbf6066794de792f44fcb9645a797be0ce476c1fc",
    "bracket_nominal": "6ede055600c931fd6c37d32b2c3373500788f8eeb58a861d5e347085f72a9a02",
    "linear_blindness": "09210f77e9ad7921c05d04320ea7fb6c0f4517e03fe91ad960d4738946ef5755",
    "recovery_upgrade": "43f9c5aec903ee74950b6878889945088e3ad36d4509ac5995d6af80fc51eabd",
}
EXIT = {"ACCEPT": 0, "MATH_REJECT": 1, "SCHEMA_REJECT": 2, "BINDING_MISMATCH": 3,
        "EXEC_ERROR": 4, "ACCEPT_UNBOUND": 5}

MAX_BYTES = 2**20
MAX_LIST = 400
MAX_STEPS = 400
RATIONAL = re.compile(r"(-?)(0|[1-9][0-9]{0,59})(?:/([1-9][0-9]{0,59}))?")
STEP = re.compile(r"([LPNM])([4-9]|1[0-9]|20)")


class SchemaReject(ValueError):
    pass


class BindingMismatch(ValueError):
    pass


class MathReject(ValueError):
    pass


def need(condition, why):
    if not condition:
        raise MathReject(why)


# ------------------------------------------------------------------ parsing
def _no_numbers(token):
    raise SchemaReject("bare JSON number or constant")


def _no_duplicates(items):
    out = {}
    for key, value in items:
        if key in out:
            raise SchemaReject("duplicate JSON key")
        out[key] = value
    return out


def _only_strings(root):
    stack = [root]
    while stack:
        node = stack.pop()
        if type(node) is dict:
            stack.extend(node.values())
        elif type(node) is list:
            stack.extend(node)
        elif type(node) is not str:
            raise SchemaReject("every leaf must be a string")


def rational(token):
    """Parse one canonical rational. Never hands raw text to Fraction."""
    match = RATIONAL.fullmatch(token) if type(token) is str else None
    if match is None:
        raise SchemaReject("malformed rational")
    sign, top, bottom = match.groups()
    value = Fraction(int(top), int(bottom) if bottom else 1)
    value = -value if sign else value
    if str(value) != token:
        raise SchemaReject("rational is not in canonical form")
    return value


def record(node, *names):
    if type(node) is not dict or set(node) != set(names):
        raise SchemaReject("wrong members, expected " + ",".join(sorted(names)))
    return [node[name] for name in names]


def numbers(node, *names):
    return [rational(v) for v in record(node, *names)]


def listing(node, size=None):
    if type(node) is not list or len(node) > MAX_LIST or (size is not None and len(node) != size):
        raise SchemaReject("wrong list length")
    return node


def vector(node, size=3):
    return [rational(v) for v in listing(node, size)]


def symmetric(node):
    m = [vector(row) for row in listing(node, 3)]
    if any(m[i][j] != m[j][i] for i in range(3) for j in range(i)):
        raise SchemaReject("matrix is not symmetric")
    return m


def interval(node):
    lo, hi = vector(node, 2)
    if lo >= hi:
        raise SchemaReject("interval must have positive width")
    return lo, hi


def schedule(node):
    if type(node) is not str or len(node) > 4 * MAX_STEPS:
        raise SchemaReject("step schedule must be a short string")
    out = []
    for word in node.split(" "):
        match = STEP.fullmatch(word)
        if match is None:
            raise SchemaReject("malformed step")
        out.append((match[1], int(match[2])))
    if sum(mode == "M" for mode, _ in out) > 48:
        raise SchemaReject("too many mixed steps")
    if len(out) > MAX_STEPS:
        raise SchemaReject("too many steps")
    return out


def decode(raw):
    if type(raw) is not bytes:
        raise SchemaReject("expected a byte string")
    if len(raw) > MAX_BYTES:
        raise SchemaReject("file too large")
    # No permitted string holds structural punctuation, so counting it even
    # inside malformed strings bounds allocation before json.loads runs.
    if sum(raw.count(c) for c in b"[]{},") > 20000:
        raise SchemaReject("too many JSON elements")
    depth, quoted = 0, False
    for m in re.finditer(rb'\\.|[]["{}]', raw, re.DOTALL):
        if m[0] == b'"':
            quoted = not quoted
            continue
        if quoted or len(m[0]) == 2:
            continue
        depth += 1 if m[0] in (b"[", b"{") else -1
        if not 0 <= depth <= 12:
            raise SchemaReject("invalid JSON depth")
    try:
        doc = json.loads(raw.decode("ascii"), object_pairs_hook=_no_duplicates,
                         parse_float=_no_numbers, parse_int=_no_numbers,
                         parse_constant=_no_numbers)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc:
        raise SchemaReject("not plain ASCII JSON") from exc
    _only_strings(doc)
    statement, tag, proof = record(doc, "statement", "statement_sha256", "proof")
    if type(tag) is not str or not re.fullmatch("[0-9a-f]{64}", tag):
        raise SchemaReject("malformed digest")
    if type(statement) is not dict or statement.get("kind") not in KINDS:
        raise SchemaReject("unknown statement kind")
    return statement["kind"], statement, tag, proof


def digest_of(statement):
    body = json.dumps(statement, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(body.encode("ascii")).hexdigest()


# ------------------------------------------------------- 3 by 3 linear algebra
def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def apply(m, v):
    return [dot(row, v) for row in m]


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def adjugate(m):
    """Adjugate of a symmetric matrix, so inverse = adjugate / det3."""
    def cofactor(i, j):
        r = [k for k in range(3) if k != i]
        c = [k for k in range(3) if k != j]
        minor = m[r[0]][c[0]] * m[r[1]][c[1]] - m[r[0]][c[1]] * m[r[1]][c[0]]
        return minor if (i + j) % 2 == 0 else -minor
    return [[cofactor(j, i) for j in range(3)] for i in range(3)]


def positive_definite(m):
    """Sylvester: all three leading minors of a symmetric matrix positive."""
    return m[0][0] > 0 and m[0][0] * m[1][1] - m[0][1]**2 > 0 and det3(m) > 0


def form(m, v):
    return dot(v, apply(m, v))


def reach_squared(shape, row):
    """max of (row x)^2 over the ellipsoid x' shape x <= 1."""
    return form(adjugate(shape), row) / det3(shape)


# ----------------------------------------------------------------- the plant
# State: displacement z, shielded coil field w and coil current x, each in
# metres of equivalent displacement. Voltage u is in metres per second.
#   z' = growth (z + w) + d,   w' = (x - w) / wall,   x' = -x / coil + u
def open_loop(growth, wall, coil):
    growth, wall, coil = map(Fraction, (growth, wall, coil))
    return [[growth, growth, Fraction(0)],
            [Fraction(0), -1 / wall, 1 / wall],
            [Fraction(0), Fraction(0), -1 / coil]]


def unstable_row(growth, wall, coil):
    """Left eigenvector for the eigenvalue growth, scaled to start with 1."""
    growth, wall, coil = map(Fraction, (growth, wall, coil))
    a = growth * wall / (1 + growth * wall)
    b = a / (wall * (growth + 1 / coil))
    row = [Fraction(1), a, b]
    m = open_loop(growth, wall, coil)
    need([sum(row[i] * m[i][j] for i in range(3)) for j in range(3)]
         == [growth * r for r in row], "unstable direction is wrong")
    return row


def voltage_ceiling(growth, wall, coil, limit, push):
    """No control with |u| <= limit recovers z0 above this under d = push."""
    return (unstable_row(growth, wall, coil)[2] * limit - push) / growth


def dissipates(shape, gain, plant, decay, drift, push):
    """V' <= -decay V + drift for u = -gain x and every |d| <= push."""
    m = open_loop(*plant)
    m[2] = [a - g for a, g in zip(m[2], gain)]
    pm = [[sum(shape[i][k] * m[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    p = shape[0]
    return positive_definite(
        [[-(pm[i][j] + pm[j][i] + decay * shape[i][j] + push**2 / drift * p[i] * p[j])
          for j in range(3)] for i in range(3)])


def check_invariant(shape, gain, helper, plants, decay, drift, push, limit, wall_gap):
    """{V <= 1} is invariant for u = -sat(gain x) at every plant in the hull."""
    need(positive_definite(shape), "ellipsoid shape is not positive definite")
    need(0 < drift < decay, "ellipsoid is not attracting")
    need(reach_squared(shape, helper) <= limit**2, "helper gain exceeds the voltage limit")
    need(reach_squared(shape, [1, 0, 0]) < wall_gap**2, "ellipsoid touches the wall")
    for plant in plants:
        for row in (gain, helper):
            need(dissipates(shape, row, plant, decay, drift, push),
                 "Lyapunov inequality fails")


# --------------------------------------------- validated tube for one plant
BITS = 100
ONE = 1 << BITS
ORDER = 30
ROWS = 14
WEIGHT = (Fraction(1), Fraction(2), Fraction(6), Fraction(4), Fraction(4))


def up(value):
    """Least grid integer not below value * ONE."""
    value = Fraction(value)
    return -(-value.numerator * ONE // value.denominator)


def nearest(value):
    value = Fraction(value)
    return (2 * value.numerator * ONE + value.denominator) // (2 * value.denominator)


def tail(y, order):
    """Upper bound on the sum of y^k/k! over k > order, for 0 <= y < order + 2."""
    y = Fraction(y)
    need(0 <= y < order + 2, "step too long for the series bound")
    term = Fraction(1)
    for k in range(1, order + 2):
        term = term * y / k
    return term * (order + 2) / (order + 2 - y)


class Propagator:
    """exp(M h) for y = (z, w, x, u, 1) with u and 1 held constant."""

    def __init__(self, matrix, watch, exponent):
        h = Fraction(1, 2**exponent)
        n = range(5)
        norm = max(sum(abs(matrix[i][j]) * WEIGHT[j] for j in n) / WEIGHT[i] for i in n)
        step = [[matrix[i][j] * h for j in n] for i in n]
        term = [[Fraction(int(i == j)) for j in n] for i in n]
        total = [row[:] for row in term]
        for k in range(1, ORDER + 1):
            term = [[sum((term[i][m] * step[m][j] for m in n if step[m][j]), Fraction(0)) / k
                     for j in n] for i in n]
            total = [[a + b for a, b in zip(r, s)] for r, s in zip(total, term)]
        rest = tail(norm * h, ORDER)
        self.phi = [[nearest(v) for v in row] for row in total[:3]]
        # Entry error: grid rounding plus the weighted series tail.
        self.err = max(up(rest * WEIGHT[i] / WEIGHT[j]) for i in n for j in n) + 1
        self.size = [[abs(v) + self.err for v in row[:3]] for row in self.phi]
        self.rows = []
        for f in watch:
            row, rows = list(f), []
            for k in range(1, ROWS + 1):
                row = [sum((row[m] * step[m][j] for m in n if step[m][j]), Fraction(0)) / k
                       for j in n]
                rows.append([nearest(v) for v in row])
            slack = tail(norm * h, ROWS) * sum(abs(f[i]) * WEIGHT[i] for i in n)
            self.rows.append((rows, up(slack)))


class Set3:
    """Center c, generators g and box radii r, all integers over ONE."""

    def __init__(self, c, g, r):
        self.c, self.g, self.r = c, g, r

    def radius(self, i):
        return sum(abs(g[i]) for g in self.g) + self.r[i]

    def bounds(self, row):
        """Exact range of a rational row over the set."""
        a, b, c = row
        den = a.denominator * b.denominator * c.denominator
        a, b, c = (v.numerator * (den // v.denominator) for v in row)
        mid = a*self.c[0] + b*self.c[1] + c*self.c[2]
        rad = (sum(abs(a*z + b*w + c*x) for z, w, x in self.g)
               + abs(a)*self.r[0] + abs(b)*self.r[1] + abs(c)*self.r[2])
        return Fraction(mid - rad, den * ONE), Fraction(mid + rad, den * ONE)


class Tube:
    """Encloses u = -sat(gain x), or u = -gain x when unlimited is set."""

    def __init__(self, growth, wall, coil, push, gain, limit, unlimited=False):
        self.m = open_loop(growth, wall, coil)
        self.push, self.gain, self.limit = push, gain, limit
        self.unlimited = unlimited
        zero = Fraction(0)
        drive = [push, zero, zero]
        free = [self.m[i] + [Fraction(int(i == 2)), drive[i]] for i in range(3)]
        held = [row[:] for row in free]
        held[2] = [a - g for a, g in zip(self.m[2], gain)] + [zero, zero]
        blank = [[zero] * 5, [zero] * 5]
        self.fields = {"free": free + blank, "held": held + blank}
        self.watch = ([Fraction(1), zero, zero, zero, zero], list(gain) + [zero, zero])
        self.turn = [sum(gain[i] * self.m[i][j] for i in range(3)) for j in range(3)]
        self.cache = {}

    def propagator(self, name, exponent):
        key = (name, exponent)
        if key not in self.cache:
            self.cache[key] = Propagator(self.fields[name], self.watch, exponent)
        return self.cache[key]

    @staticmethod
    def start(lo, hi):
        lo, hi = Fraction(lo), Fraction(hi)
        need(lo <= hi, "initial interval reversed")
        center = nearest((lo + hi) / 2)
        spread = [[up((hi - lo) / 2), 0, 0]] if hi > lo else []
        return Set3([center, 0, 0], spread, [1, 0, 0])

    def sweep(self, prop, which, y, s):
        """Range of one watched row over the closed step."""
        rows, slack = prop.rows[which]
        low, high = s.bounds(self.watch[which][:3])
        first, rest = None, 0
        magnitude = [abs(s.c[i]) + s.radius(i) for i in range(3)] + [abs(y[3]), abs(y[4])]
        fuzz = sum(magnitude) * len(rows)          # one grid unit per row entry
        for row in rows:
            a, b, c, d, e = row
            mid = a*y[0] + b*y[1] + c*y[2] + d*y[3] + e*y[4]
            rad = (sum(abs(a*z + b*w + c*x) for z, w, x in s.g)
                   + abs(a)*s.r[0] + abs(b)*s.r[1] + abs(c)*s.r[2])
            if first is None:
                first = (mid - rad, mid + rad)
            else:
                rest += abs(mid) + rad
        # All weights are >= 1. Round the dual tail bound upwards on the
        # same grid and bound the weighted input norm by the plain maximum.
        rest += fuzz + slack * max(magnitude)
        down = Fraction(first[0] - rest, ONE * ONE)
        rise = Fraction(first[1] + rest, ONE * ONE)
        return low + min(0, down), high + max(0, rise)

    def move(self, prop, y, s):
        def image(v):
            z, w, x, u, one = v
            return [(a*z + b*w + c*x + d*u + e*one) >> BITS for a, b, c, d, e in prop.phi]
        spill = prop.err * (sum(abs(v) for v in y)
                            + sum(abs(v) for g in s.g for v in g))
        extra = -(-spill // ONE) + 1 + len(s.g)
        r = [-(-sum(a * b for a, b in zip(row, s.r)) // ONE) + extra for row in prop.size]
        return Set3(image(y), [image(g + [0, 0]) for g in s.g], r)

    def step(self, s, mode, exponent):
        """Return the endpoint set and a bound on |z| over the closed step."""
        if mode == "M":
            return self.mixed(s, exponent)
        prop = self.propagator("held" if mode == "L" else "free", exponent)
        u = {"L": 0, "P": -up(self.limit), "N": up(self.limit)}[mode]
        need(Fraction(abs(u), ONE) in (0, self.limit), "voltage limit is off the grid")
        y = s.c + [u, ONE]
        if not (mode == "L" and self.unlimited):
            low, high = self.sweep(prop, 1, y, s)
            need({"L": -self.limit <= low and high <= self.limit,
                  "P": low >= self.limit, "N": high <= -self.limit}[mode],
                 "stated saturation mode is wrong")
        low, high = self.sweep(prop, 0, y, s)
        return self.move(prop, y, s), max(-low, high)

    def mixed(self, s, exponent):
        """The amplifier may enter or leave saturation inside this step."""
        need(not self.unlimited, "mixed step without a voltage limit")
        h, um, n = Fraction(1, 2**exponent), self.limit, range(3)
        size = [Fraction(abs(s.c[i]) + s.radius(i), ONE) for i in n]
        force = [abs(self.push), Fraction(0), um]
        speed = [dot(map(abs, self.m[i]), size) + force[i] for i in n]
        travel = [2 * h * v for v in speed]
        need(all(h * (dot(map(abs, self.m[i]), [a + b for a, b in zip(size, travel)]) + force[i])
                 <= travel[i] for i in n), "containment box fails")
        low, high = s.bounds(self.gain)
        turn = self.turn
        a, b = s.bounds(turn)
        spare = dot(map(abs, turn), travel)
        a, b = a - spare + self.gain[0] * self.push, b + spare + self.gain[0] * self.push
        need(self.gain[2] > 0, "coil gain must be positive")
        ulo, uhi = -um, um
        for _ in range(3):
            glo = low + h * min(0, a + self.gain[2] * ulo)
            ghi = high + h * max(0, b + self.gain[2] * uhi)
            ulo, uhi = (max(ulo, -max(-um, min(um, ghi))), min(uhi, -max(-um, min(um, glo))))
        need(ulo <= uhi, "empty mixed voltage enclosure")
        prop = self.propagator("free", exponent)
        lo, hi = -up(-ulo), up(uhi)
        mid = (lo + hi) >> 1
        half = max(hi - mid, mid - lo)
        out = self.move(prop, s.c + [mid, ONE], s)
        # The deviation enters as half * integral of exp(M(h-t)) B q(t), |q| <= 1.
        gap = [abs(prop.phi[i][3] - (up(h) if i == 2 else 0)) + prop.err + 1 for i in n]
        out.g.append([0, 0, -(-half >> exponent)])
        out.r = [r + -(-half * v // ONE) + 1 for r, v in zip(out.r, gap)]
        return out, size[0] + travel[0]


def corners_inside(s, shape):
    ends = [(Fraction(s.c[i] - s.radius(i), ONE), Fraction(s.c[i] + s.radius(i), ONE))
            for i in range(3)]
    return all(form(shape, v) <= 1 for v in product(*ends))


# ------------------------------------------------------------- certificates
def read_common(plant, limit, gap):
    growth, wall, coil = plant
    need(min(growth, wall, coil, limit, gap) > 0, "plant data out of range")


def linear_blindness(statement, proof):
    kind, version, plant, limit, gap, gain, cost, start, claims, replay = record(
        statement, "kind", "version", "plant", "voltage_limit_m_per_s", "wall_clearance_m",
        "gain", "cost", "initial_displacement_m", "claims", "replay")
    *plant, d = numbers(plant, "growth_per_s", "wall_time_s", "coil_time_s", "disturbance_m_per_s")
    need(d == 0, "linear comparison requires zero disturbance")
    limit, gap, start = rational(limit), rational(gap), rational(start)
    read_common(plant, limit, gap)
    gain = vector(gain)
    weight, price = record(cost, "state_weight", "input_weight")
    weight, price = symmetric(weight), rational(price)
    peak, rate, after, by = numbers(claims, "linear_peak_m", "linear_energy_decay_per_s",
                                    "wall_contact_after_s", "wall_contact_by_s")
    riccati, linear, level, saturated = record(
        proof, "riccati", "linear_steps", "tail_level", "saturated_steps")
    s, level = symmetric(riccati), rational(level)
    linear, saturated = schedule(linear), schedule(saturated)

    nl, ns, tl, ts = numbers(replay, "linear_steps", "saturated_steps", "linear_end_s", "saturated_end_s")
    need(len(linear) == nl and len(saturated) == ns, "witness step count changed")
    need(all(sum(Fraction(1, 2**e) for _, e in path) == end
             for path, end in ((linear, tl), (saturated, ts))), "witness horizon changed")

    # The gain is the exact LQR optimum for the stated quadratic cost.
    m = open_loop(*plant)
    need(price > 0 and positive_definite(weight) and positive_definite(s),
         "LQR data are not positive definite")
    need([price * g for g in gain] == s[2], "gain is not the Riccati gain")
    sm = [[sum(s[i][k] * m[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    need(all(sm[i][j] + sm[j][i] - s[2][i] * s[2][j] / price + weight[i][j] == 0
             for i in range(3) for j in range(3)), "Riccati equation fails")
    # Along u = -gain x, V = x's x obeys V' = -x'(weight + price gain gain')x.
    need(rate > 0 and positive_definite(
        [[weight[i][j] + price * gain[i] * gain[j] - rate * s[i][j] for j in range(3)]
         for i in range(3)]), "linear decay rate fails")

    need(gain[0] * start > limit, "initial demand does not saturate")
    need(0 < start < gap, "start is not inside the wall")
    need(0 < peak < gap / 2, "linear peak is not below half the clearance")
    tube = Tube(*plant, Fraction(0), gain, limit, unlimited=True)
    state = tube.start(start, start)
    for mode, exponent in linear:
        need(mode == "L", "linear tube must use linear steps")
        state, top = tube.step(state, mode, exponent)
        need(top <= peak, "linear peak bound fails")
    need(level > 0 and corners_inside(state, [[v / level for v in row] for row in s]),
         "linear tail level fails")
    need(level * reach_squared(s, [1, 0, 0]) <= peak**2, "linear tail peak fails")

    tube = Tube(*plant, Fraction(0), gain, limit)
    state, clock = tube.start(start, start), Fraction(0)
    row = unstable_row(*plant)
    ceiling = voltage_ceiling(*plant, limit, d)
    for index, (mode, exponent) in enumerate(saturated):
        if index == len(saturated) - 1:
            need(clock >= after, "wall contact is earlier than stated")
            need(state.bounds(row)[0] > ceiling, "no positive escape before contact")
            # Zero initial currents imply |w| <= coil_time * limit. While
            # z >= 0 the most negative possible derivative is bounded below.
            need(state.bounds([1, 0, 0])[0] > plant[0] * plant[2] * limit / 2**exponent,
                 "last step could reach the opposite wall")
        state, top = tube.step(state, mode, exponent)
        clock += Fraction(1, 2**exponent)
        if index < len(saturated) - 1:
            need(top < gap, "tube meets the wall before its last step")
    low, _ = state.bounds([1, 0, 0])
    need(low >= gap, "saturated trajectory does not reach the positive wall")
    need(0 < after < by and clock <= by, "wall contact time fails")
    return {"initial_displacement_m": start, "linear_peak_m": peak,
            "wall_contact_after_s": after, "wall_contact_by_s": by,
            "linear_energy_decay_per_s": rate}


def read_box(node):
    growth, wall, coil, push = record(
        node, "growth_per_s", "wall_time_s", "coil_time_s", "disturbance_m_per_s")
    growth, wall, coil, push = interval(growth), interval(wall), rational(coil), rational(push)
    need(growth[0] > 0 and wall[0] > 0 and coil > 0 and push > 0, "uncertainty box out of range")
    return growth, wall, coil, push


def read_ellipsoid(node):
    helper, decay, drift = record(node, "helper_gain", "decay_per_s", "drift_per_s")
    return vector(helper), rational(decay), rational(drift)


def baseline_basin(statement, proof):
    kind, version, box, limit, gap, gain, shape, claims = record(
        statement, "kind", "version", "uncertainty", "voltage_limit_m_per_s",
        "wall_clearance_m", "gain", "basin_shape", "claims")
    growth, wall, coil, push = read_box(box)
    limit, gap, gain, shape = rational(limit), rational(gap), vector(gain), symmetric(shape)
    read_common((growth[0], wall[0], coil), limit, gap)
    radius, peak, residual = numbers(claims, "displacement_radius_m", "peak_displacement_m",
                                     "residual_level")
    helper, decay, drift = read_ellipsoid(proof)
    check_invariant(shape, gain, helper, [(g, t, coil) for g in growth for t in wall],
                    decay, drift, push, limit, gap)
    need(radius > 0 and shape[0][0] * radius**2 <= 1, "displacement radius is outside the basin")
    need(reach_squared(shape, [1, 0, 0]) <= peak**2 and 0 < peak < gap, "peak bound fails")
    need(drift / decay == residual, "residual level is misstated")
    return {"displacement_radius_m": radius, "peak_displacement_m": peak,
            "residual_level": residual}


def bracket(statement, proof):
    kind, version, plant, limit, gap, gain, claims, replay = record(
        statement, "kind", "version", "plant", "voltage_limit_m_per_s", "wall_clearance_m",
        "gain", "claims", "replay")
    *plant, push = numbers(plant, "growth_per_s", "wall_time_s", "coil_time_s",
                           "disturbance_m_per_s")
    limit, gap, gain = rational(limit), rational(gap), vector(gain)
    read_common(plant, limit, gap)
    safe, escape, through, width, ceiling = numbers(
        claims, "safe_m", "escape_m", "escape_through_m", "relative_width",
        "voltage_ceiling_m")
    shape, ellipsoid, below, above = record(proof, "basin_shape", "basin", "safe_cover",
                                            "escape_cover")
    shape = symmetric(shape)
    helper, decay, drift = read_ellipsoid(ellipsoid)
    need(0 < safe < escape and width == (escape - safe) / escape, "bracket width is misstated")
    need(width <= Fraction(1, 100), "bracket is wider than one percent")
    need(ceiling == voltage_ceiling(*plant, limit, push), "voltage ceiling is misstated")
    need(escape <= through < ceiling < gap, "ceiling is not inside the wall")
    check_invariant(shape, gain, helper, [plant], decay, drift, push, limit, gap)
    row = unstable_row(*plant)
    floor = -voltage_ceiling(*plant, limit, -push)      # mirror image under z -> -z
    pieces = []
    for cover in (below, above):
        rows = []
        for item in listing(cover):
            lo, hi, steps = record(item, "from_m", "to_m", "steps")
            rows.append((rational(lo), rational(hi), schedule(steps)))
        need(rows and all(a[1] == b[0] for a, b in zip(rows, rows[1:]))
             and all(lo <= hi for lo, hi, _ in rows), "cover has a gap")
        pieces.append(rows)
    ns, ne, ends = record(replay, "safe_steps", "escape_steps", "tile_end_s")
    need([sum(len(steps) for _, _, steps in rows) for rows in pieces] == [rational(ns), rational(ne)],
         "bracket step count changed")
    below, above = pieces
    need([sum(Fraction(1, 2**e) for _, e in steps) for _, _, steps in below + above]
         == vector(ends, len(below) + len(above)), "tile horizon changed")
    need(0 <= below[0][0] and shape[0][0] * below[0][0]**2 <= 1 and below[-1][1] == safe,
         "safe cover does not span the claim")
    need(above[0][0] == escape and above[-1][1] == through, "escape cover does not span the claim")
    tube = Tube(*plant, push, gain, limit)
    for lo, hi, steps in above:
        state = tube.start(lo, hi)
        for mode, exponent in steps:
            state, _ = tube.step(state, mode, exponent)
        low, high = state.bounds(row)
        need(low > ceiling or high < floor, "escape tube does not pass a voltage ceiling")
    for lo, hi, steps in below:
        state = tube.start(lo, hi)
        for mode, exponent in steps:
            state, top = tube.step(state, mode, exponent)
            need(top < gap, "safe trajectory may touch the wall")
        need(corners_inside(state, shape), "safe tube does not end in the basin")
    return {"safe_m": safe, "escape_m": escape, "relative_width": width,
            "voltage_ceiling_m": ceiling}


def decay_factor(ratio):
    """Upper bound on exp(-ratio), ratio >= 0: reciprocal of a partial sum."""
    need(ratio >= 0, "negative decay horizon")
    term = total = Fraction(1)
    for k in range(1, 26):
        term = term * ratio / k
        total += term
    return 1 / total


def edge(strip, b):
    start, height, slope = strip
    return height + slope * (b - start)


def recovery_upgrade(statement, proof):
    kind, version, box, limit, gap, base, law, shape, wide, escapes, claims, replay = record(
        statement, "kind", "version", "uncertainty", "voltage_limit_m_per_s",
        "wall_clearance_m", "baseline_gain", "recovery_gain", "handover_shape",
        "capture_shape", "baseline_escape_m", "claims", "replay")
    growth, wall, coil, push = read_box(box)
    limit, gap = rational(limit), rational(gap)
    read_common((growth[0], wall[0], coil), limit, gap)
    base, law, inner = vector(base), vector(law), symmetric(shape)
    escapes = numbers(escapes, "adverse", "favorable", "nominal")
    safe, peak, by, ceiling, share, *gains = numbers(
        claims, "safe_m", "peak_displacement_m", "handover_by_s", "voltage_ceiling_m",
        "ceiling_fraction", "gain_over_adverse", "gain_over_favorable", "gain_over_nominal")
    first, second, nodes, level = record(proof, "inner", "outer", "entry", "settle_level")
    outer, level = symmetric(wide), rational(level)
    exponent, faces = record(nodes, "step_exponent", "faces")
    exponent = rational(exponent)
    need(exponent.denominator == 1 and 4 <= exponent <= 12, "entry step out of range")
    faces = [vector(row) for row in listing(faces)]

    count, duration = numbers(replay, "entry_steps", "entry_end_s")
    need(len(faces) == count and Fraction(len(faces), 2**int(exponent)) == duration,
         "entry horizon changed")
    need(0 < safe and min(escapes) > 0 and [safe / e - 1 for e in escapes] == gains,
         "gain over the baseline is misstated")
    need(gains[2] >= Fraction(2, 5) and gains[0] >= Fraction(2, 5) and gains[1] > 0,
         "gain over the baseline is too small")
    need(ceiling == voltage_ceiling(growth[1], wall[1], coil, limit, push)
         and 0 < safe < ceiling and share == safe / ceiling, "voltage ceiling is misstated")

    plants = [(g, t, coil) for g in growth for t in wall]
    helper, decay, drift = read_ellipsoid(first)
    check_invariant(inner, base, helper, plants, decay, drift, push, limit, gap)
    helper, decay, drift = read_ellipsoid(second)
    check_invariant(outer, law, helper, plants, decay, drift, push, limit, gap)
    need(max(reach_squared(e, [1, 0, 0]) for e in (inner, outer)) <= peak**2 and 0 < peak < gap,
         "peak bound fails")
    # V_outer <= level implies V_inner <= 1, and level is above the drift floor.
    need(drift / decay < level < 1 and positive_definite(
        [[outer[i][j] - level * inner[i][j] for j in range(3)] for i in range(3)]),
        "outer funnel does not reach the handover set")

    # Full voltage outside the outer ellipsoid. One comparison solution covers
    # every start in [0, safe] and every admissible plant and disturbance.
    exponent = int(exponent)
    slow = Tube(growth[1], wall[1], coil, push, law, limit)
    fast = Tube(growth[1], wall[0], coil, push, law, limit)
    held = nearest(-limit)
    need(Fraction(held, ONE) == -limit, "voltage limit is off the grid")
    worst, quick = slow.start(safe, safe), fast.start(safe, safe)
    clock, previous = Fraction(0), None
    need(faces, "entry strip is missing")
    for depth, near, far in faces:
        after = slow.move(slow.propagator("free", exponent), worst.c + [held, ONE], worst)
        quick = fast.move(fast.propagator("free", exponent), quick.c + [held, ONE], quick)
        w = (quick.bounds([0, 1, 0])[0], worst.bounds([0, 1, 0])[1])
        x = (after.bounds([0, 0, 1])[0], worst.bounds([0, 0, 1])[1])
        need(w[0] < w[1] and x[0] < x[1], "comparison ranges are inverted")
        need(worst.bounds([1, 0, 0])[0] + after.bounds([0, 1, 0])[0] > 0,
             "comparison field changes sign")
        # The strip lies between the affine edge z = edge(w) and edge(w) - depth.
        need(depth > 0 and near > 0 and far > 0,
             "full voltage could change sign outside the ellipsoid")
        need(all(form(outer, (z - cut, b, c)) <= 1 for z, b in ((near, w[0]), (far, w[1]))
                 for cut in (0, depth) for c in x), "entry strip leaves the outer ellipsoid")
        strip = (w[0], near, (far - near) / (w[1] - w[0]))
        if previous is None:
            need(max(near, far) <= depth, "entry strip misses the origin")
        else:
            need(previous[0] <= w[1], "wall field ranges do not overlap")
            need(all(edge(strip, b) - depth <= edge(previous, b) for b in (previous[0], w[1])),
                 "entry strip has a gap")
        lowest = min(near, far)
        worst, previous = after, strip
        top = worst.bounds([1, 0, 0])[1]
        need(top <= peak, "upper comparison solution fails the peak bound")
        clock += Fraction(1, 2**exponent)
    need(top <= lowest, "worst trajectory has not entered the outer ellipsoid")
    # Remaining time for V_outer to fall from 1 to level.
    wait = by - clock
    need(0 < wait * decay <= 20, "handover time out of range")
    left = decay_factor(wait * decay)
    need(drift / decay + left * (1 - drift / decay) <= level, "handover time fails")
    # Escape comparisons require the bracket proofs. Only publish them
    # in the joint report once cross_check has checked those dependencies.
    return {"safe_m": safe, "peak_displacement_m": peak, "handover_by_s": by,
            "voltage_ceiling_m": ceiling, "ceiling_fraction": share}


# ------------------------------------------------------ literal study contract
BASE = ["257213/1000", "4627/40", "19769/500"]
BASIN = [["583531/100", "263173/100", "76643/100"],
         ["263173/100", "34537/25", "3373/10"],
         ["76643/100", "3373/10", "8889/50"]]
BOX = {"growth_per_s": ["36/5", "44/5"], "wall_time_s": ["3/25", "9/50"],
       "coil_time_s": "1", "disturbance_m_per_s": "3/400"}
NOMINAL = {"growth_per_s": "8", "wall_time_s": "3/20", "coil_time_s": "1",
           "disturbance_m_per_s": "0"}


def study(kind, policy="clipped_lqr", **fields):
    return {"kind": kind, "version": "2", "voltage_limit_m_per_s": "3/2",
            "wall_clearance_m": "3/10",
            "scope": {"model": "continuous_shielded_pf", "policy": policy,
                      "axis_w_m": "0", "axis_x_m": "0"}, **fields}


# Durations of safe tiles in axis order, followed by the escape tile.
HORIZONS = {
    "adverse": (
        "3/64 9/128 75/512 5/32 95/512 183/1024 53/256 903/4096 67/256 583/2048 631/2048 "
        "1343/4096 47/128 1675/4096 3431/8192 915/2048 3701/8192 1985/4096 3923/8192 4407/8192 "
        "4577/8192 2385/4096 5317/8192 21855/32768 11673/16384 23229/32768 46605/65536 "
        "23761/32768 12021/16384 3061/4096 25591/32768 52041/65536 27411/32768 56505/65536 "
        "59107/65536 1102685/1048576").split(),
    "favorable": (
        "1/64 3/64 19/256 57/512 1/8 67/512 73/512 91/512 181/1024 33/128 203/1024 17/64 17/64 "
        "161/512 325/1024 177/512 181/512 749/2048 799/2048 419/1024 1701/4096 885/2048 1769/4096 "
        "929/2048 1827/4096 15/32 1901/4096 1933/4096 1923/4096 1001/2048 2003/4096 1043/2048 "
        "2369/4096 17/32 2463/4096 2389/4096 2587/4096 2469/4096 327/512 2617/4096 2715/4096 "
        "5401/8192 2775/4096 703/1024 5707/8192 2901/4096 5931/8192 6073/8192 12237/16384 "
        "775/1024 12411/16384 6295/8192 1573/2048 12715/16384 13119/16384 13081/16384 13181/16384 "
        "13159/16384 6765/8192 3373/4096 13879/16384 27129/32768 14427/16384 27785/32768 "
        "14991/16384 7849/8192 31159/32768 16047/16384 3981/4096 16371/16384 4127/4096 8323/8192 "
        "33399/32768 8425/8192 34467/32768 69489/65536 35191/32768 553/512 17853/16384 "
        "35761/32768 36093/32768 18021/16384 72663/65536 74443/65536 73913/65536 75473/65536 "
        "74347/65536 37863/32768 9453/8192 75943/65536 40831/32768 9669/8192 82939/65536 "
        "79701/65536 10527/8192 164123/131072 21523/16384 686951/524288").split(),
    "nominal": (
        "1/64 3/64 9/128 57/512 77/512 37/256 47/256 23/128 59/256 59/256 37/128 5/16 675/2048 "
        "175/512 1585/4096 819/2048 1679/4096 889/2048 437/1024 1839/4096 1829/4096 1907/4096 "
        "3809/8192 2127/4096 4097/8192 2323/4096 4775/8192 5035/8192 2579/4096 5487/8192 "
        "2809/4096 11547/16384 11585/16384 769/1024 24179/32768 3099/4096 12161/16384 399/512 "
        "25425/32768 27173/32768 3327/4096 28299/32768 28793/32768 1883/2048 60653/65536 "
        "63295/65536 128689/131072 65595/65536 131777/131072 8271/8192 133447/131072 "
        "136131/131072 135693/131072 602455/524288").split(),
}


def case(name, growth, wall, push, safe, escape, width, ceiling, below, above):
    return study("bracket_" + name, gain=BASE,
                 plant={"growth_per_s": growth, "wall_time_s": wall,
                        "disturbance_m_per_s": push, "coil_time_s": "1"},
                 claims={"safe_m": safe, "escape_m": escape, "escape_through_m": escape,
                         "relative_width": width, "voltage_ceiling_m": ceiling},
                 replay={"safe_steps": below, "escape_steps": above, "tile_end_s": HORIZONS[name]})


# Fixed independently of the certificate directory, including in diagnostic mode.
CONTRACT = {
    "baseline_basin": study(
        "baseline_basin", gain=BASE, uncertainty=BOX, basin_shape=BASIN,
        claims={"displacement_radius_m": "327/25000", "peak_displacement_m": "389/10000",
                "residual_level": "2/5"}),
    "bracket_adverse": case("adverse", "44/5", "9/50", "3/400", "263/10000", "33/1250",
                            "1/264", "3252519/55711040", "2013", "118"),
    "bracket_favorable": case("favorable", "36/5", "3/25", "-3/400", "247/5000", "249/5000",
                              "2/249", "909553/9170880", "7863", "136"),
    "bracket_nominal": case("nominal", "8", "3/20", "0", "69/2000", "347/10000",
                            "2/347", "5/66", "3613", "127"),
    "linear_blindness": study(
        "linear_blindness", "unlimited_vs_clipped_lqr", gain=BASE, plant=NOMINAL,
        initial_displacement_m="1/25",
        cost={"input_weight": "1",
              "state_weight": [["9999983369/1000000", "53/120000", "-15109/1500000"],
                               ["53/120000", "800077/8000", "-251/60000"],
                               ["-15109/1500000", "-251/60000", "74997083/750000"]]},
        claims={"linear_peak_m": "527/10000", "linear_energy_decay_per_s": "9/2",
                "wall_contact_after_s": "927/1000", "wall_contact_by_s": "117/125"},
        replay={"linear_steps": "60", "linear_end_s": "15/32", "saturated_steps": "150",
                "saturated_end_s": "981197/1048576"}),
    "recovery_upgrade": study(
        "recovery_upgrade", "full_then_capture_then_baseline", uncertainty=BOX,
        baseline_gain=BASE, recovery_gain=["300", "156", "112"], handover_shape=BASIN,
        capture_shape=[["8578/5", "1825/2", "602"], ["1825/2", "4999/10", "1557/5"],
                       ["602", "1557/5", "2233/10"]],
        baseline_escape_m={"adverse": "33/1250", "favorable": "249/5000", "nominal": "347/10000"},
        claims={"ceiling_fraction": "4874716/5420865", "gain_over_adverse": "87/88",
                "gain_over_favorable": "9/166", "gain_over_nominal": "178/347",
                "handover_by_s": "8", "peak_displacement_m": "59/200", "safe_m": "21/400",
                "voltage_ceiling_m": "3252519/55711040"},
        replay={"entry_steps": "72", "entry_end_s": "9/32"})
}

RULES = {"linear_blindness": linear_blindness, "baseline_basin": baseline_basin,
         "bracket_adverse": bracket, "bracket_favorable": bracket,
         "bracket_nominal": bracket, "recovery_upgrade": recovery_upgrade}


def check_contract(kind, statement):
    if statement != CONTRACT[kind]:
        raise BindingMismatch("statement differs from the reviewed study")


def verify(raw, expected=None, pinned=True):
    """Return (verdict, report). Never raises on bad input."""
    report = {}
    try:
        kind, statement, tag, proof = decode(raw)
        report["kind"] = kind
        if expected is not None and kind != expected:
            raise BindingMismatch("certificate kind does not match its file name")
        digest = digest_of(statement)
        if pinned:
            report["statement_sha256"] = digest
            if tag != digest or digest != PINS.get(kind):
                raise BindingMismatch("statement digest is not the reviewed digest")
        check_contract(kind, statement)
        if tag != digest:
            raise BindingMismatch("statement checksum is wrong")
        fields = statement.copy()
        fields.pop("scope")  # exact model, policy and axis already checked
        report["claims"] = {k: str(v) for k, v in RULES[kind](fields, proof).items()}
        report["certificate_sha256"] = hashlib.sha256(raw).hexdigest()
        verdict = "ACCEPT" if pinned else "ACCEPT_UNBOUND"
    except SchemaReject as exc:
        verdict, report["reason"] = "SCHEMA_REJECT", str(exc)
    except BindingMismatch as exc:
        verdict, report["reason"] = "BINDING_MISMATCH", str(exc)
    except MathReject as exc:
        verdict, report["reason"] = "MATH_REJECT", str(exc)
    except Exception as exc:  # fail closed
        verdict, report["reason"] = "EXEC_ERROR", type(exc).__name__
    report["verdict"] = verdict
    return verdict, report


def cross_check(reports, statements):
    """The upgrade must quote exactly the escape thresholds that were proved."""
    quoted = statements["recovery_upgrade"]["baseline_escape_m"]
    for name in ("adverse", "favorable", "nominal"):
        if reports["bracket_" + name]["claims"]["escape_m"] != quoted[name]:
            raise MathReject("upgrade quotes a different " + name + " escape threshold")
    witness = rational(statements["linear_blindness"]["initial_displacement_m"])
    if not rational(quoted["nominal"]) <= witness <= rational(
            statements["recovery_upgrade"]["claims"]["safe_m"]):
        raise MathReject("witness is outside the recovered range")
    same = [s.get("gain", s.get("baseline_gain")) for s in statements.values()]
    limits = [s["voltage_limit_m_per_s"] for s in statements.values()]
    gaps = [s["wall_clearance_m"] for s in statements.values()]
    if any(v != row[0] for row in (same, limits, gaps) for v in row):
        raise MathReject("certificates use different hardware or baseline gains")
    if statements["baseline_basin"]["basin_shape"] != statements["recovery_upgrade"]["handover_shape"]:
        raise MathReject("handover set is not the certified baseline basin")
    box = statements["recovery_upgrade"]["uncertainty"]
    if statements["baseline_basin"]["uncertainty"] != box:
        raise MathReject("certificates use different uncertainty boxes")
    growth, wall, push = box["growth_per_s"], box["wall_time_s"], rational(box["disturbance_m_per_s"])
    corners = {"adverse": (growth[1], wall[1], push), "favorable": (growth[0], wall[0], -push)}
    for name in ("adverse", "favorable", "nominal"):
        plant = statements["bracket_" + name]["plant"]
        g, t, d = plant["growth_per_s"], plant["wall_time_s"], rational(plant["disturbance_m_per_s"])
        if name in corners and (g, t, d) != corners[name]:
            raise MathReject("bracket plant is not the stated corner")
        if not (rational(growth[0]) <= rational(g) <= rational(growth[1])
                and rational(wall[0]) <= rational(t) <= rational(wall[1]) and abs(d) <= push
                and plant["coil_time_s"] == box["coil_time_s"]):
            raise MathReject("bracket plant is outside the uncertainty box")
    witness_plant = statements["linear_blindness"]["plant"]
    if (statements["bracket_nominal"]["plant"] != witness_plant
            or rational(witness_plant["disturbance_m_per_s"]) != 0):
        raise MathReject("witness plant is not the nominal plant")


def main(argv=None):
    parser = argparse.ArgumentParser(allow_abbrev=False, description="Verify FusionCert-Q certificates.")
    parser.add_argument("files", nargs="*")
    parser.add_argument("--all", action="store_true",
                        help="check every published certificate and their agreement")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--unbound", action="store_true",
                        help="diagnostic: do not consult the trusted digests")
    args = parser.parse_args(argv)
    if args.all and args.files:
        parser.error("give certificate files or --all")
    args.all = not args.files
    paths = ([HERE / "certificates" / (k + ".json") for k in KINDS] if args.all
             else [Path(f) for f in args.files])
    reports, statements, worst = {}, {}, "ACCEPT"
    results = []
    for path in paths:
        try:
            with open(path, "rb") as handle:
                raw = handle.read(MAX_BYTES + 1)
        except OSError:
            verdict, report = "EXEC_ERROR", {"verdict": "EXEC_ERROR", "reason": "unreadable file"}
        else:
            expected = path.stem if path.stem in KINDS else None
            verdict, report = verify(raw, expected, not args.unbound)
            if verdict in ("ACCEPT", "ACCEPT_UNBOUND"):
                reports[report["kind"]] = report
                statements[report["kind"]] = decode(raw)[1]
        results.append({"file": path.name, **report})
        if worst in ("ACCEPT", "ACCEPT_UNBOUND"):
            worst = verdict
    summary = {"certificates": results}
    joint = args.all or len(reports) == len(KINDS)
    if joint:
        agreement = "SKIPPED"
        if len(reports) == len(KINDS) and worst in ("ACCEPT", "ACCEPT_UNBOUND"):
            try:
                cross_check(reports, statements)
                agreement = "PASS"
                summary["gain_over_baseline"] = {
                    k: v for k, v in statements["recovery_upgrade"]["claims"].items()
                    if k.startswith("gain_over_")}
            except MathReject as exc:
                agreement, worst = "FAIL: " + str(exc), "MATH_REJECT"
        summary["agreement"] = agreement
    summary["verdict"] = worst
    if args.json:
        print(json.dumps(summary, sort_keys=True, indent=1))
    else:
        for row in results:
            print(row["verdict"], row["file"], row.get("reason", ""))
        if joint:
            print("agreement", summary["agreement"])
        print(worst)
    return EXIT[worst]


if __name__ == "__main__":
    sys.exit(main())
