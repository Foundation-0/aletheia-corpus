"""Independent verifier for BatteryCert-Q certificates.

Shares no code with the generator. Every inequality is decided in exact
rational arithmetic. THEOREMS.md states and proves the rules applied here.

Exit codes: 0 ACCEPT, 1 MATH_REJECT, 2 SCHEMA_REJECT, 3 BINDING_MISMATCH,
4 EXEC_ERROR, 5 ACCEPT_UNBOUND (mathematics holds, statement not pinned).
"""
import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
KINDS = ("linear_blindness", "outage_bracket", "pack_baseline", "pack_firewall", "safe_basin")
# Digests of the reviewed statements. These are the trust anchor.
PINS = {
    "linear_blindness": "4676926f5505379a6b3481430745291a4f182387492fe4b5ec3f232462147107",
    "outage_bracket": "ec0e7faad807f6167c68e28a8142d937857841317815723ed76c0549e978a1dd",
    "pack_baseline": "d064524e8db19c580afc41cec32c6d77352cc4b1d56ef779b03a4051fe9f8bf0",
    "pack_firewall": "80db2ea18de600196676d9983d9c6b876058f03bca9317a95242708763d1e009",
    "safe_basin": "1d4e0351498597a0fd63bd68512d09e168aa98509bdcce8769b918faa50f3b18",
}
EXIT = {"ACCEPT": 0, "MATH_REJECT": 1, "SCHEMA_REJECT": 2, "BINDING_MISMATCH": 3,
        "EXEC_ERROR": 4, "ACCEPT_UNBOUND": 5}

# Fixed meanings, never taken from a certificate.
GAS_CONSTANT = Fraction(8314462618, 10**9)
STEFAN_BOLTZMANN = Fraction(5670374419, 10**17)
ONSET = Fraction(7263, 20)       # 363.15 K = 90 C
RUNAWAY = Fraction(10463, 20)    # 523.15 K = 250 C
FIREWALL = Fraction(7163, 20)    # 358.15 K = 85 C

MAX_BYTES = 4 * 2**20
MAX_STEPS = 5000
RATIONAL = re.compile(r"(-?)(0|[1-9][0-9]{0,59})(?:/([1-9][0-9]{0,59}))?")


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
    if type(node) is not list or len(node) > MAX_STEPS or (size is not None and len(node) != size):
        raise SchemaReject("wrong list length")
    return node


def interval(node):
    lo, hi = (rational(v) for v in listing(node, 2))
    if lo > hi:
        raise SchemaReject("inverted interval")
    return lo, hi


def text(node, *allowed):
    if type(node) is not str or node not in allowed:
        raise SchemaReject("unexpected text value")
    return node


def decode(raw):
    if len(raw) > MAX_BYTES:
        raise SchemaReject("file too large")
    # No permitted string contains literal structural punctuation. Counting
    # it even inside malformed strings bounds allocation before json.loads.
    if sum(raw.count(c) for c in b"[]{},") > 100000:
        raise SchemaReject("too many JSON elements")
    depth, quoted = 0, False
    for m in re.finditer(rb'\\.|[]["{}]', raw):
        if m[0] == b'"':
            quoted = not quoted
            continue
        if quoted or len(m[0]) == 2:
            continue
        depth += 1 if m[0] in (b"[", b"{") else -1
        if not 0 <= depth <= 16:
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
    if type(statement) is not dict:
        raise SchemaReject("statement must be an object")
    kind = text(statement.get("kind"), *KINDS)
    return kind, statement, tag, proof


def digest_of(statement):
    try:
        body = json.dumps(statement, sort_keys=True, separators=(",", ":"))
    except RecursionError as exc:
        raise SchemaReject("statement nested too deeply") from exc
    return hashlib.sha256(body.encode("ascii")).hexdigest()


# -------------------------------------------------- exponential enclosures
GRID = 2**104        # enclosures are integers over this denominator
FINE = 2**192        # rates are snapped outward to this denominator
TERMS = 16
_FACT = 1
for _k in range(2, TERMS + 2):
    _FACT *= _k
# For 0 <= v <= 1/2 the tail after v^16/16! is at most
# v^17/17! * 1/(1 - v/18) <= (1/2)^17/17! * 36/35.
TAIL = Fraction(36, 35 * 2 ** (TERMS + 1) * _FACT)
TAIL_UNITS = -(-TAIL.numerator * GRID // TAIL.denominator)


def floor_ratio(a, b):
    return a // b


def ceil_ratio(a, b):
    return -(-a // b)


def growth(u, above):
    """Integer n with n/GRID a one-sided bound on exp(u), 0 <= u <= 400."""
    need(0 <= u <= 400, "exponent outside supported range")
    snap = ceil_ratio if above else floor_ratio
    halvings = 0
    while u > Fraction(2**halvings, 2):
        halvings += 1
    v = min(snap(u.numerator * GRID, u.denominator * 2**halvings), GRID // 2)
    total = GRID
    for k in range(TERMS, 0, -1):
        total = GRID + snap(v * total, GRID * k)
    if above:
        total += TAIL_UNITS
    for _ in range(halvings):
        total = snap(total * total, GRID)
    return total


class Kinetics:
    """Arrhenius rates with one-sided bounds, cached per temperature."""

    def __init__(self, reactions):
        self.names = [r[0] for r in reactions]
        self.A = [r[1] for r in reactions]
        self.theta = [r[2] / GAS_CONSTANT for r in reactions]
        self.H = [r[3] for r in reactions]
        self.count = len(reactions)
        self.cache = {}

    def _growth(self, theta, T, above):
        key = (theta, T, above)
        if key not in self.cache:
            need(T > 0, "nonpositive absolute temperature")
            # exp(-u) is bounded above by 1/(lower bound of exp(u)).
            self.cache[key] = growth(theta / T, not above)
        return self.cache[key]

    def rate(self, i, T, above):
        """A * GRID / growth, snapped outward to a multiple of 1/FINE."""
        snap = ceil_ratio if above else floor_ratio
        A = self.A[i]
        return Fraction(snap(A.numerator * GRID * FINE,
                             A.denominator * self._growth(self.theta[i], T, above)), FINE)

    def rates(self, T, above):
        return [self.rate(i, T, above) for i in range(self.count)]

    def heat(self, T, spent, above):
        return sum((H * k * (1 - z) for H, k, z in
                    zip(self.H, self.rates(T, above), spent)), Fraction(0))


def read_cell(node):
    C, area, R, sigma, rows = record(
        node, "heat_capacity_J_per_K", "emissive_area_m2", "gas_constant_J_per_mol_K",
        "stefan_boltzmann_W_per_m2_K4", "reactions")
    C, area, R, sigma = (rational(v) for v in (C, area, R, sigma))
    need(R == GAS_CONSTANT and sigma == STEFAN_BOLTZMANN, "physical constants altered")
    need(C > 0 and area >= 0, "cell constants out of range")
    reactions = []
    for row in listing(rows):
        name, A, E, H = record(row, "name", "prefactor_per_s", "activation_J_per_mol", "heat_J")
        A, E, H = rational(A), rational(E), rational(H)
        need(A > 0 and E > 0 and H > 0, "reaction constants out of range")
        reactions.append((text(name, "sei", "anode", "cathode", "electrolyte"), A, E, H))
    need([r[0] for r in reactions] == ["sei", "anode", "cathode", "electrolyte"],
         "reaction set must be sei, anode, cathode, electrolyte")
    return C, area * sigma, Kinetics(reactions)


def check_thresholds(node):
    need(numbers(node, "sei_onset_K", "runaway_K", "firewall_K") == [ONSET, RUNAWAY, FIREWALL],
         "threshold definitions altered")


def check_rate_brackets(rows, kin):
    seen = set()
    if len(listing(rows)) > 12:
        raise SchemaReject("too many rate brackets")
    for row in rows:
        name, T, low, high = record(row, "reaction", "T", "lower", "upper")
        T, low, high = rational(T), rational(low), rational(high)
        i = kin.names.index(text(name, *kin.names))
        inner_low, inner_high = kin.rate(i, T, False), kin.rate(i, T, True)
        need(0 < inner_low <= inner_high, "exponential enclosure inverted")
        need(inner_high - inner_low <= inner_low / 10**12, "exponential enclosure too wide")
        need((name, T) not in seen, "duplicate rate bracket")
        need(0 < low <= inner_low and inner_high <= high, "stated rate bracket is wrong")
        seen.add((name, T))
    need(all((n, ONSET) in seen for n in kin.names), "onset rate brackets missing")


# ----------------------------------------------- validated two-sided tube
def product(x, y):
    corners = [a * b for a in x for b in y]
    return min(corners), max(corners)


class Chain:
    """Cells in a row, constant data. Spent cells carry no reactants."""

    def __init__(self, C, rad, kin, cells, cooling, ambient, heat, gap, spent):
        self.C, self.rad, self.kin = C, rad, kin
        self.cells, self.cooling, self.ambient = cells, cooling, ambient
        self.heat, self.gap = heat, gap
        self.near = [[i for i in (j - 1, j + 1) if 0 <= i < cells] for j in range(cells)]
        self.reactive = [j for j in range(cells) if j not in spent]
        m = kin.count
        self.slots = {j: range(cells + s * m, cells + (s + 1) * m)
                      for s, j in enumerate(self.reactive)}
        self.size = cells + m * len(self.reactive)

    def outflow(self, T):
        return (self.cooling * (T - self.ambient)
                + self.rad * (T**4 - self.ambient**4))

    def slope(self, j, box, side, rates, own):
        """Bound on C*dT_j/dt with reactants at the matching extreme.

        own is the temperature used in the loss terms: the opposite face for
        a bound over the whole box, the same face for a corner value.
        """
        total = self.heat - self.outflow(own)
        for i in self.near[j]:
            total += self.gap * (box[i][side] - own)
        if j in self.slots:
            for H, k, c in zip(self.kin.H, rates, self.slots[j]):
                total += H * k * (1 - box[c][1 - side])
        return total

    def velocity(self, box, low, high):
        """Enclose the vector field on a box."""
        out = [None] * self.size
        for j in range(self.cells):
            out[j] = (self.slope(j, box, 0, low.get(j), box[j][1]) / self.C,
                      self.slope(j, box, 1, high.get(j), box[j][0]) / self.C)
        for j, slots in self.slots.items():
            for a, b, c in zip(low[j], high[j], slots):
                out[c] = (a * (1 - box[c][1]), b * (1 - box[c][0]))
        return out

    def acceleration(self, box, v, low, high):
        """Enclose the second time derivative on a box."""
        out = [None] * self.size
        for j in range(self.cells):
            cold, hot = box[j]
            stiffness = (self.cooling + 4 * self.rad * cold**3,
                         self.cooling + 4 * self.rad * hot**3)
            drag = product(stiffness, v[j])
            lo, hi = -drag[1], -drag[0]
            for i in self.near[j]:
                lo += self.gap * (v[i][0] - v[j][1])
                hi += self.gap * (v[i][1] - v[j][0])
            for i, c in enumerate(self.slots.get(j, ())):
                a, b, theta = low[j][i], high[j][i], self.kin.theta[i]
                steep = (a * theta / hot**2, b * theta / cold**2)
                gain = product(product(steep, v[j]), (1 - box[c][1], 1 - box[c][0]))
                fade = product((a, b), v[c])
                out[c] = (gain[0] - fade[1], gain[1] - fade[0])
                lo += self.kin.H[i] * out[c][0]
                hi += self.kin.H[i] * out[c][1]
            out[j] = (lo / self.C, hi / self.C)
        return out


def read_box(node, chain):
    box = [interval(v) for v in listing(node, chain.size)]
    for j in range(chain.cells):
        need(0 < box[j][0] and box[j][1] <= 2000, "temperature outside model range")
    for c in range(chain.cells, chain.size):
        need(0 <= box[c][0] and box[c][1] <= 1, "reactant fraction outside [0, 1]")
    return box


def verify_tube(chain, start, steps):
    """Return times, states and per-step boxes, or reject."""
    n = chain.cells
    X = [(v, v) for v in start]
    clock, times, states, boxes = Fraction(0), [Fraction(0)], [X], []
    need(len(listing(steps)) > 0, "empty tube")
    for row in steps:
        h, B, claimed = record(row, "h", "enclosure", "next")
        h, B, claimed = rational(h), read_box(B, chain), read_box(claimed, chain)
        need(h > 0, "step must be positive")
        low = {j: chain.kin.rates(B[j][0], False) for j in chain.reactive}
        high = {j: chain.kin.rates(B[j][1], True) for j in chain.reactive}
        v = chain.velocity(B, low, high)
        # First-exit test: X + [0, h] * F(B) stays strictly inside B.
        for c, (x, b, f) in enumerate(zip(X, B, v)):
            bottom, top = x[0] + min(0, h * f[0]), x[1] + max(0, h * f[1])
            if c < n:
                need(b[0] < bottom and top < b[1], "temperature leaves its enclosure")
            else:
                need(b[0] <= x[0] and (top < b[1] or b[1] == 1), "reactant leaves its enclosure")
        # The Euler map must be monotone before corners can bound its range.
        for j in range(n):
            pull = (chain.cooling + len(chain.near[j]) * chain.gap
                    + 4 * chain.rad * B[j][1]**3)
            need(h * pull <= chain.C, "step too long for monotone cooling")
            if j in high:
                need(all(h * k <= 1 for k in high[j]), "step too long for monotone kinetics")
        w = chain.acceleration(B, v, low, high)
        half = h * h / 2
        cold = {j: chain.kin.rates(X[j][0], False) for j in chain.reactive}
        hot = {j: chain.kin.rates(X[j][1], True) for j in chain.reactive}
        for j in range(n):
            lo = X[j][0] + h * chain.slope(j, X, 0, cold.get(j), X[j][0]) / chain.C
            hi = X[j][1] + h * chain.slope(j, X, 1, hot.get(j), X[j][1]) / chain.C
            need(claimed[j][0] <= lo + half * w[j][0], "lower temperature face not implied")
            need(hi + half * w[j][1] <= claimed[j][1], "upper temperature face not implied")
        for j, slots in chain.slots.items():
            for i, c in enumerate(slots):
                lo = X[c][0] + h * cold[j][i] * (1 - X[c][0]) + half * w[c][0]
                hi = X[c][1] + h * hot[j][i] * (1 - X[c][1]) + half * w[c][1]
                # Reactant consumption is monotone in time and never exceeds 1.
                need(claimed[c][0] <= max(lo, X[c][0]), "lower reactant face not implied")
                need(min(hi, 1) <= claimed[c][1], "upper reactant face not implied")
        clock += h
        if clock.denominator.bit_length() > 256:
            raise SchemaReject("time grid too fine")
        X = claimed
        times.append(clock)
        states.append(X)
        boxes.append(B)
    return times, states, boxes


# -------------------------------------------------------- escape corridor
def verify_corridor(nodes, C, rad, kin, ambient, stages):
    """Check an invariant corridor z_i <= zeta_i(T) up to RUNAWAY.

    stages is a rising list of (from temperature, loss conductance, heat).
    Returns first node, time bound, slowest final-stage rate, last rate.
    """
    path = []
    for node in listing(nodes):
        T, z = record(node, "T", "z")
        path.append((rational(T), [rational(v) for v in listing(z, kin.count)]))
    need(len(path) >= 2 and path[-1][0] == RUNAWAY, "corridor must end at the runaway threshold")
    need(path[0][0] >= ambient, "corridor starts below ambient")
    temps = {T for T, _ in path}
    need(stages[0][0] <= path[0][0] and all(s[0] in temps for s in stages[1:]),
         "corridor stage does not start at a node")
    elapsed, slowest, rate = Fraction(0), None, None
    for (Ta, za), (Tb, zb) in zip(path, path[1:]):
        need(Ta < Tb, "corridor temperatures must increase")
        need(all(0 <= a <= b <= 1 for a, b in zip(za, zb)), "corridor fractions must not decrease")
        _, loss, heat = [s for s in stages if s[0] <= Ta][-1]
        net = (kin.heat(Ta, zb, False) + heat - loss * (Tb - ambient)
               - rad * (Tb**4 - ambient**4))
        need(net > 0, "no certified heating inside the corridor")
        for k, a, b in zip(kin.rates(Tb, True), za, zb):
            need(a == 1 or C * k * (1 - a) * (Tb - Ta) <= (b - a) * net,
                 "reactant can leave the corridor")
        rate = net / C
        # Sum upper bounds on a common grid. Exact sums of unrelated
        # denominators can grow by thousands of bits per segment.
        duration = (Tb - Ta) / rate
        elapsed += Fraction(ceil_ratio(duration.numerator * GRID, duration.denominator), GRID)
        if Ta >= stages[-1][0]:
            slowest = rate if slowest is None else min(slowest, rate)
    need(slowest is not None, "final corridor stage is empty")
    return path[0], elapsed, slowest, rate


def enters(entry, temperature, fractions):
    T, z = entry
    need(temperature[0] >= T, "tube ends below the corridor entry")
    need(all(f[1] <= limit for f, limit in zip(fractions, z)),
         "tube has consumed more reactant than the corridor allows")


def first_after(times, states, column, level):
    for t, X in zip(times, states):
        if X[column][0] > level:
            return t
    raise MathReject("tube never crosses the stated temperature")


# ------------------------------------------------------ certificate kinds
def linear_blindness(st, proof, C, rad, kin):
    Ta, T0, hA, P, strong = numbers(
        st["scenario"], "ambient_K", "initial_K", "degraded_cooling_W_per_K", "abuse_heat_W",
        "restored_cooling_max_W_per_K")
    peak, onset, runaway, point, slow, last = numbers(
        st["claims"], "linear_peak_below_K", "onset_crossed_by_s", "runaway_crossed_by_s",
        "no_return_from_K", "escape_rate_at_least_K_per_s", "rate_at_runaway_at_least_K_per_s")
    tube, corridor = record(proof, "tube", "corridor")
    need(0 < Ta <= T0 < ONSET and 0 < hA < strong and P >= 0, "scenario out of range")
    # Tangent model at T0 with fresh reactants: C*T' = net + slope*(T - T0).
    net = kin.heat(T0, [0] * kin.count, True) + P - hA * (T0 - Ta) - rad * (T0**4 - Ta**4)
    slope = -hA - 4 * rad * T0**3 + sum(
        H * k * theta / T0**2 for H, k, theta in zip(kin.H, kin.rates(T0, True), kin.theta))
    need(slope < 0, "tangent model is not stable")
    need(T0 + max(net, 0) / -slope < peak, "linear peak claim not implied")
    need(peak < ONSET, "linear model does not call the fault safe")
    need(ONSET < point < RUNAWAY, "no-return temperature out of range")
    entry, extra, slowest, final = verify_corridor(
        corridor, C, rad, kin, Ta, [(Fraction(0), hA, P), (point, strong, Fraction(0))])
    need(entry[0] <= point, "corridor starts above the no-return temperature")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
    chain = Chain(C, rad, kin, 1, hA, Ta, P, Fraction(0), ())
    times, states, boxes = verify_tube(chain, [T0] + [Fraction(0)] * kin.count, tube)
    need(all(b[0][1] < point for b in boxes), "restoration may precede the corridor")
    need(first_after(times, states, 0, ONSET) <= onset, "onset time claim not implied")
    enters(entry, states[-1][0], states[-1][1:])
    need(times[-1] + extra <= runaway, "runaway time claim not implied")


def net_heating_above(kin, rad, T, spent, cooling, ambient, heat, tangent):
    """Upper bound on heating, convex in T, exact in radiation at tangent."""
    lost = tangent**4 + 4 * tangent**3 * (T - tangent) - ambient**4
    return kin.heat(T, spent, True) + heat - cooling * (T - ambient) - rad * lost


def trapped(kin, rad, lo, hi, spent, cooling, ambient, heat):
    """Largest certified heating on [lo, hi], by convexity at the endpoints."""
    need(0 < lo <= hi and all(2 * hi <= theta for theta in kin.theta), "convexity range exceeded")
    return max(net_heating_above(kin, rad, T, spent, cooling, ambient, heat, hi)
               for T in (lo, hi))


def safe_basin(st, proof, C, rad, kin):
    Ta, hA, P, T0 = (interval(v) for v in record(
        st["scenario"], "ambient_K", "cooling_W_per_K", "heat_W", "initial_K"))
    bar, margin, top, speed, done = numbers(
        st["claims"], "invariant_ceiling_K", "onset_margin_K", "recovery_from_K",
        "cooling_rate_at_least_K_per_s", "recovered_by_s")
    tangent, = numbers(proof, "tangent_K")
    need(0 < Ta[0] and 0 < hA[0] and 0 <= P[0] and 0 < T0[0], "scenario out of range")
    need(all(a < b for a, b in (Ta, hA, P, T0)), "uncertainty box has an empty side")
    need(T0[1] <= bar and Ta[1] < bar < ONSET, "ceiling must hold the start box below onset")
    need(margin == ONSET - bar, "onset margin misreported")
    need(bar < top and tangent == top, "recovery range is empty")
    worst = trapped(kin, rad, bar, top, [0] * kin.count, hA[0], Ta[1], P[1])
    need(worst < 0, "net heating is not negative on the barrier")
    need(0 < speed <= -worst / C, "cooling rate claim not implied")
    need((top - bar) / speed <= done, "recovery time claim not implied")


def outage_bracket(st, proof, C, rad, kin):
    Ta, T0, P, on, off, rest = numbers(
        st["scenario"], "ambient_K", "initial_K", "heat_W", "cooling_on_W_per_K",
        "cooling_off_W_per_K", "recovered_K")
    (safe, bad, peak, point, delay, slow, last, below, above) = numbers(
        st["claims"], "recovers_for_outage_up_to_s", "runs_away_for_outage_from_s",
        "recoverable_peak_below_K", "no_return_from_K", "runaway_delay_at_most_s",
        "escape_rate_at_least_K_per_s", "rate_at_runaway_at_least_K_per_s",
        "stays_below_onset_for_outage_up_to_s", "crosses_onset_for_outage_from_s")
    tube, corridor = record(proof, "tube", "corridor")
    need(0 < Ta <= T0 <= rest < ONSET and 0 <= off < on and P >= 0, "scenario out of range")
    need(0 < below < above < safe < bad, "outage times out of order")
    entry, extra, slowest, final = verify_corridor(corridor, C, rad, kin, Ta,
                                                   [(point, on, P)])
    need(entry[0] == point and point > ONSET, "no-return temperature misreported")
    need(extra <= delay, "runaway delay claim not implied")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
    chain = Chain(C, rad, kin, 1, off, Ta, P, Fraction(0), ())
    times, states, boxes = verify_tube(chain, [T0] + [Fraction(0)] * kin.count, tube)
    need(safe in times and times[-1] == bad, "bracket ends are not tube nodes")
    fresh = [Fraction(0)] * kin.count
    need(net_heating_above(kin, rad, rest, fresh, on, Ta, P, rest) < 0,
         "recovered temperature is not a barrier")
    for begin, box in zip(times, boxes):
        hottest = box[0][1]
        if begin < below:  # includes a step that only partly precedes it
            need(hottest < ONSET, "onset reached before the stated time")
        if begin < safe:
            need(max(rest, hottest) < peak, "recoverable peak claim not implied")
            if hottest > rest:
                # Restored cooling at any instant of this step wins.
                spent = [box[c][0] for c in chain.slots[0]]
                need(trapped(kin, rad, rest, hottest, spent, on, Ta, P) < 0,
                     "restored cooling does not recover the cell")
    need(all(b[0][1] < RUNAWAY for b in boxes), "runaway may precede the corridor")
    need(first_after(times, states, 0, ONSET) <= above, "onset crossing claim not implied")
    enters(entry, states[-1][0], states[-1][1:])


def cell_count(token):
    n = rational(token)
    need(n.denominator == 1 and 4 <= n <= 16, "pack must have 4 to 16 cells")
    return n.numerator


def pack_baseline(st, proof, C, rad, kin):
    size, Ta, T0, hA, P, G, release = record(
        st["scenario"], "cells", "ambient_K", "initial_K", "cooling_W_per_K", "heat_W",
        "gap_conductance_W_per_K", "cell1_release_J")
    n = cell_count(size)
    Ta, T0, hA, P, G, release = (rational(v) for v in (Ta, T0, hA, P, G, release))
    onset, runaway, point, slow, last = numbers(
        st["claims"], "cell2_onset_crossed_by_s", "cell2_runaway_crossed_by_s",
        "no_return_from_K", "escape_rate_at_least_K_per_s", "rate_at_runaway_at_least_K_per_s")
    tube, corridor = record(proof, "tube", "corridor")
    # T0 >= Ta and P >= 0 keep every cell at or above ambient for all time.
    need(0 < Ta <= T0 < ONSET and hA > 0 and P >= 0 and G > 0 and release > 0,
         "scenario out of range")
    entry, extra, slowest, final = verify_corridor(corridor, C, rad, kin, Ta,
                                                   [(point, hA + 2 * G, P)])
    need(entry[0] == point and point > ONSET, "no-return temperature misreported")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
    chain = Chain(C, rad, kin, n, hA, Ta, P, G, (0,))
    start = [T0 + release / C] + [T0] * (n - 1) + [Fraction(0)] * (kin.count * (n - 1))
    times, states, boxes = verify_tube(chain, start, tube)
    need(all(b[1][1] < RUNAWAY for b in boxes), "runaway may precede the corridor")
    need(first_after(times, states, 1, ONSET) <= onset, "onset time claim not implied")
    enters(entry, states[-1][1], [states[-1][c] for c in chain.slots[1]])
    need(times[-1] + extra <= runaway, "runaway time claim not implied")


def firewall_case(claim, proof, n, C, kin, ambient, rise, cooling, heat, release):
    label, G, ceilings, margin = record(
        claim, "label", "conductance_W_per_K", "cell_ceilings_K", "margin_K")
    tag, h, steady, nodes = record(proof, "label", "h", "steady_rise_K", "impulse_nodes_K")
    need(type(label) is str and label == tag, "case labels differ")
    G, h = interval(G), rational(h)
    ceilings = [rational(v) for v in listing(ceilings, n - 1)]
    steady = [rational(v) for v in listing(steady, n)]
    nodes = [[rational(v) for v in listing(w, n)] for w in listing(nodes)]
    need(0 <= G[0] <= G[1] and G[1] > 0 and h > 0, "case parameters out of range")
    need(all(c < FIREWALL for c in ceilings), "ceiling is not below the firewall limit")
    need(rational(margin) == FIREWALL - max(ceilings), "firewall margin misreported")

    def drive(w):
        """Majorant matrix: largest inflow, smallest outflow (W)."""
        flow = []
        for j in range(n):
            near = [w[i] for i in (j - 1, j + 1) if 0 <= i < n]
            flow.append(G[1] * sum(near) - (cooling[0] + len(near) * G[0]) * w[j])
        return flow

    load = [heat[1]] + [heat[1] + kin.heat(c, [0] * kin.count, True) for c in ceilings]
    need(all(s >= rise[1] for s in steady), "steady majorant below the initial rise")
    need(all(f + q <= 0 for f, q in zip(drive(steady), load)), "steady majorant is not a barrier")
    need(len(nodes) >= 2 and nodes[0][0] >= release[1] / C, "impulse majorant starts too low")
    need(all(v >= 0 for w in nodes for v in w), "impulse majorant is negative")
    before = drive(nodes[0])
    for w, x in zip(nodes, nodes[1:]):
        after = drive(x)
        for j in range(n):
            need(C * (x[j] - w[j]) >= h * max(before[j], after[j]),
                 "impulse majorant rises too slowly")
        before = after
    need(all(f <= 0 for f in before), "impulse majorant is not trapped at the end")
    for j in range(1, n):
        need(ambient[1] + steady[j] + max(w[j] for w in nodes) < ceilings[j - 1],
             "cell ceiling not implied")
    return label, G


def pack_firewall(st, proof, C, rad, kin):
    size, *rest = record(st["scenario"], "cells", "ambient_K", "initial_rise_K",
                         "cooling_W_per_K", "heat_W", "cell1_release_J")
    n = cell_count(size)
    ambient, rise, cooling, heat, release = (interval(v) for v in rest)
    need(0 < ambient[0] and 0 <= rise[0] and 0 < cooling[0] and 0 <= heat[0] and 0 < release[0],
         "scenario out of range")
    need(all(a < b for a, b in (ambient, rise, cooling, heat, release)),
         "uncertainty box has an empty side")
    need(release[0] <= sum(kin.H) <= release[1], "release box must cover the reactant inventory")
    claims, = record(st["claims"], "cases")
    proofs, = record(proof, "cases")
    cases = [firewall_case(c, p, n, C, kin, ambient, rise, cooling, heat, release)
             for c, p in zip(listing(claims, 2), listing(proofs, 2))]
    need([c[0] for c in cases] == ["design", "stress"], "cases must be design and stress")
    (_, design), (_, stress) = cases
    need(stress[0] <= design[0] < design[1] < stress[1], "stress case must contain the design case")


VERIFY = {"linear_blindness": linear_blindness, "outage_bracket": outage_bracket,
          "pack_baseline": pack_baseline, "pack_firewall": pack_firewall,
          "safe_basin": safe_basin}


# Literal data for the five published questions, independent of digest pins.
# Never read these from an input certificate. Rows follow the cell reaction order.
REVIEWED_CELL = {'emissive_area_m2': '1/500',
 'gas_constant_J_per_mol_K': '4157231309/500000000',
 'heat_capacity_J_per_K': '5400',
 'reactions': [{'activation_J_per_mol': '135080',
                'heat_J': '61000',
                'name': 'sei',
                'prefactor_per_s': '1667000000000000'},
               {'activation_J_per_mol': '135080',
                'heat_J': '2030000',
                'name': 'anode',
                'prefactor_per_s': '25000000000000'},
               {'activation_J_per_mol': '139600',
                'heat_J': '950000',
                'name': 'cathode',
                'prefactor_per_s': '2667000000000'},
               {'activation_J_per_mol': '274000',
                'heat_J': '163000',
                'name': 'electrolyte',
                'prefactor_per_s': '51400000000000000000000000'}],
 'stefan_boltzmann_W_per_m2_K4': '5670374419/100000000000000000'}

SCENARIOS = {'linear_blindness': {'abuse_heat_W': '11',
                      'ambient_K': '6163/20',
                      'degraded_cooling_W_per_K': '1/5',
                      'initial_K': '6163/20',
                      'restored_cooling_max_W_per_K': '8'},
 'outage_bracket': {'ambient_K': '6163/20',
                    'cooling_off_W_per_K': '1/5',
                    'cooling_on_W_per_K': '8',
                    'heat_W': '60',
                    'initial_K': '6313/20',
                    'recovered_K': '6463/20'},
 'pack_baseline': {'ambient_K': '5863/20',
                   'cell1_release_J': '3000000',
                   'cells': '4',
                   'cooling_W_per_K': '11/5',
                   'gap_conductance_W_per_K': '8',
                   'heat_W': '0',
                   'initial_K': '5863/20'},
 'pack_firewall': {'ambient_K': ['5863/20', '6163/20'],
                   'cell1_release_J': ['3000000', '3600000'],
                   'cells': '4',
                   'cooling_W_per_K': ['2', '11/5'],
                   'heat_W': ['0', '20'],
                   'initial_rise_K': ['0', '10']},
 'safe_basin': {'ambient_K': ['5763/20', '6263/20'],
                'cooling_W_per_K': ['6', '10'],
                'heat_W': ['0', '200'],
                'initial_K': ['5763/20', '7063/20']}}

CLAIMS = {'linear_blindness': {'escape_rate_at_least_K_per_s': '49/500',
                      'linear_peak_below_K': '359817/1000',
                      'no_return_from_K': '430',
                      'onset_crossed_by_s': '67455',
                      'rate_at_runaway_at_least_K_per_s': '138',
                      'runaway_crossed_by_s': '103491'},
 'outage_bracket': {'crosses_onset_for_outage_from_s': '4742',
                    'escape_rate_at_least_K_per_s': '6313/1000000',
                    'no_return_from_K': '107913/256',
                    'rate_at_runaway_at_least_K_per_s': '120',
                    'recoverable_peak_below_K': '21043/50',
                    'recovers_for_outage_up_to_s': '14881/2',
                    'runaway_delay_at_most_s': '647',
                    'runs_away_for_outage_from_s': '14891/2',
                    'stays_below_onset_for_outage_up_to_s': '4741'},
 'pack_baseline': {'cell2_onset_crossed_by_s': '115',
                   'cell2_runaway_crossed_by_s': '332',
                   'escape_rate_at_least_K_per_s': '421/125',
                   'no_return_from_K': '29447/64',
                   'rate_at_runaway_at_least_K_per_s': '219'},
 'pack_firewall': {'cases': [{'cell_ceilings_K': ['1706/5', '16007/50', '6371/20'],
                              'conductance_W_per_K': ['3/20', '1/5'],
                              'label': 'design',
                              'margin_K': '339/20'},
                             {'cell_ceilings_K': ['35657/100', '8129/25', '16019/50'],
                              'conductance_W_per_K': ['0', '27/100'],
                              'label': 'stress',
                              'margin_K': '79/50'}]},
 'safe_basin': {'cooling_rate_at_least_K_per_s': '9/1250',
                'invariant_ceiling_K': '7063/20',
                'onset_margin_K': '10',
                'recovered_by_s': '5556',
                'recovery_from_K': '7863/20'}}

SAMPLES = {'linear_blindness': ['6163/20', '7263/20', '10463/20'],
 'outage_bracket': ['7263/20', '107913/256', '10463/20'],
 'pack_baseline': ['7263/20', '29447/64', '10463/20'],
 'pack_firewall': ['7163/20', '7263/20'],
 'safe_basin': ['7063/20', '7263/20', '7863/20']}

BRACKETS = {'6163/20': (('528266851/25000000000000000', '422613481/20000000000000000'),
             ('3168967313/10000000000000000000', '1584483657/5000000000000000000'),
             ('5792000201/1000000000000000000000', '2896000101/500000000000000000000'),
             ('1845061899/1000000000000000000000000000000',
              '1845065131/1000000000000000000000000000000')),
 '7263/20': (('620477683/10000000000000', '6204776831/100000000000000'),
             ('1163163023/1250000000000000', '1861060837/2000000000000000'),
             ('2221672963/100000000000000000', '555418241/25000000000000000'),
             ('1996266351/100000000000000000000000', '124766647/6250000000000000000000')),
 '10463/20': (('1086371329/20000000', '2715928323/50000000'),
              ('8146155737/10000000000', '4073077869/5000000000'),
              ('3074247547/100000000000', '768561887/25000000000'),
              ('2257282213/100000000000', '1128641107/50000000000')),
 '107913/256': (('1523205909/50000000000', '3046411819/100000000000'),
                ('4568703987/10000000000000', '1142175997/2500000000000'),
                ('671057873/50000000000000', '1342115747/100000000000000'),
                ('5739100381/1000000000000000000', '2869550191/500000000000000000')),
 '29447/64': (('7710200973/10000000000', '3855100487/5000000000'),
              ('578149443/50000000000', '1156298887/100000000000'),
              ('946156631/2500000000000', '151385061/400000000000'),
              ('805971691/200000000000000', '503732307/125000000000000')),
 '7163/20': (('1661315611/50000000000000', '3322631223/100000000000000'),
             ('4982950243/10000000000000000', '1245737561/2500000000000000'),
             ('14563637/1250000000000000', '1165090961/100000000000000000'),
             ('702958417/125000000000000000000000', '5623667337/1000000000000000000000000')),
 '7063/20': (('349612869/20000000000000', '874032173/50000000000000'),
             ('655393051/2500000000000000', '524314441/2000000000000000'),
             ('5999317183/1000000000000000000', '93739331/15625000000000000'),
             ('305682801/200000000000000000000000', '764207003/500000000000000000000000')),
 '7863/20': (('58905531/31250000000', '1884976993/1000000000000'),
             ('2826900109/100000000000000', '282690011/10000000000000'),
             ('7566056687/10000000000000000', '472878543/625000000000000'),
             ('1015066401/50000000000000000000', '2030132803/100000000000000000000'))}


def check_contract(kind, st):
    # Schema, version, kind, constants and thresholds are checked separately.
    rows = [{"reaction": rx["name"], "T": t, "lower": lo, "upper": hi}
            for t in SAMPLES[kind]
            for rx, (lo, hi) in zip(REVIEWED_CELL["reactions"], BRACKETS[t])]
    if (st["cell"] != REVIEWED_CELL or st["scenario"] != SCENARIOS[kind]
            or st["claims"] != CLAIMS[kind] or st["rate_brackets_per_s"] != rows):
        raise BindingMismatch("different data or claims from the published study")


def verify_bytes(raw, bound=True, expected=None):
    """Return (kind, statement) or raise one of the rejection classes."""
    kind, st, tag, proof = decode(raw)
    if expected is not None and kind != expected:
        raise BindingMismatch("file holds a different certificate kind")
    if bound:
        digest = digest_of(st)
        if digest != tag or digest != PINS[kind]:
            raise BindingMismatch("statement does not match the reviewed digest")
    record(st, "kind", "version", "cell", "thresholds", "scenario", "claims",
           "rate_brackets_per_s")
    text(st["version"], "1")
    C, rad, kin = read_cell(st["cell"])
    check_thresholds(st["thresholds"])
    check_rate_brackets(st["rate_brackets_per_s"], kin)
    VERIFY[kind](st, proof, C, rad, kin)
    check_contract(kind, st)
    # Even without trusted pins, the supplied checksum must describe this file.
    if not bound and digest_of(st) != tag:
        raise BindingMismatch("incorrect statement checksum")
    return kind, st


def paired_comparison(found):
    """The baseline must differ from the firewall box only in conductance."""
    base, wall = found["pack_baseline"], found["pack_firewall"]
    b, w = base["scenario"], wall["scenario"]
    need(all(s["cell"] == base["cell"] for s in found.values()), "certificates use different cells")
    need(b["cells"] == w["cells"], "packs differ in size")
    for key in ("ambient_K", "cooling_W_per_K", "heat_W", "cell1_release_J"):
        lo, hi = interval(w[key])
        need(lo <= rational(b[key]) <= hi, "baseline lies outside the firewall box")
    lo, hi = interval(w["initial_rise_K"])
    need(lo <= rational(b["initial_K"]) - rational(b["ambient_K"]) <= hi,
         "baseline start lies outside the firewall box")
    stress = interval(wall["claims"]["cases"][1]["conductance_W_per_K"])
    need(stress[1] < rational(b["gap_conductance_W_per_K"]), "barrier is not an improvement")


def guarded(action):
    """Run action and translate its outcome into (verdict, detail, value)."""
    try:
        return "ACCEPT", "", action()
    except SchemaReject as exc:
        return "SCHEMA_REJECT", str(exc), None
    except BindingMismatch as exc:
        return "BINDING_MISMATCH", str(exc), None
    except MathReject as exc:
        return "MATH_REJECT", str(exc), None
    except Exception as exc:  # fail closed, reported separately from a rejection
        return "EXEC_ERROR", type(exc).__name__, None


def check_file(path, bound, expected=None):
    if expected is None and Path(path).name in {k + ".json" for k in KINDS}:
        expected = Path(path).stem

    def action():
        with open(path, "rb") as handle:
            return verify_bytes(handle.read(MAX_BYTES + 1), bound, expected)
    verdict, detail, value = guarded(action)
    row = {"file": Path(path).name, "verdict": verdict}
    if value is None:
        row["detail"] = detail
        return row, None
    if not bound:
        row["verdict"] = "ACCEPT_UNBOUND"
    row.update(kind=value[0], claims=value[1]["claims"], statement_sha256=digest_of(value[1]))
    return row, value[1]


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify BatteryCert-Q certificates.")
    parser.add_argument("paths", nargs="*", help="certificate files (default: the full set)")
    parser.add_argument("--all", action="store_true", help="verify the full certificate set")
    parser.add_argument("--json", action="store_true", help="print the full JSON report")
    parser.add_argument("--unbound", action="store_true",
                        help="skip trusted digest pins, retain literal contract and checksum")
    args = parser.parse_args(argv)
    if args.all and args.paths:
        parser.error("give paths or --all, not both")
    rows, found = [], {}
    if args.paths:
        rows = [check_file(p, not args.unbound)[0] for p in args.paths]
    else:
        for kind in KINDS:
            row, st = check_file(HERE / "certificates" / (kind + ".json"), not args.unbound, kind)
            rows.append(row)
            if st is not None:
                found[kind] = st
        if len(found) == len(KINDS):
            verdict, detail, _ = guarded(lambda: paired_comparison(found))
            row = {"file": "paired_comparison", "verdict": verdict}
            if detail:
                row["detail"] = detail
            elif args.unbound:
                row["verdict"] = "ACCEPT_UNBOUND"
            rows.append(row)
    order = ["EXEC_ERROR", "SCHEMA_REJECT", "BINDING_MISMATCH", "MATH_REJECT",
             "ACCEPT_UNBOUND", "ACCEPT"]
    overall = min((r["verdict"] for r in rows), key=order.index)
    if args.json:
        print(json.dumps({"overall": overall, "results": rows}, sort_keys=True, indent=1))
    else:
        for r in rows:
            print(r["verdict"], r["file"], r.get("detail", ""))
        print("OVERALL", overall)
    return EXIT[overall]


if __name__ == "__main__":
    sys.exit(main())
