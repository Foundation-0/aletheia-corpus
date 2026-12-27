"""Generate the FusionCert-Q certificates with exact rational arithmetic.

The design matrices below were found by an offline numerical search. Nothing
rests on that search. Grid arithmetic here proposes schedules and faces.
Only the independent verifier establishes enclosures and inequalities.
"""
import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

OUT = Path(__file__).resolve().parent / "certificates"

# Plant data: growth rate (1/s), wall time (s), coil time (s).
GROWTH, WALL, COIL = Q(8), Q("3/20"), Q(1)
GROWTH_BOX = (Q("36/5"), Q("44/5"))
WALL_BOX = (Q("3/25"), Q("9/50"))
PUSH = Q("3/400")            # persistent disturbance, m/s
LIMIT = Q("3/2")             # voltage ceiling, m/s
GAP = Q("3/10")              # wall clearance, m

# Riccati solution. Its last row is the baseline gain, since the input weight is 1.
RICCATI = [[Q("3509909/1000"), Q("1255381/1000"), Q("257213/1000")],
           [Q("1255381/1000"), Q("510405/1000"), Q("115675/1000")],
           [Q("257213/1000"), Q("115675/1000"), Q("39538/1000")]]
BASE_GAIN = RICCATI[2]

INNER = {"shape": [[Q("583531/100"), Q("263173/100"), Q("76643/100")],
                   [Q("263173/100"), Q("34537/25"), Q("3373/10")],
                   [Q("76643/100"), Q("3373/10"), Q("8889/50")]],
         "helper": [Q("9589/100"), Q("2619/50"), Q("827/50")], "decay": Q("1/2"), "drift": Q("1/5")}
OUTER = {"shape": [[Q("8578/5"), Q("1825/2"), Q("602")],
                   [Q("1825/2"), Q("4999/10"), Q("1557/5")],
                   [Q("602"), Q("1557/5"), Q("2233/10")]],
         "helper": [Q("5779/100"), Q("808/25"), Q("81/4")], "decay": Q(1), "drift": Q("1/100")}
# Terminal sets for the three single-plant brackets.
TERMINAL = {
    "nominal": {"shape": [[Q("301027/100"), Q("28129/20"), Q("765/2")],
                          [Q("28129/20"), Q("67017/100"), Q("19703/100")],
                          [Q("765/2"), Q("19703/100"), Q("9171/100")]],
                "helper": [Q("3681/50"), Q("36557/1000"), Q("3409/250")], "decay": Q("1/2"), "drift": Q("3/10")},
    "adverse": {"shape": [[Q("425461/100"), Q("204867/100"), Q("50919/100")],
                          [Q("204867/100"), Q("104403/100"), Q("2771/10")],
                          [Q("50919/100"), Q("2771/10"), Q("5223/50")]],
                "helper": [Q("8777/100"), Q("4693/100"), Q("1433/100")], "decay": Q("1/2"), "drift": Q("3/10")},
    "favorable": {"shape": [[Q("232307/100"), Q("26182/25"), Q("7982/25")],
                          [Q("26182/25"), Q("23739/50"), Q("1461/10")],
                          [Q("7982/25"), Q("1461/10"), Q("4569/50")]],
                "helper": [Q("6477/100"), Q("2959/100"), Q("671/50")], "decay": Q("1/2"), "drift": Q("3/10")}}
RECOVERY_GAIN = [Q(300), Q(156), Q(112)]

# Targets that the certificates below establish.
CASES = {
    "nominal": (GROWTH, WALL, Q(0), Q("69/2000"), Q("347/10000")),
    "adverse": (GROWTH_BOX[1], WALL_BOX[1], PUSH, Q("263/10000"), Q("33/1250")),
    "favorable": (GROWTH_BOX[0], WALL_BOX[0], -PUSH, Q("247/5000"), Q("249/5000")),
}
MESH = 20000                 # grid for entry faces, per metre
WITNESS = Q("1/25")
SAFE_UPGRADE = Q("21/400")


class Unproved(RuntimeError):
    """The search could not close a certificate."""


# ------------------------------------------------------------ small algebra
def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def quad(m, v):
    return sum(m[i][j] * v[i] * v[j] for i in range(3) for j in range(3))


def solve(m, rhs):
    """Gaussian elimination on a nonsingular 3 by 3 system."""
    rows = [list(map(Q, r)) + [Q(b)] for r, b in zip(m, rhs)]
    for i in range(3):
        pivot = next(k for k in range(i, 3) if rows[k][i] != 0)
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for k in range(3):
            if k != i:
                rows[k] = [a - rows[k][i] * b for a, b in zip(rows[k], rows[i])]
    return [r[3] for r in rows]


def plant_matrix(growth, wall, coil):
    growth, wall, coil = map(Q, (growth, wall, coil))
    return [[growth, growth, Q(0)], [Q(0), -1 / wall, 1 / wall], [Q(0), Q(0), -1 / coil]]


def ceiling(growth, wall, coil, push):
    """Necessary upper bound for avoiding contact from the positive z axis."""
    # Left eigenvector (1, a, b): solve b, a from the last two columns.
    growth, wall, coil, push = map(Q, (growth, wall, coil, push))
    a = growth / (growth + 1 / wall)
    b = (a / wall) / (growth + 1 / coil)
    return (b * LIMIT - push) / growth, (Q(1), a, b)


def root_above(square, digits=10**5):
    """Least multiple of 1/digits whose square is at least the argument."""
    if square < 0 or digits <= 0:
        raise Unproved("invalid root request")
    if not square:
        return Q(0)
    lo, hi = 0, digits
    while Q(hi, digits)**2 < square:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Q(mid, digits)**2 >= square:
            hi = mid
        else:
            lo = mid
    return Q(hi, digits)


# ---------------------------------------------------------- trajectory search
SHIFT = 88
UNIT = 1 << SHIFT


def fix(value):
    return (Q(value) * UNIT).__round__()


def clip(value, bound):
    return max(-bound, min(bound, value))


class Flow:
    """Affine arithmetic for one constant plant under the saturated gain."""

    def __init__(self, growth, wall, push, gain, unlimited=False):
        self.a = plant_matrix(growth, wall, COIL)
        self.push, self.gain, self.unlimited = push, gain, unlimited
        self.kfix = [fix(g) for g in gain]
        self.limit = fix(LIMIT)
        self.rate = [fix(sum(gain[i] * self.a[i][j] for i in range(3))) for j in range(3)]
        self.fixed = {c: [[fix(v) for v in r] for r in self.field(c)] for c in (False, True)}
        self.bias = fix(gain[0] * push)
        self.lift = gain[2].__floor__()
        self.series = {}
        self.maps = {}

    def field(self, closed):
        rows = [self.a[0] + [Q(0), self.push], self.a[1] + [Q(0), Q(0)],
                self.a[2] + [Q(1), Q(0)]]
        if closed:
            rows[2] = [p - g for p, g in zip(self.a[2], self.gain)] + [Q(0), Q(0)]
        return rows

    def map(self, closed, e):
        """Flow matrix by scaling and repeated squaring."""
        if (closed, e) not in self.maps:
            small = Q(1, 2**(e + 6))
            step = [[v * small for v in r] for r in self.field(closed)] + [[Q(0)] * 5] * 2
            unit = [[Q(int(i == j)) for j in range(5)] for i in range(5)]
            m = unit
            for k in range(14, 0, -1):              # Horner form of the series
                m = [[u + v / k for u, v in zip(r, s)] for r, s in zip(unit, matmul(step, m))]
            for _ in range(6):
                m = [[Q(fix(v), UNIT) for v in r] for r in matmul(m, m)]
            self.maps[closed, e] = [[fix(v) for v in r] for r in m[:3]]
        return self.maps[closed, e]

    def push_forward(self, state, closed, e, u):
        phi = self.map(closed, e)
        center, spread, box = state
        full = center + [u, UNIT]
        c = [sum(p * v for p, v in zip(r, full)) >> SHIFT for r in phi]
        g = [[sum(p * v for p, v in zip(r, w)) >> SHIFT for r in phi] for w in spread]
        b = [(sum(abs(p) * v for p, v in zip(r, box)) >> SHIFT) + 8 + 2 * len(spread)
             for r in phi]
        return c, g, b

    def gauge(self, state, row):
        """Midpoint and radius of a fixed-point row over the state set."""
        center, spread, box = state
        mid = sum(p * v for p, v in zip(row, center)) >> SHIFT
        rad = (sum(abs(sum(p * v for p, v in zip(row, w))) for w in spread)
               + sum(abs(p) * v for p, v in zip(row, box))) >> SHIFT
        return mid, rad + 2

    def excursion(self, state, row, closed, e, u):
        """Estimate the row range for step selection."""
        field = self.fixed[closed]
        line = tuple(fix(x) for x in row)
        key = (closed, line, e)
        if key not in self.series:
            coeffs, a = [], line
            for k in range(1, 15):
                a = tuple((sum(v * x for v, x in zip(col, a)) >> (SHIFT + e)) // k
                          for col in zip(*field))
                coeffs.append(a)
            self.series[key] = coeffs
        c, generators, box = state
        y = c + [u, UNIT]
        rest = 0
        for k, (a, b, v, d, bias) in enumerate(self.series[key]):
            centre = a*y[0] + b*y[1] + v*y[2] + d*u + bias*UNIT
            radius = sum(abs(a*z + b*w + v*x) for z, w, x in generators)
            radius += abs(a)*box[0] + abs(b)*box[1] + abs(v)*box[2]
            if k:
                rest += abs(centre) + radius
            else:
                first = centre, radius
        low = (first[0] - first[1] - rest) >> SHIFT
        high = (first[0] + first[1] + rest) >> SHIFT
        mid, rad = self.gauge(state, line)
        slack = fix(Q(1, 50000))
        return mid - rad + min(0, low) - slack, mid + rad + max(0, high) + slack

    def advance(self, state, coarse):
        """Choose one step. Returns the new state and its schedule word."""
        mid, rad = self.gauge(state, self.kfix)
        if self.unlimited:
            return self.push_forward(state, True, coarse, 0), "L" + str(coarse)
        # Time for the whole set to cross a switching plane, as a power of two.
        speed = max(abs(self.gauge(state, self.rate)[0] + self.bias - clip(mid, self.limit) * self.lift), 1)
        cross = coarse + 2
        while cross < 20 and (speed >> cross) > rad:
            cross += 1
        for mode, u in (("L", 0), ("P", -self.limit), ("N", self.limit)):
            fits = {"L": abs(mid) + rad < self.limit, "P": mid - rad > self.limit,
                    "N": mid + rad < -self.limit}[mode]
            if not fits:
                continue
            for e in range(coarse, cross + 1):
                low, high = self.excursion(state, self.gain, mode == "L", e, u)
                if {"L": low > -self.limit and high < self.limit, "P": low > self.limit,
                        "N": high < -self.limit}[mode]:
                    return self.push_forward(state, mode == "L", e, u), mode + str(e)
        return self.transition(state, cross), "M" + str(cross)

    def transition(self, state, e):
        """Step across a saturation change: midpoint voltage plus a spread."""
        mid, rad = self.gauge(state, self.kfix)
        turn, wobble = self.gauge(state, self.rate)
        # Include K_z d and the change in K A y over the step. This is a
        # search estimate only. The checker proves containment separately.
        turn += self.bias
        size = [abs(c) + b + sum(abs(g[i]) for g in state[1])
                for i, (c, b) in enumerate(zip(state[0], state[2]))] + [self.limit, UNIT]
        speed = [sum(abs(v) * a for v, a in zip(row, size)) >> SHIFT
                 for row in self.fixed[False]]
        wobble += (2 * sum(abs(v) * a for v, a in zip(self.rate, speed))) >> (SHIFT + e)
        ulo, uhi = -self.limit, self.limit
        for _ in range(3):
            slow = turn - wobble + (self.gain[2] * ulo).__floor__()
            fast = turn + wobble + (self.gain[2] * uhi).__ceil__()
            pad = 100
            low, high = mid - rad + (min(0, slow) >> e) - pad, mid + rad + (max(0, fast) >> e) + pad
            ulo, uhi = max(ulo, -clip(high, self.limit)), min(uhi, -clip(low, self.limit))
        if ulo > uhi:
            raise Unproved("empty voltage range in search")
        half = (uhi - ulo) // 2 + 1
        c, g, b = self.push_forward(state, False, e, (uhi + ulo) // 2)
        phi = self.map(False, e)
        lag = [phi[0][3], phi[1][3], (UNIT >> e) - phi[2][3]]
        return c, g + [[0, 0, half >> e]], [r + (half * v >> SHIFT) + 2 for r, v in zip(b, lag)]

    def begin(self, lo, hi):
        lo, hi = Q(lo), Q(hi)
        spread = [[fix((hi - lo) / 2) + 1, 0, 0]] if hi > lo else []
        return [fix((lo + hi) / 2), 0, 0], spread, [1, 0, 0]

    def hull(self, state):
        out = []
        for i in range(3):
            row = [UNIT if i == j else 0 for j in range(3)]
            mid, rad = self.gauge(state, row)
            out.append((Q(mid - rad, UNIT), Q(mid + rad, UNIT)))
        return out


def in_basin(hull, shape, level):
    return all(quad(shape, (z, w, x)) <= level for z in hull[0] for w in hull[1] for x in hull[2])


def settle(flow, lo, hi, shape, budget=390):
    """Schedule that drives every start in [lo, hi] into the baseline basin."""
    state, words = flow.begin(lo, hi), []
    for _ in range(budget):
        state, word = flow.advance(state, 6)
        words.append(word)
        hull = flow.hull(state)
        if max(hull[0][1], -hull[0][0]) >= GAP or hull[0][1] - hull[0][0] > Q(1, 30):
            return None
        if in_basin(hull, shape, Q(99, 100)):
            return " ".join(words)
    return None


def escape(flow, lo, hi, row, target, budget=390):
    """Schedule that carries every start in [lo, hi] past either voltage ceiling."""
    state, words = flow.begin(lo, hi), []
    line = [fix(v) for v in row]
    for _ in range(budget):
        state, word = flow.advance(state, 6)
        words.append(word)
        mid, rad = flow.gauge(state, line)
        if (Q(mid - rad, UNIT) > target[1] + Q(1, 5000)
                or Q(mid + rad, UNIT) < target[0] - Q(1, 5000)):
            return " ".join(words)
        if Q(rad, UNIT) > Q(1, 30):
            return None
    return None


def cover(attempt, start, stop, width):
    """Tile downwards from the safe endpoint with adaptive widths."""
    tiles, edge = [], start
    if not start > stop or width <= 0:
        raise Unproved("invalid cover request")
    while edge != stop:
        far = max(stop, edge - width)
        words = attempt(far, edge)
        if words is None:
            width = width / Q(2)
            if width < Q(1, 10**7):
                raise Unproved("cover does not close near " + str(edge))
            continue
        if len(tiles) >= 400:
            raise Unproved("cover exceeds tile budget")
        tiles.append({"from_m": far, "to_m": edge, "steps": words})
        edge, width = far, width * Q(3, 2)
        width = max(Q(1, 10**7), Q((width * 10**6).__round__(), 10**6))
    return tiles[::-1]


# --------------------------------------------------------------- certificates
def text(value):
    if isinstance(value, dict):
        return {k: text(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [text(v) for v in value]
    if type(value) not in (str, int, Q):
        raise Unproved("unexpected certificate value")
    return str(value)


def witness():
    a = plant_matrix(GROWTH, WALL, COIL)
    sa = matmul(RICCATI, a)
    weight = [[BASE_GAIN[i] * BASE_GAIN[j] - sa[i][j] - sa[j][i] for j in range(3)]
              for i in range(3)]
    start = WITNESS

    linear = Flow(GROWTH, WALL, Q(0), BASE_GAIN, unlimited=True)
    state, words, peak = linear.begin(start, start), [], start
    for _ in range(60):
        low, high = linear.excursion(state, [Q(1), Q(0), Q(0)], True, 7, 0)
        peak = max(peak, Q(high, UNIT), -Q(low, UNIT))
        state, word = linear.advance(state, 7)
        words.append(word)
    level = max(quad(RICCATI, (z, w, x)) for z in linear.hull(state)[0]
                for w in linear.hull(state)[1] for x in linear.hull(state)[2])
    level = Q((level * 10**6).__ceil__() + 1, 10**6)
    corner = solve(RICCATI, [Q(1), Q(0), Q(0)])[0]
    peak = max(root_above(peak**2, 10**4), root_above(level * corner, 10**4))

    flow = Flow(GROWTH, WALL, Q(0), BASE_GAIN)
    state, path, clock, before = flow.begin(start, start), [], Q(0), Q(0)
    while flow.hull(state)[0][0] < GAP + Q(1, 10**6) and -flow.hull(state)[0][1] < GAP + Q(1, 10**6):
        before = clock
        state, word = flow.advance(state, 7)
        path.append(word)
        clock += Q(1, 2**int(word[1:]))
        if len(path) > 390:
            raise Unproved("witness does not reach the wall")
    after = Q((before * 1000).__floor__(), 1000)
    by = Q((clock * 1000).__ceil__(), 1000)
    statement = {
        "kind": "linear_blindness", "version": "2",
        "plant": {"growth_per_s": GROWTH, "wall_time_s": WALL, "coil_time_s": COIL, "disturbance_m_per_s": Q(0)},
        "voltage_limit_m_per_s": LIMIT, "wall_clearance_m": GAP, "gain": BASE_GAIN,
        "cost": {"state_weight": weight, "input_weight": Q(1)},
        "initial_displacement_m": start,
        "claims": {"linear_peak_m": peak, "linear_energy_decay_per_s": Q("9/2"),
                   "wall_contact_after_s": after, "wall_contact_by_s": by}}
    proof = {"riccati": RICCATI, "linear_steps": " ".join(words), "tail_level": level,
             "saturated_steps": " ".join(path)}
    statement["replay"] = {"linear_steps": len(words), "saturated_steps": len(path),
                           "linear_end_s": Q(len(words), 128), "saturated_end_s": clock}
    return statement, proof


def uncertainty():
    return {"growth_per_s": GROWTH_BOX, "wall_time_s": WALL_BOX, "coil_time_s": COIL,
            "disturbance_m_per_s": PUSH}


def funnel(design):
    return {"helper_gain": design["helper"], "decay_per_s": design["decay"],
            "drift_per_s": design["drift"]}


def basin():
    shape = INNER["shape"]
    radius = Q((Q(10**5) * root_above(1 / shape[0][0], 10**6)).__floor__() - 1, 10**5)
    peak = root_above(solve(shape, [Q(1), Q(0), Q(0)])[0], 10**4)
    statement = {
        "kind": "baseline_basin", "version": "2", "uncertainty": uncertainty(),
        "voltage_limit_m_per_s": LIMIT, "wall_clearance_m": GAP, "gain": BASE_GAIN,
        "basin_shape": shape,
        "claims": {"displacement_radius_m": radius, "peak_displacement_m": peak,
                   "residual_level": INNER["drift"] / INNER["decay"]}}
    return statement, funnel(INNER)


def bracket(name):
    growth, wall, push, safe, out = CASES[name]
    flow = Flow(growth, wall, push, BASE_GAIN)
    limit, row = ceiling(growth, wall, COIL, push)
    edges = (-ceiling(growth, wall, COIL, -push)[0], limit)
    end = TERMINAL[name]
    seed = Q((root_above(1 / end["shape"][0][0], 10**6) * 10**4).__floor__() - 1, 10**4)
    below = cover(lambda lo, hi: settle(flow, lo, hi, end["shape"]), safe, seed,
                  Q(1, 10**5))
    # A single failure bounds the connected interval of safe starts.
    # Do not infer monotonicity of eventual contact from the initial z.
    words = escape(flow, out, out, row, edges)
    if words is None:
        raise Unproved("escape start does not escape")
    above = [{"from_m": out, "to_m": out, "steps": words}]
    statement = {
        "kind": "bracket_" + name, "version": "2",
        "plant": {"growth_per_s": growth, "wall_time_s": wall, "coil_time_s": COIL,
                  "disturbance_m_per_s": push},
        "voltage_limit_m_per_s": LIMIT, "wall_clearance_m": GAP, "gain": BASE_GAIN,
        "claims": {"safe_m": safe, "escape_m": out, "escape_through_m": out, "relative_width": (out - safe) / out,
                   "voltage_ceiling_m": limit}}
    def duration(tile):
        return sum(Q(1, 2**int(word[1:])) for word in tile["steps"].split())

    statement["replay"] = {"safe_steps": sum(len(t["steps"].split()) for t in below),
                           "escape_steps": len(words.split()),
                           "tile_end_s": [duration(t) for t in below + above]}
    return statement, {"basin_shape": end["shape"], "basin": funnel(end),
                       "safe_cover": below, "escape_cover": above}


def upgrade():
    exponent, outer = 8, OUTER["shape"]
    slow = Flow(GROWTH_BOX[1], WALL_BOX[1], PUSH, RECOVERY_GAIN)
    fast = Flow(GROWTH_BOX[1], WALL_BOX[0], PUSH, RECOVERY_GAIN)
    worst, quick = slow.begin(SAFE_UPGRADE, SAFE_UPGRADE), fast.begin(SAFE_UPGRADE, SAFE_UPGRADE)
    faces, steps, previous = [], 0, None
    while True:
        after = slow.push_forward(worst, False, exponent, -slow.limit)
        quick = fast.push_forward(quick, False, exponent, -fast.limit)
        steps += 1
        w = (fast.hull(quick)[1][0], slow.hull(worst)[1][1])
        x = (slow.hull(after)[2][0], slow.hull(worst)[2][1])

        def inside(z, b):
            return all(quad(outer, (z, b, c)) < Q(9999, 10000) for c in x)

        def face(b):
            """Highest grid displacement inside at wall field b."""
            middle = -(outer[0][1] * b + outer[0][2] * x[0]) / outer[0][0]
            lo, hi = (middle * MESH).__round__(), MESH
            if not inside(Q(lo, MESH), b):
                raise Unproved("entry strip is empty at step " + str(steps))
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if inside(Q(mid, MESH), b) else (lo, mid)
            return Q(lo, MESH)
        ends = [face(b) for b in w]

        def edge(strip, b):
            (b0, b1), (z0, z1) = strip
            return z0 + (z1 - z0) * (b - b0) / (b1 - b0)
        if previous is None:
            depth = max(ends)
        else:
            shared = (previous[0][0], w[1])
            depth = max(max(edge((w, ends), b) - edge(previous, b) for b in shared), Q(0))
            depth = Q((depth * MESH).__floor__() + 1, MESH)
        if not all(inside(z - depth, b) for z, b in zip(ends, w)):
            raise Unproved("entry strips do not overlap at step " + str(steps))
        previous = (w, ends)
        faces.append([depth] + ends)
        worst = after
        if slow.hull(worst)[0][1] <= min(ends):
            break
        if steps > 200:
            raise Unproved("worst trajectory does not enter")
    limit, _ = ceiling(GROWTH_BOX[1], WALL_BOX[1], COIL, PUSH)
    escapes = {name: CASES[name][4] for name in ("adverse", "favorable", "nominal")}
    peak = root_above(solve(outer, [Q(1), Q(0), Q(0)])[0], 10**4)
    claims = {"safe_m": SAFE_UPGRADE, "peak_displacement_m": peak, "handover_by_s": Q(8),
              "voltage_ceiling_m": limit, "ceiling_fraction": SAFE_UPGRADE / limit}
    claims.update({"gain_over_" + k: SAFE_UPGRADE / v - 1 for k, v in escapes.items()})
    statement = {
        "kind": "recovery_upgrade", "version": "2", "uncertainty": uncertainty(),
        "voltage_limit_m_per_s": LIMIT, "wall_clearance_m": GAP, "baseline_gain": BASE_GAIN,
        "recovery_gain": RECOVERY_GAIN, "handover_shape": INNER["shape"],
        "capture_shape": outer,
        "baseline_escape_m": escapes, "claims": claims}
    statement["replay"] = {"entry_steps": steps, "entry_end_s": Q(steps, 2**exponent)}
    return statement, {"inner": funnel(INNER), "outer": funnel(OUTER),
                       "entry": {"step_exponent": Q(exponent), "faces": faces},
                       "settle_level": Q("107/10000")}


BUILDERS = {
    "linear_blindness": witness, "baseline_basin": basin, "recovery_upgrade": upgrade,
    "bracket_nominal": lambda: bracket("nominal"), "bracket_adverse": lambda: bracket("adverse"),
    "bracket_favorable": lambda: bracket("favorable")}


def main(names):
    if any(name not in BUILDERS for name in names):
        print("known certificates: " + " ".join(BUILDERS))
        return 2
    OUT.mkdir(exist_ok=True)
    for name in names or BUILDERS:
        statement, proof = (text(part) for part in BUILDERS[name]())
        law = "clipped_lqr"
        if name == "linear_blindness":
            law = "unlimited_vs_clipped_lqr"
        elif name == "recovery_upgrade":
            law = "full_then_capture_then_baseline"
        statement["scope"] = {"model": "continuous_shielded_pf", "policy": law,
                              "axis_w_m": "0", "axis_x_m": "0"}
        body = json.dumps(statement, sort_keys=True, separators=(",", ":"))
        doc = {"statement": statement, "proof": proof,
               "statement_sha256": hashlib.sha256(body.encode("ascii")).hexdigest()}
        path = OUT / (name + ".json")
        path.write_bytes((json.dumps(doc, sort_keys=True, indent=1) + "\n").encode("ascii"))
        print("wrote", path.name)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
