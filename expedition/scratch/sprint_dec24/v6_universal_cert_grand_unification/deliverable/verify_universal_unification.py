"""Exact cross-verification of seven domain certificates on the blood-continuum intermediate representation.

Every number is an integer or a Fraction. Each certificate is a small typed program with a box of states and
range claims. `ir_checker.py` is the unmodified checker of the compiler-verification study; this file feeds it
genuine and tampered certificates, replays concrete states exactly, and compares the programs, verdicts and
enclosures with the terms that the Lean kernel evaluates in `lean/UniversalCertUnification.lean`.

  python3 -I -B verify_universal_unification.py             run once, compare with receipt.json
  python3 -I -B verify_universal_unification.py --parity    run three interpreter modes, compare, write receipt.json
  python3 -I -B verify_universal_unification.py --emit-lean print the generated Lean section
"""
import copy
import hashlib
import importlib.util
import json
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER_SHA256 = "e60c82433d3c990ad4a1497100d417efa749e5a135aef1bec1e1aeb875a890de"
OPEN, CLOSE = "/-! GENERATED: programs begin -/", "/-! GENERATED: programs end -/"
FLOW = "FLOW"


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    path = HERE / "ir_checker.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() == CHECKER_SHA256, "ir_checker.py was modified")
    spec = importlib.util.spec_from_file_location("ir_checker", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# ------------------------------------------------------------------ programs
class Reg:
    """A register; operators append instructions to its block."""

    def __init__(self, block, name):
        self.block, self.name = block, name

    def _do(self, op, other, swap=False):
        a, b = self, self.block.lift(other)
        return self.block.emit(op, *((b.name, a.name) if swap else (a.name, b.name)))

    def __add__(self, o): return self._do("add", o)
    def __radd__(self, o): return self._do("add", o, True)
    def __sub__(self, o): return self._do("sub", o)
    def __rsub__(self, o): return self._do("sub", o, True)
    def __mul__(self, o): return self._do("mul", o)
    def __rmul__(self, o): return self._do("mul", o, True)
    def __truediv__(self, o): return self._do("div", o)
    def __neg__(self): return self.block.emit("neg", self.name)


class Block:
    def __init__(self, name, params, loop=False):
        self.id, self.params, self.loop, self.insts, self.term = name, params.split(), loop, [], ["ret", []]

    def regs(self): return [Reg(self, p) for p in self.params]
    def lift(self, v): return v if isinstance(v, Reg) else self.emit("const", str(F(v)))
    def input(self, lo, hi): return self.emit("input", str(F(lo)), str(F(hi)))

    def emit(self, op, *args):
        name = f"%{len(self.insts)}"
        self.insts.append([name, op, *args])
        return Reg(self, name)

    def jump(self, target, *regs): self.term = ["jump", [target, [r.name for r in regs]]]

    def branch_le(self, a, b, then, other):
        cond = self._le(a, b)
        self.term = ["branch", cond.name, [then[0], [r.name for r in then[1:]]], [other[0], [r.name for r in other[1:]]]]

    def _le(self, a, b):
        a, b = self.lift(a), self.lift(b)
        return self.emit("le", a.name, b.name)

    def json(self):
        return {"id": self.id, "loop": self.id if self.loop else None, "params": [[p, "R"] for p in self.params],
                "insts": copy.deepcopy(self.insts), "term": copy.deepcopy(self.term)}


def end(v): return v if v in ("inf", "-inf") else str(F(v))
def span(v): return [end(v[0]), end(v[1])] if isinstance(v, tuple) else [end(v), end(v)]


class Case:
    """A certificate: blocks, one box (and split) per block, and tagged claims.

    A claim is (tag, block, register, lo, hi, strict). `flow` names the obligation that every edge lands in
    the recorded boxes and that no division or trap is reached."""

    def __init__(self, name, domain, blocks, boxes, claims, flow, pre=None, splits=None):
        self.name, self.domain, self.blocks, self.boxes, self.claims, self.flow = name, domain, blocks, boxes, claims, flow
        self.pre = pre or boxes[0]
        self.splits = splits or [[1] * len(b.params) for b in blocks]

    def cert(self, claims=None):
        eye = lambda n: [[str(int(i == j)) for j in range(n)] for i in range(n)]
        ops = {i[1] for b in self.blocks for i in b.insts}
        states = {b.id: None if box is None else {"W": eye(len(b.params)), "Winv": eye(len(b.params)), "split": split,
                                                  "box": [span(v) for v in box]}
                  for b, box, split in zip(self.blocks, self.boxes, self.splits)}
        out = []
        for _, block, reg, lo, hi, strict in self.claims if claims is None else claims:
            c = {"type": "range", "block": block.id, "reg": reg.name, "strict": strict}
            c.update({k: end(v) for k, v in (("lo", lo), ("hi", hi)) if v is not None})
            out.append(c)
        return {"format": "blood-continuum-cert/1", "claims": out, "states": states, "program": {
            "kind": "map", "name": self.name, "blocks": [b.json() for b in self.blocks],
            "needs": sorted({"div": "div", "input": "nondet"}[o] for o in ops & {"div", "input"}),
            "pre": {"Winv": eye(len(self.pre)), "box": [span(v) for v in self.pre]}}}


def nonneg(tag, reg): return (tag, reg.block, reg, 0, None, False)
def positive(tag, reg): return (tag, reg.block, reg, 0, None, True)
def equals(tag, reg, v=0): return (tag, reg.block, reg, v, v, False)
def at_least(tag, reg, v): return (tag, reg.block, reg, v, None, False)
def at_most(tag, reg, v): return (tag, reg.block, reg, None, v, False)


def total(xs):
    out = xs[0]
    for x in xs[1:]:
        out = out + x
    return out


# ------------------------------------------------------------------ seven domains
def grid(name, state, point=True):
    """Storage decay of a saturated grid-forming inverter: Vdot <= -Q - loss n + leak n gives Vdot <= -rate V."""
    b = Block("decay", "V rate Q loss leak n Vdot")
    V, rate, Q, loss, leak, n, Vdot = b.regs()
    decay = rate * V
    s1 = -Q - loss * n + leak * n - Vdot
    s2, s3 = Q - decay, loss - leak
    margin = -decay - Vdot
    residual = margin - (s1 + s2 + n * s3)
    claims = [nonneg("GRID_STORAGE_SIGN", V), nonneg("GRID_SUPPLY_BALANCE", s1), nonneg("GRID_DECREASE_FORM", s2),
              nonneg("GRID_SECTOR_BUDGET", s3), nonneg("GRID_MULTIPLIER_SIGN", n), nonneg("GRID_DECAY_MARGIN", margin)]
    return Case(name, "grid", [b], [state], claims + [equals("GRID_IDENTITY", residual)] * point, "GRID_FLOW")


def grid_tube(name, damping):
    """Euler steps of the certified decay with extra damping chosen freely each step; the tube is [0, c]."""
    b = Block("tube", "V", loop=True)
    V, = b.regs()
    factor = 1 - F(1, 100) * (GRID_RATE + b.input(*damping))
    b.jump("tube", V * factor)
    return Case(name, "grid", [b], [[(0, GRID_TUBE)]],
                [nonneg("GRID_STORAGE_SIGN", V), at_most("GRID_TUBE_EDGE", V, GRID_TUBE)], "GRID_TUBE_LEFT")


GRID_RATE, GRID_TUBE = F(311, 1000), F(291, 5000)
GRID_LOSS, GRID_LEAK = F(20230553, 10**8), F(20084133, 10**8)      # tightest converter, rounded inwards


def grid_state(rate=GRID_RATE, leak=GRID_LEAK, n=F(1, 2)):
    supply = F(19, 1000)
    return [GRID_TUBE, rate, supply, GRID_LOSS, leak, n, -supply - (GRID_LOSS - leak) * n]


DIR = [(F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5)), (F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)), (F(4, 5), F(-3, 5))]
WEIGHT = [F(527, 2304)] * 2 + [F(625, 4608)] * 4
def trial(z): return ((4 * z * z - 1) / 3) ** 2


def lattice(name, volumes, modulus, point=True):
    """Six bar families in rational directions; six loading tests bound the isotropic modulus by a third of the volume."""
    b = Block("lattice", "v0 v1 v2 v3 v4 v5 E")
    *v, E = b.regs()
    slack = [total([v[i] * trial(x * p + y * q) for i, (p, q) in enumerate(DIR)]) - E for x, y in DIR]
    margin = total(v) * F(1, 3) - E
    claims = [nonneg("LATTICE_BAR_VOLUME", x) for x in v]
    claims += [nonneg(f"LATTICE_DIRECTION_{k}", s) for k, s in enumerate(slack)] + [nonneg("LATTICE_THIRD_BOUND", margin)]
    if point:
        claims.append(equals("LATTICE_IDENTITY", margin - total([s * w for s, w in zip(slack, WEIGHT)])))
    return Case(name, "lattice", [b], [volumes + [modulus]], claims, "LATTICE_FLOW")


def ledger(name, state, point=True):
    """Work ledger of a desalination plant: motor and recovery efficiencies at most one, losses nonnegative."""
    b = Block("ledger", "W X G p e")
    W, X, G, p, e = b.regs()
    hydraulic = p * W + e * X
    loss, pump, recovery, margin = hydraulic - X - G, 1 - p, 1 - e, W - G
    claims = [nonneg("DESAL_WORK_SIGN", W), nonneg("DESAL_RECOVERED_SIGN", X), nonneg("DESAL_PUMP_EFFICIENCY", pump),
              nonneg("DESAL_RECOVERY_EFFICIENCY", recovery), nonneg("DESAL_LOSS_LEDGER", loss), nonneg("DESAL_SECOND_LAW", margin)]
    if point:
        claims.append(equals("DESAL_IDENTITY", margin - (pump * W + recovery * X + loss)))
    return Case(name, "desalination", [b], [state], claims, "DESAL_FLOW")


def area(name, state, point=True):
    """Least membrane area for a separation target: 4 R G <= P^2 A."""
    b = Block("area", "P R A G X")
    P, R, A, G, X = b.regs()
    lift = P * X * A
    room = lift - (G * A + R * X * X)
    gap = 2 * R * X - P * A
    square, margin = gap * gap, P * P * A - 4 * R * G
    claims = [positive("DESAL_AREA_SIGN", A), positive("DESAL_RESISTANCE_SIGN", R), nonneg("DESAL_FLUX_FEASIBLE", room),
              nonneg("DESAL_SQUARE", square), nonneg("DESAL_AREA_FLOOR", margin)]
    if point:
        claims.append(equals("DESAL_AREA_IDENTITY", A * margin - (square + 4 * R * room)))
    return Case(name, "desalination", [b], [state], claims, "DESAL_FLOW")


DESAL_WORK, DESAL_MIN = F(32432048, 10**7), F(18310336, 10**7)
DESAL_PUMP = 1 - F(4602553, 10**7) / DESAL_WORK                    # pump loss over total electric work
DESAL_BACK = F(6319552, 10**7)                                     # recovered work, recovery loss 0.0252782 at 96%


def plate(name, state, point=True):
    """Weak duality for a compressed electrolyte plate: weights price the depths, force balance prices the skins."""
    b = Block("plate", "mass load comp kernel limit sup")
    m, load, c, h, lim, sup = b.regs()
    crack, kern = lim - (load - h * c), sup - m * h
    margin = lim * m + sup * c - m * load
    claims = [nonneg("BATTERY_WEIGHT_SIGN", m), nonneg("BATTERY_COMPRESSION_SIGN", c), nonneg("BATTERY_DEPTH_LIMIT", crack),
              nonneg("BATTERY_KERNEL_SUPREMUM", kern), nonneg("BATTERY_FORCE_BUDGET", margin)]
    if point:
        claims.append(equals("BATTERY_IDENTITY", margin - (m * crack + c * kern)))
    return Case(name, "battery", [b], [state], claims, "BATTERY_FLOW")


MASS, SUP, FORCE = F(15796273, 10**5), F(76938, 10**6) * F(10003, 10000), F(7536)
def plate_state(load, sup=SUP): return [MASS, load / MASS, FORCE, SUP / MASS, F(9, 10), sup]
LOAD_REACHED, LOAD_CEILING = F(71385254, 10**5), F(72278122, 10**5)   # at 81.93 and 83.54 A/m^2


def pulse(name, state, long_duty, point=True, split=None):
    """Fast two-level wave: the peak falls iff ((1+z)^3-1)(1-r)(1-2D)/D < 3; at D >= 1/2 the full reserve 3 stays."""
    b = Block("pulse", "D r z")
    D, r, z = b.regs()
    u = 1 + z
    rule = (u * u * u - 1) * ((1 - r) * (1 - 2 * D) / D)
    margin, off = 3 - rule, 1 - r
    claims = [positive("BATTERY_DUTY_SIGN", D), nonneg("BATTERY_OFF_RATIO", off), nonneg("BATTERY_OHMIC_RATIO", z)]
    if long_duty:
        half, price = 2 * D - 1, z * (3 + 3 * z + z * z) * off
        claims += [nonneg("BATTERY_HALF_DUTY", half), at_least("BATTERY_PULSE_RESERVE", margin, 3)]
        if point:
            claims.append(equals("BATTERY_PULSE_IDENTITY", D * (margin - 3) - price * half))
    else:
        claims.append(positive("BATTERY_PULSE_SIGN", margin))
    return Case(name, "battery", [b], [state], claims, "BATTERY_FLOW", splits=[split] if split else None)


def derate(name, repaired=True):
    """A guard on the force budget, on the secant through the two recorded currents, with a fallback current."""
    j1, j2 = F(8193, 100), F(8354, 100)
    room1, room2 = MASS * F(9, 10) + SUP * FORCE - LOAD_REACHED, MASS * F(9, 10) + SUP * FORCE - LOAD_CEILING
    slope = (room1 - room2) / (j2 - j1)
    edge = j1 + room1 / slope                                      # current at which the budget is exactly spent
    ask, run, cut = Block("ask", "j"), Block("run", "j"), Block("cut", "j")
    room = lambda b: room1 - slope * (b.regs()[0] - j1)
    r0, r1 = room(ask), room(run)
    ask.branch_le(0, r0, ("run", ask.regs()[0]), ("cut", ask.regs()[0]))
    cut.jump("run", cut.lift(j1) if repaired else cut.regs()[0])
    return Case(name, "battery", [ask, run, cut], [[(0, j2)], [(0, edge)], [(edge, j2)]],
                [nonneg("BATTERY_FORCE_BUDGET", r1)], "BATTERY_GUARD_BYPASSED")


def volcano(name, state, tie=None):
    """Two-state catalytic cycle at fixed product of forward rates: equal rates are best."""
    b = Block("volcano", "a b c d k" if tie is None else "a c d k")
    if tie is None:
        a, bb, c, d, k = b.regs()
    else:
        a, c, d, k = b.regs()
        bb = k * k / a
    drive, kk = k * k - c * d, k * k
    s0, s1 = k + k + c + d, a + bb + c + d
    scale, gap = s0 * s1 * (a + bb + 2 * k), a - bb
    square = gap * gap
    margin = drive / s0 - (a * bb - c * d) / s1
    claims = [positive("CATALYSIS_RATE_SIGN", a), positive("CATALYSIS_RATE_SIGN", bb), nonneg("CATALYSIS_RATE_SIGN", c),
              nonneg("CATALYSIS_RATE_SIGN", d), positive("CATALYSIS_SCALE", scale), nonneg("CATALYSIS_NET_DRIVE", drive),
              nonneg("CATALYSIS_SQUARE", square)]
    if tie is None:
        claims += [equals("CATALYSIS_PRODUCT_TIE", a * bb - kk), nonneg("CATALYSIS_VOLCANO", margin),
                   equals("CATALYSIS_IDENTITY", scale * margin - drive * square)]
    return Case(name, "catalysis", [b], [state], claims, "CATALYSIS_FLOW")


def quasistatic(name, state):
    """Time shares of steady rates stay under the static cap."""
    b = Block("average", "w0 w1 j0 j1 cap")
    w0, w1, j0, j1, cap = b.regs()
    s0, s1, margin = cap - j0, cap - j1, cap - (w0 * j0 + w1 * j1)
    return Case(name, "catalysis", [b], [state], [
        nonneg("CATALYSIS_SHARE_SIGN", w0), nonneg("CATALYSIS_SHARE_SIGN", w1), equals("CATALYSIS_SHARE_TOTAL", w0 + w1, 1),
        nonneg("CATALYSIS_STATIC_CAP", s0), nonneg("CATALYSIS_STATIC_CAP", s1), nonneg("CATALYSIS_MIXTURE", margin),
        equals("CATALYSIS_MIXTURE_IDENTITY", margin - (w0 * s0 + w1 * s1))], "CATALYSIS_FLOW")


CATHODIC, SLOW, FAIR = F(15925796876, 10**11), F(54135121612, 10**14), F(103664678251, 10**13)
CAP, PULSED = F(10367504472, 10**12), F(60695651278, 10**12)


def blend(name, state, point=True, split=None):
    """Two seeded species: the detachment window of a blend lies between its parents."""
    b = Block("blend", "w A B A1 B1 rho")
    w, A, B, A1, B1, rho = b.regs()
    w1 = 1 - w
    capacity = w * A1 + w1 * B1
    s0, s1, margin = rho * A1 - A, rho * B1 - B, rho - (w * A + w1 * B) / capacity
    claims = [nonneg("DIVERTOR_SHARE", w), nonneg("DIVERTOR_SHARE", w1), positive("DIVERTOR_CAPACITY", A1), positive("DIVERTOR_CAPACITY", B1),
              positive("DIVERTOR_CAPACITY", capacity), nonneg("DIVERTOR_FIRST_PARENT", s0),
              nonneg("DIVERTOR_SECOND_PARENT", s1), nonneg("DIVERTOR_HULL", margin)]
    if point:
        claims.append(equals("DIVERTOR_IDENTITY", capacity * margin - (w * s0 + w1 * s1)))
    return Case(name, "divertor", [b], [state], claims, "DIVERTOR_FLOW", splits=[split] if split else None)


# capacities 1/f at the target threshold and at the X-point, total flux expansion 2, in units of each species' f at expansion 1
NITROGEN = (F(27905, 11628), F(27905, 37975))
NEON = (F(78797, 38046), F(78797, 100770))
RHO = NITROGEN[0] / NITROGEN[1]


def blend_state(w=F(1, 2), rho=RHO): return [w, NITROGEN[0], NEON[0], NITROGEN[1], NEON[1], rho]


def fold(name, height, one_rule=False):
    """Seventh power of the front requirement: it rises along the leg and falls above the X-point."""
    b = Block("fold", "y")
    y, = b.regs()
    leg0 = b.lift(F(1, 2)**14 / F(11, 8)**4)
    t = 1 - y
    square = t * t
    rise, fall = 1 - leg0, 1 - square * square * square
    return Case(name, "divertor", [b], [[height]], [
        positive("DIVERTOR_LEG_RISE", rise),
        positive("DIVERTOR_FOLD", -fall if one_rule else fall)], "DIVERTOR_FLOW")


def metriplectic(name, state):
    """Oscillator with friction and heat bath: M = [[m11, m12], [m12, m22]] on momentum and entropy, E = (q, p, 1)."""
    b = Block("generic", "q p m11 m12 m22")
    q, p, m11, m12, m22 = b.regs()
    force = -q + m12
    return Case(name, "generic", [b], [state], [
        nonneg("GENERIC_MOBILITY", m11), nonneg("GENERIC_MOBILITY", m22), nonneg("GENERIC_MOBILITY", m11 * m22 - m12 * m12),
        equals("GENERIC_DEGENERACY", m11 * p + m12), equals("GENERIC_DEGENERACY", m12 * p + m22),
        equals("GENERIC_FIRST_LAW", q * p + p * force + m22), nonneg("GENERIC_SECOND_LAW", m22)], "GENERIC_FLOW")


def friction(gamma, q, p): return [F(q), F(p), F(gamma), -F(gamma) * p, F(gamma) * p * p]


def reversible(name, velocity, energy, entropy):
    """Motion without production needs energy and entropy gradients that are not parallel."""
    b = Block("reach", "f0 f1 f2 e0 e1 e2 s0 s1 s2")
    r = b.regs()
    dot = lambda x, y: total([a * c for a, c in zip(x, y)])
    f, e, s = r[:3], r[3:6], r[6:]
    cross = dot(e, s)
    return Case(name, "generic", [b], [[F(x) for x in velocity + energy + entropy]], [
        equals("GENERIC_FIRST_LAW", dot(f, e)), nonneg("GENERIC_SECOND_LAW", dot(f, s)),
        positive("GENERIC_SKEW_GAP", dot(e, e) * dot(s, s) - cross * cross)], "GENERIC_FLOW")


def entropy_clock(name, gamma):
    """Entropy of the oscillator bath, step after step, for any friction in range and any momentum."""
    b = Block("clock", "S", loop=True)
    S, = b.regs()
    g, p = b.input(*gamma), b.input(-2, 2)
    production = g * (p * p)
    b.jump("clock", S + production)
    return Case(name, "generic", [b], [[(0, "inf")]],
                [nonneg("GENERIC_SECOND_LAW", production), nonneg("GENERIC_ENTROPY_FLOOR", S)],
                "GENERIC_ENTROPY_FELL", pre=[0])


UNIT_BARS = [w / 10 for w in WEIGHT]


def around(v, down, up): return (v * F(down), v * F(up))


def genuine():
    g = grid_state()
    volcanic = [F(4), F(1), F(1, 4), F(1, 2), F(2)]
    return [
        grid("gridWitness", g),
        grid("gridBox", [(0, GRID_TUBE), GRID_RATE, (F(19, 1000), F(1, 50)), GRID_LOSS, GRID_LEAK, (0, 10), (-1, F(-1, 25))], False),
        grid_tube("gridTube", (0, 10)),
        lattice("latticeWitness", UNIT_BARS, F(1, 30)),
        lattice("latticeBox", [around(v, "19/20", "21/20") for v in UNIT_BARS], (0, F(47, 1500)), False),
        ledger("ledgerWitness", [DESAL_WORK, DESAL_BACK, DESAL_MIN, DESAL_PUMP, F(24, 25)]),
        ledger("ledgerBox", [(F(16, 5), F(33, 10)), (F(3, 5), F(7, 10)), (F(18, 10), F(19, 10)), (F(17, 20), 1), (F(24, 25), 1)], False),
        area("areaWitness", [1, F(1, 4), 1, F(7396527624, 10**10), 2]),
        area("areaBox", [1, F(1, 4), 1, (F(48, 100), F(74, 100)), (F(19, 10), F(21, 10))], False),
        plate("plateWitness", plate_state(LOAD_REACHED)),
        plate("plateBox", [MASS, (4, LOAD_REACHED / MASS), (FORCE, 7600), SUP / MASS, F(9, 10), SUP], False),
        pulse("pulseShort", [F(1, 10), F(-1, 2), F(487096, 10**7)], False),
        pulse("pulseShortBox", [(F(1, 10), F(1, 5)), (F(-1, 2), 0), (F(1, 25), F(3, 50))], False, False, [2, 1, 1]),
        pulse("pulseLong", [F(4, 5), -3, F(60887, 10**5)], True),
        pulse("pulseLongBox", [(F(1, 2), F(19, 20)), (-10, 0), (F(1, 25), F(61, 100))], True, False),
        derate("derateGuard"),
        volcano("volcanoWitness", volcanic),
        volcano("volcanoBox", [(1, 4), (0, 1), (0, 1), (F(3, 2), F(5, 2))], tie=True),
        quasistatic("averageWitness", [CATHODIC, 1 - CATHODIC, SLOW, FAIR, CAP]),
        blend("blendWitness", blend_state()),
        blend("blendBox", [(0, 1), around(NITROGEN[0], "99/100", 1), around(NEON[0], "99/100", 1), around(NITROGEN[1], 1, "101/100"),
                           around(NEON[1], 1, "101/100"), F(33, 10)], False, [4, 1, 1, 1, 1, 1]),
        fold("foldBox", (F(1, 100), 1)),
        metriplectic("frictionWitness", friction(F(1, 3), 1, 2)),
        reversible("reversibleWitness", [2, -1, 0], [1, 2, 1], [0, 0, 1]),
        entropy_clock("entropyClock", (0, 2)),
    ]


def tampered():
    """(case, what was changed, tags that must fail and no others, a state of the recorded box that proves it false)."""
    bars, neon = UNIT_BARS, NEON[0] / NEON[1]
    six = [f"LATTICE_DIRECTION_{k}" for k in range(6)]
    box = lambda c: [v[0] if isinstance(v, tuple) else v for v in c.boxes[0]]
    out = []

    def add(case, change, tags, state=None): out.append((case, change, tags, state or box(case)))
    add(grid("gridLeakAboveLoss", grid_state(leak=F(1, 4))), "leakage raised above the sector loss", ["GRID_SECTOR_BUDGET", "GRID_DECAY_MARGIN"])
    add(grid("gridRateInflated", grid_state(rate=F(342, 1000))), "decay rate raised by ten per cent", ["GRID_DECREASE_FORM", "GRID_DECAY_MARGIN"])
    add(grid("gridNegativeMultiplier", grid_state(n=F(-1))), "saturation multiplier made negative", ["GRID_MULTIPLIER_SIGN", "GRID_DECAY_MARGIN"])
    add(grid("gridTubeWidened", [(0, F(1, 10)), GRID_RATE, (F(19, 1000), F(1, 50)), GRID_LOSS, GRID_LEAK, (0, 10), (-1, F(-1, 25))], False),
        "box extended past the certified tube", ["GRID_DECREASE_FORM"], [F(1, 10), GRID_RATE, F(19, 1000), GRID_LOSS, GRID_LEAK, 0, F(-1, 25)])
    add(grid_tube("gridNegativeDamping", (-1, 10)), "damping allowed to turn negative", [FLOW], [GRID_TUBE])

    add(lattice("latticeStiffnessForModulus", bars, F(3, 80)), "3r/8 entered where Young's modulus r/3 belongs", six + ["LATTICE_THIRD_BOUND"])
    add(lattice("latticeTwoAxes", [F(1, 20)] * 2 + [F(0)] * 4, F(1, 30)), "all volume on two axes, isotropic value kept", six[2:])
    add(lattice("latticeNegativeBar", [F(1, 10), F(1, 10), F(-1, 10), F(0), F(0), F(0)], F(1, 30)), "one bar family with negative volume",
        ["LATTICE_BAR_VOLUME", six[2], six[3], six[4], six[5]])
    add(lattice("latticeBoxTooHigh", [around(v, "19/20", "21/20") for v in bars], (0, F(1, 30)), False), "modulus range raised to the unperturbed bound",
        six + ["LATTICE_THIRD_BOUND"], [v * F(19, 20) for v in bars] + [F(1, 30)])

    add(ledger("ledgerPerpetual", [F(9, 5), DESAL_BACK, DESAL_MIN, DESAL_PUMP, F(24, 25)]), "work below the reversible minimum", ["DESAL_LOSS_LEDGER", "DESAL_SECOND_LAW"])
    add(ledger("ledgerPumpGain", [DESAL_WORK, DESAL_BACK, DESAL_MIN, F(21, 20), F(24, 25)]), "pump efficiency above one", ["DESAL_PUMP_EFFICIENCY"])
    add(ledger("ledgerRecoveryGain", [DESAL_WORK, DESAL_BACK, DESAL_MIN, DESAL_PUMP, F(51, 50)]), "pressure recovery above one", ["DESAL_RECOVERY_EFFICIENCY"])
    add(ledger("ledgerHiddenLoss", [F(2), DESAL_BACK, DESAL_MIN, DESAL_PUMP, F(24, 25)]), "work above the minimum but below its own losses", ["DESAL_LOSS_LEDGER"])
    add(area("areaTooSmall", [1, F(1, 4), F(7, 10), F(7396527624, 10**10), F(7, 5)]), "membrane area cut by thirty per cent", ["DESAL_FLUX_FEASIBLE", "DESAL_AREA_FLOOR"])

    add(plate("plateCeilingCurrent", plate_state(LOAD_CEILING)), "load of the current ceiling", ["BATTERY_DEPTH_LIMIT", "BATTERY_FORCE_BUDGET"])
    add(plate("plateSupremumCut", plate_state(LOAD_REACHED, SUP * F(99, 100))), "kernel supremum understated by one per cent", ["BATTERY_KERNEL_SUPREMUM"])
    add(pulse("pulseGarnet", [F(1, 10), F(-1, 2), F(60887, 10**5)], False), "garnet wave filed under the argyrodite sign", ["BATTERY_PULSE_SIGN"])
    add(pulse("pulseShortAsLong", [F(2, 5), 0, F(60887, 10**5)], True), "duty below one half filed as long duty", ["BATTERY_HALF_DUTY", "BATTERY_PULSE_RESERVE"])
    add(derate("derateBypassed", False), "fallback removed behind the guard", [FLOW], [F(8354, 100)])

    add(volcano("volcanoAveraged", [F(5, 2), F(5, 2), F(1, 4), F(1, 2), F(2)]), "rates averaged as fast switching does",
        ["CATALYSIS_PRODUCT_TIE", "CATALYSIS_VOLCANO", "CATALYSIS_IDENTITY"])
    add(volcano("volcanoReversed", [F(4), F(1), F(3), F(2), F(2)]), "reverse product above the forward product", ["CATALYSIS_NET_DRIVE", "CATALYSIS_VOLCANO"])
    add(quasistatic("averagePulsed", [CATHODIC, 1 - CATHODIC, PULSED, PULSED, CAP]), "pulsed rate filed as an average of static rates", ["CATALYSIS_STATIC_CAP", "CATALYSIS_MIXTURE"])
    add(quasistatic("averageOvertime", [F(1, 5), F(9, 10), SLOW, FAIR, CAP]), "time shares add up to more than one", ["CATALYSIS_SHARE_TOTAL", "CATALYSIS_MIXTURE_IDENTITY"])

    add(blend("blendSynergy", blend_state(rho=neon)), "blend held to the window of the weaker parent", ["DIVERTOR_FIRST_PARENT", "DIVERTOR_HULL"])
    add(blend("blendOvershare", blend_state(w=F(6, 5))), "share of one species above one", ["DIVERTOR_SHARE", "DIVERTOR_HULL"])
    add(blend("blendNegativeCapacity", [F(1, 2), NITROGEN[0], NEON[0], NITROGEN[1], F(-9, 10), RHO]), "negative capacity at the X-point",
        ["DIVERTOR_CAPACITY", "DIVERTOR_SECOND_PARENT"])
    add(fold("foldOneRule", (F(1, 100), 1), True), "one increasing rule along the whole field line", ["DIVERTOR_FOLD"])

    add(metriplectic("frictionNoHeat", [F(1), F(2), F(1, 3), F(0), F(0)]), "friction without the returned heat", ["GENERIC_DEGENERACY"])
    add(metriplectic("frictionNegative", friction(-1, 1, 2)), "negative friction", ["GENERIC_MOBILITY", "GENERIC_SECOND_LAW"])
    add(reversible("reversedOscillator", [-2, 3, -4], [1, 2, 1], [0, 0, 1]), "damped oscillator run backwards", ["GENERIC_SECOND_LAW"])
    add(reversible("alignedGradients", [2, -1, 0], [1, 2, 1], [1, 2, 1]), "steady motion with parallel gradients", ["GENERIC_SKEW_GAP"])
    add(entropy_clock("entropyLeak", (F(-1, 10), 2)), "friction range that includes a negative value", [FLOW], [0])
    return out


# ------------------------------------------------------------------ exact replay
def step_block(block, state, pick):
    """Concrete semantics of one block. `pick` chooses the value of each input."""
    env = dict(zip(block.params, state))
    for dst, op, *a in block.insts:
        if op == "const":
            env[dst] = F(a[0])
        elif op == "input":
            env[dst] = pick(F(a[0]), F(a[1]))
        else:
            x = env[a[0]]
            y = env[a[1]] if len(a) > 1 else None
            require(op != "div" or y != 0, "division by zero in a concrete run")
            env[dst] = (-x if op == "neg" else x + y if op == "add" else x - y if op == "sub" else x * y if op == "mul" else
                        x / y if op == "div" else x <= y)
    return env


def holds(claim, env):
    _, _, reg, lo, hi, strict = claim
    v = env[reg.name]
    return (lo is None or (v > lo if strict else v >= lo)) and (hi is None or (v < hi if strict else v <= hi))


def successor(case, block, env):
    t = block.term
    edge = t[1] if t[0] == "jump" else (t[2] if env[t[1]] else t[3]) if t[0] == "branch" else None
    if edge is None:
        return None
    return next(b for b in case.blocks if b.id == edge[0]), [env[a] for a in edge[1]]


def in_box(state, box):
    return all((lo == "-inf" or lo <= v) and (hi == "inf" or v <= hi)
               for v, (lo, hi) in zip(state, (x if isinstance(x, tuple) else (x, x) for x in box)))


def refute(case, state, tags):
    """Show with one concrete run that the predicted tags are false statements, not lost precision."""
    broken = set()
    for pick in (lambda lo, hi: lo, lambda lo, hi: hi):
        block, here = case.blocks[0], [F(v) for v in state]
        require(in_box(here, case.pre) or in_box(here, case.boxes[0]), case.name + ": the refuting state is outside the box")
        for _ in range(3):
            env = step_block(block, here, pick)
            broken |= {c[0] for c in case.claims if c[1] is block and not holds(c, env)}
            nxt = successor(case, block, env)
            if nxt is None:
                break
            block, here = nxt
            if not in_box(here, case.boxes[case.blocks.index(block)]):
                broken.add(FLOW)
                break
    if tags == [FLOW]:
        require(FLOW in broken, case.name + ": no concrete run leaves the recorded boxes")
        return
    require(set(tags) <= broken, f"{case.name}: {sorted(set(tags) - broken)} not refuted by the concrete state")


class Stream:
    """Deterministic rational choices from SHA-256."""

    def __init__(self, seed): self.seed, self.count = seed, 0

    def between(self, lo, hi):
        self.count += 1
        k = int.from_bytes(hashlib.sha256(f"{self.seed}/{self.count}".encode()).digest()[:4], "big") % 25
        return F(lo) + (F(hi) - F(lo)) * F(k, 24)


def replay(case, enclosure, runs):
    """Concrete runs of a genuine certificate: claims, recorded boxes and enclosures must contain every one."""
    rnd, checked = Stream(case.name), 0
    for _ in range(runs):
        for index, box in enumerate(case.boxes):
            block = case.blocks[index]
            here = [v if not isinstance(v, tuple) else rnd.between(v[0], 50 if v[1] == "inf" else v[1]) for v in box]
            env = step_block(block, [F(v) for v in here], rnd.between)
            for c, (lo, hi) in zip(case.claims, enclosure):
                if c[1] is block:
                    v = env[c[2].name]
                    require(holds(c, env) and (lo is None or lo <= v) and (hi is None or v <= hi), f"{case.name}: {c[0]} fails in a concrete run")
                    checked += 1
            nxt = successor(case, block, env)
            if nxt:
                require(in_box(nxt[1], case.boxes[case.blocks.index(nxt[0])]), case.name + ": a concrete run left the recorded boxes")
                checked += 1
    return checked


# ------------------------------------------------------------------ the checker's view
def verdict(ir, case, claims=None):
    return ir.verdict(json.dumps(case.cert(claims)))


def faults(ir, case):
    """Tags of failed obligations: the flow alone, then each claim alone, all through the checker's entry point."""
    ok, info = verdict(ir, case, [])
    require(ok or "malformed" not in str(info), f"{case.name}: {info}")
    if not ok:
        return [FLOW], [0]
    bad = [i for i, c in enumerate(case.claims) if not verdict(ir, case, [c])[0]]
    return list(dict.fromkeys(case.claims[i][0] for i in bad)), [i + 1 for i in bad]


def enclosures(ir, case):
    """Range the checker computes for the register of each claim, over all cells."""
    out, cert = [], case.cert()
    for _, block, reg, *_ in case.claims:
        b = next(x for x in cert["program"]["blocks"] if x["id"] == block.id)
        st = ir.state(cert["states"][block.id], len(block.params))
        got = [env[reg.name][:2] for env, _ in ir.envs(b, st)]
        out.append(tuple(None if any(g[s] is None for g in got) else pick(g[s] for g in got) for s, pick in ((0, min), (1, max))))
    return out


# ------------------------------------------------------------------ Lean terms
def lean_q(v):
    v = F(v)
    return str(v) if v >= 0 else f"({v})"


def lean_end(v): return "none" if v in (None, "inf", "-inf") else f"some {F(v)}" if F(v) >= 0 and F(v).denominator == 1 else f"some ({F(v)})"
def lean_pair(v): return "(" + ", ".join(lean_end(x) for x in (v if isinstance(v, tuple) else (v, v))) + ")"


def wrap(items, pad):
    """Comma-separated items in lines of about a hundred characters."""
    lines = [""]
    for i, item in enumerate(items):
        piece = item + ("," if i + 1 < len(items) else "")
        if lines[-1] and len(pad) + len(lines[-1]) + len(piece) > 104:
            lines.append("")
        lines[-1] += (" " if lines[-1] else "") + piece
    return ("\n" + pad).join(lines)


def lean_cert(case):
    blocks, places = [], {}
    order = {b.id: i for i, b in enumerate(case.blocks)}
    for b in case.blocks:
        at, code, compare = {p: i for i, p in enumerate(b.params)}, [], None
        for dst, op, *a in b.insts:
            if op == "le":
                compare = [at[x] for x in a]                       # the model keeps comparisons in the terminator
                continue
            at[dst] = len(at)
            code.append(f".{op} " + " ".join(f"({x})" if "/" in x or "-" in x else x for x in a) if op in ("const", "input")
                        else f".{op} " + " ".join(str(at[x]) for x in a))
        places[b.id] = at
        edge = lambda e: f"({order[e[0]]}, [{', '.join(str(at[x]) for x in e[1])}])"
        t = b.term
        out = (f"[⟨none, {order[t[1][0]]}, [{', '.join(str(at[x]) for x in t[1][1])}]⟩]" if t[0] == "jump" else
               f"branch false {compare[0]} {compare[1]} {edge(t[2])} {edge(t[3])}" if t[0] == "branch" else "[]")
        blocks.append((code, out))
    claims = [f"⟨{order[blk.id]}, {places[blk.id][reg.name]}, {lean_end(lo)}, {lean_end(hi)}, {str(strict).lower()}⟩"
              for _, blk, reg, lo, hi, strict in case.claims]
    simple = len(blocks) == 1 and blocks[0][1] == "[]" and case.pre is case.boxes[0]
    if simple and not any(isinstance(v, tuple) for v in case.boxes[0]):
        return (f"def {case.name} : Cert := witness\n  [{wrap(blocks[0][0], '   ')}]\n"
                f"  [{wrap([lean_q(v) for v in case.boxes[0]], '   ')}]\n  [{wrap(claims, '   ')}]")
    text = ",\n    ".join(f"⟨[{wrap(code, '      ')}], {out}, false⟩" for code, out in blocks)
    states = ",\n    ".join("none" if box is None else f"some ([{wrap([lean_pair(v) for v in box], '      ')}], {split})"
                            for box, split in zip(case.boxes, case.splits))
    return (f"def {case.name} : Cert where\n  blocks := [{text}]\n  pre := [{wrap([lean_pair(v) for v in case.pre], '    ')}]\n"
            f"  states := [{states}]\n  claims := [{wrap(claims, '    ')}]")


def lean_section(good, bad):
    out = [OPEN]
    for case, bounds in good:
        body = wrap([lean_pair(b) for b in bounds], "   ")
        out += [lean_cert(case), f"theorem {case.name}_accepted : check {case.name} = true := by decide +kernel",
                f"theorem {case.name}_enclosures : enclosures {case.name} =\n  [{body}] := by decide +kernel", ""]
    for case, change, indices in bad:
        out += [f"/-- Tampered: {change}. -/", lean_cert(case),
                f"theorem {case.name}_faults : faults {case.name} = {indices} := by decide +kernel", ""]
    return "\n".join(out + [CLOSE])


# ------------------------------------------------------------------ composition under a shared budget
def composition():
    """Metatheorem A on the sector room of the three converters of the grid record. The costs per unit of shared
    leakage and the budget are illustrative; the balanced split is exact and best."""
    room = [F(637221, 10**7), F(14642, 10**7), F(368621, 10**7)]
    cost, budget = [F(1), F(3, 2), F(2)], F(2, 25)
    conductance = sum(1 / c for c in cost)
    best = (sum(r / c for r, c in zip(room, cost)) - budget) / conductance
    share = [(r - best) / c for r, c in zip(room, cost)]
    require(sum(share) == budget and min(share) >= 0, "balanced split does not spend the budget")
    ceiling = sum(r / c for r, c in zip(room, cost))               # largest budget with a nonnegative common margin
    require(0 < best <= min(room) and budget < ceiling, "budget outside the range of the example")
    require(all(r - c * s == best for r, c, s in zip(room, cost, share)), "balanced margins differ")
    tried = 0
    for i in range(41):
        for j in range(41 - i):
            split = [budget * F(i, 40), budget * F(j, 40), budget * F(40 - i - j, 40)]
            margins = [r - c * s for r, c, s in zip(room, cost, split)]
            require(sum((m - best) / c for m, c in zip(margins, cost)) == 0, "weighted excess is not zero")
            require(min(margins) <= best, "a split beats the transferred margin")
            tried += 1
    return {"budget": str(budget), "budget_ceiling": str(ceiling), "transferred_margin": str(best), "balanced_shares": [str(s) for s in share], "splits_tried": tried}


def build():
    ir = load_checker()
    good, bad, table, samples = [], [], [], 0
    for case in genuine():
        ok, info = verdict(ir, case)
        require(ok and info == len(case.claims), f"{case.name} rejected: {info}")
        require(faults(ir, case) == ([], []), case.name + ": a claim fails on its own")
        bounds = enclosures(ir, case)
        samples += replay(case, bounds, 40)
        good.append((case, bounds))
        table.append({"certificate": case.name, "domain": case.domain, "claims": len(case.claims), "verdict": "accepted"})
    controls = []
    for case, change, expected, state in tampered():
        ok, _ = verdict(ir, case)
        require(not ok, case.name + ": tampered certificate accepted")
        seen, indices = faults(ir, case)
        require(sorted(seen) == sorted(expected), f"{case.name}: predicted {expected}, observed {seen}")
        refute(case, state, expected)
        bad.append((case, change, indices))
        tags = [case.flow if t == FLOW else t for t in expected]
        controls.append({"certificate": case.name, "domain": case.domain, "change": change, "verdict": "rejected", "tags": tags})
    require(len({c[0].name for c in good} | {c[0].name for c in bad}) == len(good) + len(bad), "duplicate names")
    per = {}
    for row, key in [(r, "accepted") for r in table] + [(r, "rejected") for r in controls]:
        per.setdefault(row["domain"], {"accepted": 0, "rejected": 0})[key] += 1
    require(len(per) == 7 and all(v["accepted"] >= 1 and v["rejected"] >= 3 for v in per.values()), "domain coverage")
    return good, bad, {
        "arithmetic": "integers and fractions only", "checker_sha256": CHECKER_SHA256, "domains": per, "genuine": table,
        "tampered": controls, "genuine_accepted": len(table), "tampered_rejected": len(controls),
        "claims_proved": sum(r["claims"] for r in table), "concrete_checks": samples, "composition": composition()}


def main(argv):
    if argv == ["--parity"]:
        modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
        jobs = [subprocess.Popen([sys.executable, *m, str(Path(__file__).resolve()), "--print"], stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE) for m in modes]
        done = [(p.communicate(), p.returncode) for p in jobs]
        for m, ((_, err), code) in zip(modes, done):
            require(code == 0 and err == b"", f"{' '.join(m)} failed: {err.decode()[-400:]}")
        require(len({out for (out, _), _ in done}) == 1, "receipts differ between modes")
        (HERE / "receipt.json").write_bytes(done[0][0][0])
        print("three modes agree byte for byte, receipt.json written, sha256 " + hashlib.sha256(done[0][0][0]).hexdigest())
        return
    require(argv in ([], ["--print"], ["--emit-lean"]), "unknown option")
    good, bad, receipt = build()
    section = lean_section(good, bad)
    if argv == ["--emit-lean"]:
        print(section)
        return
    text = (HERE / "lean" / "UniversalCertUnification.lean").read_text(encoding="utf-8")
    require(text.count(OPEN) == text.count(CLOSE) == 1, "generated section not found in the Lean file")
    require(text[text.index(OPEN):text.index(CLOSE) + len(CLOSE)] == section, "Lean file and harness disagree on the programs")
    receipt["lean_section_sha256"] = hashlib.sha256(section.encode()).hexdigest()
    body = json.dumps(receipt, indent=1, sort_keys=True) + "\n"
    if argv == ["--print"]:
        sys.stdout.write(body)
        return
    require((HERE / "receipt.json").read_text(encoding="utf-8") == body, "receipt.json does not match this run")
    print(f"{receipt['genuine_accepted']} genuine certificates accepted, {receipt['tampered_rejected']} tampered rejected with the "
          f"predicted tags, {receipt['concrete_checks']} concrete checks, receipt.json reproduced")


if __name__ == "__main__":
    main(sys.argv[1:])
