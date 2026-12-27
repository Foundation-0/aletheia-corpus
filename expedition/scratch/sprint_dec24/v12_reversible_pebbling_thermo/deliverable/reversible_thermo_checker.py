"""Exact certificate checker for pebbling schedules, adiabatic charging, noisy energy floors and fresh-bit banks.

Integers and fractions only. `check(cert)` returns "accepted" or the name of the first fault. The rules are the ones of
`check` in lean/ReversiblePebblingThermo.lean, where acceptance is proved to imply the claim. "malformed" is the one
tag without a Lean counterpart: Lean's types already exclude such input.
"""
from fractions import Fraction

TAGS = ("badNode", "noSupport", "lockedRemoval", "overBudget", "garbage", "noOutput", "wrongMoves", "wrongErasures",
        "pricesTooHigh", "notLeast", "withinReach", "enoughPebbles", "tooFewErasures", "tooManyErasures", "badData",
        "badEndpoints", "wrongEnergy", "unequalSteps", "wrongCharge", "wrongTime", "offBalance", "notBelowFloor",
        "tooFast", "outsideWindow", "wrongReset", "bankOverdrawn", "bankNotEmptied", "badScale", "negativePrice",
        "negativeSlack", "brokenIdentity")


class Malformed(Exception):
    pass


def nat(x):
    if type(x) is not int or x < 0:
        raise Malformed
    return x


def rat(x):
    if type(x) is int:
        return Fraction(x)
    if type(x) is not Fraction:
        raise Malformed
    return x


def seq(x, item):
    if type(x) is not list:
        raise Malformed
    return [item(y) for y in x]


def pair(x):
    if type(x) is not tuple or len(x) != 2:
        raise Malformed
    return rat(x[0]), rat(x[1])


def flag(x):
    if type(x) is not bool:
        raise Malformed
    return x


def graph(shape):
    """Number of nodes and predecessor function. Nodes are 1..size."""
    if type(shape) is not tuple or len(shape) != 2:
        raise Malformed
    kind, data = shape
    if kind == "path":
        return nat(data), lambda v: [] if v <= 1 else [v - 1]
    if kind == "tree":
        size = 2 ** nat(data) - 1
        return size, lambda v: [2 * v, 2 * v + 1] if v >= 1 and 2 * v + 1 <= size else []
    if kind == "graph":
        preds = seq(data, lambda row: seq(row, nat))
        return len(preds), lambda v: preds[v - 1]
    raise Malformed


def play(size, pred, budget, erasing, moves):
    """Play the moves in order. Returns (fault, pebbles, erasures)."""
    on, erased = set(), 0
    for v in moves:
        if not 1 <= v <= size:
            return "badNode", on, erased
        after = on ^ {v}
        if all(u in on for u in pred(v)):
            pass
        elif v not in on:
            return "noSupport", on, erased
        elif not erasing:
            return "lockedRemoval", on, erased
        else:
            erased += 1
        if len(after) > budget:
            return "overBudget", on, erased
        on = after
    return None, on, erased


def check_schedule(shape, erasing, budget, out, moves, claimed_moves, claimed_erasures):
    size, pred = graph(shape)
    flag(erasing), nat(budget), nat(out), nat(claimed_moves), nat(claimed_erasures)
    moves = seq(moves, nat)
    if not 1 <= out <= size:
        return "badNode"
    fault, on, erased = play(size, pred, budget, erasing, moves)
    if fault:
        return fault
    if out not in on:
        return "noOutput"
    if len(on) != 1:
        return "garbage"
    if len(moves) != claimed_moves:
        return "wrongMoves"
    if erased != claimed_erasures:
        return "wrongErasures"
    return "accepted"


def prices_ok(table, n, s):
    """The table never rises faster than the divide step allows, so it bounds the moves of every strategy from below."""
    def entry(row, col):
        cells = table[row] if row < len(table) else []
        return cells[col] if col < len(cells) else 0
    for r in range(s):
        if entry(r + 1, 1) > 1:
            return False
        for c in range(n + 1):
            for m in range(1, c):
                if entry(r + 1, c) > entry(r + 1, m) + entry(r, m) + entry(r, c - m):
                    return False
    return True


def check_least(n, s, moves, table):
    nat(n), nat(s)
    moves = seq(moves, nat)
    table = seq(table, lambda row: seq(row, nat))
    tag = check_schedule(("path", n), False, s, n, moves, len(moves), 0)
    if tag != "accepted":
        return tag
    if not prices_ok(table, n, s):
        return "pricesTooHigh"
    row = table[s] if s < len(table) else []
    if (row[n] if n < len(row) else 0) != len(moves):
        return "notLeast"
    return "accepted"


def check_ceiling(n, s):
    nat(n), nat(s)
    return "withinReach" if n <= 2 ** max(s - 1, 0) else "accepted"


def min_erasures(n, s):
    """ceil(n / 2^(s-2)) - 2, cut off at zero; needs s >= 2."""
    block = 2 ** (s - 2)
    return max((n + block - 1) // block - 2, 0)


def check_erasures(n, s, e):
    nat(n), nat(s), nat(e)
    if n < 1 or s < 2:
        return "badData"
    least = min_erasures(n, s)
    return "tooFewErasures" if e < least else "tooManyErasures" if e > least else "accepted"


def check_tree_floor(h, s):
    nat(h), nat(s)
    return "badData" if h < 2 else "enoughPebbles" if s >= h + 1 else "accepted"


def heat(c, volts):
    return sum((c / 2 * (b - a) ** 2 for a, b in zip(volts, volts[1:])), Fraction(0))


def check_charging(c, v, volts, energy):
    c, v, volts, energy = rat(c), rat(v), seq(volts, rat), rat(energy)
    if c <= 0 or len(volts) < 2:
        return "badData"
    if volts[0] != 0 or volts[-1] != v:
        return "badEndpoints"
    return "accepted" if heat(c, volts) == energy else "wrongEnergy"


def check_best_charging(c, v, volts, energy):
    c, v, volts, energy = rat(c), rat(v), seq(volts, rat), rat(energy)
    if c <= 0 or len(volts) < 2:
        return "badData"
    if volts[0] != 0 or volts[-1] != v:
        return "badEndpoints"
    if any(x != i * (v / (len(volts) - 1)) for i, x in enumerate(volts)):
        return "unequalSteps"
    return "accepted" if heat(c, volts) == energy else "wrongEnergy"


def check_drag(r, q, t, profile, energy):
    r, q, t, profile, energy = rat(r), rat(q), rat(t), seq(profile, pair), rat(energy)
    if r <= 0 or not profile or any(d <= 0 for _, d in profile):
        return "badData"
    if sum(i * d for i, d in profile) != q:
        return "wrongCharge"
    if sum(d for _, d in profile) != t:
        return "wrongTime"
    return "accepted" if sum(r * i * i * d for i, d in profile) == energy else "wrongEnergy"


def check_wall(r, q, t, n, s, moves, table, energy):
    r, q, t, energy = rat(r), rat(q), rat(t), rat(energy)
    if r <= 0 or t <= 0:
        return "badData"
    tag = check_least(n, s, moves, table)
    if tag != "accepted":
        return tag
    return "accepted" if energy * t == r * q * q * len(moves) ** 2 else "wrongEnergy"


def check_noisy_wall(r, q, b, t0, n, s, moves, table, energy):
    r, q, b, t0, energy = rat(r), rat(q), rat(b), rat(t0), rat(energy)
    if b <= 0 or t0 <= 0:
        return "badData"
    if r * q * q != b * t0 * t0:
        return "offBalance"
    tag = check_least(n, s, moves, table)
    if tag != "accepted":
        return tag
    return "accepted" if energy == 2 * b * t0 * len(moves) else "wrongEnergy"


def check_speed(a, b, t0, energy):
    a, b, t0, energy = rat(a), rat(b), rat(t0), rat(energy)
    if b <= 0 or t0 <= 0:
        return "badData"
    if a != b * t0 * t0:
        return "offBalance"
    return "accepted" if energy == 2 * b * t0 else "wrongEnergy"


def check_unreachable(a, b, c):
    a, b, c = rat(a), rat(b), rat(c)
    if a < 0 or b < 0 or c < 0:
        return "badData"
    return "accepted" if c * c < 4 * a * b else "notBelowFloor"


def check_slow(a, delta, t):
    a, delta, t = rat(a), rat(delta), rat(t)
    if a < 0 or delta <= 0 or t <= 0:
        return "badData"
    return "accepted" if a <= delta * t else "tooFast"


def check_reset(eps, rate, t, cells, cost):
    eps, rate, t, cells, cost = rat(eps), rat(rate), rat(t), rat(cells), rat(cost)
    if eps < 0 or rate < 0 or t < 0 or cells < 0:
        return "badData"
    if 2 * rate * t > 1:
        return "outsideWindow"
    return "accepted" if cost == 2 * eps * cells * rate * t else "wrongReset"


def check_bank(size, need, cycles):
    nat(size), nat(need), nat(cycles)
    if need == 0:
        return "badData"
    if size < cycles * need:
        return "bankOverdrawn"
    return "bankNotEmptied" if (cycles + 1) * need <= size else "accepted"


def check_margin(scale, cost, floor, terms):
    scale, cost, floor, terms = rat(scale), rat(cost), rat(floor), seq(terms, pair)
    if scale <= 0:
        return "badScale"
    if any(p < 0 for p, _ in terms):
        return "negativePrice"
    if any(x < 0 for _, x in terms):
        return "negativeSlack"
    return "accepted" if scale * (cost - floor) == sum(p * x for p, x in terms) else "brokenIdentity"


RULES = {
    "schedule": check_schedule, "least": check_least, "ceiling": check_ceiling, "erasures": check_erasures,
    "treeFloor": check_tree_floor, "charging": check_charging, "bestCharging": check_best_charging, "drag": check_drag,
    "wall": check_wall, "noisyWall": check_noisy_wall, "speed": check_speed, "unreachable": check_unreachable,
    "slow": check_slow, "reset": check_reset, "bank": check_bank, "margin": check_margin,
}


def check(cert):
    """First fault of a certificate `(kind, field, ...)`, or "accepted"."""
    try:
        if type(cert) is not tuple or not cert or type(cert[0]) is not str or cert[0] not in RULES:
            return "malformed"
        return RULES[cert[0]](*cert[1:])
    except (Malformed, TypeError):
        return "malformed"
