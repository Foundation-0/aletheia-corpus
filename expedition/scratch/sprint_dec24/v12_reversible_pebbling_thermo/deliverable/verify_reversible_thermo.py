"""Exact verification harness. Integers and fractions only, standard library only.

python3 -I -B verify_reversible_thermo.py            recompute everything, compare with receipt.json and the Lean source
python3 -I -B verify_reversible_thermo.py --parity   run the three interpreter modes, compare them, write receipt.json
python3 -I -B verify_reversible_thermo.py --emit     write the certificates into the marked block of the Lean source
"""
import ast
import hashlib
import importlib.util
import itertools
import json
import os
import subprocess
import sys
from collections import deque
from fractions import Fraction as Q
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "lean", "ReversiblePebblingThermo.lean")
RECEIPT = os.path.join(HERE, "receipt.json")
CHECKER = os.path.join(HERE, "reversible_thermo_checker.py")
BEGIN, END = "-- GENERATED BEGIN\n", "-- GENERATED END\n"
spec = importlib.util.spec_from_file_location("reversible_thermo_checker", CHECKER)
ck = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ck)
BIG = 1000
CHECKS = {}


class Failed(Exception):
    pass


def need(ok, group, detail=""):
    """Count a check; stop on the first failure, also under -O."""
    if not ok:
        raise Failed(f"{group}: {detail}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


# ---------------------------------------------------------------------------------------------------------------------
# Least moves and the schedules that realise them

def least_table(n, s):
    """Rows 0..s, columns 0..n of the least number of moves, by the divide step. BIG marks what cannot be done."""
    rows = [[0] + [BIG] * n]
    for _ in range(s):
        prev, row = rows[-1], [0, 1]
        for c in range(2, n + 1):
            row.append(min(BIG, min(row[m] + prev[m] + prev[c - m] for m in range(1, c))))
        rows.append(row[:n + 1])
    return rows


def shortest(n, s, table, base=0):
    """Moves of an optimal run from an empty stretch to a single pebble on base + n."""
    if n == 1:
        return [base + 1]
    m = next(m for m in range(1, n) if table[s][m] + table[s - 1][m] + table[s - 1][n - m] == table[s][n])
    clear = shortest(m, s - 1, table, base)[::-1]
    return shortest(m, s, table, base) + shortest(n - m, s - 1, table, base + m) + clear


def bennett(k, base=0):
    """The halving recursion: 3^k moves to node 2^k with k + 1 pebbles."""
    if k == 0:
        return [base + 1]
    half = bennett(k - 1, base)
    return half + bennett(k - 1, base + 2 ** (k - 1)) + half[::-1]


def two_pebbles(n):
    """1, then (2, 1), (3, 2), ...: place the next node, clear the last."""
    return [1] + [x for v in range(2, n + 1) for x in (v, v - 1)]


def few_erasures(n, s):
    """Blocks of 2^(s-2) nodes, one erasure per block after the second."""
    block, table = 2 ** (s - 2), least_table(2 ** (s - 1), s)
    jumps = ck.min_erasures(n, s)
    first = n - jumps * block
    moves = shortest(first, s, table)
    for j in range(jumps):
        here = first + j * block
        moves += shortest(block, s - 1, table, here) + [here]
    return moves


def tree_moves(h, erasing, r=1):
    if h == 1:
        return [r]
    left, right = tree_moves(h - 1, erasing, 2 * r), tree_moves(h - 1, erasing, 2 * r + 1)
    if erasing:
        return left + right + [r, 2 * r, 2 * r + 1]
    return left + right + [r] + right[::-1] + left[::-1]


def full_space(size):
    return list(range(1, size + 1)) + list(range(size - 1, 0, -1))


# ---------------------------------------------------------------------------------------------------------------------
# Exhaustive search, independent of the recursion and of the checker

def search(size, preds, budget, erasing, target=None):
    """Fewest moves from the empty graph to every reachable configuration (bit v-1 for node v)."""
    dist, queue = {0: 0}, deque([0])
    while queue:
        c = queue.popleft()
        for v in range(size):
            bit = 1 << v
            if c & preds[v] != preds[v] and not (erasing and c & bit):
                continue
            d = c ^ bit
            if d not in dist and d.bit_count() <= budget:
                dist[d] = dist[c] + 1
                if d == target:
                    return dist
                queue.append(d)
    return dist


def search_erasures(size, preds, budget):
    """Fewest erasures to every configuration, removal without support being the only paid move."""
    dist, queue = {0: 0}, deque([(0, 0)])
    while queue:
        c, cost = queue.popleft()
        if cost > dist[c]:
            continue
        for v in range(size):
            bit = 1 << v
            free = c & preds[v] == preds[v]
            if not free and not c & bit:
                continue
            d, new = c ^ bit, cost + (not free)
            if d.bit_count() <= budget and new < dist.get(d, BIG):
                dist[d] = new
                (queue.appendleft if free else queue.append)((d, new))
    return dist


def path_preds(n):
    return [0] + [1 << (v - 1) for v in range(1, n)]


def tree_preds(h):
    size = 2 ** h - 1
    return [(1 << (2 * v - 1)) | (1 << (2 * v)) if 2 * v + 1 <= size else 0 for v in range(1, size + 1)]


def sweep_paths():
    facts = {"least_moves": {}, "reach": {}}
    for s in range(1, 6):
        top = 2 ** (s - 1)
        table = least_table(top + 1, s)
        found = []
        for n in range(1, top + 2):
            got = search(n, path_preds(n), s, False, 1 << (n - 1)).get(1 << (n - 1), BIG)
            need(got == table[s][n], "least moves by search", (n, s))
            found.append(got)
        need(found[top] == BIG, "clean ceiling by search", s)
        facts["least_moves"][str(s)] = found[:top]
        far = max(c.bit_length() for c in search(2 ** s + 1, path_preds(2 ** s + 1), s, False))
        need(far == 2 ** s - 1, "dirty ceiling by search", s)
        facts["reach"][str(s)] = far
    return facts


def sweep_erasures():
    pairs = 0
    for s, longest in ((2, 16), (3, 18), (4, 20), (5, 22)):
        for n in range(1, longest + 1):
            dist = search_erasures(n, path_preds(n), s)
            need(dist[1 << (n - 1)] == ck.min_erasures(n, s), "least erasures by search", (n, s))
            moves = few_erasures(n, s)
            tag = ck.check(("schedule", ("path", n), True, s, n, moves, len(moves), ck.min_erasures(n, s)))
            need(tag == "accepted", "erasure schedules", (n, s))
            pairs += 1
        far = {}
        for c, e in search_erasures(longest, path_preds(longest), s).items():
            far[e] = max(far.get(e, 0), c.bit_length())
        best = 0
        for e in sorted(far):
            best = max(best, far[e])
            need(best == min(longest, 2 ** s - 1 + e * 2 ** (s - 2)), "reach with erasures by search", (s, e))
    return pairs


def sweep_recursion():
    table = least_table(1024, 11)
    for s in range(1, 12):
        for n in range(1, 2 ** (s - 1) + 1):
            f = table[s][n] if table[s][n] < BIG else None
            if f is None:
                continue
            need(f >= 2 * n - 1 and f >= 4 * n - 2 * s - 1, "slope lines", (n, s))
            if s <= n and 2 * n <= s * (s - 1) + 2:
                need(f == 4 * n - 2 * s - 1, "exact window", (n, s))
    big = {(1, s): 1 for s in range(1, 12)}

    def least(n, s):
        """Same recursion without the cut at BIG."""
        if s < 1 or n > 2 ** (s - 1):
            return None
        if (n, s) not in big:
            options = []
            for m in range(1, n):
                parts = least(m, s), least(m, s - 1), least(n - m, s - 1)
                if None not in parts:
                    options.append(sum(parts))
            big[n, s] = min(options)
        return big[n, s]
    corner = []
    for k in range(9):
        f = least(2 ** k, k + 1)
        need(k * 2 ** k + 1 <= f <= 3 ** k, "smallest space", k)
        corner.append([2 ** k, k * 2 ** k + 1, f, 3 ** k])
    for s in range(1, 10):
        for j in range(s):
            nodes = sum(comb(s - 1, i) for i in range(j + 1))
            moves = sum(comb(s - 1, i) * 2 ** i for i in range(j + 1))
            need(least(nodes, s) <= moves, "binomial family", (s, j))
            if j <= 2:
                need(least(nodes, s) == moves, "binomial family exact to depth two", (s, j))
    return corner, least


def sweep_graphs():
    facts = {"trees": []}
    for h in range(1, 5):
        size, root, preds = 2 ** h - 1, 1, tree_preds(h)
        row = {}
        for erasing in (True, False):
            s = next(s for s in range(1, size + 1) if root in search(size, preds, s, erasing, root))
            row["erasing" if erasing else "reversible"] = s
        need(row["erasing"] == (1 if h == 1 else h + 1), "tree pebbles by search", h)
        need(row["erasing"] <= row["reversible"] <= 2 * h - 1, "tree bracket by search", h)
        facts["trees"].append([h, row["erasing"], row["reversible"], 2 * h - 1])
        for erasing, s in ((True, max(1, h + 1 if h > 1 else 1)), (False, 2 * h - 1)):
            moves = tree_moves(h, erasing)
            erased = max(0, 2 ** (h - 1) - 2) if erasing else 0
            tag = ck.check(("schedule", ("tree", h), erasing, s, 1, moves, len(moves), erased))
            need(tag == "accepted", "tree schedules", (h, erasing, tag))
    graphs = 0
    for size in range(1, 5):
        pairs = [(u, v) for v in range(1, size + 1) for u in range(1, v)]
        for chosen in itertools.product((0, 1), repeat=len(pairs)):
            preds = [0] * size
            for (u, v), on in zip(pairs, chosen):
                if on:
                    preds[v - 1] |= 1 << (u - 1)
            feeds = {size}
            for v in range(size, 0, -1):
                if v in feeds:
                    feeds |= {u for u in range(1, v) if preds[v - 1] >> (u - 1) & 1}
            target = 1 << (size - 1)
            for budget in range(1, size + 1):
                free = search(size, preds, budget, False).get(target)
                paid = search(size, preds, budget, True).get(target)
                need(free is None or paid is not None and paid <= free, "erasing never hurts", (size, chosen))
                need(paid is None or paid >= 2 * len(feeds) - 1, "graph time floor", (size, chosen))
                if budget == size:
                    need(free == 2 * len(feeds) - 1, "one pebble per node", (size, chosen))
            graphs += 1
    facts["graphs"] = graphs
    return facts


def sweep_energy():
    grid = [Q(i, 4) for i in range(-1, 6)]
    for n in range(1, 5):
        best = []
        for middle in itertools.product(grid, repeat=n - 1):
            volts = [Q(0), *middle, Q(1)]
            e = ck.heat(Q(3), volts)
            floor = Q(3) / (2 * n)
            slack = sum(Q(3, 2) * (b - a - Q(1, n)) ** 2 for a, b in zip(volts, volts[1:]))
            need(e - floor == slack and slack >= 0, "charging identity", volts)
            if e == floor:
                best.append(volts)
        equal = [Q(i, n) for i in range(n + 1)]
        need(best == ([equal] if all(x in grid + [Q(0), Q(1)] for x in equal) else []), "equal steps only", n)
    times, currents = [Q(1, 2), Q(1), Q(3)], [Q(-1), Q(0), Q(1), Q(5, 2)]
    for d in itertools.product(times, repeat=3):
        for i in itertools.product(currents, repeat=3):
            total, charge = sum(d), sum(x * y for x, y in zip(i, d))
            e = sum(2 * x * x * y for x, y in zip(i, d))
            need(total * (e * total - 2 * charge ** 2) == sum(2 * y * (total * x - charge) ** 2 for x, y in zip(i, d)),
                 "drag identity", (d, i))
            need((e * total == 2 * charge ** 2) == (len(set(i)) == 1), "constant current only", (d, i))
        gates = sum(5 / y for y in d)
        need(total * (gates * total - 45) == sum(5 / y * (total - 3 * y) ** 2 for y in d), "latency identity", d)
        need((gates * total == 45) == (len(set(d)) == 1), "equal gate times only", d)
    for b in (Q(1, 3), Q(2), Q(7, 5)):
        for t0 in (Q(1, 2), Q(1), Q(9, 4)):
            a = b * t0 * t0
            for t in (Q(k, 8) for k in range(1, 41)):
                e = a / t + b * t
                need(t * (e - 2 * b * t0) == b * (t - t0) ** 2, "speed identity", (b, t0, t))
                need(e * e - 4 * a * b == (a / t - b * t) ** 2, "squared floor", (b, t0, t))
                need((e == 2 * b * t0) == (t == t0), "one best speed", (b, t0, t))
                sat = a / t + 2 * (b * t / (1 + b * t))
                need((sat + a * b) ** 2 >= 8 * a * b and sat >= min(Q(2), a * b), "saturating floor", (b, t0, t))
    for p in (Q(k, 60) for k in range(31)):
        need(4 * p * (1 - p) >= 2 * p, "entropy line", p)
    for size in range(0, 41):
        for use in range(1, 9):
            left, cycles = size, 0
            while left >= use:
                left, cycles = left - use, cycles + 1
            need(cycles == size // use, "bank life by simulation", (size, use))
            need(ck.check(("bank", size, use, cycles)) == "accepted", "bank certificates", (size, use))


# ---------------------------------------------------------------------------------------------------------------------
# Certificates

def certificates():
    t5, t9 = least_table(16, 5), least_table(9, 9)
    s84, s165 = shortest(8, 4, t5), shortest(16, 5, t5)
    b8 = bennett(3)
    diamond = [[], [1], [1], [2, 3], [1, 4], [3, 5]]
    er20 = few_erasures(20, 4)
    volts = [Q(0), Q(1, 2), Q(1), Q(5, 2), Q(3)]
    ramp = [Q(3 * i, 6) for i in range(7)]
    pulse = [(Q(2), Q(1)), (Q(1), Q(3)), (Q(1, 2), Q(2))]
    small = [row[:9] for row in t5[:5]]
    good = [
        ("pathTwoPebbles", ("schedule", ("path", 12), True, 2, 12, two_pebbles(12), 23, 10)),
        ("pathBennett", ("schedule", ("path", 8), False, 4, 8, b8, 27, 0)),
        ("pathFullSpace", ("schedule", ("path", 9), False, 9, 9, full_space(9), 17, 0)),
        ("pathThreeErasures", ("schedule", ("path", 20), True, 4, 20, er20, len(er20), 3)),
        ("treeErasing", ("schedule", ("tree", 4), True, 5, 1, tree_moves(4, True), 29, 6)),
        ("treeReversible", ("schedule", ("tree", 3), False, 5, 1, tree_moves(3, False), 21, 0)),
        ("graphFullSpace", ("schedule", ("graph", diamond), False, 6, 6, full_space(6), 11, 0)),
        ("leastEight", ("least", 8, 4, s84, small)),
        ("leastSixteen", ("least", 16, 5, s165, t5)),
        ("leastNoOverhead", ("least", 9, 9, full_space(9), t9)),
        ("ceilingFive", ("ceiling", 5, 3)),
        ("ceilingSeventeen", ("ceiling", 17, 5)),
        ("erasuresHundred", ("erasures", 100, 5, 11)),
        ("erasuresNone", ("erasures", 1024, 11, 0)),
        ("treeFloorSix", ("treeFloor", 6, 6)),
        ("chargingUneven", ("charging", Q(2), Q(3), volts, Q(3))),
        ("chargingBack", ("charging", Q(1), Q(1), [Q(0), Q(3, 2), Q(1)], Q(5, 4))),
        ("chargingEqual", ("bestCharging", Q(2), Q(3), ramp, Q(3, 2))),
        ("dragPulse", ("drag", Q(2), Q(6), Q(6), pulse, Q(15))),
        ("dragConstant", ("drag", Q(3), Q(5), Q(4), [(Q(5, 4), Q(1)), (Q(5, 4), Q(3))], Q(75, 4))),
        ("wallEight", ("wall", Q(2), Q(3), Q(100), 8, 4, s84, small, Q(225, 2))),
        ("noisyWallEight", ("noisyWall", Q(2), Q(3), Q(1, 2), Q(6), 8, 4, s84, small, Q(150))),
        ("speedBalanced", ("speed", Q(18), Q(1, 2), Q(6), Q(6))),
        ("belowIrrationalFloor", ("unreachable", Q(1), Q(2), Q(14, 5))),
        ("slowEnough", ("slow", Q(18), Q(1, 1000), Q(18000))),
        ("resetSevenCells", ("reset", Q(1), Q(1, 100), Q(5), Q(7), Q(7, 10))),
        ("bankSteane", ("bank", 1000, 6, 166)),
        ("bankTooSmall", ("bank", 5, 6, 0)),
        ("marginCharging", ("margin", Q(1), Q(3), Q(9, 4), [(Q(1), (b - a - Q(3, 4)) ** 2) for a, b in zip(volts, volts[1:])])),
        ("marginSpeed", ("margin", Q(4), Q(13, 2), Q(6), [(Q(1, 2), Q(4))])),
    ]
    byname = dict(good)

    def put(name, **fields):
        """Copy a genuine certificate with some fields replaced (by position)."""
        cert = list(byname[name])
        for key, value in fields.items():
            cert[int(key[1:])] = value
        return tuple(cert)
    raised = [row[:] for row in small]
    raised[4][8] = 27
    lowered = [row[:] for row in small]
    lowered[4][8] = 24
    bad = [
        ("skipANode", put("pathBennett", _5=[1, 3] + b8[2:]), "noSupport"),
        ("removeWithoutSupport", put("pathTwoPebbles", _2=False), "lockedRemoval"),
        ("onePebbleFewer", put("pathBennett", _3=3), "overBudget"),
        ("garbageLeft", ("schedule", ("path", 4), False, 4, 4, [1, 2, 3, 4], 4, 0), "garbage"),
        ("outputCleared", ("schedule", ("path", 3), False, 3, 3, [1, 2, 3, 3, 2, 1], 6, 0), "noOutput"),
        ("nodeOutsidePath", ("schedule", ("path", 3), False, 3, 3, [1, 2, 3, 4], 4, 0), "badNode"),
        ("outputOutsidePath", put("pathBennett", _4=9), "badNode"),
        ("movesUnderstated", put("pathBennett", _6=25), "wrongMoves"),
        ("erasuresHidden", put("pathTwoPebbles", _7=0), "wrongErasures"),
        ("erasuresHiddenTree", put("treeErasing", _7=5), "wrongErasures"),
        ("treeMissingChild", ("schedule", ("tree", 2), True, 3, 1, [2, 1, 2], 3, 0), "noSupport"),
        ("treeOverBudget", put("treeReversible", _3=4), "overBudget"),
        ("treeCalledReversible", put("treeErasing", _2=False), "lockedRemoval"),
        ("graphMissingInput", put("graphFullSpace", _5=[1, 2, 4] + full_space(6)[3:]), "noSupport"),
        ("bennettCalledLeast", put("leastEight", _3=b8), "notLeast"),
        ("raisedPrice", put("leastEight", _3=b8, _4=raised), "pricesTooHigh"),
        ("loweredPrice", put("leastEight", _4=lowered), "notLeast"),
        ("leastOverBudget", put("leastEight", _2=3), "overBudget"),
        ("ceilingTooLow", ("ceiling", 4, 3), "withinReach"),
        ("erasuresTooFew", ("erasures", 100, 5, 10), "tooFewErasures"),
        ("erasuresTooMany", ("erasures", 100, 5, 12), "tooManyErasures"),
        ("erasuresOnePebble", ("erasures", 3, 1, 1), "badData"),
        ("treeFloorTooHigh", ("treeFloor", 6, 7), "enoughPebbles"),
        ("heatUnderstated", put("chargingUneven", _4=Q(9, 4)), "wrongEnergy"),
        ("chargeStopsShort", put("chargingUneven", _2=Q(7, 2)), "badEndpoints"),
        ("negativeCapacitance", put("chargingUneven", _1=Q(-2)), "badData"),
        ("unevenCalledBest", ("bestCharging", Q(2), Q(3), volts, Q(3)), "unequalSteps"),
        ("bestHeatTooLow", put("chargingEqual", _4=Q(1)), "wrongEnergy"),
        ("dragChargeWrong", put("dragPulse", _2=Q(7)), "wrongCharge"),
        ("dragTimeStretched", put("dragPulse", _3=Q(12)), "wrongTime"),
        ("dragHeatWrong", put("dragPulse", _5=Q(12)), "wrongEnergy"),
        ("dragZeroDuration", put("dragPulse", _4=pulse + [(Q(1), Q(0))]), "badData"),
        ("wallLinearInMoves", put("wallEight", _8=Q(9, 2)), "wrongEnergy"),
        ("wallBelowPebbles", put("wallEight", _5=3), "overBudget"),
        ("noisyWallOffSpeed", put("noisyWallEight", _4=Q(5)), "offBalance"),
        ("noisyWallTooLow", put("noisyWallEight", _9=Q(149)), "wrongEnergy"),
        ("speedOffBalance", put("speedBalanced", _3=Q(5)), "offBalance"),
        ("speedFloorTooLow", put("speedBalanced", _4=Q(5)), "wrongEnergy"),
        ("noiseLeftOut", put("speedBalanced", _2=Q(0)), "badData"),
        ("aboveIrrationalFloor", put("belowIrrationalFloor", _3=Q(3)), "notBelowFloor"),
        ("tooFastForTarget", put("slowEnough", _3=Q(17999)), "tooFast"),
        ("exposurePastHalf", put("resetSevenCells", _3=Q(51), _5=Q(357, 50)), "outsideWindow"),
        ("resetForFree", put("resetSevenCells", _5=Q(0)), "wrongReset"),
        ("bankOneCycleMore", put("bankSteane", _3=167), "bankOverdrawn"),
        ("bankOneCycleLess", put("bankSteane", _3=165), "bankNotEmptied"),
        ("bankForFree", put("bankSteane", _2=0), "badData"),
        ("scaleNegative", put("marginSpeed", _1=Q(-4)), "badScale"),
        ("priceNegative", put("marginSpeed", _4=[(Q(-1, 2), Q(4))]), "negativePrice"),
        ("slackNegative", put("marginSpeed", _4=[(Q(1, 2), Q(-4))]), "negativeSlack"),
        ("floorRaised", put("marginSpeed", _3=Q(25, 4)), "brokenIdentity"),
    ]
    odd = [
        ("floatVoltage", put("speedBalanced", _1=float(18))),
        ("boolAsCount", put("ceilingFive", _1=True)),
        ("negativeNode", put("pathFullSpace", _5=[-1] + full_space(9)[1:])),
        ("missingField", ("ceiling", 5)),
        ("unknownKind", ("perpetuum", 1)),
        ("textAsNumber", put("bankSteane", _1="1000")),
    ]
    return good, bad, odd


def lean_value(x):
    if type(x) is bool:
        return "true" if x else "false"
    if type(x) is int:
        return str(x)
    if type(x) is Q:
        text = str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
        return f"({text})" if x < 0 or x.denominator != 1 else text
    if type(x) is list:
        return "[" + ", ".join(map(lean_value, x)) + "]"
    if type(x) is tuple and x and type(x[0]) is str:
        return f"(.{x[0]} " + " ".join(map(lean_value, x[1:])) + ")"
    return "(" + ", ".join(map(lean_value, x)) + ")"


def lean_block(good, bad):
    lines = ["def genuine : List Cert := ["]
    lines += [f"  /- {name} -/ {lean_value(cert)[1:-1]}" + ("," if i + 1 < len(good) else "]")
              for i, (name, cert) in enumerate(good)]
    lines += ["", "def tampered : List (Cert × Tag) := ["]
    lines += [f"  /- {name} -/ ({lean_value(cert)[1:-1]}, .{tag})" + ("," if i + 1 < len(bad) else "]")
              for i, (name, cert, tag) in enumerate(bad)]
    return "\n".join(lines) + "\n"


def run_certificates():
    good, bad, odd = certificates()
    for name, cert in good:
        need(ck.check(cert) == "accepted", "genuine certificates accepted", (name, ck.check(cert)))
    for name, cert, tag in bad:
        need(ck.check(cert) == tag and tag != "accepted", "tampered certificates rejected as predicted", (name, ck.check(cert)))
    for name, cert in odd:
        need(ck.check(cert) == "malformed", "malformed certificates rejected", (name, ck.check(cert)))
    need(len(good) >= 20 and len(bad) >= 24, "suite size", (len(good), len(bad)))
    need({t for _, _, t in bad} == set(ck.TAGS), "every obstruction tag occurs", sorted(set(ck.TAGS) - {t for _, _, t in bad}))
    names = [x[0] for x in good + bad + odd]
    need(len(set(names)) == len(names), "names are unique")
    # Dropping any one move changes the parity of its node, so no shortened schedule can pass.
    for name, cert in good:
        if cert[0] == "schedule":
            for i in range(len(cert[5])):
                cut = list(cert)
                cut[5], cut[6] = cert[5][:i] + cert[5][i + 1:], cert[6] - 1
                need(ck.check(tuple(cut)) not in ("accepted", "malformed"), "schedules with one move dropped", (name, i))
    return good, bad, odd


# ---------------------------------------------------------------------------------------------------------------------
# Tables for the report

def frontier(least):
    """Node 64 under every budget: least moves, forced erasures, exposure product, crossover with two-pebble erasing."""
    n, rows = 64, []
    for s in list(range(2, 13)) + [16, 24, 32, 48, 64]:
        f = least(n, s) if s <= 11 else None
        if s > 11:
            table = least_table(n, s)
            f = table[s][n]
        e = ck.min_erasures(n, s)
        need((f is None) == (e > 0), "moves exist exactly without forced erasures", s)
        row = {"pebbles": s, "erasures": e, "moves": f}
        if f is not None:
            row["cells_times_moves_squared"] = s * f * f
            # equal loss at total time T: (f^2 - (2n-1)^2) R Q^2 / T = (n - 2) eps, in units R Q^2 / eps
            row["crossover_time"] = str(Q(f * f - (2 * n - 1) ** 2, n - 2))
        rows.append(row)
    usable = [r for r in rows if r["moves"] is not None]
    best = min(usable, key=lambda r: r["cells_times_moves_squared"])
    for s in range(7, 65):
        f = least(n, s) if s <= 11 else least_table(n, s)[s][n]
        need(s * f * f >= best["cells_times_moves_squared"], "best budget over all budgets", s)
    return {"node": n, "rows": rows, "best_budget_under_noise": best["pebbles"]}


def audit_sources():
    for path in (CHECKER, os.path.abspath(__file__)):
        with open(path, encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
        for node in ast.walk(tree):
            need(not isinstance(node, ast.Assert), "no bare assert")
            need(not (isinstance(node, ast.Constant) and type(node.value) in (float, complex)), "no float literal")


def digest(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def read_lean():
    with open(LEAN, encoding="utf-8") as fh:
        text = fh.read()
    head, rest = text.split(BEGIN)
    block, tail = rest.split(END)
    return head, block, tail


def build():
    audit_sources()
    facts = sweep_paths()
    pairs = sweep_erasures()
    corner, least = sweep_recursion()
    graphs = sweep_graphs()
    sweep_energy()
    good, bad, odd = run_certificates()
    need(read_lean()[1] == lean_block(good, bad), "Lean evaluates the same certificates", "run with --emit")
    table = frontier(least)
    return {
        "arithmetic": "integers and fractions only",
        "checker_sha256": digest(CHECKER),
        "harness_sha256": digest(os.path.abspath(__file__)),
        "lean_sha256": digest(LEAN),
        "genuine": [{"certificate": n, "kind": c[0], "verdict": ck.check(c)} for n, c in good],
        "tampered": [{"certificate": n, "kind": c[0], "verdict": ck.check(c), "predicted": t} for n, c, t in bad],
        "malformed": [{"certificate": n, "verdict": ck.check(c)} for n, c in odd],
        "counts": {"genuine": len(good), "tampered": len(bad), "malformed": len(odd), "tags": len(ck.TAGS)},
        "least_moves_by_pebbles": facts["least_moves"],
        "farthest_node_by_pebbles": facts["reach"],
        "smallest_space": {"columns": ["node", "lower bound k*2^k+1", "least moves", "3^k"], "rows": corner},
        "erasure_law_pairs_searched": pairs,
        "trees": {"columns": ["levels", "erasing", "reversible", "2h-1"], "rows": graphs["trees"]},
        "graphs_searched": graphs["graphs"],
        "frontier": table,
        "checks": dict(sorted(CHECKS.items())),
        "checks_total": sum(CHECKS.values()),
    }


def render(receipt):
    return json.dumps(receipt, indent=1, sort_keys=True) + "\n"


def report(receipt):
    c = receipt["counts"]
    print(f"genuine certificates accepted: {c['genuine']}/{c['genuine']}")
    print(f"tampered certificates rejected with the predicted tag: {c['tampered']}/{c['tampered']}")
    print(f"malformed inputs rejected: {c['malformed']}/{c['malformed']}")
    print(f"obstruction tags covered: {c['tags']}/{len(ck.TAGS)}")
    for s, row in receipt["least_moves_by_pebbles"].items():
        print(f"least moves, {s} pebbles: {row}")
    print(f"farthest node by pebbles: {receipt['farthest_node_by_pebbles']}")
    for name, k in receipt["checks"].items():
        print(f"  {name}: {k}")
    print(f"exact checks passed: {receipt['checks_total']}")


def parity():
    modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
    runs = [subprocess.Popen([sys.executable, *flags, os.path.abspath(__file__), "--print"], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE) for flags in modes]
    outputs = []
    for flags, run in zip(modes, runs):
        out, err = run.communicate()
        if run.returncode != 0 or err:
            raise Failed(f"mode {' '.join(flags)}: exit {run.returncode}\n{out.decode()[-800:]}{err.decode()[-800:]}")
        outputs.append(out)
    if len(set(outputs)) != 1:
        raise Failed("the three modes disagree")
    with open(RECEIPT, "wb") as fh:
        fh.write(outputs[0])
    print("three modes: exit 0, empty stderr, identical output")
    print(f"receipt sha256: {hashlib.sha256(outputs[0]).hexdigest()}")


def main(argv):
    if argv == ["--emit"]:
        head, _, tail = read_lean()
        good, bad, _ = certificates()
        with open(LEAN, "w", encoding="utf-8") as fh:
            fh.write(head + BEGIN + lean_block(good, bad) + END + tail)
        return 0
    if argv == ["--parity"]:
        parity()
        return 0
    if argv == ["--print"]:
        sys.stdout.write(render(build()))
        return 0
    if argv:
        print("usage: verify_reversible_thermo.py [--parity | --emit]")
        return 2
    receipt = build()
    report(receipt)
    with open(RECEIPT, encoding="utf-8") as fh:
        same = fh.read() == render(receipt)
    print("receipt.json: identical" if same else "receipt.json: DIFFERENT")
    return 0 if same else 1


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Failed as failure:
        print(f"FAILED {failure}")
        sys.exit(1)
