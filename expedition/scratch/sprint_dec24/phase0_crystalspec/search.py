"""Cardinality-preserving adaptation of Verge Gate 3, with an exhaustive cross-check."""

from itertools import combinations
import math
import random
from logic import HAND, SEED


def effects(unary, joint):
    if (
        len(unary) != 28
        or set(joint) != set(combinations(range(28), 2))
        or any(not math.isfinite(x) or x < 0 for x in [*unary, *joint.values()])
    ):
        raise ValueError("incomplete KL grid")
    return {p: val - unary[p[0]] - unary[p[1]] for p, val in joint.items()}


def ranking(unary):
    return sorted(range(len(unary)), key=lambda i: (-unary[i], i))


def design(unary):
    real = (
        {(i, i + 1) for i in range(27)}
        | set(combinations(HAND, 2))
        | {tuple(sorted(p)) for p in combinations(ranking(unary)[:10], 2)}
    )
    pool = sorted(set(combinations(range(28), 2)) - real)
    scrambled = random.Random(SEED).sample(pool, len(real))
    return sorted(real), scrambled


def collapse(real, decoy):
    return math.isfinite(real) and real >= 0.05 and 0 <= decoy <= 0.5 * real


class Objective:
    """Gain from moving W4 islands S out of the Q2 complement, up to a constant.

    Incident interaction terms inside S count only once. Convert each stored
    binary64 estimate to a common integer grid before computing swap blame.
    """

    def __init__(self, unary, interactions):
        self.unit = max(x.as_integer_ratio()[1] for x in [*unary, *interactions.values()])

        def exact(x):
            n, d = x.as_integer_ratio()
            return n * (self.unit // d)

        self.price = list(map(exact, unary))
        self.pair = [[0] * 28 for _ in range(28)]
        for (i, j), x in interactions.items():
            z = exact(x)
            self.pair[i][j] = self.pair[j][i] = z
            self.price[i] += z
            self.price[j] += z

    def gain(self, x):
        return sum(self.price[i] for i in x) - sum(self.pair[i][j] for i, j in combinations(x, 2))

    def blame(self, x, pins):
        score = self.gain(x)
        return {
            (i, j): self.gain((x - {i}) | {j}) - score for i in x - pins for j in set(range(28)) - x
        }


def bees(obj, k, pinned, seed=SEED):
    pins = frozenset(pinned)
    free = sorted(set(range(28)) - pins)
    n = k - len(pins)
    if n < 0 or not pins <= set(range(28)) or k > 28:
        raise ValueError("invalid pins")
    if not n:
        return dict(pins=sorted(pins), layers=sorted(pins), probes=1, restarts=0, rejected=0)
    rng = random.Random(seed + k)
    rejected = set()
    probes = restarts = 0
    best = None

    def probe(x):
        nonlocal probes, best
        probes += 1
        item = (-obj.gain(x), tuple(sorted(x)))
        if best is None or item < best:
            best = item
        return (item, x, n, 0)

    def scout():
        for _ in range(20):
            x = pins.union(rng.sample(free, n))
            if x not in rejected:
                break
        return probe(x)

    sites = [scout() for _ in range(3)]
    for _ in range(36):
        new = []
        for rank, (value, x, radius, stall) in enumerate(sorted(sites)):
            blame = obj.blame(x, pins)
            improving = [p for p, t in blame.items() if t > 0]
            trials = []
            for _ in range(8 if rank == 0 else 4):
                size = rng.randint(1, radius)
                if improving and rng.randrange(10):
                    i, j = rng.choice(improving)
                    drop = {i, *rng.sample(sorted(x - pins - {i}), size - 1)}
                    add = {j, *rng.sample(sorted(set(free) - x - {j}), size - 1)}
                else:
                    drop = set(rng.sample(sorted(x - pins), size))
                    add = set(rng.sample(sorted(set(free) - x), size))
                y = (x - drop) | add
                if y not in rejected:
                    trials.append(probe(y))
            if trials and min(trials)[0][0] < value[0]:
                t, y, _, _ = min(trials)
                new.append((t, y, radius, 0))
            elif stall + 1 >= 10:
                rejected.add(x)
                restarts += 1
                new.append(scout())
            else:
                new.append((value, x, max(1, 4 * radius // 5), stall + 1))
        challenger = min(scout() for _ in range(3))
        if challenger[0] < max(new)[0]:
            new[new.index(max(new))] = challenger
        sites = new
    return dict(
        pins=sorted(pins), layers=best[1], probes=probes, restarts=restarts, rejected=len(rejected)
    )


def select(unary, interactions):
    obj = Objective(unary, interactions)
    result = {}
    for k in (3, 5):
        methods = {}
        for name, pins in (("pinned", HAND), ("first", (0,)), ("free", ())):
            row = bees(obj, k, pins)
            free = sorted(set(range(28)) - set(pins))
            choices = (tuple(sorted((*pins, *x))) for x in combinations(free, k - len(pins)))
            opt = min(choices, key=lambda x: (-obj.gain(x), x))
            row.update(
                opt=opt,
                count=math.comb(len(free), k - len(pins)),
                gap=(obj.gain(opt) - obj.gain(row["layers"])) / obj.unit,
                gain=obj.gain(row["layers"]) / obj.unit,
            )
            methods[name] = row
        methods["greedy"] = sorted(ranking(unary)[:k])
        result[k] = methods
    return result


def verdict(rows, wall, passed):
    tests = {}
    for k in (3, 5):
        for method in ("pinned", "first", "free"):
            name = method + str(k)
            ratios = {key: wall[name] / wall[key] for key in ("hand", "greedy" + str(k))}
            checks = [rows[name + "/" + key] for key in ratios]
            tests[name] = dict(
                wall=ratios,
                quality=all(x["gain"] >= 0.05 for x in checks),
                significant=all(x["p"] < 0.01 and x["holm"] < 0.01 for x in checks),
                latency=max(ratios.values()) <= 1.0,
            )
    win = any(t["quality"] and t["significant"] and t["latency"] for t in tests.values())
    sufficient = all(rows[name + "/greedy" + name[-1]]["gain"] < 0.05 for name in tests)
    label = "PASS" if passed and win else "KILL"
    return dict(
        checks=tests, verdict=label, reason="GATE_0A_GREEDY_SUFFICIENT" if sufficient else label
    )
