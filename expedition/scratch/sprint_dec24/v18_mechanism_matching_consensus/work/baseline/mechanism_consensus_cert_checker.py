"""Exact checker for certificates on voting, payments, matching and consensus.

A certificate is a JSON object with a "kind" and the fields of that kind. Numbers are JSON integers or
strings "p/q" in lowest terms. Voters, alternatives, agents, outcomes and nodes are counted from 0. The
checker answers in one of three ways:

  accepted   no fault was found, so the claim of that kind holds
  rejected   a list of fault tags, in a fixed order
  refused    the input does not fit the format; nothing was evaluated

The tags and their order are the same as in lean/MechanismConsensus/Checker.lean, where acceptance is
proved to imply the claim.

  python3 -I -B mechanism_consensus_cert_checker.py certificates.json
"""
import json
import re
import sys
from fractions import Fraction as F
from math import gcd

MAX_DIGITS = 1000      # digits in one integer
MAX_NATURAL = 1000000  # sizes and indices
MAX_GROUPS = 64        # voters, alternatives, agents, outcomes, nodes in a list
MAX_ITEMS = 1000       # list length
MAX_LIARS = 8          # tolerated faults in a replayed run
RATIONAL = re.compile(r"(-?(?:0|[1-9][0-9]*))/([1-9][0-9]*)")


class Refused(Exception):
    """The input does not fit the format. The first argument is a reason code."""


# ------------------------------------------------------------------ reading
def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise Refused("duplicateKey")
        out[key] = value
    return out


def bad_number(_):
    raise Refused("floatNumber")


def read_integer(text):
    if len(text) > MAX_DIGITS:
        raise Refused("tooLarge")
    return int(text)


def parse(text):
    """Read JSON strictly: no duplicate keys, no decimal numbers, no special constants."""
    try:
        return json.loads(text, object_pairs_hook=no_duplicates, parse_float=bad_number,
                          parse_constant=bad_number, parse_int=read_integer)
    except (ValueError, RecursionError):
        raise Refused("notJson") from None


def rational(x):
    if type(x) is int:
        return F(x)
    if type(x) is not str:
        raise Refused("badRational")
    if len(x) > 2 * MAX_DIGITS:
        raise Refused("tooLarge")
    match = RATIONAL.fullmatch(x)
    if match is None or not x.isascii():
        raise Refused("badRational")
    p, q = int(match[1]), int(match[2])
    if q == 1 or gcd(p, q) != 1:
        raise Refused("notReduced")
    return F(p, q)


def natural(x):
    if type(x) is not int or x < 0:
        raise Refused("badNatural")
    if x > MAX_NATURAL:
        raise Refused("tooLarge")
    return x


def boolean(x):
    if type(x) is not bool:
        raise Refused("badBoolean")
    return x


def optional(item):
    return lambda x: None if x is None else item(x)


def word(*allowed):
    def read(x):
        if type(x) is not str or x not in allowed:
            raise Refused("unknownWord")
        return x
    return read


def listing(item, limit=MAX_GROUPS):
    def read(x):
        if type(x) is not list:
            raise Refused("badShape")
        if len(x) > limit:
            raise Refused("tooLarge")
        return [item(v) for v in x]
    return read


naturals = listing(natural)
row = listing(rational)
table = listing(row)

STEPS = {"first": 3, "second": 3, "firstIn": 2, "secondIn": 2}


def weighted(x):
    """A weight, the name of a condition, and its types."""
    if type(x) is not list or len(x) < 2:
        raise Refused("badShape")
    name = word(*STEPS)(x[1])
    shape(len(x) == 2 + STEPS[name])
    return rational(x[0]), name, [natural(v) for v in x[2:]]


def shape(ok):
    if not ok:
        raise Refused("badShape")


def within(limit, *indices):
    if any(i is not None and i >= limit for i in indices):
        raise Refused("badIndex")


# ------------------------------------------------------------------ helpers
def faults(*pairs):
    return [tag for ok, tag in pairs if not ok]


def place(x, items):
    """Position of x, or the length of the list if x is missing."""
    return items.index(x) if x in items else len(items)


def rank(items, x):
    return len(items) if x is None else place(x, items)


def above(ballot, a, b):
    return place(a, ballot) < place(b, ballot)


def is_ballot(ballot, m):
    return sorted(ballot) == list(range(m))


def distinct(items):
    return len(set(items)) == len(items)


# ------------------------------------------------------------------ voting
def first_among(ballots, left, x):
    return sum(next((y for y in b if y in left), None) == x for b in ballots)


def borda_points(ballots, m, x):
    return sum(max(0, m - 1 - place(x, b)) for b in ballots)


def strict_max(scores):
    return next((w for w, s in enumerate(scores) if all(t < s for x, t in enumerate(scores) if x != w)), None)


def outcome(rule, ballots, m):
    """The winner, or None if a tie would have to be broken."""
    if rule == "plurality":
        return strict_max([sum(b[:1] == [x] for b in ballots) for x in range(m)])
    if rule == "borda":
        return strict_max([borda_points(ballots, m, x) for x in range(m)])
    left = list(range(m))
    while len(left) > 1:
        score = {x: first_among(ballots, left, x) for x in left}
        last = next((x for x in left if all(score[x] < score[y] for y in left if y != x)), None)
        if last is None:
            return None
        left.remove(last)
    return left[0] if left else None


def cycle(c):
    ballots, ring = c["ballots"], c["cycle"]
    steps = list(zip(ring, ring[1:] + ring[:1]))
    return faults(
        (all(is_ballot(b, c["alternatives"]) for b in ballots), "notBallot"),
        (len(ring) > 0, "cycleShort"),
        (all(len(ballots) < 2 * sum(above(b, x, y) for b in ballots) for x, y in steps), "notBeaten"))


def peaked(c):
    ballots, peaks, w, m = c["ballots"], c["peaks"], c["winner"], c["alternatives"]
    n = len(ballots)
    return faults(
        (all(is_ballot(b, m) for b in ballots), "notBallot"),
        (n % 2 == 1, "evenElectorate"),
        (all(above(b, x, y) for b, p in zip(ballots, peaks) for x in range(m) for y in range(m)
             if p <= x < y or y < x <= p), "notPeaked"),
        (n < 2 * sum(p <= w for p in peaks) and n < 2 * sum(w <= p for p in peaks), "notMedian"))


def manipulation(c):
    ballots, group, m, rule = c["ballots"], c["group"], c["alternatives"], c["rule"]
    changed = [c["lie"] if i in group else b for i, b in enumerate(ballots)]
    return faults(
        (all(is_ballot(b, m) for b in ballots), "notBallot"),
        (is_ballot(c["truth"], m) and all(ballots[i] == c["truth"] for i in group), "groupDiffers"),
        (is_ballot(c["lie"], m), "lieNotBallot"),
        (outcome(rule, ballots, m) == c["honest"], "honestMismatch"),
        (outcome(rule, changed, m) == c["gained"], "gainedMismatch"),
        (above(c["truth"], c["gained"], c["honest"]), "notProfitable"))


def reversal(c):
    before, after, a, b, m = c["before"], c["after"], c["a"], c["b"], c["alternatives"]
    return faults(
        (all(is_ballot(x, m) for x in before + after), "notBallot"),
        (all(above(x, a, b) == above(y, a, b) for x, y in zip(before, after)), "pairChanged"),
        (borda_points(before, m, b) < borda_points(before, m, a), "scoreNotAbove"),
        (borda_points(after, m, a) < borda_points(after, m, b), "scoreNotBelow"))


def tally(c):
    favor, against = c["votes"].count("favor"), c["votes"].count("against")
    result = "favor" if against < favor else "against" if favor < against else "abstain"
    return faults(
        (favor == c["favor"] and against == c["against"], "countMismatch"),
        (result == c["result"], "resultMismatch"))


# ------------------------------------------------------------------ payments
def welfare(values, x):
    return sum((v[x] for v in values), F(0))


def best(values, x):
    """x is the only outcome of largest total value."""
    return all(welfare(values, y) < welfare(values, x) for y in range(len(values[0])) if y != x)


def clarke_pay(values, x, i):
    others = [welfare(values, y) - values[i][y] for y in range(len(values[0]))]
    return max(others) - others[x]


def nonnegative(values):
    return all(x >= 0 for v in values for x in v)


def clarke(c):
    values, x = c["values"], c["pick"]
    return faults(
        (nonnegative(values), "valueNegative"),
        (best(values, x), "notEfficient"),
        ([clarke_pay(values, x, i) for i in range(len(values))] == c["payments"], "paymentMismatch"),
        (sum(c["payments"], F(0)) == c["surplus"], "surplusMismatch"))


def rebate(c):
    values, agent, share = c["values"], c["agent"], c["shares"]
    reports = [c["lie"] if i == agent else v for i, v in enumerate(values)]

    def net(b, x):
        pays = [clarke_pay(b, x, i) for i in range(len(b))]
        return values[agent][x] - (pays[agent] - share[agent] * sum(pays, F(0)))
    return faults(
        (nonnegative(values) and nonnegative([c["lie"]]), "valueNegative"),
        (sum(share, F(0)) == 1, "shareSum"),
        (best(values, c["honest"]), "notBest"),
        (best(reports, c["after"]), "notBestAfter"),
        (net(reports, c["after"]) - net(values, c["honest"]) == c["gain"], "gainMismatch"),
        (c["gain"] > 0, "notProfitable"))


def collusion(c):
    values, reports, x, y = c["values"], c["reports"], c["honest"], c["after"]
    liars = [i for i, v in enumerate(values) if reports[i] != v]
    return faults(
        (nonnegative(values) and nonnegative(reports), "valueNegative"),
        (best(values, x), "notBest"),
        (best(reports, y), "notBestAfter"),
        (len(liars) > 0, "nobodyLies"),
        (all(values[i][x] - clarke_pay(values, x, i) < values[i][y] - clarke_pay(reports, y, i)
             for i in liars), "liarLoses"))


def condition(c, name, at):
    """The constant of one condition and its coefficients at the transfers."""
    first, second, pick = c["first"], c["second"], c["pick"]
    if name == "first":
        x, z, y = at
        return first[x][pick[x][y]] - first[x][pick[z][y]], [((z, y), 1), ((x, y), -1)]
    if name == "second":
        x, y, z = at
        return second[y][pick[x][y]] - second[y][pick[x][z]], [((x, y), 1), ((x, z), -1)]
    x, y = at
    if name == "firstIn":
        return first[x][pick[x][y]], [((x, y), -1)]
    return second[y][pick[x][y]], [((x, y), 1)]


def all_best(first, second, pick):
    """The listed outcome is the only best one for every pair of types."""
    return all(u[z] + v[z] < u[pick[x][y]] + v[pick[x][y]] for x, u in enumerate(first)
               for y, v in enumerate(second) for z in range(len(u)) if z != pick[x][y])


def unbalanced(c):
    constant, left = F(0), {}
    for weight, name, at in c["weights"]:
        value, terms = condition(c, name, at)
        constant += weight * value
        for pair, sign in terms:
            left[pair] = left.get(pair, F(0)) + sign * weight
    return faults(
        (all_best(c["first"], c["second"], c["pick"]), "pickNotBest"),
        (all(weight >= 0 for weight, _, _ in c["weights"]), "weightNegative"),
        (all(value == 0 for value in left.values()), "notCancelled"),
        (constant < 0, "notNegative"))


def settled(c):
    first, second, pick, t = c["first"], c["second"], c["pick"], c["transfers"]
    rows, columns = range(len(first)), range(len(second))
    return faults(
        (all_best(first, second, pick), "pickNotBest"),
        (all(first[x][pick[z][y]] - t[z][y] <= first[x][pick[x][y]] - t[x][y]
             for x in rows for z in rows for y in columns)
         and all(second[y][pick[x][z]] + t[x][z] <= second[y][pick[x][y]] + t[x][y]
                 for x in rows for y in columns for z in columns), "lyingPays"),
        (all(0 <= first[x][pick[x][y]] - t[x][y] and 0 <= second[y][pick[x][y]] + t[x][y]
             for x in rows for y in columns), "staysAway"))


def trade(c):
    return faults(
        (c["costLow"] < c["valueLow"] < c["costHigh"] < c["valueHigh"], "orderWrong"),
        (c["costHigh"] - c["valueLow"] == c["deficit"], "deficitMismatch"))


# ------------------------------------------------------------------ matching
def proper(c):
    return all(distinct(items) for items in c["left"] + c["right"])


def targets(left, state):
    return [items[k] if k < len(items) else None for items, k in zip(left, state)]


def deferred(left, right):
    """The states of deferred acceptance, one per round, up to the first that no longer changes."""
    states = [[0] * len(left)]
    while True:
        state = states[-1]
        aim = targets(left, state)
        new = []
        for p, r in enumerate(aim):
            rejected = r is not None and (p not in right[r] or any(
                aim[q] == r and place(q, right[r]) < place(p, right[r]) for q in range(len(left))))
            new.append(state[p] + rejected)
        if new == state:
            return states
        states.append(new)


def partners(left, right):
    """Partners of the proposers after |left| |right| rounds, which is enough if nobody is listed twice."""
    states = deferred(left, right)
    return targets(left, states[min(len(left) * len(right), len(states) - 1)])


def one_to_one(match):
    return distinct([r for r in match if r is not None])


def blocks(c, match, p, r):
    holder = match.index(r) if r in match else None
    return (place(r, c["left"][p]) < rank(c["left"][p], match[p])
            and place(p, c["right"][r]) < rank(c["right"][r], holder))


def stable(c, match):
    if not one_to_one(match):
        return False
    return (all(r is None or r in c["left"][p] and p in c["right"][r] for p, r in enumerate(match))
            and not any(blocks(c, match, p, r) for p in range(len(c["left"])) for r in range(len(c["right"]))))


def acceptance(c):
    states = deferred(c["left"], c["right"])
    state = states[min(c["rounds"], len(states) - 1)]
    return faults(
        (proper(c), "duplicateEntry"),
        (c["rounds"] == len(states) - 1, "roundsMismatch"),
        (targets(c["left"], state) == c["partners"], "partnerMismatch"))


def blocked(c):
    match = c["partners"]
    return faults(
        (proper(c), "duplicateEntry"),
        (one_to_one(match), "notMatching"),
        (one_to_one(match) and blocks(c, match, c["proposer"], c["receiver"]), "notBlocking"))


def lattice(c):
    one, two = c["one"], c["two"]
    keeps = [rank(items, x) <= rank(items, y) for items, x, y in zip(c["left"], one, two)]
    return faults(
        (proper(c), "duplicateEntry"),
        (one_to_one(one) and one_to_one(two), "notMatching"),
        (stable(c, one) and stable(c, two), "notStable"),
        (c["join"] == [x if k else y for k, x, y in zip(keeps, one, two)], "joinMismatch"),
        (c["meet"] == [y if k else x for k, x, y in zip(keeps, one, two)], "meetMismatch"))


def receiver(c):
    left, right, r = c["left"], c["right"], c["receiver"]
    changed = [c["lie"] if s == r else items for s, items in enumerate(right)]

    def holder(lists):
        match = partners(left, lists)
        return match.index(r) if r in match else None
    return faults(
        (proper(c), "duplicateEntry"),
        (distinct(c["lie"]), "lieDuplicate"),
        (holder(right) == c["honest"], "honestMismatch"),
        (holder(changed) == c["gained"], "gainedMismatch"),
        (rank(right[r], c["gained"]) < rank(right[r], c["honest"]), "notProfitable"))


def unique(c):
    left, right = c["left"], c["right"]
    match, other = partners(left, right), partners(right, left)
    return faults(
        (proper(c), "duplicateEntry"),
        (match == c["partners"], "partnerMismatch"),
        ([other.index(p) if p in other else None for p in range(len(left))] == match, "notUnique"))


# ------------------------------------------------------------------ consensus
def quorum(c):
    n, f, q = c["nodes"], c["faulty"], c["quorum"]
    return faults(
        (q + f <= n, "notLive"),
        (n + f < 2 * q, "notSafe"),
        (c["shared"] + n == 2 * q and c["honestShared"] + f == c["shared"], "overlapMismatch"))


def crash_quorum(c):
    n, f, q = c["nodes"], c["faulty"], c["quorum"]
    return faults(
        (q + f <= n, "notLive"),
        (n < 2 * q, "notSafe"),
        (c["shared"] + n == 2 * q, "overlapMismatch"),
        (c["survivesLies"] == (n + f < 2 * q), "verdictMismatch"))


def split(c):
    first, second, liars = set(c["first"]), set(c["second"]), set(c["liars"])
    return faults(
        (c["quorum"] <= len(first) and c["quorum"] <= len(second), "notQuorum"),
        (len(liars) <= c["faulty"], "tooManyFaulty"),
        (first & second <= liars, "honestShared"))


def partition(c):
    return faults(
        (all(c["blocks"].count(b) <= c["faulty"] for b in range(3)), "blockTooLarge"),
        (0 in c["blocks"] and 1 in c["blocks"], "blockEmpty"))


def king_send(t, node):
    value, proposal, _ = node
    return proposal if t % 3 == 1 else value


def king_receive(n, f, t, node, heard):
    """Phase king: vote, propose, then listen to the king of the phase unless sure."""
    value, proposal, sure = node
    if t % 3 == 0:
        return value, next((v for v in (True, False) if n <= heard.count(v) + f), None), sure
    if t % 3 == 1:
        value = next((v for v in (True, False) if f < heard.count(v)), value)
        return value, proposal, n <= heard.count(value) + f
    king = heard[t // 3] if t // 3 < n else None
    return (value if sure else bool(king)), proposal, sure


def king_run(n, f, liars, inputs, messages):
    """The values of all nodes after 3(f+1) rounds. Messages of the liars come from the table."""
    nodes = [(b, None, False) for b in inputs]
    for t in range(3 * (f + 1)):
        said = messages[t] if t < len(messages) else [[None] * n] * n
        nodes = [king_receive(n, f, t, nodes[i],
                              [said[j][i] if j in liars else king_send(t, nodes[j]) for j in range(n)])
                 for i in range(n)]
    return [value for value, _, _ in nodes]


def attack(c):
    n, f, liars = len(c["inputs"]), c["faulty"], set(c["liars"])
    values = king_run(n, f, liars, c["inputs"], c["messages"])
    return faults(
        (len(liars) <= f, "tooManyFaulty"),
        (len(c["messages"]) == 3 * (f + 1), "roundsMismatch"),
        (c["one"] not in liars and c["zero"] not in liars, "faultyWitness"),
        (values[c["one"]] and not values[c["zero"]], "noViolation"))


def wall(c):
    n, f = c["nodes"], c["faulty"]
    return faults(
        (n >= 2, "nodesTooFew"),
        (c["lies"] == (3 * f + 1 <= n) and c["sameToAll"] == (2 * f + 1 <= n)
         and c["crashes"] == (2 * f + 1 <= n), "verdictMismatch"))


# ------------------------------------------------------------------ kinds
VOTE = word("favor", "against", "abstain")
MARKET = {"left": listing(naturals), "right": listing(naturals)}
MATCH = listing(optional(natural))

KINDS = {
    "cycle": (cycle, {"alternatives": natural, "ballots": listing(naturals), "cycle": naturals}),
    "peaked": (peaked, {"alternatives": natural, "ballots": listing(naturals), "peaks": naturals,
                        "winner": natural}),
    "manipulation": (manipulation, {"alternatives": natural, "rule": word("plurality", "borda", "runoff"),
                                    "ballots": listing(naturals), "group": naturals, "truth": naturals,
                                    "lie": naturals, "honest": natural, "gained": natural}),
    "reversal": (reversal, {"alternatives": natural, "before": listing(naturals),
                            "after": listing(naturals), "a": natural, "b": natural}),
    "tally": (tally, {"votes": listing(VOTE, MAX_ITEMS), "favor": natural, "against": natural,
                      "result": VOTE}),
    "clarke": (clarke, {"values": table, "pick": natural, "payments": row, "surplus": rational}),
    "rebate": (rebate, {"values": table, "shares": row, "agent": natural, "lie": row, "honest": natural,
                        "after": natural, "gain": rational}),
    "collusion": (collusion, {"values": table, "reports": table, "honest": natural, "after": natural}),
    "unbalanced": (unbalanced, {"first": table, "second": table, "pick": listing(naturals),
                                "weights": listing(weighted, MAX_ITEMS)}),
    "settled": (settled, {"first": table, "second": table, "pick": listing(naturals), "transfers": table}),
    "trade": (trade, {"valueLow": rational, "valueHigh": rational, "costLow": rational,
                      "costHigh": rational, "deficit": rational}),
    "acceptance": (acceptance, {**MARKET, "rounds": natural, "partners": MATCH}),
    "blocked": (blocked, {**MARKET, "partners": MATCH, "proposer": natural, "receiver": natural}),
    "lattice": (lattice, {**MARKET, "one": MATCH, "two": MATCH, "join": MATCH, "meet": MATCH}),
    "receiver": (receiver, {**MARKET, "receiver": natural, "lie": naturals, "honest": optional(natural),
                            "gained": optional(natural)}),
    "unique": (unique, {**MARKET, "partners": MATCH}),
    "quorum": (quorum, {"nodes": natural, "faulty": natural, "quorum": natural, "shared": natural,
                        "honestShared": natural}),
    "crashQuorum": (crash_quorum, {"nodes": natural, "faulty": natural, "quorum": natural,
                                   "shared": natural, "survivesLies": boolean}),
    "split": (split, {"nodes": natural, "faulty": natural, "quorum": natural, "first": naturals,
                      "second": naturals, "liars": naturals}),
    "partition": (partition, {"faulty": natural, "blocks": naturals}),
    "attack": (attack, {"faulty": natural, "liars": naturals, "inputs": listing(boolean),
                        "messages": listing(listing(listing(optional(boolean)))), "one": natural,
                        "zero": natural}),
    "wall": (wall, {"nodes": natural, "faulty": natural, "lies": boolean, "sameToAll": boolean,
                    "crashes": boolean}),
}


def fits(kind, c):
    """Refuse lists of unequal length and indices out of range."""
    if "alternatives" in c:
        m = c["alternatives"]
        for name in ("ballots", "before", "after"):
            for ballot in c.get(name, []):
                within(m, *ballot)
        for name in ("cycle", "peaks", "truth", "lie"):
            within(m, *c.get(name, []))
        within(m, *(c[name] for name in ("winner", "honest", "gained", "a", "b") if name in c))
        if kind == "peaked":
            shape(len(c["peaks"]) == len(c["ballots"]))
        if kind == "manipulation":
            within(len(c["ballots"]), *c["group"])
        if kind == "reversal":
            shape(len(c["before"]) == len(c["after"]))
    if "values" in c:
        n = len(c["values"])
        shape(n > 0 and len(c["values"][0]) > 0)
        k = len(c["values"][0])
        shape(all(len(v) == k for v in c["values"] + c.get("reports", []) + [c.get("lie", c["values"][0])]))
        shape(all(len(c[name]) == n for name in ("payments", "shares", "reports") if name in c))
        within(k, *(c[name] for name in ("pick", "honest", "after") if name in c))
        within(n, c.get("agent", 0))
    if kind in ("unbalanced", "settled"):
        p, q = len(c["first"]), len(c["second"])
        shape(p > 0 and q > 0)
        k = len(c["first"][0])
        shape(all(len(v) == k for v in c["first"] + c["second"]))
        shape(len(c["pick"]) == p and all(len(v) == q for v in c["pick"]))
        within(k, *(x for v in c["pick"] for x in v))
        shape(len(c.get("transfers", c["pick"])) == p and all(len(v) == q for v in c.get("transfers", [])))
        for _, name, at in c.get("weights", []):
            sizes = {"first": (p, p, q), "second": (p, q, q)}.get(name, (p, q))
            for size, x in zip(sizes, at):
                within(size, x)
    if "left" in c:
        m, n = len(c["left"]), len(c["right"])
        within(n, *(r for items in c["left"] for r in items))
        within(m, *(p for items in c["right"] for p in items))
        for name in ("partners", "one", "two", "join", "meet"):
            if name in c:
                shape(len(c[name]) == m)
                within(n, *c[name])
        within(n, c.get("receiver"))
        within(m, c.get("proposer"), c.get("honest"), c.get("gained"), *c.get("lie", []))
    if kind == "split":
        within(c["nodes"], *c["first"], *c["second"], *c["liars"])
    if kind == "partition":
        within(3, *c["blocks"])
    if kind == "attack":
        n = len(c["inputs"])
        if c["faulty"] > MAX_LIARS:
            raise Refused("tooLarge")
        shape(all(len(said) == n and all(len(v) == n for v in said) for said in c["messages"]))
        within(n, *c["liars"], c["one"], c["zero"])


def read(cert):
    """Turn a JSON object into exact values, or refuse it."""
    if type(cert) is not dict:
        raise Refused("notObject")
    kind = cert.get("kind")
    if type(kind) is not str or kind not in KINDS:
        raise Refused("unknownKind")
    fields = KINDS[kind][1]
    if any(f not in cert for f in fields):
        raise Refused("missingField")
    if any(f != "kind" and f not in fields for f in cert):
        raise Refused("unknownField")
    c = {f: reader(cert[f]) for f, reader in fields.items()}
    fits(kind, c)
    return kind, c


def check(cert):
    """Fault tags of a certificate given as a JSON object. An empty list means accepted."""
    kind, c = read(cert)
    return KINDS[kind][0](c)


def verdict(text):
    """("accepted", []), ("rejected", tags) or ("refused", [reason]) for one certificate as text."""
    try:
        found = check(parse(text))
    except Refused as error:
        return "refused", [error.args[0]]
    return ("rejected", found) if found else ("accepted", [])


def main(argv):
    if len(argv) != 2:
        print("usage: mechanism_consensus_cert_checker.py certificates.json")
        return 2
    with open(argv[1], encoding="utf-8") as handle:
        try:
            suite = parse(handle.read())
        except Refused as error:
            print(f"refused: {error.args[0]}")
            return 1
    if type(suite) is not dict or not all(type(suite.get(p)) is list
                                          for p in ("genuine", "tampered", "malformed")):
        print("refused: not a certificate suite")
        return 1
    wrong = 0
    for part, result in (("genuine", "accepted"), ("tampered", "rejected"), ("malformed", "refused")):
        for item in suite[part]:
            text = item["text"] if part == "malformed" else json.dumps(item["certificate"])
            got, detail = verdict(text)
            ok = got == result and detail == item.get("expected", [])
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} {part:9} {item['name']}: {got} {' '.join(detail)}".rstrip())
    print(f"{wrong} unexpected verdicts")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
