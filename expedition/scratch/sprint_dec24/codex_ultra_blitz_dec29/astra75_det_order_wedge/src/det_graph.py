"""Integer tape replay and exact unary logit reduction. No model or label dependencies."""
from fractions import Fraction as Q

WRITE, RETRACT, NONBINDING = ACTIONS = ("WRITE", "RETRACT", "NONBINDING")
NONE = "NONE"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def record_id(e):
    return (e.x, e.r, e.y, e.text, e.prev)


def order(e):
    require(type(e.t) is int and e.t > 0, "offset")
    require(type(e.r) is int and e.r >= 0, "relation")
    require(e.x and e.y and e.y != NONE, "operand")
    return (e.t, record_id(e))


def reachable(graph, query, reverse=False):
    root, path = query
    front, found = {root}, set()
    for role in path:
        hop = [e for x in sorted(front) for e in graph.find(x, role)]
        found.update(hop)
        front = {e.y for e in hop}
    require(len(found) <= 24, "reachability")
    return tuple(sorted(found, key=order, reverse=reverse))


def replay(edges, actions, stop=None):
    require(stop is None or type(stop) is int and stop >= 0, "cut")
    events = sorted(edges, key=order)
    require(len(set(events)) == len(events), "duplicate")
    require(set(events) == set(actions), "coverage")
    active = {}
    for e in events:
        a = actions[e]
        require(a in ACTIONS, "action")
        if stop is not None and e.t > stop:
            break
        key = (e.x, e.r)
        if a == WRITE:
            active[key] = e.y
        elif a == RETRACT:
            active.pop(key, None)
    return active


def walk(active, query):
    x, path = query
    if not x or not path:
        return NONE
    for r in path:
        x = active.get((x, r), NONE)
        if x == NONE:
            break
    return x


def row3(row):
    require(len(row) == 3 and all(type(z) in (int, Q) for z in row), "score")
    return tuple(map(Q, row))


def decide(row):
    row = row3(row)
    return ACTIONS[max(range(3), key=row.__getitem__)]


def margin(row):
    top, runner, _ = sorted(row3(row), reverse=True)
    return top - runner


def bounds():
    # ln(2) = 2 atanh(1/3). Geometric majorant on the positive tail.
    low, power, k = Q(0), Q(1, 3), 1
    while True:
        low += 2 * power / k
        power /= 9
        k += 2
        yield low, low + Q(9, 4) * power / k


def weak(row):
    gap = margin(row)
    for low, high in bounds():
        if gap <= low:
            return True
        if gap >= high:
            return False


def cyclic(rows):
    require(len(rows) == 3, "orbit")
    result = [Q(0)] * 3
    for i, source in enumerate(rows):
        row = row3(source)
        center = sum(row) / 3
        for c in range(3):
            result[c] += (row[(c + i) % 3] - center) / 3
    return tuple(result)


def mgc3(first, extra):
    if weak(first):
        return decide(cyclic([first, *extra()]))
    return decide(first)
