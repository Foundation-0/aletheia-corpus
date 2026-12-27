"""Exact certificate checker for flow networks, phase locking and frequency limits.

Every number is a fractions.Fraction or an int. A certificate is a tuple (kind, field, field, ...).
faults(cert) returns the list of obstruction tags, empty when the certificate is accepted. The Lean files in
lean/ define the same function on rationals and prove that an empty list implies the stated claim.

Command line: python3 -I -B grid_resilience_cert_checker.py certificate.json
The file holds one certificate as a JSON array. Fractions are strings such as "-3/5"; decimals are refused.
Exit status: 0 accepted, 1 rejected, 2 not a certificate.
"""

import json
import re
import sys
from fractions import Fraction as F

ZERO, ONE = F(0), F(1)
MAX_SIZE = 4096
NUMBER = re.compile(r"-?[0-9]{1,1000}(/[0-9]{1,1000})?")


class CertificateError(Exception):
    """The input is not a certificate at all (wrong kind, wrong arity, inexact number)."""


# Kind -> field types. grid: (nodes, lines), q: rational, n: index or count, lq, ln, lb: lists of rationals,
# indices and truth values, llq: list of lq, plans: list of ("reroute", lq) or ("bridge", lb),
# rounds: list of (angles, lines that trip).
KINDS = {
    "thomson": ("grid", "lq", "lq", "lq", "lq", "q"),
    "rayleigh": ("grid", "lq", "lq", "lq", "lq", "lq", "q", "q"),
    "wardrop": ("grid", "lq", "lq", "n", "n", "q", "lq", "lq", "lq", "lq", "q", "q"),
    "thermal": ("grid", "lq", "lq", "lq", "lq", "lq", "n"),
    "secure": ("grid", "lq", "lq", "lq", "lq", "plans"),
    "island": ("grid", "lq", "ln", "lb"),
    "cascade": ("grid", "lq", "lq", "lq", "lq", "n", "rounds", "lb"),
    "unsync": ("grid", "lq", "lq", "lb"),
    "cohesive": ("grid", "lq", "lq", "lq", "lq", "lq", "llq", "q"),
    "saddle": ("grid", "lq", "lq", "lq", "lq", "lq"),
    "lumped": ("q",) * 5,
    "governor": ("q",) * 5,
    "ramp": ("q",) * 4,
    "turbine": ("q",) * 7,
    "twoArea": ("q",) * 8,
    "undersized": ("q",) * 5,
    "run": ("q", "q", "q", "q", "q", "q", "n"),
    "placement": ("lq", "lq", "lq", "q", "q"),
}


# ---------------------------------------------------------------- reading a certificate

def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, F)):
        raise CertificateError("not an exact rational: %r" % (value,))
    return F(value)


def index(value):
    if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value <= MAX_SIZE:
        raise CertificateError("not an index between 0 and %d: %r" % (MAX_SIZE, value))
    return value


def truth(value):
    if not isinstance(value, bool):
        raise CertificateError("not a truth value: %r" % (value,))
    return value


def listing(value, length=None):
    if not isinstance(value, (list, tuple)):
        raise CertificateError("expected a sequence, got %s" % type(value).__name__)
    if len(value) > MAX_SIZE or (length is not None and len(value) != length):
        raise CertificateError("a sequence has the wrong length: %d" % len(value))
    return value


def convert(kind, value):
    if kind == "q":
        return rational(value)
    if kind == "n":
        return index(value)
    if kind == "lq":
        return tuple(rational(x) for x in listing(value))
    if kind == "ln":
        return tuple(index(x) for x in listing(value))
    if kind == "lb":
        return tuple(truth(x) for x in listing(value))
    if kind == "llq":
        return tuple(convert("lq", x) for x in listing(value))
    if kind == "grid":
        nodes, lines = listing(value, 2)
        return index(nodes), tuple(tuple(index(x) for x in listing(line, 2)) for line in listing(lines))
    if kind == "rounds":
        return tuple((convert("lq", a), convert("ln", b)) for a, b in (listing(r, 2) for r in listing(value)))
    out = []
    for item in listing(value):
        name, data = listing(item, 2)
        if name not in ("reroute", "bridge"):
            raise CertificateError("unknown plan: %r" % (name,))
        out.append((name, convert("lq" if name == "reroute" else "lb", data)))
    return tuple(out)


def normalize(cert):
    if not isinstance(cert, (list, tuple)) or not cert or not isinstance(cert[0], str) or cert[0] not in KINDS:
        raise CertificateError("unknown certificate kind")
    types = KINDS[cert[0]]
    if len(cert) != len(types) + 1:
        raise CertificateError("%s needs %d fields" % (cert[0], len(types)))
    return (cert[0],) + tuple(convert(t, x) for t, x in zip(types, cert[1:]))


def to_json(cert):
    def plain(x):
        if isinstance(x, F):
            return x.numerator if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)
        return [plain(y) for y in x] if isinstance(x, (list, tuple)) else x
    return json.dumps(plain(normalize(cert)))


def from_json(text):
    def refuse(token):
        raise CertificateError("decimal numbers are not exact: " + token[:40])

    def exact(x, top=False):
        if isinstance(x, list):
            return [exact(y) for y in x]
        if isinstance(x, str) and NUMBER.fullmatch(x):
            top_part, _, bottom = x.partition("/")
            if bottom and int(bottom) == 0:
                raise CertificateError("zero denominator")
            return F(int(top_part), int(bottom or "1"))
        return x

    try:
        data = json.loads(text, parse_float=refuse, parse_constant=refuse)
    except (ValueError, RecursionError) as problem:
        raise CertificateError("not JSON: %s" % type(problem).__name__)
    return normalize(exact(data))


# ---------------------------------------------------------------- networks

def at(values, i):
    """Entry i, or 0 past the end, as in the Lean file."""
    return values[i] if i < len(values) else ZERO


def over(a, b):
    """Division with a / 0 = 0, as in the Lean file."""
    return a / b if b != 0 else ZERO


class Net:
    def __init__(self, nodes, lines):
        self.n, self.lines, self.m = nodes, lines, len(lines)

    def closed(self):
        return all(s < self.n and t < self.n for s, t in self.lines)

    def drop(self, v, e):
        s, t = self.lines[e]
        return at(v, s) - at(v, t)

    def carries(self, p, flow):
        """Net outflow of every node equals its injection. flow is a list with one number per line."""
        out = {}
        for (s, t), f in zip(self.lines, flow):
            out[s] = out.get(s, ZERO) + f
            out[t] = out.get(t, ZERO) - f
        return all(out.get(i, ZERO) == p(i) for i in range(self.n))

    def flows(self, b, v):
        return [at(b, e) * self.drop(v, e) for e in range(self.m)]

    def solves(self, b, p, v):
        return self.carries(lambda i: at(p, i), self.flows(b, v))

    def transfers(self, b, s, t, h):
        return self.carries(lambda i: F(int(i == s) - int(i == t)), self.flows(b, h))

    def crossing(self, side):
        return [e for e, (s, t) in enumerate(self.lines) if inside(side, s) != inside(side, t)]

    def exported(self, side, p):
        return sum((at(p, i) for i in range(self.n) if inside(side, i)), ZERO)

    def energy(self, r, flow):
        return sum((at(r, e) * f * f for e, f in enumerate(flow)), ZERO)

    def quadratic(self, c, x):
        return sum((c[e] * self.drop(x, e) ** 2 for e in range(self.m)), ZERO)

    def sine(self, x, y, e):
        s, t = self.lines[e]
        return at(y, s) * at(x, t) - at(x, s) * at(y, t)

    def cosine(self, x, y, e):
        s, t = self.lines[e]
        return at(x, s) * at(x, t) + at(y, s) * at(y, t)


def inside(side, i):
    return i < len(side) and side[i]


def within(limit, x):
    return -limit <= x <= limit


def demand(s, t, d):
    return lambda i: d * (int(i == s) - int(i == t))


def midpoint_run(M, D, k, h, P, steps):
    """Frequency and governor output after the given number of midpoint steps from rest."""
    w, g = ZERO, ZERO
    size = 4 * M + 2 * h * D + h * h * k
    for _ in range(steps):
        a = over(4 * M * w + 2 * h * (g - P), size)
        w, g = 2 * a - w, g - h * k * a
    return w, g


# ---------------------------------------------------------------- the checker

def faults(cert):
    cert = normalize(cert)
    kind, f = cert[0], cert[1:]
    out = []

    def need(ok, tag):
        if not ok:
            out.append(tag)

    def sizes(per_node, per_line, extra=True):
        need(all(len(x) == net.n for x in per_node) and all(len(x) == net.m for x in per_line) and extra,
             "lengthMismatch")

    if kind not in ("lumped", "governor", "ramp", "turbine", "twoArea", "undersized", "run", "placement"):
        net = Net(*f[0])
        base = Net(f[0][0], f[0][1][:-1])
        lines = range(net.m)

    if kind == "thomson":
        _, r, p, v, flow, E = f
        used = [at(flow, e) for e in lines]
        need(net.closed(), "badNetwork")
        sizes((p, v), (r, flow))
        need(all(at(r, e) > 0 for e in lines), "badResistance")
        need(all(at(r, e) * used[e] == net.drop(v, e) for e in lines), "ohmViolated")
        need(net.carries(lambda i: at(p, i), used), "kclViolated")
        need(net.energy(r, used) == E, "wrongEnergy")

    elif kind == "rayleigh":
        _, r, r2, p, v, v2, E, E2 = f
        flow = [over(net.drop(v, e), at(r, e)) for e in lines]
        flow2 = [over(net.drop(v2, e), at(r2, e)) for e in lines]
        need(net.closed(), "badNetwork")
        sizes((p, v, v2), (r, r2))
        need(all(at(r, e) > 0 and at(r2, e) > 0 for e in lines), "badResistance")
        need(all(at(r2, e) <= at(r, e) for e in lines), "resistanceRaised")
        need(all(net.carries(lambda i: at(p, i), x) for x in (flow, flow2)), "kclViolated")
        need(net.energy(r, flow) == E and net.energy(r2, flow2) == E2, "wrongEnergy")

    elif kind == "wardrop":
        _, a, c, s, t, d, flow, w, flow2, w2, T, T2 = f
        states = ((base, flow, w), (net, flow2, w2))
        open_shortcut = slack_used = negative = False
        for part, x, times in states:
            for e, (i, j) in enumerate(part.lines):
                arrival = at(times, i) + at(a, e) * at(x, e) + at(c, e)
                negative |= at(x, e) < 0
                open_shortcut |= at(times, j) > arrival
                slack_used |= at(x, e) > 0 and arrival > at(times, j)
        need(net.closed() and net.m > 0 and s < net.n and t < net.n, "badNetwork")
        sizes((w, w2), (a, c, flow2), len(flow) + 1 == net.m)
        need(all(at(a, e) >= 0 for e in lines) and d > 0, "badDelay")
        need(all(part.carries(demand(s, t, d), [at(x, e) for e in range(part.m)]) for part, x, _ in states),
             "kclViolated")
        need(not negative, "negativeFlow")
        need(not open_shortcut, "shortcutOpen")
        need(not slack_used, "usedNotTight")
        need(at(w, t) - at(w, s) == T and at(w2, t) - at(w2, s) == T2, "wrongTime")
        need(T < T2, "noParadox")

    elif kind == "thermal":
        _, b, C, p, v, v2, e = f
        need(net.closed() and net.m > 0 and e < base.m, "badNetwork")
        sizes((p, v, v2), (b, C))
        need(all(at(b, i) > 0 for i in lines), "badSusceptance")
        need(base.solves(b, p, v) and net.solves(b, p, v2), "kclViolated")
        need(all(within(at(C, i), x) for i, x in enumerate(base.flows(b, v))), "intactOverload")
        load = at(b, e) * (net.drop(v2, e) if e < net.m else ZERO)
        need(not within(at(C, e), load), "noOverload")

    elif kind == "secure":
        _, b, C, p, v, plans = f
        flow = net.flows(b, v)
        transfer = share = loads = bridges = True
        for l, (s, t) in enumerate(net.lines):
            name, data = plans[l] if l < len(plans) else ("bridge", ())
            if name == "reroute":
                unit = net.flows(b, data)
                transfer &= net.transfers(b, s, t, data)
                share &= unit[l] != 1
                loads &= all(e == l or within(at(C, e), flow[e] + over(unit[e], 1 - unit[l]) * flow[l]) for e in lines)
            else:
                bridges &= inside(data, s) != inside(data, t) and all(e == l for e in net.crossing(data))
        need(net.closed(), "badNetwork")
        sizes((p, v), (b, C, plans), all(len(data) == net.n for _, data in plans))
        need(all(at(b, e) > 0 for e in lines), "badSusceptance")
        need(net.solves(b, p, v), "kclViolated")
        need(all(within(at(C, e), flow[e]) for e in lines), "intactOverload")
        need(transfer, "badTransfer")
        need(share, "islanding")
        need(loads, "outageOverload")
        need(bridges, "notABridge")

    elif kind == "island":
        _, p, dead, side = f
        need(net.closed(), "badNetwork")
        sizes((p, side), ())
        need(all(e in dead for e in net.crossing(side)), "cutNotSevered")
        need(net.exported(side, p) != 0, "cutBalanced")

    elif kind == "cascade":
        _, b, C, p, v, first, rounds, side = f
        gone, balanced, right = {first}, net.solves(b, p, v), True
        for angles, trips in rounds:
            live = [ZERO if e in gone else at(b, e) for e in lines]
            flow = net.flows(live, angles)
            balanced &= net.solves(live, p, angles)
            hot = tuple(e for e in lines if e not in gone and not within(at(C, e), flow[e]))
            right &= hot == trips and trips != ()
            gone |= set(trips)
        need(net.closed() and first < net.m, "badNetwork")
        sizes((p, v, side), (b, C), all(len(angles) == net.n for angles, _ in rounds))
        need(all(at(b, e) > 0 for e in lines), "badSusceptance")
        need(balanced, "kclViolated")
        need(all(-at(C, e) < x < at(C, e) for e, x in enumerate(net.flows(b, v))), "intactOverload")
        need(right, "wrongTrip")
        need(all(e in gone for e in net.crossing(side)), "cutNotSevered")
        need(net.exported(side, p) != 0, "cutBalanced")

    elif kind == "unsync":
        _, k, P, side = f
        need(net.closed(), "badNetwork")
        sizes((P, side), (k,))
        need(all(at(k, e) >= 0 for e in lines), "badCoupling")
        capacity = sum((at(k, e) for e in net.crossing(side)), ZERO)
        need(not within(capacity, net.exported(side, P)), "cutNotViolated")

    elif kind in ("cohesive", "saddle"):
        _, k, P, x, y = f[:5]
        weight = [at(k, e) * net.cosine(x, y, e) for e in lines]
        need(net.closed(), "badNetwork")
        if kind == "cohesive":
            q, routes, margin = f[5:]
            sizes((P, x, y, q, routes), (k,), all(len(g) == net.m for g in routes))
        else:
            z = f[5]
            sizes((P, x, y, z), (k,))
        need(all(at(k, e) > 0 for e in lines), "badCoupling")
        need(all(at(x, i) ** 2 + at(y, i) ** 2 == 1 for i in range(net.n)), "notUnit")
        need(net.carries(lambda i: at(P, i), [at(k, e) * net.sine(x, y, e) for e in lines]), "powerMismatch")
        if kind == "cohesive":
            route = [routes[i] if i < len(routes) else () for i in range(net.n)]
            need(all(net.cosine(x, y, e) > 0 for e in lines), "notCohesive")
            need(all(net.carries(lambda j, i=i: int(i == j) - at(q, j), [at(g, e) for e in lines])
                     for i, g in enumerate(route)), "badRoute")
            need(margin > 0, "badMargin")
            cost = sum((over(at(g, e) ** 2, weight[e]) for g in route for e in lines), ZERO)
            need(margin * cost <= 1, "marginTooLarge")
        else:
            need(sum((at(z, i) for i in range(net.n)), ZERO) == 0, "notCentered")
            need(net.quadratic(weight, z) < 0, "notNegative")

    elif kind == "lumped":
        M, D, P, R, W = f
        need(M > 0 and D > 0 and P >= 0, "badParameters")
        need(P <= M * R, "rocofTooFast")
        need(P <= D * W, "droopTooWeak")

    elif kind == "governor":
        M, k, P, R, W = f
        need(M > 0 and k > 0 and P >= 0 and W >= 0, "badParameters")
        need(P <= M * R, "rocofTooFast")
        need(P * P <= k * M * W * W, "nadirTooLow")

    elif kind == "ramp":
        M, r, P, W = f
        need(M > 0 and r > 0 and P >= 0, "badParameters")
        need(P * P <= 2 * r * M * W, "nadirTooLow")

    elif kind == "turbine":
        M, D, k, T, P, R, W = f
        room = (D + k) * W - P
        need(M > 0 and D >= 0 and k > 0 and T > 0 and P >= 0, "badParameters")
        need(P <= M * R, "rocofTooFast")
        need(room >= 0, "droopTooWeak")
        need(P * P * (M + T * k) <= M * room * room, "nadirTooLow")

    elif kind == "twoArea":
        M1, M2, D1, D2, T, P, R, W = f
        room = (D1 + D2) * W - P
        load = P * P * (T * (M1 + M2) + D2 * D2)
        need(M1 > 0 and M2 > 0 and D1 >= 0 and D2 >= 0 and D1 + D2 > 0 and T > 0 and P >= 0 and R >= 0,
             "badParameters")
        need(P <= M1 * R and P * P <= M1 * M2 * R * R, "rocofTooFast")
        need(room >= 0, "droopTooWeak")
        need(load <= T * M1 * room * room and load <= T * M2 * room * room, "nadirTooLow")

    elif kind == "undersized":
        M, k, P, R, W = f
        need(M > 0 and k > 0 and P >= 0 and W >= 0, "badParameters")
        need(P > M * R or P * P > k * M * W * W, "noViolation")

    elif kind == "run":
        M, D, k, h, P, W, steps = f
        need(M > 0 and D >= 0 and k > 0 and h > 0, "badParameters")
        need(not within(W, midpoint_run(M, D, k, h, P, steps)[0]), "noViolation")

    elif kind == "placement":
        M, P, x, R, total = f
        areas = range(len(M))
        shortfall = sum((max(over(at(P, i), R) - M[i], ZERO) for i in areas), ZERO)
        added = sum((at(x, i) for i in areas), ZERO)
        need(R > 0, "badParameters")
        need(len(P) == len(M) and len(x) == len(M), "lengthMismatch")
        need(all(at(x, i) >= 0 for i in areas), "negativeInertia")
        need(all(at(P, i) <= (M[i] + at(x, i)) * R for i in areas), "areaUnderInertia")
        need(added == total, "wrongTotal")
        need(added <= shortfall, "notMinimal")
    return out


def accepted(cert):
    return not faults(cert)


def main(argv):
    if len(argv) != 1:
        sys.stderr.write("usage: grid_resilience_cert_checker.py certificate.json\n")
        return 2
    try:
        with open(argv[0], encoding="utf-8") as source:
            found = faults(from_json(source.read()))
    except (CertificateError, OSError, UnicodeDecodeError) as problem:
        sys.stderr.write("not a certificate: %s\n" % problem)
        return 2
    print("accepted" if not found else "rejected: " + " ".join(found))
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
