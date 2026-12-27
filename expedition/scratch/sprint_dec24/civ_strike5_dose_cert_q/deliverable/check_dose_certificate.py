"""Standalone replay of DoseCert-Q proofs. The statement pins are the trust anchor."""
import argparse
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent / "certificates"
PINS = {
    "phenytoin_periodic": "fa47d4074c2498e228496aa6b2895be2439442ea7006ba4af0693e6ce23ff216",
    "phenytoin_escalation": "a08a9f97ebcf211f5e55565ac707e910c10bf92fa3b3b5084d1e142c6f805f0b",
    "renal_safe": "f8df2f475d2c42491f5320c24612c34baf1805476c373623f7c41a7180aed38f",
    "renal_nominal": "51f31736631501e551b417f1afd29acaa854e0dd5ea883bb49c98af62a7776b9",
    "renal_low": "65d9d52c3ddf4281fa58b73511b0172135ab7ac4a74f03374d8c67733571151a",
    "cyp_reduced": "dc47507f23a7467795fe30000fd2a029e96f484cd175b446f3e20a4edf578e26",
    "cyp_standard": "8671c26b17bedd396a4c9cc4baffcf63f6af1204148cbe3fe397943c3bc88be6",
    "glucose_safe": "c156ddf9a0a35181181262fa6aa7f0fe77438828e3cdf4d05f6ec55b6d27ca7f",
    "glucose_excess": "854114c2a822602f5f3573007397250342d63d84965e6f1105ea8c822106c53b",
}
CODES = {"ACCEPT": 0, "MATH_REJECT": 1, "SCHEMA_REJECT": 2, "BINDING_MISMATCH": 3, "EXEC_ERROR": 4}
LIMIT = 2**20


class Schema(ValueError):
    pass


class Binding(ValueError):
    pass


class InvalidProof(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidProof(message)


def reject_number(token):
    raise Schema("numeric JSON token")


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise Schema("duplicate member")
    return obj


def strings_only(tree):
    if isinstance(tree, str):
        return
    if type(tree) not in (dict, list):
        raise Schema("only string leaves allowed")
    for v in tree.values() if isinstance(tree, dict) else tree:
        strings_only(v)


def fields(node, keys):
    if type(node) is not dict or set(node) != set(keys):
        raise Schema("wrong object members")


def array(items, size=None):
    if type(items) is not list or (size is not None and len(items) != size):
        raise Schema("wrong array shape")
    return items


def rational(token):
    if type(token) is not str or not re.fullmatch(r"-?[0-9]{1,64}(/[1-9][0-9]{0,63})?", token):
        raise Schema("bad rational")
    number = Fraction(token)
    if str(number) != token:
        raise Schema("noncanonical rational")
    return number


def bounds(value):
    a, b = map(rational, array(value, 2))
    if a > b:
        raise Schema("inverted interval")
    return a, b


def point(v):
    return v, v


def parameter(token):
    return bounds(token) if type(token) is list else point(rational(token))


def decode(raw, expected):
    if len(raw) > LIMIT:
        raise Schema("file too large")
    try:
        doc = json.loads(raw.decode("ascii"), object_pairs_hook=unique, parse_float=reject_number,
                         parse_int=reject_number, parse_constant=reject_number)
        strings_only(doc)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc:
        raise Schema("invalid or too deeply nested JSON") from exc
    fields(doc, ["statement", "statement_sha256", "proof"])
    st, tag = doc["statement"], doc["statement_sha256"]
    fields(st, ["version", "model", "claim", "units", "initial", "step",
                "schedule", "parameters", "bounds"])
    if type(tag) is not str or not re.fullmatch("[a-f0-9]{64}", tag):
        raise Schema("bad SHA-256")
    try:
        payload = json.dumps(st, separators=(",", ":"), sort_keys=True).encode("ascii")
    except RecursionError as exc:
        raise Schema("statement nesting") from exc
    digest = hashlib.sha256(payload).hexdigest()
    if digest != tag or digest not in PINS.values() or (expected and PINS.get(expected) != digest):
        raise Binding("statement does not match trusted digest")
    name = next(n for n in PINS if PINS[n] == digest)
    fields(doc["proof"], ["tubes", "results"])
    return name, st, doc["proof"]


# Pair arithmetic, with exact extrema of signed products.
def plus(*args):
    return sum(a for a, _ in args), sum(b for _, b in args)


def neg(x):
    return -x[1], -x[0]


def scale(k, x):
    return (k*x[0], k*x[1]) if k >= 0 else (k*x[1], k*x[0])


def mul(x, y):
    corners = [u*v for u in x for v in y]
    return min(corners), max(corners)


def reciprocal(x):
    require(x[0] > 0, "denominator domain")
    return Fraction(1, x[1]), Fraction(1, x[0])


def rounded(x, base):
    low, high = x
    return (Fraction((base*low.numerator)//low.denominator, base),
            Fraction(-((-base*high.numerator)//high.denominator), base))


def evaluator(st, rates):
    """Independently specialize the pinned ODEs. Return f and Df on a rectangle."""
    p = st["parameters"]
    model = st["model"]
    u = parameter(rates[0])
    if model == "phenytoin_mm":
        k, v = parameter(p["Km"]), parameter(p["Vmax"])
        inflow = mul(u, reciprocal(parameter(p["Vd"])))

        def evaluate(rect):
            c, = rect
            require(c[0] >= 0, "invalid saturable concentration")
            loss = (v[0]*c[0]/(c[0]+k[1]), v[1]*c[1]/(c[1]+k[0]))
            slope = (-v[1]*k[1]/(c[0]+k[0])**2, -v[0]*k[0]/(c[1]+k[1])**2)
            return [plus(inflow, neg(loss))], [[slope]]
    elif model == "vancomycin_2comp":
        a = parameter(p["k10"])
        b, c = rational(p["k12"]), rational(p["k21"])
        matrix = [[neg(plus(a, point(b))), point(c)], [point(b), point(-c)]]
        source = scale(1/rational(p["V1"]), u)

        def evaluate(rect):
            velocity = [plus(mul(row[0], rect[0]), mul(row[1], rect[1])) for row in matrix]
            velocity[0] = plus(source, velocity[0])
            return velocity, matrix
    elif model == "cyp_ddi_2drug":
        # Both pinned substrates have the same Km. Cancel it from the denominator.
        k = rational(p["Km1"])
        require(k == rational(p["Km2"]), "unequal substrate constants")
        v, w = rational(p["Vmax1"]), rational(p["Vmax2"])
        other = parameter(rates[1])

        def evaluate(rect):
            x, y = rect
            inv = reciprocal(plus(point(k), x, y))
            inv2 = mul(inv, inv)
            speed = [plus(u, scale(-v, mul(x, inv))), plus(other, scale(-w, mul(y, inv)))]
            matrix = [[scale(-v, mul(plus(point(k), y), inv2)), scale(v, mul(x, inv2))],
                      [scale(w, mul(y, inv2)), scale(-w, mul(plus(point(k), x), inv2))]]
            return speed, matrix
    elif model == "glucose_insulin_barrier":
        basal, a, b, c, n = [rational(p[t]) for t in ("Gb", "p1", "p2", "p3", "n")]

        def evaluate(rect):
            g, x, i = rect
            speed = [plus(point(a*basal), scale(-a, g), neg(mul(g, x)), u),
                     plus(scale(-b, x), scale(c, i)), scale(-n, i)]
            matrix = [[neg(plus(point(a), x)), neg(g), point(0)],
                      [point(0), point(-b), point(c)], [point(0), point(0), point(-n)]]
            return speed, matrix
    else:
        raise Schema("unsupported model")
    return evaluate


def propagate(state, region, dt, evaluate):
    velocity, jacobian = evaluate(region)
    for (l, r), (a, b), (v, w) in zip(region, state, velocity):
        require(l < a+min(0, dt*v) and b+max(0, dt*w) < r, "Picard inclusion")
    # Mean-value bound on the Euler map, as a sum of absolute row radii.
    centers = [(a+b)/2 for a, b in state]
    slope, _ = evaluate(list(map(point, centers)))
    answer = []
    for i, row in enumerate(jacobian):
        radius = 0
        for j, (a, b) in enumerate(state):
            norm = max(abs(int(i == j) + dt*d) for d in row[j])
            radius += norm*(b-a)/2
        second = plus(*(mul(d, v) for d, v in zip(row, velocity)))
        lower = centers[i]+dt*slope[i][0]-radius+dt**2*second[0]/2
        upper = centers[i]+dt*slope[i][1]+radius+dt**2*second[1]/2
        require(upper >= 0 and upper >= lower, "empty endpoint")
        answer.append(rounded((max(0, lower), upper), 4294967296))
    return answer


def verify(st, proof):
    claim = st["claim"]
    sched, lim, params = st["schedule"], st["bounds"], st["parameters"]
    initial = [parameter(x) for x in st["initial"]]
    step = rational(st["step"])
    dimension = len(initial)
    trap = claim == "periodic"
    renal = claim in ("auc_window", "auc_excess")
    reports = proof["results"]
    keys = {"range", "end"}
    if renal:
        keys.update(["auc24", "peak", "trough"])
    if claim == "runaway":
        keys.update(["before", "linear", "crossing"])
    if claim == "hypoglycemia":
        keys.add("at")
    fields(reports, keys)
    if trap:
        period = rational(sched["period"])
        phase, delta = rational(sched["offset"]), rational(sched["jitter"])
        require(0 < phase-delta < phase+delta < period, "invalid dose times")
        impulse = scale(rational(sched["bolus"]), reciprocal(parameter(params["Vd"])))
        events = [phase-delta, phase+delta]
    else:
        events = [None]
    if st["model"] == "glucose_insulin_barrier":
        initial[2] = plus(initial[2], bounds(sched["bolus"]))

    paths = array(proof["tubes"])
    require(len(paths) == len(events), "missing or extra path")
    minimum = [a for a, b in initial]
    maximum = [b for a, b in initial]
    max_lower, min_upper = initial[0]
    terminals = []
    area_l = area_r = Fraction(0)
    snapshots = {}
    for path, event in zip(paths, events):
        state = initial[:]
        index = 0
        time = Fraction(0)
        array(path)
        if trap:
            segments = [(period, ["0"])]
        else:
            segments = [(rational(length), rates) for length, rates in sched["segments"]]
        for span, rates in segments:
            require(span > 0 and span % step == 0, "event alignment")
            evaluate = evaluator(st, rates)
            for _ in range(span // step):
                if time == event:
                    state[0] = plus(state[0], impulse)
                require(index < len(path), "short path")
                rect = [bounds(pair) for pair in array(path[index], dimension)]
                state = propagate(state, rect, step, evaluate)
                index += 1
                time += step
                for j, (lo, hi) in enumerate(rect):
                    minimum[j] = min(minimum[j], lo, state[j][0])
                    maximum[j] = max(maximum[j], hi, state[j][1])
                if renal:
                    area_l += step*rect[0][0]
                    area_r += step*rect[0][1]
                    max_lower = max(max_lower, state[0][0])
                    min_upper = min(min_upper, state[0][1])
                if "before" in lim and time == rational(lim["before"]):
                    snapshots["before"] = rounded(state[0], 10000)
                if "at" in lim and time == rational(lim["at"]):
                    snapshots["at"] = rounded(state[0], 100)
        require(index == len(path), "extra tube rows")
        terminals.append(state)
    ranges = [rounded((max(0, a), b), 100) for a, b in zip(minimum, maximum)]
    ends = [rounded((min(x[0] for x in axis), max(x[1] for x in axis)), 10000)
            for axis in zip(*terminals)]
    for key, expected in (("range", ranges), ("end", ends)):
        received = [bounds(pair) for pair in array(reports[key], dimension)]
        require(received == expected, "wrong "+key)
    if trap:
        require(all(t % step == 0 for t in events), "jitter alignment")
        low, high = bounds(lim["C"])
        require(low <= ranges[0][0] <= ranges[0][1] <= high, "outside continuous window")
        require(initial[0][0] <= ends[0][0] <= ends[0][1] <= initial[0][1], "return fails")
    elif claim == "runaway":
        v, k, vol = [rational(params[q]) for q in ("Vmax", "Km", "Vd")]
        start = rational(st["initial"][0])
        base = rational(sched["baseline"])
        new = rational(sched["segments"][0][1][0])
        low, high = bounds(lim["C"])
        require(base*(k+start) == v*vol*start and new == v*vol, "equilibrium or capacity")
        linear = rational(reports["linear"])
        require(low <= linear < high and linear*base == start*new, "linear prediction")
        crossing = rational(reports["crossing"])
        require(2*v*k*crossing == (k+high)**2-(k+start)**2, "separated crossing time")
        require(rational(lim["before"]) < crossing < time and snapshots["before"][1] < high
                and ends[0][0] > high, "no strict crossing bracket")
    elif renal:
        require(time == 24 and rational(lim["MIC"]) == 1, "exposure convention")
        ref = bounds(sched["reference_k10"])
        a, b = parameter(params["k10"])
        require(ref[0] <= a <= b <= ref[1], "renal cohort")
        if claim == "auc_excess":
            require(a == b == ref[0], "not the lower renal corner")
        snapshots.update(auc24=rounded((area_l, area_r), 100),
                         peak=rounded((max_lower, maximum[0]), 100),
                         trough=rounded((minimum[0], min_upper), 100))
        l, r = snapshots["auc24"]
        floor, ceiling = bounds(lim["auc24"])
        require(floor <= l <= r <= ceiling if claim == "auc_window" else l > ceiling,
                "AUC claim unproved")
    elif claim in ("co_safe", "co_toxic"):
        solo = rational(sched["solo"])
        c = rational(st["initial"][0])
        require(solo*(rational(params["Km1"])+c) == rational(params["Vmax1"])*c,
                "baseline not stationary")
        rate = rational(sched["segments"][0][1][0])
        if claim == "co_safe":
            require(rate < solo, "dose not reduced")
            for key, (a, b) in zip(("C1", "C2"), ranges):
                low, high = bounds(lim[key])
                require(low <= a and b <= high, "coadministration bounds")
        else:
            require(rate == solo and ends[0][0] > bounds(lim["C1"])[1], "C1 escape")
    elif claim == "barrier":
        require(ranges[0][0] > rational(lim["minimum"]), "barrier lost")
    elif claim == "hypoglycemia":
        require(snapshots["at"][1] < rational(lim["minimum"]), "no hypoglycemia witness")
    else:
        raise Schema("unknown claim")
    for key, interval in snapshots.items():
        require(bounds(reports[key]) == interval, "incorrect "+key)
    return reports


def check_file(path, expected=None):
    try:
        with path.open("rb") as handle:
            name, st, proof = decode(handle.read(LIMIT+1), expected)
        results = verify(st, proof)
        return dict(status="ACCEPT", case=name, claim=st["claim"],
                    statement_sha256=PINS[name], results=results)
    except (Schema, Binding, InvalidProof) as exc:
        code = {Schema: "SCHEMA_REJECT", Binding: "BINDING_MISMATCH", InvalidProof: "MATH_REJECT"}
        return dict(status=code[type(exc)], reason=str(exc))
    except Exception as exc:
        return dict(status="EXEC_ERROR", reason=type(exc).__name__)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path)
    parser.add_argument("--all", action="store_true", help="check the entire pinned suite")
    parser.add_argument("--case", choices=sorted(PINS), help="require this statement on a single file")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.all == bool(args.path) or (args.case and args.all):
        parser.error("choose --all or one certificate path")
    if args.all:
        cases = {k: check_file(DIRECTORY / (k+".json"), k) for k in sorted(PINS)}
        try:
            if set(p.name for p in DIRECTORY.glob("*.json")) - {k+".json" for k in PINS}:
                cases["unexpected"] = dict(status="SCHEMA_REJECT", reason="extra certificate")
        except OSError:
            cases["directory"] = dict(status="EXEC_ERROR", reason="directory read")
        status = max((v["status"] for v in cases.values()), key=CODES.get)
        result = dict(status=status, cases=cases)
    else:
        stem = args.path.stem
        result = check_file(args.path, args.case or (stem if stem in PINS else None))
        status = result["status"]
    print(json.dumps(result, sort_keys=True, separators=(",", ":") if args.json else None,
                     indent=None if args.json else 2))
    return CODES[status]


if __name__ == "__main__":
    sys.exit(main())
