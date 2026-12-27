"""Produce DoseCert-Q interval proofs for synthetic, fixed mathematical benchmarks."""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GRID = 1 << 32
PH = "phenytoin_mm"
VA = "vancomycin_2comp"
CY = "cyp_ddi_2drug"
GL = "glucose_insulin_barrier"


class Ball:
    """Closed rational interval. Arithmetic is exact until an explicit grid operation."""

    def __init__(self, low, high=None):
        self.a = Q(low)
        self.b = self.a if high is None else Q(high)
        if self.a > self.b:
            raise ValueError("reversed enclosure")

    def __neg__(self):
        return Ball(-self.b, -self.a)

    def __add__(self, other):
        v = ball(other)
        return Ball(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-ball(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        v = ball(other)
        values = (self.a*v.a, self.a*v.b, self.b*v.a, self.b*v.b)
        return Ball(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = ball(other)
        if v.a <= 0:
            raise ValueError("expected positive divisor")
        return self * Ball(1/v.b, 1/v.a)

    def __rtruediv__(self, other):
        return ball(other) / self

    def center(self):
        return (self.a+self.b)/2

    def covers(self, other):
        return self.a <= other.a and other.b <= self.b

    def hull(self, other):
        return Ball(min(self.a, other.a), max(self.b, other.b))

    def snap(self, grid=GRID):
        return Ball(Q(self.a*grid // 1, grid), Q(-(-self.b*grid // 1), grid))

    def pair(self):
        return [str(self.a), str(self.b)]


def ball(value):
    if isinstance(value, Ball):
        return value
    if isinstance(value, list):
        return Ball(*value)
    return Ball(value)


def dynamics(s, input_rates):
    """Return the vector field and its interval Jacobian for one smooth segment."""
    p = {k: ball(v) for k, v in s["parameters"].items()}
    r = list(map(ball, input_rates))
    kind = s["model"]
    if kind == PH:
        v, k = p["Vmax"], p["Km"]
        u = r[0]/p["Vd"]

        def field(x):
            c, = x
            # The eliminated fraction increases with C and decreases with Km.
            if c.a < 0:
                raise ValueError("negative MM domain")
            sat = Ball(c.a/(k.b+c.a), c.b/(k.a+c.b))
            return [u-v*sat]

        def jac(x):
            d = k+x[0]
            return [[-v*k/(d*d)]]
    elif kind == VA:
        a, b, c = p["k10"], p["k12"], p["k21"]
        u = r[0]/p["V1"]

        def field(x):
            return [u-(a+b)*x[0]+c*x[1], b*x[0]-c*x[1]]

        def jac(x):
            return [[-a-b, c], [b, -c]]
    elif kind == CY:
        k = [p["Km1"], p["Km2"]]
        v = [p["Vmax1"], p["Vmax2"]]

        def field(x):
            d = 1+x[0]/k[0]+x[1]/k[1]
            return [r[i]-v[i]*x[i]/k[i]/d for i in range(2)]

        def jac(x):
            z = [x[i]/k[i] for i in range(2)]
            d = 1+z[0]+z[1]
            return [[v[i]*(z[i] if i != j else -(1+z[1-i]))/k[j]/(d*d)
                     for j in range(2)] for i in range(2)]
    elif kind == GL:
        a, b, c, d = (p[key] for key in ("p1", "p2", "p3", "n"))

        def field(x):
            g, remote, insulin = x
            return [a*(p["Gb"]-g)-remote*g+r[0], c*insulin-b*remote, -d*insulin]

        def jac(x):
            return [[-a-x[1], -x[0], Ball(0)], [Ball(0), -b, c],
                    [Ball(0), Ball(0), -d]]
    else:
        raise ValueError("unknown model")
    return field, jac


def advance(x, h, field, jac):
    # Inflate failed trial boxes. Only verified strict inclusions leave this loop.
    box = x
    for _ in range(16):
        speeds = field(box)
        trial = [u + Ball(0, h)*v for u, v in zip(x, speeds)]
        if all(b.a < w.a and w.b < b.b for b, w in zip(box, trial)):
            break
        box = []
        for u, w in zip(x, trial):
            pad = ((u.a-w.a)+(w.b-u.b))/8 + Q(1, GRID)
            box.append((w+Ball(-pad, pad)).snap())
    else:
        raise ValueError("Picard inclusion failed")
    # Center the Euler map before bounding the second derivative remainder.
    m = [Ball(u.center()) for u in x]
    out = []
    for i, (row, velocity) in enumerate(zip(jac(box), field(m))):
        y = m[i] + h*velocity
        acc = Ball(0)
        for j, entry in enumerate(row):
            y += ((1 if i == j else 0)+h*entry)*(x[j]-m[j])
            acc += entry*speeds[j]
        y = (y + h*h/2*acc).snap()
        if y.b < 0:
            raise ValueError("nonnegative state lost")
        out.append(Ball(max(0, y.a), y.b))
    return box, out


def plans(s):
    """Enumerate exact smooth segments as duration, rates, jump after segment."""
    t = s["schedule"]
    if s["claim"] == "periodic":
        for sign in (-1, 1):
            delay = Q(t["offset"])+sign*Q(t["jitter"])
            yield [(delay, ["0"], ball(t["bolus"])/ball(s["parameters"]["Vd"])),
                   (Q(t["period"])-delay, ["0"], None)]
    else:
        yield [(Q(duration), rates, None) for duration, rates in t["segments"]]


def report(s):
    model, goal, limits = s["model"], s["claim"], s["bounds"]
    h = Q(s["step"])
    initial = list(map(ball, s["initial"]))
    if model == GL:
        initial[2] += ball(s["schedule"]["bolus"])
    paths, final = [], []
    envelope = initial[:]
    area = Ball(0)
    peak_floor, trough_ceiling = initial[0].a, initial[0].b
    evidence = {}
    for segments in plans(s):
        x = initial[:]
        elapsed = Q(0)
        path = []
        for duration, rates, jump in segments:
            field, jac = dynamics(s, rates)
            if duration % h:
                raise ValueError("grid misses event")
            for _ in range(duration // h):
                box, x = advance(x, h, field, jac)
                path.append([b.pair() for b in box])
                elapsed += h
                envelope = [v.hull(b).hull(u) for v, b, u in zip(envelope, box, x)]
                if model == VA:
                    area += h*box[0]
                    peak_floor = max(peak_floor, x[0].a)
                    trough_ceiling = min(trough_ceiling, x[0].b)
                if goal == "runaway" and elapsed == Q(limits["before"]):
                    evidence["before"] = x[0].snap(10000).pair()
                if goal == "hypoglycemia" and elapsed == Q(limits["at"]):
                    evidence["at"] = x[0].snap(100).pair()
            if jump is not None:
                x[0] += jump
                envelope[0] = envelope[0].hull(x[0])
        paths.append(path)
        final.append(x)
    ends = [Ball(min(z.a for z in col), max(z.b for z in col)) for col in zip(*final)]
    evidence["range"] = [Ball(max(0, b.a), b.b).snap(100).pair() for b in envelope]
    evidence["end"] = [b.snap(10000).pair() for b in ends]
    if model == VA:
        evidence["auc24"] = area.snap(100).pair()
        evidence["peak"] = Ball(peak_floor, envelope[0].b).snap(100).pair()
        evidence["trough"] = Ball(envelope[0].a, trough_ceiling).snap(100).pair()
    if goal == "runaway":
        t = s["schedule"]
        start, ceiling = initial[0].a, Q(limits["C"][1])
        k, v = (Q(s["parameters"][key]) for key in ("Km", "Vmax"))
        evidence["crossing"] = str((ceiling-start)*(k+(ceiling+start)/2)/(v*k))
        evidence["linear"] = str(initial[0].a*Q(t["segments"][0][1][0])/Q(t["baseline"]))
    if goal == "periodic":
        if not initial[0].covers(ends[0]) or not ball(limits["C"]).covers(envelope[0]):
            raise ValueError("candidate fails trapping test")
    return {"tubes": paths, "results": evidence}


def benchmark(model, goal, parameters, initial, step, schedule, bounds):
    units = {
        PH: dict(time="h", C="mg/L", Km="mg/L", Vmax="mg/(L*h)", Vd="L", bolus="mg", rate="mg/h"),
        VA: dict(time="h", C="mg/L", k="1/h", V1="L", rate="mg/h", auc24="mg*h/L", MIC="mg/L"),
        CY: dict(time="h", C="mg/L", Km="mg/L", Vmax="mg/(L*h)", rate="mg/(L*h)"),
        GL: dict(time="h", G="mg/dL", X="1/h", I="normalized", bolus="normalized",
                 meal="mg/(dL*h)", p1="1/h", p2="1/h", p3="1/h^2", n="1/h"),
    }
    return dict(version="DoseCert-Q/1", model=model, claim=goal, units=units[model],
                parameters=parameters, initial=initial, step=step, schedule=schedule,
                bounds=bounds)


def cases():
    # Propose maintenance from mean elimination at the target, rounded to 5 mg.
    p = dict(Vmax=["79/250", "159/500"], Km=["79/20", "81/20"], Vd=["199/4", "201/4"])
    vmax, km, volume = [ball(v).center() for v in p.values()]
    dose = 5*round(24*volume*vmax*15/(km+15)/5)
    yield "phenytoin_periodic", benchmark(
        PH, "periodic", p, [["27/2", "33/2"]], "1/4",
        dict(period="24", offset="12", jitter="1", bolus=str(dose)), dict(C=["10", "20"]))
    yield "phenytoin_escalation", benchmark(
        PH, "runaway", dict(Vmax="1/3", Km="4", Vd="50"), ["12"], "1",
        dict(baseline="25/2", segments=[["121", ["50/3"]]]), dict(C=["10", "20"], before="119"))
    for name, goal, renal in [("renal_safe", "auc_window", ["13/100", "17/100"]),
                               ("renal_nominal", "auc_window", "3/20"),
                               ("renal_low", "auc_excess", "2/25")]:
        yield name, benchmark(
            VA, goal, dict(k10=renal, k12="1/10", k21="1/10", V1="30"),
            ["15", "20"], "1/8",
            dict(segments=[["2", ["500"]], ["10", ["0"]]]*2,
                 reference_k10=["2/25", "17/100"]),
            dict(auc24=["400", "600"], MIC="1"))
    for name, goal, rate in [("cyp_reduced", "co_safe", "1/2"), ("cyp_standard", "co_toxic", "3/4")]:
        yield name, benchmark(
            CY, goal, dict(Km1="4", Km2="4", Vmax1="1", Vmax2="1"), ["12", "0"], "1/4",
            dict(segments=[["72", [rate, ["49/100", "51/100"]]]], solo="3/4"),
            dict(C1=["9", "20"], C2=["0", "16"]))
    for name, goal, bolus in [("glucose_safe", "barrier", ["1", "11/10"]),
                              ("glucose_excess", "hypoglycemia", ["4", "21/5"])]:
        yield name, benchmark(
            GL, goal, dict(Gb="100", p1="2/5", p2="1", p3="1/2", n="3/2"),
            ["100", "0", "0"], "1/16",
            dict(bolus=bolus, segments=[["1", [["18", "22"]]], ["5", ["0"]]]),
            dict(minimum="70", **({"at": "2"} if goal == "hypoglycemia" else {})))


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def main():
    directory = ROOT / "certificates"
    directory.mkdir(exist_ok=True)
    for name, statement in cases():
        digest = hashlib.sha256(canonical(statement).encode("ascii")).hexdigest()
        cert = dict(statement=statement, statement_sha256=digest, proof=report(statement))
        (directory / (name+".json")).write_text(canonical(cert)+"\n", encoding="ascii")
        print(name, digest, cert["proof"]["results"])


if __name__ == "__main__":
    main()
