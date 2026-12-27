"""Exact controls. Only the tests load both implementations.

An independent alternating sum checks every Arrhenius argument encountered
by the checker. Replay tube steps with interval expressions and those rates.
"""
import ast
import importlib.util
import json
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
S = 1 << 288


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def subject(name):
    path = ROOT / (name + ".py")
    for node in ast.walk(ast.parse(path.read_bytes())):
        if (isinstance(node, ast.Assert)
                or isinstance(node, ast.Constant) and type(node.value) in (float, complex)
                or isinstance(node, ast.Name) and node.id in {"float", "math"}
                or isinstance(node, ast.ImportFrom) and node.module == "math"
                or isinstance(node, ast.alias) and node.name == "math"):
            raise RuntimeError("inexact or removable operation in " + name)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@cache
def exponential(u):
    """Exp(+u) via reciprocals of exact odd/even sums for exp(-u/1024)."""
    require(0 <= u <= 400, "reference domain")
    x = -u / 1024
    a, b = x.numerator, x.denominator
    # Numerator over k! b**k. The last two sums enclose exp(x)
    # since successive absolute terms decrease, including at u=400.
    num = den = power = 1
    for k in range(1, 34):
        power *= a
        num = num * k * b + power
        den *= k * b
        if k == 32:
            low = (den * S) // num
    high = (den * S + num - 1) // num
    for _ in range(10):
        low = low**2 // S
        high = (high**2 + S - 1) // S
    require(S <= low <= high, "reference order")
    return Q(low, S), Q(high, S)


def check_rates(checker, engine):
    @cache
    def check(A, u):
        lo, hi = exponential(u)
        bottom = Q(checker.growth(u, False), checker.GRID)
        top = Q(checker.growth(u, True), checker.GRID)
        require(0 < bottom <= lo <= hi <= top, "growth misses reference")
        require(1 / top <= 1 / hi <= 1 / lo <= 1 / bottom, "reciprocal direction")
        # Evaluate the generator at exactly this argument, with unit temperature.
        l = Q(engine.scaled_exp(A, u, engine.ONE, False), engine.ONE)
        h = Q(engine.scaled_exp(A, u, engine.ONE, True), engine.ONE)
        require(l <= A / hi <= A / lo <= h, "generator misses reference")
        return A / hi, A / lo

    eps = Q(1, 1 << 130)
    starts = {Q(0), eps, Q(1, 3), Q(400) - eps, Q(400)}
    for i in range(10):
        starts.update(Q(1 << i, 2) + delta for delta in (-eps, 0, eps))
    for u in starts:
        check(Q(1), u)
    for u in (-eps, 400 + eps):
        for side in (False, True):
            try:
                checker.growth(u, side)
            except checker.MathReject:
                continue
            raise RuntimeError("unsupported argument")
    for a in range(-47, 48):
        for b in range(1, 32):
            q = Q(a, b)
            require(checker.floor_ratio(a, b) <= q <= checker.ceil_ratio(a, b), "signed snap")

    rate = checker.Kinetics.rate
    def checked(self, i, T, above):
        value = rate(self, i, T, above)
        lo, hi = check(self.A[i], self.theta[i] / T)
        require(value >= hi if above else value <= lo, "checker rate misses reference")
        return value

    checker.Kinetics.rate = checked
    try:
        for kind in checker.KINDS:
            checker.verify_bytes((ROOT / "certificates" / (kind + ".json")).read_bytes(),
                                 expected=kind)
    finally:
        checker.Kinetics.rate = rate
    print("exp controls", len(starts), "boundary/interior values,",
          check.cache_info().currsize - len(starts), "distinct (prefactor, exponent) pairs")


class Interval:
    def __init__(self, lo, hi=None):
        self.a = Q(lo)
        self.b = self.a if hi is None else Q(hi)
        require(self.a <= self.b, "reversed interval")

    def __add__(self, other):
        return Interval(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Interval(self.a - other.b, self.b - other.a)

    def __mul__(self, other):
        terms = [x * y for x in (self.a, self.b) for y in (other.a, other.b)]
        return Interval(min(terms), max(terms))

    def covers(self, other):
        return self.a <= other.a and other.b <= self.b


@cache
def kinetic(A, theta, cold, hot):
    return Interval(A / exponential(theta / cold)[1], A / exponential(theta / hot)[0])


def replay(st, proof):
    """Independent interval replay on the published physical data."""
    I = Interval
    sc = st["scenario"]
    n = int(sc.get("cells", "1"))
    ambient = I(sc["ambient_K"])
    t0 = Q(sc["initial_K"])
    p = I(sc.get("heat_W", sc.get("abuse_heat_W")))
    g = I(sc.get("gap_conductance_W_per_K", "0"))
    loss = I(next(sc[k] for k in ("degraded_cooling_W_per_K", "cooling_off_W_per_K",
                                  "cooling_W_per_K") if k in sc))
    cell = st["cell"]
    C = Q(cell["heat_capacity_J_per_K"])
    rad = I(Q(cell["emissive_area_m2"]) * Q(cell["stefan_boltzmann_W_per_m2_K4"]))
    reactions = [(Q(r["prefactor_per_s"]), Q(r["activation_J_per_mol"]) /
                  Q(cell["gas_constant_J_per_mol_K"]), I(r["heat_J"])) for r in cell["reactions"]]
    active = range(int(n > 1), n)
    neighbours = [[i for i in range(n) if abs(j-i) == 1] for j in range(n)]
    indices = [(j, n + 4 * pos + i, *rx) for pos, j in enumerate(active)
               for i, rx in enumerate(reactions)]
    X = [I(t0)] * n + [I(0)] * len(indices)
    X[0] = I(t0 + Q(sc.get("cell1_release_J", "0")) / C)

    def field(B, h=None):
        v = [None] * len(X)
        for j, adj in enumerate(neighbours):
            t = B[j]
            v[j] = p - loss * (t - ambient) - rad * (t*t*t*t - ambient*ambient*ambient*ambient)
            for i in adj:
                v[j] = v[j] + g * (B[i] - t)
            if h is not None:
                require(h * (loss.b + len(adj)*g.b + 4*rad.b*t.b**3) <= C, "thermal step")
        for j, c, A, theta, H in indices:
            k = kinetic(A, theta, B[j].a, B[j].b)
            if h is not None:
                require(h*k.b <= 1, "reaction step")
            v[c] = k * (I(1) - B[c])
            v[j] = v[j] + H * v[c]
        return [x * I(1/C) for x in v[:n]] + v[n:]

    time = Q(0)
    for row in proof["tube"]:
        B = [I(*z) for z in row["enclosure"]]
        Y = [I(*z) for z in row["next"]]
        h = Q(row["h"])
        require(h > 0 and len(B) == len(X) == len(Y), "bad step")
        v = field(B, h)
        D = [None] * len(X)
        for j, adj in enumerate(neighbours):
            t = B[j]
            D[j] = I(0) - (loss + I(4)*rad*t*t*t) * v[j]
            for i in adj:
                D[j] = D[j] + g * (v[i] - v[j])
        for j, c, A, theta, H in indices:
            t = B[j]
            k = kinetic(A, theta, t.a, t.b)
            D[c] = k * (I(theta/t.b**2, theta/t.a**2) * v[j] * (I(1) - B[c]) - v[c])
            D[j] = D[j] + H * D[c]
        # Temperatures use opposite reactant corners. Reactant endpoints
        # use the same side for both their temperature and consumption.
        endpoints = []
        for upper in (False, True):
            same = [I(x.b if upper else x.a) for x in X]
            opposite = [I(x.a if upper else x.b) for x in X]
            slopes = field(same[:n] + opposite[n:])[:n] + field(same)[n:]
            endpoints.append([x + I(h)*f for x, f in zip(same, slopes)])
        for j, x in enumerate(X):
            swept = x + I(0, h)*v[j]
            end = I(endpoints[0][j].a, endpoints[1][j].b)
            end = end + I(h*h/2) * D[j] * I(1/C if j < n else 1)
            if j < n:
                require(B[j].a < swept.a and swept.b < B[j].b, "temperature containment")
            else:
                require(B[j].a <= x.a and (swept.b < B[j].b or B[j].b == 1), "z containment")
                end = I(max(x.a, end.a), min(1, end.b))
            require(Y[j].covers(end), "Taylor endpoint")
        X = Y
        time += h
    print(st["kind"], len(proof["tube"]), "steps through", time, "s")


def main():
    check_rates(subject("check_battery_certificate"), subject("battery_cert_engine"))
    for path in sorted((ROOT / "certificates").glob("*.json")):
        doc = json.loads(path.read_bytes())
        if "tube" in doc["proof"]:
            replay(doc["statement"], doc["proof"])
    print("PASS")


if __name__ == "__main__":
    main()
