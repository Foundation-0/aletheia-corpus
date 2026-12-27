#!/usr/bin/env python3
"""Independent StructCert-Q verifier (Python stdlib only, imports nothing from the engine).

Arithmetic: decimal fixed-point intervals [lo, hi] with outward rounding, exact
Fractions for matrices, positive definiteness by fraction-free leading minors.
Statuses: ACCEPT, MATH_REJECT, SCHEMA_REJECT, BINDING_MISMATCH, EXEC_ERROR.
"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from math import lcm

ROOT = os.path.dirname(os.path.abspath(__file__))
PINNED = {
    "bridge_flutter": "606fecafbc1948e7419ef3ef587396a4d17989be4f3194ea29e3ed1d3449a6be",
    "seismic_modal_blindness": "09121210c3d0b11c62f1fbfa5d3fad766b13a237cbcbf5f63bf6329b0733c7ad",
    "seismic_survival": "cc46b510cc4388f427f90c416b4d70b22197a3a3bf36e51460dcfc1f8d2b271e",
    "vertical_collapse_bracket": "545ab1a8e9b72298443bbfc1f79776c50f61416311732b335c2d650957483452",
}
# Canonical benchmark data, independent of the supplied statement and its hash.
BENCHMARKS = {
    "bridge_flutter": (
        '{"U_flutter_bare":"40","U_safe_bare":"38","U_safe_tmd":"95/2",'
        '"claim":"flutter_bracket_and_tmd_gain","decay_rate":"1/2000","gain_over_flutter":"3/16",'
        '"gain_over_safe":"1/4","gust":{"U":"70","alphadot_exceeds":"1/20"},'
        '"initial_box":{"alpha":"1/200","alphadot":"1/200","h":"1/1000","hdot":"1/1000","z":"1/1000",'
        '"zdot":"1/1000"},"model":"bridge_flutter_barrier","params":{"c3":"3/2","ca":"4/25",'
        '"ch":"1/50","ka":"29/10","kh":"16/25","l1":"1/500","l2":"1/5000","m1":"1/250","m2":"1/5000",'
        '"m3":"1/2000"},"rate_limit":"1/25","tmd":{"ct":"1/5","kt":"13/5","mu":"1/200"}}'
    ),
    "seismic_modal_blindness": (
        '{"claim":"linear_modal_blindness","drift_collapse":"3/20","linear_drift_bound":"3/25",'
        '"model":"seismic_base_iso","nonlinear_drift_exceeds":"3/10","params":{"alpha":"1075",'
        '"beta":"1","cb":"3","cs":"1/2","g":"981/100","kb":"19","ks":"27","mass_ratio":"2",'
        '"story_height":"7/2"},"pulse":[{"amp":"2","t0":"0","t1":"4/5"},{"amp":"-2","t0":"4/5",'
        '"t1":"8/5"}]}'
    ),
    "seismic_survival": (
        '{"a_bar":"189/250","claim":"survival_all_time","drift_cert":"1/20","drift_collapse":"1/10",'
        '"model":"seismic_base_iso","params":{"alpha":"10900","beta":"1","cb":["9/2","5"],"cs":["6/5",'
        '"7/5"],"g":"981/100","kb":["361/20","399/20"],"ks":["155","161"],"mass_ratio":"2",'
        '"story_height":"10"},"u_max":"1/2"}'
    ),
    "vertical_collapse_bracket": (
        '{"claim":"two_sided_imperfection_bracket","comparison_cap":"11/100",'
        '"model":"vertical_collapse_pdelta","params":{"C":"15","H":"30","J":"300","K":"60","L":"15",'
        '"g":"981/100","held_arm":"8","held_fraction":"3/10","resistance":["39/200","41/200"]},'
        '"roof_clearance":"3","safe":{"ecc":"11/40","tau":"7/40"},"theta_safe":"1/10",'
        '"theta_topple":"1/10","unsafe":{"ecc":"73/250","tau":"93/500"},"unsafe_max":{"ecc":"31/100",'
        '"tau":"99/500"}}'
    ),
}
GRAVITY = Fraction(981, 100)
MAX_BYTES = 8_000_000


class SchemaError(Exception):
    pass


class MathError(Exception):
    pass


def schema(ok, why):
    if not ok:
        raise SchemaError(why)


def prove(ok, why):
    if not ok:
        raise MathError(why)


# ---------------------------------------------------------------- strict JSON
def _integer(tok):
    # The widest legal tube entry is strictly smaller than 10**104.
    schema(len(tok.lstrip("-")) <= 104 and tok != "-0", "invalid integer literal")
    return int(tok)


def _reject_number(tok):
    raise SchemaError("float or non-finite token")


def _pairs(items):
    d = {}
    for k, v in items:
        if k in d:
            raise SchemaError("duplicate key")
        d[k] = v
    return d


def decode(text):
    schema(type(text) is str and len(text) <= MAX_BYTES and text.isascii(), "expected bounded ASCII text")
    try:
        obj = json.loads(text, parse_int=_integer, parse_float=_reject_number,
                         parse_constant=_reject_number, object_pairs_hook=_pairs)
        def validate(x, depth):
            schema(depth <= 12, "excessive nesting")
            if type(x) in (dict, list):
                for child in (x.values() if type(x) is dict else x):
                    validate(child, depth + 1)
            else:
                schema(type(x) in (str, int), "boolean or null")
        validate(obj, 0)
        return obj
    except (ValueError, RecursionError):
        raise SchemaError("malformed JSON") from None


RATIONAL = re.compile(r"(-?(?:0|[1-9][0-9]{0,79}))(?:/([1-9][0-9]{0,79}))?", re.ASCII)


def rational(x):
    schema(type(x) is str, "rational must be a string")
    m = RATIONAL.fullmatch(x)
    schema(m is not None, "bad rational syntax")
    q = Fraction(int(m.group(1)), int(m.group(2) or 1))
    schema(str(q) == x, "rational not in lowest terms")
    return q


def keys(obj, names):
    schema(type(obj) is dict and set(obj) == set(names.split()), "unexpected key set")
    return obj


def table(obj, names):
    keys(obj, names)
    return {k: rational(v) for k, v in obj.items()}


def bounds(x):
    schema(type(x) is list and len(x) == 2, "range must be a pair")
    lo, hi = rational(x[0]), rational(x[1])
    prove(0 < lo <= hi, "empty or non-positive parameter range")
    return lo, hi


def matrix(x, n):
    schema(type(x) is list and len(x) == n, "matrix shape")
    for r in x:
        schema(type(r) is list and len(r) == n, "matrix shape")
    M = [[rational(z) for z in r] for r in x]
    prove(all(M[i][j] == M[j][i] for i in range(n) for j in range(i)), "matrix not symmetric")
    return M


# ------------------------------------------------------------- exact matrices
def positive_definite(M):
    """Sylvester criterion through Bareiss fraction-free elimination on integers."""
    n = len(M)
    if not n or any(len(row) != n for row in M) or any(
            M[i][j] != M[j][i] for i in range(n) for j in range(i)):
        return False
    den = 1
    for r in M:
        for z in r:
            den = lcm(den, z.denominator)
    B = [[int(z * den) for z in r] for r in M]
    prev = 1
    for k in range(n):
        if B[k][k] <= 0:          # equals the (k+1)-th leading principal minor
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                B[i][j] = (B[i][j] * B[k][k] - B[i][k] * B[k][j]) // prev
        prev = B[k][k]
    return True


def derivative_form(A, P, shift):
    """Matrix of d/dt x'Px + shift * x'Px along x' = A x."""
    n = len(A)
    return [[sum(A[k][i] * P[k][j] + P[i][k] * A[k][j] for k in range(n)) + shift * P[i][j]
             for j in range(n)] for i in range(n)]


def negated(M):
    return [[-z for z in r] for r in M]


def extent_below(P, i, limit):
    """True iff every x with x'Px <= 1 has |x_i| < limit (Schur complement)."""
    n = len(P)
    rows = [P[r] + [Fraction(1 if r == i else 0)] for r in range(n)]
    rows.append([Fraction(1 if c == i else 0) for c in range(n)] + [limit * limit])
    return positive_definite(rows)


# -------------------------------------------- outward decimal interval kernel
class Kernel:
    """Intervals are pairs of integers over 10**digits."""

    def __init__(self, digits):
        self.S = 10 ** digits
        self.one = (self.S, self.S)

    def make(self, lo, hi=None):
        hi = lo if hi is None else hi
        prove(lo <= hi, "inverted interval")
        return (lo.numerator * self.S // lo.denominator,
                -(-hi.numerator * self.S // hi.denominator))

    @staticmethod
    def plus(*xs):
        return (sum(x[0] for x in xs), sum(x[1] for x in xs))

    @staticmethod
    def times_q(x, q):
        n, d = q.numerator, q.denominator
        a, b = x[0] * n, x[1] * n
        if n < 0:
            a, b = b, a
        return (a // d, -(-b // d))

    def dot(self, xs, ys):
        """Sum of products of paired intervals, one outward rounding at the end."""
        prove(len(xs) == len(ys), "unpaired coefficient")
        lo = hi = 0
        for (a, b), (c, d) in zip(xs, ys):
            p = (a * c, a * d, b * c, b * d)
            lo += min(p)
            hi += max(p)
        return (lo // self.S, -(-hi // self.S))

    def cauchy(self, a, b, k):
        return self.dot(a[:k + 1], b[k::-1])

    def quotient(self, x, y):
        prove(y[0] > 0, "division by an interval touching zero")
        lo = min(x[0] * self.S // y[0], x[0] * self.S // y[1])
        hi = max(-(-x[1] * self.S // y[0]), -(-x[1] * self.S // y[1]))
        return (lo, hi)

    def _sin_point(self, n):
        return self._alternating(n, 1)

    def _cos_point(self, n):
        return self._alternating(n, 0)

    def _alternating(self, n, start):
        """Enclose sin or cos at n/S, 0 <= n <= S: consecutive alternating partial sums."""
        # term and total use the common denominator k! S^k. No intermediate
        # rounding. Consecutive exact partial sums bound the analytic value.
        k = start
        term, den = (n, self.S) if start else (1, 1)
        total = 0
        while True:
            after = total + term
            if abs(term) * self.S <= den:
                return (min(total, after) * self.S // den,
                        -(-max(total, after) * self.S // den))
            factor = (k + 1) * (k + 2) * self.S ** 2
            total, den, term = after * factor, den * factor, -term * n * n
            k += 2

    def sin_cos(self, x):
        lo, hi = x
        prove(-self.S <= lo and hi <= self.S, "trig argument outside [-1, 1]")

        def sine(n, side):
            v = self._sin_point(abs(n))
            v = v if n >= 0 else (-v[1], -v[0])
            return v[side]
        near = 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
        far = max(abs(lo), abs(hi))
        return ((sine(lo, 0), sine(hi, 1)),
                (self._cos_point(far)[0], self._cos_point(near)[1]))


# ------------------------------------------ vector fields: k-th Taylor coefficient
def seismic_rhs(K, c, linear, quake):
    kd = c["ks"] - c["pd"]

    def rhs(k, x, aux):
        u, v, d, w = x
        if linear:
            spring, storey = u[k], K.times_q(d[k], kd)
        else:
            den, quo, dd = aux.setdefault("den", []), aux.setdefault("quo", []), aux.setdefault("dd", [])
            e = K.times_q(K.cauchy(u, u, k), c["beta"])
            den.append(K.plus(e, K.one) if k == 0 else e)
            num = u[k]
            if k:
                s = K.dot(den[1:], quo[::-1])
                num = (num[0] - s[1], num[1] - s[0])
            quo.append(K.quotient(num, den[0]))
            spring = quo[k]
            dd.append(K.cauchy(d, d, k))
            storey = K.plus(K.times_q(d[k], kd), K.times_q(K.cauchy(dd, d, k), -c["alpha"]))
        m = c["mu"]
        ground = quake[k] if k < 3 else (0, 0)
        dv = K.plus(K.times_q(v[k], -c["cb"]), K.times_q(spring, -c["kb"]),
                    K.times_q(w[k], m * c["cs"]), K.times_q(storey, m), (-ground[1], -ground[0]))
        dw = K.plus(K.times_q(v[k], c["cb"]), K.times_q(spring, c["kb"]),
                    K.times_q(w[k], -(1 + m) * c["cs"]), K.times_q(storey, -(1 + m)))
        return v[k], dv, w[k], dw
    return rhs


def tilt_rhs(K, c, load, accel):
    """J w' = g L sin(th) + load - Kr (1 - y/H) th - C w;  y'' = accel."""
    def rhs(k, x, aux):
        th, w, y, v = x
        if k == 0:
            s, co = K.sin_cos(th[0])
            aux["s"], aux["c"] = [s], [co]
        else:
            # k s_k = sum j th_j c_{k-j};  k c_k = - sum j th_j s_{k-j}
            jt = [K.times_q(th[j], Fraction(j)) for j in range(1, k + 1)]
            a = K.dot(jt, aux["c"][k - 1::-1])
            b = K.dot(jt, aux["s"][k - 1::-1])
            aux["s"].append(K.times_q(a, Fraction(1, k)))
            aux["c"].append(K.times_q(b, Fraction(-1, k)))
        rest = K.times_q(y[k], 1 / c["H"])        # residual stiffness factor y/H - 1
        aux.setdefault("rest", []).append(K.plus(rest, (-K.S, -K.S)) if k == 0 else rest)
        torque = K.plus(K.times_q(aux["s"][k], c["g"] * c["L"]),
                        K.times_q(K.cauchy(aux["rest"], th, k), c["K"]), K.times_q(w[k], -c["C"]))
        if k == 0:
            torque = K.plus(torque, K.make(load))
        return w[k], K.times_q(torque, 1 / c["J"]), v[k], K.make(accel) if k == 0 else (0, 0)
    return rhs


def deck_rhs(K, c, U):
    def rhs(k, x, aux):
        y, v, a, w = x
        sq = aux.setdefault("sq", [])
        sq.append(K.cauchy(w, w, k))
        dv = K.plus(K.times_q(y[k], -c["kh"]), K.times_q(v[k], -c["ch"] - c["l1"] * U),
                    K.times_q(a[k], -c["l2"] * U ** 2))
        dw = K.plus(K.times_q(v[k], c["m3"] * U), K.times_q(a[k], c["m2"] * U ** 2 - c["ka"]),
                    K.times_q(w[k], c["m1"] * U - c["ca"]), K.times_q(K.cauchy(sq, w, k), c["c3"]))
        return v[k], dv, w[k], dw
    return rhs


def taylor(K, rhs, X, order):
    xs = [[x] for x in X]
    aux = {}
    for k in range(order):
        for lst, f in zip(xs, rhs(k, xs, aux)):
            lst.append(K.times_q(f, Fraction(1, k + 1)))
    return xs


# -------------------------------------------------------------- flow-tube replay
def read_tube(t):
    keys(t, "h order exp10 steps")
    h = rational(t["h"])
    schema(type(t["order"]) is int and 4 <= t["order"] <= 40, "tube order")
    schema(type(t["exp10"]) is int and 12 <= t["exp10"] <= 100, "tube scale")
    schema(type(t["steps"]) is list and 1 <= len(t["steps"]) <= 1000, "tube length")
    cap = 10 ** (t["exp10"] + 4)
    for r in t["steps"]:
        schema(type(r) is list and len(r) == 16, "tube row shape")
        for z in r:
            schema(type(z) is int and -cap < z < cap, "tube entry")
    prove(0 < h <= 1, "step size")
    return h, t["order"], t["exp10"], t["steps"]


def subset(a, b):
    return b[0] <= a[0] and a[1] <= b[1]


def replay(tube, make_rhs, X, t):
    """Verify each Picard inclusion and each Taylor step.  X is a list of rational
    pairs.  Returns (final box as rationals, final time, per-component sup |x|)."""
    h, N, E, rows = read_tube(tube)
    guard = 12
    K = Kernel(E + guard)
    up = 10 ** guard
    X = [K.make(*x) for x in X]
    sup = [0] * 4
    for r in rows:
        B = [(r[2 * i] * up, r[2 * i + 1] * up) for i in range(4)]
        Y = [(r[8 + 2 * i] * up, r[9 + 2 * i] * up) for i in range(4)]
        prove(all(b[0] <= b[1] for b in B + Y), "inverted box")
        wide = taylor(K, make_rhs(K, t, h, True), B, N)
        for x, b, c in zip(X, B, wide):
            move = K.times_q(c[1], h)
            img = (x[0] + min(0, move[0]), x[1] + max(0, move[1]))
            prove(subset(img, b), "Picard inclusion fails at t=%s" % t)
        thin = taylor(K, make_rhs(K, t, h, False), X, N - 1)
        for a, w, y in zip(thin, wide, Y):
            acc = w[N]
            for coef in reversed(a):
                acc = K.plus(K.times_q(acc, h), coef)
            prove(subset(acc, y), "Taylor enclosure fails at t=%s" % t)
        for i, b in enumerate(B):
            sup[i] = max(sup[i], -b[0], b[1])
        X = Y
        t += h
    q = [(Fraction(a, K.S), Fraction(b, K.S)) for a, b in X]
    return q, t, [Fraction(s, K.S) for s in sup]


def show(q, places=6, up=True):
    s = 10 ** places
    n = -(-q.numerator * s // q.denominator) if up else q.numerator * s // q.denominator
    return "%s%d.%0*d" % ("-" if n < 0 else "", abs(n) // s, places, abs(n) % s)


REST = [(Fraction(0), Fraction(0))] * 4


# ---------------------------------------------------------------- Model 1 checks
def check_survival(st, wit):
    keys(st, "model claim params a_bar u_max drift_cert drift_collapse")
    p = keys(st["params"], "g mass_ratio beta alpha story_height kb cb ks cs")
    c = {k: rational(p[k]) for k in ("g", "mass_ratio", "beta", "alpha", "story_height")}
    rng = {k: bounds(p[k]) for k in ("kb", "cb", "ks", "cs")}
    abar, um, dc, dcol = (rational(st[k]) for k in ("a_bar", "u_max", "drift_cert", "drift_collapse"))
    keys(wit, "P tau")
    P, tau = matrix(wit["P"], 4), rational(wit["tau"])
    prove(c["g"] == GRAVITY, "gravity constant altered")
    prove(min(list(c.values()) + [abar, um, dc, tau]) > 0, "non-positive parameter")
    prove(dc < dcol, "certified drift not below collapse drift")
    pd = c["g"] / c["story_height"]
    prove(c["alpha"] * dcol ** 2 <= rng["ks"][0] - pd, "collapse drift beyond zero-capacity drift")
    base = (rng["kb"][0] / (1 + c["beta"] * um ** 2), rng["kb"][1])
    storey = (rng["ks"][0] - pd - c["alpha"] * dc ** 2, rng["ks"][1] - pd)
    prove(storey[0] > 0, "secant storey stiffness not positive")
    prove(positive_definite(P), "P not positive definite")
    prove(extent_below(P, 0, um), "ellipsoid exceeds base displacement limit")
    prove(extent_below(P, 2, dc), "ellipsoid exceeds certified drift")
    m, corners = c["mass_ratio"], 0
    for kb in base:
        for ks in storey:
            for cb in rng["cb"]:
                for cs in rng["cs"]:
                    v = [-kb, -cb, m * ks, m * cs]
                    w = [kb, cb, -(1 + m) * ks, -(1 + m) * cs]
                    A = [[0, 1, 0, 0], v, [0, 0, 0, 1], w]
                    M = negated(derivative_form(A, P, tau))
                    side = [abar * P[i][1] for i in range(4)]
                    big = [M[i] + [side[i]] for i in range(4)] + [side + [tau]]
                    prove(positive_definite(big), "dissipation inequality fails at a corner")
                    corners += 1
    return {"pga_bound_m_s2": str(abar), "pga_bound_g": show(abar / GRAVITY, 4, False),
            "base_limit_m": str(um), "drift_certified_m": str(dc), "drift_collapse_m": str(dcol),
            "corners": corners}


def quake_factory(lobes):
    def quake(K, t, h, whole):
        for a, b, amp in lobes:
            if a <= t and t + h <= b:
                f = 4 * amp / (b - a) ** 2
                val = lambda s: f * (s - a) * (b - s)
                slope = lambda s: f * (a + b - 2 * s)
                pts = [t, t + h] if whole else [t]
                if whole and t < (a + b) / 2 < t + h:
                    pts.append((a + b) / 2)
                v, s = [val(z) for z in pts], [slope(z) for z in pts]
                return [K.make(min(v), max(v)), K.make(min(s), max(s)), K.make(-f)]
            prove(t + h <= a or b <= t, "time grid straddles a pulse lobe")
        return [(0, 0)] * 3
    return quake


def check_blindness(st, wit):
    keys(st, "model claim params pulse drift_collapse linear_drift_bound nonlinear_drift_exceeds")
    p = table(st["params"], "g mass_ratio beta alpha story_height kb cb ks cs")
    dcol, dl, dn = (rational(st[k]) for k in ("drift_collapse", "linear_drift_bound", "nonlinear_drift_exceeds"))
    schema(type(st["pulse"]) is list and 1 <= len(st["pulse"]) <= 8, "pulse list")
    lobes, end = [], Fraction(0)
    for z in st["pulse"]:
        z = table(z, "t0 t1 amp")
        prove(end <= z["t0"] < z["t1"], "pulse lobes out of order")
        lobes.append((z["t0"], z["t1"], z["amp"]))
        end = z["t1"]
    keys(wit, "nonlinear linear_first_order linear_tangent_pdelta")
    prove(p["g"] == GRAVITY, "gravity constant altered")
    prove(min(p.values()) > 0, "non-positive parameter")
    pd = p["g"] / p["story_height"]
    prove(0 < dl < dcol and 2 * dcol <= dn, "drift thresholds out of order")
    prove(p["alpha"] * dcol ** 2 <= p["ks"] - pd, "collapse drift beyond zero-capacity drift")
    c = dict(p, mu=p["mass_ratio"], pd=pd)
    quake = quake_factory(lobes)
    X, t, _ = replay(wit["nonlinear"], lambda K, t, h, w: seismic_rhs(K, c, False, quake(K, t, h, w)),
                     REST, Fraction(0))
    prove(X[2][0] > dn or X[2][1] < -dn, "nonlinear drift does not pass the collapse witness level")
    info = {"drift_collapse_m": str(dcol), "nonlinear_drift_exceeds_m": str(dn),
            "nonlinear_exceeds_at_s": str(t), "pga_m_s2": str(max(abs(z[2]) for z in lobes))}
    for name in ("linear_first_order", "linear_tangent_pdelta"):
        w = keys(wit[name], "tube P_tail")
        cl = dict(c, pd=pd if name == "linear_tangent_pdelta" else Fraction(0))
        X, t, sup = replay(w["tube"], lambda K, t, h, z: seismic_rhs(K, cl, True, quake(K, t, h, z)),
                           REST, Fraction(0))
        prove(sup[2] <= dl, "linear drift bound violated")
        prove(t >= end, "linear tube stops during the pulse")
        P = matrix(w["P_tail"], 4)
        s, m = cl["ks"] - cl["pd"], cl["mu"]
        A = [[0, 1, 0, 0], [-cl["kb"], -cl["cb"], m * s, m * cl["cs"]], [0, 0, 0, 1],
             [cl["kb"], cl["cb"], -(1 + m) * s, -(1 + m) * cl["cs"]]]
        prove(positive_definite(P), "tail matrix not positive definite")
        prove(positive_definite(negated(derivative_form(A, P, 0))), "tail energy not decreasing")
        prove(extent_below(P, 2, sup[2]), "tail ellipsoid exceeds reported peak")
        r = [max(abs(a), abs(b)) for a, b in X]
        prove(sum(abs(P[i][j]) * r[i] * r[j] for i in range(4) for j in range(4)) <= 1,
              "end state outside tail ellipsoid")
        info[name + "_peak_m"] = show(sup[2])
    return info


# ---------------------------------------------------------------- Model 2 checks
def check_vertical(st, wit):
    keys(st, "model claim params safe unsafe unsafe_max comparison_cap theta_safe theta_topple roof_clearance")
    p = dict(keys(st["params"], "g L J K C H held_fraction held_arm resistance"))
    r_lo, r_hi = bounds(p.pop("resistance"))
    p = {k: rational(v) for k, v in p.items()}
    safe, bad = table(st["safe"], "tau ecc"), table(st["unsafe"], "tau ecc")
    outer, cap = table(st["unsafe_max"], "tau ecc"), rational(st["comparison_cap"])
    ts, tt, gap = (rational(st[k]) for k in ("theta_safe", "theta_topple", "roof_clearance"))
    keys(wit, "safe unsafe")
    g, L, H, q = p["g"], p["L"], p["H"], p["held_fraction"]
    prove(g == GRAVITY, "gravity constant altered")
    prove(min(p.values()) > 0, "non-positive parameter")
    prove(p["J"] > L * L, "inertia below point-mass value")
    prove(0 < ts <= tt < cap <= 1, "tilt thresholds out of order")
    prove(all(0 < safe[k] < bad[k] <= outer[k] for k in ("tau", "ecc")), "bracket not nested")
    prove(2 * L * ts <= gap, "roof reach exceeds clearance")
    prove(1 - r_hi - q > 0, "block does not fall while held")
    delayed = q * outer["tau"] / bad["tau"]
    prove(1 - r_hi > delayed, "lower fall acceleration must be positive")
    K0 = Kernel(30)
    s1 = Fraction(K0.sin_cos(K0.one)[0][0], K0.S)
    cos_cap = Fraction(K0.sin_cos(K0.make(cap))[1][0], K0.S)
    prove(g * L * min(s1, cos_cap) > p["K"], "comparison hypothesis fails")
    push = q * g * p["held_arm"]
    info = {"theta_safe": str(ts), "theta_topple": str(tt)}
    for side, box in (("safe", safe), ("unsafe", bad)):
        w = keys(wit[side], "held fall")
        tau, e = box["tau"], box["ecc"]
        clo = 1 - (ts if side == "safe" else cap) ** 2 / 2
        fast = g * (1 - r_lo * clo)
        slow = g * (1 - r_hi)
        if side == "safe":
            load, a1, a2 = g * e, fast, fast
        else:
            load, a1, a2 = g * e * clo, slow - g * delayed, slow
        X, t, sup1 = replay(w["held"], lambda K, t, h, z: tilt_rhs(K, p, load + push, a1), REST, Fraction(0))
        prove(t == tau, "held phase length differs from timing error")
        X, t, sup2 = replay(w["fall"], lambda K, t, h, z: tilt_rhs(K, p, load, a2), X, t)
        if side == "safe":
            top = max(sup1[0], sup2[0])
            prove(top < ts, "safe tilt bound violated")
            s = t - tau
            prove((slow - g * q) * tau * (tau + 2 * s) + slow * s * s >= 2 * H, "tube ends before impact")
            info["safe_box"] = {"tau_s": str(tau), "ecc_m": str(e), "tilt_max_rad": show(top)}
        else:
            # Full positive push lasts at least tau in the unsafe rectangle.
            prove(fast * t * t - g * q * tau * (2 * t - tau) < 2 * H,
                  "topple witness not strictly before impact")
            prove(max(sup1[0], sup2[0]) < cap, "lower comparison outside cap")
            prove(X[0][0] > tt and X[1][0] > 0, "topple threshold not exceeded")
            info["unsafe_box"] = {"tau_s": [str(tau), str(outer["tau"])],
                                  "ecc_m": [str(e), str(outer["ecc"])],
                                  "tilt_min_rad": show(X[0][0], 6, False), "by_time_s": str(t)}
    info["bracket_ratio"] = {"tau": show(bad["tau"] / safe["tau"], 4), "ecc": show(bad["ecc"] / safe["ecc"], 4)}
    return info


# ---------------------------------------------------------------- Model 3 checks
def deck_matrix(c, d, U, W, sigma):
    """Linear-parameter form; sigma stands for c3*alphadot^2, W for U^2; d = TMD or None."""
    A = [[0, 1, 0, 0], [-c["kh"], -c["ch"] - c["l1"] * U, -c["l2"] * W, 0],
         [0, 0, 0, 1], [0, c["m3"] * U, c["m2"] * W - c["ka"], c["m1"] * U - c["ca"] + sigma]]
    if d is None:
        return A
    mk, mc = d["mu"] * d["kt"], d["mu"] * d["ct"]
    out = [r + [0, 0] for r in A[:3]]
    out.append([0, A[3][1], A[3][2] - mk, A[3][3] - mc, mk, mc])
    out.append([0, 0, 0, 0, 0, 1])
    out.append([0, 0, d["kt"], d["ct"], -d["kt"], -d["ct"]])
    return out


def check_cover(cells, c, d, top, R, lam, box):
    schema(type(cells) is list and 1 <= len(cells) <= 200, "cover list")
    n, at = len(box), Fraction(0)
    for cell in cells:
        keys(cell, "U_lo U_hi P")
        lo, hi, P = rational(cell["U_lo"]), rational(cell["U_hi"]), matrix(cell["P"], n)
        prove(lo == at and hi > lo, "wind-speed cover has a gap")
        prove(positive_definite(P), "P not positive definite")
        prove(extent_below(P, 3, R), "ellipsoid leaves the rate domain")
        for U in (lo, hi):
            for W in (lo * lo, hi * hi):
                for s in (Fraction(0), c["c3"] * R * R):
                    M = derivative_form(deck_matrix(c, d, U, W, s), P, 2 * lam)
                    prove(positive_definite(negated(M)), "decay inequality fails in wind cell [%s, %s]" % (lo, hi))
        for bits in range(2 ** (n - 1)):
            x = [z if bits >> i & 1 else -z for i, z in enumerate(box)]
            prove(sum(P[i][j] * x[i] * x[j] for i in range(n) for j in range(n)) <= 1,
                  "initial box leaves the ellipsoid")
        at = hi
    prove(at == top, "wind-speed cover does not end at the claimed ceiling")
    return len(cells)


def critical_interval(c, us, uf):
    """First imaginary root of the bare linearisation. See Theorem 6."""
    def delta(u):
        a, b = c["ch"] + c["l1"] * u, c["kh"]
        d, e = c["ca"] - c["m1"] * u, c["ka"] - c["m2"] * u ** 2
        p, q = a + d, b + e + a * d
        r = a * e + b * d + c["l2"] * c["m3"] * u ** 3
        return (p * q - r) * r - p ** 2 * b * e

    prove(c["ca"] >= c["m1"] * uf and c["ka"] > c["m2"] * uf ** 2,
          "quartic coefficient sign")
    # Exact Newton interpolation of delta(us + x), degree at most six.
    values = [delta(us + j) for j in range(7)]
    coef, basis = [Fraction(0)] * 7, [Fraction(1)]
    for j in range(7):
        for i, b in enumerate(basis):
            coef[i] += values[0] * b
        values = [b - a for a, b in zip(values, values[1:])]
        # binomial(x,j+1) = binomial(x,j) * (x-j)/(j+1)
        basis = [(a - j * b) / (j + 1) for a, b in
                 zip([Fraction(0)] + basis, basis + [Fraction(0)])]
    upper = coef[1] + sum(i * max(0, coef[i]) * (uf - us) ** (i - 1) for i in range(2, 7))
    prove(upper < 0 and delta(us) > 0 > delta(uf), "critical root not isolated")
    scale = 10 ** 6
    lo, hi = us * scale, uf * scale
    prove(lo.denominator == hi.denominator == 1, "off-grid speed endpoints")
    lo, hi = int(lo), int(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if delta(Fraction(mid, scale)) > 0:
            lo = mid
        else:
            hi = mid
    left, right = Fraction(lo, scale), Fraction(hi, scale)
    prove(delta(left) > 0 > delta(right), "strict critical bracket")
    return left, right


def escape_deadline(c, U, R, S, nu, x):
    """If rate stayed bounded, heave energy could grow at most cubically."""
    T = 32768
    h, v, alpha, _ = x
    amplitude = abs(alpha) + R * T
    damping = c["ch"] + c["l1"] * U
    twice_energy = v ** 2 + c["kh"] * h ** 2 + T * (c["l2"] * U ** 2 * amplitude) ** 2 / damping
    max_square = max(twice_energy, twice_energy / c["kh"], amplitude ** 2, R ** 2)
    ceiling = max_square * sum(abs(z) for row in S for z in row)
    start = sum(S[i][j] * x[i] * x[j] for i in range(4) for j in range(4))
    prove(start > 0, "Chetaev form not positive at x0")
    term = lower = start
    for k in range(1, 81):
        term *= nu * T / k
        lower += term
    prove(lower > ceiling, "growth insufficient for rate escape deadline")
    return T


def check_bridge(st, wit):
    keys(st, "model claim params tmd rate_limit decay_rate initial_box U_safe_bare U_flutter_bare "
             "U_safe_tmd gust gain_over_safe gain_over_flutter")
    c = table(st["params"], "kh ch l1 l2 ka ca m1 m2 m3 c3")
    d = table(st["tmd"], "mu kt ct")
    ib = table(st["initial_box"], "h hdot alpha alphadot z zdot")
    gust = table(st["gust"], "U alphadot_exceeds")
    R, lam, us, uf, ut, g1, g2 = (rational(st[k]) for k in (
        "rate_limit", "decay_rate", "U_safe_bare", "U_flutter_bare", "U_safe_tmd",
        "gain_over_safe", "gain_over_flutter"))
    keys(wit, "cover_bare cover_tmd chetaev gust_tube")
    prove(min(list(c.values()) + list(d.values()) + list(ib.values()) + [R, lam, us]) > 0, "non-positive parameter")
    prove(us < uf < ut, "wind-speed ordering")
    prove(g1 == ut / us - 1 and g2 == ut / uf - 1, "gain arithmetic")
    box = [ib[k] for k in ("h", "hdot", "alpha", "alphadot", "z", "zdot")]
    n1 = check_cover(wit["cover_bare"], c, None, us, R, lam, box[:4])
    n2 = check_cover(wit["cover_tmd"], c, d, ut, R, lam, box)
    ch = keys(wit["chetaev"], "S nu x0")
    S, nu = matrix(ch["S"], 4), rational(ch["nu"])
    schema(type(ch["x0"]) is list and len(ch["x0"]) == 4, "x0 shape")
    x0 = [rational(z) for z in ch["x0"]]
    prove(nu > 0, "non-positive Chetaev growth rate")
    prove(all(abs(a) <= b for a, b in zip(x0, box[:4])), "escape start outside initial box")
    deadline = escape_deadline(c, uf, R, S, nu, x0)
    for s in (Fraction(0), c["c3"] * R * R):
        prove(positive_definite(derivative_form(deck_matrix(c, None, uf, uf * uf, s), S, -nu)),
              "Chetaev growth inequality fails")
    prove(gust["U"] > uf and gust["alphadot_exceeds"] > R, "gust witness thresholds")
    X, t, _ = replay(wit["gust_tube"], lambda K, t, h, z: deck_rhs(K, c, gust["U"]),
                     [(z, z) for z in x0], Fraction(0))
    lim = gust["alphadot_exceeds"]
    prove(X[3][0] > lim or X[3][1] < -lim, "gust tube does not escape")
    left, right = critical_interval(c, us, uf)
    return {"U_crit_open_m_s": [show(left), show(right)],
            "rate_escape_by_s_at_flutter": deadline,
            "gain_over_critical_lower_percent": show(100 * (ut / right - 1), 6, False),
            "U_safe_bare": str(us), "U_flutter_bare": str(uf), "U_safe_tmd": str(ut),
            "gain_over_safe_percent": show(100 * g1, 2, False),
            "gain_over_flutter_percent": show(100 * g2, 2, False),
            "cells_bare": n1, "cells_tmd": n2, "gust_U": str(gust["U"]), "gust_escape_s": str(t)}


CHECKS = {
    ("seismic_base_iso", "survival_all_time"): ("seismic_survival", check_survival),
    ("seismic_base_iso", "linear_modal_blindness"): ("seismic_modal_blindness", check_blindness),
    ("vertical_collapse_pdelta", "two_sided_imperfection_bracket"): ("vertical_collapse_bracket", check_vertical),
    ("bridge_flutter_barrier", "flutter_bracket_and_tmd_gain"): ("bridge_flutter", check_bridge),
}


def verify_text(text, expected=None, pinned=True, *, check_hash=True):
    """Audit switches suppress digest pinning or all hashing. Both retain direct
    benchmark identity after proof replay. The CLI always checks both digests."""
    res = {"status": "EXEC_ERROR", "reason": "", "statement_sha256": None, "certified": None}
    try:
        cert = decode(text)
        keys(cert, "schema statement statement_sha256 witness")
        schema(cert["schema"] == "structcert-q/1", "unknown schema tag")
        st, sha = cert["statement"], cert["statement_sha256"]
        schema(type(st) is dict and type(sha) is str and type(cert["witness"]) is dict, "top-level types")
        kind = (st.get("model"), st.get("claim"))
        schema(all(type(k) is str for k in kind) and kind in CHECKS, "unknown model or claim")
        blob = json.dumps(st, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        digest = hashlib.sha256(blob.encode("ascii")).hexdigest() if check_hash else None
        name, fn = CHECKS[kind]
        res["statement_sha256"] = digest
        if check_hash and digest != sha:
            res.update(status="BINDING_MISMATCH", reason="statement hash differs from statement")
        elif expected is not None and name != expected:
            res.update(status="BINDING_MISMATCH", reason="certificate is for a different benchmark")
        elif check_hash and pinned and PINNED[name] != digest:
            res.update(status="BINDING_MISMATCH", reason="statement is not the pinned benchmark")
        else:
            report = fn(st, cert["witness"])
            if blob != BENCHMARKS[name]:
                res.update(status="BINDING_MISMATCH", reason="benchmark fields changed")
            else:
                res.update(certified=report, status="ACCEPT")
    except SchemaError as e:
        res.update(status="SCHEMA_REJECT", reason=str(e))
    except MathError as e:
        res.update(status="MATH_REJECT", reason=str(e))
    except Exception as e:  # fail closed, never reported as a clean rejection
        res.update(status="EXEC_ERROR", reason=type(e).__name__)
    return res


def verify_file(path, expected=None):
    try:
        with open(path, "rb") as fh:
            raw = fh.read(MAX_BYTES + 1)
    except OSError as e:
        return {"status": "EXEC_ERROR", "reason": type(e).__name__, "statement_sha256": None, "certified": None}
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        return {"status": "SCHEMA_REJECT", "reason": "non-ASCII bytes", "statement_sha256": None, "certified": None}
    return verify_text(text, expected)


def main(argv):
    as_json = "--json" in argv
    paths = [a for a in argv if not a.startswith("--")]
    unknown = [a for a in argv if a.startswith("--") and a not in ("--json", "--all")]
    if unknown or bool(paths) == ("--all" in argv):
        sys.stderr.write("usage: check_struct_certificate.py (--all | FILE...) [--json]\n")
        return 2
    if paths:
        results = {}
        for path in paths:
            label = path
            while label in results:
                label += "#"
            results[label] = verify_file(path)
    else:
        results = {n: verify_file(os.path.join(ROOT, "certificates", n + ".json"), n)
                   for n in sorted(BENCHMARKS)}
    good = sum(r["status"] == "ACCEPT" for r in results.values())
    ok = bool(results) and good == len(results)
    if as_json:
        print(json.dumps({"accepted": good, "total": len(results), "results": results,
                          "verdict": "ACCEPT" if ok else "REJECT"}, sort_keys=True, indent=1))
    else:
        for n, r in results.items():
            print("%-28s %-16s %s" % (n, r["status"], r["reason"] or json.dumps(r["certified"], sort_keys=True)))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
