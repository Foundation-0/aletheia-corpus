"""Independent checker for the HydroCert-Q certificates.

Trust base: this file, the Python integer/Fraction types, json and hashlib.
It shares no code with the generator. The theorem statements (all physical
data, limits and schedules) are written out below; a certificate only supplies
the witness tube. Every tube bound is tested by an exact integer or rational
inequality, together with a one-unit tightness test that makes the witness
unique. No square root is ever computed: root bounds are tested by squaring.

Usage: verify_hydro_certs.py [--unpinned] [--certs DIR]
"""
import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as R

PINS = {
    "cert1_joukowsky_line_packing_blindness.json":
        "5d01be6ccba3219d939f59d0a718aa1df6a9a8aba8aa2dbd083191aedddc81f6",
    "cert2_cavitation_column_separation_spike.json":
        "61516bc8f5069015c0cba7b5175541a446c80f43c4a50760532cd98b1034762e",
    "cert3_two_stage_closure_surge_reduction.json":
        "756c76ebc269f1d0d032227846d7fb7ac53eb84f7ac2ca7a17715153e4b47ddc",
    "cert4_critical_closure_cliff.json":
        "45cc2673482d095c3a36464cfef70c4fe1ad8bb895368183c6105887a3d07fb0",
}
GRAV = R(981, 100)
VAPOUR = R(-10)
RATIONAL = re.compile(r"(0|-?[1-9][0-9]*)/([1-9][0-9]*)\Z")


class CertError(Exception):
    """Raised when a certificate does not prove its theorem."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


# --------------------------------------------------------------------------
# strict input
# --------------------------------------------------------------------------
def rat(s):
    need(type(s) is str, "rational must be a string")
    m = RATIONAL.match(s)
    need(m is not None, "malformed rational %r" % (s,))
    q = R(int(m.group(1)), int(m.group(2)))
    need(show(q) == s, "rational not in lowest terms")
    return q


def show(q):
    q = R(q)
    return "%d/%d" % (q.numerator, q.denominator)


def strict_load(data):
    def no_float(tok):
        raise CertError("floating-point token %r" % tok)

    def pairs(items):
        d = dict(items)
        need(len(d) == len(items), "duplicate key")
        return d
    try:
        return json.loads(data.decode("ascii"), parse_float=no_float,
                          parse_constant=no_float, object_pairs_hook=pairs)
    except (ValueError, RecursionError) as exc:
        raise CertError("not strict JSON: %s" % exc)


def same(got, want, where):
    """Structural equality that also separates bool from int."""
    need(type(got) is type(want), "%s: wrong type" % where)
    if isinstance(want, dict):
        need(sorted(got) == sorted(want), "%s: wrong keys" % where)
        for k in want:
            same(got[k], want[k], where + "." + k)
    elif isinstance(want, list):
        need(len(got) == len(want), "%s: wrong length" % where)
        for i, w in enumerate(want):
            same(got[i], w, "%s[%d]" % (where, i))
    else:
        need(got == want, "%s: expected %r, found %r" % (where, want, got))


# --------------------------------------------------------------------------
# problem description held by the checker
# --------------------------------------------------------------------------
class Pipe:
    """One discretised problem. Intervals are (lo, hi) pairs of rationals."""

    def __init__(self, kind, N, bits, L, D, f, a, href, z, steps, cavity=False,
                 K2=None, schedule=None, V0=None, trip=None):
        self.kind, self.N, self.bits, self.L, self.D = kind, N, bits, L, D
        self.f, self.a, self.href, self.z, self.steps = f, a, href, z, steps
        self.cavity, self.K2, self.schedule = cavity, K2, schedule
        self.V0, self.trip = V0, trip

    def as_json(self):
        two = lambda p: [show(p[0]), show(p[1])]
        d = {"kind": self.kind, "N": self.N, "bits": self.bits, "L": show(self.L),
             "D": show(self.D), "g": show(GRAV), "f": two(self.f), "a": two(self.a),
             "href": two(self.href), "z": [show(q) for q in self.z],
             "hvap": show(VAPOUR), "cavity": self.cavity, "steps": self.steps}
        if self.kind == "reservoir_valve":
            d["K2"] = show(self.K2)
            d["schedule"] = [[show(t), show(y)] for t, y in self.schedule]
        else:
            d["V0"], d["trip_time"] = show(self.V0), show(self.trip)
        return d


def opening(schedule, t):
    need(schedule[0] == (R(0), R(1)) and schedule[-1][1] == 0, "schedule must run 1 to 0")
    for p, q in zip(schedule, schedule[1:]):
        need(q[0] > p[0] and q[1] < p[1], "schedule must be strictly closing")
    if t >= schedule[-1][0]:
        return R(0)
    k = max(i for i in range(len(schedule)) if schedule[i][0] <= t)
    (t0, y0), (t1, y1) = schedule[k], schedule[k + 1]
    return (y0 * (t1 - t) + y1 * (t - t0)) / (t1 - t0)


# root comparisons by squaring: is q <= sqrt(x), is q >= sqrt(x)
def below_root(q, x):
    return q <= 0 or q * q <= x


def above_root(q, x):
    return q >= 0 and q * q >= x


class TubeCheck:
    """Checks one tube and collects exact extreme values."""

    def __init__(self, pipe, tube, cavity):
        self.p = p = pipe
        self.count = (p.N + 1) * (p.steps + 1)
        self.collapses = []
        need(0 < p.a[0] <= p.a[1] and 0 <= p.f[0] <= p.f[1]
             and 0 < p.href[0] <= p.href[1], "parameter domain")
        if p.kind == "pump_reservoir":
            need(all(lo == hi for lo, hi in (p.a, p.f, p.href)), "pump requires point data")
        self.S = 1 << p.bits
        self.tube = tube
        self._shape(tube)
        # friction image: F' = F - (kn/kd) d|d| / S in grid units
        reach = p.L / p.N
        low = p.f[0] * reach * GRAV / (8 * p.D * p.a[1] * p.a[1])
        high = p.f[1] * reach * GRAV / (8 * p.D * p.a[0] * p.a[0])
        self.kd = low.denominator * high.denominator
        self.k_small = low.numerator * high.denominator
        self.k_big = high.numerator * low.denominator
        self.unit = self.kd * self.S
        self.vap = [None] * (p.N + 1)
        if p.cavity:
            for i, z in enumerate(p.z):
                w = (z + VAPOUR - p.href[0]) * self.S
                need(w.denominator == 1, "vapour level off grid")
                self.vap[i] = w.numerator
        self.cav = self._cavity_table(cavity)
        self._start()
        for n in range(1, p.steps + 1):
            self._advance(n)
        self._extremes()

    def _shape(self, tube):
        p = self.p
        need(type(tube) is list and len(tube) == p.steps + 1, "tube length")
        for rows in tube:
            need(type(rows) is list and len(rows) == 4, "tube row count")
            for r in rows:
                need(type(r) is list and len(r) == p.N + 1, "tube row length")
                for x in r:
                    need(type(x) is int, "tube entry is not an integer")
            for lo, hi in ((rows[0], rows[1]), (rows[2], rows[3])):
                for x, y in zip(lo, hi):
                    need(x <= y, "empty interval")

    def _cavity_table(self, cavity):
        need(type(cavity) is list, "cavity table")
        table, prev = {}, (0, -1)
        for e in cavity:
            need(type(e) is list and len(e) == 4 and all(type(x) is int for x in e),
                 "cavity entry")
            need(self.p.cavity, "cavity entry in a liquid-only model")
            n, i, lo, hi = e
            need((n, i) > prev and 1 <= n <= self.p.steps and 0 <= i < self.p.N,
                 "cavity index")
            need(0 < lo <= hi, "cavity volume must be positive")
            prev = (n, i)
            table[prev] = (lo, hi)
        return table

    # ---- step 0: exact steady state --------------------------------------
    def _start(self):
        p, S = self.p, self.S
        m = [f * (p.L / p.N) / (2 * GRAV * p.D) for f in p.f]
        if p.kind == "reservoir_valve":
            speed2 = lambda h, s: p.K2 * h / (1 + p.K2 * p.N * s)
            v2 = (speed2(p.href[0], m[1]), speed2(p.href[1], m[0]))
            loss = (m[0] * speed2(p.href[0], m[0]), m[1] * speed2(p.href[1], m[1]))
            head = [(-i * loss[1], -i * loss[0]) for i in range(p.N + 1)]
        else:
            v2 = (p.V0 * p.V0,) * 2
            q = m[0] * p.V0 * p.V0
            head = [((p.N - i) * q,) * 2 for i in range(p.N + 1)]
        b = (p.a[0] / GRAV, p.a[1] / GRAV)
        Fl, Fh, Gl, Gh = self.tube[0]
        for i, (lo, hi) in enumerate(head):
            up = lambda x, h, c: (R(x, S) - h) / c     # F = h + c V
            dn = lambda x, h, c: (h - R(x, S)) / c     # G = h - c V
            need(below_root(up(Fl[i], lo, b[0]), v2[0]), "initial F lower")
            need(not below_root(up(Fl[i] + 1, lo, b[0]), v2[0]), "initial F lower loose")
            need(above_root(up(Fh[i], hi, b[1]), v2[1]), "initial F upper")
            need(not above_root(up(Fh[i] - 1, hi, b[1]), v2[1]), "initial F upper loose")
            need(above_root(dn(Gl[i], lo, b[1]), v2[1]), "initial G lower")
            need(not above_root(dn(Gl[i] + 1, lo, b[1]), v2[1]), "initial G lower loose")
            need(below_root(dn(Gh[i], hi, b[0]), v2[0]), "initial G upper")
            need(not below_root(dn(Gh[i] - 1, hi, b[0]), v2[0]), "initial G upper loose")

    # ---- one step ----------------------------------------------------------
    def _sides(self, n, i):
        """(left F, left G, right F, right G) intervals at node i, step n."""
        Fl, Fh, Gl, Gh = self.tube[n]
        f, g = (Fl[i], Fh[i]), (Gl[i], Gh[i])
        if (n, i) in self.cav:
            w = 2 * self.vap[i]
            # paired values: the companion is an exact affine image, F + G = 2 H_vap
            return ((w - g[0], w - g[1]), g, f, (w - f[0], w - f[1]))
        return f, g, f, g

    def _arrivals(self, n, i):
        """Incoming invariants at node i, step n, read back from the state."""
        Fl, Fh, Gl, Gh = self.tube[n]
        if (n, i) in self.cav:
            w = 2 * self.vap[i]
            return (w - Gh[i], w - Gl[i]), (w - Fh[i], w - Fl[i])
        return (Fl[i], Fh[i]), (Gl[i], Gh[i])

    def _reach(self, n, i):
        """Both characteristics on the reach from node i to node i+1."""
        _, _, f, g = self._sides(n - 1, i)
        F, G, _, _ = self._sides(n - 1, i + 1)
        KD, small, big = self.unit, self.k_small, self.k_big
        p_new = self._arrivals(n, i + 1)[0]
        m_new = self._arrivals(n, i)[1]
        d0, d1 = f[0] - g[0], f[1] - g[1]
        e0, e1 = F[0] - G[0], F[1] - G[1]
        # both images are monotone when 4 kappa |d| <= 1 over the whole box
        wide = max(abs(f[0] - g[1]), abs(f[1] - g[0]), abs(d0), abs(d1),
                   abs(F[0] - G[1]), abs(F[1] - G[0]), abs(e0), abs(e1))
        need(4 * big * wide <= KD, "monotonicity condition")
        r = (f[0] - p_new[0]) * KD - (big if d0 >= 0 else small) * d0 * abs(d0)
        need(0 <= r < KD, "F lower bound, step %d node %d" % (n, i + 1))
        r = (p_new[1] - f[1]) * KD + (small if d1 >= 0 else big) * d1 * abs(d1)
        need(0 <= r < KD, "F upper bound, step %d node %d" % (n, i + 1))
        r = (G[0] - m_new[0]) * KD + (small if e0 >= 0 else big) * e0 * abs(e0)
        need(0 <= r < KD, "G lower bound, step %d node %d" % (n, i))
        r = (m_new[1] - G[1]) * KD - (big if e1 >= 0 else small) * e1 * abs(e1)
        need(0 <= r < KD, "G upper bound, step %d node %d" % (n, i))

    def _valve(self, n):
        """Orifice law V = K tau sqrt(H): with theta = (K tau b)^2 and
        x = theta^2 + 4 theta H*, the outgoing wave is G = F + theta - sqrt(x)."""
        p, S = self.p, self.S
        Fl, Fh, Gl, Gh = (r[p.N] for r in self.tube[n])
        t_slow, t_fast = n * p.L / (p.N * p.a[0]), n * p.L / (p.N * p.a[1])
        th = [p.K2 * (opening(p.schedule, t) * a / GRAV) ** 2
              for t, a in ((t_slow, p.a[0]), (t_fast, p.a[1]))]
        need(th[0] <= th[1], "valve parameter order")
        ends = (R(Fl, S), R(Fh, S))
        need(th[1] == 0 or ends[0] + p.href[0] > 0, "valve head not positive")

        def x(q, theta, h):
            return theta * theta + 4 * theta * (q + h)

        def g_max_ok(g):                       # G <= g at both ends (convex in F)
            return all(below_root(q + th[0] - R(g, S), x(q, th[0], p.href[0]))
                       for q in ends)

        def g_min_ok(g):                       # G >= g at both ends and the vertex
            vertex = 3 * th[1] / 4 - p.href[1]
            if ends[0] < vertex < ends[1] and R(g, S) > -p.href[1] - th[1] / 4:
                return False
            return all(above_root(q + th[1] - R(g, S), x(q, th[1], p.href[1]))
                       for q in ends)
        need(g_max_ok(Gh), "valve upper bound, step %d" % n)
        need(not g_max_ok(Gh - 1), "valve upper bound loose, step %d" % n)
        need(g_min_ok(Gl), "valve lower bound, step %d" % n)
        need(not g_min_ok(Gl + 1), "valve lower bound loose, step %d" % n)

    def _advance(self, n):
        p = self.p
        for i in range(p.N):
            self._reach(n, i)
        Fl, Fh, Gl, Gh = self.tube[n]
        N = p.N
        if p.kind == "reservoir_valve":
            need(Fl[0] == -Gh[0] and Fh[0] == -Gl[0], "reservoir, step %d" % n)
            self._valve(n)
            return
        need(Gl[N] == -Fh[N] and Gh[N] == -Fl[N], "reservoir, step %d" % n)
        run = p.trip - n * p.L / (N * p.a[0])
        inflow = p.a[0] / GRAV * p.V0 * (run / p.trip if run > 0 else R(0)) * self.S
        u0 = inflow.numerator // inflow.denominator
        u1 = u0 if inflow.denominator == 1 else u0 + 1
        for i in range(N):
            (p0, p1), (m0, m1) = self._arrivals(n, i)
            now = self.cav.get((n, i))
            if i == 0:
                if now:
                    w = 2 * self.vap[0]
                    need((m0, m1) == (Gl[0], Gh[0]), "pump cavity wave, step %d" % n)
                    need(Fl[0] == w - m1 and Fh[0] == w - m0, "pump cavity, step %d" % n)
                else:
                    need(Fl[0] == m0 + 2 * u0 and Fh[0] == m1 + 2 * u1,
                         "pump inflow, step %d" % n)
            if not p.cavity:
                continue
            # volume balance: X = b V_cav / (A dt), dV_cav = (Q_out - Q_in) dt
            old = self.cav.get((n - 1, i), (0, 0))
            v = self.vap[i]
            if i == 0:
                bal = (old[0] + v - m1 - u1, old[1] + v - m0 - u0)
            else:
                bal = (old[0] + 2 * v - p1 - m1, old[1] + 2 * v - p0 - m0)
            if now:
                need(now == bal, "cavity volume balance, step %d node %d" % (n, i))
            else:
                need(bal[1] <= 0, "omitted cavity, step %d node %d" % (n, i))
                if old[0]:
                    # Positive drain b*(V_in - V_out) at the vapour clamp.
                    # Solve X_old = fraction * drain before switching to liquid.
                    drain_lo = m0 - v + (u0 if i == 0 else p0 - v)
                    drain_hi = m1 - v + (u1 if i == 0 else p1 - v)
                    need(0 < old[1] <= drain_lo <= drain_hi, "collapse balance")
                    self.collapses.append([n, i, show(R(old[0], drain_hi)),
                                           show(R(old[1], drain_lo))])

    # ---- exact extremes ------------------------------------------------------
    def rise(self, n, i):
        if (n, i) in self.cav:
            v = R(self.vap[i], self.S)
            return v, v
        Fl, Fh, Gl, Gh = self.tube[n]
        return R(Fl[i] + Gl[i], 2 * self.S), R(Fh[i] + Gh[i], 2 * self.S)

    def _extremes(self):
        p, two = self.p, 2 * self.S
        node = []
        self.peak_step = None
        best = None
        for i in range(p.N + 1):
            lows, highs = [], []
            for n, (Fl, Fh, Gl, Gh) in enumerate(self.tube):
                if (n, i) in self.cav:
                    lows.append(2 * self.vap[i])
                    highs.append(2 * self.vap[i])
                else:
                    lows.append(Fl[i] + Gl[i])
                    highs.append(Fh[i] + Gh[i])
            top = max(lows)
            key = (top, -lows.index(top), -i)
            if best is None or key > best:
                best = key
            node.append((min(lows), min(highs), top, max(highs)))
        self.peak_step = -best[1]
        self.peak_node = -best[2]
        self.valve_lower = R(node[-1][2], two)
        self.rise_lo = R(max(q[2] for q in node), two)
        self.rise_hi = R(max(q[3] for q in node), two)
        self.pmin_lo = min(R(q[0], two) - z for q, z in zip(node, p.z)) + p.href[0]
        self.pmin_hi = min(R(q[1], two) - z for q, z in zip(node, p.z)) + p.href[1]
        self.pmax_hi = max(R(q[3], two) - z for q, z in zip(node, p.z)) + p.href[1]

    def confirm_peak(self, node):
        """Separate the claimed peak from all competing nodes and steps."""
        need(self.peak_node == node and all(
            self.rise(n, i)[1] < self.rise_lo
            for n in range(self.p.steps + 1) for i in range(self.p.N + 1)
            if (n, i) != (self.peak_step, node)), "peak location undecided")

    def tail(self):
        """Sup norm M of the final state. With the end of the pipe shut (V = 0)
        and no cavity, the step map is monotone, fixes 0 from below/above, and
        maps [-M, M] into itself, so |H - Href| <= M at every later step."""
        p = self.p
        n = p.steps
        need(all((n, i) not in self.cav for i in range(p.N + 1)), "tail with cavity")
        if p.kind == "reservoir_valve":
            need(opening(p.schedule, n * p.L / (p.N * p.a[1])) == 0, "tail before closure")
        else:
            need(n * p.L / (p.N * p.a[0]) >= p.trip, "tail before full stop")
        M = max(abs(q) for r in self.tube[n] for q in r)
        need(8 * self.k_big * M <= self.unit, "tail monotonicity")
        return R(M, self.S)


# --------------------------------------------------------------------------
# theorem statements
# --------------------------------------------------------------------------
def ramp(top, N):
    return [top * R(N - i, N) for i in range(N + 1)]


def run_case(obj, pipe):
    keys = ["spec", "tube", "cavity"]
    if pipe.cavity:
        keys.append("collapse_fractions")
    need(type(obj) is dict, "case object")
    same(sorted(obj), sorted(keys), "case")
    same(obj["spec"], pipe.as_json(), "spec")
    check = TubeCheck(pipe, obj["tube"], obj["cavity"])
    if pipe.cavity:
        same(obj["collapse_fractions"], check.collapses, "collapse fractions")
        need(check.pmin_lo >= VAPOUR, "pressure below vapour clamp")
    return check


def first_exceed(tc, node, limit):
    for n in range(tc.p.steps + 1):
        lo, hi = tc.rise(n, node)
        if lo + tc.p.href[0] > limit:
            return n
        need(hi + tc.p.href[1] <= limit, "breach step undecided")
    raise CertError("limit never exceeded")


def theorem1(doc):
    """12 km, 1.5 m penstock, 3 m/s, linear 8 s load rejection, 780 m burst head."""
    L, D, f, a, H0, V, burst = R(12000), R(3, 2), R(2, 125), R(1200), R(450), R(3), R(780)
    at_valve = H0 - f * L * V * V / (2 * GRAV * D)
    kick = a * V / GRAV
    grids, total = [], 0
    need(len(doc["cases"]) == 2, "case count")
    need(at_valve + kick < burst, "linear estimate must look safe")
    for N, obj in zip((20, 40), doc["cases"]):
        pipe = Pipe("reservoir_valve", N, 40, L, D, (f, f), (a, a), (H0, H0),
                    ramp(R(400), N), N * 12 // 5, K2=V * V / at_valve,
                    schedule=[(R(0), R(1)), (R(8), R(0))])
        tc = run_case(obj, pipe)
        total += tc.count
        n = first_exceed(tc, N, burst)
        tc.confirm_peak(N)
        need(tc.rise_hi < kick, "static reference bound exceeded")
        need(tc.pmin_lo > VAPOUR, "column must stay liquid")
        need(H0 + tc.rise_lo > burst, "no burst")
        grids.append({"N": N, "H_peak_lo": show(H0 + tc.rise_lo),
                      "H_peak_hi": show(H0 + tc.rise_hi), "peak_step": tc.peak_step,
                      "breach_step": n, "breach_time": show(n * L / (N * a)),
                      "excess_over_burst": show(H0 + tc.rise_lo - burst),
                      "excess_over_linear": show(H0 + tc.rise_lo - at_valve - kick)})
    return {"H_burst": show(burst), "H_linear": show(at_valve + kick),
            "H_static_reference_bound": show(H0 + kick), "grids": grids}, total


def theorem2(doc):
    """1.2 km, 0.6 m rising main, 1 m/s, 0.2 s pump run-down, 250 m rating."""
    L, D, f, a, HR, V, rating = R(1200), R(3, 5), R(2, 125), R(1100), R(80), R(1), R(250)
    trip = R(1, 5)
    grids, total = [], 0
    need(len(doc["cases"]) == 4, "case count")
    need(HR + a * V / GRAV < rating, "linear estimate must look safe")
    for j, N in enumerate((16, 32)):
        z = [R(-80 * i * (N - i), N * N) for i in range(N + 1)]
        mk = lambda c: Pipe("pump_reservoir", N, 40, L, D, (f, f), (a, a), (HR, HR), z,
                            6 * N, cavity=c, V0=V, trip=trip)
        dry = run_case(doc["cases"][2 * j], mk(False))
        wet = run_case(doc["cases"][2 * j + 1], mk(True))
        total += dry.count + wet.count
        M = dry.tail()
        dry_head = HR + max(dry.rise_hi, M)
        dry_pressure = max(dry.pmax_hi, HR + M - min(z))
        need(dry_pressure < rating, "uncavitated model must stay below the rating")
        cells = sorted(n for n, i in wet.cav if i == 0)
        need(cells != [], "no cavity at the pump")
        start = cells[0]
        end = start
        while (end, 0) in wet.cav:
            end += 1
        hit = first_exceed(wet, 0, rating)
        wet.confirm_peak(0)
        need(hit <= wet.peak_step, "spike before pump breach")
        need(start < end <= hit <= wet.p.steps, "spike must follow the collapse")
        need(all(wet.rise(n, i)[1] + HR - z[i] <= rating
                 for n in range(end) for i in range(N + 1)), "early breach")
        volume = R(max(wet.cav[(n, 0)][0] for n in cells), wet.S) * L / (N * a) * GRAV / a
        volume_hi = R(max(wet.cav[(n, 0)][1] for n in cells), wet.S) * L / (N * a) * GRAV / a
        grids.append({"N": N, "uncavitated_head_max": show(dry_head),
                      "uncavitated_pressure_max": show(dry_pressure),
                      "cavity_first_step": start, "cavity_collapse_step": end,
                      "cavity_max_volume_per_area": show(volume), "breach_step": hit,
                      "cavity_max_volume_per_area_hi": show(volume_hi),
                      "peak_step": wet.peak_step, "H_spike_lo": show(HR + wet.rise_lo),
                      "H_spike_hi": show(HR + wet.rise_hi),
                      "excess_over_rating": show(HR + wet.rise_lo - rating)})
    return {"rating": show(rating), "H_linear": show(HR + a * V / GRAV), "grids": grids}, total


# gravity transmission main shared by theorems 3 and 4
M_L, M_D, M_F, M_A = R(8000), R(4, 5), R(9, 500), R(1000)
M_H, M_K2, M_TC, M_TOP = R(62), R(4, 3), R(96), R(30)
UNIFORM = [(R(0), R(1)), (M_TC, R(0))]


def staged(tk, yk):
    return [(R(0), R(1)), (tk, yk), (M_TC, R(0))]


def main_pipe(N, bits, f, a, h, schedule, steps):
    return Pipe("reservoir_valve", N, bits, M_L, M_D, f, a, h, ramp(M_TOP, N), steps,
                K2=M_K2, schedule=schedule)


def shut_step(N, a_fast):
    n = 0
    while n * M_L < M_TC * a_fast * N:
        n += 1
    return n


def theorem3(doc):
    """Box a +-5%, f +-15%, H0 +-3%; knee (16 s, 11/50); equal Tc = 96 s."""
    N, bits, knee = 8, 12, (R(16), R(11, 50))
    parts = {"a": 8, "f": 6, "H0": 2}
    centre = {"a": (M_A, R(1, 20)), "f": (M_F, R(3, 20)), "H0": (M_H, R(3, 100))}
    cuts = {}
    for k, (c, w) in centre.items():
        lo, hi = c * (1 - w), c * (1 + w)
        cuts[k] = [lo + (hi - lo) * R(i, parts[k]) for i in range(parts[k] + 1)]
    same(doc["common"], {"N": N, "bits": bits, "Tc": show(M_TC),
                         "knee": [show(q) for q in knee],
                         "cuts": {k: [show(q) for q in v] for k, v in cuts.items()}},
         "common")
    order = [[i, j, k] for i in range(8) for j in range(6) for k in range(2)]
    need(type(doc["cells"]) is list and len(doc["cells"]) == len(order), "box not covered")
    total, acc = 0, []
    fr = lambda f: f * M_L / (2 * GRAV * M_D)
    steady = lambda f, h: h - h / (1 + M_K2 * fr(f))        # friction loss at steady state
    for idx, cell in zip(order, doc["cells"]):
        need(type(cell) is dict, "cell object")
        same(sorted(cell), ["cell", "dt", "linear", "shut_by_step", "two_stage"], "cell keys")
        same(cell["cell"], idx, "cell index")
        a, f, h = (tuple(cuts[k][i:i + 2]) for k, i in zip(("a", "f", "H0"), idx))
        shut = shut_step(N, a[1])
        same(cell["dt"], [show(M_L / (N * a[1])), show(M_L / (N * a[0]))], "Courant step")
        same(cell["shut_by_step"], shut, "latest closure")
        lin = TubeCheck(main_pipe(N, bits, f, a, h, UNIFORM, shut + 1), cell["linear"], [])
        two = TubeCheck(main_pipe(N, bits, f, a, h, staged(*knee), shut + 24),
                        cell["two_stage"], [])
        total += lin.count + two.count
        M = two.tail()
        acc.append((lin.valve_lower, max(two.rise_hi, M),
                    min(two.pmin_lo, h[0] - M - M_TOP), lin.pmin_lo,
                    steady(f[0], h[0]), steady(f[1], h[1])))
    inf_lin, sup_two = min(q[0] for q in acc), max(q[1] for q in acc)
    need(inf_lin > 0 and all(0 <= q[1] < q[0] and 0 <= q[4] <= q[5] for q in acc),
         "invalid reduction bounds")
    r_static = 1 - sup_two / inf_lin
    r_cell = min(1 - (q[1] + q[5]) / (q[0] + q[5]) for q in acc)
    r_global = 1 - max(q[1] + q[5] for q in acc) / min(q[0] + q[4] for q in acc)
    floor, floor_lin = min(q[2] for q in acc), min(q[3] for q in acc)
    need(min(r_static, r_cell, r_global) >= R(2, 5), "reduction below 40 percent")
    need(floor > VAPOUR + 5, "cavitation margin below 5 m")
    need(floor_lin > VAPOUR, "linear comparator must stay liquid in the witness window")
    need(type(doc["cases"]) is list and len(doc["cases"]) == 4, "refinement cases")
    fine = []
    for j, n2 in enumerate((16, 32)):
        shut = shut_step(n2, M_A)
        got = {"N": n2}
        for i, (name, sch) in enumerate((("linear", UNIFORM), ("two_stage", staged(*knee)))):
            pipe = main_pipe(n2, 24, (M_F,) * 2, (M_A,) * 2, (M_H,) * 2, sch,
                             shut + 3 * n2 // 2)
            tc = run_case(doc["cases"][2 * j + i], pipe)
            need(tc.pmin_lo > VAPOUR, "refinement below vapour")
            total += tc.count
            got[name + "_rise"] = [show(tc.rise_lo), show(tc.rise_hi)]
            need(inf_lin < tc.rise_lo if name == "linear" else tc.rise_hi < sup_two,
                 "refined grid leaves the certified band")
        fine.append(got)
    return {"linear_rise_inf": show(inf_lin), "two_stage_rise_sup": show(sup_two),
            "reduction_static_global": show(r_static),
            "reduction_steady_cellwise": show(r_cell),
            "reduction_steady_global": show(r_global),
            "two_stage_pressure_inf": show(floor), "cavitation_margin": show(floor - VAPOUR),
            "linear_window_pressure_inf": show(floor_lin), "refinement": fine}, total


def theorem4(doc):
    """Knee opening 11/50; a 1/65536 s shift of the knee time flips the verdict."""
    quantum, tau = R(1, 65536), R(11, 50)
    # (mode, allowable head, last safe knee time in quanta)
    claims, total, cliffs = doc["claims"], 0, []
    need(len(doc["cases"]) == 8, "case count")
    for j, (mode, allow, k) in enumerate((("rupture", R(255, 2), 3786679),
                                          ("cavitation", R(163), 4040963))):
        times = [k * quantum - 1, k * quantum, (k + 1) * quantum, (k + 1) * quantum + 1]
        pts = []
        for i, tk in enumerate(times):
            pipe = main_pipe(16, 40, (M_F,) * 2, (M_A,) * 2, (M_H,) * 2, staged(tk, tau), 320)
            tc = run_case(doc["cases"][4 * j + i], pipe)
            total += tc.count
            top = (M_H + tc.rise_lo, M_H + tc.rise_hi)
            if i < 2:
                need(top[1] < allow and tc.pmin_lo > VAPOUR, "survival not certified")
            elif mode == "rupture":
                need(top[0] > allow and tc.pmin_lo > VAPOUR, "rupture not certified")
            else:
                need(tc.pmin_hi < VAPOUR and top[1] < allow, "cavitation not certified")
            pts.append({"t_knee": show(tk), "H_max": [show(q) for q in top],
                        "P_min": [show(tc.pmin_lo), show(tc.pmin_hi)]})
        cliffs.append({"mode": mode, "H_allow": show(allow), "points": pts})
    return {"quantum": show(quantum), "cliffs": cliffs}, total


THEOREMS = {
    "cert1_joukowsky_line_packing_blindness.json": (theorem1, ()),
    "cert2_cavitation_column_separation_spike.json": (theorem2, ()),
    "cert3_two_stage_closure_surge_reduction.json": (theorem3, ("common", "cells")),
    "cert4_critical_closure_cliff.json": (theorem4, ()),
}


def verify_document(name, doc):
    """Checks one parsed certificate. Returns (claims, node-time sample count)."""
    theorem, more = THEOREMS[name]
    need(type(doc) is dict, "certificate must be an object")
    same(sorted(doc), sorted(("format", "theorem", "cases", "claims") + more), "document")
    same(doc["format"], "hydrocert-q/2", "format")
    same(doc["theorem"], name[6:-5], "theorem")
    need(type(doc["cases"]) is list, "cases")
    try:
        claims, count = theorem(doc)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as exc:
        raise CertError("malformed certificate: %r" % (exc,))
    same(doc["claims"], claims, "claims")
    return claims, count


def verify_bytes(name, data, pinned=True):
    if pinned:
        need(hashlib.sha256(data).hexdigest() == PINS[name], "pinned SHA-256 mismatch")
    doc = strict_load(data)
    result = verify_document(name, doc)
    canonical = json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n"
    need(data == canonical.encode("ascii"), "noncanonical JSON encoding")
    return result


def decimal(q, places=4):
    """Truncated decimal text of a rational, integer arithmetic only."""
    q = R(q)
    n = abs(q.numerator) * 10**places // q.denominator
    text = str(n).rjust(places + 1, "0")
    return ("-" if q < 0 else "") + text[:-places] + "." + text[-places:]


def headline(name, c):
    d = lambda s: decimal(rat(s))
    if name.startswith("cert1"):
        g = c["grids"][0]
        return "H_lin %s < H_burst %s < H_nl %s m; breach step %d (t = %s s)" % (
            d(c["H_linear"]), d(c["H_burst"]), d(g["H_peak_lo"]), g["breach_step"],
            d(g["breach_time"]))
    if name.startswith("cert2"):
        g = c["grids"][0]
        return "uncavitated %s < rating %s < spike %s m; collapse step %d, breach step %d" % (
            d(g["uncavitated_pressure_max"]), d(c["rating"]), d(g["H_spike_lo"]),
            g["cavity_collapse_step"], g["breach_step"])
    if name.startswith("cert3"):
        return "reduction %s static, %s steady cellwise, %s steady global; margin %s m" % (
            d(c["reduction_static_global"]), d(c["reduction_steady_cellwise"]),
            d(c["reduction_steady_global"]), d(c["cavitation_margin"]))
    return "; ".join("%s flips between t_k = %s and %s s" % (
        q["mode"], decimal(rat(q["points"][1]["t_knee"]), 6),
        decimal(rat(q["points"][2]["t_knee"]), 6)) for q in c["cliffs"])


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--unpinned", action="store_true")
    parser.add_argument("--certs", default=os.path.join(here, "certs"))
    args = parser.parse_args(argv)
    folder, pinned = args.certs, not args.unpinned
    need(sorted(os.listdir(folder)) == sorted(THEOREMS), "certificate set mismatch")
    record = {}
    for name in sorted(THEOREMS):
        with open(os.path.join(folder, name), "rb") as fh:
            data = fh.read()
        claims, count = verify_bytes(name, data, pinned)
        record[name] = {"sha256": hashlib.sha256(data).hexdigest(), "claims": claims,
                        "node_samples": count}
        print("PASS %s (%d node-time samples)\n     %s" % (name, count, headline(name, claims)))
    text = json.dumps(record, sort_keys=True, separators=(",", ":"))
    print("VERIFICATION DIGEST %s" % hashlib.sha256(text.encode("ascii")).hexdigest())


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except CertError as err:
        print("REJECTED: %s" % err)
        sys.exit(1)
