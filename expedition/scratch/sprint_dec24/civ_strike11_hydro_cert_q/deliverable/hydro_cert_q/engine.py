"""Exact-rational method-of-characteristics tube propagator.

State.  With b = a/g and a reference head Href, each grid node carries the two
outgoing Riemann invariants

    F = (H - Href) + b V   (travels downstream)
    G = (H - Href) - b V   (travels upstream)

stored as integer intervals on the grid 2**-bits metres, always rounded
outward.  One step along a reach is

    F' = F - kappa (F-G)|F-G|,   G' = G + kappa (F-G)|F-G|,
    kappa = f dx g / (8 D a^2),

which is the explicit characteristic scheme with Darcy-Weisbach friction.
While 4 kappa |F-G| <= 1 both images are nondecreasing in F and in G, so the
extreme images are attained at corners. Decoupling inputs can widen the box.
"""
from fractions import Fraction

from .rational import ceil_q, floor_q, sqrt_sandwich

GUARD_BITS = 64


class EngineError(Exception):
    """The propagator could not certify a step."""


def tau_at(schedule, t):
    """Piecewise-linear valve opening, constant after the last breakpoint."""
    if t <= schedule[0][0]:
        return schedule[0][1]
    for (t0, y0), (t1, y1) in zip(schedule, schedule[1:]):
        if t <= t1:
            return y0 + (y1 - y0) * (t - t0) / (t1 - t0)
    return schedule[-1][1]


class Propagator:
    """Propagates one tube. `spec` holds Fractions, see instances.py."""

    def __init__(self, spec):
        self.s = spec
        self.N = spec["N"]
        self.S = 1 << spec["bits"]
        f_lo, f_hi = spec["f"]
        a_lo, a_hi = spec["a"]
        g, dx = spec["g"], spec["L"] / spec["N"]
        self.dt_long, self.dt_short = dx / a_lo, dx / a_hi
        self.b = (a_lo / g, a_hi / g)
        geo = dx * g / (8 * spec["D"])
        self.kappa = (geo * f_lo / a_hi**2, geo * f_hi / a_lo**2)
        self.k_lo, self.k_hi = self.kappa[0] / self.S, self.kappa[1] / self.S
        self.href = spec["href"]
        if spec["kind"] == "pump_reservoir" and any(
                spec[key][0] != spec[key][1] for key in ("a", "f", "href")):
            raise EngineError("pump model requires point parameters")
        self.collapses = []
        self.v = None
        if spec["cavity"]:
            self.v = []
            for z in spec["z"]:
                w = 2 * (z + spec["hvap"] - self.href[0]) * self.S
                if w.denominator != 1 or w.numerator % 2:
                    raise EngineError("vapour head must lie on the grid")
                self.v.append(w.numerator // 2)

    # ----- characteristic images -------------------------------------------
    def _down(self, F, G):
        d = F - G
        return F - (self.k_hi if d >= 0 else self.k_lo) * (d * abs(d))

    def _down_hi(self, F, G):
        d = F - G
        return F - (self.k_lo if d >= 0 else self.k_hi) * (d * abs(d))

    def _up(self, F, G):
        d = F - G
        return G + (self.k_lo if d >= 0 else self.k_hi) * (d * abs(d))

    def _up_hi(self, F, G):
        d = F - G
        return G + (self.k_hi if d >= 0 else self.k_lo) * (d * abs(d))

    # ----- initial steady state --------------------------------------------
    def initial(self):
        s, N, S = self.s, self.N, self.S
        slope = [f * (s["L"] / N) / (2 * s["g"] * s["D"]) for f in s["f"]]
        if s["kind"] == "reservoir_valve":
            # V0^2 = K2 H0 / (1 + K2 N slope): decreasing in f, increasing in H0;
            # slope*V0^2 is increasing in both.
            k2 = s["K2"]
            sq = lambda h, m: k2 * h / (1 + k2 * N * m)
            vsq = (sq(s["href"][0], slope[1]), sq(s["href"][1], slope[0]))
            drop = (slope[0] * sq(s["href"][0], slope[0]),
                    slope[1] * sq(s["href"][1], slope[1]))
            bits = s["bits"] + GUARD_BITS
            v = (sqrt_sandwich(vsq[0], bits)[0], sqrt_sandwich(vsq[1], bits)[1])
            head = lambda i: (-i * drop[1], -i * drop[0])
        else:
            v = (s["V0"], s["V0"])
            drop = slope[0] * s["V0"] ** 2
            head = lambda i: ((N - i) * drop, (N - i) * drop)
        self.v0 = v
        bv = (self.b[0] * v[0], self.b[1] * v[1])
        rows = [[], [], [], []]
        for i in range(N + 1):
            lo, hi = head(i)
            rows[0].append(floor_q((lo + bv[0]) * S))
            rows[1].append(ceil_q((hi + bv[1]) * S))
            rows[2].append(floor_q((lo - bv[1]) * S))
            rows[3].append(ceil_q((hi - bv[0]) * S))
        return rows

    # ----- valve boundary: V = K tau sqrt(max(H, 0)) -------------------------
    def _valve_g(self, phi, theta, h0, up):
        """Grid value of G = phi + theta - sqrt(theta^2 + 4 theta Phi), rounded."""
        Phi = Fraction(phi, self.S) + h0
        if theta == 0 or Phi <= 0:
            return phi
        x = theta * theta + 4 * theta * Phi
        lo, hi = sqrt_sandwich(x, self.s["bits"] + GUARD_BITS)
        base = Fraction(phi, self.S) + theta
        if up:
            g = ceil_q((base - lo) * self.S)
            # canonical: smallest g whose L = base - g/S satisfies L^2 <= x
            L = base - Fraction(g - 1, self.S)
            if L <= 0 or L * L <= x:
                g -= 1
            return g
        g = floor_q((base - hi) * self.S)
        U = base - Fraction(g + 1, self.S)
        if U >= 0 and U * U >= x:
            g += 1
        return g

    def _valve(self, n, p_lo, p_hi):
        s = self.s
        # n*dt decreases with a, tau decreases with t: theta is increasing in a.
        t_lo = tau_at(s["schedule"], n * self.dt_long)
        t_hi = tau_at(s["schedule"], n * self.dt_short)
        th_lo = s["K2"] * (t_lo * self.b[0]) ** 2
        th_hi = s["K2"] * (t_hi * self.b[1]) ** 2
        h_lo, h_hi = self.href
        if th_hi > 0 and Fraction(p_lo, self.S) + h_lo <= 0:
            raise EngineError("head at the valve is not certified positive")
        up = max(self._valve_g(p, th_lo, h_lo, True) for p in (p_lo, p_hi))
        down = min(self._valve_g(p, th_hi, h_hi, False) for p in (p_lo, p_hi))
        crit = Fraction(3, 4) * th_hi - h_hi          # stationary point of G
        if Fraction(p_lo, self.S) < crit < Fraction(p_hi, self.S):
            down = min(down, floor_q((-h_hi - th_hi / 4) * self.S))
        return down, up

    # ----- one time step ------------------------------------------------------
    def step(self, n, st, X):
        """Advance tube rows `st` and cavity table `X` {node: (lo, hi)}."""
        N, s = self.N, self.s
        Fl, Fh, Gl, Gh = st
        span = max(max(abs(h - l2), abs(l - h2))
                   for l, h, l2, h2 in zip(Fl, Fh, Gl, Gh))
        if self.v:
            for i in X:
                span = max(span, 2 * abs(Fl[i] - self.v[i]), 2 * abs(Fh[i] - self.v[i]),
                           2 * abs(Gl[i] - self.v[i]), 2 * abs(Gh[i] - self.v[i]))
        if 4 * self.k_hi * span > 1:
            raise EngineError("monotonicity condition violated")
        pl, ph = [None] * (N + 1), [None] * (N + 1)
        ml, mh = [None] * (N + 1), [None] * (N + 1)
        for i in range(N + 1):
            if i < N:
                # companion invariant on the downstream side of the node
                if i in X:
                    cl, ch = 2 * self.v[i] - Fl[i], 2 * self.v[i] - Fh[i]
                else:
                    cl, ch = Gl[i], Gh[i]
                pl[i + 1] = floor_q(self._down(Fl[i], cl))
                ph[i + 1] = ceil_q(self._down_hi(Fh[i], ch))
            if i > 0:
                if i in X:
                    cl, ch = 2 * self.v[i] - Gl[i], 2 * self.v[i] - Gh[i]
                else:
                    cl, ch = Fl[i], Fh[i]
                ml[i - 1] = floor_q(self._up(cl, Gl[i]))
                mh[i - 1] = ceil_q(self._up_hi(ch, Gh[i]))
        nx = {}
        nFl, nFh, nGl, nGh = pl, ph, ml, mh
        if s["kind"] == "reservoir_valve":
            nFl[0], nFh[0] = -mh[0], -ml[0]
            nGl[N], nGh[N] = self._valve(n, pl[N], ph[N])
            return [nFl, nFh, nGl, nGh], nx
        # pump (velocity ramp) upstream, reservoir downstream
        nGl[N], nGh[N] = -ph[N], -pl[N]
        ramp = 1 - n * self.dt_long / s["trip_time"]
        u = 2 * self.b[0] * s["V0"] * max(ramp, Fraction(0)) * self.S
        u_lo, u_hi = 2 * floor_q(u / 2), 2 * ceil_q(u / 2)
        nFl[0], nFh[0] = ml[0] + u_lo, mh[0] + u_hi
        if s["cavity"]:
            for i in range(N):
                x_lo, x_hi = X.get(i, (0, 0))
                v = self.v[i]
                if i == 0:
                    lo = x_lo + v - mh[0] - u_hi // 2
                    hi = x_hi + v - ml[0] - u_lo // 2
                else:
                    lo = x_lo + 2 * v - ph[i] - mh[i]
                    hi = x_hi + 2 * v - pl[i] - ml[i]
                if lo > 0:
                    nx[i] = (lo, hi)
                elif hi > 0:
                    raise EngineError("cavity state undecided at node %d step %d" % (i, n))
                elif x_lo > 0:
                    # Hold the arrivals fixed until the old volume is drained.
                    # The liquid part of the step has equal in/out flow.
                    drain_min, drain_max = x_hi - hi, x_lo - lo
                    self.collapses.append((n, i, Fraction(x_lo, drain_max),
                                           Fraction(x_hi, drain_min)))
            for i in nx:
                v2 = 2 * self.v[i]
                p_lo, p_hi, m_lo, m_hi = pl[i], ph[i], ml[i], mh[i]
                nFl[i], nFh[i] = v2 - m_hi, v2 - m_lo
                if i > 0:
                    nGl[i], nGh[i] = v2 - p_hi, v2 - p_lo
        return [nFl, nFh, nGl, nGh], nx

    def run(self):
        self.collapses.clear()
        rows, X = self.initial(), {}
        tube, cav = [rows], []
        for n in range(1, self.s["steps"] + 1):
            rows, X = self.step(n, rows, X)
            tube.append(rows)
            for i in sorted(X):
                cav.append([n, i, X[i][0], X[i][1]])
        return tube, cav
