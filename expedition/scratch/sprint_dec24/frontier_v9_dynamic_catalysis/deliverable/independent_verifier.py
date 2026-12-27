#!/usr/bin/env python3
"""Independent audit of results.json.

Shares no code with the solver or the C kernel and uses other algorithms:
  static states    spanning-tree formula (King and Altman), written out by hand
  pulsed orbits    50-digit decimal propagators and Gaussian elimination
  nonlinear orbits extrapolated linearly implicit Euler on the claimed orbit
  resonance        complex linear solves instead of relaxation modes
It then tampers with the certificate and demands that every forgery is caught
by the check that should catch it. Standard library only.

  independent_verifier.py results.json
"""
import copy
import json
import math
import random
import sys
from decimal import Decimal, getcontext

getcontext().prec = 50
QE = 1.602176634e-19
N2_STEPS = ((0, 1), (1, 2), (2, 0), (0, 3), (3, 0))  # state before, state after


def dec(x):
    return Decimal(repr(float(x)))


def close(a, b, rel=1e-6, floor=0.0):
    return abs(a - b) <= rel * max(abs(a), abs(b)) + floor


class Audit:
    def __init__(self):
        self.count, self.failures = 0, []

    def check(self, name, ok, detail=""):
        self.count += 1
        if not ok:
            self.failures.append((name, str(detail)))


# ------------------------------------------------------------ thermodynamics
def step_energies(p, G, shift=0.0):
    """Formation energies on the scaling lines, then differences along steps."""
    form = {0: 0.0, 1: G, 2: p["alpha"] * G + p["delta"] + shift, 3: p["alpha_H"] * G + p["delta_H"]}
    product = -p["n_e"] * p["E0"]  # free energy of the whole nitrogen reaction at U = 0
    return [form[1] - form[0], form[2] - form[1], product - form[2], form[3], -form[3]]


def rate_pair(k, beta, a):
    return k * (-beta * a).exp(), k * ((1 - beta) * a).exp()


def phase_rates(p, g, U):
    out = []
    for j in range(5):
        a = (dec(g[j]) + dec(p["z"][j]) * dec(U)) / dec(p["RT"])
        out.append(rate_pair(dec(p["k"][j]), dec(p["beta"][j]), a))
    return out


# --------------------------------------------------------------- linear orbits
def mat_mul(A, B):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, c)) for c in cols] for row in A]


def mat_vec(A, v):
    return [sum(x * y for x, y in zip(row, v)) for row in A]


def solve(A, b):
    n = len(b)
    M = [list(row) + [v] for row, v in zip(A, b)]
    for k in range(n):
        m = max(range(k, n), key=lambda i: abs(M[i][k]))
        M[k], M[m] = M[m], M[k]
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            if f != 0:
                M[i] = [a - f * c for a, c in zip(M[i], M[k])]
    x = [M[0][0] * 0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))) / M[i][i]
    return x


def propagate(W, t, terms):
    """exp(W t) and its time integral by Taylor series and doubling."""
    n, size = len(W), max(sum(abs(v) for v in row) for row in W) * t
    halvings = 0
    while size > 0.5:
        size /= 2
        halvings += 1
    h = t / 2 ** halvings
    zero, one = t * 0, t * 0 + 1
    eye = [[one if i == j else zero for j in range(n)] for i in range(n)]
    E, S, T = [r[:] for r in eye], [r[:] for r in eye], eye
    for k in range(1, terms):
        T = [[v * h / k for v in row] for row in mat_mul(T, W)]
        E = [[a + b for a, b in zip(r, q)] for r, q in zip(E, T)]
        S = [[a + b / (k + 1) for a, b in zip(r, q)] for r, q in zip(S, T)]
    S = [[v * h for v in row] for row in S]
    for _ in range(halvings):
        S = [[a + b for a, b in zip(r, q)] for r, q in zip(S, mat_mul(E, S))]
        E = mat_mul(E, E)
    return E, S


def generator(n, steps, pairs):
    zero = pairs[0][0] * 0
    W = [[zero] * n for _ in range(n)]
    for (a, b), (f, r) in zip(steps, pairs):
        W[b][a] += f
        W[a][a] -= f
        W[a][b] += r
        W[b][b] -= r
    return W


def orbit(n, steps, phase_pairs, dt, terms=30):
    """Periodic orbit of a linear network: phase starts and step extents."""
    maps = [propagate(generator(n, steps, pr), t, terms) for pr, t in zip(phase_pairs, dt)]
    P = maps[0][0]
    for E, _ in maps[1:]:
        P = mat_mul(E, P)
    one = dt[0] * 0 + 1
    A = [[P[i][j] - (one if i == j else 0) for j in range(n)] for i in range(n - 1)] + [[one] * n]
    y = solve(A, [one * 0] * (n - 1) + [one])
    starts, extents = [], []
    for (E, S), pairs in zip(maps, phase_pairs):
        starts.append(y)
        m = mat_vec(S, y)
        extents.append([f * m[a] - r * m[b] for (a, b), (f, r) in zip(steps, pairs)])
        y = mat_vec(E, y)
    return starts, extents


# -------------------------------------------------------------- bookkeeping
def slopes(kind, K, stairs, w):
    """Potential levels, durations and ramp rates of each waveform."""
    if kind == 0:
        T, weight = math.exp(w[2 * K]), [math.exp(v) for v in w[K:2 * K]]
        return list(w[:K]), [T * v / sum(weight) for v in weight], [0.0] * K, T
    mean, amp, T = w[0], w[1], math.exp(w[2])
    if kind == 1:
        return [mean + amp, mean - amp], [T / 2] * 2, [0.0] * 2, T
    x = [(k + 0.5) / stairs for k in range(stairs)]
    if kind == 2:
        return ([mean + amp * math.sin(2 * math.pi * v) for v in x], [T / stairs] * stairs,
                [amp * 2 * math.pi / T * math.cos(2 * math.pi * v) for v in x], T)
    return [mean + amp * (2 * v - 1) for v in x], [T / stairs] * stairs, [2 * amp / T] * stairs, T


def account(p, kind, one_way, w, U, slope, T, extents):
    """Energy per site and second. extents: per phase [N extent, H2 extent, electrons]."""
    q = p["C_dl"] * 1e-6 / (QE * p["sites"])
    va = p["anode"]
    tof = sum(e[0] for e in extents) / T
    h_out = sum(max(e[1], 0.0) for e in extents) / T
    h_in = sum(max(-e[1], 0.0) for e in extents) / T
    n = len(U)
    faradaic = [e[2] / T * (va - u) for e, u in zip(extents, U)]
    ramp = [-q * s * (T / n) / T * (va - u) for s, u in zip(slope, U)] if kind >= 2 else [0.0] * n
    spent = sum(max(a + b, 0.0) for a, b in zip(faradaic, ramp)) if one_way else sum(faradaic)
    if kind <= 1:
        jumps = [(U[i], U[(i + 1) % n]) for i in range(n)] if n > 1 else []
        cap = sum(q * max(a - b, 0.0) * (va - b) if one_way else q * (a - b) ** 2 / 2 for a, b in jumps) / T
    else:
        rc, amp = p["Rs"] * p["C_dl"] * 1e-6, w[1]
        if kind == 2:
            om = 2 * math.pi / T
            cap = q * amp ** 2 * rc * om ** 2 / 2 / (1 + (om * rc) ** 2)
        else:
            span = 2 * amp
            cap = q * span ** 2 * rc / T ** 2
            cap += (q * max(span, 0.0) * (va - (w[0] - amp)) if one_way else q * span ** 2 / 2) / T
    power = spent + cap + 2 * va * h_in
    useful = p["n_e"] * (va - p["E0"]) * tof
    return {"TOF": tof, "FE": p["n_e"] * tof / (p["n_e"] * abs(tof) + 2 * h_out), "eta": useful / power, "cap": cap,
            "power": power, "h2_out": h_out, "h2_in": h_in, "electric": sum(faradaic)}


def recompute(p, x, kind=0, K=2, stairs=24, one_way=False):
    G, w = x[0], x[1:]
    g = step_energies(p, G)
    if K == 1:
        U, dt, slope, T = [w[0]], [1.0], [0.0], 1.0
        s = static_state(p, g, w[0])
        ext = [[s["N"], s["H"], sum(z * v for z, v in zip(p["z"], s["flux"]))]]
    else:
        U, dt, slope, T = slopes(kind, K, stairs, w)
        _, X = orbit(4, N2_STEPS, [phase_rates(p, g, u) for u in U], [dec(t) for t in dt])
        ext = [[float(v[2]), float(v[4]), sum(z * float(q) for z, q in zip(p["z"], v))] for v in X]
    return account(p, kind, one_way, w, U, slope, T, ext)


# ------------------------------------------------------------ static ceilings
def static_state(p, g, U):
    """Steady state from spanning trees: a triangle with one side branch."""
    rt = p["RT"]
    f, r = [], []
    for j in range(5):
        a = (g[j] + p["z"][j] * U) / rt
        f.append(p["k"][j] * math.exp(-p["beta"][j] * a))
        r.append(p["k"][j] * math.exp((1 - p["beta"][j]) * a))
    w0 = f[1] * f[2] + r[0] * f[2] + r[0] * r[1]
    w1 = f[0] * r[1] + f[0] * f[2] + r[2] * r[1]
    w2 = f[1] * r[2] + f[1] * f[0] + r[2] * r[0]
    hyd = (f[3] + r[4]) / (r[3] + f[4])
    total = w0 * (1 + hyd) + w1 + w2
    n = (f[0] * f[1] * f[2] - r[0] * r[1] * r[2]) / total
    h = (f[3] - r[3] * hyd) * w0 / total
    return {"N": n, "H": h, "flux": [n, n, n, h, h], "free": w0 / total}


def static_eta(p, s, U):
    va = p["anode"]
    drawn = (p["n_e"] * s["N"] + 2 * s["H"]) * (va - U) + 2 * va * max(-s["H"], 0.0)
    useful = p["n_e"] * (va - p["E0"]) * s["N"]
    return useful / drawn if drawn > 0 and 0 < useful <= drawn else -1.0


def grid_ceiling(p, targets, nG, nU, box=(-1.5, 1.5, -1.5, 0.3)):
    best = {t: 0.0 for t in targets}
    for i in range(nG):
        g = step_energies(p, box[0] + (box[1] - box[0]) * i / (nG - 1))
        for j in range(nU):
            U = box[2] + (box[3] - box[2]) * j / (nU - 1)
            s = static_state(p, g, U)
            if s["N"] <= 0:
                continue
            e = static_eta(p, s, U)
            for t in targets:
                if e >= t and s["N"] > best[t]:
                    best[t] = s["N"]
    return best


# ------------------------------------------------------------ certificate
def audit_certificate(c, ceiling):
    """All laws on one limit cycle. ceiling: this file's own static optimum."""
    A = Audit()
    p, g, phases, claims = c["params"], c["step_energy"], c["phases"], c["claims"]
    rt = p["RT"]
    line = step_energies(p, c["G"])
    A.check("scaling_line", all(close(a, b, 1e-8, 1e-9) for a, b in zip(g, line)), (g, line))
    A.check("cycle_closure", abs(sum(g[:3]) + p["n_e"] * p["E0"]) < 1e-9 and abs(g[3] + g[4]) < 1e-9, g)
    for ph in phases:
        for j in range(5):
            a = (g[j] + p["z"][j] * ph["U"]) / rt
            lf, lb = math.log(ph["kf"][j]), math.log(ph["kb"][j])
            A.check("detailed_balance", abs(lf - lb + a) < 1e-7, (j, lf - lb, -a))
            A.check("rate_prefactor", abs((1 - p["beta"][j]) * lf + p["beta"][j] * lb - math.log(p["k"][j])) < 1e-7, j)
        A.check("site_conservation", abs(sum(ph["start"]) - 1) < 1e-9 and min(ph["start"]) >= 0, ph["start"])
    # walk the claimed start state through one period with the claimed rates
    dt = [dec(ph["dt"]) for ph in phases]
    T = float(sum(dt))
    y0 = y = [dec(v) for v in phases[0]["start"]]
    flux, entropy, states = [], [], []
    for ph, t in zip(phases, dt):
        pairs = [(dec(f), dec(b)) for f, b in zip(ph["kf"], ph["kb"])]
        W = generator(4, N2_STEPS, pairs)
        A.check("phase_start", all(abs(float(u) - v) < 1e-8 for u, v in zip(y, ph["start"])), ph["U"])
        E, S = propagate(W, t, 30)
        m, end = mat_vec(S, y), mat_vec(E, y)
        X = [f * m[a] - b * m[d] for (a, d), (f, b) in zip(N2_STEPS, pairs)]
        flux.append([float(v) / T for v in X])
        aff = [-(g[j] + p["z"][j] * ph["U"]) / rt for j in range(5)]
        mix = sum(float(u) * math.log(float(u)) for u in end if u > 0) - sum(
            float(u) * math.log(float(u)) for u in y if u > 0)
        entropy.append(sum(float(v) * a for v, a in zip(X, aff)) - mix)
        for k in range(0, 13, 2):  # pointwise entropy production on a log grid inside the phase
            tau = t * dec(10.0 ** (-k / 2))
            z = [float(v) for v in mat_vec(propagate(W, tau, 30)[0], y)]
            if min(z) > 0:
                states.append(sum((float(f) * z[a] - float(b) * z[d]) * (aff[j] + math.log(z[a] / z[d]))
                                  for j, ((a, d), (f, b)) in enumerate(zip(N2_STEPS, pairs))))
        y = end
    gap = max(abs(float(a - b)) for a, b in zip(y, y0))
    A.check("limit_cycle", gap < 1e-10, "|theta(T) - theta(0)| = %.3g" % gap)
    scale = max(abs(v) for row in flux for v in row)
    A.check("flux_integral", all(close(a, b, 1e-6, 1e-9 * scale) for r, ph in zip(flux, phases)
                                 for a, b in zip(r, ph["flux"])), "recomputed fluxes differ")
    total = [sum(ph["flux"][j] for ph in phases) for j in range(5)]
    A.check("mass_balance", close(total[0], total[1], 1e-7) and close(total[1], total[2], 1e-7)
            and close(total[3], total[4], 1e-7), total)
    A.check("second_law_phase", min(entropy) >= 0, entropy)
    A.check("second_law_pointwise", bool(states) and min(states) >= -1e-9, min(states) if states else "no states")
    diss = -sum(ph["flux"][j] * (g[j] + p["z"][j] * ph["U"]) for ph in phases for j in range(5))
    A.check("dissipation", diss > 0 and close(diss, claims["dissipation"], 1e-6)
            and close(sum(entropy) * rt / T, claims["dissipation"], 1e-5), (diss, sum(entropy) * rt / T, claims["dissipation"]))
    ext = [[ph["flux"][2] * T, ph["flux"][4] * T, sum(z * f for z, f in zip(p["z"], ph["flux"])) * T] for ph in phases]
    own = account(p, 0, c["account"] == "one_way", None, [ph["U"] for ph in phases], [0.0] * len(phases), T, ext)
    A.check("capacitor", close(own["cap"], claims["cap"], 1e-6) and claims["cap"] > 0, (own["cap"], claims["cap"]))
    A.check("turnover", close(own["TOF"], claims["TOF"], 1e-6), (own["TOF"], claims["TOF"]))
    A.check("faradaic_efficiency", close(own["FE"], claims["FE"], 1e-6), (own["FE"], claims["FE"]))
    A.check("energy_efficiency", close(own["power"], claims["power"], 1e-6) and close(own["eta"], claims["eta"], 1e-6)
            and 0 < claims["eta"] < 1, (own["eta"], claims["eta"]))
    # first law: electrical work in = chemistry stored + heat
    stored = p["n_e"] * (p["anode"] - p["E0"]) * own["TOF"] + 2 * p["anode"] * (own["h2_out"] - own["h2_in"])
    A.check("first_law", close(own["electric"], stored + diss, 1e-6), (own["electric"], stored + diss))
    A.check("static_ceiling", close(c["static_TOF"], ceiling, 2e-3), (c["static_TOF"], ceiling))
    A.check("gain", close(c["gain"], claims["TOF"] / ceiling, 3e-3), (c["gain"], claims["TOF"] / ceiling))
    return A


# --------------------------------------------------------- nonlinear networks
class Network:
    """Steps as (reactants, products, energy / RT, z / RT, beta, k); lateral
    interaction matrix w / RT acts on the energy of each adsorbed state."""

    def __init__(self, n, steps, blocks, w=None):
        self.n, self.steps, self.blocks, self.w = n, steps, blocks, w

    def rates(self, y, U, jac=False):
        n, out, J = self.n, [], []
        mu = [sum(a * b for a, b in zip(row, y)) for row in self.w] if self.w else [0.0] * n
        for re, pr, g, z, be, k in self.steps:
            a = g + z * U + sum(mu[i] for i in pr) - sum(mu[i] for i in re)
            f, b = k * math.exp(-be * a), k * math.exp((1 - be) * a)
            ff, bb = f * math.prod(y[i] for i in re), b * math.prod(y[i] for i in pr)
            out.append(ff - bb)
            if jac:
                row = [0.0] * n
                for q, i in enumerate(re):
                    row[i] += f * math.prod(y[m] for u, m in enumerate(re) if u != q)
                for q, i in enumerate(pr):
                    row[i] -= b * math.prod(y[m] for u, m in enumerate(pr) if u != q)
                if self.w:
                    for i in range(n):
                        d = sum(self.w[m][i] for m in pr) - sum(self.w[m][i] for m in re)
                        row[i] += (-be * ff - (1 - be) * bb) * d
                J.append(row)
        return (out, J) if jac else out

    def spread(self, r):
        d = [0.0] * self.n
        for v, (re, pr, *_rest) in zip(r, self.steps):
            for i in re:
                d[i] -= v
            for i in pr:
                d[i] += v
        return d

    def euler(self, y, U, H, m):
        """m linearly implicit Euler substeps with one Jacobian."""
        h = H / m
        _, Jr = self.rates(y, U, True)
        n = self.n
        cols = [self.spread([row[k] for row in Jr]) for k in range(n)]
        M = [[(1.0 if i == k else 0.0) - h * cols[k][i] for k in range(n)] for i in range(n)]
        q, y = [0.0] * len(self.steps), list(y)
        for _ in range(m):
            r = self.rates(y, U)
            d = solve(M, [h * v for v in self.spread(r)])
            q = [a + h * (v + sum(b * c for b, c in zip(row, d))) for a, v, row in zip(q, r, Jr)]
            y = [a + b for a, b in zip(y, d)]
        return y + q

    def phase(self, y, U, T, tol):
        """Extrapolation in the substep count (1, 2, 3, 4) with step control."""
        n, t, H, ext = self.n, 0.0, min(T, 1e-9), [0.0] * len(self.steps)
        for _ in range(4000):
            H = min(H, T - t)
            rows = []
            for i, m in enumerate((1, 2, 3, 4)):
                rows.append([self.euler(y, U, H, m)])
                for k in range(i):
                    ratio = (i + 1) / (i - k)
                    rows[i].append([a + (a - b) / (ratio - 1) for a, b in zip(rows[i][k], rows[i - 1][k])])
            best, prev = rows[3][3], rows[3][2]
            err = max(abs(a - b) for a, b in zip(best[:n], prev[:n])) / tol
            if err <= 1 or H <= 1e-18:
                t += H
                y = [max(v, 0.0) for v in best[:n]]
                for lo, hi in self.blocks:
                    s = sum(y[lo:hi])
                    y[lo:hi] = [v * self.total(lo) / s for v in y[lo:hi]]
                ext = [a + b for a, b in zip(ext, best[n:])]
                if t >= T * (1 - 1e-12):
                    return y, ext
            H *= min(6.0, max(0.1, 0.8 * (err + 1e-9) ** -0.25))
        return None, None

    def total(self, lo):
        return self.totals[lo]

    def steady(self, y, U):
        """Implicit Euler with growing steps in 50-digit arithmetic."""
        n = self.n
        pairs = []
        for re, pr, g, z, be, k in self.steps:
            f, b = rate_pair(dec(k), dec(be), dec(g) + dec(z) * dec(U))
            pairs.append((re, pr, f, b))
        y, h = [dec(v) for v in y], Decimal("1e-6")
        for it in range(90):
            old = y
            for _ in range(3):
                res = [a - b for a, b in zip(y, old)]
                M = [[Decimal(int(i == j)) for j in range(n)] for i in range(n)]
                for re, pr, f, b in pairs:
                    v = f * math.prod((y[i] for i in re), start=Decimal(1)) - b * math.prod((y[i] for i in pr), start=Decimal(1))
                    grad = {}
                    for s, side, k in ((1, re, f), (-1, pr, b)):
                        for q, i in enumerate(side):
                            grad[i] = grad.get(i, 0) + s * k * math.prod(
                                (y[m] for u, m in enumerate(side) if u != q), start=Decimal(1))
                    for s, side in ((1, re), (-1, pr)):
                        for i in side:
                            res[i] += s * h * v
                            for j, d in grad.items():
                                M[i][j] += s * h * d
                y = [a - d for a, d in zip(y, solve(M, res))]
            if min(y) < 0:
                y = [max(v, Decimal("1e-45")) for v in y]
            if it > 20 and max(abs(a - b) for a, b in zip(y, old)) < Decimal("1e-30") and h > Decimal("1e14"):
                break
            h *= 5
        flux = [f * math.prod((y[i] for i in re), start=Decimal(1)) - b * math.prod((y[i] for i in pr), start=Decimal(1))
                for re, pr, f, b in pairs]
        return [float(v) for v in y], [float(v) for v in flux]


def nitrogen_network(p, x, blocks):
    rt, steps = p["RT"], []
    for b in range(blocks):
        g = step_energies(p, x[b], p["shift"] if b else 0.0)
        for j, (a, d) in enumerate(N2_STEPS):
            steps.append(((4 * b + a,), (4 * b + d,), g[j] / rt, p["z"][j] / rt, p["beta"][j], p["k"][j]))
    w = None
    if blocks == 2:
        hop = p["alpha"] * (x[1] - x[0]) + p["shift"]
        steps.append(((2, 4), (0, 6), hop / rt, 0.0, 0.5, p["k_hop"]))
    else:
        if p["k_tafel"]:
            steps.append(((3, 3), (0, 0), -2 * step_energies(p, x[0])[3] / rt, 0.0, 0.5, p["k_tafel"]))
        w = [[0.0] * 4 for _ in range(4)]
        w[3][3] = p["w_HH"] / rt
        for i in (1, 2):
            w[i][3] = w[3][i] = p["w_HN"] / rt
    net = Network(4 * blocks, steps, [(4 * b, 4 * b + 4) for b in range(blocks)], w)
    net.totals = {0: 1.0} if blocks == 1 else {0: x[2], 4: 1 - x[2]}
    return net


def network_extents(p, ext, blocks):
    """[nitrogen, hydrogen, electrons] of one phase, plus the balance defect."""
    N = sum(ext[5 * b + 2] for b in range(blocks))
    H = sum(ext[5 * b + 4] for b in range(blocks)) + (ext[5] if blocks == 1 and len(ext) == 6 else 0.0)
    el = sum(p["z"][j] * ext[5 * b + j] for b in range(blocks) for j in range(5))
    return [N, H, el]


def audit_orbit(A, name, p, row, blocks):
    """Integrate a claimed nonlinear orbit once and compare."""
    net, o = nitrogen_network(p, row["x"], blocks), row["orbit"]
    y0 = y = o["start"][0]
    exts = []
    for U, T, start in zip(o["U"], o["dt"], o["start"], strict=True):
        A.check(name + " phase start", max(abs(a-b) for a,b in zip(y,start,strict=True)) < 1e-5, start)
        y, e = net.phase(y, U, T, 1e-7)
        if y is None:
            A.check(name + " integrates", False)
            return
        exts.append(network_extents(p, e, blocks))
    gap = max(abs(a - b) for a, b in zip(y, y0))
    A.check(name + " closes", gap < 1e-5, gap)
    own = account(p, 0, True, None, o["U"], [0.0] * len(o["U"]), sum(o["dt"]), exts)
    for key, tol in (("TOF", 3e-3), ("FE", 3e-3), ("eta", 3e-3), ("cap", 1e-6)):
        A.check("%s %s" % (name, key), close(own[key], row["score"][key], tol), (own[key], row["score"][key]))


# ------------------------------------------------------------- bare cycle
def ring_energies(alpha, delta, G, U):
    I1, I2 = G, alpha * G + delta
    return [I1 + U, I2 - I1 + U, -I2]


def ring_static(alpha, delta, G, U):
    g = ring_energies(alpha, delta, G, U)
    f, r = [math.exp(-v / 2) for v in g], [math.exp(v / 2) for v in g]
    trees = (f[1] * f[2] + r[0] * f[2] + r[0] * r[1] + f[0] * r[1] + f[0] * f[2] + r[2] * r[1]
             + f[1] * r[2] + f[1] * f[0] + r[2] * r[0])
    return (f[0] * f[1] * f[2] - r[0] * r[1] * r[2]) / trees


def floor_value(J, M):
    """Smallest dissipation per turnover: solve 2 sinh(A / 2) = M J by Newton."""
    a = math.log1p(M * J)
    for _ in range(60):
        a -= (2 * math.sinh(a / 2) - M * J) / math.cosh(a / 2)
    return M * a


def audit_floor(A, name, dissipation, J):
    A.check(name, dissipation >= floor_value(J, 3) * (1 - 1e-9), (dissipation, floor_value(J, 3)))


def ring_orbit(alpha, delta, x, binding):
    T, w = math.exp(x[5]), [math.exp(v) for v in x[3:5]]
    dt = [dec(T * v / sum(w)) for v in w]
    g = [ring_energies(alpha, delta, x[k], x[2]) if binding else ring_energies(alpha, delta, x[0], x[1 + k]) for k in (0, 1)]
    pairs = [[rate_pair(Decimal(1), Decimal("0.5"), dec(v)) for v in row] for row in g]
    _, X = orbit(3, ((0, 1), (1, 2), (2, 0)), pairs, dt)
    period = float(sum(dt))
    J = float(X[0][0] + X[1][0]) / period
    heat = -sum(float(X[k][j]) * g[k][j] for k in (0, 1) for j in range(3)) / period
    return J, heat / J


def ring_pair(alpha, delta, shift, x):
    steps = []
    for b in (0, 1):
        g = ring_energies(alpha, delta + b * shift, x[b], x[3])
        steps += [((3 * b + a,), (3 * b + d,), g[j], 0.0, 0.5, 1.0) for j, (a, d) in enumerate(((0, 1), (1, 2), (2, 0)))]
    hop1 = x[1] - x[0]
    steps += [((1, 3), (0, 4), hop1, 0.0, 0.5, 1e6), ((2, 3), (0, 5), alpha * hop1 + shift, 0.0, 0.5, 1e6)]
    net = Network(6, steps, [(0, 3), (3, 6)])
    _, r = net.steady([x[2] / 3] * 3 + [(1 - x[2]) / 3] * 3, 0.0)
    J = r[0] + r[3]
    A = -sum(v * s[2] for v, s in zip(r, steps))
    return J, A / J, abs((r[2] + r[5]) / J - 1)


def loop_defect(energy):
    """Free energy gained by adsorbing on A, hopping to B and undoing it there."""
    a, b, hop = energy[0:5], energy[5:10], energy[10]
    return a[0] + a[1] + hop - b[1] - b[0]


# ------------------------------------------------------------- resonance
def second_order(K, p, alpha, beta, w):
    """J2 at angular frequency w from one complex solve of (i w P + L) u = L g."""
    L = [[K[0] + K[2], -K[0], -K[2]], [-K[0], K[0] + K[1], -K[1]], [-K[2], -K[1], K[1] + K[2]]]
    g, s = [0.0, 1.0, alpha], [1.0, alpha - 1, -alpha]
    q = [0.0] * 3
    for j in range(3):
        q[j] += beta[j] * s[j]
        q[(j + 1) % 3] += (1 - beta[j]) * s[j]
    M = [[L[i][j] + (1j * w * p[i] if i == j else 0) + p[i] * p[j] for j in range(3)] for i in range(3)]
    u = solve(M, [sum(L[i][j] * g[j] for j in range(3)) + 0j for i in range(3)])
    tail = sum(v * v * (b - 0.5) for v, b in zip(s, beta))
    return (sum(a * b for a, b in zip(q, u)).real + tail) / sum(1 / k for k in K), tail / sum(1 / k for k in K)


def audit_resonance(A, r, cases=250):
    A.check("resonance report clean", r["mismatches"] == 0 and r["resonant"] > 500, r)
    rng, seen = random.Random(91), 0
    for t in range(cases):
        lk, G = [rng.gauss(0, 1) for _ in range(3)], [0.0, rng.gauss(0, 1), rng.gauss(0, 1)]
        alpha = rng.uniform(-1.5, 2.5)
        beta = [0.5] * 3 if t % 2 else [rng.uniform(0.2, 0.8) for _ in range(3)]
        Z = sum(math.exp(-v) for v in G)
        p = [math.exp(-v) / Z for v in G]
        K = [math.exp(lk[j] - beta[j] * (G[(j + 1) % 3] - G[j])) * p[j] for j in range(3)]
        fast = max((K[0] + K[2]) / p[0], (K[0] + K[1]) / p[1], (K[1] + K[2]) / p[2])
        w = [fast * 10 ** (-6 + 9 * i / 90) for i in range(91)]
        vals = [second_order(K, p, alpha, beta, v)[0] for v in w]
        limit = second_order(K, p, alpha, beta, 1.0)[1]
        scale = max(abs(v) for v in vals)
        A.check("zero-frequency limit", abs(vals[0]) < 1e-6 * scale, vals[0])
        # end slopes measured on the curve itself
        low = second_order(K, p, alpha, beta, 1e-3 * fast * min(p))[0]
        high = second_order(K, p, alpha, beta, 1e3 * fast)[0] - limit
        inward = low > 0 and high > 0
        peak = max(vals) > max(0.0, limit) + 1e-7 * scale
        if abs(high) > 1e-9 * scale and abs(low) > 1e-9 * scale:
            A.check("peak iff both end slopes point inward", peak == inward, (t, low, high))
            seen += peak
    A.check("both outcomes seen", 20 < seen < cases - 20, seen)
    e = r["example"]
    for alpha in (0.17, 0.19, 1.5, 2.81, 2.84):
        K = [1.0, 2.0, 4.0]
        top = max(second_order(K, [1 / 3] * 3, alpha, [0.5] * 3, 10 ** (i / 10))[0] for i in range(-20, 40))
        A.check("slope window example", (top > 1e-9) == (alpha < e["slope_edges"][0] or alpha > e["slope_edges"][1]), alpha)
    # small-amplitude simulation of the full equations against second order
    for alpha, beta in ((2.0, [0.5] * 3), (-0.7, [0.6, 0.5, 0.45])):
        G, lk = [0.0, 0.4, -0.3], [0.2, -0.5, 0.6]
        Z = sum(math.exp(-v) for v in G)
        p = [math.exp(-v) / Z for v in G]
        base = [G[(j + 1) % 3] - G[j] for j in range(3)]
        K = [math.exp(lk[j] - beta[j] * base[j]) * p[j] for j in range(3)]
        for w in (0.6, 3.0):
            N, eps, T = 40, 0.02, 2 * math.pi / w
            pairs = []
            for i in range(N):
                e_i = eps * math.sin(2 * math.pi * (i + 0.5) / N)
                st = [base[j] + e_i * s for j, s in enumerate((1.0, alpha - 1, -alpha))]
                pairs.append([(math.exp(lk[j] - beta[j] * st[j]), math.exp(lk[j] + (1 - beta[j]) * st[j])) for j in range(3)])
            _, X = orbit(3, ((0, 1), (1, 2), (2, 0)), pairs, [T / N] * N, 14)
            J2 = sum(v[0] for v in X) / T / (eps * eps / 2)
            A.check("simulation follows second order", close(J2, second_order(K, p, alpha, beta, w)[0], 1e-2, 1e-5),
                    (J2, second_order(K, p, alpha, beta, w)[0]))


def zero_drive_forgery(pairs):
    """True when a static cycle with zero net affinity is consistent: the
    product of forward over backward constants must be one, and then J = 0."""
    ratio = math.fsum(math.log(f / b) for f, b in pairs)
    f, r = [v[0] for v in pairs], [v[1] for v in pairs]
    J = f[0] * f[1] * f[2] - r[0] * r[1] * r[2]
    return abs(ratio) < 1e-9 and abs(J) < 1e-9 * f[0] * f[1] * f[2]


def audit_zero_drive(A, r):
    A.check("zero-drive report", r["least_work_rate_RT"] > 0 and r["largest_static_rate"] < 1e-12 and r["pumped_cases"] > 100, r)
    rng = random.Random(5)
    for _ in range(60):
        alpha, delta, k = rng.uniform(-1, 2), rng.gauss(0, 1), [math.exp(rng.gauss(0, 1)) for _ in range(3)]
        g = [ring_energies(alpha, delta, rng.gauss(0, 2), 0.0) for _ in (0, 1)]
        pairs = [[(q * math.exp(-v / 2), q * math.exp(v / 2)) for q, v in zip(k, row)] for row in g]
        A.check("static cycle at zero drive", zero_drive_forgery(pairs[0]), pairs[0])
        _, X = orbit(3, ((0, 1), (1, 2), (2, 0)), pairs, [rng.uniform(0.1, 3), rng.uniform(0.1, 3)], 18)
        work = -sum(X[i][j] * g[i][j] for i in (0, 1) for j in range(3))
        A.check("pulsing at zero drive costs work", work > 0, work)


# --------------------------------------------------------------- whole file
def audit_results(r):
    A = Audit()
    base = r["constants"]
    targets = sorted({f["eta_target"] for f in r["frontier"]})
    grid = grid_ceiling(base, targets, 201, 241)
    ceilings = {}
    for f in r["frontier"]:
        t, name = f["eta_target"], "frontier %.2f %s" % (f["eta_target"], f["account"])
        own = recompute(base, f["static_x"], K=1)
        A.check(name + " static design", close(own["TOF"], f["static"]["TOF"]) and close(own["eta"], f["static"]["eta"])
                and own["eta"] >= t - 1e-6, own)
        A.check(name + " static ceiling holds on own grid", 0.5 * own["TOF"] < grid[t] <= own["TOF"] * (1 + 1e-4),
                (grid[t], own["TOF"]))
        ceilings[t] = own["TOF"]
        one_way = f["account"] == "one_way"
        pulse = recompute(base, f["x"], one_way=one_way)
        for key in ("TOF", "FE", "eta", "cap", "power"):
            A.check("%s pulsed %s" % (name, key), close(pulse[key], f["score"][key]), (pulse[key], f["score"][key]))
        A.check(name + " gain", close(f["gain"], pulse["TOF"] / own["TOF"]) and pulse["eta"] >= t - 1e-6, f["gain"])
        # exact capacitive account: 1/eta_net = 1/eta_faradaic + loss / useful
        useful = base["n_e"] * (base["anode"] - base["E0"]) * pulse["TOF"]
        A.check(name + " capacitive identity",
                close(1 / pulse["eta"], (pulse["power"] - pulse["cap"]) / useful + pulse["cap"] / useful, 1e-12), "")
        ref = recompute(base, f["same_rate_static_x"], K=1)
        A.check(name + " same rate", ref["TOF"] >= pulse["TOF"] * (1-1e-7)
                and close(ref["eta"], f["static_eta_at_same_TOF"]), ref)
        worn = recompute({**base, "C_dl": f["C_dl_breakeven"]}, f["x"], one_way=one_way)
        A.check(name + " break-even capacitance", close(worn["eta"], f["static_eta_at_same_TOF"], 1e-4),
                (worn["eta"], f["static_eta_at_same_TOF"]))
    # random points near each static optimum
    rng = random.Random(17)
    for f in r["frontier"][::2]:
        best = 0.0
        for _ in range(4000):
            G, U = f["static_x"][0] + rng.gauss(0, 0.02), f["static_x"][1] + rng.gauss(0, 0.005)
            s = static_state(base, step_energies(base, G), U)
            if static_eta(base, s, U) >= f["eta_target"]:
                best = max(best, s["N"])
        top = f["static"]["TOF"]
        A.check("no better static point nearby", 0.95 * top < best <= top * (1 + 1e-6), (best, top))
    for v in r["waves"]:
        own = recompute(base, v["x"], v["kind"], v["K"], v["stairs"], v["account"] == "one_way")
        for key in ("TOF", "FE", "eta", "cap"):
            A.check("wave %s %s %s" % (v["wave"], v["account"], key), close(own[key], v["score"][key], 1e-6, 1e-12),
                    (own[key], v["score"][key]))
    for v in r["variants"]:
        p, name = {**base, **v["changes"]}, "variant " + v["name"]
        if p["k_tafel"] or p["w_HH"]:
            audit_orbit(A, name, p, v, 1)
            continue
        own, still = recompute(p, v["x"], one_way=True), recompute(p, v["static_x"], K=1)
        A.check(name + " pulsed", close(own["TOF"], v["score"]["TOF"]) and close(own["eta"], v["score"]["eta"]), own)
        A.check(name + " static", close(still["TOF"], v["static"]["TOF"]) and still["eta"] >= 0.5 - 1e-6, still)
        if v["changes"] and "C_dl" not in v["changes"]:
            top = grid_ceiling(p, [0.5], 91, 121)[0.5]
            A.check(name + " static ceiling", top <= still["TOF"] * (1 + 1e-4), (top, still["TOF"]))
        A.check(name + " gain", close(v["gain"], own["TOF"] / still["TOF"]), v["gain"])
    for v in r["pairs"]:
        p, name = {**base, "shift": v["shift_eV"]}, "pair %s %.1f" % (v["mode"], v["shift_eV"])
        A.check(name + " hop loop closes", abs(loop_defect(v["step_energy"])) < 1e-9, loop_defect(v["step_energy"]))
        if v["mode"] == "static":
            net = nitrogen_network(p, v["x"], 2)
            y, flux = net.steady([v["x"][2] / 4] * 4 + [(1 - v["x"][2]) / 4] * 4, v["x"][3])
            A.check(name + " steady state", max(abs(a - b) for a, b in zip(y, v["orbit"]["start"][0])) < 1e-5, y)
            A.check(name + " turnover", close(flux[2] + flux[7], v["score"]["TOF"], 1e-4), (flux[2] + flux[7]))
        else:
            audit_orbit(A, name, p, v, 2)
    for c in r["cycles"]:
        a, d, J0, name = c["alpha"], c["delta_RT"], c["rate"], "cycle (%g, %g, %g)" % (c["alpha"], c["delta_RT"], c["rate"])
        G, U = c["static_x"]
        A.check(name + " static", close(-2 * U, c["static"]) and ring_static(a, d, G, U) >= J0 * (1 - 1e-9), "")
        A.check(name + " floor", close(floor_value(J0, 3), c["floor"], 1e-9), "")
        weaker = [ring_static(a, d, G + i * 0.02, -0.4995 * c["static"]) for i in range(-200, 201)]
        weaker += [ring_static(a, d, -80 + 0.5 * i, -0.005 * j * c["static"]) for i in range(321) for j in range(1, 100, 3)]
        A.check(name + " no static design with less drive", max(weaker) < J0, max(weaker))
        for knob in ("binding", "potential"):
            J, heat = ring_orbit(a, d, c[knob]["x"], knob == "binding")
            A.check("%s %s" % (name, knob), J >= J0 * (1 - 1e-7) and close(heat, c[knob]["dissipation"]), (J, heat))
            audit_floor(A, "%s %s above floor" % (name, knob), heat, J)
        J, heat, defect = ring_pair(a, d, 0.0, c["pair"]["x"])
        A.check(name + " pair", J >= J0 * (1 - 1e-5) and close(heat, c["pair"]["dissipation"], 1e-4)
                and defect < 1e-9, (J, heat, defect))
        if c["pair"]["recovered"] > 0:
            A.check(name + " pair gain is real", J >= J0 * (1 - 1e-5) and heat < c["static"] - 0.02 and defect < 1e-9
                    and close(heat, c["pair"]["dissipation"], 1e-4), (J, heat, defect))
    for c in r["split_lines"]:
        name = "split lines (%g, %g, %g)" % (c["alpha"], c["delta_RT"], c["shift_RT"])
        J, heat, defect = ring_pair(c["alpha"], c["delta_RT"], c["shift_RT"], c["x"])
        A.check(name, J >= c["rate"] * (1 - 1e-4) and close(heat, c["pair"], 1e-3) and defect < 1e-9, (J, heat, c["pair"]))
        audit_floor(A, name + " above floor", heat, J)
    A.check("floor report", r["floor"]["smallest_ratio"] >= 1 and r["floor"]["equality_rate_error"] < 1e-9, r["floor"])
    q, x = r["frequency_response"], r["headline"]["x"]
    for c in q["curve"]:
        own = recompute(base, x[:5] + [-math.log(c["f"])], one_way=True)
        A.check("frequency response at %g Hz" % c["f"], close(own["TOF"], c["TOF"]) and close(own["FE"], c["FE"])
                and close(own["eta"], c["eta"]), own)
    A.check("peak above both limits", q["peak"] > 5 * max(q["slow_limit"], q["fast_limit"]), q["peak"])
    A.check("slow limit", q["curve"][0]["TOF"] > q["slow_limit"] and
            close(recompute(base, x[:5] + [18.0], one_way=True)["TOF"], q["slow_limit"], 1e-3), q["slow_limit"])
    A.check("fast limit", close(q["curve"][-1]["TOF"], q["fast_limit"], 1e-3), q["fast_limit"])
    audit_resonance(A, r["resonance"])
    audit_zero_drive(A, r["zero_drive"])
    return A, ceilings


# ------------------------------------------------------------ forgeries
def forgeries(cert):
    """(name, check that must object, forged certificate)"""
    p, rt = cert["params"], cert["params"]["RT"]

    def make(name, law, edit):
        c = copy.deepcopy(cert)
        edit(c)
        return name, law, c

    def one_rate(c):
        c["phases"][0]["kf"][0] *= 1.5

    def free_energy_source(c):  # a consistent-looking catalyst whose cycle gains 0.2 eV from nowhere
        c["step_energy"][1] -= 0.2
        for ph in c["phases"]:
            ph["kf"][1] *= math.exp(0.5 * 0.2 / rt)
            ph["kb"][1] *= math.exp(-0.5 * 0.2 / rt)

    def lost_sites(c):
        for ph in c["phases"]:
            ph["start"] = [1.02 * v for v in ph["start"]]

    def transient(c):  # the first period from a clean surface, sold as steady operation
        y = [Decimal(1), Decimal(0), Decimal(0), Decimal(0)]
        T = sum(ph["dt"] for ph in c["phases"])
        for ph in c["phases"]:
            pairs = [(dec(f), dec(b)) for f, b in zip(ph["kf"], ph["kb"])]
            E, S = propagate(generator(4, N2_STEPS, pairs), dec(ph["dt"]), 30)
            ph["start"], m = [float(v) for v in y], mat_vec(S, y)
            ph["flux"] = [float(f * m[a] - b * m[d]) / T for (a, d), (f, b) in zip(N2_STEPS, pairs)]
            y = mat_vec(E, y)

    def no_capacitor(c):
        q = c["claims"]
        q["power"] -= q["cap"]
        q["eta"] *= (q["power"] + q["cap"]) / q["power"]
        q["cap"] = 0.0

    def credit(c):  # books the returned charge as recovered energy
        q = c["claims"]
        back = sum(min(sum(z * f for z, f in zip(p["z"], ph["flux"])), 0.0) * (p["anode"] - ph["U"]) for ph in c["phases"])
        q["eta"] *= q["power"] / (q["power"] + back)
        q["power"] += back

    def faster(c):
        c["claims"]["TOF"] *= 1.1

    def leak(c):
        c["phases"][0]["flux"][0] *= 1.05

    def low_bar(c):
        c["static_TOF"] /= 2
        c["gain"] *= 2

    def boast(c):
        c["gain"] *= 1.05

    def selective(c):
        c["claims"]["FE"] = 0.95

    def cold(c):
        c["claims"]["dissipation"] *= -1

    def off_line(c):  # weaker hydrogen binding slipped in, thermodynamically consistent
        c["step_energy"][3] += 0.1
        c["step_energy"][4] -= 0.1
        for ph in c["phases"]:
            for j, s in ((3, 1), (4, -1)):
                ph["kf"][j] *= math.exp(-s * 0.05 / rt)
                ph["kb"][j] *= math.exp(s * 0.05 / rt)

    def better_enzyme(c):
        for ph in c["phases"]:
            ph["kf"][2] *= 10
            ph["kb"][2] *= 10

    def backwards(c):  # energies reversed while the rates are kept
        c["step_energy"] = [-v for v in c["step_energy"]]

    return [
        make("one rate constant raised by half", "detailed_balance", one_rate),
        make("cycle that gains free energy per turn", "cycle_closure", free_energy_source),
        make("two percent extra sites", "site_conservation", lost_sites),
        make("first transient sold as steady operation", "limit_cycle", transient),
        make("capacitor charge left out", "capacitor", no_capacitor),
        make("returned charge credited in the one-way account", "energy_efficiency", credit),
        make("turnover inflated by a tenth", "turnover", faster),
        make("nitrogen lost inside the cycle", "mass_balance", leak),
        make("static ceiling halved", "static_ceiling", low_bar),
        make("gain rounded up", "gain", boast),
        make("hydrogen left out of the Faradaic efficiency", "faradaic_efficiency", selective),
        make("negative heat", "dissipation", cold),
        make("hydrogen moved off the scaling line", "scaling_line", off_line),
        make("faster step slipped in", "rate_prefactor", better_enzyme),
        make("energies reversed, rates kept", "second_law_phase", backwards),
    ]


def reject_forgeries(A, r, ceiling):
    caught = 0
    for name, law, forged in forgeries(r["certificate"]):
        hit = {n for n, _ in audit_certificate(forged, ceiling).failures}
        A.check("forgery rejected: " + name, law in hit, "caught by %s" % sorted(hit))
        caught += law in hit
    # forgeries that live outside the certificate
    ratchet = [(math.exp(0.5), 1.0), (2.0, 1.0), (3.0, 4.0)]
    extra = [("static catalyst turning over at zero drive", not zero_drive_forgery(ratchet))]
    probe = Audit()
    c = r["cycles"][0]
    audit_floor(probe, "below floor", 0.99 * c["floor"], c["rate"])
    extra.append(("dissipation below the floor", bool(probe.failures)))
    bad = list(r["pairs"][1]["step_energy"])
    bad[10] -= 0.05
    extra.append(("spillover loop that gains energy", abs(loop_defect(bad)) > 1e-9))
    for name, ok in extra:
        A.check("forgery rejected: " + name, ok)
        caught += ok
    return caught, len(extra) + 15


def main(path):
    with open(path, encoding="utf-8") as fh:
        r = json.load(fh)
    A, ceilings = audit_results(r)
    ceiling = ceilings[r["headline"]["eta_target"]]
    C = audit_certificate(r["certificate"], ceiling)
    A.count += C.count
    A.failures += C.failures
    caught, total = reject_forgeries(A, r, ceiling)
    for name, detail in A.failures[:20]:
        print("FAIL %s: %s" % (name, detail[:200]))
    print("%d checks, %d failures, %d of %d forgeries rejected" % (A.count, len(A.failures), caught, total))
    return 1 if A.failures or caught != total else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: independent_verifier.py results.json", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
