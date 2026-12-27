#!/usr/bin/env python3
"""Exact finite models for the axiom-deletion study.

Integers and fractions only. Every checker raises Rejected(code, detail) when a claim fails.
A negative control hands a tampered model, or a false claim, to the same checker that accepted
the honest one, and must be rejected with the code named in advance.

Usage: python3 -I -B verify_axiom_deletion.py [--out receipt.json]
"""
import json
import os
import sys
from fractions import Fraction as Q
from itertools import product
from math import isqrt


class Rejected(RuntimeError):
    def __init__(self, code, detail=""):
        super().__init__(f"{code}: {detail}")
        self.code = code


def need(ok, code, detail=""):
    if not ok:
        raise Rejected(code, detail)


# ---------------------------------------------------------------- exact linear algebra

def exact(x):
    """Integer over integer division would leave the rationals without warning; stop it here."""
    if type(x) not in (int, Q):
        raise RuntimeError(f"inexact value {x!r}")
    return x


def dot(x, y):
    return exact(sum((a * b for a, b in zip(x, y)), Q(0)))


def app(m, x):
    return [dot(r, x) for r in m]


def mul(a, b):
    return [[dot(r, c) for c in zip(*b)] for r in a]


def lin(a, x, b, y):
    return [a * p + b * q for p, q in zip(x, y)]


def scale(a, m):
    return [[a * v for v in r] for r in m]


def madd(a, b):
    return [lin(1, r, 1, s) for r, s in zip(a, b)]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def trace(m):
    return sum((m[i][i] for i in range(len(m))), Q(0))


def zero(x):
    return all(v == 0 for v in x)


def is_sym(m):
    return all(m[i][j] == m[j][i] for i in range(len(m)) for j in range(len(m)))


def is_skew(m):
    return all(m[i][j] == -m[j][i] for i in range(len(m)) for j in range(len(m)))


def is_psd(m):
    """Exact symmetric elimination: positive semidefinite iff no bad pivot ever appears."""
    if not is_sym(m):
        return False
    a = [[Q(v) for v in r] for r in m]
    n = len(a)
    for k in range(n):
        if a[k][k] < 0:
            return False
        if a[k][k] == 0:
            if any(a[k][j] != 0 for j in range(k, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            for j in range(k, n):
                a[i][j] -= f * a[k][j]
    return True


def det(m):
    a = [[Q(v) for v in r] for r in m]
    n, d = len(a), Q(1)
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        if p is None:
            return Q(0)
        if p != k:
            a[k], a[p] = a[p], a[k]
            d = -d
        d *= a[k][k]
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            for j in range(k, n):
                a[i][j] -= f * a[k][j]
    return d


def inverse(m):
    n = len(m)
    a = [[Q(v) for v in r] + e for r, e in zip(m, eye(n))]
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        need(p is not None, "singular_matrix")
        a[k], a[p] = a[p], a[k]
        a[k] = [v / a[k][k] for v in a[k]]
        for i in range(n):
            if i != k and a[i][k] != 0:
                a[i] = lin(1, a[i], -a[i][k], a[k])
    return [r[n:] for r in a]


def midpoint_map(a, eta):
    """One midpoint step of x' = A x: (1 - eta A/2)^-1 (1 + eta A/2)."""
    n = len(a)
    h = Q(eta) / 2
    return mul(inverse(madd(eye(n), scale(-h, a))), madd(eye(n), scale(h, a)))


def rat_sqrt(x):
    x = Q(x)
    need(x >= 0, "negative_square")
    r = Q(isqrt(x.numerator), isqrt(x.denominator))
    need(r * r == x, "not_a_rational_square", x)
    return r


def outer(x, y, c=Q(1)):
    return [[c * a * b for b in y] for a in x]


def cross(x, b):
    return [x[1] * b[2] - x[2] * b[1], x[2] * b[0] - x[0] * b[2], x[0] * b[1] - x[1] * b[0]]


def frac(x):
    return str(Q(exact(x)))


def dec(x, places=9):
    """Truncated decimal text of a nonnegative fraction, by integer division."""
    x = Q(exact(x))
    need(x >= 0, "negative_decimal")
    w = x.numerator * 10 ** places // x.denominator
    return f"{w // 10 ** places}.{w % 10 ** places:0{places}d}"


# ---------------------------------------------------------------- deletion 1: force

def tangent_basis(nu):
    """Integer vectors spanning the plane orthogonal to nu in three dimensions."""
    a, b, c = nu
    return [[b, -a, 0], [c, 0, -a], [0, c, -b]]


def check_slice_pull_free(g, nu):
    for t in tangent_basis(nu):
        need(dot(g, t) == 0, "tangential_pull", f"g={g} nu={nu} t={t}")


def slice_model():
    box = [v for v in product(range(-1, 2), repeat=3) if any(v)]
    free = pulled = 0
    for g in product(range(-2, 3), repeat=3):
        for nu in box:
            parallel = zero(cross(g, nu))
            try:
                check_slice_pull_free(g, nu)
                ok = True
            except Rejected:
                ok = False
            need(ok == parallel, "slice_criterion", f"{g} {nu}")
            if ok:
                need(dot(g, nu) ** 2 == dot(g, g) * dot(nu, nu), "pull_not_normal")
            free, pulled = free + ok, pulled + (not ok)
    # flat sheet at height 3 over a central field g = -x: pull at offset rho is -rho
    offsets = {}
    for rho in (Q(0), Q(1, 100), Q(1), Q(5, 2)):
        g = [-rho, Q(0), Q(-3)]
        offsets[frac(rho)] = frac(dot(g, [1, 0, 0]))
        need((dot(g, [1, 0, 0]) == 0) == (rho == 0), "flat_sheet")
    return {"pairs_pull_free": free, "pairs_pulled": pulled,
            "flat_sheet_tangential_pull_by_offset": offsets}


def check_gradient_law(a, m, h):
    """Accept A only as -M H with M symmetric positive semidefinite and H symmetric."""
    need(is_sym(h), "hessian_not_symmetric")
    need(is_psd(m), "mobility_not_psd")
    need(scale(-1, mul(m, h)) == a, "law_mismatch")
    check_no_rotation(a)


def cubic_disc(a):
    """Discriminant of det(x - A) for a 3 by 3 matrix. Negative iff a complex pair exists."""
    b = -trace(a)
    c = sum((a[i][i] * a[j][j] - a[i][j] * a[j][i] for i, j in ((0, 1), (0, 2), (1, 2))), Q(0))
    d = -det(a)
    return 18 * b * c * d - 4 * b ** 3 * d + b * b * c * c - 4 * c ** 3 - 27 * d * d


def check_no_rotation(a):
    disc = trace(a) ** 2 - 4 * det(a) if len(a) == 2 else cubic_disc(a)
    need(disc >= 0, "rotating_plane", disc)
    return disc


def magnetic(b):
    return [[Q(0), Q(b[2]), Q(-b[1])], [Q(-b[2]), Q(0), Q(b[0])], [Q(b[1]), Q(-b[0]), Q(0)]]


def no_go_model():
    r2 = range(-2, 3)
    pairs2 = 0
    psd2 = [[[a, b], [b, c]] for a, b, c in product(range(0, 3), r2, range(0, 3))
            if is_psd([[a, b], [b, c]])]
    for m in psd2:
        for p, q, r in product(r2, repeat=3):
            check_no_rotation(scale(-1, mul(m, [[p, q], [q, r]])))
            pairs2 += 1
    pairs3 = 0
    vecs = [(1, 0, 0), (1, -1, 0), (1, 1, 1), (0, 2, -1)]
    hess = [[[a, b, c], [b, d, 1], [c, 1, e]]
            for a, b, c, d, e in product((-1, 1), (0, 2), (-1, 0), (-2, 1), (-1, 3))]
    for u, v in product(vecs, repeat=2):
        m = madd(outer(u, u), outer(v, v, Q(1, 2)))
        need(is_psd(m), "mobility_not_psd")
        for h in hess:
            check_no_rotation(scale(-1, mul(m, h)))
            pairs3 += 1
    b = [Q(1), Q(2), Q(-2)]
    a = magnetic(b)
    v = [Q(3), Q(-1), Q(5)]
    need(app(a, v) == cross(v, b), "magnetic_matrix")
    need(dot(cross(v, b), v) == 0, "magnetic_work")
    need(is_skew(a), "magnetic_not_skew")
    disc = cubic_disc(a)
    need(disc == -4 * dot(b, b) ** 3 and disc < 0, "magnetic_discriminant")
    # static field: gradient in ker M costs no power; otherwise power is strictly lost
    m = [[1, 1], [1, 1]]
    static, moving = [Q(1), Q(-1)], [Q(1), Q(0)]
    need(zero(app(m, static)) and dot(static, app(m, static)) == 0, "static_power")
    need(dot(moving, app(m, moving)) > 0, "moving_power")
    return {"pairs_2d_without_rotation": pairs2, "pairs_3d_without_rotation": pairs3,
            "magnetic_b": [frac(x) for x in b], "magnetic_discriminant": frac(disc)}


def check_curl_free(m, h):
    a = mul(m, h)
    need(is_sym(a), "antisymmetric_part", a)


def check_contracts_volume(m, h):
    need(trace(mul(m, h)) > 0, "volume_preserved", "trace M H = 0 but M H != 0")


def folklore_model():
    check_curl_free([[1, 0], [0, 1]], [[0, 1], [1, 0]])
    check_contracts_volume([[1, 0], [0, 1]], [[2, 1], [1, 2]])
    saddle = scale(-1, mul(eye(2), [[1, 0], [0, -1]]))
    need(trace(saddle) == 0 and not zero(app(saddle, [1, 1])), "saddle")
    m, h = [[1, 0], [0, 2]], [[0, 1], [1, 0]]
    a = mul(m, h)
    indef = mul([[1, 0], [0, -1]], h)
    need(mul(indef, indef) == scale(-1, eye(2)), "quarter_turn")
    flat = 0
    for p, q, r, s, t in product(range(-2, 3), repeat=5):
        h3 = [[p, r, s], [r, q, t], [s, t, -p - q]]
        if is_psd(h3):
            need(all(zero(row) for row in h3), "earnshaw")
            flat += 1
    need(flat == 1, "earnshaw_count")
    return {"saddle_gradient_flow_divergence": frac(trace(saddle)),
            "anisotropic_curl": frac(a[1][0] - a[0][1]),
            "source_free_hessians_tested": 5 ** 5, "confining_ones": "only H = 0"}


def check_split(a, j, m):
    """The reversible and dissipative parts of an operator."""
    need(is_skew(j), "reversible_part_not_skew")
    need(is_sym(m), "dissipative_part_not_symmetric")
    need(madd(j, m) == a, "split_mismatch")


def split_model():
    a = [[Q(1), Q(5)], [Q(-3), Q(2)]]
    at = [list(r) for r in zip(*a)]
    j, m = scale(Q(1, 2), madd(a, scale(-1, at))), scale(Q(1, 2), madd(a, at))
    check_split(a, j, m)
    hits = 0
    for p, q, r, s in product(range(-5, 6), repeat=4):
        jj, mm = [[0, p], [-p, 0]], [[q, r], [r, s]]
        hits += madd(jj, mm) == a
    need(hits == 1, "split_not_unique", hits)
    return {"candidates": 11 ** 4, "valid_splits": hits, "J": [[frac(v) for v in r] for r in j],
            "M": [[frac(v) for v in r] for r in m]}


# ---------------------------------------------------------------- the two-operator structure

OSC_J = [[Q(0), Q(1), Q(0)], [Q(-1), Q(0), Q(0)], [Q(0), Q(0), Q(0)]]


def osc_m(g, p):
    return [[Q(0), Q(0), Q(0)], [Q(0), g, -g * p], [Q(0), -g * p, g * p * p]]


def check_two_laws(j, m, e, s):
    """Structure first, then the two laws. The laws are read off the velocity itself."""
    f = lin(1, app(j, e), 1, app(m, s))
    need(dot(f, e) == 0, "first_law", dot(f, e))
    need(dot(f, s) >= 0, "second_law", dot(f, s))
    need(is_skew(j), "reversible_part_not_skew")
    need(is_psd(m), "mobility_not_psd")
    need(zero(app(j, s)), "degeneracy_J")
    need(zero(app(m, e)), "degeneracy_M")
    return f


def two_law_model():
    states = 0
    for g, q, p in product((Q(0), Q(1, 3), Q(2)), range(-3, 4), range(-3, 4)):
        q, p = Q(q, 2), Q(p, 3)
        f = check_two_laws(OSC_J, osc_m(g, p), [q, p, Q(1)], [Q(0), Q(0), Q(1)])
        need(f == [p, -q - g * p, g * p * p], "damped_oscillator_velocity")
        states += 1
    # arrow: production flips sign under reversal of the velocity, so F and -F cannot both hold
    f = check_two_laws(OSC_J, osc_m(Q(1), Q(2)), [Q(1), Q(2), Q(1)], [Q(0), Q(0), Q(1)])
    prod = dot(f, [0, 0, 1])
    need(prod > 0 and dot([-v for v in f], [0, 0, 1]) < 0, "arrow")
    # friction-only mobility must exceed (q + g p)^2 / (g p^2): grows without bound as p -> 0
    blow = {frac(Q(1, k)): frac((1 + Q(1, k)) ** 2 * k * k) for k in (1, 10, 100, 1000)}
    return {"states": states, "production_forward": frac(prod),
            "friction_only_mobility_lower_bound_by_p": blow}


def represent(f, e, s):
    """Operators (J, M) realising velocity f at gradients e, s, by explicit formula."""
    n = len(f)
    z = [[Q(0)] * n for _ in range(n)]
    need(dot(f, e) == 0, "energy_not_conserved")
    if zero(f):
        return z, z
    w = dot(f, s)
    need(w >= 0, "entropy_decreases")
    if w > 0:
        return z, outer(f, f, 1 / w)
    ss = dot(s, s)
    y = e if ss == 0 else lin(1, e, -dot(e, s) / ss, s)
    need(not zero(y), "energy_gradient_along_entropy_gradient")
    c = 1 / dot(y, e)
    return madd(outer(f, y, c), outer(y, f, -c)), z


def reach_model():
    e, s = [Q(1), Q(2), Q(1)], [Q(0), Q(0), Q(1)]
    count = {"friction": 0, "reversible": 0, "rest": 0}
    refused = {"energy_not_conserved": 0, "entropy_decreases": 0}
    for f in product(range(-2, 3), repeat=3):
        f = [Q(v) for v in f]
        try:
            j, m = represent(f, e, s)
        except Rejected as r:
            refused[r.code] += 1
            continue
        need(check_two_laws(j, m, e, s) == f, "representation")
        kind = "rest" if zero(f) else "friction" if dot(f, s) > 0 else "reversible"
        count[kind] += 1
    need(sum(count.values()) + sum(refused.values()) == 125, "reach_count")
    return {"grid": 125, "represented": count, "refused": refused}


# ---------------------------------------------------------------- time stepping

def quad(h, x):
    return dot(x, app(h, x)) / 2


def check_reversible_step(step_fwd, step_bwd, h):
    n = len(h)
    need(mul(mul([list(r) for r in zip(*step_fwd)], h), step_fwd) == [[Q(v) for v in r] for r in h],
         "energy_not_preserved")
    need(mul(step_bwd, step_fwd) == eye(n), "not_time_reversible")
    need(det(step_fwd) == 1, "volume_not_preserved", det(step_fwd))


def euler_map(a, eta):
    return madd(eye(len(a)), scale(eta, a))


def reversible_model():
    a = [[0, 1], [-1, 0]]
    eta = Q(1, 2)
    s = midpoint_map(a, eta)
    check_reversible_step(s, midpoint_map(a, -eta), eye(2))
    damp = midpoint_map([[0, 1], [-1, Q(-1, 2)]], eta)
    need(0 < det(damp) < 1, "damped_volume")
    return {"midpoint_step": [[frac(v) for v in r] for r in s], "determinant": frac(det(s)),
            "damped_determinant": frac(det(damp))}


def check_energy_ledger(g, eta, steps, bath_share=Q(1)):
    a = midpoint_map([[0, 1], [-1, -g]], eta)
    x, bath, total0 = [Q(1), Q(0)], Q(0), Q(1, 2)
    for _ in range(steps):
        y = app(a, x)
        pm = (x[1] + y[1]) / 2
        gain = bath_share * g * eta * pm * pm
        need(gain >= 0, "entropy_decreases")
        bath += gain
        x = y
        need(dot(x, x) / 2 + bath == total0, "energy_ledger", dot(x, x) / 2 + bath)
    return dot(x, x) / 2, bath


def ledger_model():
    wave, bath = check_energy_ledger(Q(1, 5), Q(1, 2), 12)
    need(wave < Q(1, 2) and wave + bath == Q(1, 2), "ledger")
    return {"steps": 12, "wave_energy": dec(wave), "bath_energy": dec(bath), "sum": frac(wave + bath)}


# ---------------------------------------------------------------- entropy production on a finite chain

def check_stochastic(p, pi):
    n = len(p)
    need(all(v >= 0 for r in p for v in r) and all(sum(r) == 1 for r in p), "not_stochastic")
    need([dot(pi, c) for c in zip(*p)] == [Q(v) for v in pi] and sum(pi) == 1 and len(pi) == n,
         "not_stationary")


def check_chain_reversible(p, pi):
    """Zero steady entropy production, exactly: every steady current vanishes."""
    check_stochastic(p, pi)
    n = len(p)
    for i, j in product(range(n), repeat=2):
        need(pi[i] * p[i][j] == pi[j] * p[j][i], "steady_current",
             pi[i] * p[i][j] - pi[j] * p[j][i])


def distance_series(p, pi, x, steps):
    """The Lyapunov function sum x_i^2 / pi_i - 1 along the chain."""
    out = []
    for _ in range(steps + 1):
        out.append(sum((a * a / b for a, b in zip(x, pi)), Q(0)) - 1)
        x = [dot(x, c) for c in zip(*p)]
    return out


def check_arrow(series):
    need(all(b < a for a, b in zip(series, series[1:])), "no_arrow", [frac(v) for v in series])


def ring(f, b):
    r = 1 - f - b
    return [[r, f, b], [b, r, f], [f, b, r]]


def chain_model():
    third = [Q(1, 3)] * 3
    even, driven = ring(Q(1, 4), Q(1, 4)), ring(Q(1, 2), Q(1, 4))
    check_chain_reversible(even, third)
    check_stochastic(driven, third)
    x = [Q(1), Q(0), Q(0)]
    s1, s2 = distance_series(even, third, x, 5), distance_series(driven, third, x, 5)
    check_arrow(s1)
    check_arrow(s2)
    turn = [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)], [Q(1), Q(0), Q(0)]]
    s3 = distance_series(turn, third, x, 5)
    need(len(set(s3)) == 1, "permutation_changed_distance")
    return {"detailed_balance_ring": [frac(v) for v in s1], "driven_ring": [frac(v) for v in s2],
            "driven_ring_steady_current": frac((Q(1, 2) - Q(1, 4)) / 3),
            "permutation": [frac(v) for v in s3]}


# ---------------------------------------------------------------- conservation from symmetry

def two_body(k, pin):
    """Hessian of (p1^2 + p2^2)/2 + k (q1 - q2)^2/2 + pin q1^2/2 in order q1 q2 p1 p2."""
    return [[k + pin, -k, 0, 0], [-k, k, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]


CANON = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]


def check_momentum_conserved(k, pin, steps=8):
    h = two_body(Q(k), Q(pin))
    a = midpoint_map(mul(CANON, h), Q(1, 3))
    x = [Q(1), Q(-2), Q(1, 2), Q(3)]
    e0, p0 = quad(h, x), x[2] + x[3]
    for _ in range(steps):
        x = app(a, x)
        need(quad(h, x) == e0, "energy_drift")
        need(x[2] + x[3] == p0, "momentum_drift", frac(x[2] + x[3] - p0))
    return e0, p0


def symmetry_model():
    e0, p0 = check_momentum_conserved(3, 0)
    h = two_body(Q(3), Q(1))
    a = midpoint_map(mul(CANON, h), Q(1, 3))
    x = [Q(1), Q(-2), Q(1, 2), Q(3)]
    e1 = quad(h, x)
    y = app(a, x)
    need(quad(h, y) == e1, "energy_drift")
    need(y[2] + y[3] != p0, "momentum_should_drift")
    return {"free_pair": {"energy": frac(e0), "momentum": frac(p0)},
            "pinned_pair": {"energy_kept": frac(e1), "momentum_after_one_step": frac(y[2] + y[3])}}


# ---------------------------------------------------------------- locality

def check_causal_cone(update, width, speed, steps):
    """Kick one site. After t steps nothing may be nonzero beyond speed * t."""
    n = 2 * width + 1
    prev, cur = [Q(0)] * n, [Q(int(i == width)) for i in range(n)]
    support = []
    for t in range(1, steps + 1):
        prev, cur = cur, update(prev, cur)
        reach = max((abs(i - width) for i in range(n) if cur[i] != 0), default=0)
        need(reach <= speed * t, "outside_cone", f"t={t} reach={reach}")
        support.append(reach)
    return support


def wave_local(prev, cur):
    n = len(cur)
    return [cur[(i + 1) % n] + cur[i - 1] - prev[i] for i in range(n)]


def wave_second_neighbour(prev, cur):
    n = len(cur)
    return [cur[(i + 1) % n] / 2 + cur[i - 1] / 2 + cur[(i + 2) % n] / 2 + cur[i - 2] / 2 - prev[i]
            for i in range(n)]


def heat_implicit_factory(n, c):
    a = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 1 + 2 * c
        a[i][(i + 1) % n] = a[i][i - 1] = -c
    inv = inverse(a)
    return inv, lambda prev, cur: app(inv, cur)


def locality_model():
    s = check_causal_cone(wave_local, 12, 1, 10)
    need(s == list(range(1, 11)), "cone_edge", s)
    s2 = check_causal_cone(wave_second_neighbour, 12, 2, 5)
    inv, step = heat_implicit_factory(17, Q(1, 4))
    need(all(v > 0 for r in inv for v in r), "implicit_heat_support")
    u = step(None, [Q(int(i == 8)) for i in range(17)])
    need(sum(u) == 1, "heat_lost")
    return {"local_wave_reach": s, "second_neighbour_reach": s2,
            "implicit_heat_one_step_value_at_distance_8": frac(u[0]),
            "implicit_heat_total": frac(sum(u))}


# ---------------------------------------------------------------- deletion 2: clocks

def check_degenerate_clock(g, x):
    """Stopped clock through the kernel of the form."""
    need(dot(x, app(g, x)) == 0, "clock_runs", dot(x, app(g, x)))
    need(zero(app(g, x)), "not_in_kernel", app(g, x))


def infall_rate_sq(beta, dt, dr):
    return dt * dt - (dr + beta * dt) ** 2


def clock_model():
    lapse = {}
    for u in (Q(0), Q(1, 2), Q(9, 10), Q(99, 100), Q(1)):
        al = (1 - u) / (1 + u)
        if u > 0:
            rs = Q(1)
            r = rs * (1 + u) ** 2 / (4 * u)
            need(al * al * r == r - rs, "lapse_chart")
            need((al == 0) == (r == rs), "lapse_zero")
        lapse[frac(u)] = frac(al)
    check_degenerate_clock([[Q(0)]], [Q(1)])                       # hovering clock at r = rs
    check_degenerate_clock(osc_m(Q(1), Q(0)), [Q(0), Q(0), Q(1)])  # entropy clock at p = 0
    full = [[Q(0), Q(1)], [Q(1), Q(0)]]                            # radial-time block at r = rs
    need(dot([1, 0], app(full, [1, 0])) == 0 and det(full) == -1, "horizon_block")
    need(infall_rate_sq(Q(1), Q(1), Q(0)) == 0 and infall_rate_sq(Q(1), Q(1), Q(-1)) == 1,
         "two_clocks")
    t1, a1 = Q(300), Q(1, 2)
    local = {frac(a): frac(t1 * a1 / a) for a in (Q(1), Q(1, 2), Q(1, 100), Q(1, 10000))}
    return {"lapse_by_u": lapse, "horizon_block_determinant": frac(det(full)),
            "local_equilibrium_temperature_by_lapse": local}


def check_stopped_system(g, q, p):
    f = check_two_laws(OSC_J, osc_m(g, p), [q, p, Q(1)], [Q(0), Q(0), Q(1)])
    need(f[2] == 0, "clock_runs")
    need(zero(f), "still_moving", [frac(v) for v in f])


JACOBI_PATH = [([Q(3), Q(4)], Q(2)), ([Q(5), Q(12)], Q(9, 2)), ([Q(-8), Q(15)], Q(1, 2)),
               ([Q(-7), Q(-24)], Q(8))]


def mech_len(v, k):
    return rat_sqrt(2 * k * dot(v, v))


def check_reparametrisation(functional):
    """Sum of L(c v) d must equal sum of L(v) c d for every positive speed-up."""
    base = [functional(v, k) for v, k in JACOBI_PATH]
    for cs in ((1, 1, 1, 1), (2, 3, 5, 7), (Q(1, 2), Q(4, 3), 9, Q(1, 7))):
        lhs = sum((functional([Q(c) * x for x in v], k) / Q(c)
                   for c, (v, k) in zip(cs, JACOBI_PATH)), Q(0))
        need(lhs == sum(base), "speed_dependent", frac(lhs))
    return sum(base)


def quotient_time_model():
    total = check_reparametrisation(mech_len)
    back = sum((mech_len([-x for x in v], k) for v, k in reversed(JACOBI_PATH)), Q(0))
    need(back == total, "reversed_path_length")
    t = sum((mech_len(v, k) / (2 * k) for v, k in JACOBI_PATH), Q(0))
    direct = sum((rat_sqrt(dot(v, v)) / rat_sqrt(2 * k) for v, k in JACOBI_PATH), Q(0))
    need(t == direct, "recovered_time")
    return {"mechanical_length": frac(total), "reversed": frac(back), "recovered_newton_time": frac(t)}


# ---------------------------------------------------------------- deletion 3: one sign, one scale

def check_reversal(a, b, d, scale_at):
    """Reduced force a - b r^(d+1): outward below the scale, zero at it, inward above it."""
    radii = [scale_at * Q(k, 8) for k in range(1, 25)]
    for r in radii:
        v = a - b * r ** (d + 1)
        want = (r < scale_at) - (r > scale_at)
        need((v > 0) - (v < 0) == want, "wrong_reversal", f"r={r}")
    for r in radii:
        v = a - b * r ** (d + 1)
        gap = scale_at - r
        lo, hi = sorted((b * scale_at ** d * gap, (d + 1) * b * scale_at ** d * gap))
        if gap >= 0:
            need(lo <= v <= hi, "exponent_not_one", f"r={r}")


def reversal_model():
    n = 0
    for d, b, big in product(range(6), (Q(1), Q(2, 3)), (Q(1), Q(7, 5), Q(3))):
        check_reversal(b * big ** (d + 1), b, d, big)
        n += 1
    gaps = 0
    for k in range(-6, 7):
        x = Q(1, 2) + Q(k, 10)
        y = 1 - x
        c = x * x - x
        need(y * y - y == c and (x - y) ** 2 == 1 + 4 * c, "turning_gap")
        gaps += 1
    fold = 0
    for b, r1, r2 in product((Q(1), Q(2, 5)), (Q(1), Q(3, 2), Q(4)), (Q(1), Q(2), Q(7, 3))):
        a, y = b * r1 * r2 * (r1 + r2), b * (r1 * r1 + r1 * r2 + r2 * r2)
        check_fold(a, b, y, r1, r2)
        fold += 1
    return {"reversal_cases": n, "turning_gap_cases": gaps, "fold_cases": fold}


def check_fold(a, b, y, r1, r2):
    for r in (r1, r2):
        need(b * r ** 3 + a == y * r, "not_a_balance_radius")
    lhs = 4 * y ** 3 - 27 * a * a * b
    need(lhs == b ** 3 * (2 * r1 + r2) ** 2 * (r1 + 2 * r2) ** 2 * (r1 - r2) ** 2, "fold_identity")
    need((lhs == 0) == (r1 == r2) and lhs >= 0, "fold_threshold")


def turn_power(s, m):
    """Real and imaginary part of (1 + i s)^m."""
    re, im = Q(1), Q(0)
    for _ in range(m):
        re, im = re - s * im, im + s * re
    return re, im


def shell_bracket(n, bits=40):
    """Rational bracket of s = tan(pi / 2n) for n = 2m, from the closing condition re = im."""
    m = n // 2
    lo, hi = Q(1, 2 * m), Q(1, m)
    for s, side in ((lo, 1), (hi, -1)):
        re, im = turn_power(s, m)
        need(side * (re - im) >= 0, "bracket_end")
    for _ in range(bits):
        mid = (lo + hi) / 2
        re, im = turn_power(mid, m)
        lo, hi = (mid, hi) if re > im else (lo, mid)
    return lo, hi


def sagitta(s):
    return 2 * s * s / (1 + s * s)


def check_shell_bound(n, power):
    lo, hi = shell_bracket(n)
    need(sagitta(hi) * n ** power <= 8, "defect_too_large", f"N={n}")
    need(sagitta(lo) * (n * n + 1) >= 2, "defect_too_small", f"N={n}")
    return lo, hi


def circle_point(t, r=Q(1)):
    return [r * (1 - t * t) / (1 + t * t), r * 2 * t / (1 + t * t)]


def check_three_point_curvature(pts, r):
    a, b, c = pts
    u, w = lin(1, b, -1, a), lin(1, c, -1, a)
    d = lin(1, u, -1, w)
    k = u[0] * w[1] - u[1] * w[0]
    need(k != 0, "collinear")
    need(dot(u, u) * dot(w, w) * dot(d, d) == 4 * r * r * k * k, "curvature_defect")


def shell_model():
    table = {}
    for n in (2, 4, 6, 8, 16, 32, 64):
        lo, hi = check_shell_bound(n, 2)
        table[str(n)] = [dec(sagitta(lo) * n * n, 6), dec(sagitta(hi) * n * n, 6)]
    r = Q(5, 3)
    ts = [Q(0), Q(1, 7), Q(2, 3), Q(-3), Q(9, 4)]
    triples = 0
    for i, j, k in product(range(5), repeat=3):
        if i < j < k:
            check_three_point_curvature([circle_point(ts[q], r) for q in (i, j, k)], r)
            triples += 1
    return {"N_squared_times_defect_bracket": table, "three_point_triples_exact": triples}


def check_square_crossover(candidate, value):
    need(Q(candidate) ** 2 == value, "crossover_not_attained", frac(Q(candidate) ** 2 - value))


# ---------------------------------------------------------------- deletion 4: orbits and waves

def check_no_return(orbit, v, nu):
    """orbit: list of (time, point) with every point in one plane normal to nu."""
    need(len({dot(nu, p) for _, p in orbit}) == 1, "orbit_not_planar")
    amb = [(t, lin(1, p, t, v)) for t, p in orbit]
    nv, best = dot(nu, v), None
    for i, (t, x) in enumerate(amb):
        for t2, y in amb[i + 1:]:
            d = lin(1, y, -1, x)
            need(not zero(d), "spatial_return", f"t={t} t'={t2}")
            need((nv * (t2 - t)) ** 2 <= dot(nu, nu) * dot(d, d), "separation_bound")
            best = dot(d, d) if best is None else min(best, dot(d, d))
    need(nv != 0, "no_normal_drift")
    return best


def square_orbit(turns, z=Q(0)):
    c = [[1, 0], [0, 1], [-1, 0], [0, -1]]
    return [(Q(k), [Q(c[k % 4][0]), Q(c[k % 4][1]), z]) for k in range(4 * turns + 1)]


def orbit_model():
    orb = square_orbit(4)
    v = [Q(1, 5), Q(-1, 7), Q(1, 4)]
    check_no_return(orb, v, [Q(0), Q(0), Q(1)])
    axial = [Q(0), Q(0), Q(1, 4)]
    best = check_no_return(orb, axial, [Q(0), Q(0), Q(1)])
    need(best == 1, "axial_minimum", best)       # one full turn later, 4 * 1/4 along the axis
    # frame relativity: exactly one frame brings two events to the same place
    x0, x1, dt = [Q(1), Q(0), Q(0)], lin(1, orb[4][1], 4, v), Q(4)
    w = [(b - a) / dt for a, b in zip(x0, x1)]
    need(lin(1, x1, -dt, w) == x0 and w == v, "return_frame")
    return {"passages": len(orb), "axial_drift_min_separation_squared": frac(best),
            "frame_with_exact_return": [frac(a) for a in w]}


def check_retained_bounds(g, n):
    keep = (1 - g) ** n
    need(1 - n * g <= keep and (1 + n * g) * keep <= 1, "retained_bounds")
    return keep


def check_uniform_threshold(g0, horizon):
    """Claim: every loss in (0, g0] keeps more than half the energy up to the given time."""
    for k in range(1, 6):
        g = g0 / k
        need(2 * check_retained_bounds(g, horizon) > 1, "half_energy_lost", f"g={g} n={horizon}")


def wave_model():
    check_uniform_threshold(Q(1, 100), 50)
    half = {}
    for k in (2, 4, 16, 64, 256):
        g, lo = Q(1, k), None
        for n in range(1, k + 1):
            if 2 * check_retained_bounds(g, n) <= 1:
                lo = n
                break
        need(lo is not None and lo <= k, "half_life")
        half[frac(g)] = lo
    return {"first_cycle_with_half_the_energy_gone_by_loss": half}


# ---------------------------------------------------------------- driver

MODELS = [
    ("force.slice", slice_model), ("force.no_go", no_go_model), ("force.folklore", folklore_model),
    ("force.split", split_model), ("structure.two_laws", two_law_model),
    ("structure.reach", reach_model), ("arrow.reversible_step", reversible_model),
    ("arrow.energy_ledger", ledger_model), ("arrow.finite_chain", chain_model),
    ("conservation.symmetry", symmetry_model), ("locality.cone", locality_model),
    ("clock.cessation", clock_model), ("clock.quotient_time", quotient_time_model),
    ("scale.reversal", reversal_model), ("scale.shell", shell_model),
    ("orbit.drift", orbit_model), ("wave.limit", wave_model),
]

ONE = [Q(0), Q(0), Q(1)]
OSC_E = [Q(1), Q(2), Q(1)]
THIRD = [Q(1, 3)] * 3
I2 = [[1, 0], [0, 1]]
XY = [[0, 1], [1, 0]]

CONTROLS = [
    ("tilted slice declared free of pull", "tangential_pull",
     lambda: check_slice_pull_free((0, 0, -1), (0, 1, 1))),
    ("magnetic law as gradient flow of a nonsymmetric Hessian", "hessian_not_symmetric",
     lambda: check_gradient_law(magnetic([0, 0, 1]), eye(3), scale(-1, magnetic([0, 0, 1])))),
    ("quarter turn as gradient flow with indefinite mobility", "mobility_not_psd",
     lambda: check_gradient_law([[0, -1], [1, 0]], [[1, 0], [0, -1]], XY)),
    ("magnetic generator declared free of rotating planes", "rotating_plane",
     lambda: check_no_rotation(magnetic([1, 2, -2]))),
    ("every gradient flow declared curl free", "antisymmetric_part",
     lambda: check_curl_free([[1, 0], [0, 2]], XY)),
    ("every gradient flow declared volume contracting", "volume_preserved",
     lambda: check_contracts_volume(I2, [[1, 0], [0, -1]])),
    ("symmetric leak placed in the reversible part", "reversible_part_not_skew",
     lambda: check_split([[1, 5], [-3, 2]], [[1, 4], [-4, 0]], [[0, 1], [1, 2]])),
    ("friction without the returned heat, M grad E != 0", "first_law",
     lambda: check_two_laws(OSC_J, [[0, 0, 0], [0, 1, 0], [0, 0, 0]], OSC_E, [Q(0), Q(1), Q(1)])),
    ("reversible part acting on entropy, J grad S != 0", "second_law",
     lambda: check_two_laws([[0, 0, 0], [0, 0, 1], [0, -1, 0]], osc_m(Q(1), Q(0)),
                            [Q(1), Q(3), Q(0)], ONE)),
    ("negative friction", "second_law",
     lambda: check_two_laws(OSC_J, osc_m(Q(-1), Q(2)), OSC_E, ONE)),
    ("nonskew J with an energy leak", "first_law",
     lambda: check_two_laws([[0, 1, 0], [1, 0, 0], [0, 0, 0]], osc_m(Q(1), Q(2)), OSC_E, ONE)),
    ("time reversed damped oscillator", "entropy_decreases",
     lambda: represent([Q(-2), Q(3), Q(-4)], OSC_E, ONE)),
    ("explicit Euler declared conservative", "energy_not_preserved",
     lambda: check_reversible_step(euler_map([[0, 1], [-1, 0]], Q(1, 2)),
                                   euler_map([[0, 1], [-1, 0]], Q(-1, 2)), eye(2))),
    ("bath credited with half of the loss", "energy_ledger",
     lambda: check_energy_ledger(Q(1, 5), Q(1, 2), 3, Q(1, 2))),
    ("driven ring declared reversible", "steady_current",
     lambda: check_chain_reversible(ring(Q(1, 2), Q(1, 4)), THIRD)),
    ("permutation declared to have an arrow", "no_arrow",
     lambda: check_arrow(distance_series([[0, 1, 0], [0, 0, 1], [1, 0, 0]], THIRD,
                                         [Q(1), Q(0), Q(0)], 3))),
    ("pinned pair declared momentum conserving", "momentum_drift",
     lambda: check_momentum_conserved(3, 1)),
    ("second-neighbour wave inside the unit cone", "outside_cone",
     lambda: check_causal_cone(wave_second_neighbour, 12, 1, 5)),
    ("implicit heat step inside the unit cone", "outside_cone",
     lambda: check_causal_cone(heat_implicit_factory(17, Q(1, 4))[1], 8, 1, 3)),
    ("full horizon metric declared degenerate", "not_in_kernel",
     lambda: check_degenerate_clock([[0, 1], [1, 0]], [1, 0])),
    ("freely falling clock declared stopped", "clock_runs",
     lambda: check_degenerate_clock([[infall_rate_sq(Q(1), Q(1), Q(-1))]], [1])),
    ("stopped entropy clock declared a stopped system", "still_moving",
     lambda: check_stopped_system(Q(1), Q(1), Q(0))),
    ("kinetic action declared parameter independent", "speed_dependent",
     lambda: check_reparametrisation(lambda v, k: k * dot(v, v))),
    ("two repulsive terms declared to reverse", "wrong_reversal",
     lambda: check_reversal(Q(1), Q(-1), 1, Q(1))),
    ("misplaced crossover scale", "wrong_reversal",
     lambda: check_reversal(Q(4), Q(1), 1, Q(3))),
    ("rational value for an irrational crossover", "crossover_not_attained",
     lambda: check_square_crossover(Q(99, 70), 2)),
    ("tampered fold pressure", "not_a_balance_radius",
     lambda: check_fold(Q(6), Q(1), Q(8), Q(1), Q(2))),
    ("cubic decay of the shell defect", "defect_too_large",
     lambda: check_shell_bound(16, 3)),
    ("shell point moved off the circle", "curvature_defect",
     lambda: check_three_point_curvature([[Q(1), Q(0)], [Q(0), Q(1)], [Q(-1), Q(1, 100)]], Q(1))),
    ("in-plane drift declared non-recurrent", "spatial_return",
     lambda: check_no_return(square_orbit(1), [Q(1), Q(0), Q(0)], ONE)),
    ("uniform lossless threshold", "half_energy_lost",
     lambda: check_uniform_threshold(Q(1, 100), 500)),
]


def main(argv):
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "receipt.json")
    if len(argv) == 2 and argv[0] == "--out":
        out = argv[1]
    elif argv:
        raise RuntimeError("usage: verify_axiom_deletion.py [--out PATH]")
    models = {name: fn() for name, fn in MODELS}
    controls = []
    for name, code, fn in CONTROLS:
        try:
            fn()
        except Rejected as r:
            if r.code != code:
                raise RuntimeError(f"control {name!r}: expected {code}, got {r}") from r
            controls.append({"control": name, "rejected_with": code})
        else:
            raise RuntimeError(f"control {name!r} was accepted")
    receipt = {"arithmetic": "integers and fractions only", "models": models,
               "models_passed": len(models), "negative_controls": controls,
               "negative_controls_rejected": len(controls), "verdict": "PASS"}
    with open(out, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
    print(f"PASS: {len(models)} models, {len(controls)} negative controls rejected as predicted")


if __name__ == "__main__":
    main(sys.argv[1:])
