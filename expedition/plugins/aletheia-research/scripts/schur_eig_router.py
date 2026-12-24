#!/usr/bin/env python3
"""Rank candidate experiments by what they reveal about the question asked, per unit cost (Schur-EIG).

A probe `a` measures `o = a.X + noise`. With target `Y` (the verdict) and everything else as nuisance:

    S(a) = (a'Cxx a + s2) / (a'Cx|y a + s2) - 1        rate(a) = log(1 + S(a)) / (2 * cost)

`Cxx` is the sensor covariance and `Cx|y` its covariance once Y is known, i.e. the nuisance part. After a
probe is run, both get the same rank-1 downdate, O(d^2). Scores and orderings are exact (`Fraction`;
logarithms are compared by certified intervals); floats appear only as rounded output.

What is guaranteed, and what is not:
  * With the signal fixed, more nuisance variance never raises a score, so a probe cannot win by being noisy.
  * The noise level still matters. Treatise result SEIG-4 (underestimating noise is harmless) holds for a
    freely designed probe in the two-sensor model, NOT for a fixed list of candidates: with true noise 1 and
    assumed 1/10000, a probe with signal 1/100 and no nuisance beats one with signal 1 and nuisance 1.
    Give `noise: [low, high]` when unsure. If both ends pick the same probe the choice is `stable` (with equal
    costs and one model that covers every noise level between them, provided all candidates share the noise);
    if not it is `noise_sensitive`, and the pick is the one that loses least against the best at either end.
    Reported `nats` and the plan use the low end.
  * The model is linear-Gaussian, and the plan is greedy (one step ahead), not jointly optimal.

Input (JSON; numbers may be integers, decimals or "p/q" strings, all read exactly):

    {"latents":  {"verdict": {"var": 1, "target": true}, "seed": {"var": 100}},
     "sensors":  {"loss": {"verdict": 1, "seed": 1}, "seed_metric": {"seed": 1}},
     "noise": "1/10", "cost": 1, "budget": 6, "steps": 2,
     "completed": ["pilot"],
     "candidates": [{"id": "pilot", "probe": {"loss": 1}, "cost": 2},
                    {"id": "paired", "probe": {"loss": 1, "seed_metric": -1}, "noise": ["1/100", 1]}]}

Instead of `latents`+`sensors`, give `sensors: [names]` with `cov_xx` and `cov_x_given_y` matrices, or
`models: [...]`, a list of either form; candidates are then scored by their worst case over the models
(SEIG-5; for one unknown cross-correlation, listing its two extreme values is exact).

Usage: schur_eig_router.py --input FILE|-  |  --example  |  --self-test      exit 0 ok, 2 invalid input
"""
from __future__ import annotations

import argparse
from decimal import Context, Decimal, ROUND_HALF_EVEN
from fractions import Fraction
from functools import cmp_to_key
import json
from math import gcd, lcm
import sys
from typing import Any, Iterable, Sequence

SCHEMA = "aletheia.schur_eig_router.v1"
MAX_SENSORS, MAX_CANDIDATES, MAX_MODELS, MAX_STEPS = 64, 2048, 16, 64
MAX_INPUT_BYTES, MAX_NUMBER_CHARS, MAX_EXPONENT = 4 << 20, 200, 300
MAX_EXACT_CHARS = 120  # Longer exact scores are reported only as decimals.

Vector = list[Fraction]
Matrix = list[Vector]
State = tuple[Matrix, Matrix]  # (Cxx, Cx|y)


class RouterError(ValueError):
    """Invalid input."""


def _need(cond: bool, message: str) -> None:
    if not cond:
        raise RouterError(message)


# --- exact linear algebra ---------------------------------------------------------------------------------

def _dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b) if x and y), Fraction(0))


def _apply(m: Matrix, a: Vector) -> Vector:
    return [_dot(row, a) for row in m]


def _variances(state: State, a: Vector) -> tuple[Fraction, Fraction]:
    """`(a'Cxx a, a'Cx|y a)`: the probe's variance, and the part that is nuisance."""
    used = [i for i, w in enumerate(a) if w]
    total, nuisance = (sum((a[i] * a[j] * m[i][j] for i in used for j in used if m[i][j]), Fraction(0)) for m in state)
    return total, nuisance


def schur_snr(state: State, a: Vector, noise: Fraction) -> Fraction:
    """`S(a)`: signal over nuisance-plus-noise."""
    total, nuisance = _variances(state, a)
    return (total - nuisance) / (nuisance + noise)


def _downdate(m: Matrix, a: Vector, noise: Fraction) -> Matrix:
    v = _apply(m, a)
    denom = _dot(a, v) + noise
    return [[m[i][j] - v[i] * v[j] / denom if v[i] and v[j] else m[i][j] for j in range(len(v))] for i in range(len(v))]


def observe(state: State, a: Vector, noise: Fraction) -> State:
    """Covariances after observing `a.X + noise` (SEIG-1: the two downdates are independent)."""
    return _downdate(state[0], a, noise), _downdate(state[1], a, noise)


def is_psd(m: Matrix) -> bool:
    """Exact positive semidefiniteness of a symmetric matrix by symmetric elimination."""
    m = [row[:] for row in m]
    n = len(m)
    for k in range(n):
        pivot = m[k][k]
        if pivot < 0 or (pivot == 0 and any(m[k][j] for j in range(k, n))):
            return False
        if pivot == 0:
            continue
        for i in range(k + 1, n):
            if m[i][k]:
                factor = m[i][k] / pivot
                for j in range(k, n):
                    m[i][j] -= factor * m[k][j]
    return True


# --- exact ordering of log(1 + S) / cost ------------------------------------------------------------------

def _log_bounds(x: Fraction, prec: int) -> tuple[Fraction, Fraction]:
    """Rational bounds on `ln x`, x >= 1. `Decimal.ln` is correctly rounded, so each term is within one ulp."""
    ctx = Context(prec=prec, rounding=ROUND_HALF_EVEN, Emax=10**9, Emin=-(10**9))
    mid, err = Fraction(0), Fraction(0)
    for sign, part in ((1, x.numerator), (-1, x.denominator)):
        value = ctx.ln(Decimal(part))
        mid += sign * Fraction(value)
        if value:
            err += Fraction(10) ** (value.adjusted() - prec + 1)
    return mid - err, mid + err


def _iroot(n: int, k: int) -> int | None:
    """The integer k-th root of n >= 1 when it is exact."""
    if n == 1 or k == 1:
        return n
    if k >= n.bit_length():
        return None
    lo, hi = 1, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if mid**k <= n else (lo, mid - 1)
    return lo if lo**k == n else None


def _powers_equal(x: Fraction, p: int, y: Fraction, q: int) -> bool:
    """Whether x**p == y**q exactly, for coprime p, q >= 1 (then x = t**q and y = t**p)."""
    for u, v in ((x.numerator, y.numerator), (x.denominator, y.denominator)):
        root = _iroot(u, q)
        if root is None or _iroot(v, p) != root:
            return False
    return True


def compare_rates(s_a: Fraction, cost_a: Fraction, s_b: Fraction, cost_b: Fraction) -> int:
    """Exact sign of `log(1+s_a)/cost_a - log(1+s_b)/cost_b`."""
    x, y = 1 + s_a, 1 + s_b
    if cost_a == cost_b or x == 1 or y == 1:
        return (x > y) - (x < y) if cost_a == cost_b else (x > 1) - (y > 1)
    # log x / cost_a <> log y / cost_b  <=>  p log x <> q log y
    ratio = cost_b / cost_a
    p, q = ratio.numerator, ratio.denominator
    if _powers_equal(x, p, y, q):
        return 0
    prec = 30
    while True:  # Ends: the two sides differ, and the intervals shrink to points.
        (x_lo, x_hi), (y_lo, y_hi) = _log_bounds(x, prec), _log_bounds(y, prec)
        if p * x_lo > q * y_hi:
            return 1
        if p * x_hi < q * y_lo:
            return -1
        prec *= 2


def _rate(s: Fraction, cost: Fraction) -> Fraction:
    """`log(1+s)/(2 cost)` in nats per unit cost to at least 25 significant digits."""
    if s == 0:
        return Fraction(0)
    prec = 40
    while True:
        lo, hi = _log_bounds(1 + s, prec)
        if lo > 0 and (hi - lo) * 10**25 < lo:
            return (lo + hi) / 2 / (2 * cost)
        prec *= 2


# --- input ------------------------------------------------------------------------------------------------

def _number(raw: Any, where: str) -> Fraction:
    if type(raw) is Fraction:
        return raw
    if type(raw) is int:
        _need(raw.bit_length() <= 4 * MAX_NUMBER_CHARS, f"{where}: number too long")
        return Fraction(raw)
    _need(type(raw) is str, f"{where}: expected a number, got {type(raw).__name__}")
    _need(len(raw) <= MAX_NUMBER_CHARS and raw.isascii(), f"{where}: number too long or not ASCII")
    _, _, exponent = raw.lower().partition("e")
    try:
        _need(not exponent or abs(int(exponent)) <= MAX_EXPONENT, f"{where}: exponent out of range")
        return Fraction(raw)
    except (ValueError, ZeroDivisionError) as exc:
        if isinstance(exc, RouterError):
            raise
        raise RouterError(f"{where}: not a number: {raw[:40]!r}") from None


def _object(raw: Any, where: str, allowed: Iterable[str] | None = None) -> dict[str, Any]:
    _need(type(raw) is dict, f"{where}: expected an object")
    if allowed is not None:
        unknown = sorted(set(raw) - set(allowed))
        _need(not unknown, f"{where}: unknown field(s) {', '.join(unknown)}")
    return raw


def _positive(raw: Any, where: str) -> Fraction:
    value = _number(raw, where)
    _need(value > 0, f"{where}: must be > 0")
    return value


def _noise(raw: Any, where: str) -> tuple[Fraction, Fraction]:
    if type(raw) is list:
        _need(len(raw) == 2, f"{where}: a range is [low, high]")
        low, high = _positive(raw[0], f"{where}[0]"), _positive(raw[1], f"{where}[1]")
        _need(low <= high, f"{where}: low exceeds high")
        return low, high
    value = _positive(raw, where)
    return value, value


def _square(raw: Any, names: list[str], where: str) -> Matrix:
    n = len(names)
    _need(type(raw) is list and len(raw) == n and all(type(r) is list and len(r) == n for r in raw), f"{where}: expected {n}x{n}")
    m = [[_number(v, f"{where}[{i}][{j}]") for j, v in enumerate(row)] for i, row in enumerate(raw)]
    _need(all(m[i][j] == m[j][i] for i in range(n) for j in range(i)), f"{where}: not symmetric")
    return m


def _model(raw: Any, where: str) -> tuple[list[str], State]:
    spec = _object(raw, where)
    if "latents" in spec:
        latents, sensors = _object(spec["latents"], f"{where}.latents"), _object(spec.get("sensors"), f"{where}.sensors")
        variance: dict[str, Fraction] = {}
        targets = set()
        for name, item in latents.items():
            item = _object(item, f"{where}.latents.{name}", ("var", "target"))
            variance[name] = _number(item.get("var", 1), f"{where}.latents.{name}.var")
            _need(variance[name] >= 0, f"{where}.latents.{name}.var: must be >= 0")
            _need(type(item.get("target", False)) is bool, f"{where}.latents.{name}.target: must be true or false")
            if item.get("target", False):
                targets.add(name)
        _need(bool(targets), f"{where}: no latent has \"target\": true, so there is no question to answer")
        names = list(sensors)
        _need(1 <= len(names) <= MAX_SENSORS and len(latents) <= 4 * MAX_SENSORS, f"{where}: need 1..{MAX_SENSORS} sensors")
        load = {s: {k: _number(v, f"{where}.sensors.{s}.{k}") for k, v in _object(sensors[s], f"{where}.sensors.{s}", latents).items()}
                for s in names}

        def cov(keys: set[str]) -> Matrix:
            return [[sum((load[a][k] * load[b][k] * variance[k] for k in load[a].keys() & load[b].keys() & keys), Fraction(0))
                     for b in names] for a in names]

        return names, (cov(set(latents)), cov(set(latents) - targets))
    names = spec.get("sensors")
    _need(type(names) is list and 1 <= len(names) <= MAX_SENSORS and all(type(s) is str for s in names) and len(set(names)) == len(names),
          f"{where}: give `latents` and `sensors`, or 1..{MAX_SENSORS} distinct sensor names with `cov_xx` and `cov_x_given_y`")
    cxx, cxy = _square(spec.get("cov_xx"), names, f"{where}.cov_xx"), _square(spec.get("cov_x_given_y"), names, f"{where}.cov_x_given_y")
    _need(is_psd(cxy), f"{where}.cov_x_given_y: not positive semidefinite")
    _need(is_psd([[a - b for a, b in zip(r, s)] for r, s in zip(cxx, cxy)]),
          f"{where}: cov_xx - cov_x_given_y is not positive semidefinite (knowing Y cannot add variance)")
    return names, (cxx, cxy)


class Candidate:
    """One experiment that could be run next."""

    def __init__(self, raw: Any, index: int, names: list[str], default_noise: Any, default_cost: Any) -> None:
        spec = _object(raw, f"candidates[{index}]", ("id", "probe", "noise", "cost"))
        self.id = spec.get("id")
        _need(type(self.id) is str and self.id != "", f"candidates[{index}].id: expected a non-empty string")
        where = f"candidate {self.id!r}"
        probe = _object(spec.get("probe"), f"{where}.probe", names)
        weights = {k: _number(v, f"{where}.probe.{k}") for k, v in probe.items()}
        self.a = [weights.get(s, Fraction(0)) for s in names]
        _need(any(self.a), f"{where}.probe: all weights are zero")
        noise = spec.get("noise", default_noise)
        _need(noise is not None, f"{where}: no noise variance given (set `noise` here or at the top level)")
        self.noise = _noise(noise, f"{where}.noise")
        self.cost = _positive(spec.get("cost", default_cost), f"{where}.cost")


def _parse(request: Any) -> tuple[list[State], list[Candidate], list[Candidate], int, Fraction | None]:
    model_keys = ("latents", "sensors", "cov_xx", "cov_x_given_y")
    req = _object(request, "request", (*model_keys, "models", "candidates", "completed", "noise", "cost", "budget", "steps", "schema"))
    _need(req.get("schema", SCHEMA) == SCHEMA, f"schema: expected {SCHEMA}")
    if "models" in req:
        _need(not any(k in req for k in model_keys), "give either `models` or one model at the top level, not both")
        raw_models = req["models"]
        _need(type(raw_models) is list and 1 <= len(raw_models) <= MAX_MODELS, f"models: expected 1..{MAX_MODELS} entries")
        parsed = [_model(_object(m, f"models[{i}]", model_keys), f"models[{i}]") for i, m in enumerate(raw_models)]
    else:
        parsed = [_model({k: req[k] for k in model_keys if k in req}, "model")]
    names = parsed[0][0]
    _need(all(n == names for n, _ in parsed), "models: every model must list the same sensors in the same order")
    raw_candidates = req.get("candidates")
    _need(type(raw_candidates) is list and 1 <= len(raw_candidates) <= MAX_CANDIDATES, f"candidates: expected 1..{MAX_CANDIDATES} entries")
    candidates = [Candidate(c, i, names, req.get("noise"), req.get("cost", 1)) for i, c in enumerate(raw_candidates)]
    by_id = {c.id: c for c in candidates}
    _need(len(by_id) == len(candidates), "candidates: duplicate id")
    done = req.get("completed", [])
    _need(type(done) is list and all(type(i) is str and i in by_id for i in done), "completed: expected a list of candidate ids")
    _need(len(set(done)) == len(done), "completed: duplicate id")
    steps = req.get("steps", 1)
    _need(type(steps) is int and 1 <= steps <= MAX_STEPS, f"steps: expected 1..{MAX_STEPS}")
    budget = None if req.get("budget") is None else _positive(req["budget"], "budget")
    return [s for _, s in parsed], [c for c in candidates if c.id not in done], [by_id[i] for i in done], steps, budget


# --- ranking ----------------------------------------------------------------------------------------------

def _order(pool: list[Candidate], score: dict[str, Fraction]) -> list[Candidate]:
    """Best rate first; exact ties go to the smaller id."""
    def cmp(x: Candidate, y: Candidate) -> int:
        return -compare_rates(score[x.id], x.cost, score[y.id], y.cost) or ((x.id > y.id) - (x.id < y.id))
    return sorted(pool, key=cmp_to_key(cmp))


def _show(x: Fraction) -> str | None:
    text = str(x) if max(x.numerator.bit_length(), x.denominator.bit_length()) < 4 * MAX_EXACT_CHARS else ""
    return text if 0 < len(text) <= MAX_EXACT_CHARS else None


def rank(states: list[State], pool: list[Candidate]) -> dict[str, Any]:
    """Order `pool` by worst-case rate at each end of the noise range and choose the next probe."""
    parts = {c.id: [_variances(s, c.a) for s in states] for c in pool}
    ends = [{c.id: min((t - n) / (n + c.noise[end]) for t, n in parts[c.id]) for c in pool} for end in (0, 1)]
    orders = [_order(pool, score) for score in ends]
    leaders = [order[0] for order in orders]
    rates = [{c.id: _rate(score[c.id], c.cost) for c in pool} for score in ends]
    best = [rates[end][leaders[end].id] for end in (0, 1)]

    def kept(c: Candidate) -> Fraction:
        """Smallest share of the best available rate that `c` keeps at either end of the noise range."""
        return min((rates[e][c.id] / best[e] if best[e] else Fraction(1)) for e in (0, 1))

    if best[0] == 0:
        choice, decision = None, "no_information"
    elif leaders[0] is leaders[1]:
        choice, decision = leaders[0], "stable"
    else:
        choice, decision = min(pool, key=lambda c: (-kept(c), c.id)), "noise_sensitive"
    order = orders[0] if choice is None else [choice, *(c for c in orders[0] if c is not choice)]
    return {
        "choice": choice,
        "decision": decision,
        "leader_low_noise": leaders[0].id,
        "leader_high_noise": leaders[1].id,
        "rows": [{
            "id": c.id,
            "cost": _show(c.cost),
            "snr": _show(ends[0][c.id]),
            "snr_at_high_noise": _show(ends[1][c.id]) if c.noise[0] != c.noise[1] else None,
            "nats": float(rates[0][c.id] * c.cost),
            "nats_per_cost": float(rates[0][c.id]),
            "kept_worst_case": round(float(kept(c)), 6),
        } for c in order],
    }


def route(request: Any) -> dict[str, Any]:
    """Rank the candidates of `request` and plan greedily for `steps` probes within `budget`."""
    states, pool, done, steps, budget = _parse(request)
    for c in done:
        states = [observe(s, c.a, c.noise[0]) for s in states]
    plan: list[dict[str, Any]] = []
    first: dict[str, Any] | None = None
    spent, gain, stop = Fraction(0), [Fraction(1)] * len(states), "steps_reached"
    for _ in range(steps):
        affordable = [c for c in pool if budget is None or spent + c.cost <= budget]
        if not affordable:
            stop = "budget_reached" if pool else "no_candidates_left"
            break
        result = rank(states, affordable)
        if first is None:
            first = result
        c = result["choice"]
        if c is None:
            stop = "no_remaining_candidate_informs_the_target"
            break
        gain = [g * (1 + schur_snr(s, c.a, c.noise[0])) for g, s in zip(gain, states)]
        states = [observe(s, c.a, c.noise[0]) for s in states]
        pool = [x for x in pool if x is not c]
        spent += c.cost
        plan.append({"id": c.id, "cost": _show(c.cost), "decision": result["decision"],
                     "nats_per_cost": result["rows"][0]["nats_per_cost"]})
    total = min(gain)
    return {
        "schema": SCHEMA,
        "recommended": plan[0]["id"] if plan else None,
        "decision": first["decision"] if first else "nothing_to_rank",
        "leader_low_noise": first["leader_low_noise"] if first else None,
        "leader_high_noise": first["leader_high_noise"] if first else None,
        "ranking": first["rows"] if first else [],
        "plan": plan,
        "plan_stop": stop,
        "plan_cost": _show(spent),
        # Telescoping product of (1 + S): the factor by which det Cov(Y) shrinks (SEIG-1).
        "plan_target_volume_ratio": _show(total),
        "plan_nats": float(_rate(total - 1, Fraction(1))),
    }


EXAMPLE: dict[str, Any] = {
    "latents": {"verdict": {"var": 1, "target": True}, "seed": {"var": 100}},
    "sensors": {"loss": {"verdict": 1, "seed": 1}, "seed_metric": {"seed": 1}},
    "noise": "1/10",
    "steps": 2,
    "candidates": [
        {"id": "loss_only", "probe": {"loss": 1}},
        {"id": "loss_minus_seed", "probe": {"loss": 1, "seed_metric": -1}, "cost": 2},
        {"id": "seed_metric_only", "probe": {"seed_metric": 1}},
    ],
}


# --- self-test: the treatise's exact values ---------------------------------------------------------------

def _self_test() -> dict[str, Any]:
    f = Fraction
    checks = 0

    def check(name: str, got: Any, want: Any) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            raise RouterError(f"self-test {name}: got {got}, want {want}")

    def pair(rho: int, m: int, swap: bool = False) -> State:
        cxx = [[f(1 + rho**2 * m * m), f(rho * m * m)], [f(rho * m * m), f(m * m)]]
        given_y = [[f(rho**2 * m * m), f(rho * m * m)], [f(rho * m * m), f(m * m)]]
        return cxx, [[f(1), f(0)], [f(0), f(0)]] if swap else given_y

    tenth = f(1, 10)
    state = pair(1, 10)
    unit = lambda a, s2: schur_snr(state, a, s2 * _dot(a, a))  # noqa: E731  (noise per unit-norm probe)
    check("SEIG-2 optimum", unit([f(1001, 10), f(-100)], tenth), f(10010, 2001))
    check("SEIG-2 naive", unit([f(1), f(0)], tenth), f(10, 1001))
    check("SEIG-2 world", unit([f(1), f(1)], tenth), f(5, 2001))
    check("SEIG-3 target Y", [unit([f(1), f(-1)], tenth), unit([f(0), f(1)], tenth)], [5, 0])
    swapped = pair(1, 10, swap=True)
    check("SEIG-3 target U", [schur_snr(swapped, [f(1), f(-1)], f(1, 5)), schur_snr(swapped, [f(0), f(1)], tenth)], [0, 1000])

    # SEIG-1: downdates commute with order and telescope to det(D + A Cxx A') / det(D + A Cx|y A').
    a, b = [f(1), f(0)], [f(1), f(-1)]
    ab, ba = observe(observe(state, a, tenth), b, f(1, 5)), observe(observe(state, b, f(1, 5)), a, tenth)
    check("SEIG-1 order", ab, ba)
    gain = (1 + schur_snr(state, a, tenth)) * (1 + schur_snr(observe(state, a, tenth), b, f(1, 5)))
    det = [(m[0][0] + tenth) * (m[0][0] - 2 * m[0][1] + m[1][1] + f(1, 5)) - (m[0][0] - m[0][1]) ** 2 for m in state]
    check("SEIG-1 telescoping", gain, det[0] / det[1])

    # SEIG-5: r = (4/5, 3/5), noise 1/25 per unit norm; the two extremes of the unknown correlation c.
    def partial(c: Fraction, r1: Fraction, r2: Fraction) -> State:
        return [[f(1), c], [c, f(1)]], [[1 - r1 * r1, c - r1 * r2], [c - r1 * r2, 1 - r2 * r2]]
    worst = lambda a, cs, r, s2: min(schur_snr(partial(c, *r), a, s2 * _dot(a, a)) for c in cs)  # noqa: E731
    r = (f(4, 5), f(3, 5))
    check("SEIG-5 single sensor", worst([f(1), f(0)], (f(0), f(24, 25)), r, f(1, 25)), f(8, 5))
    check("SEIG-5 naive pair", worst([f(1), f(1)], (f(0), f(24, 25)), r, f(1, 25)), f(49, 51))
    check("SEIG-5 anchored pair", worst([f(83), f(50)], (f(0), f(7, 25)), r, f(1, 25)), f(482, 145))

    # Exact cost comparison: 1+S of 4 at cost 2 ties 1+S of 2 at cost 1, and one part in 10^40 breaks the tie.
    check("rate tie", compare_rates(f(3), f(2), f(1), f(1)), 0)
    check("rate near tie", compare_rates(3 + f(1, 10**40), f(2), f(1), f(1)), 1)

    out = route(EXAMPLE)
    check("example", (out["recommended"], out["ranking"][0]["snr"], out["ranking"][-1]["nats"]), ("loss_minus_seed", "10", 0.0))

    # SEIG-4 does not protect a finite list: the low-noise leader keeps 2% of the signal at the high end.
    deck = {"latents": {"y": {"target": True}, "n": {}}, "sensors": {"weak": {"y": "1/10"}, "strong": {"y": 1, "n": 1}},
            "noise": ["1/10000", 1], "candidates": [{"id": "A", "probe": {"weak": 1}}, {"id": "B", "probe": {"strong": 1}}]}
    out = route(deck)
    check("noise-sensitive deck", (out["decision"], out["leader_low_noise"], out["leader_high_noise"], out["recommended"]),
          ("noise_sensitive", "A", "B", "B"))
    return {"schema": SCHEMA, "self_test": "PASS", "checks": checks}


def _load(source: str) -> Any:
    if source == "-":
        raw = sys.stdin.buffer.read(MAX_INPUT_BYTES + 1)
    else:
        with open(source, "rb") as handle:
            raw = handle.read(MAX_INPUT_BYTES + 1)
    _need(len(raw) <= MAX_INPUT_BYTES, f"input larger than {MAX_INPUT_BYTES} bytes")

    def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out = dict(pairs)
        _need(len(out) == len(pairs), "duplicate key in JSON object")
        return out

    def constant(name: str) -> Any:
        raise RouterError(f"{name} is not a number")

    try:
        # Decimals are read from their text, so 0.1 means 1/10.
        return json.loads(raw.decode("utf-8"), parse_float=lambda text: _number(text, "number"),
                          parse_int=lambda text: int(text) if len(text) <= 18 else _number(text, "number"),
                          parse_constant=constant, object_pairs_hook=unique)
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError) as exc:
        raise RouterError(f"invalid JSON: {exc}") from None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Rank candidate experiments by answer-directed information per cost.")
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input", metavar="FILE", help="JSON request file, or - for stdin (format: see the module docstring)")
    mode.add_argument("--example", action="store_true", help="print a sample request")
    mode.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    try:
        if args.example:
            result: dict[str, Any] = EXAMPLE
        else:
            result = _self_test() if args.self_test else route(_load(args.input))
    except (RouterError, OSError) as exc:
        print(json.dumps({"schema": SCHEMA, "error": str(exc)}))
        return 2
    print(json.dumps(result, indent=None if args.self_test else 1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
