"""Tests for the certificates on linear feedback systems.

The script builds genuine, tampered and malformed certificates with its own code, compares every answer of the checker
with the expected one written here, and tests the theorems on many small cases. All numbers are integers or Fractions.

  python3 -I -B test_control_waterbed.py              run, and compare with the stored files
  python3 -I -B test_control_waterbed.py --write      run, and write certificates.json, the Lean suite and receipt.json
  python3 -I -B test_control_waterbed.py --summary    one run without the other modes, prints only the summary
  python3 -I -B test_control_waterbed.py --mutants K  print a Lean file with 300 of 1200 random changes (K from 1 to 4)
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import random
import re
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "ControlWaterbed"
CHECKER = HERE / "check_control_waterbed.py"
CERTIFICATES = HERE / "certificates.json"
RECEIPT = HERE / "receipt.json"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MUTANTS, PARTS, SEED = 1200, 4, 2026
PILLARS = {
    "Linear": ("reach", "untouched", "cancelled", "energy"),
    "Stability": ("stein", "schur", "hurwitz", "cayley", "euler", "switching", "common", "dwell"),
    "Feedback": ("tradeoff", "waterbed", "undershoot", "firstMove"),
    "Loops": ("delay", "smallGain", "passive", "observer", "saturation", "runaway"),
}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    spec = importlib.util.spec_from_file_location("check_control_waterbed", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load_checker()


# ---------------------------------------------------------------- writing numbers
def enc(x):
    """Fractions as integers or strings in lowest terms, recursively."""
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    if isinstance(x, dict):
        return {k: enc(v) for k, v in x.items()}
    return x


def cert(kind, **fields):
    return enc({"kind": kind, **fields})


def vec(text):
    return [F(t) for t in text.split()]


def mat(text):
    return [vec(r) for r in text.split(";")]


# ---------------------------------------------------------------- linear algebra, separate from the checker
def tr(M):
    return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]


def mul(*Ms):
    out = Ms[0]
    for N in Ms[1:]:
        out = [[sum(out[i][k] * N[k][j] for k in range(len(N))) for j in range(len(N[0]))] for i in range(len(out))]
    return out


def lin(a, M, b=0, N=None):
    N = N or M
    return [[F(a) * M[i][j] + F(b) * N[i][j] for j in range(len(M[0]))] for i in range(len(M))]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def column(v):
    return [[a] for a in v]


def act(M, v):
    return [r[0] for r in mul(M, column(v))]


def power(M, k):
    out = eye(len(M))
    for _ in range(k):
        out = mul(out, M)
    return out


def reduced(M):
    """Row echelon form and the pivot columns."""
    M, pivots, r = [list(row) for row in M], [], 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return M, pivots


def rank(M):
    return len(reduced(M)[1])


def solve(M, N):
    """X with M X = N for an invertible M."""
    n = len(M)
    R, pivots = reduced([list(a) + list(b) for a, b in zip(M, N)])
    require(pivots == list(range(n)), "singular system")
    return [r[n:] for r in R]


def stein_form(A):
    """P with P - A^T P A = 1."""
    n = len(A)
    rows = [[F((k, l) == (i, j)) - A[k][i] * A[l][j] for k in range(n) for l in range(n)]
            for i in range(n) for j in range(n)]
    p = solve(rows, column([F(i == j) for i in range(n) for j in range(n)]))
    return [[p[i * n + j][0] for j in range(n)] for i in range(n)]


def lyapunov_form(A):
    """P with A^T P + P A = -1."""
    n = len(A)
    rows = [[F(j == l) * A[k][i] + F(i == k) * A[l][j] for k in range(n) for l in range(n)]
            for i in range(n) for j in range(n)]
    p = solve(rows, column([-F(i == j) for i in range(n) for j in range(n)]))
    return [[p[i * n + j][0] for j in range(n)] for i in range(n)]


def controllability(A, B, steps=None):
    blocks = [mul(power(A, k), B) for k in range(steps or len(A))]
    return [sum((b[i] for b in blocks), []) for i in range(len(A))]


# ---------------------------------------------------------------- builders
def reach(A, B):
    M = controllability(A, B)
    return cert("reach", A=A, B=B, inverse=mul(tr(M), solve(mul(M, tr(M)), eye(len(A)))))


def energy(A, B, steps, start, target):
    blocks = [mul(power(A, k), B) for k in range(steps)]
    gram = [[F(0)] * len(A) for _ in A]
    for b in blocks:
        gram = lin(1, gram, 1, mul(b, tr(b)))
    gap = [t - s for t, s in zip(target, act(power(A, steps), start))]
    h = [r[0] for r in solve(gram, column(gap))]
    return cert("energy", A=A, B=B, steps=steps, start=start, target=target, multiplier=h,
                energy=sum(a * b for a, b in zip(h, gap)))


def stein(A):
    P = stein_form(A)
    return cert("stein", A=A, form=P, loss=eye(len(A)), rate=1 / sum(P[i][i] for i in range(len(A))))


def cayley(A, h):
    n = len(A)
    step = solve(lin(1, eye(n), -h / 2, A), lin(1, eye(n), h / 2, A))
    return cert("cayley", A=A, form=lyapunov_form(A), loss=eye(n), length=h, step=step)


def switching(A, B, v, factor):
    return cert("switching", first=A, second=B, firstForm=stein_form(A), secondForm=stein_form(B), vector=v, factor=factor)


def tradeoff(re, im, s, t):
    size = (1 + re) ** 2 + im ** 2
    S = [(1 + re) / size, -im / size]
    return cert("tradeoff", loop=[re, im], sensitivity=S, complement=[1 - S[0], -S[1]], first=s, second=t)


def grid_square(samples, k):
    """|S|^2 at i^k, with i^k as a table of values."""
    re = sum(s * (1, 0, -1, 0)[j * k % 4] for j, s in enumerate(samples))
    im = sum(s * (0, 1, 0, -1)[j * k % 4] for j, s in enumerate(samples))
    return F(re * re + im * im)


def waterbed(samples, band, level):
    outside = [k for k in range(4) if k not in band]
    at = max(outside, key=lambda k: grid_square(samples, k))
    return cert("waterbed", samples=samples, band=band, level=level, peakAt=at, peakSquare=grid_square(samples, at),
                forced=(4 - len(band) * level) / len(outside))


def undershoot(A, b, c, d, z, time):
    n = len(A)
    s = [r[0] for r in solve(lin(z, eye(n), -1, A), column(b))]
    t = [r[0] for r in solve(lin(1, eye(n), -1, A), column(b))]
    return cert("undershoot", A=A, input=b, output=c, direct=d, form=stein_form(A), zero=z, zeroState=s, steady=t, time=time)


def loop_cert(kind, A, B, C, K, L, **more):
    return cert(kind, A=A, B=B, C=C, K=K, L=L, controllerForm=stein_form(lin(1, A, -1, mul(B, K))),
                observerForm=stein_form(lin(1, A, -1, mul(L, C))), **more)


SHEAR = mat("1/2 4/3; 0 1/2")
SPRING = mat("0 1; -9/10 3/10")


def genuine():
    third = F(1, 3)
    flat = [F(1), -third, -third, -third]
    circle = [vec("2 -4"), vec("-4 -2"), vec("-2 4"), vec("4 2")]
    spring = (SPRING, mat("0; 1"), mat("1 0"), mat("0 2"), mat("3/10; -81/100"))
    minus, plus = (mat("-2"), mat("1"), mat("1"), mat("-2"), mat("-2")), (mat("2"), mat("1"), mat("1"), mat("2"), mat("2"))
    big = mat("1/2 1 0; 0 1/3 0; 0 0 -3/2")
    return {
        "reach_scalar": reach(mat("2"), mat("3")),
        "reach_double_integrator": reach(mat("1 1; 0 1"), mat("0; 1")),
        "reach_three_states": reach(mat("0 1 0; 0 0 1; 1/2 -1 2"), mat("0; 0; 1")),
        "reach_two_inputs": reach(mat("1 0; 0 1"), mat("1 1; 0 1")),
        "untouched_growing": cert("untouched", A=mat("2 0; 0 1/2"), B=mat("0; 1"), vector=vec("1 0"), factor=F(2)),
        "untouched_filter_first": cert("untouched", A=mat("2 -3/2; 0 1/2"), B=mat("1; 1"), vector=vec("1 -1"), factor=F(2)),
        "untouched_equal_modes": cert("untouched", A=mat("1/3 0 0; 0 1/3 0; 0 0 1"), B=mat("1; 1; 1"),
                                      vector=vec("1 -1 0"), factor=third),
        "cancelled_plant_first": cert("cancelled", A=mat("2 0; 1 1/2"), B=mat("1; 0"), C=mat("1 -3/2"),
                                      reduction=mat("2 -3"), smallA=mat("1/2"), smallB=mat("2"), smallC=mat("1/2"),
                                      form=mat("1"), rate=F(1, 4), mode=vec("3 2"), factor=F(2)),
        "cancelled_alternating": cert("cancelled", A=big, B=mat("1; 1; 1"), C=mat("1 0 0; 0 1 0"),
                                      reduction=mat("1 0 0; 0 1 0"), smallA=mat("1/2 1; 0 1/3"), smallB=mat("1; 1"),
                                      smallC=mat("1 0; 0 1"), form=stein_form(mat("1/2 1; 0 1/3")), rate=F(9, 10),
                                      mode=vec("0 0 1"), factor=F(-3, 2)),
        "cancelled_silent": cert("cancelled", A=mat("0 0; 0 3"), B=mat("0; 1"), C=mat("1 0"), reduction=mat("1 0"),
                                 smallA=mat("0"), smallB=mat("0"), smallC=mat("1"), form=mat("1"), rate=F(0),
                                 mode=vec("0 1"), factor=F(3)),
        "energy_two_steps": energy(mat("1 1; 0 1"), mat("0; 1"), 2, vec("0 0"), vec("1 0")),
        "energy_five_steps": energy(mat("1 1; 0 1"), mat("0; 1"), 5, vec("0 0"), vec("1 0")),
        "energy_moving_start": energy(mat("1/2 1; 0 2"), mat("1; 1"), 3, vec("1 -1"), vec("0 0")),
        "energy_two_inputs": energy(mat("0 1; -1 0"), mat("1 0; 1 1"), 2, vec("1 2"), vec("3 1/2")),
        "stein_scalar": stein(mat("-1/2")),
        "stein_shear": stein(SHEAR),
        "stein_spring": stein(SPRING),
        "stein_three_states": stein(mat("1/2 1 0; 0 1/3 1; 1/5 0 1/4")),
        "schur_shear": cert("schur", A=SHEAR, stable=True),
        "schur_spring": cert("schur", A=SPRING, stable=True),
        "schur_quarter_turn": cert("schur", A=mat("0 -1; 1 0"), stable=False),
        "schur_unit_root": cert("schur", A=mat("1 0; 0 1/2"), stable=False),
        "schur_growing": cert("schur", A=mat("0 1; 2 1/2"), stable=False),
        "hurwitz_spiral": cert("hurwitz", A=mat("-1 -2; 2 -1"), stable=True),
        "hurwitz_shear": cert("hurwitz", A=mat("-1 100; 0 -1/10"), stable=True),
        "hurwitz_saddle": cert("hurwitz", A=mat("1 0; 0 -3"), stable=False),
        "hurwitz_undamped": cert("hurwitz", A=mat("0 1; -1 0"), stable=False),
        "cayley_scalar": cayley(mat("-10"), F(1)),
        "cayley_spiral": cayley(mat("-1 -2; 2 -1"), F(1, 2)),
        "cayley_long_step": cayley(mat("-1 -2; 2 -1"), F(100)),
        "cayley_three_states": cayley(mat("-1 1 0; 0 -2 1; 0 0 -1/2"), F(2)),
        "euler_short": cert("euler", decay=F(1), turn=F(2), length=F(1, 3), regime="decays"),
        "euler_limit": cert("euler", decay=F(1), turn=F(2), length=F(2, 5), regime="keeps"),
        "euler_long": cert("euler", decay=F(1), turn=F(2), length=F(1, 2), regime="grows"),
        "euler_no_turn": cert("euler", decay=F(3), turn=F(0), length=F(2, 3), regime="keeps"),
        "switching_shears": switching(SHEAR, tr(SHEAR), vec("3 1"), F(9, 4)),
        "switching_sign_change": switching(SHEAR, lin(-1, tr(SHEAR)), vec("3 1"), F(-9, 4)),
        "switching_three_states": switching(mat("1/2 4/3 0; 0 1/2 0; 0 0 1/2"), mat("1/2 0 0; 4/3 1/2 0; 0 0 0"),
                                            vec("3 1 0"), F(9, 4)),
        "common_turns": cert("common", form=eye(2), modes=[mat("0 1/2; -1/2 0"), mat("1/2 0; 0 -1/3"), mat("1/4 1/4; 1/4 1/4")],
                             rate=F(1, 4)),
        "common_weighted": cert("common", form=mat("1 0; 0 4"), modes=[mat("1/2 1/2; 0 1/2"), mat("1/2 0; 1/8 1/2")], rate=F(3, 4)),
        "common_single": cert("common", form=mat("2"), modes=[mat("-9/10")], rate=F(81, 100)),
        "common_stop_at_once": cert("common", form=mat("1"), modes=[mat("0")], rate=F(0)),
        "dwell_shears": cert("dwell", size=2, modes=[SHEAR, tr(SHEAR)], forms=[mat("1 0; 0 20"), mat("20 0; 0 1")],
                             rate=F(9, 20), jump=F(20), stay=4),
        "dwell_longer": cert("dwell", size=2, modes=[SHEAR, tr(SHEAR)], forms=[mat("1 0; 0 9"), mat("9 0; 0 1")],
                             rate=F(3, 5), jump=F(9), stay=5),
        "dwell_scalar": cert("dwell", size=1, modes=[mat("1/2"), mat("-1/3")], forms=[mat("1"), mat("1")],
                             rate=F(1, 4), jump=F(1), stay=1),
        "dwell_stop_at_once": cert("dwell", size=1, modes=[mat("0")], forms=[mat("1")], rate=F(0), jump=F(1), stay=1),
        "tradeoff_no_feedback": tradeoff(F(0), F(0), F(1), F(0)),
        "tradeoff_half": tradeoff(F(1), F(0), F(1, 2), F(1, 2)),
        "tradeoff_three_four_five": tradeoff(F(0), F(3, 4), F(4, 5), F(3, 5)),
        "tradeoff_quarter_turn": tradeoff(F(0), F(1), F(3, 4), F(3, 4)),
        "tradeoff_near_critical": tradeoff(F(-1, 2), F(0), F(2), F(1)),
        "waterbed_integrator": waterbed(vec("1 -1"), [0], F(0)),
        "waterbed_flat_peak": waterbed(flat, [0], F(0)),
        "waterbed_double_integrator": waterbed(vec("1 -2 1"), [0], F(0)),
        "waterbed_two_points": waterbed(vec("1 0 1"), [1, 3], F(0)),
        "waterbed_mild": waterbed(vec("1 -1/2"), [0], F(1, 2)),
        "undershoot_first_order": undershoot(mat("1/2"), vec("1"), vec("3/2"), F(-1), F(2), 0),
        "undershoot_delay_line": undershoot(mat("0 0; 1 0"), vec("1 0"), vec("-1 2"), F(0), F(2), 1),
        "undershoot_later": undershoot(mat("0 0; 1 0"), vec("1 0"), vec("-5 6"), F(1), F(2), 1),
        "undershoot_slow": undershoot(mat("9/10"), vec("1"), vec("3/10"), F(-1), F(6, 5), 0),
        "first_move_one": cert("firstMove", gain=F(-1), zeros=vec("2"), wrongWay=True),
        "first_move_two": cert("firstMove", gain=F(1), zeros=vec("2 3"), wrongWay=False),
        "first_move_three": cert("firstMove", gain=F(1, 2), zeros=vec("3/2 2 11/10"), wrongWay=True),
        "first_move_none": cert("firstMove", gain=F(5), zeros=[], wrongWay=False),
        "delay_none_inside": cert("delay", plant=F(1), gain=F(19, 10), delay=0, stable=True),
        "delay_none_limit": cert("delay", plant=F(1), gain=F(2), delay=0, stable=False),
        "delay_one_inside": cert("delay", plant=F(1), gain=F(9, 10), delay=1, stable=True),
        "delay_one_limit": cert("delay", plant=F(1), gain=F(1), delay=1, stable=False),
        "delay_two_below": cert("delay", plant=F(1), gain=F(144, 233), delay=2, stable=True),
        "delay_two_above": cert("delay", plant=F(1), gain=F(89, 144), delay=2, stable=False),
        "delay_two_limit": cert("delay", plant=F(5, 6), gain=F(2, 3), delay=2, stable=False),
        "delay_helps": cert("delay", plant=F(-1, 2), gain=F(3, 4), delay=1, stable=True),
        "small_gain_lags": cert("smallGain", first=vec("1/2 1 1/2 0"), second=vec("1/3 1 1/2 0"), firstStorage=F(1, 2),
                                secondStorage=F(3, 8), firstGain=F(1), secondGain=F(3, 4)),
        "small_gain_direct": cert("smallGain", first=vec("1/2 1 1/6 1/6"), second=vec("0 0 0 -3/2"), firstStorage=F(1, 12),
                                  secondStorage=F(0), firstGain=F(1, 2), secondGain=F(3, 2)),
        "small_gain_silent": cert("smallGain", first=vec("1/2 1 0 0"), second=vec("0 0 0 1000"), firstStorage=F(0),
                                  secondStorage=F(0), firstGain=F(0), secondGain=F(1000)),
        "passive_unit": cert("passive", first=vec("1/2 1 1 1"), second=vec("1/2 1 1 1"), firstStorage=F(1),
                             secondStorage=F(1), loss=F(3, 4)),
        "passive_large": cert("passive", first=vec("1/2 1 1000 1000"), second=vec("1/2 1 1000 1000"), firstStorage=F(1000),
                              secondStorage=F(1000), loss=F(3, 4)),
        "passive_all_lost": cert("passive", first=vec("0 1 0 2"), second=vec("0 1 0 2"), firstStorage=F(1),
                                 secondStorage=F(1), loss=F(1)),
        "passive_mixed": cert("passive", first=vec("1/2 1 1 2"), second=vec("1/2 1 3 3"), firstStorage=F(1, 2),
                              secondStorage=F(3), loss=F(1, 2)),
        "observer_scalar": loop_cert("observer", mat("2"), mat("1"), mat("1"), mat("3/2"), mat("5/3")),
        "observer_double_integrator": loop_cert("observer", mat("1 1; 0 1"), mat("0; 1"), mat("1 0"), mat("1/4 1"), mat("1; 1/4")),
        "observer_two_channels": loop_cert("observer", mat("2 1; 0 3"), mat("1 0; 0 1"), mat("1 0; 0 1"),
                                           mat("3/2 1; 0 3"), mat("2 1; 0 5/2")),
        "saturation_stable_plant": loop_cert("saturation", *spring, limit=F(1), cycle=[[s, s] for s in circle]),
        "saturation_two_cycle": loop_cert("saturation", *minus, limit=F(1), cycle=[[vec("1"), vec("1")], [vec("-1"), vec("-1")]]),
        "saturation_stuck": loop_cert("saturation", *plus, limit=F(1), cycle=[[vec("1"), vec("1")]]),
        "runaway_double": cert("runaway", plant=F(2), limit=F(1), start=F(3, 2)),
        "runaway_slow": cert("runaway", plant=F(101, 100), limit=F(1), start=F(1001, 10)),
    }


# ---------------------------------------------------------------- one or more faults on purpose
def change(base, *edits):
    """A copy with new values at the given places, written as "field.0.1"."""
    c = copy.deepcopy(base)
    for place, value in edits:
        *path, last = [int(p) if p.isdigit() else p for p in place.split(".")]
        spot = c
        for p in path:
            spot = spot[p]
        spot[last] = enc(value)
    return c


def tampered(g):
    """Changed certificates with the faults that a reader of the definitions expects, in order."""
    out = {}

    def add(base, faults, *edits):
        kind = g[base]["kind"]
        number = sum(1 for name in out if name.startswith(kind + "_"))
        out[f"{kind}_{number + 1:02}"] = (change(g[base], *edits), faults.split())

    add("reach_double_integrator", "notInverse", ("inverse.0.0", F(2)))
    add("reach_two_inputs", "notInverse", ("B", mat("1 1; 1 1")))
    add("untouched_growing", "zeroVector", ("vector", vec("0 0")))
    add("untouched_growing", "notEigen", ("factor", F(3)))
    add("untouched_growing", "inputTouches", ("B", mat("1; 1")))
    add("untouched_filter_first", "notEigen inputTouches", ("vector", vec("1 1")))
    p = "cancelled_plant_first"
    add(p, "stateMismatch", ("smallA", mat("1/3")))
    add(p, "inputMismatch", ("smallB", mat("1")))
    add(p, "outputMismatch", ("C", mat("1 -1")))
    add(p, "formNotPositive", ("form", mat("0")))
    add(p, "formNotPositive rateTooFast", ("form", mat("-1")), ("rate", F(1, 2)))
    add(p, "rateRange", ("rate", F(1)))
    add(p, "rateTooFast", ("rate", F(1, 5)))
    add(p, "zeroVector", ("mode", vec("0 0")))
    add(p, "notEigen", ("factor", F(3)))
    add(p, "notEigen modeSeen", ("mode", vec("1 1")))
    add(p, "modeSeen modeNotGrowing", ("mode", vec("0 1")), ("factor", F(1, 2)))
    add("cancelled_silent", "modeNotGrowing", ("A", mat("0 0; 0 1")), ("factor", F(1)))
    add("cancelled_silent", "stateMismatch modeSeen", ("reduction", mat("1 1")), ("smallB", mat("1")), ("C", mat("1 1")))
    add("energy_two_steps", "targetMissed", ("target", vec("2 2")))
    add("energy_two_steps", "energyMismatch", ("energy", F(1)))
    add("energy_five_steps", "targetMissed energyMismatch", ("steps", 4), ("target", vec("2 0")))
    add("stein_shear", "formNotPositive steinMismatch rateTooFast", ("form.0.0", F(0)))
    add("stein_scalar", "formNotPositive", ("A", mat("2")), ("form", mat("-1/3")))
    add("stein_scalar", "formNotPositive lossNotPositive", ("form", mat("-4/3")), ("loss", mat("-1")))
    add("stein_shear", "lossNotPositive steinMismatch rateTooFast", ("loss", mat("1 0; 0 0")), ("rate", F(1)))
    add("stein_shear", "steinMismatch", ("loss.0.1", F(1, 2)))
    add("stein_shear", "rateRange", ("rate", F(0)))
    add("stein_shear", "rateRange rateTooFast", ("rate", F(2)))
    add("stein_shear", "rateTooFast", ("rate", F(1)))
    add("schur_shear", "verdictMismatch", ("stable", False))
    add("schur_unit_root", "verdictMismatch", ("stable", True))
    add("hurwitz_spiral", "verdictMismatch", ("stable", False))
    add("hurwitz_undamped", "verdictMismatch", ("stable", True))
    add("cayley_scalar", "formNotPositive", ("A", mat("1")), ("form", mat("-1/2")), ("step", mat("3")))
    add("cayley_scalar", "lossNotPositive", ("A", mat("0")), ("form", mat("1")), ("loss", mat("0")), ("step", mat("1")))
    add("cayley_scalar", "formNotPositive lossNotPositive", ("form", mat("-1/20")), ("loss", mat("-1")))
    add("cayley_scalar", "formNotPositive lyapunovMismatch", ("form", mat("0")))
    add("cayley_spiral", "lossNotPositive lyapunovMismatch", ("loss.0.0", F(-1)))
    add("cayley_spiral", "lyapunovMismatch", ("form.0.0", F(1)))
    add("cayley_scalar", "stepNotPositive", ("length", F(0)), ("step", mat("1")))
    add("cayley_scalar", "stepNotPositive", ("length", F(-1, 10)), ("step", mat("3")))
    add("cayley_spiral", "cayleyMismatch", ("length", F(1, 3)))
    add("euler_no_turn", "dampingNotPositive", ("decay", F(-1)), ("regime", "grows"))
    add("euler_no_turn", "dampingNotPositive", ("decay", F(0)), ("regime", "grows"))
    add("euler_short", "stepNotPositive", ("length", F(-1)))
    add("euler_short", "stepNotPositive", ("length", F(0)))
    add("euler_short", "regimeMismatch", ("regime", "keeps"))
    add("euler_limit", "regimeMismatch", ("length", F(39, 100)))
    s = "switching_shears"
    add(s, "firstNotStable", ("firstForm", eye(2)))
    add(s, "secondNotStable", ("secondForm", mat("0 0; 0 0")))
    add(s, "zeroVector", ("vector", vec("0 0")))
    add(s, "notEigen", ("vector", vec("1 0")))
    add(s, "notEigen modeNotGrowing", ("factor", F(1)))
    add(s, "modeNotGrowing", ("vector", vec("1 -3")), ("factor", F(1, 36)))
    c = "common_turns"
    add(c, "formNotPositive", ("form", mat("0 0; 0 0")))
    add(c, "formNotPositive modeNotContracting", ("form.1.1", F(-1)))
    add(c, "rateRange", ("rate", F(1)))
    add(c, "rateRange modeNotContracting", ("rate", F(-1)))
    add(c, "modeNotContracting", ("rate", F(1, 5)))
    add(c, "modeNotContracting", ("modes.1", mat("1 0; 0 0")))
    d = "dwell_shears"
    add(d, "formNotPositive", ("forms", [mat("0 0; 0 0"), mat("0 0; 0 0")]))
    add("dwell_scalar", "rateRange stayTooShort", ("rate", F(2)))
    add("dwell_scalar", "stayTooShort", ("rate", F(1)))
    add("dwell_scalar", "formNotPositive", ("forms", [mat("0"), mat("0")]), ("jump", F(0)))
    add("dwell_scalar", "stayTooShort", ("jump", F(4)))
    add("dwell_scalar", "formNotPositive rateRange", ("forms", [mat("0"), mat("0")]), ("rate", F(2)), ("jump", F(1, 4)))
    add(d, "modeNotContracting", ("rate", F(2, 5)))
    add(d, "jumpTooSmall", ("jump", F(19)))
    add(d, "stayTooShort", ("stay", 3))
    t = "tradeoff_three_four_five"
    add(t, "sensitivityMismatch complementMismatch", ("sensitivity.0", F(1, 2)))
    add("tradeoff_half", "sensitivityMismatch", ("loop", vec("0 0")), ("sensitivity", vec("1/2 0")), ("complement", vec("0 0")))
    add(t, "complementMismatch", ("complement", vec("0 3/5")))
    add(t, "boundNegative", ("first", F(-4, 5)))
    add("tradeoff_no_feedback", "sensitivityMismatch", ("sensitivity", vec("0 0")), ("first", F(0)))
    add(t, "firstBoundExceeded", ("first", F(3, 5)))
    add(t, "secondBoundExceeded", ("second", F(2, 5)))
    w = "waterbed_integrator"
    add(w, "firstNotOne", ("samples", vec("2 -2")), ("peakSquare", F(16)))
    add(w, "tooManySamples", ("samples", vec("1 0 0 0 -1")), ("peakAt", 1), ("peakSquare", F(0)))
    add(w, "levelNegative", ("level", F(-1)))
    add(w, "bandNotQuiet", ("band", [0, 1]), ("level", F(1)), ("forced", F(1)))
    add(w, "peakInBand peakMismatch", ("peakAt", 0))
    add(w, "peakInBand", ("peakAt", 6))
    add(w, "peakMismatch", ("peakSquare", F(5)))
    add(w, "peakMismatch", ("peakAt", 1), ("peakSquare", F(2)))
    add(w, "peakNotForced", ("forced", F(3, 2)))
    add(w, "peakNotForced", ("forced", F(-1)))
    u = "undershoot_first_order"
    add(u, "firstNotStable", ("form", mat("0")))
    add(u, "zeroMismatch", ("zero", F(3)))
    add("undershoot_delay_line", "zeroNotBeyondOne", ("output", vec("9/4 -1/2")), ("direct", F(-1)), ("zero", F(1, 4)),
        ("zeroState", vec("4 16")), ("time", 0))
    add(u, "zeroNotBeyondOne stepNotNegative", ("output", vec("1/4")), ("direct", F(1)), ("zero", F(1, 4)), ("zeroState", vec("-4")))
    add(u, "zeroMismatch", ("zeroState", vec("1")))
    add(u, "steadyMismatch", ("steady", vec("3")))
    add(u, "finalNotPositive", ("output", vec("-3/2")), ("direct", F(1)), ("time", 2))
    add(u, "zeroNotBeyondOne finalNotPositive", ("output", vec("1/2")), ("zero", F(1)), ("zeroState", vec("2")))
    add(u, "stepNotNegative", ("time", 1))
    m = "first_move_one"
    add(m, "gainZero", ("gain", F(0)))
    add(m, "zeroNotBeyondOne", ("zeros", vec("1")))
    add(m, "verdictMismatch", ("wrongWay", False))
    add("first_move_two", "zeroNotBeyondOne verdictMismatch", ("zeros", vec("2 1/2")), ("wrongWay", True))
    add("delay_two_below", "delayNotCovered", ("delay", 3))
    add("delay_two_below", "verdictMismatch", ("stable", False))
    add("delay_one_limit", "verdictMismatch", ("stable", True))
    add("delay_none_inside", "verdictMismatch", ("gain", F(0)))
    b = "small_gain_lags"
    add("small_gain_direct", "storageNegative secondGainExceeded", ("secondStorage", F(-1)))
    add("small_gain_direct", "storageNegative", ("second", vec("1 0 0 1")), ("secondStorage", F(-1)))
    add(b, "gainNegative", ("firstGain", F(-1)))
    add(b, "firstGainExceeded", ("firstGain", F(9, 10)))
    add(b, "secondGainExceeded", ("secondStorage", F(1)))
    add(b, "productNotSmall", ("secondGain", F(1)), ("secondStorage", F(3, 8)))
    q = "passive_unit"
    add(q, "storageNotPositive firstNotPassive", ("firstStorage", F(0)))
    add(q, "storageNotPositive", ("firstStorage", F(0)), ("first", vec("1/2 1 0 3")))
    add(q, "lossRange", ("loss", F(0)))
    add(q, "lossRange firstNotPassive secondNotPassive", ("loss", F(2)))
    add(q, "firstNotPassive", ("first.3", F(9, 10)))
    add(q, "secondNotPassive", ("second.2", F(-1)), ("second.3", F(3)))
    add(q, "productNotLarge", ("first", vec("1/2 1 1/9 1/9")), ("firstStorage", F(1, 9)))
    o = "observer_double_integrator"
    add(o, "controllerNotStable", ("K", mat("0 0")))
    add(o, "observerNotStable", ("observerForm", eye(2)))
    add(o, "controllerNotStable observerNotStable", ("A.0.0", F(3)))
    r = "saturation_stable_plant"
    add(r, "controllerNotStable", ("controllerForm", eye(2)))
    add(r, "observerNotStable", ("observerForm", eye(2)))
    add(r, "limitNotPositive cycleBroken", ("limit", F(-1)))
    add("saturation_stuck", "limitNotPositive startZero", ("limit", F(0)), ("cycle", [[vec("0"), vec("0")]]))
    add(r, "cycleBroken", ("cycle.2.1", vec("-2 3")))
    add("saturation_two_cycle", "cycleBroken", ("cycle", [[vec("1"), vec("1")]]))
    add("saturation_two_cycle", "startZero", ("cycle", [[vec("0"), vec("0")]]))
    add("saturation_stuck", "limitNotPositive", ("A", mat("1")), ("K", mat("1")), ("L", mat("1")), ("limit", F(0)))
    a = "runaway_double"
    add(a, "plantNotGrowing startInside", ("plant", F(1)))
    add(a, "plantNotGrowing", ("plant", F(0)), ("start", F(-2)))
    add(a, "limitNotPositive", ("limit", F(0)))
    add(a, "startInside", ("start", F(1)))
    return out


# ---------------------------------------------------------------- texts that do not fit the format
def malformed(g):
    def swap(name, old, new):
        text = json.dumps(g[name])
        require(old in text, f"{old} is not in {name}")
        return text.replace(old, new, 1)

    delay, wave, gains = "delay_two_below", "waterbed_integrator", "small_gain_lags"
    long, longer = "9" * 60, "1" + "0" * 60
    return {
        "empty": ("", "notJson"),
        "cut_off": (json.dumps(g[delay])[:-1], "notJson"),
        "deep_nesting": ("[" * 100000, "notJson"),
        "list": ("[]", "notObject"),
        "number": ("1", "notObject"),
        "null": ("null", "notObject"),
        "no_kind": ('{"plant": 1}', "unknownKind"),
        "kind_is_number": ('{"kind": 3}', "unknownKind"),
        "kind_is_fraction": ('{"kind": "1/2"}', "unknownKind"),
        "kind_with_capital": (swap(delay, '"delay", ', '"Delay", '), "unknownKind"),
        "field_missing": (swap(delay, ', "stable": true', ""), "missingField"),
        "field_added": (swap(delay, '"stable": true', '"stable": true, "note": 1'), "unknownField"),
        "field_renamed": (swap(delay, '"gain"', '"Gain"'), "missingField"),
        "key_twice": (swap(delay, '"stable": true', '"stable": false, "stable": true'), "duplicateKey"),
        "kind_twice": (swap(delay, '"stable": true', '"stable": true, "kind": "delay"'), "duplicateKey"),
        "key_twice_inside": ('{"kind": "delay", "x": {"a": 1, "a": 2}}', "duplicateKey"),
        "decimal": (swap(delay, '"plant": 1', '"plant": 1.0'), "floatNumber"),
        "exponent": (swap(delay, '"plant": 1', '"plant": 1e0'), "floatNumber"),
        "not_a_number": (swap(delay, '"plant": 1', '"plant": NaN'), "floatNumber"),
        "infinite": (swap(delay, '"plant": 1', '"plant": -Infinity'), "floatNumber"),
        "decimal_before_key_twice": ('{"kind": "delay", "kind": 0.5}', "floatNumber"),
        "decimal_in_unknown_kind": ('{"kind": "nothing", "x": [[0.5]]}', "floatNumber"),
        "not_reduced": (swap(delay, "144/233", "288/466"), "notReduced"),
        "whole_as_fraction": (swap(delay, '"plant": 1', '"plant": "1/1"'), "notReduced"),
        "zero_as_fraction": (swap(delay, '"plant": 1', '"plant": "0/5"'), "notReduced"),
        "minus_zero_as_fraction": (swap(delay, '"plant": 1', '"plant": "-0/5"'), "notReduced"),
        "zero_denominator": (swap(delay, "144/233", "1/0"), "badRational"),
        "minus_in_denominator": (swap(delay, "144/233", "1/-2"), "badRational"),
        "space_in_fraction": (swap(delay, "144/233", "144 /233"), "badRational"),
        "leading_zero": (swap(delay, "144/233", "0144/233"), "badRational"),
        "other_digits": (swap(delay, "144/233", "\u0661/2"), "badRational"),
        "integer_as_text": (swap(delay, '"plant": 1', '"plant": "1"'), "badRational"),
        "boolean_as_number": (swap(delay, '"plant": 1', '"plant": true'), "badRational"),
        "null_as_number": (swap(delay, '"plant": 1', '"plant": null'), "badRational"),
        "number_with_61_digits": (swap(delay, '"plant": 1', f'"plant": {longer}'), "tooLarge"),
        "fraction_with_61_digits": (swap(delay, "144/233", f"1/{longer}"), "tooLarge"),
        "number_with_10000_digits": (swap(delay, '"plant": 1', '"plant": ' + "7" * 10000), "tooLarge"),
        "number_with_60_digits_unknown": ('{"kind": %s}' % long, "unknownKind"),
        "negative_delay": (swap(delay, '"delay": 2', '"delay": -1'), "badNatural"),
        "delay_as_fraction": (swap(delay, '"delay": 2', '"delay": "1/2"'), "badNatural"),
        "delay_as_boolean": (swap(delay, '"delay": 2', '"delay": true'), "badNatural"),
        "delay_of_65": (swap(delay, '"delay": 2', '"delay": 65'), "tooLarge"),
        "number_as_boolean": (swap(delay, '"stable": true', '"stable": 1'), "badBoolean"),
        "text_as_boolean": (swap(delay, '"stable": true', '"stable": "true"'), "badBoolean"),
        "unknown_regime": (swap("euler_short", '"decays"', '"shrinks"'), "unknownWord"),
        "regime_as_list": (swap("euler_short", '"decays"', '["decays"]'), "unknownWord"),
        "matrix_not_square": (json.dumps(change(g["stein_shear"], ("A", mat("1 0 0; 0 1 0")))), "badShape"),
        "matrix_empty": (json.dumps(change(g["stein_shear"], ("A", []))), "badShape"),
        "matrix_ragged": (json.dumps(change(g["stein_shear"], ("form", [vec("1 0"), vec("1")]))), "badShape"),
        "matrix_as_list": (json.dumps(change(g["stein_shear"], ("A", vec("1 0")))), "badShape"),
        "matrix_as_number": (json.dumps(change(g["stein_shear"], ("A", 1))), "badShape"),
        "input_without_columns": (json.dumps(change(g["reach_scalar"], ("B", [[]]))), "badShape"),
        "output_without_rows": (json.dumps(change(g["observer_scalar"], ("C", []))), "badShape"),
        "vector_too_long": (json.dumps(change(g["switching_shears"], ("vector", vec("3 1 0")))), "badShape"),
        "planar_only": (json.dumps(change(g["schur_shear"], ("A", eye(3)))), "badShape"),
        "no_modes": (json.dumps(change(g["common_turns"], ("modes", []))), "badShape"),
        "size_zero": (json.dumps(change(g["dwell_scalar"], ("size", 0))), "badShape"),
        "forms_missing": (json.dumps(change(g["dwell_scalar"], ("forms", [mat("1")]))), "badShape"),
        "block_of_three": (json.dumps(change(g[gains], ("first", vec("1 1 1")))), "badShape"),
        "complex_of_three": (json.dumps(change(g["tradeoff_half"], ("loop", vec("1 0 0")))), "badShape"),
        "cycle_empty": (json.dumps(change(g["saturation_stuck"], ("cycle", []))), "badShape"),
        "cycle_without_estimate": (json.dumps(change(g["saturation_stuck"], ("cycle", [[vec("1")]]))), "badShape"),
        "band_as_number": (json.dumps(change(g[wave], ("band", 0))), "badShape"),
        "band_with_fraction": (json.dumps(change(g[wave], ("band", [F(1, 2)]))), "badNatural"),
        "too_many_items": (json.dumps(change(g[wave], ("samples", [1] * 41))), "tooLarge"),
    }


# ---------------------------------------------------------------- Lean text
def lean_raw(x):
    """Parsed data as a term of the Lean type `Raw`."""
    if x is None:
        return ".null"
    if isinstance(x, bool):
        return f".bool {str(x).lower()}"
    if isinstance(x, int):
        return f".int {x}" if x >= 0 else f".int ({x})"
    if isinstance(x, CK.Ratio):
        return f".frac {x.p} {x.q}" if x.p >= 0 else f".frac ({x.p}) {x.q}"
    if isinstance(x, str):
        return f".text {json.dumps(x, ensure_ascii=False)}"
    if isinstance(x, CK.Decimal):
        return ".decimal"
    if isinstance(x, list):
        return ".list [" + ", ".join(map(lean_raw, x)) + "]"
    if isinstance(x, CK.Object):
        return ".obj [" + ", ".join(f"({json.dumps(k)}, {lean_raw(v)})" for k, v in x.pairs) + "]"
    raise TypeError(type(x).__name__)


def lean_verdict(answer):
    result, detail = answer
    if result == "accepted":
        return ".accepted"
    if result == "rejected":
        return ".rejected [" + ", ".join("." + t for t in detail) + "]"
    return f".refused .{detail}"


def wrapped(text, first, rest, width=118):
    """Break a term at spaces that follow a comma."""
    lines, line = [], first
    for word in re.split(r"(?<=,) ", text):
        if len(line) + len(word) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = rest
        line += word + " "
    return "\n".join(lines + [line.rstrip()])


HEAD = "/-\nWritten by python/test_control_waterbed.py. Do not edit by hand.\n-/\nnamespace ControlWaterbed.Suite\nopen Raw\n"


def lean_entry(name, text, answer):
    raw = lean_raw(CK.parse(text))
    return (f"def {name} : Raw :=\n{wrapped(raw, '  ', '    ')}\n\n"
            f"theorem {name}_verdict : verdict {name} = {lean_verdict(answer)} := by decide +kernel\n")


def lean_suite(good, bad, broken):
    """The suite: file name to content."""
    files = {}
    parts = {name: [] for name in PILLARS}
    pillar = {kind: name for name, kinds in PILLARS.items() for kind in kinds}
    for name, c in good.items():
        parts[pillar[c["kind"]]].append(lean_entry(f"good_{name}", json.dumps(c), ("accepted", None)))
    for name, (c, faults) in bad.items():
        parts[pillar[c["kind"]]].append(lean_entry(f"bad_{name}", json.dumps(c), ("rejected", faults)))
    for name, entries in parts.items():
        files[f"Suite/{name}.lean"] = "import ControlWaterbed.Reader\n" + HEAD + "\n" + "\n".join(entries) + "\nend ControlWaterbed.Suite\n"
    refused = [lean_entry(f"odd_{name}", text, ("refused", why)) for name, (text, why) in broken.items() if in_lean(text)]
    files["Suite/Refused.lean"] = "import ControlWaterbed.Reader\n" + HEAD + "\n" + "\n".join(refused) + "\nend ControlWaterbed.Suite\n"

    def listed(title, about, names):
        body = wrapped(", ".join(names), "  [", "   ")
        return f"/-- {about} -/\ndef {title} : List Raw :=\n{body}]\n"

    def proof(names):
        """One step for each item; the empty list closes the proof."""
        return "\n".join(f"  refine List.forall_mem_cons.2 ⟨⟨_, {n}_verdict⟩, ?_⟩" for n in names) + "\n  exact fun _ h => nomatch h"

    goods, bads = [f"good_{n}" for n in good], [f"bad_{n}" for n in bad]
    odds = [f"odd_{n}" for n, (text, _) in broken.items() if in_lean(text)]
    accepted = "\n".join(f"  refine List.forall_mem_cons.2 ⟨accepted_claim {n}_verdict, ?_⟩" for n in goods) + "\n  exact fun _ h => nomatch h"
    imports = "".join(f"import ControlWaterbed.Suite.{n}\n" for n in [*PILLARS, "Refused"])
    files["CertificateSuite.lean"] = (
        imports + HEAD + "\n"
        + listed("genuine", "All genuine inputs.", goods) + "\n"
        + listed("tampered", "All inputs with a fault.", bads) + "\n"
        + listed("malformed", "All inputs that do not fit the format.", odds) + "\n"
        + f"/-- **Every genuine input proves its claim.** There are {len(goods)} of them. -/\n"
        + f"theorem genuine_claims : ∀ x ∈ genuine, ∃ c, x.certificate = .ok c ∧ c.Claim := by\n{accepted}\n\n"
        + f"/-- Every one of the {len(bads)} tampered inputs is rejected with a list of faults. -/\n"
        + f"theorem tampered_rejected : ∀ x ∈ tampered, ∃ tags, x.verdict = .rejected tags := by\n{proof(bads)}\n\n"
        + f"/-- Every one of the {len(odds)} malformed inputs is refused with a reason. -/\n"
        + f"theorem malformed_refused : ∀ x ∈ malformed, ∃ why, x.verdict = .refused why := by\n{proof(odds)}\n\n"
        + "end ControlWaterbed.Suite\n")
    return files


def in_lean(text):
    """Texts that are JSON with numbers of a reasonable size have a counterpart in Lean."""
    return CK.verdict(text) != ("refused", "notJson") and len(text) < 5000


# ---------------------------------------------------------------- random changes
def spots(x, path=()):
    """All places inside a certificate except the kind."""
    items = x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else ()
    for k, v in items:
        if path or k != "kind":
            yield path + (k,)
            yield from spots(v, path + (k,))


def mutate(c, rng):
    """One random change that keeps the JSON syntax."""
    c = copy.deepcopy(c)
    places = list(spots(c))
    leaves = []
    for p in places:
        v = c
        for k in p:
            v = v[k]
        if not isinstance(v, (list, dict)):
            leaves.append((p, v))
    place, old = rng.choice(leaves) if leaves and rng.random() < 0.9 else (rng.choice(places), None)
    spot = c
    for k in place[:-1]:
        spot = spot[k]
    last = place[-1]
    if old is None:
        action = rng.choice(["drop", "null", "wrap", "twice"])
        if action == "drop":
            del spot[last]
        elif action == "null":
            spot[last] = None
        elif action == "wrap":
            spot[last] = [spot[last]]
        elif isinstance(spot, list):
            spot.insert(last, copy.deepcopy(spot[last]))
        else:
            spot[str(last) + "2"] = copy.deepcopy(spot[last])
    elif isinstance(old, bool):
        spot[last] = rng.choice([not old, not old, not old, int(old)])
    elif isinstance(old, str) and "/" not in old:
        spot[last] = rng.choice(["decays", "keeps", "grows", "stays"])
    else:
        x = F(old)
        near = [x + 1, x - 1, -x, 2 * x, x / 2, F(0), F(1), x + F(1, 10), x - F(1, 10), x + F(1, 1000), 1 / x if x else F(3)]
        if isinstance(old, int) and last in ("steps", "stay", "time", "delay", "size", "peakAt") or place[0] == "band":
            near = [x + 1, x - 1, x + 2, F(0), F(1), F(3)]
        spot[last] = enc(rng.choice(near))
        if rng.random() < 0.03:
            spot[last] = rng.choice(["2/4", "1/0", "x", True, None])
    return c


def mutants(good):
    """1200 different changes of genuine certificates, the same ones in every run. Kinds take turns."""
    rng = random.Random(SEED)
    by_kind = {}
    for c in good.values():
        by_kind.setdefault(c["kind"], []).append(c)
    seen = {json.dumps(c) for c in good.values()}
    out = []
    for kind in itertools.cycle(by_kind):
        if len(out) == MUTANTS:
            return out
        for _ in range(50):
            c = mutate(rng.choice(by_kind[kind]), rng)
            if rng.random() < 0.15:
                c = mutate(c, rng)
            text = json.dumps(c)
            if text not in seen:
                seen.add(text)
                out.append(text)
                break


def lean_mutants(part, good):
    """A Lean file in which the kernel confirms every fourth answer."""
    texts = mutants(good)[part - 1::PARTS]
    lines = ["import ControlWaterbed.Reader", "set_option format.width 100000", "namespace ControlWaterbed.Raw", ""]
    size = 25
    count = 0
    for start in range(0, len(texts), size):
        group = texts[start:start + size]
        name = f"mutants_{part}_{start // size}"
        lines.append(f"theorem {name} : [")
        lines.append(",\n".join("    " + lean_raw(CK.parse(t)) for t in group) + "].map verdict = [")
        lines.append(",\n".join("    " + lean_verdict(CK.verdict(t)) for t in group) + "] := by decide +kernel")
        lines += [f"#print axioms {name}", ""]
        count += len(group)
    lines.append("end ControlWaterbed.Raw")
    lines.append(f"-- comparisons {count}")
    return "\n".join(lines)


# ---------------------------------------------------------------- the theorems on small cases
def shrinks(A, rounds=9):
    """Is |A^(2^j)|^2 below 1/2 for some j? For the matrices used here this decides stability."""
    M = A
    for _ in range(rounds):
        if 2 * sum(v * v for r in M for v in r) < 1:
            return True
        M = mul(M, M)
        if max(abs(v) for r in M for v in r) > 10 ** 6:
            return False
    return False


def scan_linear(rng):
    n = Counter()
    small = (-1, 0, 1)
    for a in itertools.product(small, repeat=4):
        A = [[F(a[0]), F(a[1])], [F(a[2]), F(a[3])]]
        for b in itertools.product(small, repeat=2):
            B = column([F(v) for v in b])
            seen = []
            for k in range(2):
                seen += mul(tr(B), power(tr(A), k))
            full = rank(controllability(A, B)) == 2
            require(full == (rank(seen) == 2), "duality")
            require(rank(controllability(A, B, 4)) == rank(controllability(A, B)), "n steps are enough")
            n["duality"] += 2
    A, B = mat("1 1; 0 1"), mat("0; 1")
    for steps in (3, 4, 5):
        c = energy(A, B, steps, vec("0 0"), vec("1 0"))
        h = [F(v) for v in c["multiplier"]]
        best = [mul([h], power(A, steps - 1 - k), B)[0][0] for k in range(steps)]
        require(sum(u * u for u in best) == F(c["energy"]), "value of the least energy")
        for d in itertools.product(small, repeat=steps - 2):
            # an input with two free entries set so that the endpoint stays the same
            v = [F(x) for x in d]
            s0, s1 = sum(v), sum(k * x for k, x in enumerate(v))
            v += [s1 - (steps - 1) * s0, (steps - 2) * s0 - s1]
            u = [a + b for a, b in zip(best, v)]
            x = vec("0 0")
            for w in u:
                x = [x[0] + x[1], x[1] + w]
            require(x == vec("1 0"), "endpoint")
            require(sum(w * w for w in u) == F(c["energy"]) + sum(w * w for w in v), "orthogonal split")
            n["energy"] += 2
    return n


def scan_stability(rng):
    n = Counter()
    halves = [F(k, 2) for k in range(-3, 4)]
    for a in itertools.product(halves, repeat=4):
        if rng.random() < 0.4:
            A = [list(a[:2]), list(a[2:])]
            answer = CK.judge(CK.parse(json.dumps(cert("schur", A=A, stable=True))))[0] == "accepted"
            require(answer == shrinks(A), f"Schur-Cohn {enc(A)}")
            n["schur"] += 1
    for a in itertools.product((-2, -1, 0, 1, 2), repeat=4):
        A = [[F(a[0]), F(a[1])], [F(a[2]), F(a[3])]]
        hurwitz = CK.judge(CK.parse(json.dumps(cert("hurwitz", A=A, stable=True))))[0] == "accepted"
        for h in (F(1, 2), F(3)):
            M = lin(1, eye(2), -h / 2, A)
            if M[0][0] * M[1][1] == M[0][1] * M[1][0]:
                require(not hurwitz, "the Cayley step exists")
                continue
            D = solve(M, lin(1, eye(2), h / 2, A))
            t, d = D[0][0] + D[1][1], D[0][0] * D[1][1] - D[0][1] * D[1][0]
            require(hurwitz == (abs(t) < 1 + d and d < 1), "Cayley equivalence")
            n["cayley"] += 1
    folds = [mat("3/4 0; 3/4 0"), mat("0 3/4; 0 -3/4")]
    for word in itertools.product((0, 1), repeat=8):
        M = eye(2)
        for w in word:
            M = mul(folds[w], M)
        require(all(abs(v) <= F(3, 4) ** 8 for r in M for v in r), "folds")
        n["switching"] += 1
    A1, A2 = SHEAR, tr(SHEAR)
    for i, j in itertools.product(range(4, 9), repeat=2):
        require(shrinks(mul(power(A1, i), power(A2, j))), "stays of at least 4 steps")
        n["switching"] += 1
    for i in (1, 2, 3):
        M = mul(power(A1, i), power(A2, i))
        require(M[0][0] + M[1][1] > 1 + M[0][0] * M[1][1] - M[0][1] * M[1][0], "shorter stays")
        n["switching"] += 1
    return n


def scan_feedback(rng):
    n = Counter()
    values = [F(k, 2) for k in range(-3, 4)]
    for rest in itertools.product(values, repeat=3):
        s = [F(1), *rest]
        squares = [grid_square(s, k) for k in range(4)]
        require(sum(squares) == 4 * sum(v * v for v in s), "Parseval")
        require((max(squares) > 1) == any(rest), "some frequency is amplified")
        # |S| <= 1 at the first frequency forces 4/3 (1 - ...) elsewhere, tested through squares at level 1/2
        if squares[0] <= F(1, 4):
            require(max(squares[1:]) >= F(7, 6) ** 2, "waterbed bound")
            n["waterbed"] += 1
        n["waterbed"] += 2
    zeros = [F(11, 10), F(3, 2), F(2), F(5)]
    for count in (1, 2, 3):
        for zs in itertools.combinations_with_replacement(zeros, count):
            h = [F(1)]
            for z in zs:
                h = [a - z * b for a, b in zip(h + [F(0)], [F(0)] + h)]
            steps = list(itertools.accumulate(h))
            require(min(steps) < 0 < max(steps), "both signs")
            require((steps[-1] < 0) == (count % 2 == 1), "first move")
            z, final = max(zs), abs(steps[-1])
            down = max([-v if steps[-1] > 0 else v for v in steps] + [F(0)])
            require(down * (z ** count - 1) >= final, "price of settling fast")
            n["zeros"] += 3
    return n


def companion(a, K, d):
    return [[a - K]] if d == 0 else [[F(0), F(1)], [-K, a]] if d == 1 else [[F(0), F(1), F(0)], [F(0), F(0), F(1)], [-K, F(0), a]]


def scan_loops(rng):
    n = Counter()
    for d in (0, 1, 2):
        for a in range(-6, 7):
            for K in range(-8, 9):
                a4, K4 = F(a, 4), F(K, 4)
                answer = CK.judge(CK.parse(json.dumps(cert("delay", plant=a4, gain=K4, delay=d, stable=True))))[0]
                require((answer == "accepted") == shrinks(companion(a4, K4, d)), f"delay {d} {a4} {K4}")
                n["delay"] += 1
    for start in range(-24, 25):
        x = F(start, 16)
        for _ in range(40):
            x = 2 * x + max(F(-1), min(F(1), -2 * x))
        require((x == 0) == (abs(start) < 16), "basin of the saturated loop")
        n["saturation"] += 1
    for _ in range(40):
        p, r = F(rng.randint(1, 50)), F(rng.randint(1, 50))
        x, y = F(rng.randint(-9, 9)), F(rng.randint(-9, 9))
        stored = p * x * x + r * y * y
        for _ in range(6):
            u = -(r * y + r * p * x) / (1 + p * r)
            v = p * (x + u)
            x, y = x / 2 + u, y / 2 + v
            require(4 * (p * x * x + r * y * y) == stored, "stored energy falls to a quarter")
            stored /= 4
            n["passive"] += 1
    for _ in range(40):
        x, y, spent, given, sign = F(0), F(0), F(0), F(0), rng.choice((1, -1))
        for _ in range(8):
            w = F(rng.randint(-3, 3))
            e = w + sign * y / 2  # the first block has gain 1 and the second has gain 3/4
            spent, given = spent + e * e, given + w * w
            x, y = x / 2 + e, y / 3 + x / 2
            require(spent <= 16 * given, "small gain")
            n["small_gain"] += 1
    for _ in range(30):
        k = rng.choice((1, 2))
        A, B, C, K, L = ([[F(rng.randint(-3, 3), 2) for _ in range(c)] for _ in range(r)]
                         for r, c in ((k, k), (k, 1), (1, k), (1, k), (k, 1)))
        BK, LC = mul(B, K), mul(L, C)
        whole = [a + b for a, b in zip(A, lin(-1, BK))] + [a + b for a, b in zip(LC, lin(1, lin(1, A, -1, BK), -1, LC))]
        for j in range(1, 6):
            traces = [sum(M[i][i] for i in range(len(M))) for M in
                      (power(whole, j), power(lin(1, A, -1, BK), j), power(lin(1, A, -1, LC), j))]
            require(traces[0] == traces[1] + traces[2], "traces of the loop")
            n["separation"] += 1
    return n


# ---------------------------------------------------------------- everything together
def digest(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def declared_pairs():
    """Kinds with their fault tags, read from the Lean definitions."""
    pairs = set()
    for name in PILLARS:
        text = (LEAN / "Checker" / f"{name}.lean").read_text(encoding="utf-8")
        found = {}
        for section in re.findall(r"^namespace (\w+)Cert\n(.*?)^end \1Cert", text, re.M | re.S):
            kind = section[0][0].lower() + section[0][1:]
            body = section[1].split("def faults", 1)[1].split("structure Claim", 1)[0].split("def Claim", 1)[0]
            body = re.split(r"\n(?=theorem|/--)", body)[0]
            tags = {t for group in re.findall(r"\)\)?\s*\.(\w+)|\[\.(\w+)\]", body) for t in group if t}
            tags |= set(re.findall(r"need .*? \.(\w+)(?: \+\+)?$", body, re.M))
            if "toObserverCert.faults" in body:
                tags |= found["observer"]
            found[kind] = tags
            pairs |= {(kind, t) for t in tags}
    return pairs


def bare_asserts():
    return sum(isinstance(node, ast.Assert) for path in (CHECKER, Path(__file__))
               for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))))


def outputs():
    """All files that depend on the certificates, and a summary."""
    good = genuine()
    bad, broken = tampered(good), malformed(good)
    for name, c in good.items():
        answer = CK.verdict(json.dumps(c))
        require(answer == ("accepted", None), f"genuine {name}: {answer}")
    for name, (c, faults) in bad.items():
        answer = CK.verdict(json.dumps(c))
        require(answer == ("rejected", faults), f"tampered {name}: {answer}, expected {faults}")
    for name, (text, why) in broken.items():
        answer = CK.verdict(text)
        require(answer == ("refused", why), f"malformed {name}: {answer}, expected {why}")
    pairs = {(c["kind"], t) for c, faults in bad.values() for t in faults}
    alone = {(c["kind"], faults[0]) for c, faults in bad.values() if len(faults) == 1}
    declared = declared_pairs()
    require(pairs == declared, f"fault tags without a test, or unknown ones: {sorted(pairs ^ declared)}")
    require({c["kind"] for c in good.values()} == set(CK.KINDS), "a kind without a genuine certificate")
    require(bare_asserts() == 0, "bare assert statements")
    answers = [CK.verdict(t) for t in mutants(good)]
    counts = Counter(a for a, _ in answers)
    scans = Counter()
    for scan in (scan_linear, scan_stability, scan_feedback, scan_loops):
        scans += scan(random.Random(SEED))
    data = {"genuine": [{"name": k, "certificate": c} for k, c in good.items()],
            "tampered": [{"name": k, "faults": f, "certificate": c} for k, (c, f) in bad.items()],
            "malformed": [{"name": k, "reason": w, "text": t} for k, (t, w) in broken.items()]}
    files = {CERTIFICATES: json.dumps(data, indent=1) + "\n"}
    files |= {LEAN / name: text for name, text in lean_suite(good, bad, broken).items()}
    summary = {
        "kinds": len(CK.KINDS),
        "genuine_accepted": len(good),
        "tampered_rejected": len(bad),
        "malformed_refused": len(broken),
        "malformed_in_lean": sum(in_lean(t) for t, _ in broken.values()),
        "fault_tags": len({t for _, t in pairs}),
        "kind_tag_pairs": len(pairs),
        "kind_tag_pairs_seen_alone": len(alone),
        "refusal_reasons": len({w for _, w in broken.values()}),
        "random_changes": {"count": len(answers), **{k: counts[k] for k in ("accepted", "rejected", "refused")},
                           "answers_sha256": digest(repr(answers))},
        "scan_checks": dict(sorted(scans.items())),
        "scan_checks_total": sum(scans.values()),
        "bare_asserts": 0,
        "files_sha256": {p.relative_to(HERE.parent).as_posix(): digest(t) for p, t in files.items()},
    }
    return files, summary


def in_all_modes(*arguments):
    """Run a script in the three modes side by side. All outputs must be the same bytes, which are returned too."""
    runs = {" ".join(("python3", *mode)): subprocess.Popen(
        [sys.executable, *mode, *map(str, arguments)], stdout=subprocess.PIPE, stderr=subprocess.PIPE) for mode in MODES}
    results, printed = {}, set()
    for name, process in runs.items():
        out, err = process.communicate()
        printed.add(out)
        results[name] = {"exit": process.returncode, "stdout_sha256": digest(out), "stderr_bytes": len(err)}
        require(process.returncode == 0 and not err, f"{name}: {out.decode()[-500:]}{err.decode()[-1500:]}")
    require(len(printed) == 1, "the modes print different bytes")
    return results, printed.pop()


def main(argv):
    if argv[:1] == ["--mutants"] and len(argv) == 2 and argv[1] in "1234":
        print(lean_mutants(int(argv[1]), genuine()))
        return 0
    if argv == ["--summary"]:
        files, summary = outputs()
        for path, text in files.items():
            require(path.exists() and path.read_text(encoding="utf-8") == text, f"{path.name} differs from the stored file")
        print(json.dumps(summary, indent=1, sort_keys=True))
        return 0
    if argv not in ([], ["--write"]):
        print(__doc__)
        return 2
    if argv:
        for path, text in outputs()[0].items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8")
    checker, _ = in_all_modes(CHECKER, CERTIFICATES)
    harness, printed = in_all_modes(Path(__file__).resolve(), "--summary")
    summary = json.loads(printed)
    receipt = json.dumps({"summary": summary, "checker_modes": checker, "test_modes": harness, "modes_identical": True},
                         indent=1, sort_keys=True) + "\n"
    if argv:
        RECEIPT.write_text(receipt, encoding="utf-8")
    require(RECEIPT.read_text(encoding="utf-8") == receipt, "receipt.json differs from this run")
    print(json.dumps(summary, indent=1, sort_keys=True))
    print("all tests passed; three modes print the same bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
