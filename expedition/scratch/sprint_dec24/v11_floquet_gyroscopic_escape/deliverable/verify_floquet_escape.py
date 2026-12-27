"""Exact verification of the certificate suite and independent re-derivation of what it claims.

Run: python3 -I -B verify_floquet_escape.py
Writes receipt.json next to this file. With --write-lean it first regenerates lean/FloquetEscape/Suite.lean,
the same certificates as Lean data; without it, that file must already match byte for byte.
Every number is a fractions.Fraction or an int. No bare assertion is used, so -O changes nothing.
"""

import hashlib
import importlib.util
import json
import os
import sys
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ck = load("floquet_cert_checker")


class VerificationError(Exception):
    pass


CHECKS = [0]


def check(ok, message):
    if ok is not True:
        raise VerificationError(message)
    CHECKS[0] += 1


def q(s):
    return F(s)


def v(s):
    return tuple(F(x) for x in s.split())


# ---------------------------------------------------------------- the suite

ID2 = v("1 0 1")
MAP_A, MAP_B = v("3/2 1 0 1/2"), v("1/2 0 -1 3/2")
GATES = v("18/25 9/50 2/25 1/50 0"), v("2/25 1/50 18/25 9/50 0")
REVERSED = v("4/45 1/90 18/25 9/50 0"), v("18/25 9/50 4/45 1/90 1")
PUMP = v("3/5 3/10 1/30 1/15 0"), v("1/30 1/15 3/5 3/10 1")
SAME_OCC = v("2/5 1/5 1/5 1/5 0"), v("3/10 1/10 1/10 0 1")
CASIMIR = v("7/2 7/2 1 1 0 0 3/2 -3/2 0 0")
GROW_V = v("1 1 -1 -1 0 1/250 0 0 1/250 0")
TURN_V = v("7/2 7/2 1 1 0 1/5 3/2 -3/2 1/5 0")
REST = v("1 0 0 0")


def bep(s, w, e):
    """Phase of the symmetric volcano with peak rates 64/289 and reverse rates 4/289."""
    return (w * F(64, 289) * s, w * F(4, 289), w * F(64, 289), w * F(4, 289) * s, F(e))


STRONG, WEAK = bep(F(16), F(1, 4), 0), bep(F(1, 16), F(4), 1)


def closing_start(P, Q, sched):
    """The one occupancy that returns to itself after the schedule."""
    keep, add = F(1), F(0)
    for s in sched:
        p = P if s else Q
        keep, add = keep * (1 - ck.rate(p)), add * (1 - ck.rate(p)) + ck.fill(p)
    return add / (1 - keep)


def cycle(P, Q, sched, J, h0=None):
    h0 = closing_start(P, Q, sched) if h0 is None else h0
    _, output, work = ck.run(P, Q, sched, h0)
    return ("cycle", P, Q, sched, h0, F(J), output, work)


def slack_of(al, w, j):
    level = [j[i] if i < len(j) else F(0) for i in range(len(w))]
    mean = sum((a * b for a, b in zip(w, level)), F(0))
    return al * sum((a * (b - mean) ** 2 for a, b in zip(w, level)), F(0))


def pulse(al, w, j):
    return ("pulse", F(al), F(3), F(-2), w, j, slack_of(F(al), w, j))


def halved(p):
    return tuple(x / 2 for x in p[:4]) + (p[4],)


T, N = True, False
VOLCANO = ("volcano",) + v("64/289 4/289 64/289 4/289 1 30/289")
ESCAPE = ("escape", MAP_A, MAP_B, q("3/2"), v("1 0"), q("3/2"), v("0 1"), v("3 1 1"), N)
VOLCANO_CYCLE = cycle(STRONG, WEAK, (T, N), "30/289")
FREE = ("bounded", v("1 1 3 0 0 0"), CASIMIR, q("1/4"))
DAMPED = ("grow", v("1 1 3 1/10 1/10 0"), GROW_V, q("1/500"), REST)
TURNED = ("settle", v("1 1 3 1/2 1/2 -3/4"), TURN_V, q("1/50"), q("1/10"))
SQUARE = pulse(1, v("1/2 1/2"), v("0 2"))
SHARED = ("shared", v("1 0"), ((v("3/2 1 0 1/2"), q("3/2")), (v("1 -7 0 1/9"), q("1")), (v("-2 5 0 0"), q("-2"))))

GENUINE = [
    ("diagonal pair", ("area", v("2 0 0 1/2"), v("3 0 0 1/3"))),
    ("cat map and its inverse, trace bound attained", ("area", v("2 1 1 1"), v("1 -1 -1 2"))),
    ("three modes sharing a direction", SHARED),
    ("two unstable maps, stable product, integer form", ESCAPE),
    ("commuting pair that still escapes", ("escape", v("2 0 0 1/4"), v("1/4 0 0 2"), q("2"), v("1 0"), q("2"),
                                           v("0 1"), ID2, T)),
    ("focusing window, interior", ("window", q("9/10"), q("1"))),
    ("focusing window, closed lower edge", ("window", q("1/2"), q("1/2"))),
    ("symmetric volcano", VOLCANO),
    ("skewed volcano", ("volcano",) + v("3 1/4 3/4 1 1/2 1/2")),
    ("volcano escape, two ticks", VOLCANO_CYCLE),
    ("pump between balanced reservoirs", cycle(PUMP[0], PUMP[1], (T, N), 0)),
    ("slowed pump, five ticks", cycle(halved(PUMP[0]), halved(PUMP[1]), (T, T, N, N, N), 0)),
    ("one phase held at steady state", ("zeroWork", STRONG, WEAK, (T, T, T), q("16/17"), q("30/289"))),
    ("two energies, equal occupancy", ("zeroWork",) + SAME_OCC + ((T, N, N, T), q("3/5"), q("3/50"))),
    ("square wave, convex hazard", SQUARE),
    ("four levels, linear hazard", pulse(0, v("1/4 1/4 1/3 1/6"), v("0 1 5 7"))),
    ("four levels, convex hazard", pulse("2/7", v("1/4 1/4 1/3 1/6"), v("0 1 5 7"))),
    ("saturating hazard, peak 3", ("onOff",) + v("1 3 2/3 2")),
    ("saturating hazard, peak 9/2", ("onOff",) + v("1/2 9/2 11/27 11/3")),
    ("energy plus invariant, two unstable directions", FREE),
    ("unequal unstable directions", ("bounded", v("1 4 4 0 0 0"), v("13/2 38 19/2 13/2 0 0 4 -16 0 0"), q("2"))),
    ("same coupling, damping 1/10", DAMPED),
    ("same coupling, damping 1/1000", ("grow", v("1 1 3 1/1000 1/1000 0"), v("1 1 -1 -1 0 1/25000 0 0 1/25000 0"),
                                       q("1/50000"), REST)),
    ("circulatory force on springs", ("grow", v("-1 -1 0 0 0 1"), v("0 0 0 0 0 1/4 1 -1 1/4 0"), q("1/8"), v("1 0 0 1"))),
    ("turning damper", TURNED),
    ("plain damped springs", ("settle", v("-1 -1 0 1 1 0"), v("1 1 1 1 0 1/4 0 0 1/4 0"), q("1/16"), q("1/4"))),
]


def swap(cert, **fields):
    out = list(cert)
    for key, value in fields.items():
        out[int(key[1:])] = value
    return tuple(out)


def zero_work(P, Q, sched, h0, J):
    return ("zeroWork", P, Q, sched, F(h0), F(J))


TAMPERED = [
    # one fault at a time: every pair (kind, tag) the checker can report
    ("area loss", ("area", v("3 0 0 1/2"), v("3 0 0 1/3")), "areaNotPreserved"),
    ("second map does not commute", ("area", v("2 0 0 1/2"), v("1 1 0 1")), "modesDoNotCommute"),
    ("no hyperbolic map", ("area", v("0 -1 1 0"), v("0 1 -1 0")), "noStretch"),
    ("shared direction is zero", swap(SHARED, f1=v("0 0")), "zeroVector"),
    ("one mode leaves the direction", swap(SHARED, f1=v("1 1/100")), "notShared"),
    ("one mode shrinks the direction", swap(SHARED, f2=SHARED[2] + ((v("99/100 0 0 5"), q("99/100")),)), "shrinksShared"),
    ("zero eigenvector", swap(ESCAPE, f4=v("0 0")), "zeroVector"),
    ("inflated multiplier", swap(ESCAPE, f3=q("2")), "wrongMultiplier"),
    ("contracting direction offered as unstable", swap(ESCAPE, f3=q("1/2"), f4=v("1 -1")), "modeNotUnstable"),
    ("sign-reversed form", ("escape", v("2 0 0 2"), v("2 0 0 2"), q("2"), v("1 0"), q("2"), v("1 0"), v("-1 0 -1"), T),
     "formNotPositive"),
    ("form that does not decrease", swap(ESCAPE, f7=ID2), "noDecrease"),
    ("frozen mixture not excluded", ("escape", v("-2 0 0 1/4"), v("1/4 0 0 -2"), q("-2"), v("1 0"), q("-2"), v("0 1"),
                                     ID2, T), "mixtureNotExcluded"),
    ("noncommuting pair labelled commuting", swap(ESCAPE, f8=T), "commutatorMislabeled"),
    ("no damping", ("window", q("1"), q("1")), "badParameters"),
    ("kick just below the window", ("window", q("1/2"), q("499/1000")), "belowWindow"),
    ("kick on the open upper edge", ("window", q("1/2"), q("5/2")), "aboveWindow"),
    ("negative peak position", ("volcano",) + v("64/289 4/289 64/289 4/289 -1 -30/289"), "badParameters"),
    ("no driving force", ("volcano",) + v("1 1 1 1 1 0"), "noDrivingForce"),
    ("displaced peak", ("volcano",) + v("64/289 4/289 64/289 4/289 1/2 60/289"), "wrongPeak"),
    ("lowered ceiling", swap(VOLCANO, f6=q("29/289")), "wrongCeiling"),
    ("exchange faster than one per tick", cycle(STRONG, bep(F(1, 16), F(5), 1), (T, N), "30/289"), "badRates"),
    ("cycle that does not close", cycle(STRONG, WEAK, (T, N), "30/289", F(0)), "notClosed"),
    ("static ceiling understated", cycle(STRONG, WEAK, (T, N), "1/25"), "ceilingTooLow"),
    ("reversed ordering, work returned", cycle(REVERSED[0], REVERSED[1], (T, N), "31/500"), "unorderedPhases"),
    ("gates with equal energies, no work", cycle(GATES[0], GATES[1], (T, N), "27/500"), "unorderedPhases"),
    ("overstated output", swap(VOLCANO_CYCLE, f6=q("3856/4913")), "outputMismatch"),
    ("understated work", swap(VOLCANO_CYCLE, f7=q("14/17")), "workMismatch"),
    ("ceiling already above the run", cycle(STRONG, WEAK, (T, N), "1/2"), "noEscape"),
    ("held phase too fast", zero_work(bep(F(16), F(5, 16), 0), WEAK, (T,), "16/17", "30/289"), "badRates"),
    ("drifting occupancy, no work", zero_work(STRONG, WEAK, (T,), 0, "30/289"), "notClosed"),
    ("zero ceiling", zero_work(STRONG, WEAK, (T, T, T), "16/17", 0), "ceilingTooLow"),
    ("gates offered as a zero work bound", zero_work(GATES[0], GATES[1], (T, N), "13/50", "27/500"), "equalEnergies"),
    ("volcano escape offered as zero work", zero_work(STRONG, WEAK, (T, N), "1/17", "30/289"), "workNotZero"),
    ("concave hazard", pulse(-1, v("1/2 1/2"), v("0 2")), "concaveHazard"),
    ("missing level", pulse(1, v("1/2 1/4 1/4"), v("0 2")), "lengthMismatch"),
    ("weights that sum to 3/4", pulse(1, v("1/2 1/4"), v("0 2")), "badWeights"),
    ("negative weight", pulse(1, v("3/2 -1/2"), v("0 2")), "badWeights"),
    ("denied slack", swap(SQUARE, f6=q("0")), "slackMismatch"),
    ("peak below the steady level", ("onOff",) + v("3 1 3/2 1/2"), "badParameters"),
    ("overdriven duty", ("onOff",) + v("1 3 3/4 2"), "wrongDuty"),
    ("gain above the exact limit", ("onOff",) + v("1 3 2/3 201/100"), "wrongGain"),
    ("zero margin", swap(FREE, f3=q("0")), "badParameters"),
    ("conserved form used with damping", swap(FREE, f1=v("1 1 3 1/1000 1/1000 0")), "notConserved"),
    ("energy alone", swap(FREE, f2=v("-1 -1 1 1 0 0 0 0 0 0")), "formNotPositive"),
    ("coupling too weak, best multiplier", ("bounded", v("1 1 2 0 0 0"), v("1 1 1 1 0 0 1 -1 0 0"), q("1/1000")),
     "formNotPositive"),
    ("zero growth rate", swap(DAMPED, f3=q("0")), "badParameters"),
    ("start outside the growing cone", swap(DAMPED, f4=v("0 0 1 0")), "startNotPositive"),
    ("growth claimed without damping", swap(DAMPED, f1=v("1 1 3 0 0 0")), "noGrowth"),
    ("negative lower bound", swap(TURNED, f4=q("-1")), "badParameters"),
    ("growing form with reversed sign", ("settle", DAMPED[1], tuple(-x for x in GROW_V), q("1/500"), q("1/10")),
     "formNotPositive"),
    ("decay claimed without damping", swap(TURNED, f1=v("1 1 3 0 0 0")), "noDecay"),
    ("damper that does not turn", swap(TURNED, f1=v("1 1 3 1/2 1/2 0")), "noDecay"),
    # several faults: all are reported, in order
    ("area, everything wrong", ("area", v("0 1 0 0"), v("1 0 1 1")), "areaNotPreserved modesDoNotCommute noStretch"),
    ("roles of the maps exchanged", swap(ESCAPE, f1=MAP_B, f2=MAP_A), "wrongMultiplier noDecrease"),
    ("zero data", ("volcano",) + v("0 0 0 0 0 0"), "badParameters noDrivingForce"),
    ("empty schedule", ("cycle", STRONG, WEAK, (), q("0"), q("30/289"), q("0"), q("0")), "noEscape"),
    ("dead site", cycle(v("0 0 0 0 0"), v("0 0 0 0 1"), (T, N), 0, F(1, 2)), "badRates noEscape"),
    ("copied output from another run", swap(cycle(PUMP[0], PUMP[1], (T, N), 0), f6=q("3855/4913"), f7=q("15/17")),
     "outputMismatch workMismatch"),
    ("duty and gain both rounded up", ("onOff",) + v("1 3 7/10 21/10"), "wrongDuty wrongGain"),
    ("anti-damping offered as decay", swap(TURNED, f1=v("1 1 3 -1/2 -1/2 3/4"), f3=q("0")), "badParameters noDecay"),
]

MALFORMED = [
    ("float", ("window", 0.5, q("1"))),
    ("nan", ("window", float("nan"), q("1"))),
    ("string", ("window", "1/2", q("1"))),
    ("truth value as number", ("window", True, q("1"))),
    ("number as truth value", swap(ESCAPE, f8=0)),
    ("missing field", ("window", q("1/2"))),
    ("extra field", ("window", q("1/2"), q("1"), q("1"))),
    ("unknown kind", ("stable", q("1/2"))),
    ("short matrix", ("area", v("1 0 0"), v("1 0 0 1"))),
    ("schedule of integers", swap(VOLCANO_CYCLE, f3=(1, 0))),
    ("mode without multiplier", swap(SHARED, f2=((v("1 0 0 1"),),))),
    ("number where a list belongs", swap(SQUARE, f4=q("1"))),
    ("empty", ()),
]


# ---------------------------------------------------------------- the same suite as Lean data

def lean_number(x):
    x = F(x)
    s = str(abs(x.numerator)) + ("" if x.denominator == 1 else "/" + str(x.denominator))
    return s if x >= 0 else "-" + s


def lean_value(kind, value):
    if kind == "b":
        return "true" if value else "false"
    if kind == "q":
        s = lean_number(value)
        return s if s.isdigit() else "(" + s + ")"
    if kind == "lq":
        return "[" + ", ".join(lean_number(x) for x in value) + "]"
    if kind == "lb":
        return "[" + ", ".join(lean_value("b", x) for x in value) + "]"
    if kind == "modes":
        return "[" + ", ".join("(%s, %s)" % (lean_value("m2", a), lean_number(b)) for a, b in value) + "]"
    return "⟨" + ", ".join(lean_number(x) for x in value) + "⟩"


def lean_cert(cert):
    cert = ck.normalize(cert)
    return "." + cert[0] + " " + " ".join(lean_value(t, x) for t, x in zip(ck.KINDS[cert[0]], cert[1:]))


def lean_suite():
    out = ["import FloquetEscape.Checker", "set_option autoImplicit false", "namespace FloquetEscape",
           "/-! ## 7. The certificate suite, evaluated by the kernel", "",
           "Generated by `verify_floquet_escape.py --write-lean` from the list that the Python checker is tested on.",
           "The verifier fails unless this file equals its own rendering, so both checkers see the same data. -/", "",
           "/-- Certificates that must be accepted. -/", "def genuine : List Cert := ["]
    for i, (name, cert) in enumerate(GENUINE):
        out += ["  -- " + name, "  " + lean_cert(cert) + ("," if i + 1 < len(GENUINE) else "]")]
    out += ["", "/-- Certificates that must be rejected, each with the exact list of its faults. -/",
            "def tampered : List (Cert × List Tag) := ["]
    for i, (name, cert, tags) in enumerate(TAMPERED):
        out += ["  -- " + name, "  (%s, [%s])%s" % (lean_cert(cert), ", ".join("." + t for t in tags.split()),
                                                    "," if i + 1 < len(TAMPERED) else "]")]
    out += ["", "theorem genuine_accepted : ∀ c ∈ genuine, faults c = [] := by decide +kernel", "",
            "/-- Every accepted certificate of the suite proves its claim. -/",
            "theorem genuine_claims : ∀ c ∈ genuine, Claim c := fun c h => sound c (genuine_accepted c h)", "",
            "theorem tampered_rejected : ∀ p ∈ tampered, faults p.1 = p.2 ∧ p.2 ≠ [] := by decide +kernel", "",
            "theorem suite_size : genuine.length = %d ∧ tampered.length = %d := by decide" % (len(GENUINE), len(TAMPERED)),
            "end FloquetEscape", ""]
    return "\n".join(out)


# ---------------------------------------------------------------- independent re-derivation

class Draw:
    """A fixed integer sequence, so that every run tests the same cases."""

    def __init__(self, seed):
        self.state = seed

    def below(self, n):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.state >> 33) % n

    def rational(self, top, den):
        return F(self.below(2 * top * den + 1) - top * den, den)


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))] for i in range(len(A))]


def charpoly(A):
    """Coefficients of det(s - A), leading first, by the Faddeev-LeVerrier recursion."""
    n = len(A)
    M, c = [[F(0)] * n for _ in range(n)], [F(1)]
    for k in range(1, n + 1):
        M = [[x + (c[-1] if i == j else 0) for j, x in enumerate(row)] for i, row in enumerate(M)]
        M = matmul(A, M)
        c.append(-sum((M[i][i] for i in range(n)), F(0)) / k)
    return c


def hurwitz(c):
    """All roots of s^4 + c1 s^3 + c2 s^2 + c3 s + c4 in the open left half plane."""
    _, c1, c2, c3, c4 = c
    return c1 > 0 and c3 > 0 and c4 > 0 and c1 * c2 * c3 > c3 * c3 + c1 * c1 * c4


def newton(a, b, g, d, e, n):
    """Position-velocity matrix written straight from the equations of motion."""
    o, i = F(0), F(1)
    return [[o, o, i, o], [o, o, o, i], [a, -n, -d, g], [n, b, -g, -e]]


def solve(M, rhs):
    n = len(M)
    A = [list(row) + [r] for row, r in zip(M, rhs)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[p] = A[p], A[i]
        A[i] = [x / A[i][i] for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                A[r] = [x - A[r][i] * y for x, y in zip(A[r], A[i])]
    return [row[-1] for row in A]


def midpoint_orbit(A, h, z, steps):
    """(1 - h A/2) w = (1 + h A/2) z, solved exactly at every step."""
    left = [[(1 if i == j else 0) - h * A[i][j] / 2 for j in range(4)] for i in range(4)]
    orbit = [list(z)]
    for _ in range(steps):
        z = orbit[-1]
        orbit.append(solve(left, [z[i] + h * sum(A[i][j] * z[j] for j in range(4)) / 2 for i in range(4)]))
    return orbit


def norm2(z):
    return sum((x * x for x in z), F(0))


def rederive_switching():
    d = Draw(1)
    A, B = [[F(3, 2), F(1)], [F(0), F(1, 2)]], [[F(1, 2), F(0)], [F(-1), F(3, 2)]]
    M = matmul(B, A)
    M2 = matmul(M, M)
    # characteristic equation of the product: s^2 - s/2 + 9/16, so |multiplier| = 3/4 exactly
    check(all(M2[i][j] - M[i][j] / 2 + (F(9, 16) if i == j else 0) == 0 for i in range(2) for j in range(2)),
          "characteristic equation of the product")
    z, energy = [[F(1)], [F(-2)]], None
    for _ in range(60):
        x, y = z[0][0], z[1][0]
        value = 3 * x * x + 2 * x * y + y * y
        check(energy is None or value == energy * F(9, 16), "exact factor 9/16 per period")
        energy, z = value, matmul(M, z)
    grid = 0
    for i in range(1, 24):
        for k in range(1, 80):
            r, s = F(i, 24), F(k, 20)
            plus, minus = [[r, r], [r * s, r * (1 + s)]], [[r, r], [-r * s, r * (1 - s)]]

            def stable(X):
                t, dt = X[0][0] + X[1][1], X[0][0] * X[1][1] - X[0][1] * X[1][0]
                return abs(t) < 1 + dt and dt < 1
            want = not stable(plus) and stable(matmul(minus, plus)) and stable(matmul(plus, minus))
            check(want == (not ck.faults(("window", r, s))), "window formula at r=%s k=%s" % (r, s))
            grid += want
    commuting = floors = 0
    for _ in range(3000):
        P, Q = [d.rational(4, 2) for _ in range(4)], [d.rational(4, 2) for _ in range(4)]
        PQ, QP = ck.mul(P, Q), ck.mul(Q, P)
        C = tuple(x - y for x, y in zip(PQ, QP))
        disc = lambda X: ck.tr(X) ** 2 - 4 * ck.det(X)
        check(-4 * ck.det(P) * ck.det(C) == (2 * ck.det(P) * ck.tr(Q) - ck.tr(P) * ck.tr(PQ)) ** 2 - disc(P) * disc(PQ),
              "commutator identity")
        if ck.det(P) != 0 and ck.det(Q) != 0 and P[0] != 0 and Q[0] != 0:
            P1, Q1 = list(P), list(Q)
            P1[3], Q1[3] = (1 + P[1] * P[2]) / P[0], (1 + Q[1] * Q[2]) / Q[0]
            C1 = tuple(x - y for x, y in zip(ck.mul(P1, Q1), ck.mul(Q1, P1)))
            t, m = ck.tr(P1), ck.tr(ck.mul(P1, Q1))
            check((t * t - 4) * (4 - m * m) <= -4 * ck.det(C1), "commutator floor")
            floors += t * t > 4 and m * m < 4
        s, u = d.rational(3, 2), d.rational(3, 2)
        R = (s + u * P[0], u * P[1], u * P[2], s + u * P[3])
        if disc(P) < 0 and not ck.jury(P) and not ck.jury(R):
            commuting += 1
            check(not ck.jury(ck.mul(R, P)), "commuting rotation type pair")
    return {"multiplier_modulus_of_product": "3/4", "window_grid_points_inside": grid,
            "area_preserving_escapes_above_commutator_floor": floors, "commuting_rotation_pairs": commuting}


def rederive_catalysis():
    d = Draw(2)
    c = F(30, 289)
    for i in range(1, 400):
        r = F(i, 100)
        s = ck.steady(bep(r * r, 1 / r, 0))
        check(s <= c and (s == c) == (r == 1), "static ceiling")
    escapes = 0
    for _ in range(3000):
        P, Q = ([F(d.below(20) + 1, 80) for _ in range(4)] + [F(d.below(9))] for _ in range(2))
        sched = tuple(d.below(2) == 0 for _ in range(d.below(7) + 2))
        h, output, work = ck.run(P, Q, sched, closing_start(P, Q, sched))
        check(h[-1] == h[0], "closing start")
        phase = [P if s else Q for s in sched]
        gain = output - sum((ck.steady(p) for p in phase), F(0))
        check(output == sum((p[0] * (1 - x) - p[1] * x for p, x in zip(phase, h)), F(0)), "reactant used equals product made")
        share = [(p[2] + p[3]) / ck.rate(p) for p in (P, Q)]
        check(gain * (Q[4] - P[4]) == work * (share[1] - share[0]), "gain and work law")
        if P[4] < Q[4] and ck.fill(Q) <= ck.fill(P) and ck.empty(P) <= ck.empty(Q):
            check(work >= 0 and (Q[4] - P[4]) * gain <= work, "work floor")
            escapes += output > len(sched) * max(ck.steady(P), ck.steady(Q))
    _, output, work = ck.run(STRONG, WEAK, (T, N), F(1, 17))
    check(output == F(3855, 4913) and work == F(15, 17) and output / 2 > c, "volcano witness")
    # the swing is log(16) - log(1/16) = 8 log(2); partial sums of 2 artanh(1/3) = log(2) are rational lower bounds
    low = 8 * sum((2 * F(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(8)), F(0))
    gain = output - ck.steady(STRONG) - ck.steady(WEAK)
    check(4 * gain < work * low, "four thermal units per extra molecule, volcano witness")
    return {"static_ceiling_per_tick": str(c), "switched_turnover_per_tick": str(output / 2),
            "escape_ratio": str(output / 2 / c), "work_per_cycle_in_units_of_swing": str(work),
            "random_ordered_escapes": escapes}


def rederive_pulses():
    d = Draw(3)
    sat = lambda x: x / (1 + x)
    best = F(0)
    for _ in range(800):
        n = d.below(5) + 1
        raw = [d.below(9) + 1 for _ in range(n)]
        w = [F(x, sum(raw)) for x in raw]
        j = [F(d.below(31), 10) for _ in range(n)]
        al, be, ga = F(d.below(9), 4), d.rational(3, 2), d.rational(3, 2)
        f = lambda x: al * x * x + be * x + ga
        mean = sum((a * b for a, b in zip(w, j)), F(0))
        slack = sum((a * f(b) for a, b in zip(w, j)), F(0)) - f(mean)
        check(slack == slack_of(al, w, j) and slack >= 0, "slack identity")
        check(not ck.faults(("pulse", al, be, ga, w, j, slack)), "pulse certificate from the average itself")
        hazard = sum((a * sat(b) for a, b in zip(w, j)), F(0))
        if hazard > 0:
            steady = hazard / (1 - hazard)  # steady level with the same hazard
            limit = steady * (1 + F(3)) / (1 + steady)
            check(mean <= limit, "exact limit of the saturation gain at peak 3")
            best = max(best, mean / limit)
    m, g = F(1), F(1, 3)
    drop = sat(m) - (sat(m * (1 + g)) + sat(m * (1 - g))) / 2
    check(drop == (m * g) ** 2 / ((1 + m) * ((1 + m) ** 2 - (m * g) ** 2)), "square wave through a store")
    return {"largest_share_of_the_exact_limit_in_random_waveforms": str(best),
            "square_wave_drop_at_level_1_ripple_1_3": str(drop)}


def rederive_gyroscopic():
    grid = stable = destroyed = 0
    for k in (F(-1), F(1, 2), F(1), F(2)):
        for g in range(-6, 7):
            for i in range(-12, 13):
                om, dmp = F(i, 2), F(1, 3)
                felt = k + g * om + om * om
                c = charpoly(newton(k, k, F(g), dmp, dmp, dmp * om))
                check(hurwitz(c) == (felt < 0), "turning damper at k=%s g=%s om=%s" % (k, g, om))
                grid += 1
                stable += felt < 0
    for a in (1, 2, 5):
        for b in (1, 3):
            for g in range(0, 9):
                c = charpoly(newton(F(a), F(b), F(g), F(0), F(0), F(0)))
                check(c == [1, 0, g * g - a - b, 0, a * b], "undamped characteristic polynomial")
                for dm, e in ((F(1, 100), F(1, 100)), (F(1), F(1, 50)), (F(3), F(3))):
                    check(not hurwitz(charpoly(newton(F(a), F(b), F(g), dm, e, F(0)))), "damping destroys")
                    destroyed += 1
    free, h = newton(*DAMPED[1][:3], F(0), F(0), F(0)), F(1, 2)
    bound = max(norm2(z) for z in midpoint_orbit(free, h, REST, 200))
    check(bound < 10, "free orbit stays bounded")
    damped = midpoint_orbit(newton(*DAMPED[1]), h, REST, 500)
    leave = next(n for n, z in enumerate(damped) if norm2(z) > 100)
    turned = midpoint_orbit(newton(*TURNED[1]), h, REST, 200)
    settle = next(n for n, z in enumerate(turned) if norm2(z) < F(1, 100))
    values = [ck.polar(CASIMIR, z, z) for z in midpoint_orbit(free, h, REST, 40)]
    check(all(x == values[0] for x in values), "the form is conserved exactly by the midpoint step")
    check(all(ck.polar(TURN_V, z, z) > ck.polar(TURN_V, w, w) for z, w in zip(turned[:60], turned[1:61])),
          "the turning damper certificate decreases at every step")
    return {"turning_damper_grid": grid, "turning_damper_grid_stable": stable, "damped_cases_unstable": destroyed,
            "steps_until_squared_distance_100_with_damping_1_10": leave,
            "steps_until_squared_distance_1_100_with_turning_damper": settle, "step_length": str(h)}


# ---------------------------------------------------------------- main

def digest(*path):
    with open(os.path.join(HERE, *path), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def main(argv):
    suite_path = os.path.join(HERE, "lean", "FloquetEscape", "Suite.lean")
    text = lean_suite()
    if argv == ["--write-lean"]:
        with open(suite_path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    elif argv:
        raise VerificationError("unknown argument")

    print("genuine certificates")
    for name, cert in GENUINE:
        found = ck.faults(cert)
        check(found == [], "%s: rejected with %s" % (name, found))
        print("  accepted  %-8s  %s" % (cert[0], name))

    print("tampered certificates")
    pairs = set()
    for name, cert, tags in TAMPERED:
        found = ck.faults(cert)
        check(found == tags.split(), "%s: found %s, predicted %s" % (name, found, tags))
        if len(found) == 1:
            pairs.add((cert[0], found[0]))
        print("  rejected  %-8s  %s: %s" % (cert[0], name, " ".join(found)))
    with open(os.path.join(HERE, "floquet_cert_checker.py"), encoding="utf-8") as f:
        source = f.read().split("def faults(cert):")[1]
    reportable, kinds = set(), []
    for line in source.splitlines():
        s = line.strip()
        if s.startswith(("if kind", "elif kind")):
            kinds = [k for k in ck.KINDS if '"%s"' % k in s]
        elif s == "else:":
            kinds = ["zeroWork"]
        elif s.startswith("need("):
            reportable |= {(k, s.rsplit('"', 2)[1]) for k in kinds}
    check(pairs == reportable, "single faults cover every reportable pair, differing at %s" % sorted(pairs ^ reportable))
    print("  every pair of kind and fault that the checker can report occurs alone: %d pairs" % len(pairs))

    print("malformed input")
    for name, cert in MALFORMED:
        try:
            ck.faults(cert)
        except ck.CertificateError:
            check(True, name)
            print("  refused   %s" % name)
        else:
            raise VerificationError("malformed input was read: " + name)

    with open(suite_path, encoding="utf-8", newline="") as f:
        check(f.read() == text, "lean/FloquetEscape/Suite.lean differs from the suite in this file")
    print("Lean suite file: identical to this suite")

    derived = {}
    for title, part in (("switching", rederive_switching), ("catalysis", rederive_catalysis),
                        ("pulses", rederive_pulses), ("gyroscopic", rederive_gyroscopic)):
        derived[title] = part()
        print("re-derived without the checker: " + title)
        for key, value in derived[title].items():
            print("  %s = %s" % (key, value))

    receipt = {
        "arithmetic": "fractions.Fraction and int only",
        "kinds": sorted(ck.KINDS),
        "genuine": [{"name": n, "kind": c[0], "faults": []} for n, c in GENUINE],
        "tampered": [{"name": n, "kind": c[0], "faults": t.split()} for n, c, t in TAMPERED],
        "malformed_refused": [n for n, _ in MALFORMED],
        "single_fault_pairs": len(pairs),
        "derived": derived,
        "exact_checks": CHECKS[0],
        "sha256": {"floquet_cert_checker.py": digest("floquet_cert_checker.py"),
                   "lean/FloquetEscape/Suite.lean": digest("lean", "FloquetEscape", "Suite.lean")},
        "result": "pass",
    }
    with open(os.path.join(HERE, "receipt.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(receipt, f, indent=1, sort_keys=True)
        f.write("\n")
    print("%d genuine accepted, %d tampered rejected, %d malformed refused, %d exact checks"
          % (len(GENUINE), len(TAMPERED), len(MALFORMED), CHECKS[0]))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(sys.argv[1:])
