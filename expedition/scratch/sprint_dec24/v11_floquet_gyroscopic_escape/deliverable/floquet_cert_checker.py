"""Exact certificate checker for periodic switching, pulsed driving and gyroscopic stabilization.

Every number is a fractions.Fraction or an int. A certificate is a tuple (kind, field, field, ...).
faults(cert) returns the list of obstruction tags, empty when the certificate is accepted. The Lean file
in lean/ defines the same function on rationals and proves that an empty list implies the stated claim.
"""

from fractions import Fraction as F

ZERO, ONE = F(0), F(1)


class CertificateError(Exception):
    """The input is not a certificate at all (wrong kind, wrong arity, inexact number)."""


# Kind -> field types. q: rational, b: bool, v2, m2, q2, z4, q4, sys, phase: tuples of rationals,
# lq: list of rationals, lb: list of bools, modes: list of (m2, multiplier).
SIZES = {"v2": 2, "m2": 4, "q2": 3, "z4": 4, "q4": 10, "sys": 6, "phase": 5}
KINDS = {
    "area": ("m2", "m2"),
    "shared": ("v2", "modes"),
    "escape": ("m2", "m2", "q", "v2", "q", "v2", "q2", "b"),
    "window": ("q", "q"),
    "volcano": ("q", "q", "q", "q", "q", "q"),
    "cycle": ("phase", "phase", "lb", "q", "q", "q", "q"),
    "zeroWork": ("phase", "phase", "lb", "q", "q"),
    "pulse": ("q", "q", "q", "lq", "lq", "q"),
    "onOff": ("q", "q", "q", "q"),
    "bounded": ("sys", "q4", "q"),
    "grow": ("sys", "q4", "q", "z4"),
    "settle": ("sys", "q4", "q", "q"),
}


def exact(value):
    if isinstance(value, bool) or not isinstance(value, (int, F)):
        raise CertificateError("not an exact rational: %r" % (value,))
    return F(value)


def convert(kind, value):
    if kind == "q":
        return exact(value)
    if kind == "b":
        if not isinstance(value, bool):
            raise CertificateError("not a truth value: %r" % (value,))
        return value
    if not isinstance(value, (list, tuple)):
        raise CertificateError("expected a sequence for %s" % kind)
    if kind == "lb":
        return tuple(convert("b", x) for x in value)
    if kind == "lq":
        return tuple(exact(x) for x in value)
    if kind == "modes":
        out = []
        for item in value:
            if not isinstance(item, (list, tuple)) or len(item) != 2:
                raise CertificateError("a mode is a pair (matrix, multiplier)")
            out.append((convert("m2", item[0]), exact(item[1])))
        return tuple(out)
    if len(value) != SIZES[kind]:
        raise CertificateError("%s needs %d numbers" % (kind, SIZES[kind]))
    return tuple(exact(x) for x in value)


def normalize(cert):
    if not isinstance(cert, (list, tuple)) or not cert or cert[0] not in KINDS:
        raise CertificateError("unknown certificate kind")
    types = KINDS[cert[0]]
    if len(cert) != len(types) + 1:
        raise CertificateError("%s needs %d fields" % (cert[0], len(types)))
    return (cert[0],) + tuple(convert(t, x) for t, x in zip(types, cert[1:]))


# ---- planar maps: (a, b, c, d) is the matrix with rows (a, b) and (c, d) ----

def mul(A, B):
    return (A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3],
            A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3])


def tr(A):
    return A[0] + A[3]


def det(A):
    return A[0] * A[3] - A[1] * A[2]


def app(A, v):
    return (A[0] * v[0] + A[1] * v[1], A[2] * v[0] + A[3] * v[1])


def jury(A):
    t, d = tr(A), det(A)
    return d < 1 and 1 + t + d > 0 and 1 - t + d > 0


def pull(A, P):
    """A^T P A for the form P = (p, r, s), meaning p x^2 + 2 r x y + s y^2."""
    a, b, c, d = A
    p, r, s = P
    return (p * a * a + 2 * r * a * c + s * c * c, p * a * b + r * (a * d + b * c) + s * c * d,
            p * b * b + 2 * r * b * d + s * d * d)


def pd2(P):
    return P[0] > 0 and P[0] * P[2] - P[1] * P[1] > 0


def drop(A, P):
    return tuple(x - y for x, y in zip(P, pull(A, P)))


# ---- catalytic site: phase (ap, am, bp, bm, E) ----

def fill(p):
    return p[0] + p[3]


def empty(p):
    return p[1] + p[2]


def rate(p):
    return fill(p) + empty(p)


def valid(p):
    return min(p[:4]) >= 0 and 0 < rate(p) <= 1


def steady(p):
    return (p[0] * p[2] - p[1] * p[3]) / rate(p) if rate(p) != 0 else ZERO


def tick(p, h):
    return h + fill(p) * (1 - h) - empty(p) * h


def made(p, h):
    return p[2] * h - p[3] * (1 - h)


def run(P, Q, sched, h0):
    """Occupancies h[0..N], product made, and switching work over one period."""
    h = [h0]
    for s in sched:
        h.append(tick(P if s else Q, h[-1]))
    n = len(sched)
    phase = [P if s else Q for s in sched]
    output = sum((made(phase[t], h[t]) for t in range(n)), ZERO)
    work = sum(((phase[(t + 1) % n][4] - phase[t][4]) * h[t + 1] for t in range(n)), ZERO)
    return h, output, work


# ---- two degrees of freedom ----
# sys = (a, b, g, d, e, n); q4 = (xx, yy, uu, vv, xy, xu, xv, yu, yv, uv); z4 = (x, y, u, v)

PAIRS = ((0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


def flow(S, z):
    a, b, g, d, e, n = S
    x, y, u, v = z
    return (u, v, a * x - n * y + g * v - d * u, b * y + n * x - g * u - e * v)


def symmetric(V):
    M = [[ZERO] * 4 for _ in range(4)]
    for (i, j), c in zip(PAIRS, V):
        M[i][j] = M[j][i] = c
    return M


def polar(V, z, w):
    M = symmetric(V)
    return sum((M[i][j] * z[i] * w[j] for i in range(4) for j in range(4)), ZERO)


def field_matrix(S):
    cols = [flow(S, tuple(ONE if i == j else ZERO for i in range(4))) for j in range(4)]
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def drift2(S, V):
    """Twice the drift of V along the flow, as a form: the matrix A^T V + V A."""
    A, M = field_matrix(S), symmetric(V)
    R = [[sum((A[k][i] * M[k][j] + M[i][k] * A[k][j] for k in range(4)), ZERO) for j in range(4)] for i in range(4)]
    return tuple(R[i][j] for i, j in PAIRS)


def shift(s, c, V):
    return tuple(s * x - (c if k < 4 else 0) for k, x in enumerate(V))


def pd4(V):
    """Repeated Schur complements without division, as in the Lean file."""
    xx, yy, uu, vv, xy, xu, xv, yu, yv, uv = V
    y2, u2, v2 = xx * yy - xy * xy, xx * uu - xu * xu, xx * vv - xv * xv
    yu2, yv2, uv2 = xx * yu - xy * xu, xx * yv - xy * xv, xx * uv - xu * xv
    P = (y2 * u2 - yu2 * yu2, y2 * uv2 - yu2 * yv2, y2 * v2 - yv2 * yv2)
    return xx > 0 and y2 > 0 and pd2(P)


# ---- the checker ----

def faults(cert):
    cert = normalize(cert)
    kind, f = cert[0], cert[1:]
    out = []

    def need(ok, tag):
        if not ok:
            out.append(tag)

    if kind == "area":
        A, B = f
        need(det(A) == 1 and det(B) == 1, "areaNotPreserved")
        need(mul(A, B) == mul(B, A), "modesDoNotCommute")
        need(tr(A) * tr(A) > 4, "noStretch")
    elif kind == "shared":
        v, modes = f
        need(v != (0, 0), "zeroVector")
        need(all(app(A, v) == (l * v[0], l * v[1]) for A, l in modes), "notShared")
        need(all(l * l >= 1 for _, l in modes), "shrinksShared")
    elif kind == "escape":
        A, B, la, va, lb, vb, P, commuting = f
        M = mul(B, A)
        need(va != (0, 0) and vb != (0, 0), "zeroVector")
        need(app(A, va) == (la * va[0], la * va[1]) and app(B, vb) == (lb * vb[0], lb * vb[1]), "wrongMultiplier")
        need(la * la > 1 and lb * lb > 1, "modeNotUnstable")
        need(pd2(P), "formNotPositive")
        need(pd2(drop(M, P)), "noDecrease")
        need(tr(A) >= 2 and tr(B) >= 2, "mixtureNotExcluded")
        need(commuting == (mul(A, B) == M), "commutatorMislabeled")
    elif kind == "window":
        r, k = f
        need(0 < r < 1 and k > 0, "badParameters")
        need((1 - r) * (1 - r) <= r * k, "belowWindow")
        need(r * k < 1 + r * r, "aboveWindow")
    elif kind == "volcano":
        A, Ab, B, Bb, r0, c = f
        size = 2 * ((A + Bb) * r0)
        need(A + Bb > 0 and r0 > 0, "badParameters")
        need(A * B - Ab * Bb > 0, "noDrivingForce")
        need(Ab + B == (A + Bb) * (r0 * r0), "wrongPeak")
        need(c == ((A * B - Ab * Bb) / size if size != 0 else 0), "wrongCeiling")
    elif kind in ("cycle", "zeroWork"):
        P, Q, sched, h0, J = f[:5]
        h, output, work = run(P, Q, sched, h0)
        need(valid(P) and valid(Q), "badRates")
        need(h[-1] == h0, "notClosed")
        need(steady(P) <= J and steady(Q) <= J, "ceilingTooLow")
        if kind == "cycle":
            need(P[4] < Q[4] and fill(Q) <= fill(P) and empty(P) <= empty(Q), "unorderedPhases")
            need(output == f[5], "outputMismatch")
            need(work == f[6], "workMismatch")
            need(len(sched) * J < output, "noEscape")
        else:
            need(P[4] != Q[4], "equalEnergies")
            need(work == 0, "workNotZero")
    elif kind == "pulse":
        al, _, _, w, j, slack = f
        level = [j[i] if i < len(j) else ZERO for i in range(len(w))]
        mean = sum((a * b for a, b in zip(w, level)), ZERO)
        need(al >= 0, "concaveHazard")
        need(len(j) == len(w), "lengthMismatch")
        need(all(x >= 0 for x in w) and sum(w, ZERO) == 1, "badWeights")
        need(slack == al * sum((a * (b - mean) ** 2 for a, b in zip(w, level)), ZERO), "slackMismatch")
    elif kind == "onOff":
        j0, J, D, gain = f
        size = J * (1 + j0)
        need(0 < j0 < J, "badParameters")
        need(D == (j0 * (1 + J) / size if size != 0 else 0), "wrongDuty")
        need(gain == ((1 + J) / (1 + j0) if 1 + j0 != 0 else 0), "wrongGain")
    elif kind == "bounded":
        S, V, l = f
        need(l > 0, "badParameters")
        need(drift2(S, V) == (0,) * 10, "notConserved")
        need(pd4(shift(1, l, V)), "formNotPositive")
    elif kind == "grow":
        S, V, c, z0 = f
        need(c > 0, "badParameters")
        need(polar(V, z0, z0) > 0, "startNotPositive")
        need(pd4(shift(1, 2 * c, drift2(S, V))), "noGrowth")
    elif kind == "settle":
        S, V, c, l = f
        need(c > 0 and l > 0, "badParameters")
        need(pd4(shift(1, l, V)), "formNotPositive")
        need(pd4(shift(-1, 2 * c, drift2(S, V))), "noDecay")
    return out


def accepted(cert):
    return not faults(cert)
