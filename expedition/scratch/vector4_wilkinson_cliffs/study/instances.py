"""Exact (zero-float, standard library) reconstruction of every instance in the atlas.

The SciPy builders and the stdlib verifier both call these functions, so the matrix
the verifier checks is rebuilt from parameters, never read back from a results file.
"""
import hashlib
import importlib.util
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ec = _load("exact_core")
gm = _load("grid_model")


def frac_str(x):
    x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)


def parse_frac(s):
    num, _, den = s.partition("/")
    return Fraction(int(num), int(den or "1"))


def rd(M):
    return [[gm.round_binary64(x) for x in row] for row in M]


def rdv(v):
    return [gm.round_binary64(x) for x in v]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def diag(v):
    n = len(v)
    return [[Fraction(v[i]) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def matvec(A, x):
    return [sum(A[i][k] * x[k] for k in range(len(x))) for i in range(len(A))]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def isqrt(n):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_lo(x, bits=40):
    """Rational lower approximation of sqrt(x) on the grid 2^-bits."""
    scaled = Fraction(x) * 4 ** bits
    return Fraction(isqrt(scaled.numerator // scaled.denominator), 2 ** bits)


# --------------------------------------------------------------------------
# Surface 1: grid families
# --------------------------------------------------------------------------
_CASES = {}


def grid_case(data, name, drop):
    key = (name, drop)
    if key not in _CASES:
        _CASES[key] = gm.Case(data["cases"][name], drop=drop)
    return _CASES[key]


def pf_matrix(case, t):
    J = case.pf_jacobian(t)
    return J, rd(J)


def kur_matrix(case, s):
    H = case.kuramoto_hessian(s)
    return H, rd(H)


# --------------------------------------------------------------------------
# Surface 1: planted motifs
# --------------------------------------------------------------------------
MOTIF_GRID = Fraction(1, 2 ** 50)
MOTIF_KS = [Fraction(5, 4), Fraction(3, 2), Fraction(7, 8), Fraction(1), Fraction(9, 8), Fraction(3, 4)]


def quantize(x, grid=MOTIF_GRID):
    y = Fraction(x) / grid + Fraction(1, 2)
    return (y.numerator // y.denominator) * grid


def motif_edges(kind, n):
    if kind == "ring":
        return [(i, (i + 1) % n) for i in range(n)]
    if kind == "radial":
        return [(i, i + 1) for i in range(n - 1)]
    if kind == "mesh":
        e = []
        for r in range(3):
            for c in range(3):
                v = 3 * r + c
                if c < 2:
                    e.append((v, v + 1))
                if r < 2:
                    e.append((v, v + 3))
        return e
    raise ValueError(kind)


def laplacian(n, weighted):
    L = [[Fraction(0)] * n for _ in range(n)]
    for (i, j), w in weighted:
        L[i][j] -= w
        L[j][i] -= w
        L[i][i] += w
        L[j][j] += w
    return L


def grounded(L, g=0):
    keep = [i for i in range(len(L)) if i != g]
    return [[L[i][j] for j in keep] for i in keep]


def effective_resistance(n, weighted, u, v):
    L = laplacian(n, weighted)
    keep = [i for i in range(n) if i != u]
    Lg = [[L[i][j] for j in keep] for i in keep]
    b = [[Fraction(1) if i == v else Fraction(0)] for i in keep]
    try:
        x = gm.solve_exact(Lg, b)
    except ZeroDivisionError:
        return None
    return x[keep.index(v)][0]


def motif_setup(kind, n):
    edges = motif_edges(kind, n)
    stressed = edges[-1] if kind != "mesh" else (0, 1)
    others = [(e, MOTIF_KS[k % len(MOTIF_KS)]) for k, e in enumerate(edges) if e != stressed]
    reff = effective_resistance(n, others, *stressed)
    wstar = Fraction(0) if reff is None else 1 / reff
    return stressed, others, wstar


def motif_weight(wstar, p, j):
    if wstar == 0:
        return quantize(Fraction(j, 2 ** p))
    return quantize(wstar * (1 + Fraction(j, 2 ** p)))


def motif_matrix(kind, n, w):
    stressed, others, wstar = motif_setup(kind, n)
    L = grounded(laplacian(n, others + [(stressed, -w)]))
    return L, wstar


# --------------------------------------------------------------------------
# Surface 2: conjunction geometry
# --------------------------------------------------------------------------
QUATS = [(3, 1, -2, 5), (7, -4, 1, 2), (1, 1, 1, 1), (5, 2, 3, -1), (2, -3, 7, 4),
         (9, 1, 1, -6), (4, 4, -1, 3), (1, 8, -2, 2)]
GEOMS = {"radial": (Fraction(3), Fraction(1, 2)), "along": (Fraction(1, 10), Fraction(3)),
         "mixed": (Fraction(2), Fraction(2))}


def quat_rot(a, b, c, d):
    a, b, c, d = map(Fraction, (a, b, c, d))
    s = a * a + b * b + c * c + d * d
    return [[(a * a + b * b - c * c - d * d) / s, 2 * (b * c - a * d) / s, 2 * (b * d + a * c) / s],
            [2 * (b * c + a * d) / s, (a * a - b * b + c * c - d * d) / s, 2 * (c * d - a * b) / s],
            [2 * (b * d - a * c) / s, 2 * (c * d + a * b) / s, (a * a - b * b - c * c + d * d) / s]]


def rot_x(m):
    c = (1 - m * m) / (1 + m * m)
    s = 2 * m / (1 + m * m)
    z, o = Fraction(0), Fraction(1)
    return [[o, z, z], [z, c, -s], [z, s, c]]


def conj_cov(aniso, m):
    """Combined RTN covariance and radial variance; aniso is an int or 'well'."""
    R = rot_x(m)
    if aniso == "well":
        D1 = diag([100, 400, 225])
        D2 = diag([144, 900, 400])
    else:
        t1 = Fraction(10 ** 8)
        r1 = t1 / int(aniso)
        D1 = diag([r1, t1, Fraction(900)])
        D2 = diag([4 * r1, 4 * t1, Fraction(2500)])
    C2 = mul(mul(R, D2), tr(R))
    C = [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(D1, C2)]
    return C, D1[0][0] + D2[0][0]


def screen_data(aniso, m, frame, geom, eta):
    """Exact geometry (C, r) and the binary64 data (Cd, rd, R2d) LAPACK receives."""
    C, lam_R = conj_cov(aniso, m)
    kR, kT = GEOMS[geom]
    rhoR = kR * sqrt_lo(lam_R)
    rhoT = kT * sqrt_lo(C[1][1])
    r = [rhoR, rhoT, m * rhoT]
    if frame == "eci":
        Q = quat_rot(*QUATS[0])
        C = mul(mul(Q, C), tr(Q))
        r = matvec(Q, r)
    Cd, rdd = rd(C), rdv(r)
    x = [row[0] for row in gm.solve_exact(Cd, [[v] for v in rdd])]
    d2 = dot(rdd, x)
    R2d = gm.round_binary64(d2 * (1 + eta))
    return C, r, Cd, rdd, R2d


def bordered(Cd, rdd, R2d):
    return [list(Cd[i]) + [rdd[i]] for i in range(3)] + [list(rdd) + [R2d]]


def validity_matrix(qi, rho, sgn):
    Q = quat_rot(*QUATS[qi])
    lam = [Fraction(10 ** 8), Fraction(10 ** 4), sgn * rho * 10 ** 8]
    C = mul(mul(Q, diag(lam)), tr(Q))
    return C, rd(C)


def null_choice(n_rows, n_pick, seed):
    """Deterministic uniform choice of n_pick of n_rows indices for the matched-rate
    random-escalation null: rank indices by SHA-256 of 'seed:index'."""
    keyed = sorted(range(n_rows), key=lambda i: hashlib.sha256(("%d:%d" % (seed, i)).encode()).hexdigest())
    return set(keyed[:n_pick])
