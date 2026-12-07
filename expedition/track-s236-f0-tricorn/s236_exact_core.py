"""S236 exact pure-Q core (fractions.Fraction / int only; zero float, zero `/`).

Theorems A-E of the S236 Foundation-0 tri-cornerstone track, evaluated exactly.
Every refusal raises `ExactFail(code, detail)` with a stable semantic code.
"""
from __future__ import annotations

from fractions import Fraction


class ExactFail(Exception):
    """Exact-arithmetic refusal with a semantic code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code


# ----------------------------------------------------------------------------- linear algebra over Q

def dot(u: list, v: list) -> Fraction:
    return sum((Fraction(x) * y for x, y in zip(u, v)), Fraction(0))


def outer_sum(pairs: list) -> list:
    d = len(pairs[0][0])
    return [[sum((Fraction(p[i]) * q[j] for p, q in pairs), Fraction(0)) for j in range(d)] for i in range(d)]


def shadow(lam: Fraction, sigma2: Fraction, u: list, v: list) -> list:
    spike = outer_sum([(u, u), (v, v)])
    d = len(u)
    return [[lam * spike[i][j] + (sigma2 if i == j else 0) for j in range(d)] for i in range(d)]


def quad(M: list, w: list) -> Fraction:
    return dot(w, [dot(row, w) for row in M])


def gauge_rotate(a: int, b: int, c: int, u: list, v: list) -> tuple:
    """Exact Pythagorean gauge R(a/c, b/c) on span{u, v}; refuses non-orthogonal gauges."""
    if c == 0 or a * a + b * b != c * c:
        raise ExactFail("NON_ORTHOGONAL_GAUGE", str((a, b, c)))
    ca = Fraction(a, c)
    sa = Fraction(b, c)
    u2 = [ca * x + sa * y for x, y in zip(u, v)]
    v2 = [-sa * x + ca * y for x, y in zip(u, v)]
    return u2, v2


def require_orthonormal(u: list, v: list) -> None:
    if dot(u, u) != 1 or dot(v, v) != 1 or dot(u, v) != 0:
        raise ExactFail("NOT_ORTHONORMAL_SPIKE", "spike pair must be orthonormal")


def gauge_report(a: int, b: int, c: int, u: list, v: list, lam: Fraction, sigma2: Fraction,
                 bulk: list, probe: list) -> dict:
    """Theorems A/B on one spike pair and gauge: invariants of the rotated shadow vs the original."""
    require_orthonormal(u, v)
    u2, v2 = gauge_rotate(a, b, c, u, v)
    M = shadow(lam, sigma2, u, v)
    M2 = shadow(lam, sigma2, u2, v2)
    P2 = outer_sum([(u2, u2), (v2, v2)])
    frob = sum((x * x for row in M2 for x in row), Fraction(0))
    captured = dot(probe, u2) * dot(probe, u2) + dot(probe, v2) * dot(probe, v2)
    captured0 = dot(probe, u) * dot(probe, u) + dot(probe, v) * dot(probe, v)
    schur = M2[0][0] * M2[2][2] - M2[0][2] * M2[0][2]
    return {
        "shadow_equal": M2 == M,
        "axis_moved": u2 != u,
        "trace": str(P2[0][0] + P2[1][1] + P2[2][2]),
        "frobenius": str(frob),
        "bulk_energy": str(quad(M2, bulk)),
        "captured": str(captured),
        "captured_invariant": captured == captured0,
        "schur": str(schur),
    }


# ----------------------------------------------------------------------------- Theorem C

def schur_omitted2(a: int, b: int, c: int, beta: int, gamma: int) -> dict:
    if a <= 0 or a * c - b * b <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", str((a, b, c)))
    cov = beta * a + gamma * b
    var = beta * beta * a + 2 * beta * gamma * b + gamma * gamma * c
    excess = var - Fraction(cov * cov, a)
    return {
        "bias": str(Fraction(cov, a) - beta),
        "excess": str(excess),
        "gamma2_schur": str(gamma * gamma * (c - Fraction(b * b, a))),
    }


def schur_omitted3(S: list, beta: list, gamma: int) -> dict:
    p, q, s = S[0]
    r, t, c = S[1][1], S[1][2], S[2][2]
    det_a = p * r - q * q
    det_s = p * (r * c - t * t) - q * (q * c - t * s) + s * (q * t - r * s)
    if p <= 0 or det_a <= 0 or det_s <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", "3x3 block")
    inv = [[Fraction(r, det_a), Fraction(-q, det_a)], [Fraction(-q, det_a), Fraction(p, det_a)]]
    g = [p * beta[0] + q * beta[1] + gamma * s, q * beta[0] + r * beta[1] + gamma * t]
    bvec = [s, t]
    var = (beta[0] * beta[0] * p + 2 * beta[0] * beta[1] * q + beta[1] * beta[1] * r
           + 2 * gamma * (beta[0] * s + beta[1] * t) + gamma * gamma * c)
    explained = sum((g[i] * inv[i][j] * g[j] for i in range(2) for j in range(2)), Fraction(0))
    schur = c - sum((bvec[i] * inv[i][j] * bvec[j] for i in range(2) for j in range(2)), Fraction(0))
    return {"excess": str(var - explained), "gamma2_schur": str(gamma * gamma * schur)}


# ----------------------------------------------------------------------------- Theorem D

def ipow(base: int, k: int) -> int:
    out = 1
    for _ in range(k):
        out = out * base
    return out


def gi_mul(z: tuple, w: tuple) -> tuple:
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def turan_power_sums(pairs: list, r: int, kmax: int) -> dict:
    if r <= 0:
        raise ExactFail("BAD_RADIUS", str(r))
    for x, y in pairs:
        if x * x + y * y != r * r:
            raise ExactFail("NOT_ON_RADIUS", str((x, y)))
    sums = []
    ceiling_ok = True
    powers = [(1, 0) for _ in pairs]
    for k in range(kmax + 1):
        s_k = sum(2 * z[0] for z in powers)
        sums.append(s_k)
        bound = 2 * len(pairs) * ipow(r, k)
        ceiling_ok = ceiling_ok and s_k * s_k <= bound * bound
        powers = [gi_mul(z, w) for z, w in zip(pairs, powers)]
    return {"sums": sums, "ceiling_ok": ceiling_ok}


def require_ramanujan(p: int, ap: int) -> None:
    if ap * ap > 4 * p:
        raise ExactFail("RAMANUJAN_BOUND_VIOLATED", str((p, ap)))


def hasse_ap(p: int) -> int:
    """a_p = p + 1 - #E(F_p) for E: y^2 = x^3 + x + 1 by brute-force point count."""
    squares = [0] * p
    for y in range(p):
        squares[(y * y) % p] += 1
    affine = sum(squares[(x * x * x + x + 1) % p] for x in range(p))
    ap = p - affine
    require_ramanujan(p, ap)
    return ap


def paley_report(p: int) -> dict:
    if p < 5 or p % 4 != 1 or any(p % d == 0 for d in range(2, p)):
        raise ExactFail("NOT_PALEY_MODULUS", str(p))
    qr = {(x * x) % p for x in range(1, p)}
    A = [[1 if (j - i) % p in qr else 0 for j in range(p)] for i in range(p)]
    k = len(qr)
    mu = (p - 1) // 4
    A2 = [[sum(A[i][m] * A[m][j] for m in range(p)) for j in range(p)] for i in range(p)]
    srg = all(A2[i][j] + A[i][j] - (mu if i == j else 0) == mu for i in range(p) for j in range(p))
    # From A^2 + A - mu*I = mu*J, nontrivial eigenvalues satisfy theta^2 + theta - mu = 0,
    # so |theta| <= (sqrt(p) + 1) / 2. Ramanujan |theta| <= 2*sqrt(k - 1) holds iff
    # 16*(k - 1) - (p + 1) >= 2*sqrt(p). Also check ||A v||^2 <= 4*(k - 1)*||v||^2 on v perp 1.
    v = [1, -1] + [0] * (p - 2)
    Av = [sum(A[i][j] * v[j] for j in range(p)) for i in range(p)]
    rayleigh_ok = sum(x * x for x in Av) <= 4 * (k - 1) * sum(x * x for x in v)
    gap = 16 * (k - 1) - p - 1
    return {
        "k": k,
        "srg_identity": srg,
        "rayleigh_ok": rayleigh_ok,
        "ramanujan": srg and rayleigh_ok and gap >= 0 and 4 * p <= gap * gap,
    }


# ----------------------------------------------------------------------------- Theorem E

def bb_matrices(l: int, m: int, a_terms: list, b_terms: list) -> tuple:
    """Bivariate-bicycle A, B as 0/1 matrices on Z_l x Z_m; terms are ('x', e) / ('y', e)."""
    n = l * m

    def mono(var: str, e: int) -> list:
        rows = []
        for idx in range(n):
            i, j = idx // m, idx % m
            tgt = ((i + e) % l) * m + j if var == "x" else i * m + (j + e) % m
            rows.append([1 if col == tgt else 0 for col in range(n)])
        return rows

    def poly(terms: list) -> list:
        acc = [[0] * n for _ in range(n)]
        for var, e in terms:
            M = mono(var, e)
            acc = [[(acc[i][j] + M[i][j]) % 2 for j in range(n)] for i in range(n)]
        return acc

    return poly(a_terms), poly(b_terms)


def css_pair(A: list, B: list) -> tuple:
    n = len(A)
    HX = [A[i] + B[i] for i in range(n)]
    HZ = [[B[k][j] for k in range(n)] + [A[k][j] for k in range(n)] for j in range(n)]
    return HX, HZ


def css_nonzero(HX: list, HZ: list) -> int:
    return sum(1 for rx in HX for rz in HZ if sum(x * z for x, z in zip(rx, rz)) % 2)


def require_css(HX: list, HZ: list) -> int:
    bad = css_nonzero(HX, HZ)
    if bad:
        raise ExactFail("CSS_COMMUTATION_FAIL", str(bad) + " nonzero entries")
    return len(HX) * len(HZ)


def gf2_rank(rows: list) -> int:
    work = [list(r) for r in rows]
    rank = 0
    ncol = len(work[0])
    for col in range(ncol):
        piv = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if piv is None:
            continue
        work[rank], work[piv] = work[piv], work[rank]
        for i in range(len(work)):
            if i != rank and work[i][col]:
                work[i] = [(x + y) % 2 for x, y in zip(work[i], work[rank])]
        rank += 1
    return rank


def bb144_report() -> dict:
    A, B = bb_matrices(12, 6, [("x", 3), ("y", 1), ("y", 2)], [("y", 3), ("x", 1), ("x", 2)])
    HX, HZ = css_pair(A, B)
    entries = require_css(HX, HZ)
    nonzero = css_nonzero(HX, HZ)
    rx = gf2_rank(HX)
    rz = gf2_rank(HZ)
    return {
        "n": len(HX[0]),
        "rows": len(HX),
        "entries": entries,
        "nonzero": nonzero,
        "row_weights": sorted({sum(r) for r in HX + HZ}),
        "rank_x": rx,
        "rank_z": rz,
        "k": len(HX[0]) - rx - rz,
    }


def naive(q: int, x: int) -> int:
    return (2 * x + q // 2) // q


def plus(q: int, x: int) -> int:
    return (2 * x + (q + 1) // 2) // q


def rhu(q: int, x: int) -> int:
    return (4 * x + q) // (2 * q)


def half_tie_scan(q: int) -> dict:
    if q % 2 == 0 or q < 3:
        raise ExactFail("EVEN_MODULUS", str(q))
    witnesses = [x for x in range(q) if naive(q, x) != plus(q, x)]
    return {
        "witnesses": witnesses,
        "naive_eq_rhu_all": all(naive(q, x) == rhu(q, x) for x in range(q)),
        "plus_eq_rhu_all": all(plus(q, x) == rhu(q, x) for x in range(q)),
    }


def require_half_tie_witness(q: int, x: int) -> tuple:
    if naive(q, x) == plus(q, x):
        raise ExactFail("NOT_HALF_TIE_WITNESS", str((q, x)))
    return naive(q, x), plus(q, x)


# ----------------------------------------------------------------------------- canonical summary

THIRD = Fraction(1, 3)
SPIKES = {
    "axes": ([1, 0, 0], [0, 1, 0], [0, 0, 1]),
    "skew": ([2 * THIRD, 2 * THIRD, THIRD], [-2 * THIRD, THIRD, 2 * THIRD], [THIRD, -2 * THIRD, 2 * THIRD]),
}
TRIPLES = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (20, 21, 29)]
SCHUR2 = [(2, 1, 2, 1, 1), (3, 1, 1, 2, -1), (5, 0, 2, 1, 3), (4, 2, 3, 1, 0)]
SCHUR3 = ([[2, 1, 1], [1, 2, 1], [1, 1, 2]], [1, -1], 2)
TURAN = [([(3, 4), (4, 3), (0, 5), (-5, 0)], 5, 8), ([(5, 12), (12, -5)], 13, 6)]
HASSE_PRIMES = [5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43]
PALEY_PRIMES = [13, 17, 29, 37]
HALF_TIE_Q = [3329, 3331, 7681, 12289]


def summary() -> dict:
    lam = Fraction(5)
    sigma2 = Fraction(1, 2)
    probe = [1, 2, 3]
    gauge = {}
    for name, (u, v, w) in SPIKES.items():
        for a, b, c in TRIPLES:
            gauge[name + ":" + str(a) + "," + str(b) + "," + str(c)] = gauge_report(a, b, c, u, v, lam, sigma2, w, probe)
    return {
        "gauge": gauge,
        "schur2": [schur_omitted2(*t) for t in SCHUR2],
        "schur3": schur_omitted3(*SCHUR3),
        "turan": [turan_power_sums(*t) for t in TURAN],
        "hasse": {str(p): hasse_ap(p) for p in HASSE_PRIMES},
        "paley": {str(p): paley_report(p) for p in PALEY_PRIMES},
        "bb144": bb144_report(),
        "half_tie": {str(q): half_tie_scan(q) for q in HALF_TIE_Q},
    }
