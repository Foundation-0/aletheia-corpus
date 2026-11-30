"""S236 independent pure-integer oracle (zero code shared with s236_exact_core).

Different algorithms on purpose: cleared-denominator integer gauge algebra,
closed-form Schur determinants, Chebyshev-Newton recurrences, Euler-criterion
Legendre sums, difference-set SRG counts, bitmask GF(2) elimination, and the
closed-form half-tie characterisation 4x + 1 in {q, 3q}.
"""
from __future__ import annotations


def _gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def _q(num: int, den: int) -> str:
    if den == 0:
        raise ZeroDivisionError("zero denominator")
    if den < 0:
        num, den = -num, -den
    g = _gcd(num, den)
    num, den = num // g, den // g
    return str(num) if den == 1 else str(num) + "/" + str(den)


def _vdot(a: list, b: list) -> int:
    return sum(x * y for x, y in zip(a, b))


def _sq(x: int) -> int:
    return x * x


def _gauge(a: int, b: int, c: int, U: list, V: list, D: int, W: list, P: list) -> dict:
    if c == 0 or a * a + b * b != c * c:
        raise ValueError("not Pythagorean")
    if D <= 0 or _vdot(U, U) != D * D or _vdot(V, V) != D * D or _vdot(U, V) != 0:
        raise ValueError("not orthonormal spike")
    E = c * D
    U2 = [a * x + b * y for x, y in zip(U, V)]
    V2 = [-b * x + a * y for x, y in zip(U, V)]
    lam2 = 10  # 2 * lambda with lambda = 5, sigma^2 = 1/2 -> common denominator 2
    N2 = [[lam2 * (U2[i] * U2[j] + V2[i] * V2[j]) + (E * E if i == j else 0) for j in range(3)] for i in range(3)]
    N = [[lam2 * (U[i] * U[j] + V[i] * V[j]) + (D * D if i == j else 0) for j in range(3)] for i in range(3)]
    den2 = 2 * E * E
    shadow_equal = all(N2[i][j] * (2 * D * D) == N[i][j] * den2 for i in range(3) for j in range(3))
    axis_moved = any(U2[i] * D != U[i] * E for i in range(3))
    cap2 = _sq(_vdot(P, U2)) + _sq(_vdot(P, V2))
    cap0 = _sq(_vdot(P, U)) + _sq(_vdot(P, V))
    bulk_num = sum(W[i] * N2[i][j] * W[j] for i in range(3) for j in range(3))
    return {
        "shadow_equal": shadow_equal,
        "axis_moved": axis_moved,
        "trace": _q(sum(_sq(U2[i]) + _sq(V2[i]) for i in range(3)), E * E),
        "frobenius": _q(sum(_sq(N2[i][j]) for i in range(3) for j in range(3)), den2 * den2),
        "bulk_energy": _q(bulk_num, D * D * den2),
        "captured": _q(cap2, E * E),
        "captured_invariant": cap2 * D * D == cap0 * E * E,
        "schur": _q(N2[0][0] * N2[2][2] - _sq(N2[0][2]), den2 * den2),
    }


def _schur2(a: int, b: int, c: int, beta: int, gamma: int) -> dict:
    if a <= 0 or a * c - b * b <= 0:
        raise ValueError("not positive definite")
    closed = _q(gamma * gamma * (a * c - b * b), a)
    return {"bias": _q(gamma * b, a), "excess": closed, "gamma2_schur": closed}


def _schur3(S: list, gamma: int) -> dict:
    det_a = S[0][0] * S[1][1] - S[0][1] * S[1][0]
    det_s = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1])
             - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
             + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0]))
    if S[0][0] <= 0 or det_a <= 0 or det_s <= 0:
        raise ValueError("not positive definite")
    closed = _q(gamma * gamma * det_s, det_a)
    return {"excess": closed, "gamma2_schur": closed}


def _turan(pairs: list, r: int, kmax: int) -> dict:
    if r <= 0:
        raise ValueError("bad radius")
    for x, y in pairs:
        if x * x + y * y != r * r:
            raise ValueError("not on radius")
    per = []
    for x, _y in pairs:
        seq = [2, 2 * x]
        while len(seq) <= kmax:
            seq.append(2 * x * seq[-1] - r * r * seq[-2])
        per.append(seq[: kmax + 1])
    sums = [sum(s[k] for s in per) for k in range(kmax + 1)]
    bounds = [2 * len(pairs)]
    while len(bounds) <= kmax:
        bounds.append(bounds[-1] * r)
    ok = all(abs(sums[k]) <= bounds[k] for k in range(kmax + 1))
    return {"sums": sums, "ceiling_ok": ok}


def _modpow(base: int, exp: int, mod: int) -> int:
    result, base = 1, base % mod
    while exp:
        if exp & 1:
            result = result * base % mod
        base = base * base % mod
        exp >>= 1
    return result


def _legendre(v: int, p: int) -> int:
    v %= p
    if v == 0:
        return 0
    return 1 if _modpow(v, (p - 1) >> 1, p) == 1 else -1


def _hasse(p: int) -> int:
    return -sum(_legendre(x * x * x + x + 1, p) for x in range(p))


def _paley(p: int) -> dict:
    if p < 5 or p % 4 != 1 or any(p % d == 0 for d in range(2, p)):
        raise ValueError("not a Paley prime")
    qr = sorted({x * x % p for x in range(1, p)})
    qrs = set(qr)
    k = (p - 1) >> 1
    lam, mu = (p - 5) >> 2, (p - 1) >> 2
    ok = k * (k - 1 - lam) == (p - 1 - k) * mu
    for d in range(1, p):
        common = sum(1 for s in qr if (s - d) % p in qrs)
        ok = ok and common == (lam if d in qrs else mu)
    av_sq = 0
    for i in range(p):
        diff = (1 if (-i) % p in qrs else 0) - (1 if (1 - i) % p in qrs else 0)
        av_sq += diff * diff
    rayleigh_ok = av_sq <= 8 * (k - 1)
    rhs = 16 * (k - 1) - p - 1
    return {
        "k": len(qr),
        "srg_identity": ok and len(qr) == k,
        "rayleigh_ok": rayleigh_ok,
        "ramanujan": ok and rayleigh_ok and rhs >= 0 and 4 * p <= rhs * rhs,
    }


def _bb144() -> dict:
    l, m = 12, 6
    n = l * m

    def sh(var: str, e: int, idx: int) -> int:
        i, j = idx // m, idx % m
        return ((i + e) % l) * m + j if var == "x" else i * m + (j + e) % m

    a_terms = [("x", 3), ("y", 1), ("y", 2)]
    b_terms = [("y", 3), ("x", 1), ("x", 2)]

    def row(terms: list, idx: int) -> int:
        mask = 0
        for var, e in terms:
            mask ^= 1 << sh(var, e, idx)
        return mask

    def col(terms: list, jdx: int) -> int:
        mask = 0
        for k in range(n):
            for var, e in terms:
                if sh(var, e, k) == jdx:
                    mask ^= 1 << k
        return mask

    hx = [row(a_terms, i) | (row(b_terms, i) << n) for i in range(n)]
    hz = [col(b_terms, j) | (col(a_terms, j) << n) for j in range(n)]
    nonzero = sum(1 for x in hx for z in hz if (x & z).bit_count() & 1)

    def rank(rows: list) -> int:
        basis: dict = {}
        for r in rows:
            while r:
                top = r.bit_length() - 1
                if top not in basis:
                    basis[top] = r
                    break
                r ^= basis[top]
        return len(basis)

    rx, rz = rank(hx), rank(hz)
    return {
        "n": 2 * n,
        "rows": len(hx),
        "entries": len(hx) * len(hz),
        "nonzero": nonzero,
        "row_weights": sorted({r.bit_count() for r in hx + hz}),
        "rank_x": rx,
        "rank_z": rz,
        "k": 2 * n - rx - rz,
    }


def _half_tie(q: int) -> dict:
    if q % 2 == 0 or q < 3:
        raise ValueError("even or small modulus")
    wit = sorted(x for x in {(q - 1) >> 2, (3 * q - 1) >> 2} if 4 * x + 1 in (q, 3 * q) and x < q)

    def rnd(x: int) -> int:
        t, r = (2 * x) // q, (2 * x) % q
        return t + (1 if 2 * r >= q else 0)

    return {
        "witnesses": wit,
        "naive_eq_rhu_all": all(rnd(x) == (2 * x + q // 2) // q for x in range(q)),
        "plus_eq_rhu_all": all(rnd(x) == (2 * x + (q + 1) // 2) // q for x in range(q)),
    }


SPIKES_INT = {
    "axes": ([1, 0, 0], [0, 1, 0], 1, [0, 0, 1]),
    "skew": ([2, 2, 1], [-2, 1, 2], 3, [1, -2, 2]),
}


def oracle_summary() -> dict:
    gauge = {}
    for name, (U, V, D, W) in SPIKES_INT.items():
        for a, b, c in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (20, 21, 29)]:
            gauge[name + ":" + str(a) + "," + str(b) + "," + str(c)] = _gauge(a, b, c, U, V, D, W, [1, 2, 3])
    return {
        "gauge": gauge,
        "schur2": [_schur2(*t) for t in [(2, 1, 2, 1, 1), (3, 1, 1, 2, -1), (5, 0, 2, 1, 3), (4, 2, 3, 1, 0)]],
        "schur3": _schur3([[2, 1, 1], [1, 2, 1], [1, 1, 2]], 2),
        "turan": [_turan([(3, 4), (4, 3), (0, 5), (-5, 0)], 5, 8), _turan([(5, 12), (12, -5)], 13, 6)],
        "hasse": {str(p): _hasse(p) for p in [5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43]},
        "paley": {str(p): _paley(p) for p in [13, 17, 29, 37]},
        "bb144": _bb144(),
        "half_tie": {str(q): _half_tie(q) for q in [3329, 3331, 7681, 12289]},
    }
