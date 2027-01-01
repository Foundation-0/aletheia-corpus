"""Rational obstruction for the e^3 Kepler harmonics on the equant family.

Pure int / Fraction. Geometry spot-check is float64 and is reported separately.
No SymPy, no series reversion: the Fourier polynomials are the ones already
written to series_coefficients.json by equant_series.py.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
F = Fraction

# Neon drop, absolute theta_alpha(M) - M on beta = 2 - alpha.
# Keys: harmonic -> degree -> alpha power -> Fraction.
NEON = {
    1: {
        1: {0: F(2)},
        3: {0: F(1), 1: F(-3), 2: F(5, 4)},
        5: {0: F(3, 2), 1: F(-5), 2: F(33, 4), 3: F(-21, 4), 4: F(35, 32)},
    },
    2: {
        2: {1: F(1)},
        4: {2: F(-2), 3: F(1)},
    },
    3: {
        3: {0: F(-1, 3), 1: F(1), 2: F(1, 4)},
        5: {0: F(-3, 4), 1: F(5, 2), 2: F(-37, 8), 3: F(9, 8), 4: F(21, 64)},
    },
    4: {
        4: {2: F(1)},
    },
    5: {
        5: {0: F(3, 20), 1: F(-1, 2), 2: F(9, 8), 3: F(3, 8), 4: F(-1, 64)},
    },
}

KEPLER = {
    1: {1: F(2), 3: F(-1, 4), 5: F(5, 96)},
    2: {2: F(5, 4), 4: F(-11, 24)},
    3: {3: F(13, 12), 5: F(-43, 64)},
    4: {4: F(103, 96)},
    5: {5: F(1097, 960)},
}


def load_family() -> dict[int, dict[int, dict[int, F]]]:
    raw = json.loads((HERE / "series_coefficients.json").read_text())
    fam = {}
    for hs, degs in raw["family_beta_eq_2_minus_alpha"].items():
        fam[int(hs)] = {
            int(ds): {int(ps): F(cs) for ps, cs in powers.items()}
            for ds, powers in degs.items()
        }
    return fam


def v_p(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("valuation of zero")
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def sylvester_resultant(a: int, b: int, c: int, d: int, e: int, f: int) -> int:
    """Resultant of a x^2 + b x + c and d x^2 + e x + f, via Laplace expansion."""
    m = [
        [a, b, c, 0],
        [0, a, b, c],
        [d, e, f, 0],
        [0, d, e, f],
    ]

    def det(rows: list[list[int]]) -> int:
        n = len(rows)
        if n == 1:
            return rows[0][0]
        total = 0
        for j in range(n):
            minor = [row[:j] + row[j + 1 :] for row in rows[1:]]
            total += (1 if j % 2 == 0 else -1) * rows[0][j] * det(minor)
        return total

    return det(m)


def equant_theta(M: np.ndarray, ecc: float, alpha: float, beta: float) -> np.ndarray:
    p = alpha * ecc
    q = beta * ecc
    c = np.cos(M)
    s = np.sin(M)
    t = q * c + np.sqrt(1.0 - (q * s) ** 2)
    return np.atan2(s * t, -q + t * c - p)


def kepler_v(M: np.ndarray, ecc: float) -> np.ndarray:
    E = np.array(M, dtype=np.float64, copy=True)
    for _ in range(12):
        f = E - ecc * np.sin(E) - M
        E = E - f / (1.0 - ecc * np.cos(E))
    sv = math.sqrt(1.0 - ecc * ecc) * np.sin(E)
    cv = np.cos(E) - ecc
    return np.atan2(sv, cv)


def wrap(d: np.ndarray) -> np.ndarray:
    return (d + np.pi) % (2.0 * np.pi) - np.pi


def eval_family(fam: dict, alpha: F, ecc: float, M: np.ndarray, order: int) -> np.ndarray:
    acc = np.zeros_like(M, dtype=np.float64)
    a = float(alpha)
    for h, degs in fam.items():
        for deg, powers in degs.items():
            if deg > order:
                continue
            coef = 0.0
            for pw, c in powers.items():
                coef += float(c) * a**pw
            acc += coef * (ecc**deg) * np.sin(h * M)
    return acc


def main() -> None:
    fam = load_family()
    mismatch = []
    for h, degs in NEON.items():
        for deg, powers in degs.items():
            got = fam.get(h, {}).get(deg, {})
            if got != powers:
                mismatch.append((h, deg, {p: str(c) for p, c in got.items()}))
        extra = set(fam.get(h, {})) - set(degs)
        if extra:
            mismatch.append((h, "extra", sorted(extra)))
    if mismatch:
        raise SystemExit(f"family JSON != neon list: {mismatch}")

    # Residuals: family minus Kepler, e^3 harmonics.
    def coef(h: int, deg: int) -> dict[int, F]:
        return dict(fam[h][deg])

    sinM = coef(1, 3)
    sinM[0] = sinM.get(0, F(0)) - KEPLER[1][3]
    sin3 = coef(3, 3)
    sin3[0] = sin3.get(0, F(0)) - KEPLER[3][3]
    assert sinM == {0: F(5, 4), 1: F(-3), 2: F(5, 4)}, sinM
    assert sin3 == {0: F(-17, 12), 1: F(1), 2: F(1, 4)}, sin3

    # Cleared quadratics in alpha = p/q.
    # 5/4 a^2 - 3 a + 5/4 = 0  ->  5 p^2 - 12 p q + 5 q^2 = 0
    # 1/4 a^2 + a - 17/12 = 0  ->  3 p^2 + 12 p q - 17 q^2 = 0
    # Completed-square identities (polynomial, all integer p, q).
    # Checked by expansion, then used as the descent input.
    def quad_sinM(p: int, q: int) -> int:
        return 5 * p * p - 12 * p * q + 5 * q * q

    def quad_sin3(p: int, q: int) -> int:
        return 3 * p * p + 12 * p * q - 17 * q * q

    def gap_sinM(p: int, q: int) -> int:
        return (5 * p - 6 * q) ** 2 - 11 * q * q

    def gap_sin3(p: int, q: int) -> int:
        return (3 * p + 6 * q) ** 2 - 87 * q * q

    for p in range(-6, 7):
        for q in range(-6, 7):
            assert gap_sinM(p, q) == 5 * quad_sinM(p, q)
            assert gap_sin3(p, q) == 3 * quad_sin3(p, q)

    # Mod-3: squares are 0, 1. 11 ≡ 2, so 11 q^2 is a square mod 3 only if 3|q.
    squares3 = {(i * i) % 3 for i in range(3)}
    assert squares3 == {0, 1}
    blocked3 = []
    for q in range(3):
        rhs = (11 * q * q) % 3
        if rhs not in squares3:
            blocked3.append(q)
    assert blocked3 == [1, 2]
    # If 3|q and the quadratic vanishes, then 5 p^2 ≡ 0 (mod 3). 5 ≡ 2, inverse 2, so p^2 ≡ 0.
    for p in range(3):
        if (5 * p * p) % 3 == 0:
            assert p % 3 == 0

    # Mod-5: residues 0, 1, 4. 87 ≡ 2, and 2 times a nonzero square is 2 or 3.
    squares5 = {(i * i) % 5 for i in range(5)}
    assert squares5 == {0, 1, 4}
    assert 87 % 5 == 2
    blocked5 = []
    for q in range(1, 5):
        rhs = (2 * ((q * q) % 5)) % 5
        assert rhs not in squares5
        blocked5.append(q)
    assert blocked5 == [1, 2, 3, 4]
    # If 5|q and the quadratic vanishes, 3 p^2 ≡ 0 (mod 5). Inverse of 3 mod 5 is 2.
    for p in range(5):
        if (3 * p * p) % 5 == 0:
            assert p % 5 == 0

    # One-step valuation: 11 q^2 and 87 q^2 have an odd prime power for every q != 0,
    # so neither is a square. Descent is the same fact read one prime at a time.
    for q in range(1, 400):
        assert v_p(11 * q * q, 11) == 1 + 2 * v_p(q, 11)
        assert v_p(87 * q * q, 3) == 1 + 2 * v_p(q, 3)
        assert v_p(87 * q * q, 29) == 1 + 2 * v_p(q, 29)
        assert math.isqrt(11 * q * q) ** 2 != 11 * q * q
        assert math.isqrt(87 * q * q) ** 2 != 87 * q * q

    # No common root. Eliminating p^2 leaves 4 q (25 q - 24 p).
    # The only candidate ratio is p/q = 25/24, and both forms are nonzero there.
    for p in range(-8, 9):
        for q in range(-8, 9):
            combo = 3 * quad_sinM(p, q) - 5 * quad_sin3(p, q)
            assert combo == 4 * q * (25 * q - 24 * p)
    assert quad_sinM(25, 24) == -1195
    assert quad_sin3(25, 24) == -717
    # Any common integer zero has 24 p = 25 q, hence p = 25 t, q = 24 t,
    # and Q_sinM = -1195 t^2. The Sylvester resultant is the same prime:
    # -3824 = -16 * 239 and -1195 = -5 * 239.
    resultant = sylvester_resultant(5, -12, 5, 3, 12, -17)
    assert resultant == -3824
    assert math.gcd(1195, 3824) == 239

    # alpha = 5/4 kills e^2 and misses both e^3 harmonics.
    a = F(5, 4)
    rM = sum(c * a**pw for pw, c in sinM.items())
    r3 = sum(c * a**pw for pw, c in sin3.items())
    assert rM == F(-35, 64)
    assert r3 == F(43, 192)
    # e^2 coefficient on the family is alpha, unique root of (alpha - 5/4) once
    # the Kepler 5/4 is subtracted: residual e^2 is alpha - 5/4.
    e2 = fam[2][2]
    assert e2 == {1: F(1)}
    assert KEPLER[2][2] == F(5, 4)

    # Geometry: truncation through e^5 vs the circle, one point and a grid.
    point_err = {}
    M_point = np.array([0.73])
    for label, alpha in (("1", F(1)), ("5/4", F(5, 4)), ("7/10", F(7, 10))):
        beta = 2 - float(alpha)
        pred = eval_family(fam, alpha, 0.01, M_point, order=5)
        th = equant_theta(M_point, 0.01, float(alpha), beta)
        err = float(wrap(th - M_point - pred)[0])
        point_err[label] = err
    grid = np.linspace(0.0, 2.0 * np.pi, 2048, endpoint=False)
    grid_err = {}
    for label, alpha in (("1", F(1)), ("5/4", F(5, 4)), ("7/10", F(7, 10))):
        beta = 2 - float(alpha)
        pred = eval_family(fam, alpha, 0.01, grid, order=5)
        th = equant_theta(grid, 0.01, float(alpha), beta)
        grid_err[label] = float(np.max(np.abs(wrap(th - grid - pred))))

    # Vicarious cubic residual vs Kepler at e = 1e-3.
    ecc = 1e-3
    Mg = np.linspace(0.05, 2.0 * np.pi - 0.05, 3600, endpoint=False)
    th = equant_theta(Mg, ecc, 1.25, 0.75)
    vk = kepler_v(Mg, ecc)
    cubic = ecc**3 * (float(F(-35, 64)) * np.sin(Mg) + float(F(43, 192)) * np.sin(3 * Mg))
    resid = wrap(th - vk)
    cubic_gap = float(np.max(np.abs(resid - cubic)))
    # Full residual series through e^5 at alpha = 5/4, from the same JSON.
    res_raw = json.loads((HERE / "series_coefficients.json").read_text())[
        "residual_alpha_5_4_equant_minus_kepler"
    ]
    full = np.zeros_like(Mg)
    for hs, degs in res_raw.items():
        h = int(hs)
        for ds, cs in degs.items():
            full += float(F(cs)) * (ecc ** int(ds)) * np.sin(h * Mg)
    full_gap = float(np.max(np.abs(resid - full)))

    receipt = {
        "family_matches_neon_through_e5": True,
        "sinM_residual_e3": {str(p): str(c) for p, c in sorted(sinM.items())},
        "sin3_residual_e3": {str(p): str(c) for p, c in sorted(sin3.items())},
        "identity_sinM": "(5p-6q)^2 - 11 q^2 = 5 (5p^2 - 12 p q + 5 q^2)",
        "identity_sin3": "(3p+6q)^2 - 87 q^2 = 3 (3p^2 + 12 p q - 17 q^2)",
        "mod3_blocked_q_residues": blocked3,
        "mod5_blocked_q_residues": blocked5,
        "valuation": "v_11(11 q^2)=1+2 v_11(q) odd; v_3(87 q^2) and v_29(87 q^2) odd for every q!=0",
        "eliminant": "3 Q_M - 5 Q_3 = 4 q (25 q - 24 p); common zero => p=25t, q=24t, Q_M=-1195 t^2",
        "at_25_over_24": {"Q_sinM": -1195, "Q_sin3": -717},
        "resultant_sinM_sin3": resultant,
        "shared_prime": 239,
        "alpha_5_4": {"sinM": "-35/64", "sin3M": "43/192"},
        "geometry_e_0.01_M_0.73": point_err,
        "geometry_e_0.01_grid_max": grid_err,
        "vicarious_e_1e-3_cubic_max_abs": cubic_gap,
        "vicarious_e_1e-3_through_e5_max_abs": full_gap,
        "integer_square_scan_q": 399,
    }
    out = HERE / "rational_cubic.json"
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
