"""Bounded exact series for the equant phase warp through O(e^5).

No symbolic engine. Coefficients are bivariate polynomials in (alpha, beta)
with rational coefficients, degree at most 5. Fourier multiplication is
truncated at harmonic 16 and total degree 6.

Geometry, pericenter convention, unit deferent:
  Earth at +p, equant at -q, p = alpha*e, q = beta*e.
  Mean anomaly M = arg(exp(i psi) + q)   (angle at the equant)
  Equated angle theta = arg(exp(i psi) - p)  (angle at the Earth)

Closed Fourier forms (convergent for p<1, q<1):
  M     = psi + sum_{n>=1} (-1)^n (q^n / n) sin(n psi)
  theta = psi + sum_{n>=1} (p^n / n) sin(n psi)
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

ORD = 6  # keep total degree < ORD, i.e. through e^5
MAX_H = 18
ARCSEC_PER_RAD = 180.0 * 3600.0 / math.pi
ARCMIN_PER_RAD = 180.0 * 60.0 / math.pi

F = Fraction


def poly_mul(a: dict, b: dict) -> dict:
    out: dict[tuple[int, int], Fraction] = {}
    for (i, j), ca in a.items():
        for (k, l), cb in b.items():
            deg = i + j + k + l
            if deg >= ORD:
                continue
            key = (i + k, j + l)
            out[key] = out.get(key, F(0)) + ca * cb
    return {k: v for k, v in out.items() if v}


def poly_add(a: dict, b: dict) -> dict:
    out = dict(a)
    for k, v in b.items():
        s = out.get(k, F(0)) + v
        if s:
            out[k] = s
        elif k in out:
            del out[k]
    return out


def poly_scale(a: dict, s: Fraction) -> dict:
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def poly_deg_shift_beta(n: int, scale: Fraction) -> dict:
    """Monomial scale * beta^n, which has degree n."""
    if n >= ORD or scale == 0:
        return {}
    return {(0, n): scale}


def poly_deg_shift_alpha(n: int, scale: Fraction) -> dict:
    if n >= ORD or scale == 0:
        return {}
    return {(n, 0): scale}


class FS:
    """Real Fourier series. cos[k], sin[k] map harmonic -> Poly (alpha, beta)."""

    def __init__(self) -> None:
        self.cos: dict[int, dict] = {}
        self.sin: dict[int, dict] = {}

    def add_mode(self, kind: str, harm: int, poly: dict) -> None:
        if not poly:
            return
        if kind == "cos":
            if harm < 0:
                harm = -harm
            bucket = self.cos
        else:
            if harm < 0:
                harm = -harm
                poly = poly_scale(poly, F(-1))
            if harm == 0:
                return
            bucket = self.sin
        if harm > MAX_H:
            return
        bucket[harm] = poly_add(bucket.get(harm, {}), poly)

    def copy(self) -> "FS":
        out = FS()
        out.cos = {k: dict(v) for k, v in self.cos.items()}
        out.sin = {k: dict(v) for k, v in self.sin.items()}
        return out

    def add(self, other: "FS") -> "FS":
        out = self.copy()
        for k, p in other.cos.items():
            out.add_mode("cos", k, p)
        for k, p in other.sin.items():
            out.add_mode("sin", k, p)
        return out

    def scale(self, s: Fraction) -> "FS":
        out = FS()
        for k, p in self.cos.items():
            out.add_mode("cos", k, poly_scale(p, s))
        for k, p in self.sin.items():
            out.add_mode("sin", k, poly_scale(p, s))
        return out

    def mul(self, other: "FS") -> "FS":
        out = FS()
        acos = list(self.cos.items())
        asin = list(self.sin.items())
        bcos = list(other.cos.items())
        bsin = list(other.sin.items())
        for k, pa in acos:
            for m, pb in bcos:
                prod = poly_mul(pa, pb)
                # cos A cos B = [cos(A-B) + cos(A+B)] / 2
                out.add_mode("cos", k - m, poly_scale(prod, F(1, 2)))
                out.add_mode("cos", k + m, poly_scale(prod, F(1, 2)))
        for k, pa in asin:
            for m, pb in bsin:
                prod = poly_mul(pa, pb)
                # sin A sin B = [cos(A-B) - cos(A+B)] / 2
                out.add_mode("cos", k - m, poly_scale(prod, F(1, 2)))
                out.add_mode("cos", k + m, poly_scale(prod, F(-1, 2)))
        for k, pa in asin:
            for m, pb in bcos:
                prod = poly_mul(pa, pb)
                # sin A cos B = [sin(A+B) + sin(A-B)] / 2
                out.add_mode("sin", k + m, poly_scale(prod, F(1, 2)))
                out.add_mode("sin", k - m, poly_scale(prod, F(1, 2)))
        for k, pa in acos:
            for m, pb in bsin:
                prod = poly_mul(pa, pb)
                # cos A sin B = [sin(A+B) - sin(B-A wait)] = [sin(B+A) + sin(B-A)] / 2
                # = [sin(A+B) + sin(B-A)] / 2 = [sin(A+B) - sin(A-B)] / 2
                out.add_mode("sin", k + m, poly_scale(prod, F(1, 2)))
                out.add_mode("sin", k - m, poly_scale(prod, F(-1, 2)))
        return out

    def strip(self) -> "FS":
        """Drop degree >= ORD and tiny harmonics. Already enforced on mul."""
        return self


def const_cos(poly: dict) -> FS:
    s = FS()
    s.add_mode("cos", 0, poly)
    return s


def basis_sin(harm: int) -> FS:
    s = FS()
    s.add_mode("sin", harm, {(0, 0): F(1)})
    return s


def basis_cos(harm: int) -> FS:
    s = FS()
    s.add_mode("cos", harm, {(0, 0): F(1)})
    return s


def cos_of_small(sigma: FS) -> FS:
    """cos(sigma) = 1 - sigma^2/2 + sigma^4/24, sigma = O(e)."""
    s2 = sigma.mul(sigma)
    s4 = s2.mul(s2)
    one = const_cos({(0, 0): F(1)})
    return one.add(s2.scale(F(-1, 2))).add(s4.scale(F(1, 24)))


def sin_of_small(sigma: FS) -> FS:
    """sin(sigma) = sigma - sigma^3/6 + sigma^5/120."""
    s2 = sigma.mul(sigma)
    s3 = s2.mul(sigma)
    s5 = s3.mul(s2)
    return sigma.add(s3.scale(F(-1, 6))).add(s5.scale(F(1, 120)))


def sin_n_psi(n: int, sigma: FS) -> FS:
    """sin(n (M + sigma))."""
    ns = sigma.scale(F(n))
    return basis_sin(n).mul(cos_of_small(ns)).add(basis_cos(n).mul(sin_of_small(ns)))


def mean_minus_M(sigma: FS) -> FS:
    """Geometric mean anomaly minus the coordinate M, given psi = M + sigma."""
    out = sigma.copy()
    for n in range(1, ORD):
        # (-1)^n * beta^n / n * sin(n psi)
        sign = F(1) if n % 2 == 0 else F(-1)
        weight = poly_deg_shift_beta(n, sign * F(1, n))
        term = sin_n_psi(n, sigma)
        # multiply every mode by the monomial weight
        scaled = FS()
        for k, p in term.cos.items():
            scaled.add_mode("cos", k, poly_mul(p, weight))
        for k, p in term.sin.items():
            scaled.add_mode("sin", k, poly_mul(p, weight))
        out = out.add(scaled)
    return out


def theta_minus_M(sigma: FS) -> FS:
    """Equated angle minus M, psi = M + sigma."""
    out = sigma.copy()
    for n in range(1, ORD):
        weight = poly_deg_shift_alpha(n, F(1, n))
        term = sin_n_psi(n, sigma)
        scaled = FS()
        for k, p in term.cos.items():
            scaled.add_mode("cos", k, poly_mul(p, weight))
        for k, p in term.sin.items():
            scaled.add_mode("sin", k, poly_mul(p, weight))
        out = out.add(scaled)
    return out


def invert_equant() -> FS:
    """sigma = psi - M such that the geometric mean anomaly equals M."""
    sigma = FS()
    for _ in range(ORD + 2):
        resid = mean_minus_M(sigma)
        sigma = sigma.add(resid.scale(F(-1)))
    return sigma


def specialize(poly: dict, alpha: Fraction, beta: Fraction) -> dict[int, Fraction]:
    """Return {degree: Fraction} after substituting alpha, beta."""
    acc: dict[int, Fraction] = {}
    for (i, j), c in poly.items():
        deg = i + j
        if deg >= ORD:
            continue
        acc[deg] = acc.get(deg, F(0)) + c * (alpha**i) * (beta**j)
    return {k: v for k, v in acc.items() if v}


def family_beta(poly: dict) -> dict[int, dict[int, Fraction]]:
    """Substitute beta = 2 - alpha. Return {degree: {power of alpha: Fraction}}."""
    # beta^j = (2 - alpha)^j = sum_{t=0}^{j} C(j,t) 2^{j-t} (-1)^t alpha^t
    acc: dict[int, dict[int, Fraction]] = {}
    for (i, j), c in poly.items():
        deg = i + j
        if deg >= ORD or c == 0:
            continue
        for t in range(j + 1):
            # binom(j,t) * 2^{j-t} * (-1)^t * alpha^{i+t}
            coef = c * F(math.comb(j, t)) * F(2 ** (j - t)) * (F(-1) ** t)
            pw = i + t
            bucket = acc.setdefault(deg, {})
            bucket[pw] = bucket.get(pw, F(0)) + coef
    return {d: {p: v for p, v in ps.items() if v} for d, ps in acc.items()}


def fmt_poly(poly: dict) -> str:
    if not poly:
        return "0"
    parts = []
    for (i, j) in sorted(poly, key=lambda t: (t[0] + t[1], t[0], t[1])):
        c = poly[(i, j)]
        mon = []
        if i:
            mon.append("alpha" if i == 1 else f"alpha^{i}")
        if j:
            mon.append("beta" if j == 1 else f"beta^{j}")
        m = "*".join(mon) if mon else "1"
        parts.append(f"({c})*{m}")
    return " + ".join(parts)


def fmt_family(fam: dict[int, Fraction]) -> str:
    if not fam:
        return "0"
    parts = []
    for p in sorted(fam):
        c = fam[p]
        if p == 0:
            parts.append(f"({c})")
        elif p == 1:
            parts.append(f"({c})*alpha")
        else:
            parts.append(f"({c})*alpha^{p}")
    return " + ".join(parts)


def fmt_powers(pows: dict[int, Fraction]) -> str:
    if not pows:
        return "0"
    parts = []
    for d in sorted(pows):
        c = pows[d]
        if d == 0:
            parts.append(f"({c})")
        elif d == 1:
            parts.append(f"({c})*e")
        else:
            parts.append(f"({c})*e^{d}")
    return " + ".join(parts)


def equant_theta(M: np.ndarray, ecc: float, alpha: float, beta: float) -> np.ndarray:
    p = alpha * ecc
    q = beta * ecc
    if abs(p) >= 1 or abs(q) >= 1:
        raise ValueError(f"point outside deferent p={p} q={q}")
    c = np.cos(M)
    s = np.sin(M)
    disc = 1.0 - (q * s) ** 2
    t = q * c + np.sqrt(np.maximum(disc, 0.0))
    px = -q + t * c
    py = t * s
    th = np.atan2(py, px - p)
    return np.mod(th, 2.0 * np.pi)


def kepler_v(M: np.ndarray, ecc: float) -> np.ndarray:
    E = np.array(M, dtype=np.float64, copy=True)
    for _ in range(50):
        f = E - ecc * np.sin(E) - M
        E = E - f / (1.0 - ecc * np.cos(E))
    sv = math.sqrt(max(0.0, 1.0 - ecc * ecc)) * np.sin(E)
    cv = np.cos(E) - ecc
    return np.mod(np.atan2(sv, cv), 2.0 * np.pi)


def wrap(d: np.ndarray) -> np.ndarray:
    return (d + np.pi) % (2.0 * np.pi) - np.pi


def eval_sine_series(coeffs: dict[int, dict[int, Fraction]], ecc: float, M: np.ndarray) -> np.ndarray:
    acc = np.zeros_like(M, dtype=np.float64)
    for harm, pows in coeffs.items():
        c = 0.0
        for d, cf in pows.items():
            c += float(cf) * ecc**d
        acc += c * np.sin(harm * M)
    return acc


# --- Kepler equation of the center, same truncated Fourier arithmetic, univariate ---

class UFS:
    def __init__(self) -> None:
        self.cos: dict[int, dict[int, Fraction]] = {}
        self.sin: dict[int, dict[int, Fraction]] = {}

    def add_mode(self, kind: str, harm: int, pows: dict[int, Fraction]) -> None:
        pows = {d: c for d, c in pows.items() if c and d < ORD}
        if not pows:
            return
        if kind == "cos":
            harm = abs(harm)
            bucket = self.cos
        else:
            if harm < 0:
                harm = -harm
                pows = {d: -c for d, c in pows.items()}
            if harm == 0:
                return
            bucket = self.sin
        if harm > MAX_H:
            return
        cur = bucket.setdefault(harm, {})
        for d, c in pows.items():
            cur[d] = cur.get(d, F(0)) + c
            if cur[d] == 0:
                del cur[d]
        if not cur:
            del bucket[harm]

    def copy(self) -> "UFS":
        out = UFS()
        out.cos = {k: dict(v) for k, v in self.cos.items()}
        out.sin = {k: dict(v) for k, v in self.sin.items()}
        return out

    def add(self, other: "UFS") -> "UFS":
        out = self.copy()
        for k, p in other.cos.items():
            out.add_mode("cos", k, p)
        for k, p in other.sin.items():
            out.add_mode("sin", k, p)
        return out

    def scale(self, s: Fraction) -> "UFS":
        out = UFS()
        for k, p in self.cos.items():
            out.add_mode("cos", k, {d: c * s for d, c in p.items()})
        for k, p in self.sin.items():
            out.add_mode("sin", k, {d: c * s for d, c in p.items()})
        return out

    def shift_e(self, n: int) -> "UFS":
        """Multiply by e^n."""
        out = UFS()
        for k, p in self.cos.items():
            out.add_mode("cos", k, {d + n: c for d, c in p.items()})
        for k, p in self.sin.items():
            out.add_mode("sin", k, {d + n: c for d, c in p.items()})
        return out

    def mul(self, other: "UFS") -> "UFS":
        out = UFS()

        def pmul(pa, pb):
            r: dict[int, Fraction] = {}
            for d, c in pa.items():
                for e, b in pb.items():
                    if d + e >= ORD:
                        continue
                    r[d + e] = r.get(d + e, F(0)) + c * b
            return {d: c for d, c in r.items() if c}

        for k, pa in self.cos.items():
            for m, pb in other.cos.items():
                prod = pmul(pa, pb)
                out.add_mode("cos", k - m, {d: c * F(1, 2) for d, c in prod.items()})
                out.add_mode("cos", k + m, {d: c * F(1, 2) for d, c in prod.items()})
        for k, pa in self.sin.items():
            for m, pb in other.sin.items():
                prod = pmul(pa, pb)
                out.add_mode("cos", k - m, {d: c * F(1, 2) for d, c in prod.items()})
                out.add_mode("cos", k + m, {d: -c * F(1, 2) for d, c in prod.items()})
        for k, pa in self.sin.items():
            for m, pb in other.cos.items():
                prod = pmul(pa, pb)
                out.add_mode("sin", k + m, {d: c * F(1, 2) for d, c in prod.items()})
                out.add_mode("sin", k - m, {d: c * F(1, 2) for d, c in prod.items()})
        for k, pa in self.cos.items():
            for m, pb in other.sin.items():
                prod = pmul(pa, pb)
                out.add_mode("sin", k + m, {d: c * F(1, 2) for d, c in prod.items()})
                out.add_mode("sin", k - m, {d: -c * F(1, 2) for d, c in prod.items()})
        return out


def u_const(val: Fraction = F(1)) -> UFS:
    s = UFS()
    s.add_mode("cos", 0, {0: val})
    return s


def u_sin(harm: int) -> UFS:
    s = UFS()
    s.add_mode("sin", harm, {0: F(1)})
    return s


def u_cos(harm: int) -> UFS:
    s = UFS()
    s.add_mode("cos", harm, {0: F(1)})
    return s


def u_cos_small(sigma: UFS) -> UFS:
    s2 = sigma.mul(sigma)
    s4 = s2.mul(s2)
    return u_const(F(1)).add(s2.scale(F(-1, 2))).add(s4.scale(F(1, 24)))


def u_sin_small(sigma: UFS) -> UFS:
    s2 = sigma.mul(sigma)
    s3 = s2.mul(sigma)
    s5 = s3.mul(s2)
    return sigma.add(s3.scale(F(-1, 6))).add(s5.scale(F(1, 120)))


def u_sin_n(n: int, sigma: UFS) -> UFS:
    ns = sigma.scale(F(n))
    return u_sin(n).mul(u_cos_small(ns)).add(u_cos(n).mul(u_sin_small(ns)))


def kepler_equation_of_center() -> dict[int, dict[int, Fraction]]:
    """v - M through O(e^5), pericenter convention.

    E - M is the reversion of M = E - e sin E.
    v - E = 2 sum_{k>=1} (mu^k / k) sin(k E),
    mu = (1 - sqrt(1-e^2)) / e = e / (1 + sqrt(1-e^2)).
    """
    # sigma = E - M
    sigma = UFS()
    for _ in range(ORD + 2):
        # M = E - e sin E => 0 = sigma - e sin(M+sigma) + (M - M)
        # resid = (E - e sin E - M) = sigma - e sin(n=1)
        resid = sigma.add(u_sin_n(1, sigma).shift_e(1).scale(F(-1)))
        sigma = sigma.add(resid.scale(F(-1)))

    # mu series: (1 - sqrt(1-e^2))/e
    # sqrt(1-x) binomial, x = e^2
    # coeff of e^{2m} in sqrt, then (1-sqrt)/e shifts degree down by 1.
    mu: dict[int, Fraction] = {}
    # term m: binom(1/2, m) (-1)^m x^m
    acc_sqrt: dict[int, Fraction] = {0: F(1)}  # power of e
    term_coeff = F(1)  # binom running numerator/denom in m
    for m in range(1, ORD):
        # multiply by (1/2 - (m-1)) / m
        term_coeff = term_coeff * (F(1, 2) - (m - 1)) / F(m)
        signed = term_coeff * (F(-1) ** m)
        power = 2 * m  # x^m = e^{2m}
        if power < 2 * ORD:
            acc_sqrt[power] = signed
    # 1 - sqrt
    one_minus = {0: F(1) - acc_sqrt.get(0, F(0))}
    for p, c in acc_sqrt.items():
        if p == 0:
            continue
        one_minus[p] = one_minus.get(p, F(0)) - c
    for p, c in one_minus.items():
        if p == 0 or c == 0:
            continue
        # divide by e: degree p-1, and p is even so p-1 is odd
        mu[p - 1] = c
    mu = {d: c for d, c in mu.items() if c and d < ORD}

    def mu_pow(k: int) -> dict[int, Fraction]:
        acc = {0: F(1)}
        for _ in range(k):
            nxt: dict[int, Fraction] = {}
            for d, c in acc.items():
                for e, b in mu.items():
                    if d + e >= ORD:
                        continue
                    nxt[d + e] = nxt.get(d + e, F(0)) + c * b
            acc = {d: c for d, c in nxt.items() if c}
        return acc

    # v - E = 2 sum (mu^k / k) sin(k E) = 2 sum (mu^k / k) sin(k(M+sigma))
    v_minus_E = UFS()
    for k in range(1, ORD):
        weight = mu_pow(k)
        weight = {d: c * F(2, k) for d, c in weight.items()}
        term = u_sin_n(k, sigma)
        for harm, pows in term.sin.items():
            prod: dict[int, Fraction] = {}
            for d, c in pows.items():
                for e, b in weight.items():
                    if d + e >= ORD:
                        continue
                    prod[d + e] = prod.get(d + e, F(0)) + c * b
            v_minus_E.add_mode("sin", harm, prod)
        for harm, pows in term.cos.items():
            prod = {}
            for d, c in pows.items():
                for e, b in weight.items():
                    if d + e >= ORD:
                        continue
                    prod[d + e] = prod.get(d + e, F(0)) + c * b
            v_minus_E.add_mode("cos", harm, prod)
    total = v_minus_E.add(sigma)
    # Pure sine series expected. Return sin coeffs.
    if total.cos:
        # constant cos mode can be a numerical-zero rational; drop exact zeros already.
        nonzero = {h: p for h, p in total.cos.items() if any(p.values())}
        if nonzero:
            raise RuntimeError(f"Kepler series produced cosine modes: {nonzero}")
    return total.sin


PUBLISHED_KEPLER = {
    1: {1: F(2), 3: F(-1, 4), 5: F(5, 96)},
    2: {2: F(5, 4), 4: F(-11, 24)},
    3: {3: F(13, 12), 5: F(-43, 64)},
    4: {4: F(103, 96)},
    5: {5: F(1097, 960)},
}


def series_vs_geometry(sine_pows: dict[int, dict[int, Fraction]], alpha: float, beta: float, ecc: float) -> float:
    M = np.linspace(0.0, 2.0 * np.pi, 4096, endpoint=False)
    pred = eval_sine_series(sine_pows, ecc, M)
    th = equant_theta(M, ecc, alpha, beta)
    err = wrap(th - M - pred)
    return float(np.max(np.abs(err)))


def mobius_ratio(ecc: float, alpha: float, beta: float) -> dict[str, float]:
    """tan(theta/2) / tan(M/2) is constant iff theta = 2 atan(lambda tan(M/2))."""
    M = np.linspace(0.15, math.pi - 0.15, 400)
    th = equant_theta(M, ecc, alpha, beta)
    # Keep both angles in (0, pi) for the half-angle chart.
    th = np.where(th > math.pi, th - 2 * math.pi, th)
    M2 = np.where(M > math.pi, M - 2 * math.pi, M)
    ratio = np.tan(th / 2.0) / np.tan(M2 / 2.0)
    return {
        "min": float(np.min(ratio)),
        "max": float(np.max(ratio)),
        "at_small_M": float(ratio[0]),
        "span": float(np.max(ratio) - np.min(ratio)),
    }


def mars_residuals() -> dict:
    """Arcminute residuals. Consistent pericenter convention on both sides.

    The 1276' bug is what you get if the O(e) terms are given opposite signs:
    max |4 e sin M| at the vicarious-mean eccentricity.
    """
    cases = {
        "vicarious_mean": 0.09282,
        "modern_mars": 0.093405,
        "ptolemy_tenth": 0.1,
    }
    M = np.linspace(0.0, 2.0 * np.pi, 72001, endpoint=False)
    rows = {}
    for name, ecc in cases.items():
        v = kepler_v(M, ecc)
        th1 = equant_theta(M, ecc, 1.0, 1.0)
        th54 = equant_theta(M, ecc, 1.25, 0.75)
        d1 = wrap(v - th1)
        d54 = wrap(v - th54)
        dbis_vic = wrap(th1 - th54)
        # opposite-convention diagnostic:  (M + 2e sin M) - (M - 2e sin M) = 4e sin M
        bug = 4.0 * ecc * np.sin(M)
        oct = int(np.argmin(np.abs(M - 0.25 * math.pi)))
        rows[name] = {
            "e": ecc,
            "quarter_e2_arcmin": (0.25 * ecc * ecc) * ARCMIN_PER_RAD,
            "max_kepler_minus_bisected_arcmin": float(np.max(np.abs(d1)) * ARCMIN_PER_RAD),
            "max_kepler_minus_vicarious_arcmin": float(np.max(np.abs(d54)) * ARCMIN_PER_RAD),
            "max_bisected_minus_vicarious_arcmin": float(np.max(np.abs(dbis_vic)) * ARCMIN_PER_RAD),
            "octant_kepler_minus_bisected_arcmin": float(d1[oct] * ARCMIN_PER_RAD),
            "octant_kepler_minus_vicarious_arcmin": float(d54[oct] * ARCMIN_PER_RAD),
            "signbug_max_4e_arcmin": float(np.max(np.abs(bug)) * ARCMIN_PER_RAD),
            "rms_bisected_arcsec": float(np.sqrt(np.mean(d1**2)) * ARCSEC_PER_RAD),
            "rms_vicarious_arcsec": float(np.sqrt(np.mean(d54**2)) * ARCSEC_PER_RAD),
        }
    return rows


def main() -> None:
    print("inverting equant mean anomaly...")
    sigma = invert_equant()
    delta = theta_minus_M(sigma)
    if delta.cos:
        raise SystemExit(f"unexpected cosine modes in theta-M: {sorted(delta.cos)}")

    general = {h: delta.sin.get(h, {}) for h in range(1, 6)}
    print("General (alpha, beta) Fourier coefficients of theta - M:")
    packed_general = {}
    for h, poly in general.items():
        s = fmt_poly(poly)
        print(f"  sin({h} M): {s}")
        packed_general[str(h)] = {
            f"a{i}b{j}": str(c) for (i, j), c in sorted(poly.items())
        }

    # Closed form checks at low order.
    # e^1 sin M: alpha + beta
    c1 = general[1]
    assert c1.get((1, 0)) == F(1), c1
    assert c1.get((0, 1)) == F(1), c1
    # e^2 sin 2M: alpha*(alpha+beta)/2 = (alpha^2 + alpha*beta)/2
    c2 = general[2]
    assert c2.get((2, 0)) == F(1, 2), c2
    assert c2.get((1, 1)) == F(1, 2), c2
    assert all(i + j >= 2 and (i + j) % 2 == 0 for (i, j) in c2), c2

    print("Kepler equation of the center...")
    kep = kepler_equation_of_center()
    kep_ok = True
    kep_pack = {}
    for h in range(1, 6):
        got = {d: c for d, c in kep.get(h, {}).items() if c}
        pub = PUBLISHED_KEPLER[h]
        match = got == pub
        kep_ok = kep_ok and match
        print(f"  sin({h} M) match={match}")
        print(f"    got {fmt_powers(got)}")
        print(f"    pub {fmt_powers(pub)}")
        kep_pack[str(h)] = {str(d): str(c) for d, c in sorted(got.items())}
    if not kep_ok:
        raise SystemExit("Kepler series mismatch")

    print("family beta = 2 - alpha...")
    family = {}
    residuals = {}
    for h in range(1, 6):
        fam = family_beta(general[h])
        # fam[degree][alpha_power]
        family[str(h)] = {str(d): {str(p): str(c) for p, c in sorted(ps.items())} for d, ps in sorted(fam.items())}
        print(f"  sin({h} M):")
        for d, ps in sorted(fam.items()):
            print(f"    e^{d}: {fmt_family(ps)}")
        # residual vs Kepler: equant_family - kepler, Kepler has no alpha
        res_h = {}
        for d, ps in fam.items():
            res_h[d] = dict(ps)
        for d, c in kep.get(h, {}).items():
            # Kepler term is pure (no alpha). In the family it sits as alpha^0.
            res_h.setdefault(d, {})
            res_h[d][0] = res_h[d].get(0, F(0)) - c
            if res_h[d][0] == 0:
                del res_h[d][0]
            if not res_h[d]:
                del res_h[d]
        residuals[h] = res_h
        print(f"    residual equant-kepler e-powers:")
        for d, ps in sorted(res_h.items()):
            print(f"      e^{d}: {fmt_family(ps)}")

    # alpha = 5/4 kills e^2. Confirm and show e^3 leftover.
    def at_alpha(res_h: dict, aval: Fraction) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for d, ps in res_h.items():
            s = F(0)
            for p, c in ps.items():
                s += c * (aval**p)
            if s:
                out[d] = s
        return out

    res_bis = {h: at_alpha(residuals[h], F(1)) for h in range(1, 6)}
    res_vic = {h: at_alpha(residuals[h], F(5, 4)) for h in range(1, 6)}
    print("residual alpha=1:", {h: fmt_powers(p) for h, p in res_bis.items()})
    print("residual alpha=5/4:", {h: fmt_powers(p) for h, p in res_vic.items()})

    # e^2 sin 2M residual at alpha=1 is -1/4 (equant - kepler), so kepler - equant = +1/4.
    assert res_bis[2].get(2) == F(-1, 4), res_bis[2]
    assert 2 not in res_vic[2], res_vic[2]  # e^2 cancelled
    assert 3 not in res_vic[2] or res_vic[2].get(3, F(0)) == 0

    # Does alpha=5/4 kill e^3 sin 3M?
    e3_sin3 = residuals[3].get(3, {})
    print("e^3 sin3M residual vs alpha:", fmt_family(e3_sin3))
    # evaluate polynomial at 5/4
    e3_at_vic = sum(c * (F(5, 4) ** p) for p, c in e3_sin3.items())
    print("e^3 sin3M residual at alpha=5/4:", e3_at_vic)
    kills_e3 = e3_at_vic == 0

    # alpha roots of the e^3 sin3M residual, if it is a low-degree polynomial.
    # Solve by rational-root scan over a small set plus quadratic formula if degree <= 2.
    # Report the specialized value and the polynomial; roots via numpy if degree >= 1.
    if e3_sin3:
        deg = max(e3_sin3)
        arr = [float(e3_sin3.get(p, F(0))) for p in range(deg + 1)]
        roots = np.roots(arr[::-1]) if deg >= 1 else []
        roots_s = [complex(r) for r in roots]
    else:
        roots_s = []
    print("numeric roots of e^3 sin3 residual:", roots_s)

    print("numeric geometry check...")
    checks = []
    for a, b in ((1.0, 1.0), (1.25, 0.75), (0.5, 1.5)):
        pows = {}
        for h, poly in general.items():
            pows[h] = specialize(poly, F(a), F(b))
        err = series_vs_geometry(pows, a, b, ecc=0.03)
        # O(e^6) ~ 7e-10 times a combinatorial factor. Allow 2e-8.
        ok = err < 2e-8
        print(f"  alpha={a} beta={b} max|series-geometry|={err:.3e} pass={ok}")
        checks.append({"alpha": a, "beta": b, "e": 0.03, "max_abs_err": err, "pass": ok})
        if not ok:
            raise SystemExit("series/geometry mismatch")

    print("Möbius constancy test (equant is not phi_lambda)...")
    mob = {
        "bisected_e_0.1": mobius_ratio(0.1, 1.0, 1.0),
        "vicarious_e_0.1": mobius_ratio(0.1, 1.25, 0.75),
    }
    for k, v in mob.items():
        print(f"  {k}: span={v['span']:.6e} min={v['min']:.6f} max={v['max']:.6f}")

    # Exact Möbius series of v(E)-E is NOT theta(M)-M. Compare coefficients at beta=2-alpha, alpha=1
    # Möbius mu = e/2 + e^3/8 + e^5/16 + ... and c_k = 2 mu^k / k, composed with E not M.
    # Direct: phi(M)-M with mu chosen so 2 mu = 2e (match c1), gives c2 = mu^2 = e^2, c3 = 2 mu^3/3 = 2 e^3/3.
    mobius_if_matched_to_c1 = {
        "c1": "2*e + O(e^3) from mu=e",
        "c2": "e^2",
        "c3": "(2/3)*e^3",
        "note": "Pure dilation phi(M)=2 atan(lambda tan(M/2)) has geometric Fourier coefficients 2 mu^k/k. Bisected equant matches this through e^2 (c2=e^2) and not at e^3. Vicarious alpha=5/4 matches Kepler c2=5/4 e^2, which is NOT a pure Möbius function of M.",
    }

    print("Mars arcminutes...")
    mars = mars_residuals()
    for name, row in mars.items():
        print(f"  {name}: max bisected {row['max_kepler_minus_bisected_arcmin']:.4f}'  "
              f"octant {row['octant_kepler_minus_bisected_arcmin']:.4f}'  "
              f"vicarious max {row['max_kepler_minus_vicarious_arcmin']:.4f}'  "
              f"signbug {row['signbug_max_4e_arcmin']:.2f}'  "
              f"quarter {row['quarter_e2_arcmin']:.4f}'")

    # Peri / apo rates from differentiating the family series at alpha symbolic is messy.
    # Numeric exact rates from geometry.
    def rate(ecc: float, alpha: float, beta: float, M0: float) -> float:
        h = 1e-6
        th_p = equant_theta(np.array([M0 + h]), ecc, alpha, beta)[0]
        th_m = equant_theta(np.array([M0 - h]), ecc, alpha, beta)[0]
        return float(wrap(np.array([th_p - th_m]))[0] / (2 * h))

    rates = {}
    for label, ecc, a, b in (
        ("bisected_e0.1", 0.1, 1.0, 1.0),
        ("vicarious_e0.1", 0.1, 1.25, 0.75),
        ("vicarious_mars", 0.09282, 1.25, 0.75),
    ):
        rates[label] = {"peri": rate(ecc, a, b, 1e-8), "apo": rate(ecc, a, b, math.pi)}
        print(f"  rate {label}: peri {rates[label]['peri']:.6f} apo {rates[label]['apo']:.6f}")

    payload = {
        "order": "through e^5, remainder O(e^6)",
        "convention": "pericenter; Earth +alpha*e; equant -beta*e; unit deferent",
        "general_fourier": packed_general,
        "family_beta_eq_2_minus_alpha": family,
        "kepler": kep_pack,
        "kepler_matches_published": kep_ok,
        "residual_alpha_1_equant_minus_kepler": {
            str(h): {str(d): str(c) for d, c in p.items()} for h, p in res_bis.items()
        },
        "residual_alpha_5_4_equant_minus_kepler": {
            str(h): {str(d): str(c) for d, c in p.items()} for h, p in res_vic.items()
        },
        "e2_identity": "(1/2)*alpha*(alpha+beta) for sin(2M); family beta=2-alpha reduces to alpha*e^2",
        "alpha_1_leaves": "kepler - bisected = +(1/4)*e^2*sin(2M) + O(e^3)",
        "alpha_5_4_kills_e2": True,
        "alpha_5_4_kills_e3_sin3M": bool(kills_e3),
        "e3_sin3M_residual_polynomial_in_alpha": {str(p): str(c) for p, c in sorted(e3_sin3.items())},
        "e3_sin3M_residual_at_5_4": str(e3_at_vic),
        "mobius_not_equant": mobius_if_matched_to_c1,
        "mobius_ratio_span": mob,
        "numeric_checks": checks,
        "mars_arcmin": mars,
        "angular_rates": rates,
        "signbug_note": "Opposite apogee/perihelion conventions leave max |4 e sin M|. At e=0.09282 that is ~1276 arcmin, not an equant residual.",
    }
    out = Path(__file__).resolve().parent / "series_coefficients.json"
    out.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
