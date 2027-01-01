#!/usr/bin/env python3
"""Round-2 Law-5 spot checks. Pure stdlib. Independent of the seat scripts."""

from __future__ import annotations

import math
import unicodedata
from fractions import Fraction


def segment(R: float, v: float) -> tuple[float, float, float]:
    c = 2.0 * math.sqrt(max(0.0, 2.0 * R * v - v * v))
    book = (c * v + v * v) / 2.0
    theta = 2.0 * math.acos(max(-1.0, min(1.0, (R - v) / R)))
    exact = (R * R / 2.0) * (theta - math.sin(theta))
    rel = (book - exact) / exact
    return book, exact, rel


def heron(a: float, b: float, c: float) -> float:
    s = (a + b + c) / 2.0
    return math.sqrt(max(0.0, s * (s - a) * (s - b) * (s - c)))


def v_p(n: int, p: int) -> int:
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def newton_hull(coeffs: list[int], p: int) -> list[tuple[int, int]]:
    pts = [(k, v_p(c, p)) for k, c in enumerate(coeffs) if c]
    hull: list[tuple[int, int]] = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            x3, y3 = pt
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(pt)
    return hull


def strassmann_N(coeffs: list[int], p: int) -> int:
    vals = [(v_p(c, p), k) for k, c in enumerate(coeffs) if c]
    vmin = min(v for v, _ in vals)
    return max(k for v, k in vals if v == vmin)


def somos4(N: int) -> list[int]:
    s = [1, 1, 1, 1]
    for n in range(4, N + 1):
        s.append((s[n - 1] * s[n - 3] + s[n - 2] * s[n - 2]) // s[n - 4])
    return s


def curve_census(p: int) -> dict:
    sing = []
    affine = 0
    for x in range(p):
        for y in range(p):
            if (y * y + x * y + y - x * x * x + x * x) % p == 0:
                affine += 1
                fx = (y + 2 * x - 3 * x * x) % p
                fy = (2 * y + x + 1) % p
                if fx == 0 and fy == 0:
                    sing.append((x, y))
    return {"affine": affine, "sing": sing, "proj_ns": affine - len(sing) + 1}


def tangent_disc(x0: int, p: int) -> int:
    # Quadratic part v^2 + u v + (1 - 3 x0) u^2, disc = 12 x0 - 3.
    return (12 * x0 - 3) % p


def main() -> None:
    print("=== arc field, R=1 ===")
    for v in (0.05, 0.10, 0.20, 0.50, 1.0):
        book, exact, rel = segment(1.0, v)
        print(f"v={v:.2f} book={book:.6f} exact={exact:.6f} rel={rel:.6e}")
    print("shallow limit", -0.25, "semicircle", (3.0 - math.pi) / math.pi)

    print("=== quads and trapezoid ===")
    sides = (3.0, 4.0, 5.0, 6.0)
    s = sum(sides) / 2.0
    cyclic = math.sqrt((s - 3) * (s - 4) * (s - 5) * (s - 6))
    d = 5.5
    split = heron(3, 4, d) + heron(5, 6, d)
    trap = Fraction(10 + 6, 2) * 4 + Fraction(6 + 3, 2) * 5
    print(f"cyclic={cyclic:.6f} split={split:.6f} trap={trap}")
    print("allot", (2, 4, 6), "false-position", Fraction(4 * 3 + 2 * 3, 3 + 3))

    print("=== uint16 ceilings ===")
    for k in (4, 7, 8, 12):
        interp = 2.0 ** (-(2 * k + 2))
        q016 = interp + 2.0 ** (-17)
        # [1/2, 1] fitted onto 65536 codes: spacing 1/2 / 65535, half-step half of that.
        half_fit = (0.5 / 65535.0) / 2.0
        fitted = interp + half_fit
        print(
            f"k={k} u16B={(1 << k) * 2} "
            f"exact_bits={-math.log2(interp):.2f} "
            f"q016_bits={-math.log2(q016):.4f} "
            f"fitted_half_bits={-math.log2(fitted):.4f}"
        )

    print("=== codebooks ===")
    for b, width in ((4, 1), (7, 2), (8, 2)):
        nbytes = (1 << (2 * b)) * width
        print(f"b={b} bytes={nbytes} in32={nbytes <= 32 * 1024} in256={nbytes <= 256 * 1024}")

    print("=== al-Kashi ===")
    L = Fraction(1, 625)
    for n in (5, 6):
        unit = L ** n
        ball = unit / 50
        print(
            f"n={n} L^n={float(unit):.6e} digits_unit={-math.log10(float(unit)):.4f} "
            f"(1/50)L^n={float(ball):.6e} digits_ball={-math.log10(float(ball)):.4f}"
        )
    lip = 4.0 * math.sin(math.pi / 180.0) ** 2
    print(f"pointwise 4 sin^2(1 deg)={lip:.16e}")

    print("=== tone ===")
    words = ["ma", "mà", "má", "mả", "mã", "mạ"]
    bare = {
        "".join(ch for ch in unicodedata.normalize("NFD", w) if unicodedata.category(ch) != "Mn")
        for w in words
    }
    print(len(words), bare)

    print("=== Somos-4 and the node ===")
    seq = somos4(64)
    for p, n in ((7, 6), (11, 10), (37, None), (53, 28)):
        hits = [i for i, a in enumerate(seq) if a % p == 0]
        cens = curve_census(p)
        extra = ""
        if cens["sing"]:
            x0, y0 = cens["sing"][0]
            disc = tangent_disc(x0, p)
            extra = f" disc={disc} legendre={legendre(disc, p)}"
        mark = "" if n is None else f" a_{n}%p={seq[n] % p}"
        print(f"p={p} first_hits={hits[:6]}{mark} census={cens}{extra}")

    print("=== Newton ===")
    poly = [1, 5, 25, 5, 625]
    hull = newton_hull(poly, 5)
    print("neon hull", hull, "Strassmann", strassmann_N(poly, 5))
    x2 = [5, 0, 1]
    h2 = newton_hull(x2, 5)
    slope = Fraction(h2[1][1] - h2[0][1], h2[1][0] - h2[0][0])
    print("x^2+5 hull", h2, "slope", slope, "Strassmann", strassmann_N(x2, 5))

    print("=== stale witness ===")
    chart = (2.0 - math.sqrt(5.0)) / 6.0
    print(f"chart={chart:.12f} gap_to_-0.0137={chart - (-0.0137):.6e}")
    print(f"mis-scale/3={chart / 3.0:.12f}")


if __name__ == "__main__":
    main()
