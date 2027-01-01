#!/usr/bin/env python3
"""Layer-1 probes. ATTESTED formulas are labeled. The 1/x LUT is a modern cache model."""
from __future__ import annotations

import math
import unicodedata
from fractions import Fraction


def allot_two(a: int, b: int, n: int) -> tuple[Fraction, Fraction, Fraction]:
    """Problems 1-2 shape (Volkov): y=a*x, z=b*x, x+y+z=n."""
    den = Fraction(1 + a + b)
    x = Fraction(n) / den
    return x, a * x, b * x


def cuifen_shares(weights: list[int], total: int) -> list[Fraction]:
    W = sum(weights)
    return [Fraction(total * w, W) for w in weights]


def ying_bu_zu(g1: int, excess: int, g2: int, deficit: int) -> Fraction:
    """Jiuzhang ch.7 linear case: x = (g1*d + g2*e) / (e+d)."""
    return Fraction(g1 * deficit + g2 * excess, excess + deficit)


def segment(R: float, v: float) -> dict[str, float]:
    """Jiuzhang 弧田: (chord*sagitta + sagitta^2)/2 against the circular segment."""
    c = 2.0 * math.sqrt(max(0.0, 2.0 * R * v - v * v))
    a_book = (c * v + v * v) / 2.0
    theta = 2.0 * math.acos(max(-1.0, min(1.0, (R - v) / R)))
    a_exact = (R * R / 2.0) * (theta - math.sin(theta))
    return {
        "c": c,
        "a_book": a_book,
        "a_exact": a_exact,
        "excess": a_book - a_exact,
        "rel": (a_book - a_exact) / a_exact if a_exact else float("inf"),
    }


def brahmagupta(sides: tuple[float, float, float, float]) -> float:
    s = sum(sides) / 2.0
    prod = 1.0
    for side in sides:
        prod *= s - side
    return math.sqrt(prod)


def heron(a: float, b: float, c: float) -> float:
    s = (a + b + c) / 2.0
    return math.sqrt(max(0.0, s * (s - a) * (s - b) * (s - c)))


def interp_bound(k: int) -> float:
    """Exact-node linear interpolation bound for 1/x on [1, 2): 2^-(2k+2)."""
    h = 2.0 ** (-k)
    return (h * h / 8.0) * 2.0


def empirical_interp(k: int, samples: int = 128) -> float:
    n = 1 << k
    xs = [1.0 + i / n for i in range(n + 1)]
    ys = [1.0 / x for x in xs]
    worst = 0.0
    for i in range(n):
        for s in range(1, samples):
            t = s / samples
            x = xs[i] * (1.0 - t) + xs[i + 1] * t
            y = ys[i] * (1.0 - t) + ys[i + 1] * t
            worst = max(worst, abs((1.0 / x) - y))
    return worst


def main() -> None:
    print("=== ATTESTED SHAPE: proportional allotment ===")
    x, y, z = allot_two(2, 3, 12)
    print(f"y=2x, z=3x, x+y+z=12 -> {x}, {y}, {z} sum={x+y+z}")
    deer = cuifen_shares([5, 4, 3, 2, 1], 5)
    print("Jiuzhang cuifen deer 5:4:3:2:1 of 5:", deer, "sum", sum(deer))

    print("=== ATTESTED SHAPE: ying bu zu, affine ===")
    # 3x + 1 = 10. Guess 2 -> deficit 3. Guess 4 -> excess 3. Root 3.
    root = ying_bu_zu(4, 3, 2, 3)
    print("root", root)

    print("=== ATTESTED CONSTANT: pi=3 disk vs pi ===")
    rel_pi3 = (3.0 - math.pi) / math.pi
    print(f"area ratio (3-pi)/pi = {rel_pi3:.6e} ({rel_pi3*100:.4f}%)")

    print("=== Jiuzhang segment excess, R=1 ===")
    for v in [0.05, 0.1, 0.2, 0.5, 1.0]:
        row = segment(1.0, v)
        print(
            f"v={v:.2f} c={row['c']:.6f} book={row['a_book']:.6f} "
            f"exact={row['a_exact']:.6f} excess={row['excess']:.6e} rel={row['rel']:.6e}"
        )
    # Shallow-arc limit: book/exact -> 3/4, relative shortfall -> -1/4.
    # Semicircle book/exact = 3/pi, the same bias as the pi=3 disk.
    print("shallow relative limit -0.25; semicircle relative", (3.0 - math.pi) / math.pi)

    print("=== four sides do not fix area ===")
    sides = (3.0, 4.0, 5.0, 6.0)
    a_max = brahmagupta(sides)
    # one admissible diagonal from the triangle inequalities on 3,4,d and 5,6,d
    d = 5.5
    a_split = heron(3, 4, d) + heron(5, 6, d)
    print(f"sides {sides} cyclic max={a_max:.6f} at diagonal {d} area={a_split:.6f}")

    print("=== trapezoid chain stays exact on the polygon ===")
    chain = [(10, 6, 4), (6, 3, 5)]
    area = sum(Fraction(a + b, 1) * Fraction(h, 1) / 2 for a, b, h in chain)
    print(chain, area)

    print("=== MODERN 1/x LUT, not an attested Vu Huu table ===")
    for k in [4, 6, 7, 8, 10, 12]:
        bound = interp_bound(k)
        emp = empirical_interp(k)
        quant16 = 2.0 ** (-17)  # half-ulp of uint16 fixed-point on (0.5, 1]
        combined16 = bound + quant16
        print(
            f"k={k:2d} entries={1<<k:5d} u16B={(1<<k)*2:6d} u32B={(1<<k)*4:6d} "
            f"interp<={bound:.3e} emp={emp:.3e} "
            f"u16_combined<={combined16:.3e} bits_u16={-math.log2(combined16):.2f} "
            f"bits_exact_nodes={-math.log2(bound):.2f}"
        )

    print("=== exact digit codebook vs cache-sized product LUT ===")
    print("attested 9x9 codebook: 81 exact one-digit products, then O(d^2) place adds")
    for b, width in [(4, 1), (7, 2), (8, 2)]:
        entries = 1 << (2 * b)
        nbytes = entries * width
        print(
            f"b={b} entries={entries} bytes={nbytes} "
            f"fits_32KiB={nbytes <= 32*1024} fits_256KiB={nbytes <= 256*1024}"
        )

    print("=== al-Kashi contraction count, external comparison only ===")
    # error factor 1/625 per iteration (RAG op:banach_cubic_contraction)
    n16 = math.ceil(16 / math.log10(625))
    print(f"iterations for 16 decimal digits at L=1/625: {n16}")

    print("=== prosthaphaeresis domain ===")
    print("cos A cos B = (cos(A+B)+cos(A-B))/2 : 2 lookups + 1 add, cosine products only")

    print("=== tone-strip fixture (proposed, not a corpus measurement) ===")
    sextuple = ["ma", "mà", "má", "mả", "mã", "mạ"]
    bare = set()
    for s in sextuple:
        nfd = unicodedata.normalize("NFD", s)
        bare.add("".join(ch for ch in nfd if unicodedata.category(ch) != "Mn"))
    print(f"six orthographic syllables {sextuple} collapse to {bare}")


if __name__ == "__main__":
    main()
