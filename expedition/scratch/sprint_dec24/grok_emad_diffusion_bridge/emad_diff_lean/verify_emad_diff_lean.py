#!/usr/bin/env python3
"""R4 companion for the pure-Init coordinate-downdate certificate.

Replays the two-step variance-preserving scan in exact rationals and screens
the Lean source. Standard library only. Deterministic stdout.
"""

from __future__ import annotations

import ast
import hashlib
import sys
from fractions import Fraction as Q
from pathlib import Path


class Reject(Exception):
    """A required check failed."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise Reject(message)


def emit(line: str) -> None:
    sys.stdout.write(line + "\n")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def show(value: Q) -> str:
    return f"{value.numerator}/{value.denominator}"


def update(matrix, k: int, scale: Q, noise: Q):
    pivot = noise + scale * scale * matrix[k][k]
    require(pivot != 0, "zero pivot")
    rows = []
    for i in range(2):
        row = []
        for j in range(2):
            row.append(matrix[i][j] - scale * scale * matrix[i][k] * matrix[k][j] / pivot)
        rows.append(tuple(row))
    return pivot, tuple(rows)


def scan(order, stale: bool, cross: Q) -> Q:
    signal, noise, nxt = Q(3, 5), Q(4, 5), Q(5, 13)
    scale = nxt / signal
    beta = 1 - scale * scale
    gram = (
        (signal * signal * 2 + noise * noise, signal * signal * cross),
        (signal * signal * cross, signal * signal + noise * noise),
    )
    latent = ((noise * noise, Q(0)), (Q(0), noise * noise))
    initial = gram
    product = Q(1)
    for k in order:
        src = initial if stale else gram
        pivot_g, gram = update(src, k, scale, beta)
        pivot_l, latent = update(latent, k, scale, beta)
        product *= pivot_g / pivot_l
    return product


def screen_source(text: str) -> int:
    require(text.startswith("import Init\n"), "source must open with import Init")
    require("Mathlib" not in text, "Mathlib import")
    require("sorry" not in text, "sorry")
    require("native_decide" not in text, "native_decide")
    require("\naxiom " not in text and not text.startswith("axiom "), "axiom declaration")
    require("decide" not in text, "decide")
    require("grind" not in text, "grind")
    require("omega" not in text, "omega")
    count = 0
    for line in text.splitlines():
        if line.startswith("theorem "):
            count += 1
    require(35 <= count <= 55, f"theorem count {count} outside 35..55")
    return count


def screen_self(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    floats = [
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.Constant) and isinstance(node.value, float)
    ]
    require(len(asserts) == 0, "bare assertion in companion")
    require(len(floats) == 0, "float literal in companion")


def replay() -> None:
    live_01 = scan((0, 1), False, Q(1, 5))
    live_10 = scan((1, 0), False, Q(1, 5))
    frozen_01 = scan((0, 1), True, Q(1, 5))
    frozen_10 = scan((1, 0), True, Q(1, 5))
    diagonal_01 = scan((0, 1), False, Q(0, 1))
    diagonal_10 = scan((1, 0), False, Q(0, 1))
    require(live_01 == live_10 == Q(32761, 20736), "live orders")
    require(frozen_01 == frozen_10 == Q(16393, 10368), "frozen orders")
    require(diagonal_01 == diagonal_10 == Q(16393, 10368), "diagonal orders")
    require(frozen_01 - live_01 == Q(25, 20736), "overshoot")
    require(2 * 16393 - 32761 == 25, "cleared overshoot")
    scale = Q(5, 13) / Q(3, 5)
    require(scale == Q(25, 39), "scale")
    require(1 - scale * scale == Q(896, 1521), "beta")
    require(Q(3) * 3 + Q(4) * 4 == Q(5) * 5, "3-4-5")
    require(Q(5) * 5 + Q(12) * 12 == Q(13) * 13, "5-12-13")
    require((1 * 16 + 9 * 2) * 16 == (2 * 16) * 17, "precision")
    require(4 * 4 * 9 == 16 * 3 * 3, "lambda")
    require(Q(16, 17) > Q(1, 4), "posterior above quarter")
    require(289 - 4 * 17 * 16 == -799, "bernoulli discriminant")
    require(169 * 9 < 25 * 144, "cumulative rises")
    require(34 * 169 < 313 * 25, "extra read falls")
    require(25 * 144 - 169 * 9 == 313 * 25 - 34 * 169 == 2079, "shared gap")
    require((2 + 1) * 2 == 2 * 3, "resolvent")
    require(4 * 2 != 9, "resolvent square")
    require(3 * 3 * 3 != 2 * 2 * 2 * 2 * 2, "chi exponents")
    require(3 != 4, "tv counts")
    require(2 * 5 * 5 == 49 + 1, "prior det")
    require(48 * 432 == 20736 and 20736 + 25 * 432 + 25 * 49 == 32761, "closed form")
    require(194 * 169 == 32761 + 25, "frozen closed form")
    for u in (Q(1, 7), Q(1), Q(4), Q(9)):
        p = 1 / (1 + u)
        ratio = (u * p) / (u * p + (1 - p))
        require(ratio == Q(1, 2), "reconstruction " + show(u))
    require(Q(9) / (Q(10) * Q(10)) < Q(1, 4), "cold fermi")
    for n in range(0, 41):
        for p in range(0, n + 1):
            require(4 * p * (n - p) <= n * n, "variance floor screen")
    emit("PASS scan_live " + show(live_01))
    emit("PASS scan_frozen " + show(frozen_01))
    emit("PASS scan_diagonal " + show(diagonal_01))
    emit("PASS scan_overshoot " + show(frozen_01 - live_01))


def main() -> int:
    here = Path(__file__).resolve()
    lean = here.parents[1] / "emad_diff_lean" / "EmadDiffusionBridge.lean"
    try:
        screen_self(here)
        emit("PASS companion_ast asserts=0 floats=0")
        text = lean.read_text(encoding="utf-8")
        count = screen_source(text)
        emit(f"PASS lean_source theorems={count}")
        require("def scanGain " in text, "scan operator missing")
        require("auditedPrior" in text and "diagonalPrior" in text, "priors missing")
        require("Cov(N_i, N_j)" not in text, "occupation sentence present")
        require("occupation" not in text, "occupation sentence present")
        require("classified N0" in text, "N0 label missing")
        require("There is no general-n" in text, "general-n denial missing")
        for name in (
            "bridge_cancels",
            "conditional_pivots_match_noise",
            "live_pivot_products",
            "freeze_scan_excess",
            "o2_families",
            "pivot_products_finite",
            "hadamard_n3_sos",
            "excess_monomial_zero_iff",
        ):
            require(f"theorem {name} " in text, "missing " + name)
        replay()
        emit("PASS sha256_lean " + sha256(lean))
        emit("PASS sha256_self " + sha256(here))
        emit("SUMMARY pass=8 fail=0")
        return 0
    except Reject as exc:
        emit("FAIL " + str(exc))
        return 1


if __name__ == "__main__":
    sys.exit(main())
