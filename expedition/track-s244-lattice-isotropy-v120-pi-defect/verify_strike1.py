#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 LatticeIsotropy Formalization Authors
"""Independent exact-arithmetic verifier for the LatticeIsotropy formalization.

Pure standard-library Python. All arithmetic is exact (`int`, `fractions.Fraction`,
and the exact field classes `QPhi` = Q(phi) and `QPhiS2` = Q(phi, sqrt(2)) defined below);
the script contains no floating-point values and no true division operator.

Checks (each refusal raises `VerificationError` with a stable error code):
  Part A  V120 (600-cell) geometry: 120 vertices, kissing degree 12, all 600 tetrahedral
          cells with exact covering cosine and Voronoi optimality, the 600 dual vertices V600
          (set-equal to the explicit 8-orbit construction), all 120 dodecahedral cells of V600,
          the pi/6 duality as exact cosine identities, and the non-monic quadratic obstruction.
  Part B  Fourth-moment (Zener) isotropy: D_n (n = 3..10), 2*V120, 2*E_8, the [24,12,8]
          Golay code, and an explicit enumeration of all 196,560 minimal vectors of
          sqrt(8)*Lambda_24 with alpha/beta computed from the enumerated vectors.
  Part C  V720 = V120 u V600 covering bound on the H_4 chamber: H_4 roots and reflection
          invariance of V120 and V600, Voronoi optimality, the two certificate matrices,
          the tight witness W1, the quartic minimal polynomial, the mod-151 obstruction and a
          rigorous rational enclosure of the covering angle in degrees.
  Audit   Self-audit of this script (no floats / no `/` / no `assert` / no float modules) and an
          audit of the Lean project (toolchain, zero dependencies, forbidden tokens, exact
          1-to-1 match between exported theorems and `VerifyAxioms.lean`, live axiom output).
  Negative controls: inputs that MUST be rejected by the production validators above.

Usage:
  python3 -I -B verify_strike1.py                 # full run incl. live `lake env lean VerifyAxioms.lean`
  python3 -I -B verify_strike1.py --static-lean   # Lean audit without invoking Lean
"""

from __future__ import annotations

import ast
import itertools
import json
import re
import subprocess
import sys
from fractions import Fraction
from operator import mul
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised whenever an exact invariant fails; `code` is a stable machine-readable tag."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"[{code}] {detail}" if detail else f"[{code}]")
        self.code = code
        self.detail = detail


def require(condition: object, code: str, detail: str = "") -> None:
    """Refuse (raise `VerificationError(code)`) unless `condition` is truthy."""
    if not condition:
        raise VerificationError(code, detail)


def expect_rejection(thunk, code: str) -> str:
    """Verify `thunk()` raises `VerificationError` carrying exactly `code`; return `code`."""
    try:
        thunk()
    except VerificationError as exc:
        require(exc.code == code, "CONTROL_WRONG_CODE", f"expected {code}, got {exc.code}")
        return exc.code
    raise VerificationError("CONTROL_NOT_REJECTED", f"expected {code}, call succeeded")


# ---------------------------------------------------------------------------
# Exact arithmetic
# ---------------------------------------------------------------------------

def frac_inv(x: Fraction | int) -> Fraction:
    """Exact reciprocal without the `/` operator (Fraction(n, 0) raises ZeroDivisionError)."""
    fx = Fraction(x)
    return Fraction(fx.denominator, fx.numerator)


def int_gcd(x: int, y: int) -> int:
    x, y = abs(x), abs(y)
    while y:
        x, y = y, x % y
    return x


def isqrt_exact(n: int) -> int:
    """Integer square root floor(sqrt(n)) for n >= 0 by Newton iteration (exact integers only)."""
    require(n >= 0, "ISQRT_NEGATIVE", f"n={n}")
    x = n
    y = (x + 1) >> 1
    while y < x:
        x = y
        y = (x + divmod(n, x)[0]) >> 1
    return x


def sign_nonneg_p_q5(p: Fraction | int, q: Fraction | int) -> bool:
    """Exact test p + q*sqrt(5) >= 0."""
    return (p >= 0 and q >= 0) or (p >= 0 and q < 0 and p * p >= 5 * q * q) or (
        p < 0 and q >= 0 and 5 * q * q >= p * p)


class QPhi:
    """Exact element a + b*phi of Q(phi), phi^2 = phi + 1 (coefficients int or Fraction)."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = a
        self.b = b

    def __repr__(self) -> str:
        return f"QPhi({self.a}, {self.b})"

    def __eq__(self, other: object) -> bool:
        o = as_qphi(other)
        return self.a == o.a and self.b == o.b

    def __hash__(self) -> int:
        return hash((Fraction(self.a), Fraction(self.b)))

    def __neg__(self) -> QPhi:
        return QPhi(-self.a, -self.b)

    def __add__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: object) -> QPhi:
        return as_qphi(other) - self

    def __mul__(self, other: object) -> QPhi:
        o = as_qphi(other)
        return QPhi(self.a * o.a + self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    __rmul__ = __mul__

    def conj(self) -> QPhi:
        return QPhi(self.a + self.b, -self.b)

    def norm(self) -> Fraction | int:
        return self.a * self.a + self.a * self.b - self.b * self.b

    def inv(self) -> QPhi:
        n_inv = frac_inv(self.norm())
        c = self.conj()
        return QPhi(c.a * n_inv, c.b * n_inv)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def nonneg(self) -> bool:
        # a + b*phi = ((2a + b) + b*sqrt(5)) / 2
        return sign_nonneg_p_q5(2 * self.a + self.b, self.b)

    def pos(self) -> bool:
        return self.nonneg() and not self.is_zero()

    def denominators(self) -> tuple[int, int]:
        return (Fraction(self.a).denominator, Fraction(self.b).denominator)


def as_qphi(x: object) -> QPhi:
    return x if isinstance(x, QPhi) else QPhi(x, 0)


PHI = QPhi(0, 1)
PHI_INV = QPhi(-1, 1)
PHI_SQ = QPhi(1, 1)
PHI_INV_SQ = QPhi(2, -1)
SQRT5 = QPhi(-1, 2)


class QPhiS2:
    """Exact element u + v*sqrt(2) of Q(phi, sqrt(2)) with u, v in Q(phi)."""

    __slots__ = ("u", "v")

    def __init__(self, u: object, v: object = 0) -> None:
        self.u = as_qphi(u)
        self.v = as_qphi(v)

    def __repr__(self) -> str:
        return f"QPhiS2({self.u}, {self.v})"

    def __eq__(self, other: object) -> bool:
        o = as_qphis2(other)
        return self.u == o.u and self.v == o.v

    def __hash__(self) -> int:
        return hash((self.u, self.v))

    def __neg__(self) -> QPhiS2:
        return QPhiS2(-self.u, -self.v)

    def __add__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u + o.u, self.v + o.v)

    __radd__ = __add__

    def __sub__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u - o.u, self.v - o.v)

    def __rsub__(self, other: object) -> QPhiS2:
        return as_qphis2(other) - self

    def __mul__(self, other: object) -> QPhiS2:
        o = as_qphis2(other)
        return QPhiS2(self.u * o.u + 2 * (self.v * o.v), self.u * o.v + self.v * o.u)

    __rmul__ = __mul__

    def inv(self) -> QPhiS2:
        n_inv = (self.u * self.u - 2 * (self.v * self.v)).inv()
        return QPhiS2(self.u * n_inv, -(self.v * n_inv))

    def is_zero(self) -> bool:
        return self.u.is_zero() and self.v.is_zero()

    def nonneg(self) -> bool:
        un, vn = self.u.nonneg(), self.v.nonneg()
        return (un and vn) or (un and not vn and (self.u * self.u - 2 * (self.v * self.v)).nonneg()) or (
            vn and not un and (2 * (self.v * self.v) - self.u * self.u).nonneg())

    def pos(self) -> bool:
        return self.nonneg() and not self.is_zero()

    def coefficients(self) -> tuple:
        return (self.u.a, self.u.b, self.v.a, self.v.b)


def as_qphis2(x: object) -> QPhiS2:
    return x if isinstance(x, QPhiS2) else QPhiS2(x, 0)


SQRT2 = QPhiS2(0, 1)


def dot_vec(u: tuple, v: tuple):
    acc = u[0] * v[0]
    for a, b in zip(u[1:], v[1:]):
        acc = acc + a * b
    return acc


def scale_vec(c, u: tuple) -> tuple:
    return tuple(c * x for x in u)


def add_vec(u: tuple, v: tuple) -> tuple:
    return tuple(a + b for a, b in zip(u, v))


def sub_vec(u: tuple, v: tuple) -> tuple:
    return tuple(a - b for a, b in zip(u, v))


# Fast Z[phi]^4 vectors: flat 8-tuples (a0, b0, a1, b1, a2, b2, a3, b3) of ints.

def zdot(u: tuple, v: tuple) -> tuple[int, int]:
    a0, b0, a1, b1, a2, b2, a3, b3 = u
    c0, d0, c1, d1, c2, d2, c3, d3 = v
    bd = b0 * d0 + b1 * d1 + b2 * d2 + b3 * d3
    return (a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + bd,
            a0 * d0 + a1 * d1 + a2 * d2 + a3 * d3 + b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3 + bd)


def zmul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def zle(x: tuple[int, int], y: tuple[int, int]) -> bool:
    """Exact x <= y in Z[phi]."""
    da, db = y[0] - x[0], y[1] - x[1]
    return sign_nonneg_p_q5(2 * da + db, db)


def zvec(q: tuple) -> tuple:
    """QPhi 4-vector (integral coefficients) -> flat int 8-tuple."""
    return tuple(c for x in q for c in (int(x.a), int(x.b)))


def zvec_to_qphi(z: tuple) -> tuple:
    return tuple(QPhi(z[2 * k], z[2 * k + 1]) for k in range(4))


def zscale(c: tuple[int, int], z: tuple) -> tuple:
    return tuple(t for k in range(4) for t in zmul(c, (z[2 * k], z[2 * k + 1])))


def zadd(u: tuple, v: tuple) -> tuple:
    return tuple(a + b for a, b in zip(u, v))


def even_permutations(seq: tuple) -> list[tuple]:
    out = []
    for perm in itertools.permutations(range(len(seq))):
        inversions = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
        out.extend([tuple(seq[k] for k in perm)] * (1 - inversions % 2))
    return out


def cheb_c_poly(n: int) -> list[int]:
    """Monic Chebyshev polynomial C_n(x) = 2*T_n(x/2) as coefficient list [c_0, ..., c_n]."""
    prev2, prev1 = [2], [0, 1]
    for _ in range(n - 1):
        curr = [0] + prev1
        for i, c in enumerate(prev2):
            curr[i] -= c
        prev2, prev1 = prev1, curr
    return [prev2, prev1][min(n, 1)]


def eval_poly(coeffs: list[int], x):
    acc = x * 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_mod_monic(p: list[int], mod_poly: list[int]) -> list[int]:
    """Exact remainder of p modulo a monic integer polynomial."""
    require(mod_poly[-1] == 1, "POLY_MOD_NOT_MONIC", f"leading={mod_poly[-1]}")
    res = list(p)
    deg_m = len(mod_poly) - 1
    while len(res) > deg_m:
        lead = res[-1]
        shift = len(res) - 1 - deg_m
        for i in range(deg_m + 1):
            res[shift + i] -= lead * mod_poly[i]
        res.pop()
    while res and res[-1] == 0:
        res.pop()
    return res


# ---------------------------------------------------------------------------
# Niven-type obstruction validators
# ---------------------------------------------------------------------------

def verify_non_monic_quad_obstruction(a: int, b: int, c: int) -> int:
    """a*y^2 + b*y + c (a > 0, primitive, irreducible over Q, a != 1) has no algebraic-integer root,
    so y != 2*cos(r*pi) for every rational r. Returns the discriminant."""
    require(a > 0, "QUAD_LEADING_NOT_POSITIVE", f"a={a}")
    require(int_gcd(int_gcd(a, b), c) == 1, "QUAD_NOT_PRIMITIVE", f"({a},{b},{c})")
    disc = b * b - 4 * a * c
    root = isqrt_exact(abs(disc))
    require(disc < 0 or root * root != disc, "QUAD_REDUCIBLE", f"disc={disc}")
    require(a != 1, "QUAD_MONIC_NO_OBSTRUCTION", f"({a},{b},{c})")
    return disc


def verify_cheb_nonintegral_qphi(y: QPhi, q_max: int, base: int) -> None:
    """For q = 1..q_max, C_q(y) has maximal coefficient denominator exactly base^q (so C_q(y) is not in Z[phi])."""
    for q in range(1, q_max + 1):
        dens = eval_poly(cheb_c_poly(q), y).denominators()
        require(all(base ** q % d == 0 for d in dens) and max(dens) == base ** q,
                "CHEB_DENOMINATOR", f"q={q} dens={dens}")


# ---------------------------------------------------------------------------
# Part A: V120 geometry, tetrahedral cells, dual V600, dodecahedral cells, pi/6 duality
# ---------------------------------------------------------------------------

Z_ZERO = (0, 0)
Z_PHI = (0, 1)
Z_PHI_INV = (-1, 1)
Z_PHI_SQ = (1, 1)
Z_PHI_INV_SQ = (2, -1)
Z_SQRT5 = (-1, 2)


def zv(*coords: tuple[int, int]) -> tuple:
    return tuple(c for p in coords for c in p)


def zneg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[0], -x[1])


def build_v120() -> list[tuple]:
    """2*V120 (norm^2 = 4) in Z[phi]^4: 8 axis + 16 half + 96 golden vertices."""
    verts = []
    for pos in range(4):
        for s in (2, -2):
            coords = [Z_ZERO] * 4
            coords[pos] = (s, 0)
            verts.append(zv(*coords))
    for signs in itertools.product((1, -1), repeat=4):
        verts.append(zv(*[(s, 0) for s in signs]))
    for s0, s1, s2 in itertools.product((1, -1), repeat=3):
        base = (zmul((s0, 0), Z_PHI), (s1, 0), zmul((s2, 0), Z_PHI_INV), Z_ZERO)
        verts.extend(zv(*p) for p in even_permutations(base))
    return verts


def build_v600_orbits() -> list[list[tuple]]:
    """The explicit 8-orbit construction of sqrt(8)*V600 (norm^2 = 8) used in the Lean development."""
    def signed13(x: tuple[int, int], y: tuple[int, int]) -> list[tuple]:
        out = []
        for s in itertools.product((1, -1), repeat=4):
            for pos in range(4):
                coords = [zmul((s[k], 0), x if k == pos else y) for k in range(4)]
                out.append(zv(*coords))
        return out

    o1 = []
    for i, j in itertools.combinations(range(4), 2):
        for a, b in itertools.product((2, -2), repeat=2):
            coords = [Z_ZERO] * 4
            coords[i], coords[j] = (a, 0), (b, 0)
            o1.append(zv(*coords))

    def even_signed(vals: tuple, fixed_first: int | None) -> list[tuple]:
        out = []
        free = [k for k in range(4) if vals[k] != Z_ZERO and k != fixed_first]
        for s in itertools.product((1, -1), repeat=len(free)):
            coords = list(vals)
            for k, sk in zip(free, s):
                coords[k] = zmul((sk, 0), vals[k])
            out.extend(zv(*p) for p in even_permutations(tuple(coords)))
        return out

    o5 = even_signed((Z_PHI_SQ, Z_PHI_INV_SQ, (1, 0), Z_ZERO), None)
    o6 = even_signed((Z_SQRT5, Z_PHI_INV, Z_PHI, Z_ZERO), None)
    o7a = even_signed(((2, 0), (1, 0), Z_PHI, Z_PHI_INV), 0)
    o7b = even_signed(((-2, 0), (1, 0), Z_PHI, Z_PHI_INV), 0)
    return [o1, signed13(Z_SQRT5, (1, 0)), signed13(Z_PHI_INV_SQ, Z_PHI), signed13(Z_PHI_SQ, Z_PHI_INV),
            o5, o6, o7a, o7b]


def verify_v120_shell(v120: list[tuple], nn: tuple[int, int] = (0, 2)) -> list[list[int]]:
    """Cardinality, distinctness, norm 4, nearest-neighbour bound and kissing degree 12. Returns adjacency."""
    require(len(v120) == 120, "V120_CARD", f"got {len(v120)}")
    require(len(set(v120)) == 120, "V120_DUPLICATE")
    require({zdot(v, v) for v in v120} == {(4, 0)}, "V120_NORM")
    adj: list[list[int]] = []
    for i, u in enumerate(v120):
        dots = [zdot(u, w) for w in v120]
        require(all(zle(d, nn) for k, d in enumerate(dots) if k != i), "V120_NN_BOUND", f"vertex {i}")
        adj.append([k for k, d in enumerate(dots) if d == nn])
        require(len(adj[i]) == 12, "V120_KISSING", f"deg({i})={len(adj[i])}")
    return adj


def enumerate_tetrahedra(adj: list[list[int]]) -> list[tuple[int, int, int, int]]:
    adj_sets = [set(n) for n in adj]
    tets = []
    for a in range(len(adj)):
        for b in adj[a]:
            common = sorted(c for c in adj_sets[a] & adj_sets[b] if c > b) if b > a else []
            tets.extend((a, b, c, d) for c in common for d in common if d > c and d in adj_sets[c])
    return tets


def verify_v120_cells(v120: list[tuple], tets: list[tuple], expected_cells: int = 600) -> list[tuple]:
    """All 600 tetrahedral cells: exact covering cosine (2+3*phi)/8 at every circumcenter and global
    Voronoi optimality (exactly 4 ties) over all 120 vertices. Returns the 600 dual vertices (norm^2 = 8)."""
    require(len(tets) == expected_cells, "V120_CELL_COUNT", f"got {len(tets)}")
    dual = []
    for cell in tets:
        s = zadd(zadd(v120[cell[0]], v120[cell[1]]), zadd(v120[cell[2]], v120[cell[3]]))
        d0 = zdot(s, v120[cell[0]])
        require(all(zdot(s, v120[k]) == d0 for k in cell), "V120_CELL_EQUIDISTANT", f"cell {cell}")
        # cos^2 = d0^2 / (|s|^2 * 4) = (2 + 3*phi)/8  <=>  8 * d0^2 = 4 * (2 + 3*phi) * |s|^2
        lhs = zmul((8, 0), zmul(d0, d0))
        rhs = zmul((8, 12), zdot(s, s))
        w = zscale(Z_PHI_INV_SQ, s)  # s / phi^2, exact in Z[phi] since phi^-2 = 2 - phi
        require(lhs == rhs and zdot(w, w) == (8, 0), "V120_CELL_COS_SQ", f"cell {cell}")
        dots = [zdot(s, v) for v in v120]
        require(all(zle(d, d0) for d in dots), "V120_CELL_VORONOI", f"cell {cell}")
        require(dots.count(d0) == 4, "V120_CELL_TIES", f"cell {cell}")
        dual.append(w)
    require(len(set(dual)) == expected_cells, "V600_DUAL_CARD", f"got {len(set(dual))}")
    return dual


def verify_v600_orbit_construction(dual: list[tuple], orbits: list[list[tuple]]) -> list[tuple]:
    """Exact set equality between the 600 dual circumcenters and the explicit 8-orbit construction."""
    sizes = [len(o) for o in orbits]
    require(sizes == [24, 64, 64, 64, 96, 96, 96, 96], "V600_ORBIT_SIZES", f"{sizes}")
    flat = [w for o in orbits for w in o]
    require(len(set(flat)) == 600, "V600_ORBIT_DUPLICATE")
    require(set(flat) == set(dual), "V600_ORBIT_MISMATCH")
    return sorted(flat)


def count_directed_5_cycles(nodes: list[int], nbrs: dict[int, set[int]]) -> int:
    count = 0
    for a in nodes:
        for b in nbrs[a]:
            for c in nbrs[b] - {a}:
                for d in nbrs[c] - {a, b}:
                    count += sum(1 for e in nbrs[d] - {a, b, c} if a in nbrs[e])
    return count


def verify_v600_edge_graph(v600: list[tuple], edge_dot: tuple[int, int] = (-2, 6)) -> tuple[int, int]:
    """Global V600 edge graph: every vertex has exactly 4 nearest neighbours at `edge_dot`."""
    deg_set = set()
    for k, w in enumerate(v600):
        dots = [zdot(w, x) for m, x in enumerate(v600) if m != k]
        require(all(zle(d, edge_dot) for d in dots), "V600_NN_BOUND", f"vertex {k}")
        deg_set.add(dots.count(edge_dot))
    require(deg_set == {4}, "V600_EDGE_DEGREE", f"{deg_set}")
    return edge_dot


def verify_v600_cells(v120: list[tuple], tets: list[tuple], dual: list[tuple], v600: list[tuple],
                      edge_dot: tuple[int, int] = (-2, 6), expected_5cycles: int = 120) -> tuple[int, int]:
    """All 120 dodecahedral cells of V600: for each V120 vertex v, the 20 duals of the tetrahedra at v are
    exactly the V600 vertices maximizing <v, .>; inside the cell they form a regular dodecahedron
    (30 edges at the V600 edge dot product, cubic, 12 pentagons); every V600 vertex lies in 4 cells.
    Also checks the global V600 edge graph. Returns `edge_dot`."""
    index = {w: k for k, w in enumerate(v600)}
    membership = [0] * len(v600)
    for a, v in enumerate(v120):
        cell = sorted(index[dual[t]] for t, tet in enumerate(tets) if a in tet)
        require(len(cell) == 20, "V600_CELL_SIZE", f"vertex {a}")
        dots = [zdot(v, w) for w in v600]
        top = dots[cell[0]]
        require(all(zle(d, top) for d in dots), "V600_CELL_VORONOI", f"vertex {a}")
        require(sorted(k for k, d in enumerate(dots) if d == top) == cell, "V600_CELL_ARGMAX", f"vertex {a}")
        nbrs = {k: {m for m in cell if m != k and zdot(v600[k], v600[m]) == edge_dot} for k in cell}
        require(all(len(n) == 3 for n in nbrs.values()), "V600_CELL_CUBIC", f"vertex {a}")
        require(count_directed_5_cycles(cell, nbrs) == expected_5cycles, "V600_CELL_PENTAGONS", f"vertex {a}")
        for k in cell:
            membership[k] += 1
    require(set(membership) == {4}, "V600_CELL_MEMBERSHIP")
    return verify_v600_edge_graph(v600, edge_dot)


def verify_pi_over_6_duality(cos_a: QPhi, cos_b: QPhi) -> None:
    """For double angles A = 2*theta_cov(V120), B = 2*theta_pack(V600) in (0, pi/2) with
    cos A = cos_a, cos B = cos_b: A + B = pi/3 (i.e. half-angle sum pi/6) iff
    cos_a*cos_b - 1/2 > 0 and cos_a^2 + cos_b^2 - cos_a*cos_b = 3/4."""
    require(cos_a.pos() and (1 - cos_a).pos(), "DUALITY_COS_A_RANGE", f"{cos_a}")
    require(cos_b.pos() and (1 - cos_b).pos(), "DUALITY_COS_B_RANGE", f"{cos_b}")
    require((cos_a * cos_b - Fraction(1, 2)).pos(), "DUALITY_SINE_PRODUCT_SIGN")
    require(cos_a * cos_a + cos_b * cos_b - cos_a * cos_b == Fraction(3, 4), "DUALITY_PI_OVER_3")


def verify_part_a_identities(edge_dot: tuple[int, int], phi: QPhi = PHI,
                             minpoly_pi10: list[int] | None = None,
                             cov_cos_sq: QPhi | None = None) -> tuple[QPhi, QPhi]:
    minpoly_pi10 = [5, 0, -5, 0, 1] if minpoly_pi10 is None else minpoly_pi10
    cov_cos_sq = QPhi(Fraction(2, 8), Fraction(3, 8)) if cov_cos_sq is None else cov_cos_sq
    # Chebyshev identities: C_5(phi) = 2*cos(5*pi/5) = -2 and C_10(phi) = 2.
    require(eval_poly(cheb_c_poly(5), phi) == -2 and eval_poly(cheb_c_poly(10), phi) == 2, "A_CHEB5_PHI")
    # u = 2*cos(pi/10) has minimal polynomial u^4 - 5u^2 + 5: C_5(u) = 0 and C_10(u) = -2.
    c10_plus_2 = cheb_c_poly(10)
    c10_plus_2[0] += 2
    require(poly_mod_monic(cheb_c_poly(5), minpoly_pi10) == [] and poly_mod_monic(c10_plus_2, minpoly_pi10) == [],
            "A_CHEB5_PI10")

    # Double angles y = 2*cos(2*theta): covering of V120 and packing of V600.
    y_cov = 4 * cov_cos_sq - 2
    y_pack600 = 2 * QPhi(Fraction(edge_dot[0], 8), Fraction(edge_dot[1], 8))
    gap = QPhi(Fraction(2, 4), Fraction(1, 4)) - cov_cos_sq
    require(y_cov == QPhi(-1, Fraction(3, 2))
            and 4 * y_cov * y_cov + 2 * y_cov - 11 == 0
            and gap == QPhi(Fraction(1, 4), Fraction(-1, 8)) and gap.pos(), "A_Y_COV")
    require(4 * y_pack600 * y_pack600 - 2 * y_pack600 - 11 == 0, "A_Y_PACK600_MINPOLY")
    # packing of V120: 2*cos(2*theta_pack) = 2*cos(pi/5) = phi, root of the MONIC y^2 - y - 1.
    require(phi * phi - phi - 1 == 0, "A_Y_PACK120_MINPOLY")
    verify_non_monic_quad_obstruction(4, 2, -11)
    verify_non_monic_quad_obstruction(4, -2, -11)
    verify_cheb_nonintegral_qphi(y_cov, 30, 2)
    verify_pi_over_6_duality(y_cov * Fraction(1, 2), y_pack600 * Fraction(1, 2))
    return y_cov, y_pack600


def verify_part_a() -> dict:
    v120 = build_v120()
    adj = verify_v120_shell(v120)
    tets = enumerate_tetrahedra(adj)
    dual = verify_v120_cells(v120, tets)
    v600 = verify_v600_orbit_construction(dual, build_v600_orbits())
    edge_dot = verify_v600_cells(v120, tets, dual, v600)
    y_cov, y_pack600 = verify_part_a_identities(edge_dot)
    return {"v120": v120, "v600": v600, "tets": tets, "y_cov": y_cov, "y_pack600": y_pack600}


# ---------------------------------------------------------------------------
# Part B: fourth-moment (Zener) isotropy
# ---------------------------------------------------------------------------

def odd_multiplicity(idx: tuple) -> bool:
    return any(idx.count(k) % 2 == 1 for k in set(idx))


def four_design_moments(shell: list[tuple], dim: int, zero) -> tuple:
    """Full symmetric fourth-moment tensor over sorted index tuples: odd moments vanish,
    alpha = sum v_i^4 uniform in i, beta = sum v_i^2 v_j^2 uniform in i != j. Returns (alpha, beta)."""
    require(len(shell) > 0 and all(len(v) == dim for v in shell), "MOMENT_SHAPE", f"dim={dim}")
    alphas, betas = set(), set()
    for idx in itertools.combinations_with_replacement(range(dim), 4):
        m = zero
        for v in shell:
            m = m + v[idx[0]] * v[idx[1]] * v[idx[2]] * v[idx[3]]
        require(m == zero or not odd_multiplicity(idx), "MOMENT_ODD_NONZERO", f"{idx}")
        alphas.update([m] * (len(set(idx)) == 1))
        betas.update([m] * (idx[0] == idx[1] != idx[2] == idx[3]))
    require(len(alphas) == 1, "MOMENT_ALPHA_NONUNIFORM", f"{alphas}")
    require(len(betas) == 1, "MOMENT_BETA_NONUNIFORM", f"{betas}")
    return (alphas.pop(), betas.pop())


def verify_four_design_zener(shell: list[tuple], dim: int, zero=0) -> tuple:
    """Moments plus Zener isotropy A = 2*beta/(alpha - beta) = 1, i.e. alpha = 3*beta."""
    alpha, beta = four_design_moments(shell, dim, zero)
    require(alpha == 3 * beta, "ZENER_ANISOTROPIC", f"alpha={alpha} beta={beta}")
    return (alpha, beta)


def build_dn_shell(n: int) -> list[tuple]:
    vecs = []
    for i, j in itertools.combinations(range(n), 2):
        for si, sj in itertools.product((1, -1), repeat=2):
            v = [0] * n
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    return vecs


def verify_dn_family(
    n: int,
    shell: list[tuple] | None = None,
    zener_rhs_mult: int = 2,
    expected_iso_n: int = 4,
    quartic_beta_mult: int = 3,
) -> tuple[int, int]:
    """D_n: alpha = 4(n-1), beta = 4, cleared Zener (n-2)*2*beta = 2*(alpha-beta), isotropic iff n = 4,
    and the quartic identity sum <v,u>^4 = 3*beta*|u|^4 + (alpha - 3*beta)*sum u_i^4 at test directions."""
    if shell is None:
        shell = build_dn_shell(n)
    require(len(shell) == 2 * n * (n - 1), "DN_CARD", f"n={n}")
    alpha, beta = four_design_moments(shell, n, 0)
    require(alpha == 4 * (n - 1) and beta == 4, "DN_MOMENTS", f"n={n} alpha={alpha} beta={beta}")
    require((n - 2) * 2 * beta == zener_rhs_mult * (alpha - beta), "DN_ZENER_RATIO", f"n={n}")
    require((alpha == 3 * beta) == (n == expected_iso_n), "DN_ISOTROPY_IFF_4", f"n={n}")
    for u in (tuple(range(1, n + 1)), tuple((-1) ** k * (k * k + 1) for k in range(n))):
        direct = sum(dot_vec(v, u) ** 4 for v in shell)
        s2 = sum(x * x for x in u)
        formula = quartic_beta_mult * beta * s2 * s2 + (alpha - quartic_beta_mult * beta) * sum(x ** 4 for x in u)
        require(direct == formula, "DN_QUARTIC_IDENTITY", f"n={n} u={u}")
    return (alpha, beta)


def build_two_e8_shell() -> list[tuple]:
    vecs = []
    for i, j in itertools.combinations(range(8), 2):
        for si, sj in itertools.product((2, -2), repeat=2):
            v = [0] * 8
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    for signs in itertools.product((1, -1), repeat=7):
        prod = 1
        for s in signs:
            prod *= s
        vecs.append(signs + (prod,))
    return vecs


def build_golay_rows() -> list[int]:
    """Generator [I_12 | B] of the extended binary Golay code from quadratic residues mod 11."""
    zero_or_qr = {0} | {(x * x) % 11 for x in range(1, 11)}
    rows = [1 | sum(1 << (13 + j) for j in range(11))]
    for i in range(1, 12):
        rows.append((1 << i) | (1 << 12) | sum(1 << (13 + j) for j in range(11) if (j - (i - 1)) % 11 in zero_or_qr))
    return rows


def verify_golay_g24(rows: list[int]) -> tuple[list[int], list[int]]:
    """[24,12,8] Golay code: 12 rows of 24 bits, self-orthogonal, rank 12, weight enumerator
    (1, 759, 2576, 759, 1), and octad 1-/2-design parameters lambda_1 = 253, lambda_2 = 77.
    Returns (codewords, octads)."""
    require(len(rows) == 12 and all(0 <= r < (1 << 24) for r in rows), "GOLAY_ROW_SHAPE")
    require(all((a & b).bit_count() % 2 == 0 for a in rows for b in rows), "GOLAY_NOT_SELF_ORTHOGONAL")
    codewords = [0]
    for r in rows:
        codewords.extend([c ^ r for c in codewords])
    require(len(set(codewords)) == 4096, "GOLAY_RANK")
    spectrum: dict[int, int] = {}
    for c in codewords:
        spectrum[c.bit_count()] = spectrum.get(c.bit_count(), 0) + 1
    octads = [c for c in codewords if c.bit_count() == 8]
    pair_counts = {sum(1 for o in octads if o >> i & 1 and o >> j & 1) for i, j in itertools.combinations(range(24), 2)}
    require(spectrum == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
            and {sum(1 for o in octads if o >> i & 1) for i in range(24)} == {253}
            and pair_counts == {77}, "GOLAY_SPECTRUM", f"{spectrum}")
    return codewords, octads


_RES4 = {x: x & 3 for x in range(-8, 9)}
_ABS = {x: abs(x) for x in range(-8, 9)}
_NEG = {x: 49 if x < 0 else 48 for x in range(-8, 9)}
_PARITY = bytes.maketrans(bytes([0, 1, 2, 3]), bytes([0, 1, 0, 1]))
_RES_IS_1 = bytes.maketrans(bytes([0, 1, 2, 3]), b"0100")
_RES_IS_2 = bytes.maketrans(bytes([0, 1, 2, 3]), b"0010")


def build_leech_min_vectors(codewords: list[int], octads: list[int]) -> list[tuple]:
    """The three shapes of minimal vectors of sqrt(8)*Lambda_24 (Conway-Sloane, SPLAG Ch. 4 Sec. 11):
    (+-4^2, 0^22), (+-2^8 on an octad, even number of minus signs, 0^16), (-+3, +-1^23) from codewords."""
    vecs = []
    for i, j in itertools.combinations(range(24), 2):
        for si, sj in itertools.product((4, -4), repeat=2):
            v = [0] * 24
            v[i], v[j] = si, sj
            vecs.append(tuple(v))
    even8 = [s for s in itertools.product((2, -2), repeat=8) if s.count(-2) % 2 == 0]
    for o in octads:
        supp = [k for k in range(24) if o >> k & 1]
        for s in even8:
            v = [0] * 24
            for k, x in zip(supp, s):
                v[k] = x
            vecs.append(tuple(v))
    for c in codewords:
        signs = [1 - 2 * (c >> j & 1) for j in range(24)]
        for i in range(24):
            v = list(signs)
            v[i] = -3 * signs[i]
            vecs.append(tuple(v))
    return vecs


def leech_shape_counts(code_weights: dict[int, int], odd_coeff: int = 8) -> dict[str, int]:
    """Completeness: every norm-32 vector of sqrt(8)*Lambda_24 has one of the enumerated shapes.
    Even vectors: n4*16 + n2*4 = 32 with the +-2 positions a codeword; odd vectors: 24 odd coordinates
    with n1 + 9*n3 + 25*n5 = 32, n1 + n3 + n5 = 24. Returns the predicted count per shape."""
    counts = {}
    for n4 in range(3):
        n2 = (32 - 16 * n4) >> 2
        counts[f"even_{n4}x4_{n2}x2"] = (4 * 276) * (n2 == 0) + code_weights.get(n2, 0) * 128 * (n2 > 0) * (n4 == 0) + (
            code_weights.get(n2, 0) * 1 * (n4 == 1))
    odd = [(n3, n5) for n3 in range(25) for n5 in range(25 - n3) if odd_coeff * n3 + 24 * n5 == 8]
    require(odd == [(1, 0)], "LEECH_ODD_SHAPES", f"{odd}")
    counts["odd_1x3_23x1"] = 24 * sum(code_weights.values())
    return counts


def verify_leech_196560(codewords: list[int], octads: list[int], rows: list[int],
                        vec_builder=build_leech_min_vectors, expected_count: int = 196560,
                        expected_direct_odd: list[int] | None = None) -> dict:
    """Explicit enumeration + per-vector checks of ALL minimal vectors of sqrt(8)*Lambda_24, alpha/beta from
    the enumerated vectors, and vanishing of all odd fourth moments via sign-flip invariance."""
    code_set = set(codewords)
    weights: dict[int, int] = {}
    for c in codewords:
        weights[c.bit_count()] = weights.get(c.bit_count(), 0) + 1
    predicted = leech_shape_counts(weights)
    require(sum(predicted.values()) == expected_count, "LEECH_PREDICTED_TOTAL", f"{predicted}")
    vecs = vec_builder(codewords, octads)
    require(len(vecs) == expected_count, "LEECH_COUNT", f"got {len(vecs)}")
    classes: dict[bytes, set[int]] = {}
    norms, parity_ok, sum_ok, golay_ok = set(), set(), set(), set()
    for v in vecs:
        res = bytes(map(_RES4.__getitem__, v))
        m = res[0] & 1
        norms.add(sum(map(mul, v, v)))
        parity_ok.add(res.translate(_PARITY) == bytes([m]) * 24)
        sum_ok.add(sum(v) % 8 == 4 * m)
        golay_ok.add(int(res.translate(_RES_IS_1 if m else _RES_IS_2)[::-1], 2) in code_set)
        classes.setdefault(bytes(map(_ABS.__getitem__, v)), set()).add(int(bytes(map(_NEG.__getitem__, v))[::-1], 2))
    require(norms == {32}, "LEECH_NORM", f"{norms}")
    require(parity_ok == {True}, "LEECH_PARITY_CLASS")
    require(sum_ok == {True}, "LEECH_SUM_MOD8")
    require(golay_ok == {True}, "LEECH_GOLAY_RESIDUES")
    require(sum(len(s) for s in classes.values()) == expected_count, "LEECH_DUPLICATE")
    by_shape = {"even_2x4_0x2": 0, "even_1x4_4x2": 0, "even_0x4_8x2": 0, "odd_1x3_23x1": 0}
    for a, signs in classes.items():
        key = (f"odd_1x3_23x1" if a.count(1) == 23 else f"even_{a.count(4)}x4_{a.count(2)}x2")
        by_shape[key] = by_shape.get(key, 0) + len(signs)
    require(by_shape == predicted, "LEECH_SHAPE_COUNTS", f"{by_shape} vs {predicted}")
    # Fourth moments from the enumerated vectors (grouped by absolute-value pattern).
    alpha, beta = [0] * 24, {}
    for a, signs in classes.items():
        q = [x * x for x in a]
        for i in range(24):
            alpha[i] += len(signs) * q[i] * q[i]
        for i, j in itertools.combinations([k for k in range(24) if q[k]], 2):
            beta[(i, j)] = beta.get((i, j), 0) + len(signs) * q[i] * q[j]
    require(len(set(alpha)) == 1, "LEECH_ALPHA_NONUNIFORM")
    require(len(beta) == 276 and len(set(beta.values())) == 1, "LEECH_BETA_NONUNIFORM")
    alpha0, beta0 = alpha[0], beta[(0, 1)]
    require(24 * alpha0 + 24 * 23 * beta0 == expected_count * 32 * 32 and alpha0 == 3 * beta0,
            "LEECH_ZENER", f"alpha={alpha0} beta={beta0}")
    # Odd moments: the shell is invariant under the sign change eps_r on the support of every generator
    # row r, and every odd-multiplicity index set T (|T| in {2, 4}) meets some row oddly, so
    # sum_v m_T(v) = -sum_v m_T(v) = 0 for all 17,250 odd monomials.
    for a, signs in classes.items():
        supp = int(bytes(48 + (x != 0) for x in a)[::-1], 2)
        require(all({s ^ (r & supp) for s in signs} == signs for r in rows), "LEECH_SIGN_INVARIANCE")
    odd_sets = [sum(1 << k for k in t) for size in (2, 4) for t in itertools.combinations(range(24), size)]
    require(all(any((t & r).bit_count() % 2 for r in rows) for t in odd_sets), "LEECH_ODD_SET_UNCOVERED")
    direct = [sum(v[0] * v[0] * v[0] * v[1] for v in vecs), sum(v[0] * v[0] * v[1] * v[2] for v in vecs),
              sum(v[0] * v[1] * v[2] * v[3] for v in vecs)]
    exp_odd = [0, 0, 0] if expected_direct_odd is None else expected_direct_odd
    require(direct == exp_odd, "LEECH_DIRECT_ODD_MOMENT", f"{direct}")
    odd_monomial_count = sum(1 for t in itertools.combinations_with_replacement(range(24), 4) if odd_multiplicity(t))
    return {"count": len(vecs), "alpha": alpha0, "beta": beta0, "classes": len(classes),
            "odd_monomials": odd_monomial_count}


def verify_part_b_shells(v120: list[tuple], e8: list[tuple],
                         expected_v120: tuple = (240, 80), expected_e8: tuple = (576, 192)) -> tuple:
    v120_q = [zvec_to_qphi(v) for v in v120]
    a120, b120 = verify_four_design_zener(v120_q, 4, QPhi(0))
    require((a120, b120) == expected_v120, "B_V120_MOMENTS", f"{a120} {b120}")
    require(len(e8) == 240 and {dot_vec(v, v) for v in e8} == {8}, "B_E8_SHELL")
    a8, b8 = verify_four_design_zener(e8, 8, 0)
    require((a8, b8) == expected_e8, "B_E8_MOMENTS", f"{a8} {b8}")
    return (a120, b120), (a8, b8)


def verify_part_b(v120: list[tuple]) -> dict:
    dn = {n: verify_dn_family(n) for n in range(3, 11)}
    v120_m, e8_m = verify_part_b_shells(v120, build_two_e8_shell())
    rows = build_golay_rows()
    codewords, octads = verify_golay_g24(rows)
    leech = verify_leech_196560(codewords, octads, rows)
    return {"dn": dn, "v120": v120_m, "e8": e8_m, "leech": leech, "rows": rows}


# ---------------------------------------------------------------------------
# Part C: V720 covering bound on the H_4 chamber
# ---------------------------------------------------------------------------

V720_COS_SQ_NUM = QPhiS2(QPhi(96, 121), QPhi(57, 86))  # cos^2(theta_cov(V720)) = V720_COS_SQ_NUM / 604


def reflect_zphi(n: tuple, v: tuple) -> tuple:
    """s_n(v) = v - (2<v,n>/<n,n>) n for |n|^2 = 4*phi^-2: coefficient <v,n>*phi^2/2, required integral."""
    t = zmul(zdot(v, n), Z_PHI_SQ)
    require(t[0] % 2 == 0 and t[1] % 2 == 0, "H4_REFLECT_NOT_INTEGRAL", f"{t}")
    return zadd(v, zscale((-(t[0] >> 1), -(t[1] >> 1)), n))


def h4_simple_roots() -> list[tuple]:
    t1, t2 = zv((2, 0), Z_ZERO, Z_ZERO, Z_ZERO), zv(Z_PHI, (1, 0), Z_PHI_INV, Z_ZERO)
    t3, t4 = zv(Z_PHI, Z_ZERO, (1, 0), Z_PHI_INV), zv(Z_PHI, Z_PHI_INV, Z_ZERO, (1, 0))
    neg = zscale((-1, 0), t2)
    return [zadd(t1, neg), zadd(t2, zscale((-1, 0), t3)), zadd(t3, zscale((-1, 0), t4)),
            zv(Z_ZERO, Z_PHI_INV_SQ, zneg(Z_PHI_INV), (1, 0))]


def h4_chamber_rays() -> list[tuple]:
    t1, t2, t3 = zv((2, 0), Z_ZERO, Z_ZERO, Z_ZERO), zv(Z_PHI, (1, 0), Z_PHI_INV, Z_ZERO), zv(Z_PHI, Z_ZERO, (1, 0), Z_PHI_INV)
    r1 = zadd(t1, t2)
    return [t1, r1, zadd(r1, t3), zv(Z_PHI_SQ, Z_PHI_INV, Z_PHI_INV, Z_PHI_INV)]


def verify_h4_system(roots: list[tuple], rays: list[tuple], v120: list[tuple], v600: list[tuple]) -> None:
    """Coxeter-Cartan Gram matrix of H_4, closure of V120 and V600 under all 4 simple reflections,
    duality rays/roots, and membership of the two Voronoi centers."""
    norm = (8, -4)
    require([zdot(r, r) for r in roots] == [norm] * 4, "H4_ROOT_NORM")
    gram = {(i, j): zdot(roots[i], roots[j]) for i, j in itertools.combinations(range(4), 2)}
    expected = {(0, 1): (-4, 2), (0, 2): Z_ZERO, (0, 3): Z_ZERO, (1, 2): (-4, 2), (1, 3): Z_ZERO, (2, 3): (2, -2)}
    require(gram == expected, "H4_CARTAN", f"{gram}")
    sets = (set(v120), set(v600))
    for r in roots:
        require(all((s := reflect_zphi(r, v)) in sets[0] and reflect_zphi(r, s) == v for v in v120), "H4_REFLECT_V120")
        require(all(reflect_zphi(r, w) in sets[1] for w in v600), "H4_REFLECT_V600")
    for i, ray in enumerate(rays):
        dots = [zdot(ray, r) for r in roots]
        require(all(d == Z_ZERO for j, d in enumerate(dots) if j != i), "H4_RAY_ORTHOGONAL", f"ray {i}")
        require(zle(Z_ZERO, dots[i]) and dots[i] != Z_ZERO, "H4_RAY_POSITIVE", f"ray {i}")
    require(rays[0] in sets[0] and rays[3] in sets[1], "H4_CENTERS_MEMBERSHIP")


def verify_chamber_voronoi(rays: list[tuple], v120: list[tuple], v600: list[tuple]) -> None:
    """Voronoi optimality of r0 in V120 and r3 in V600 at all 4 chamber rays, with exact tie counts."""
    ties = []
    for ray in rays:
        for verts, center in ((v120, rays[0]), (v600, rays[3])):
            top = zdot(ray, center)
            dots = [zdot(ray, w) for w in verts]
            require(all(zle(d, top) for d in dots), "C_VORONOI", f"ray {ray}")
            ties.append(dots.count(top))
    require(ties == [1, 20, 2, 5, 3, 2, 4, 1], "C_VORONOI_TIES", f"{ties}")


def lift_rays(rays: list[tuple]) -> list[tuple]:
    """Cleared rays in Q(phi, sqrt2)^4: ray0 = 2*r0, ray1 = r1, ray2 = r2, ray3 = sqrt(2)*r3."""
    scal = [QPhiS2(2), QPhiS2(1), QPhiS2(1), SQRT2]
    return [tuple(c * QPhiS2(x) for x in zvec_to_qphi(r)) for c, r in zip(scal, rays)]


def eval_cert_entry(u: tuple, r: tuple, s: tuple, cos_sq_num: QPhiS2) -> QPhiS2:
    """Cleared certificate form B_u(r, s) = 151*<r,u>*<s,u> - 4*cos_sq_num*<r,s> (cos^2 = cos_sq_num/604,
    |u|^2 = 16), so B_u(x, x) >= 0 iff the angle between x and u is at most theta."""
    return 151 * (dot_vec(r, u) * dot_vec(s, u)) - 4 * cos_sq_num * dot_vec(r, s)


def bisector_rays(rays_s2: list[tuple]) -> tuple:
    ray0, ray1, ray2, ray3 = rays_s2
    d = [dot_vec(ray0, sub_vec(ray0, ray3))] + [dot_vec(rk, sub_vec(ray3, ray0)) for rk in (ray1, ray2, ray3)]
    w = [add_vec(scale_vec(d[k], ray0), scale_vec(d[0], rk)) for k, rk in ((1, ray1), (2, ray2), (3, ray3))]
    return d, w


def verify_v720_certificates(rays_s2: list[tuple], cos_sq_num: QPhiS2) -> None:
    """M^(0) (4x4 on Delta_0) and M^(3) (6x6 on Delta_3) have all entries >= 0, both tight at W1."""
    ray0, ray1, ray2, ray3 = rays_s2
    require(dot_vec(ray0, ray0) == 16 and dot_vec(ray3, ray3) == 16, "C_EQUAL_NORM_16")
    d, w = bisector_rays(rays_s2)
    require(all(dk.pos() for dk in d), "C_BISECTOR_OFFSETS")
    m0 = [ray0] + w
    m3 = [ray1, ray2, ray3] + w
    for tag, center, basis in (("M0", ray0, m0), ("M3", ray3, m3)):
        require(all(eval_cert_entry(center, r, s, cos_sq_num).nonneg() for r in basis for s in basis),
                f"CERT_{tag}_NEGATIVE")
    require(eval_cert_entry(ray0, w[0], w[0], cos_sq_num).is_zero()
            and eval_cert_entry(ray3, w[0], w[0], cos_sq_num).is_zero(), "CERT_NOT_TIGHT")


def verify_v720_cone_bound(x: tuple, roots_s2: list[tuple], rays_s2: list[tuple], cos_sq_num: QPhiS2) -> int:
    """A point x of the chamber (<x, n_k> >= 0 for all 4 roots) is within theta of ray0 or ray3.
    Returns the index (0 or 3) of a covering center."""
    require(all(dot_vec(x, n).nonneg() for n in roots_s2), "CONE_POINT_OUTSIDE_CHAMBER")
    ok = [eval_cert_entry(rays_s2[k], x, x, cos_sq_num).nonneg() for k in (0, 3)]
    require(any(ok), "CONE_BOUND_VIOLATED")
    return [0, 3][ok.index(True)]


def psi151(z: QPhiS2) -> int:
    """Ring homomorphism Z[phi, sqrt2] -> F_151 with phi -> 28, sqrt2 -> 105."""
    coeffs = z.coefficients()
    require(all(Fraction(c).denominator == 1 for c in coeffs), "MOD151_NOT_INTEGRAL", f"{coeffs}")
    ua, ub, va, vb = (int(c) for c in coeffs)
    return (ua + ub * 28 + (va + vb * 28) * 105) % 151


def verify_v720_mod151(y_num: QPhiS2, q_max: int, phi_img: int = 28, sqrt2_img: int = 105,
                       expected_residues: list[int] | None = None) -> list[int]:
    """With Y = 151*y in Z[phi, sqrt2] and psi(Y) a unit mod 151, every monic C_q gives
    psi(151^q * (C_q(y) - s)) = psi(Y)^q != 0 mod 151, hence C_q(y) != s for all integers s."""
    require((phi_img * phi_img - phi_img - 1) % 151 == 0, "MOD151_PHI_RELATION")
    require((sqrt2_img * sqrt2_img - 2) % 151 == 0, "MOD151_SQRT2_RELATION")
    unit = psi151(y_num)
    require(unit != 0 and unit * pow(unit, 149, 151) % 151 == 1, "MOD151_NOT_UNIT", f"psi={unit}")
    y = y_num * QPhiS2(Fraction(1, 151))
    residues = []
    for q in range(1, q_max + 1):
        val = (151 ** q) * eval_poly(cheb_c_poly(q), y)
        residues.append(psi151(val))
        exp_r = pow(unit, q, 151) if expected_residues is None else expected_residues[q - 1]
        require(residues[-1] == exp_r, "MOD151_CHEB_RESIDUE", f"q={q}")
    return residues


def arctan_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Alternating Taylor series (0 < x < 1): partial sums with odd/even counts bracket arctan(x)."""
    s, partial = Fraction(0), []
    for k in range(terms):
        s += Fraction((-1) ** k) * x ** (2 * k + 1) * frac_inv(2 * k + 1)
        partial.append(s)
    return (min(partial[-2:]), max(partial[-2:]))


def cos_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Alternating Taylor series of cos (0 <= x <= 1): consecutive partial sums bracket cos(x)."""
    s, term, partial = Fraction(0), Fraction(1), []
    for k in range(terms):
        s += term
        partial.append(s)
        term = -term * x * x * frac_inv((2 * k + 1) * (2 * k + 2))
    return (min(partial[-2:]), max(partial[-2:]))


def verify_angle_enclosure(cos_sq: QPhiS2, deg_lo: Fraction, deg_hi: Fraction,
                           pi_bounds: tuple[Fraction, Fraction] | None = None) -> None:
    """Rigorous enclosure deg_lo < theta < deg_hi (degrees) for theta in (0, 90) with cos^2(theta) = cos_sq,
    using Machin's formula pi = 16*atan(1/5) - 4*atan(1/239) and alternating-series bounds."""
    require(0 < deg_lo and deg_lo < deg_hi and deg_hi < 45, "ANGLE_RANGE", f"{deg_lo} {deg_hi}")
    if pi_bounds is None:
        a5, a239 = arctan_bounds(Fraction(1, 5), 30), arctan_bounds(Fraction(1, 239), 10)
        pi_lo, pi_hi = 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]
    else:
        pi_lo, pi_hi = pi_bounds
    require(Fraction(314159, 100000) < pi_lo and pi_hi < Fraction(314160, 100000), "ANGLE_PI_BOUNDS")
    # cos is decreasing on [0, pi/2]: cos(theta_hi) <= cos(x_lo(theta_hi)) <= upper partial sum, etc.
    cos_hi_upper = cos_bounds(deg_hi * pi_lo * Fraction(1, 180), 30)[1]
    cos_lo_lower = cos_bounds(deg_lo * pi_hi * Fraction(1, 180), 30)[0]
    require((cos_sq - cos_hi_upper * cos_hi_upper).pos(), "ANGLE_ENCLOSURE_UPPER", f"deg_hi={deg_hi}")
    require((cos_lo_lower * cos_lo_lower - cos_sq).pos(), "ANGLE_ENCLOSURE_LOWER", f"deg_lo={deg_lo}")


def verify_v720_witness_and_cone(roots_s2: list[tuple], rays_s2: list[tuple], w1: tuple,
                                 lifted120: list[tuple], lifted600: list[tuple],
                                 cos_sq_num: QPhiS2, quartic: list[int] | None = None,
                                 expected_centers: set[int] | None = None) -> tuple[QPhiS2, list[int]]:
    require(eval_cert_entry(rays_s2[0], w1, w1, cos_sq_num).is_zero(), "C_W1_TIGHT")
    # W1 lower bound: nearest lifted V120 / V600 points to W1 are ray0 / ray3 at equal dot product.
    top = dot_vec(w1, rays_s2[0])
    require(all((top - dot_vec(w1, p)).nonneg() for p in lifted120 + lifted600), "C_W1_NEAREST")
    # Sample cone points a0*ray0 + ... + a3*ray3 with a_k in {0, 1, phi, 2}: bound holds at each.
    centers = set()
    for coeffs in itertools.product((0, 1, PHI, 2), repeat=4):
        x = tuple(QPhiS2(coeffs[0]) * c for c in rays_s2[0])
        for k in range(1, 4):
            x = add_vec(x, tuple(QPhiS2(coeffs[k]) * c for c in rays_s2[k]))
        centers.add(verify_v720_cone_bound(x, roots_s2, rays_s2, cos_sq_num) if any(
            not as_qphi(c).is_zero() for c in coeffs) else 0)
    exp_c = {0, 3} if expected_centers is None else expected_centers
    require(centers == exp_c, "C_CONE_SAMPLE_CENTERS", f"{centers}")
    y720_num = cos_sq_num - QPhiS2(302)  # 151 * y720, y720 = 2*cos(2*theta) = 4*cos^2 - 2
    y720 = y720_num * QPhiS2(Fraction(1, 151))
    q_poly = [-1759, -1822, 89, 582, 151] if quartic is None else quartic
    require(eval_poly(q_poly, y720).is_zero(), "C_Y720_QUARTIC")
    residues = verify_v720_mod151(y720_num, 24)
    return y720_num, residues


def verify_part_c(v120: list[tuple], v600: list[tuple]) -> dict:
    roots = h4_simple_roots()
    rays = h4_chamber_rays()
    verify_h4_system(roots, rays, v120, v600)
    verify_chamber_voronoi(rays, v120, v600)
    rays_s2 = lift_rays(rays)
    roots_s2 = [tuple(QPhiS2(x) for x in zvec_to_qphi(r)) for r in roots]
    verify_v720_certificates(rays_s2, V720_COS_SQ_NUM)
    _, w = bisector_rays(rays_s2)
    w1 = w[0]
    lifted120 = [tuple(2 * QPhiS2(x) for x in zvec_to_qphi(v)) for v in v120]
    lifted600 = [tuple(SQRT2 * QPhiS2(x) for x in zvec_to_qphi(v)) for v in v600]
    _, residues = verify_v720_witness_and_cone(roots_s2, rays_s2, w1, lifted120, lifted600, V720_COS_SQ_NUM)
    verify_angle_enclosure(V720_COS_SQ_NUM * QPhiS2(Fraction(1, 604)), Fraction(138922784356, 10 ** 10),
                           Fraction(138922784357, 10 ** 10))
    return {"roots_s2": roots_s2, "rays_s2": rays_s2, "w1": w1, "residues": residues}


# ---------------------------------------------------------------------------
# Audits: this script, and the Lean project
# ---------------------------------------------------------------------------

_FLOAT_MODULES = frozenset({"math", "cmath", "decimal", "numpy", "random", "statistics"})
_FLOAT_NAMES = frozenset({"float", "to_float", "acos", "asin", "atan", "sqrt", "degrees", "radians", "isclose"})
_SCRATCH_MARK = "Wa" + "it:"


def audit_self_exact_q(script_path: Path) -> int:
    """Static AST audit: no float literals, no `/`, no bare `assert`, no float modules or float
    conversions, no scratch markers. Returns the number of AST nodes inspected."""
    source = Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(source)
    nodes = list(ast.walk(tree))
    for node in nodes:
        mods = [a.name.split(".")[0] for a in node.names] if isinstance(node, ast.Import) else (
            [str(node.module).split(".")[0]] if isinstance(node, ast.ImportFrom) else [])
        require(not set(mods) & _FLOAT_MODULES, "SELF_FORBIDDEN_IMPORT", f"line {getattr(node, 'lineno', 0)}")
        require(not (isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex")),
                "SELF_FLOAT_LITERAL", f"line {getattr(node, 'lineno', 0)}")
        require(not isinstance(node, ast.Div), "SELF_TRUE_DIVISION")
        require(not isinstance(node, ast.Assert), "SELF_BARE_ASSERT", f"line {getattr(node, 'lineno', 0)}")
        name = node.id if isinstance(node, ast.Name) else (node.attr if isinstance(node, ast.Attribute) else "")
        require(name not in _FLOAT_NAMES, "SELF_FLOAT_NAME", f"{name}")
    require(_SCRATCH_MARK not in source, "SELF_SCRATCH_MARKER")
    return len(nodes)


LEAN_MODULES = ("ZPhi", "ChebyshevObstruction", "V120Geometry", "FourDesignIsotropy", "V720Covering")
LEAN_FORBIDDEN = (
    "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "opaque",
    "partial", "set_option", "ofReduceBool", "trustCompiler", "Lean.ofReduceBool", "Lean.trustCompiler",
    "Classical", "noncomputable", "skipKernelTC", "run_cmd", "run_tac", "elab",
)
LEAN_PERMITTED_AXIOM_SETS = (frozenset(), frozenset({"propext"}), frozenset({"Quot.sound"}),
                             frozenset({"propext", "Quot.sound"}))
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"


def strip_lean_comments(text: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments; blank out string literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth > 0:
            depth += (two == "/-") - (two == "-/")
            out.append("\n" if text[i] == "\n" else "")
            i += 2 if two in ("/-", "-/") else 1
        elif two == "/-":
            depth, i = 1, i + 2
        elif two == "--":
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text[i] == '"':
            end = text.find('"', i + 1)
            while end > 0 and text[end - 1] == "\\":
                end = text.find('"', end + 1)
            require(end != -1, "LEAN_UNTERMINATED_STRING", f"offset {i}")
            out.append('""')
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "LEAN_UNTERMINATED_COMMENT")
    return "".join(out)


def lean_exported_theorems(code: str, root: str = "LatticeIsotropy") -> list[str]:
    """Fully-qualified (relative to `root`) names of every non-private theorem/lemma in comment-free code."""
    stack: list[str] = []
    names = []
    for line in code.splitlines():
        ns = re.match(r"\s*namespace\s+([\w.']+)", line)
        sec = re.match(r"\s*section\b", line)
        end = re.match(r"\s*end\b", line)
        stack.extend(ns.group(1).split(".") if ns else [])
        stack.extend(["<section>"] if sec else [])
        require(not end or stack, "LEAN_UNBALANCED_END", line.strip())
        del stack[len(stack) - (1 if end else 0):]
        thm = re.match(r"\s*(?:@\[[^\]]*\]\s*)*(private\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([\w.'!?]+)", line)
        full = ".".join([s for s in stack if s != "<section>"] + [thm.group(2)]) if thm and not thm.group(1) else ""
        require(not full or full.startswith(root + "."), "LEAN_THEOREM_OUTSIDE_ROOT", full)
        names.extend([full[len(root) + 1:]] if full else [])
    return names


def default_run_cmd(cmd: list[str], cwd: Path) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=1800, check=False)
    return proc.returncode, proc.stdout + proc.stderr


def parse_axiom_output(output: str, root: str = "LatticeIsotropy") -> dict[str, frozenset]:
    found: dict[str, frozenset] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        found[m.group(1)] = frozenset(a.strip() for a in m.group(2).split(",") if a.strip())
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        found[m.group(1)] = frozenset()
    require(all(k.startswith(root + ".") for k in found), "LEAN_AXIOM_OUTPUT_ROOT")
    return {k[len(root) + 1:]: v for k, v in found.items()}


def audit_lean_project(track_dir: Path, live_lean: bool = True, run_cmd=None, root: str = "LatticeIsotropy") -> dict:
    """Audit the Lean project: toolchain, zero dependencies, SPDX headers, forbidden tokens (comment-aware),
    exact 1-to-1 match of exported theorems with `#print axioms` lines, and (live) the axiom output."""
    track = Path(track_dir)
    require(track.joinpath("lean-toolchain").read_text(encoding="utf-8").strip() == LEAN_TOOLCHAIN, "LEAN_TOOLCHAIN")
    manifest = json.loads(track.joinpath("lake-manifest.json").read_text(encoding="utf-8"))
    require(manifest.get("packages") == [], "LEAN_MANIFEST_PACKAGES")
    lakefile = track.joinpath("lakefile.toml").read_text(encoding="utf-8")
    require(re.search(r"^\s*\[\[require\]\]|^\s*require\b", lakefile, re.M) is None, "LEAN_LAKEFILE_REQUIRE")
    require(re.search(rf'^name\s*=\s*"{root}"', lakefile, re.M) is not None, "LEAN_LAKEFILE_NAME")
    module_files = sorted(track.joinpath(root).glob("*.lean"))
    require(sorted(p.stem for p in module_files) == sorted(LEAN_MODULES), "LEAN_MODULE_SET",
            f"{[p.stem for p in module_files]}")
    files = [track.joinpath(f"{root}.lean"), track.joinpath("VerifyAxioms.lean")] + module_files
    exported: list[str] = []
    codes = {}
    for path in files:
        text = path.read_text(encoding="utf-8")
        require(text.startswith("-- SPDX-License-Identifier: MIT"), "LEAN_SPDX_MISSING", path.name)
        codes[path] = strip_lean_comments(text)
        hits = [tok for tok in LEAN_FORBIDDEN if re.search(rf"(?<!\w){re.escape(tok)}(?![\w])", codes[path])]
        require(not hits, "LEAN_FORBIDDEN_TOKEN", f"{path.name}: {hits}")
    for path in module_files:
        exported.extend(lean_exported_theorems(codes[path], root))
    printed = re.findall(r"#print\s+axioms\s+([\w.'!?]+)", codes[track.joinpath("VerifyAxioms.lean")])
    require(len(set(exported)) == len(exported), "LEAN_DUPLICATE_THEOREM")
    require(len(set(printed)) == len(printed), "AXIOMS_DUPLICATE_PRINT")
    missing, extra = sorted(set(exported) - set(printed)), sorted(set(printed) - set(exported))
    require(not missing and not extra, "AXIOMS_SET_MISMATCH", f"missing={missing} extra={extra}")
    summary = {"theorems": len(exported), "live": bool(live_lean), "breakdown": {}}
    runner = run_cmd or default_run_cmd
    rc, output = runner(["lake", "env", "lean", "VerifyAxioms.lean"], track) if live_lean else (0, "")
    require(rc == 0, "LEAN_VERIFY_RC", f"rc={rc}")
    require(not re.search(r"\b(error|warning|sorry)\b", output, re.I), "LEAN_VERIFY_DIAGNOSTIC")
    axioms = parse_axiom_output(output, root) if live_lean else {}
    require(not live_lean or set(axioms) == set(printed), "LEAN_AXIOM_OUTPUT_MISMATCH",
            f"{sorted(set(printed) ^ set(axioms))[:5]}")
    require(all(v in LEAN_PERMITTED_AXIOM_SETS for v in axioms.values()), "LEAN_AXIOM_FORBIDDEN",
            f"{sorted({a for v in axioms.values() for a in v})}")
    for v in axioms.values():
        key = "[" + ", ".join(sorted(v, key=["propext", "Quot.sound"].index)) + "]"
        summary["breakdown"][key] = summary["breakdown"].get(key, 0) + 1
    return summary


# ---------------------------------------------------------------------------
# Negative controls: inputs the production validators MUST reject
# ---------------------------------------------------------------------------

def run_negative_controls(ctx: dict) -> list[str]:
    rays_s2, roots_s2 = ctx["rays_s2"], ctx["roots_s2"]
    rows = ctx["rows"]
    script = ctx["script"]
    # 1. D_8 root shell: alpha = 28, beta = 4, Zener A = 1/3 != 1.
    expect_rejection(lambda: verify_four_design_zener(build_dn_shell(8), 8), "ZENER_ANISOTROPIC")
    # 2. D_3 (FCC) root shell: alpha = 8, beta = 4, Zener A = 2 != 1.
    expect_rejection(lambda: verify_four_design_zener(build_dn_shell(3), 3), "ZENER_ANISOTROPIC")
    # 3. V120 packing polynomial y^2 - y - 1 (y = phi = 2*cos(pi/5)) is monic: no obstruction.
    expect_rejection(lambda: verify_non_monic_quad_obstruction(1, -1, -1), "QUAD_MONIC_NO_OBSTRUCTION")
    # 4. Exterior point: reflection of ray3 across the simple root n3 leaves the chamber.
    n3, r3 = roots_s2[3], rays_s2[3]
    x_ext = sub_vec(r3, scale_vec(2 * dot_vec(n3, r3) * dot_vec(n3, n3).inv(), n3))
    expect_rejection(lambda: verify_v720_cone_bound(x_ext, roots_s2, rays_s2, V720_COS_SQ_NUM),
                     "CONE_POINT_OUTSIDE_CHAMBER")
    # 5. Over-tight threshold cos^2 + 1/604 fails at the tight witness W1 (certificate M^(0)).
    expect_rejection(lambda: verify_v720_certificates(rays_s2, V720_COS_SQ_NUM + 1), "CERT_M0_NEGATIVE")
    # 6. Single-bit corruption of a Golay generator row.
    bad_rows = list(rows)
    bad_rows[1] ^= 1 << 15
    expect_rejection(lambda: verify_golay_g24(bad_rows), "GOLAY_NOT_SELF_ORTHOGONAL")
    # 7. Leech shell built from a non-Golay "code" (all-zero words): fails the predicted shape count.
    expect_rejection(lambda: verify_leech_196560([0] * 4096, [], rows), "LEECH_PREDICTED_TOTAL")
    # 8. A non-unit image mod 151 (151*y = 151) gives no obstruction.
    expect_rejection(lambda: verify_v720_mod151(QPhiS2(151), 3), "MOD151_NOT_UNIT")
    # 9. A wrong angle enclosure (shifted by 1e-10 degrees) is refused.
    expect_rejection(lambda: verify_angle_enclosure(V720_COS_SQ_NUM * QPhiS2(Fraction(1, 604)),
                                                    Fraction(138922784357, 10 ** 10),
                                                    Fraction(138922784358, 10 ** 10)),
                     "ANGLE_ENCLOSURE_LOWER")
    # 10. This script with a float literal appended fails the exact self-audit.
    expect_rejection(lambda: audit_source_text(Path(script).read_text(encoding="utf-8") + "\nX = 0.5\n"),
                     "SELF_FLOAT_LITERAL")
    return ["D8 anisotropic", "D3 anisotropic", "monic packing polynomial", "exterior chamber point",
            "over-tight V720 threshold", "corrupted Golay row", "non-Golay Leech shell", "non-unit mod 151",
            "shifted angle enclosure", "float literal in verifier"]


def audit_source_text(text: str) -> int:
    """Run `audit_self_exact_q` on in-memory source text (via a private temporary file)."""
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).joinpath("candidate.py")
        path.write_text(text, encoding="utf-8")
        return audit_self_exact_q(path)


def main(argv: list[str]) -> int:
    script = Path(__file__).resolve()
    track = script.parent
    live = "--static-lean" not in argv
    n_nodes = audit_self_exact_q(script)
    lean = audit_lean_project(track, live_lean=live)
    a = verify_part_a()
    b = verify_part_b(a["v120"])
    c = verify_part_c(a["v120"], a["v600"])
    controls = run_negative_controls({**c, "rows": b["rows"], "script": script})
    leech = b["leech"]
    print("LatticeIsotropy exact verifier: ALL CHECKS PASSED")
    print(f"  Self-audit: {n_nodes} AST nodes; no floats, no '/', no assert, no float modules")
    print(f"  Lean audit ({'live' if live else 'static'}): {lean['theorems']} exported theorems matched 1-to-1 "
          f"with VerifyAxioms.lean; axiom breakdown {lean['breakdown']}")
    print("  Part A: V120 (120, kissing 12), 600 tetrahedral cells, 600 dual vertices = 8-orbit V600,")
    print("          120 dodecahedral cells, cos^2(theta_cov) = (2+3phi)/8, pi/6 duality, 4y^2+2y-11 obstruction")
    print(f"  Part B: D_n n=3..10, 2*V120 {b['v120']}, 2*E_8 {b['e8']}, Golay G24, Leech {leech['count']} vectors,")
    print(f"          alpha={leech['alpha']} beta={leech['beta']} ({leech['classes']} abs classes, "
          f"{leech['odd_monomials']} odd monomials vanish)")
    print(f"  Part C: H_4 system, V120/V600 reflection closure, certificates M0/M3 tight at W1,")
    print(f"          quartic 151t^4+582t^3+89t^2-1822t-1759, mod-151 residues q=1..{len(c['residues'])},")
    print("          theta_cov(V720) in (13.8922784356, 13.8922784357) degrees")
    print(f"  Negative controls: {len(controls)}/{len(controls)} rejected: {', '.join(controls)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
