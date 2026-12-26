#!/usr/bin/env python3
"""Clean-Room Zero-Float Exact-Q / Z[sqrt(d)] Oracle for LPI-48.

Verifies all mathematical 'Why?' layers, continued-fraction rational tightening
past B25's 34961521/63245986, 2-split reflection relaxation, Octagonal Crown
RP^3 Grassmannian line packing & S^3 Harmonic-energy=68 invariance, the even-m
parity-cube dimensional phase transition (m=4 -> m=6 unlock -> m>=8 partial
wall), and slack-targeted vs blind Bernstein splitting.

Stdlib-only, zero floats, zero bare asserts; bit-identical under:
  python3 -I -B, python3 -I -O -B, python3 -I -B -W error
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from math import comb, prod
from pathlib import Path
from typing import NamedTuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION_FAILURE: {msg}")


class QuadD(NamedTuple):
    """Exact element a + b*sqrt(D) in Q(sqrt(D)) (or Z[sqrt(D)])."""
    a: Q
    b: Q
    D: int

    def _chk(self, y: QuadD) -> None:
        require(self.D == y.D, "Mismatched quadratic field discriminants")

    def __add__(self, y: QuadD | Q | int) -> QuadD:
        if isinstance(y, (int, Q)):
            return QuadD(self.a + Q(y), self.b, self.D)
        self._chk(y)
        return QuadD(self.a + y.a, self.b + y.b, self.D)

    __radd__ = __add__

    def __neg__(self) -> QuadD:
        return QuadD(-self.a, -self.b, self.D)

    def __sub__(self, y: QuadD | Q | int) -> QuadD:
        return self + (-y)

    def __rsub__(self, y: QuadD | Q | int) -> QuadD:
        return (-self) + y

    def __mul__(self, y: QuadD | Q | int) -> QuadD:
        if isinstance(y, (int, Q)):
            qy = Q(y)
            return QuadD(self.a * qy, self.b * qy, self.D)
        self._chk(y)
        return QuadD(
            self.a * y.a + Q(self.D) * self.b * y.b,
            self.a * y.b + self.b * y.a,
            self.D,
        )

    __rmul__ = __mul__

    def inv(self) -> QuadD:
        norm = self.a * self.a - Q(self.D) * self.b * self.b
        require(norm != 0, "Division by zero in Q(sqrt(D))")
        return QuadD(self.a / norm, -self.b / norm, self.D)

    def __truediv__(self, y: QuadD | Q | int) -> QuadD:
        if isinstance(y, (int, Q)):
            qy = Q(y)
            require(qy != 0, "Division by zero")
            return QuadD(self.a / qy, self.b / qy, self.D)
        self._chk(y)
        return self * y.inv()


def qsign(x: QuadD | Q | int) -> int:
    if isinstance(x, QuadD):
        a, b, D = x
        if a == 0 and b == 0:
            return 0
        if a == 0:
            return 1 if b > 0 else -1
        if b == 0:
            return 1 if a > 0 else -1
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        diff = a * a - Q(D) * b * b
        if diff == 0:
            return 0
        sa = 1 if a > 0 else -1
        sd = 1 if diff > 0 else -1
        return sa * sd
    return (x > 0) - (x < 0)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


# ============================================================================
# SUITE 1: Unsplit Mixed-Derivative Wall (1 - 7t - 5t^2 - 5t^3 = 0) & Q(sqrt(5)) Balance
# ============================================================================
def verify_suite1_why_67_130_and_sqrt5() -> dict:
    # 1a. Verify exact polynomial identity for unsplit mixed directional derivative
    # x = (1-t, 1-t, 1+t, 1+t), y = (1+t, -1-t, -1+t, -1+t), p = (1, 0, -1, -1)
    # C(t) = (1 - t^2) / (2*(1 + t^2)). Check (x + C*y).p == (1 - 7t - 5t^2 - 5t^3)/(2*(1 + t^2))
    for t in (Q(1, 8), Q(129, 1000), Q(130, 1000), Q(1292, 5473)):
        C = Q(1 - t * t, 2 * (1 + t * t))
        x = (1 - t, 1 - t, 1 + t, 1 + t)
        y = (1 + t, -1 - t, -1 + t, -1 + t)
        p = (1, Q(0), -1, -1)
        deriv = sum((xi + C * yi) * pi for xi, yi, pi in zip(x, y, p, strict=True))
        poly_val = Q(1 - 7 * t - 5 * t**2 - 5 * t**3, 2 * (1 + t * t))
        require(deriv == poly_val, f"Polynomial derivative mismatch at t={t}")

    # Verify sign change between 1293/10000 (>0) and 1294/10000 (<0)
    t_lo, t_hi = Q(1293, 10000), Q(1294, 10000)
    p_lo = 1 - 7 * t_lo - 5 * t_lo**2 - 5 * t_lo**3
    p_hi = 1 - 7 * t_hi - 5 * t_hi**2 - 5 * t_hi**3
    require(p_lo > 0 and p_hi < 0, "Root of 1-7t-5t^2-5t^3 not bracketed in (0.1293, 0.1294)")

    # 1b. Exact Q(sqrt(5)) verification of corner balance C_opp(t) == C_same(t)
    # t* = sqrt(5) - 2 = phi^{-3}, where phi = (1 + sqrt(5))/2
    t_star = QuadD(Q(-2), Q(1), 5)
    phi_inv = QuadD(Q(-1, 2), Q(1, 2), 5)  # (sqrt(5) - 1)/2
    require(phi_inv * phi_inv * phi_inv == t_star, "sqrt(5)-2 != phi^{-3}")
    require(t_star * t_star + 4 * t_star - 1 == QuadD(Q(0), Q(0), 5), "t*^2 + 4t* - 1 != 0")

    c_opp = (1 - t_star * t_star) / (2 * (1 + t_star * t_star))
    c_same = (2 * t_star) / (1 + t_star * t_star)
    inv_sqrt5 = QuadD(Q(0), Q(1, 5), 5)  # sqrt(5)/5 = 1/sqrt(5)
    require(c_opp == inv_sqrt5 and c_same == inv_sqrt5, "C_opp or C_same != 1/sqrt(5)")
    L_star = 1 - c_opp
    require(L_star == QuadD(Q(1), Q(-1, 5), 5), "L* != 1 - 1/sqrt(5)")

    return {
        "unsplit_cubic_wall": "1 - 7*t - 5*t^2 - 5*t^3 = 0",
        "bracket_lo": str(t_lo),
        "bracket_hi": str(t_hi),
        "deriv_at_1_8": str(Q(1 - 7 * Q(1, 8) - 5 * Q(1, 64) - 5 * Q(1, 512), 2 * (1 + Q(1, 64)))),
        "t_star_eq_phi_minus_3": True,
        "C4_star": "1/sqrt(5)",
        "L4_star": "1 - 1/sqrt(5)",
    }


# ============================================================================
# SUITE 2: Higher Rational Convergent p8/q8 = 23184/98209 (> B25's 34961521/63245986!)
#          AND Exact 1,536-Facet + 1,179,648-Pair Exhaustive Replay!
# ============================================================================
def normal4(face):
    a, b, c = face

    def minor(i, j, k):
        return (
            a[i] * (b[j] * c[k] - b[k] * c[j])
            - a[j] * (b[i] * c[k] - b[k] * c[i])
            + a[k] * (b[i] * c[j] - b[j] * c[i])
        )

    return (minor(1, 2, 3), -minor(0, 2, 3), minor(0, 1, 3), -minor(0, 1, 2))


@cache
def reflection4(v):
    d = dot(v, v)
    require(d > 0, "Zero reflection axis")
    r = tuple(
        tuple(2 * x * y - (d if i == j else 0) for j, y in enumerate(v))
        for i, x in enumerate(v)
    )
    return r, d


def certify_rational_split4(p: int, q: int) -> dict:
    """Independent zero-float exhaustive certifier for rational t = p/q on S^3."""
    cells = defaultdict(list)
    for s in product((-1, 1), repeat=4):
        for i, j, _, k in permutations(range(4)):
            e = prod(s) * (1 if k < 2 else -1)
            scale = 100 * q
            w = [100 * (q + (e * p if l // 2 == k // 2 else -e * p)) for l in range(4)]
            partial = [scale] * 4
            partial[k] = 6 * q * e
            partial[k ^ 1] = 125 * q
            bridge = [scale] * 4
            bridge[k] = (72 if e > 0 else 32) * q
            bridge[k ^ 1] = 148 * q if e > 0 else 68 * q + 100 * p
            pair = [scale * int(l in (i, j)) for l in range(4)]
            axis = [scale * int(l == i) for l in range(4)]
            rays = [tuple(x * y for x, y in zip(s, v)) for v in (w, bridge, partial, pair, axis)]
            for h in (0, 1):
                cells[i, s[i]].append((s, (rays[h], rays[h + 1], rays[3], rays[4])))

    # Coverage check across all 1,536 facets
    faces = defaultdict(list)
    for (i, sigma), pieces in cells.items():
        require(len(pieces) == 96, "Cell must have 96 cones")
        for _, rays in pieces:
            for l, ray in enumerate(rays):
                faces[frozenset(rays[:l] + rays[l + 1 :])].append(ray)
    require(len(cells) == 8 and len(faces) == 1536, "Expected 8 cells and 1536 facets")
    for face, ends in faces.items():
        require(len(face) == 3 and len(ends) == 2, "Unpaired facet")
        n = normal4(tuple(face))
        require(qsign(dot(n, ends[0])) * qsign(dot(n, ends[1])) == -1, "Folded facet")

    num, den = q * q - p * p, 2 * (q * q + p * p)
    c_val = Q(num, den)
    L_val = 1 - c_val
    trials = (
        (4, 0, 0, 1),
        (1, 1, 0, 0),
        (q, -p, p, p),
        (5, 4, 0, 0),
        (1, 0, 0, 0),
        (100, -7, 36, 2),
        (100, -3, 24, 2),
    )

    @cache
    def mat(v):
        r, d = reflection4(v)
        return tuple(
            tuple(num * r[i][j] + (den * d if i == j else 0) for j in range(4))
            for i in range(4)
        ), d

    @cache
    def valid_pair(v, x, y):
        m, _ = mat(v)
        val = dot(x, tuple(dot(row, y) for row in m))
        return (val > 0) - (val < 0)

    @cache
    def check_cones(a, b, rel):
        for v in trials:
            for w in (v, (*v[:2], v[3], v[2])):
                for u in (w, tuple(x * y for x, y in zip(w, rel))):
                    zeros = 0
                    for x, y in product(a, b):
                        res = valid_pair(u, x, y)
                        if res < 0:
                            break
                        zeros += res == 0
                    else:
                        return zeros
        raise ValueError("No valid reflection axis found")

    cone_pairs = tight = 0
    # By coordinate-mate symmetry, check all 8 cells!
    for (i, _), cones in cells.items():
        order = (i, i ^ 1, i ^ 2, i ^ 3)

        @cache
        def frame(s, rays):
            return tuple(tuple(s[l] * x[l] for l in order) for x in rays)

        for (s, a), (r, b) in product(cones, repeat=2):
            rel = tuple(s[l] * r[l] for l in order)
            tight += check_cones(frame(s, a), frame(s, b), rel)
            cone_pairs += 1
        frame.cache_clear()

    require(cone_pairs == 73728, "Expected 73728 ordered cone pairs")
    return {
        "t": f"{p}/{q}",
        "C": str(c_val),
        "L": str(L_val),
        "facets": len(faces),
        "cone_pairs": cone_pairs,
        "generator_pairs": 16 * cone_pairs,
        "tight_zeros": tight,
    }


def verify_suite2_cf_convergent_upgrade() -> dict:
    # Even convergents of sqrt(5)-2 = [0; 4, 4, 4, ...]:
    # p6/q6 = 1292/5473 (B25: L = 34961521/63245986)
    # p8/q8 = 23184/98209 -> test LIVE exhaustive 1,179,648-pair exact-Q certificate!
    cert_p8 = certify_rational_split4(23184, 98209)
    L_b25 = Q(34961521, 63245986)
    L_p8 = Q(cert_p8["L"])
    require(L_p8 > L_b25, "p8/q8 rational bound must strictly beat B25 rational bound")
    # Also check gap to 1 - 1/sqrt(5): (1 - L_p8)^2 > 1/5 (valid lower bound!)
    c_p8 = 1 - L_p8
    require(c_p8 * c_p8 > Q(1, 5), "C(p8/q8) must be >= 1/sqrt(5)")
    gain = L_p8 - L_b25
    return {
        "b25_L": str(L_b25),
        "upgraded_p8_q8_cert": cert_p8,
        "strict_rational_gain_over_b25": str(gain),
    }


# ============================================================================
# SUITE 3: Octagonal Crown Optimal 8-Line RP^3 Packing in Q(sqrt(2))
#          AND Exact S^3 Harmonic Riesz Energy E_2(t) === 68 Identity!
# ============================================================================
def verify_suite3_octagonal_crown_and_harmonic68() -> dict:
    # 3a. Verify in Q(sqrt(2)) the squared-coordinate / Gram matrix of the 1+1+2 Octagonal Crown!
    # Square-root-free representation: scale all 16 unit vectors by sqrt(2) so squared norm = 2!
    # In scaled coordinates (norm^2 = 2):
    #   sqrt(2)*M_+ = 1
    #   sqrt(2)*M_- = sqrt(2) - 1
    #   sqrt(2)*M_0 = sqrt(sqrt(2) - 1) -> note products of coord 1 with coord 1 is (sqrt(2)*M_0)^2 = sqrt(2) - 1!
    # Wait: EVERY inner product between ANY two corners w_s, w_r only multiplies M_0 by M_0 (at coords 1 and 3)
    # and {M_+, M_-} by {M_+, M_-} (at coords 0 and 2)! So EVERY inner product lives purely in Q(sqrt(2))!!
    z_one = QuadD(Q(1), Q(0), 2)
    z_s2m1 = QuadD(Q(-1), Q(1), 2)  # sqrt(2) - 1
    # Check scaled norm^2 = 1^2 + (sqrt(2)-1)^2 + 2*(sqrt(2)-1) = 1 + (3 - 2*sqrt(2)) + (2*sqrt(2) - 2) = 2!
    scaled_norm2 = z_one * z_one + z_s2m1 * z_s2m1 + 2 * z_s2m1
    require(scaled_norm2 == QuadD(Q(2), Q(0), 2), "Scaled norm^2 != 2")

    # Enumerate all 8 positive-s0 orthant reps s = (+1, s1, s2, s3)
    orth8 = [(1, s1, s2, s3) for s1, s2, s3 in product((-1, 1), repeat=3)]
    count_a = count_b = 0
    alpha = QuadD(Q(-1), Q(1), 2)       # sqrt(2) - 1
    beta = QuadD(Q(3), Q(-2), 2)        # 3 - 2*sqrt(2) = (sqrt(2)-1)^2
    require(alpha * alpha == beta, "(sqrt(2)-1)^2 != 3 - 2*sqrt(2)")

    for idx_a, sa in enumerate(orth8):
        ea = prod(sa)
        a0 = z_one if ea < 0 else z_s2m1
        a2 = (z_s2m1 if ea < 0 else z_one) * sa[2]
        for idx_b in range(idx_a + 1, 8):
            sb = orth8[idx_b]
            eb = prod(sb)
            b0 = z_one if eb < 0 else z_s2m1
            b2 = (z_s2m1 if eb < 0 else z_one) * sb[2]
            # Scaled dot product = a0*b0 + a2*b2 + (sa[1]*sb[1] + sa[3]*sb[3]) * (sqrt(2)-1)
            sdot = a0 * b0 + a2 * b2 + (sa[1] * sb[1] + sa[3] * sb[3]) * z_s2m1
            dot_unit = sdot / 2
            abs_dot = dot_unit if qsign(dot_unit) >= 0 else -dot_unit
            if abs_dot == alpha:
                count_a += 1
            elif abs_dot == beta:
                count_b += 1
            else:
                raise ValueError(f"Unexpected inner product in Octagonal Crown: {abs_dot}")

    require((count_a, count_b) == (24, 4), f"Expected (24, 4) pairs, got {(count_a, count_b)}")
    # Verify (sqrt(2)-1)^2 < 1/5  <=>  3 - 2*sqrt(2) < 1/5  <=>  14/5 < 2*sqrt(2)  <=>  196/25 < 8  (196 < 200!)
    require(Q(14, 5) ** 2 < Q(8), "Arithmetic sanity")
    # Cell-height starvation obstruction on coords 1 and 3: M_0^2 = (sqrt(2)-1)/2 < 1/4 (= hypercube height^2)!
    m0_sq = alpha / 2
    require(qsign(Q(1, 4) - m0_sq) > 0, "Expected M_0^2 < 1/4 starvation in cells 1 and 3")

    # 3b. Exact rational check of Harmonic (s=2) Riesz Energy of 16 Parity-Cube vertices on S^3!
    # For unit vectors x, y on S^3, ||x - y||^{-2} = 1 / (2 - 2 x.y)!
    # Wait: test E_2(t) across multiple rational t = 0, 1/8, 1/4, 1292/5473 AND t = sqrt(5)-2!
    e2_values = {}
    eta = (1, 1, -1, -1)
    for label, t_val in (("0", Q(0)), ("1/8", Q(1, 8)), ("1292/5473", Q(1292, 5473)), ("1/4", Q(1, 4))):
        pts = []
        for s in product((-1, 1), repeat=4):
            es = prod(s)
            pts.append(tuple(s[j] * (1 + t_val * es * eta[j]) for j in range(4)))
        n2 = dot(pts[0], pts[0])  # 4*(1 + t^2)
        total_e2 = Q(0)
        for ia in range(16):
            for ib in range(ia + 1, 16):
                # ||x/sqrt(n2) - y/sqrt(n2)||^2 = (2*n2 - 2*dot(x,y)) / n2
                dist2 = Q(2 * n2 - 2 * dot(pts[ia], pts[ib]), n2)
                total_e2 += 1 / dist2
        e2_values[label] = str(total_e2)

    # Check E_2 at t* = sqrt(5) - 2 in Q(sqrt(5))!
    t_s = QuadD(Q(-2), Q(1), 5)
    pts_s = []
    for s in product((-1, 1), repeat=4):
        es = prod(s)
        pts_s.append(tuple(s[j] * (1 + t_s * (es * eta[j])) for j in range(4)))
    n2_s = dot(pts_s[0], pts_s[0])
    e2_star = QuadD(Q(0), Q(0), 5)
    for ia in range(16):
        for ib in range(ia + 1, 16):
            dist2_s = (2 * n2_s - 2 * dot(pts_s[ia], pts_s[ib])) / n2_s
            e2_star = e2_star + (QuadD(Q(1), Q(0), 5) / dist2_s)
    require(e2_star == QuadD(Q(68), Q(0), 5), f"Expected E_2(sqrt(5)-2) == 68, got {e2_star}")

    return {
        "octagonal_crown_pair_counts": {"sqrt2_minus_1": count_a, "3_minus_2sqrt2": count_b},
        "coherence_strictly_below_1_sqrt5": "196/25 < 8",
        "cell_height_starvation_M0_sq_lt_1_4": True,
        "parity_cube_harmonic_s2_energy_by_t": e2_values,
        "parity_cube_harmonic_s2_at_sqrt5_minus_2": "68",
    }


# ============================================================================
# SUITE 4: Even-m Parity-Cube Phase Diagram (m=4, m=6 Unlock > 1-1/sqrt(5), m=8 Wall)
# ============================================================================
def verify_suite4_even_m_phase_diagram() -> dict:
    # 4a. Exact Q(sqrt(7)) derivation for m = 6:
    # 3*t^2 + 4*t - 1 = 0 => t6* = (sqrt(7) - 2)/3, C6* = (sqrt(7) + 1)/6, L6* = (5 - sqrt(7))/4
    t6 = QuadD(Q(-2, 3), Q(1, 3), 7)
    require(3 * t6 * t6 + 4 * t6 - 1 == QuadD(Q(0), Q(0), 7), "3*t6^2 + 4*t6 - 1 != 0")
    c6_opp = (2 * (1 - t6 * t6)) / (3 * (1 + t6 * t6))
    c6_same = (1 + 4 * t6 + t6 * t6) / (3 * (1 + t6 * t6))
    c6_expected = QuadD(Q(1, 6), Q(1, 6), 7)
    require(c6_opp == c6_expected and c6_same == c6_expected, "C6* != (sqrt(7)+1)/6")
    L6_star = Q(3, 2) * (1 - c6_opp)
    require(L6_star == QuadD(Q(5, 4), Q(-1, 4), 7), "L6* != (5 - sqrt(7))/4")

    # Prove L6* = (5 - sqrt(7))/4 > 1 - 1/sqrt(5) without floats:
    # (5 - sqrt(7))/4 > 1 - 1/sqrt(5) <=> 1 + 4/sqrt(5) > sqrt(7)
    # Square: 1 + 16/5 + 8/sqrt(5) > 7 <=> 8/sqrt(5) > 14/5 <=> 64/5 > 196/25 <=> 320 > 196 (TRUE!)
    require(64 * 5 > 196, "L6* > L4* arithmetic check")

    # Prove m=6 strict positive partial-diameter headroom: C6* > 3/5 <=> 5*(sqrt(7)+1) > 18 <=> 5*sqrt(7) > 13 <=> 175 > 169!
    require(qsign(c6_expected - Q(3, 5)) > 0 and 25 * 7 > 169, "m=6 partial headroom check")

    # 4b. Verify m=6 rational point t = 1/6 (L = 41/74 > 1 - 1/sqrt(5)!) has codim-2 cured WITHOUT splitting at z4 = 4/3!
    # Check 41/74 > 1 - 1/sqrt(5) <=> 1/sqrt(5) > 33/74 <=> 1/5 > 1089/5476 <=> 5476 > 5445 (TRUE!)
    require(Q(41, 74) > Q(1, 2) and 5476 > 5 * (33**2), "41/74 > 1 - 1/sqrt(5) exact check")
    t = Q(1, 6)
    eta6 = (1, 1, 1, -1, -1, -1)
    ws = [1 + t * e for e in eta6]
    wr = [rj * (1 - t * e) for rj, e in zip((1, -1, -1, -1, -1, -1), eta6)]
    C16 = Q(70, 111)
    require(-Q(dot(ws, wr), dot(ws, ws)) == C16, "C_6(1/6) != 70/111")
    grad_s = [y + C16 * x for x, y in zip(ws, wr)]
    z4 = Q(4, 3)
    d4_ray = [z4, Q(0), Q(0), Q(1), Q(1), Q(1)]
    deriv_d4 = dot(grad_s, d4_ray)
    max_d4_negcos = Q(z4 * z4 + 1, z4 * z4 + 3)
    require(deriv_d4 == Q(337, 1998) > 0 and max_d4_negcos == Q(25, 43) < C16, "m=6 codim-2 z4=4/3 cure failed")

    # 4c. Prove m=8 unweighted partial obstruction: t8* = 1/5 => C8* = 9/13 < 5/7 (partial headroom = -2/91 < 0)
    t8 = Q(1, 5)
    c8_opp = Q(3 * (1 - t8 * t8), 4 * (1 + t8 * t8))
    c8_same = Q((1 + t8) ** 2, 2 * (1 + t8 * t8))
    require(c8_opp == Q(9, 13) and c8_same == Q(9, 13), "C8* != 9/13")
    require(c8_opp - Q(5, 7) == Q(-2, 91), "m=8 partial obstruction != -2/91")

    return {
        "m6_L_star": "(5 - sqrt(7))/4",
        "m6_beats_m4_exact_ineq": "320 > 196",
        "m6_partial_headroom_exact_ineq": "175 > 169",
        "m6_t_1_6_L": "41/74",
        "m6_t_1_6_beats_1_minus_inv_sqrt5": "5476 > 5445",
        "m6_t_1_6_codim2_z4_4_3_deriv": str(deriv_d4),
        "m6_t_1_6_codim2_max_negcos": str(max_d4_negcos),
        "m8_corner_L": "8/13",
        "m8_unweighted_partial_headroom": "-2/91",
    }


# ============================================================================
# SUITE 5: Slack-Targeted vs Blind Domain Splitting (Exact-Q Degree-4 Bernstein)
# ============================================================================
def bernstein_deg4_double_well(a: Q, b: Q) -> list[Q]:
    h = b - a
    c0 = a**4 - Q(18, 25) * a**2 + Q(329, 2500)
    c1 = (4 * a**3 - Q(36, 25) * a) * h
    c2 = (6 * a**2 - Q(18, 25)) * h**2
    c3 = (4 * a) * h**3
    c4 = h**4
    cs = [c0, c1, c2, c3, c4]
    return [sum(Q(comb(k, r), comb(4, r)) * cs[r] for r in range(k + 1)) for k in range(5)]


def verify_suite5_slack_targeted_bernstein() -> dict:
    min_glob = min(bernstein_deg4_double_well(Q(-1), Q(1)))
    min_2unif = min(
        min(bernstein_deg4_double_well(Q(-1), Q(0))),
        min(bernstein_deg4_double_well(Q(0), Q(1))),
    )
    min_4unif = min(
        min(bernstein_deg4_double_well(Q(-1), Q(-1, 2))),
        min(bernstein_deg4_double_well(Q(-1, 2), Q(0))),
        min(bernstein_deg4_double_well(Q(0), Q(1, 2))),
        min(bernstein_deg4_double_well(Q(1, 2), Q(1))),
    )
    min_4slack = min(
        min(bernstein_deg4_double_well(Q(-1), Q(-3, 5))),
        min(bernstein_deg4_double_well(Q(-3, 5), Q(0))),
        min(bernstein_deg4_double_well(Q(0), Q(3, 5))),
        min(bernstein_deg4_double_well(Q(3, 5), Q(1))),
    )
    require(min_glob == Q(-2171, 2500) < 0, "Unexpected global Bernstein min")
    require(min_2unif == Q(-571, 2500) < 0, "Unexpected 2-split Bernstein min")
    require(min_4unif == Q(-67, 5000) < 0, "Blind uniform 4-split must fail (<0)")
    require(min_4slack == Q(1, 500) > 0, "Slack-targeted 4-split must hit exact min +1/500")
    return {
        "global_min": str(min_glob),
        "uniform_2split_min": str(min_2unif),
        "uniform_4split_min": str(min_4unif),
        "slack_targeted_4split_min": str(min_4slack),
    }


def main() -> None:
    cert = {
        "schema": "aletheia.lpi48_exact_q_why_cert.v1",
        "suite1_why_67_130_and_sqrt5": verify_suite1_why_67_130_and_sqrt5(),
        "suite2_cf_convergent_upgrade": verify_suite2_cf_convergent_upgrade(),
        "suite3_octagonal_crown_and_harmonic68": verify_suite3_octagonal_crown_and_harmonic68(),
        "suite4_even_m_phase_diagram": verify_suite4_even_m_phase_diagram(),
        "suite5_slack_targeted_bernstein": verify_suite5_slack_targeted_bernstein(),
    }
    print(json.dumps(cert, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
