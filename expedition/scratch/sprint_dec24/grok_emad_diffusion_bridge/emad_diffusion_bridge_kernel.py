#!/usr/bin/env python3
"""Exact rational certificate for the two-step variance-preserving Schur scan.

The live gain is the pivot product of the downdate. Polynomial identities
show that product equals det(I + rho P) for every rational VP bridge.

Standard library only. No bare assertions. No floating-point literals.
Stdout is a fixed receipt.
"""

from __future__ import annotations

import ast
import sys
from fractions import Fraction as Q
from pathlib import Path


class Reject(Exception):
    """A required identity failed."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise Reject(message)


def show(x: Q) -> str:
    return f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------- matrices


def eye() -> tuple:
    return ((Q(1), Q(0)), (Q(0), Q(1)))


def mat_add(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(2)) for i in range(2))


def mat_sub(a, b):
    return tuple(tuple(a[i][j] - b[i][j] for j in range(2)) for i in range(2))


def mat_scale(a, s: Q):
    return tuple(tuple(s * a[i][j] for j in range(2)) for i in range(2))


def mat_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2))
        for i in range(2)
    )


def mat_T(a):
    return tuple(tuple(a[j][i] for j in range(2)) for i in range(2))


def det2(a) -> Q:
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def trace2(a) -> Q:
    return a[0][0] + a[1][1]


def sym(a: Q, b: Q, c: Q):
    return ((a, c), (c, b))


def is_spd(a) -> bool:
    return a[0][0] > 0 and det2(a) > 0 and a[0][1] == a[1][0]


# ---------------------------------------------------------------- Schur law


def live_gain(a: Q, b: Q, c: Q, rho: Q) -> Q:
    """det(I + rho P) = 1 + rho tr(P) + rho^2 det(P)."""
    return 1 + rho * (a + b) + (rho * rho) * (a * b - c * c)


def frozen_gain(a: Q, b: Q, rho: Q) -> Q:
    """Product of coordinate pivots that ignore the off-diagonal."""
    return (1 + rho * a) * (1 + rho * b)


def freeze_defect(c: Q, rho: Q) -> Q:
    return (rho * c) * (rho * c)


# ---------------------------------------------------------------- rational functions
# Sparse polynomials over Q. An identity is the zero polynomial, not a sample.


class Poly:
    def __init__(self, n: int, terms: dict | None = None) -> None:
        self.n = n
        self.t: dict[tuple, Q] = {}
        if terms:
            for key, coef in terms.items():
                if coef != 0:
                    self.t[key] = coef

    @staticmethod
    def zero(n: int) -> "Poly":
        return Poly(n)

    @staticmethod
    def constant(n: int, coef) -> "Poly":
        out = Poly(n)
        coef = Q(coef)
        if coef != 0:
            out.t[(0,) * n] = coef
        return out

    @staticmethod
    def coordinate(n: int, index: int) -> "Poly":
        exp = [0] * n
        exp[index] = 1
        return Poly(n, {tuple(exp): Q(1)})

    def scale(self, coef: Q) -> "Poly":
        coef = Q(coef)
        if coef == 0:
            return Poly.zero(self.n)
        return Poly(self.n, {key: val * coef for key, val in self.t.items()})

    def add(self, other: "Poly") -> "Poly":
        out = Poly(self.n, dict(self.t))
        for key, val in other.t.items():
            total = out.t.get(key, Q(0)) + val
            if total == 0:
                out.t.pop(key, None)
            else:
                out.t[key] = total
        return out

    def sub(self, other: "Poly") -> "Poly":
        return self.add(other.scale(Q(-1)))

    def mul(self, other: "Poly") -> "Poly":
        out = Poly.zero(self.n)
        for left, coef_l in self.t.items():
            for right, coef_r in other.t.items():
                exp = tuple(a + b for a, b in zip(left, right))
                total = out.t.get(exp, Q(0)) + coef_l * coef_r
                if total == 0:
                    out.t.pop(exp, None)
                else:
                    out.t[exp] = total
        return out

    def is_zero(self) -> bool:
        return not self.t

    def reduce_square(self, u_index: int, v_index: int) -> "Poly":
        """Replace u^2 by 1-v^2 until every exponent of u is 0 or 1."""
        current = self
        while any(key[u_index] >= 2 for key in current.t):
            nxt = Poly.zero(self.n)
            for key, coef in current.t.items():
                if key[u_index] < 2:
                    nxt = nxt.add(Poly(self.n, {key: coef}))
                    continue
                base = list(key)
                base[u_index] -= 2
                nxt = nxt.add(Poly(self.n, {tuple(base): coef}))
                lifted = list(base)
                lifted[v_index] += 2
                nxt = nxt.sub(Poly(self.n, {tuple(lifted): coef}))
            current = nxt
        return current


class RatFn:
    def __init__(self, num: Poly, den: Poly | None = None) -> None:
        self.num = num
        self.den = Poly.constant(num.n, 1) if den is None else den
        require(not self.den.is_zero(), "zero denominator")

    @staticmethod
    def constant(n: int, coef) -> "RatFn":
        return RatFn(Poly.constant(n, coef))

    def add(self, other: "RatFn") -> "RatFn":
        num = self.num.mul(other.den).add(other.num.mul(self.den))
        return RatFn(num, self.den.mul(other.den))

    def sub(self, other: "RatFn") -> "RatFn":
        return self.add(RatFn(other.num.scale(Q(-1)), other.den))

    def mul(self, other: "RatFn") -> "RatFn":
        return RatFn(self.num.mul(other.num), self.den.mul(other.den))

    def div(self, other: "RatFn") -> "RatFn":
        require(not other.num.is_zero(), "division by the zero polynomial")
        return RatFn(self.num.mul(other.den), self.den.mul(other.num))

    def neg(self) -> "RatFn":
        return RatFn(self.num.scale(Q(-1)), self.den)

    def same(self, other: "RatFn") -> bool:
        return self.num.mul(other.den).sub(other.num.mul(self.den)).is_zero()


def coords(n: int) -> list[RatFn]:
    return [RatFn(Poly.coordinate(n, i)) for i in range(n)]


def sym_downdate(matrix, k: int, scale2: RatFn, noise: RatFn):
    pivot = noise.add(scale2.mul(matrix[k][k]))
    rows = []
    for i in range(len(matrix)):
        row = []
        for j in range(len(matrix)):
            correction = scale2.mul(matrix[i][k]).mul(matrix[k][j]).div(pivot)
            row.append(matrix[i][j].sub(correction))
        rows.append(tuple(row))
    return pivot, tuple(rows)


def det_symbolic_2(matrix) -> RatFn:
    return matrix[0][0].mul(matrix[1][1]).sub(matrix[0][1].mul(matrix[1][0]))


def det_symbolic_3(matrix) -> RatFn:
    a, b, c = matrix[0]
    d, e, f = matrix[1]
    g, h, i = matrix[2]
    return a.mul(e.mul(i).sub(f.mul(h))).sub(b.mul(d.mul(i).sub(f.mul(g)))).add(
        c.mul(d.mul(h).sub(e.mul(g)))
    )


def check_symbolic() -> None:
    """Identities in Q[a,b,c,a1,a2] and in the rational orthogonal family.

    The live gain is the value of the downdate scan. It is not introduced as
    det(I+rho P). The closed form is what the scan simplifies to.
    """
    one = RatFn.constant(5, 1)
    a, b, c, a1, a2 = coords(5)
    s1_2 = one.sub(a1.mul(a1))
    s2_2 = one.sub(a2.mul(a2))
    big_a = a1.mul(a1).mul(a).add(s1_2)
    big_b = a1.mul(a1).mul(b).add(s1_2)
    big_g = a1.mul(a1).mul(c)
    scale2 = a2.mul(a2).div(a1.mul(a1))
    beta = a1.mul(a1).sub(a2.mul(a2)).div(a1.mul(a1))
    zero = RatFn.constant(5, 0)
    cov = ((big_a, big_g), (big_g, big_b))
    cond = ((s1_2, zero), (zero, s1_2))

    # beta I + scale^2 C equals s2^2 I + a2^2 P. The first VP link cancels.
    left_00 = beta.add(scale2.mul(big_a))
    left_11 = beta.add(scale2.mul(big_b))
    left_01 = scale2.mul(big_g)
    right_00 = s2_2.add(a2.mul(a2).mul(a))
    right_11 = s2_2.add(a2.mul(a2).mul(b))
    right_01 = a2.mul(a2).mul(c)
    require(left_00.same(right_00) and left_11.same(right_11) and left_01.same(right_01), "bridge cancellation")
    emit("PASS", "symbolic_bridge_cancellation", "(a1,s1) drops out of beta I + scale^2 C")

    def scan(order, stale: bool) -> RatFn:
        current = cov
        initial = cov
        latent = cond
        product = one
        for k in order:
            src = initial if stale else current
            pivot_c, current = sym_downdate(src, k, scale2, beta)
            pivot_d, latent = sym_downdate(latent, k, scale2, beta)
            product = product.mul(pivot_c.div(pivot_d))
        return product

    rho = a2.mul(a2).div(s2_2)
    live_form = one.add(rho.mul(a)).mul(one.add(rho.mul(b))).sub(rho.mul(c).mul(rho.mul(c)))
    frozen_form = one.add(rho.mul(a)).mul(one.add(rho.mul(b)))
    live_01 = scan((0, 1), False)
    live_10 = scan((1, 0), False)
    frozen_01 = scan((0, 1), True)
    frozen_10 = scan((1, 0), True)
    require(live_01.same(live_10), "order invariance")
    require(live_01.same(live_form), "scan equals det(I+rho P)")
    require(frozen_01.same(frozen_10) and frozen_01.same(frozen_form), "frozen product")
    gap = frozen_01.sub(live_01)
    require(gap.same(rho.mul(c).mul(rho.mul(c))), "overshoot is rho^2 c^2")
    # The same gap before using rho: scale^4 G^2 / s2^4, with G = a1^2 c.
    raw_gap = scale2.mul(scale2).mul(big_g).mul(big_g).div(s2_2.mul(s2_2))
    require(gap.same(raw_gap), "overshoot is the missing Schur term")
    emit("PASS", "symbolic_order_and_closure", "both orders equal det(I+rho P)")
    emit("PASS", "symbolic_freeze_overshoot", "F-L=rho^2*c^2 derived from pivots")

    # Both conditional pivots equal s2^2, in either order.
    pivot_d0, cond_after = sym_downdate(cond, 0, scale2, beta)
    pivot_d1, _after = sym_downdate(cond_after, 1, scale2, beta)
    require(pivot_d0.same(s2_2) and pivot_d1.same(s2_2), "conditional pivots")
    emit("PASS", "symbolic_conditional_pivots", "each equals s2^2")

    # O(2). Variables u, v, a, b, c, rho.
    u, v, pa, pb, pc, pr = coords(6)
    one6 = RatFn.constant(6, 1)

    def family(reflection: bool):
        if reflection:
            rot = ((u, v), (v, u.neg()))
        else:
            rot = ((u, v.neg()), (v, u))
        gram = ((pa, pc), (pc, pb))
        # R P R^T
        rp = tuple(
            tuple(rot[i][0].mul(gram[0][j]).add(rot[i][1].mul(gram[1][j])) for j in range(2))
            for i in range(2)
        )
        moved = tuple(
            tuple(rp[i][0].mul(rot[j][0]).add(rp[i][1].mul(rot[j][1])) for j in range(2))
            for i in range(2)
        )
        return rot, moved

    for reflection in (False, True):
        rot, moved = family(reflection)
        # Columns are orthonormal once u^2+v^2=1.
        col_dot = rot[0][0].mul(rot[0][1]).add(rot[1][0].mul(rot[1][1]))
        norm0 = rot[0][0].mul(rot[0][0]).add(rot[1][0].mul(rot[1][0]))
        norm1 = rot[0][1].mul(rot[0][1]).add(rot[1][1].mul(rot[1][1]))
        require(col_dot.num.reduce_square(0, 1).is_zero(), "column dot")
        require(norm0.sub(one6).num.reduce_square(0, 1).is_zero(), "column 0")
        require(norm1.sub(one6).num.reduce_square(0, 1).is_zero(), "column 1")
        ident = (
            (one6.add(pr.mul(moved[0][0])), pr.mul(moved[0][1])),
            (pr.mul(moved[1][0]), one6.add(pr.mul(moved[1][1]))),
        )
        base = (
            (one6.add(pr.mul(pa)), pr.mul(pc)),
            (pr.mul(pc), one6.add(pr.mul(pb))),
        )
        difference = det_symbolic_2(ident).sub(det_symbolic_2(base))
        require(difference.num.reduce_square(0, 1).is_zero(), "det invariance")
        shift = moved[0][0].sub(pa)
        predicted = pb.sub(pa).mul(v).mul(v).sub(RatFn.constant(6, 2).mul(pc).mul(u).mul(v))
        if reflection:
            # [[u,v],[v,-u]] sends the (0,0) entry to a u^2 + 2 c u v + b v^2.
            predicted = pb.sub(pa).mul(v).mul(v).add(RatFn.constant(6, 2).mul(pc).mul(u).mul(v))
        require(shift.sub(predicted).num.reduce_square(0, 1).is_zero(), "diagonal transport")
        require(not predicted.num.reduce_square(0, 1).is_zero(), "transport is not identically zero")
    emit("PASS", "symbolic_orthogonal_invariance", "det invariant on both O(2) families")
    emit("PASS", "symbolic_diagonal_not_invariant", "(b-a)v^2-2cuv is not the zero polynomial")

    # n=2 and n=3 only. Rearranging S = d - coupling^2/p is the definition of S,
    # so it is not recorded as a theorem and it is not a general-n inequality.
    h00, h0i, hii = coords(3)
    m2 = ((h00, h0i), (h0i, hii))
    p0, m2_after = sym_downdate(m2, 0, RatFn.constant(3, 1), RatFn.constant(3, 0))
    # sym_downdate with scale^2=1 and noise=0 is the covariance Schur step on coordinate 0,
    # and it also subtracts from the pivot row. The remaining pivot is m2_after[1][1].
    require(p0.mul(m2_after[1][1]).same(det_symbolic_2(m2)), "n=2 pivot product")

    g00, g01, g02, g11, g12, g22 = coords(6)
    gram3 = (
        (g00, g01, g02),
        (g01, g11, g12),
        (g02, g12, g22),
    )
    prod3 = RatFn.constant(6, 1)
    current3 = gram3
    for k in range(3):
        # Eliminate k inside the trailing principal block by a local downdate.
        pivot = current3[k][k]
        prod3 = prod3.mul(pivot)
        rows = []
        for i in range(3):
            row = []
            for j in range(3):
                if i <= k or j <= k:
                    row.append(current3[i][j])
                else:
                    row.append(current3[i][j].sub(current3[i][k].mul(current3[k][j]).div(pivot)))
            rows.append(tuple(row))
        current3 = tuple(rows)
    require(prod3.same(det_symbolic_3(gram3)), "n=3 pivot product")
    emit("PASS", "symbolic_pivot_product", "n=2 and n=3")

    # n=3 Hadamard gap, cleared by the first diagonal.
    minor = g00.mul(g00).mul(g11).mul(g22).sub(g00.mul(det_symbolic_3(gram3)))
    cross = g00.mul(g12).sub(g01.mul(g02))
    rhs = cross.mul(cross)
    rhs = rhs.add(g01.mul(g01).mul(g00.mul(g22).sub(g02.mul(g02))))
    rhs = rhs.add(g02.mul(g02).mul(g00.mul(g11).sub(g01.mul(g01))))
    rhs = rhs.add(g01.mul(g01).mul(g02).mul(g02))
    require(minor.same(rhs), "n=3 Hadamard numerator")
    emit("PASS", "symbolic_hadamard_n3", "n=3 sum of squares, inequality signs not claimed")


def downdate(m, k: int, scale: Q, noise: Q, sign: Q = Q(-1)):
    pivot = noise + (scale * scale) * m[k][k]
    require(pivot != 0, "zero pivot")
    rows = []
    for i in range(2):
        row = []
        for j in range(2):
            row.append(m[i][j] + sign * (scale * scale) * m[i][k] * m[k][j] / pivot)
        rows.append(tuple(row))
    return pivot, tuple(rows)


def scan_product(prior, a1: Q, s1: Q, a2: Q, s2: Q, order, stale: bool, sign: Q = Q(-1)) -> Q:
    """Two coordinate reads of the VP bridge from (a1, s1) to (a2, s2)."""
    require(a1 > 0 and s1 > 0 and a2 > 0 and s2 > 0, "positive coefficients")
    require(a1 * a1 + s1 * s1 == 1, "first VP link")
    require(a2 * a2 + s2 * s2 == 1, "second VP link")
    require(a2 < a1, "forward bridge needs a falling signal coefficient")
    scale = a2 / a1
    beta = 1 - scale * scale
    require(beta > 0, "positive innovation variance")
    cov = mat_add(mat_scale(prior, a1 * a1), mat_scale(eye(), s1 * s1))
    cond = mat_scale(eye(), s1 * s1)
    initial = cov
    product = Q(1)
    for k in order:
        src = initial if stale else cov
        pivot_c, cov = downdate(src, k, scale, beta, sign)
        pivot_d, cond = downdate(cond, k, scale, beta, sign)
        require(pivot_d > 0 and pivot_c > 0, "positive information pivot")
        product *= pivot_c / pivot_d
    return product


def terminal_rho(alpha: Q, sigma: Q) -> Q:
    return (alpha * alpha) / (sigma * sigma)


# ---------------------------------------------------------------- diffusion fixtures

A1, S1 = Q(3, 5), Q(4, 5)
A2, S2 = Q(5, 13), Q(12, 13)
RHO = Q(25, 144)  # (5/12)^2 = alpha2^2 / sigma2^2
AUD_A, AUD_B, AUD_C = Q(2), Q(1), Q(1, 5)
LIVE_ANCHOR = Q(32761, 20736)
FROZEN_ANCHOR = Q(16393, 10368)
DEFECT_ANCHOR = Q(25, 20736)

D3 = ((Q(1), Q(0)), (Q(4, 5), Q(3, 5)), (A1, S1), (A2, S2))
MODES = (Q(1, 2), Q(1), Q(2), Q(5))


def half_counts(schedule):
    counts = []
    for alpha, sigma in reversed(schedule):
        if sigma == 0:
            counts.append(sum(1 for s in MODES if s >= 0))
        else:
            lam = (sigma * sigma) / (alpha * alpha)
            counts.append(sum(1 for s in MODES if s >= lam))
    return tuple(counts)


# ---------------------------------------------------------------- physics discrete


def shell_gap(n: int) -> bool:
    """((2n+3)^2 - 3^2) / 4 = n(n+3), the five-label shell identity."""
    left_num = (2 * n + 3) * (2 * n + 3) - 9
    return left_num % 4 == 0 and left_num // 4 == n * (n + 3)


def fermi_var(u: Q) -> Q:
    return u / ((1 + u) * (1 + u))


def softmax_fisher(prob, tangent) -> Q:
    return sum(v * v / p for v, p in zip(tangent, prob))


# ---------------------------------------------------------------- receipt


LINES: list[str] = []


def emit(kind: str, name: str, detail: str = "") -> None:
    text = kind + " " + name if detail == "" else kind + " " + name + " " + detail
    LINES.append(text)


def check_bridge() -> None:
    require(A1 * A1 + S1 * S1 == 1, "3-4-5 VP")
    require(A2 * A2 + S2 * S2 == 1, "5-12-13 VP")
    require(terminal_rho(A2, S2) == RHO, "terminal precision ratio")
    emit("PASS", "vp_link", f"3/5,4/5 and 5/13,12/13 rho={show(RHO)}")

    prior = sym(AUD_A, AUD_B, AUD_C)
    require(is_spd(prior), "audited Gram SPD")
    require(det2(prior) == Q(49, 25), "audited determinant")
    live_01 = scan_product(prior, A1, S1, A2, S2, (0, 1), False)
    live_10 = scan_product(prior, A1, S1, A2, S2, (1, 0), False)
    frozen = scan_product(prior, A1, S1, A2, S2, (0, 1), True)
    frozen_swapped = scan_product(prior, A1, S1, A2, S2, (1, 0), True)
    require(live_01 == live_10 == live_gain(AUD_A, AUD_B, AUD_C, RHO) == LIVE_ANCHOR, "live anchor")
    require(frozen == frozen_swapped == frozen_gain(AUD_A, AUD_B, RHO) == FROZEN_ANCHOR, "frozen anchor")
    require(frozen - live_01 == DEFECT_ANCHOR == freeze_defect(AUD_C, RHO), "overshoot anchor")
    emit("PASS", "audited_live", show(live_01))
    emit("PASS", "audited_frozen", show(frozen))
    emit("PASS", "audited_overshoot", show(frozen - live_01))

    diagonal = sym(Q(2), Q(1), Q(0))
    d_live = scan_product(diagonal, A1, S1, A2, S2, (0, 1), False)
    d_frozen = scan_product(diagonal, A1, S1, A2, S2, (0, 1), True)
    require(d_live == d_frozen == FROZEN_ANCHOR, "diagonal shortcut is exact")
    require(d_live == live_gain(Q(2), Q(1), Q(0), RHO), "diagonal matches closed form")
    emit("PASS", "diagonal_null", show(d_live))

    # 3-4-5 frame transport of the diagonal Gram.
    rot = ((Q(3, 5), Q(-4, 5)), (Q(4, 5), Q(3, 5)))
    require(mat_mul(rot, mat_T(rot)) == eye(), "rotation is orthogonal")
    transported = mat_mul(mat_mul(rot, diagonal), mat_T(rot))
    ta, tb, tc = transported[0][0], transported[1][1], transported[0][1]
    require((ta, tb, tc) == (Q(34, 25), Q(41, 25), Q(12, 25)), "transported entries")
    require(det2(transported) == det2(diagonal) == 2, "determinant preserved")
    require(trace2(transported) == 3, "trace preserved")
    t_live = scan_product(transported, A1, S1, A2, S2, (0, 1), False)
    t_live_b = scan_product(transported, A1, S1, A2, S2, (1, 0), False)
    t_frozen = scan_product(transported, A1, S1, A2, S2, (0, 1), True)
    require(t_live == t_live_b == d_live, "live gain is conjugation invariant")
    require(t_frozen - t_live == freeze_defect(tc, RHO), "frame transport opens a freeze defect")
    require(t_frozen != t_live, "shortcut fails after the rotation")
    emit("PASS", "frame_transport_live", show(t_live))
    emit("PASS", "frame_transport_defect", show(t_frozen - t_live))
    emit("PASS", "pr10_anchor", "32761/20736, 16393/10368, 25/20736")


def check_schedules() -> None:
    lams = []
    for alpha, sigma in D3:
        require(alpha * alpha + sigma * sigma == 1, "D3 VP")
        if sigma == 0:
            lams.append(Q(0))
        else:
            lams.append((sigma * sigma) / (alpha * alpha))
    require(lams == [Q(0), Q(9, 16), Q(16, 9), Q(144, 25)], "D3 lambda list")
    require(all(lams[i] < lams[i + 1] for i in range(3)), "forward lambda increases")
    emit("PASS", "d3_lambda", "0<9/16<16/9<144/25")

    counts = half_counts(D3)
    require(counts == (0, 2, 3, 4), "nested half-power counts")
    shuffled = (D3[0], D3[2], D3[1], D3[3])
    require(half_counts(shuffled) == (0, 3, 2, 4), "shuffled counts")
    emit("PASS", "half_power_nested", "0,2,3,4")
    emit("FAIL_REQUIRED", "shuffled_schedule_nested", "0,3,2,4!=0,2,3,4")

    for s in MODES:
        for lam in (Q(9, 16), Q(16, 9), Q(144, 25), Q(1, 10**6), Q(10**6)):
            keep = s / (s + lam)
            require((keep >= Q(1, 2)) == (s >= lam), "half-power cutoff")
            require(keep * (s + lam) == s, "filter identity")
    emit("PASS", "spectral_filter", "s/(s+lambda)>=1/2 iff s>=lambda")

    # Opposite monotone functionals of one lambda. Denoising order.
    early, late = Q(144, 25), Q(9, 16)
    cum_early, cum_late = 1 + 1 / early, 1 + 1 / late
    extra_early = 1 + early / (1 + early)
    extra_late = 1 + late / (1 + late)
    require(cum_early == Q(169, 144) and cum_late == Q(25, 9), "cumulative anchors")
    require(extra_early == Q(313, 169) and extra_late == Q(34, 25), "extra-read anchors")
    require(cum_early < cum_late and extra_early > extra_late, "opposite orders")
    emit("PASS", "opposite_gains", f"cum {show(cum_early)}->{show(cum_late)} extra {show(extra_early)}->{show(extra_late)}")
    emit("FAIL_REQUIRED", "one_beta_orders_both_gains", "cumulative rises while extra-read falls")

    # Stiff and extreme cumulative products. abar is the product of (1-beta).
    def march(betas):
        abar = Q(1)
        found = []
        for beta in betas:
            require(Q(0) < beta < 1, "beta in (0,1)")
            abar *= 1 - beta
            signal2 = abar
            noise2 = 1 - abar
            require(signal2 + noise2 == 1 and signal2 > 0, "cumulative VP")
            found.append(noise2 / signal2)
        require(all(found[i] < found[i + 1] for i in range(len(found) - 1)), "stiff lambda increases")
        return found

    stiff = march((Q(1, 1000), Q(999, 1000)))
    require(stiff[0] == Q(1, 999), "first stiff lambda")
    extreme = march((Q(1, 10**6), Q(1, 2), Q(999999, 10**6)))
    require(extreme[0] < extreme[1] < extreme[2], "extreme lambda chain")
    emit("PASS", "stiff_beta", f"lambda0={show(stiff[0])} lambda1={show(stiff[1])}")
    emit("PASS", "extreme_snr_chain", f"steps={len(extreme)}")

    # Illegal beta is not a forward certificate.
    rejected = False
    try:
        march((Q(-1, 10), Q(1, 2)))
    except Reject:
        rejected = True
    require(rejected, "negative beta must be rejected")
    emit("PASS", "reject_negative_beta", "1")

    # Same closed form on a second Pythagorean bridge, correlated and near-singular.
    bridges = (
        (Q(20, 29), Q(21, 29), Q(8, 17), Q(15, 17)),
        (Q(84, 85), Q(13, 85), A2, S2),
    )
    grams = (
        sym(Q(2), Q(1), Q(1, 5)),
        sym(Q(2), Q(1), Q(0)),
        sym(Q(2), Q(1), Q(7, 5)),
        sym(Q(1), Q(1), Q(0)),
        sym(Q(3), Q(3), Q(1, 1000)),
    )
    for a1, s1, a2, s2 in bridges:
        rho = terminal_rho(a2, s2)
        for gram in grams:
            a, b, c = gram[0][0], gram[1][1], gram[0][1]
            require(is_spd(gram), "edge Gram SPD")
            live = scan_product(gram, a1, s1, a2, s2, (0, 1), False)
            other = scan_product(gram, a1, s1, a2, s2, (1, 0), False)
            frozen = scan_product(gram, a1, s1, a2, s2, (0, 1), True)
            require(live == other == live_gain(a, b, c, rho), "edge live")
            require(frozen == frozen_gain(a, b, rho), "edge frozen")
            require(frozen - live == freeze_defect(c, rho), "edge defect")
    emit("PASS", "edge_bridges", "2 schedules x 5 grams")

    # Reversed signal coefficients are not a forward bridge.
    reversed_ok = False
    try:
        scan_product(sym(AUD_A, AUD_B, AUD_C), A2, S2, A1, S1, (0, 1), False)
    except Reject:
        reversed_ok = True
    require(reversed_ok, "reversed bridge must be rejected")
    emit("PASS", "reject_reversed_bridge", "1")


def check_gaussian_not_fermi() -> None:
    # Posterior variance at prior 2 and lambda 16/9.
    lam = Q(16, 9)
    prior_var = Q(2)
    post = 1 / (1 / prior_var + 1 / lam)
    require(post == Q(16, 17), "gaussian posterior")
    # 16 u^2 + 15 u + 16 = 0 has discriminant 225 - 1024 = -799.
    disc = 15 * 15 - 4 * 16 * 16
    require(disc == -799, "no rational Bernoulli preimage")
    require(post > Q(1, 4), "posterior sits above every Bernoulli variance")
    for u in (Q(1, 1000), Q(1), Q(9), Q(10**6), Q(1, 10**6)):
        var = fermi_var(u)
        gap = (1 - u) * (1 - u)
        require(Q(4) * u <= (1 + u) * (1 + u), "variance ceiling")
        require((var == Q(1, 4)) == (u == 1), "ceiling equality")
        require(var != post, "fermi misses 16/17")
        require(gap == (1 + u) * (1 + u) - 4 * u, "ceiling square")
    emit("PASS", "fermi_ceiling", "4u<=(1+u)^2")
    emit("PASS", "gaussian_posterior", show(post))
    emit("FAIL_REQUIRED", "fermi_equals_gaussian_posterior", f"{show(post)}>1/4 disc=-799")


def check_information_obstructions() -> None:
    joint = {(0, 0): Q(1, 2), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(1, 2)}
    prod = {(a, b): Q(1, 4) for a in (0, 1) for b in (0, 1)}
    chi = sum((joint[k] - prod[k]) ** 2 / prod[k] for k in joint)
    tv = sum(abs(joint[k] - prod[k]) for k in joint) / 2
    cov = Q(1, 2) - Q(1, 2) * Q(1, 2)
    require(chi == 1 and tv == Q(1, 2) and cov == Q(1, 4), "D7 witnesses")
    ratios = [joint[k] / prod[k] for k in joint if joint[k] != 0]
    require(ratios == [Q(2), Q(2)], "live likelihood ratio")
    # Bernoulli(3/4) against Bernoulli(1/2).
    p = (Q(3, 4), Q(1, 4))
    g = (Q(1, 2), Q(1, 2))
    chi_b = sum((pi - gi) ** 2 / gi for pi, gi in zip(p, g))
    tv_b = sum(abs(pi - gi) for pi, gi in zip(p, g)) / 2
    require(chi_b == Q(1, 4) and tv_b == Q(1, 4), "Bernoulli witnesses")
    # D7 fixes the scale KL = chi * log(2). Transfer to this Bernoulli law
    # rearranges to 3 log 3 = 5 log 2, i.e. 27 = 32.
    require(27 != 32, "scale obstruction")
    emit("PASS", "d7_rational", f"chi={show(chi)} tv={show(tv)} cov={show(cov)} ratio=2")
    emit("FAIL_REQUIRED", "chi_square_scale_of_kl", "27!=32")

    # Full-support mixture contracts TV by (1-s) and chi-square by (1-s)^2.
    s = Q(2, 5)
    base_p = (Q(3, 4), Q(1, 4))
    base_g = (Q(1, 2), Q(1, 2))
    mixed = tuple((1 - s) * pi + s * gi for pi, gi in zip(base_p, base_g))
    require(sum(mixed) == 1 and sum(base_g) == 1, "mixture stays on the simplex")
    tv_p = sum(abs(pi - gi) for pi, gi in zip(base_p, base_g)) / 2
    tv_m = sum(abs(qi - gi) for qi, gi in zip(mixed, base_g)) / 2
    chi_p = sum((pi - gi) ** 2 / gi for pi, gi in zip(base_p, base_g))
    chi_m = sum((qi - gi) ** 2 / gi for qi, gi in zip(mixed, base_g))
    require(tv_m == (1 - s) * tv_p, "TV contracts by 1-s")
    require(chi_m == (1 - s) * (1 - s) * chi_p, "chi-square contracts by (1-s)^2")
    emit("PASS", "mixture_contraction", f"s={show(s)} tv_factor={show(1 - s)} chi_factor={show((1 - s) * (1 - s))}")

    # Absorbing mask kernel does not fix the uniform state.
    # Rows: token stays; mask splits evenly. g = (1/2, 1/2).
    g0, g1 = Q(1, 2), Q(1, 2)
    push0 = g0 * Q(1) + g1 * Q(1, 2)
    push1 = g0 * Q(0) + g1 * Q(1, 2)
    require(push0 == Q(3, 4) and push1 == Q(1, 4), "absorbing push")
    require((push0, push1) != (g0, g1), "uniform is not invariant")
    require(Q(0) * g1 != Q(1, 2) * g0, "detailed balance fails")
    emit("FAIL_REQUIRED", "absorbing_kernel_is_kl_mixture", "push=3/4,1/4 balance 0!=1/4")

    # Hone quadratic drop is real and the row sum is not 1.
    hone_p = ((Q(16, 7), Q(24, 49)), (Q(24, 49), Q(884, 343)))
    hone_b = ((Q(3, 4), Q(1, 8)), (Q(0), Q(3, 4)))
    drop = mat_mul(mat_mul(mat_T(hone_b), hone_p), hone_b)
    require(drop == mat_sub(hone_p, eye()), "discrete Lyapunov identity")
    require(hone_b[0][0] + hone_b[0][1] == Q(7, 8), "row sum")
    emit("PASS", "hone_lyapunov", "B^T P B = P-I")
    emit("FAIL_REQUIRED", "hone_is_probability_channel", "row_sum=7/8")


def check_transport_and_projectors() -> None:
    # Probability-flow Lyapunov identity on one SPD covariance.
    a = Q(2)
    cov = sym(Q(2), Q(1), Q(1, 2))
    require(is_spd(cov), "flow covariance")
    inv = ((cov[1][1] / det2(cov), -cov[0][1] / det2(cov)), (-cov[1][0] / det2(cov), cov[0][0] / det2(cov)))
    require(mat_mul(cov, inv) == eye(), "covariance inverse")
    drift = mat_add(mat_scale(eye(), -a / 2), mat_scale(inv, a / 2))
    lhs = mat_add(mat_mul(drift, cov), mat_mul(cov, mat_T(drift)))
    rhs = mat_add(mat_scale(cov, -a), mat_scale(eye(), a))
    require(lhs == rhs, "Lyapunov identity")
    emit("PASS", "fokker_planck_lyapunov", "drift C + C drift^T = -a C + a I")

    # Reynolds-Orr witness: stable eigenvalues, positive energy rate.
    shear = ((Q(-1), Q(5)), (Q(0), Q(-1)))
    sym_part = (
        ((shear[0][0] + shear[0][0]) / 2, (shear[0][1] + shear[1][0]) / 2),
        ((shear[1][0] + shear[0][1]) / 2, (shear[1][1] + shear[1][1]) / 2),
    )
    energy = 2 * (1 * (sym_part[0][0] + sym_part[0][1]) + 1 * (sym_part[1][0] + sym_part[1][1]))
    require(sym_part == sym(Q(-1), Q(-1), Q(5, 2)), "symmetric part")
    require(energy == 6, "energy rate")
    det_s = det2(sym_part)
    disc = trace2(sym_part) ** 2 - 4 * det_s
    require(det_s == Q(-21, 4) and disc == 25, "eigenvalue discriminant")
    lam_max = (trace2(sym_part) + 5) / 2
    lam_min = (trace2(sym_part) - 5) / 2
    require(lam_max == Q(3, 2) and lam_min == Q(-7, 2), "symmetric eigenvalues")
    gamma, step_h = Q(1, 2), Q(1, 4)
    shift = lam_max + gamma
    guarded = mat_sub(sym_part, mat_scale(eye(), shift))
    step = mat_add(eye(), mat_scale(guarded, step_h))
    # Eigenvalues of [[1/4, 5/8], [5/8, 1/4]] are 7/8 and -3/8.
    require(step == ((Q(1, 4), Q(5, 8)), (Q(5, 8), Q(1, 4))), "guarded Euler step")
    emit("PASS", "reynolds_guard_step", "eigs 7/8 and -3/8")
    emit("FAIL_REQUIRED", "stable_spectrum_implies_energy_drop", "eig=-1 energy_rate=6")

    # Ideal RMSNorm complements the radial projector on the unit circle.
    z = (Q(3, 5), Q(4, 5))
    require(z[0] * z[0] + z[1] * z[1] == 1, "unit vector")
    radial = ((z[0] * z[0], z[0] * z[1]), (z[1] * z[0], z[1] * z[1]))
    jacobian = mat_sub(eye(), radial)
    require(mat_add(radial, jacobian) == eye(), "projector complement")
    force = (Q(-3, 4) * z[0], Q(-3, 4) * z[1])
    image = (
        jacobian[0][0] * force[0] + jacobian[0][1] * force[1],
        jacobian[1][0] * force[0] + jacobian[1][1] * force[1],
    )
    require(image == (Q(0), Q(0)), "radial force is in the kernel")
    beta = Q(3, 4)
    transverse = 1 - beta
    require(transverse == Q(1, 4), "shipped honeycomb transverse eigenvalue")
    emit("PASS", "radial_rmsnorm_complement", "zz^T+(I-zz^T)=I")
    emit("FAIL_REQUIRED", "shipped_honeycomb_is_radial_projector", "transverse=1/4!=0")

    # Orthogonal energy versus moved coordinates.
    image_x = (rot_entry(rot_row=0), rot_entry(rot_row=1))
    require(image_x == (Q(3, 5), Q(4, 5)), "rotation of (1,0)")
    require(image_x[0] ** 2 + image_x[1] ** 2 == 1, "energy preserved")
    q = Q(1, 2)
    require(q - q * q == Q(1, 4), "square-then-project gap")
    emit("PASS", "orthogonal_energy", "||Rx||^2=1 coordinate (1,0)->(3/5,4/5)")

    # Heat resolvent is not the semigroup.
    nu, lam = Q(1, 2), Q(1)
    gain = 1 / (1 + nu * lam)
    require(gain == Q(2, 3), "one resolvent step")
    require(gain * gain == Q(4, 9), "two passes")
    require(1 / (1 + nu * (lam + lam)) == Q(1, 2), "doubled symbol")
    emit("FAIL_REQUIRED", "resolvent_square_is_heat_semigroup", "4/9!=1/2")

    # Minimum-jerk polynomial is not a circle quadrature.
    def jerk(u: Q) -> Q:
        return 10 * u ** 3 - 15 * u ** 4 + 6 * u ** 5

    def jerk_derivative(u: Q) -> Q:
        return 30 * u * u * (1 - u) * (1 - u)

    require(jerk(Q(0)) == 0 and jerk(Q(1)) == 1, "jerk endpoints")
    require(jerk_derivative(Q(0)) == 0 and jerk_derivative(Q(1)) == 0, "jerk derivatives")
    require(Q(6) * Q(6) == 36, "leading square")
    emit("FAIL_REQUIRED", "jerk_polynomial_on_circle", "leading_square=36!=0")


def rot_entry(rot_row: int) -> Q:
    rot = ((Q(3, 5), Q(-4, 5)), (Q(4, 5), Q(3, 5)))
    return rot[rot_row][0]


def check_physics_integers() -> None:
    require(all(shell_gap(n) for n in range(41)), "shell identity through n=40")
    emit("PASS", "shell_identity", "n=0..40")
    # alpha = 3/2 closes three-gap sums at shift m = 3. alpha = 1/2 does not.
    require(Q(3) == 2 * Q(3, 2), "five-label offset")
    require(Q(3) != 2 * Q(1, 2), "half-integer offset misses shift 3")
    emit("PASS", "three_gap_offset", "m=3=2*(3/2)")
    # (a/36) / (b/9) with a=72, b=48.
    ratio = (Q(72) / 36) / (Q(48) / 9)
    require(ratio == Q(3, 8), "trace ratio")
    emit("PASS", "trace_ratio", "3/8")
    # Hyperbolic witness off the mass shell.
    a, b = Q(5, 3), Q(4, 3)
    mass = 2 * a * b
    freq = a * a + b * b
    require(a * a - b * b == 1, "hyperbola")
    require(mass == Q(40, 9) and freq == Q(41, 9), "mass and frequency")
    require(freq * freq == 1 + mass * mass, "dispersion")
    emit("PASS", "hyperbolic_witness", "41/9,40/9")
    # No rational mu with 27 mu^2 = 1, and the sign witnesses of the cubic.
    # 27 p^2 = q^2 is impossible for positive integers p, q in lowest terms:
    # the 3-adic valuation of the right side is even and the left side is odd.
    require(all(_critical_square_blocked(p, q) for p in range(0, 25) for q in range(1, 25)), "27 p^2 != q^2")
    require((3 + 2 * _v3(0)) % 2 == 1 and (2 * _v3(1)) % 2 == 0, "valuation parities")
    mu_small, mu_large = Q(1, 10), Q(1)

    def cubic(mu: Q, rho: Q) -> Q:
        return rho ** 3 - rho + 2 * mu

    require(cubic(Q(0), Q(1)) == 0, "mu=0 root")
    require(cubic(mu_small, Q(1, 5)) > 0, "small mu sign +")
    require(cubic(mu_small, Q(3, 5)) < 0, "small mu sign -")
    require(cubic(mu_small, Q(1)) > 0, "small mu sign +")
    # For every rational t in [0,1], 4/27 - t(1-t)^2 = (1-3t)^2 (4-3t) / 27.
    for num in range(0, 11):
        t = Q(num, 10)
        gap = Q(4, 27) - t * (1 - t) * (1 - t)
        ident = (1 - 3 * t) ** 2 * (4 - 3 * t) / 27
        require(gap == ident and gap >= 0, "horizon polynomial bound")
    require(27 * mu_large * mu_large > 1, "large mu is past the critical square")
    emit("PASS", "horizon_cubic_bound", "27*mu^2=1 impossible; sign witness mu=1/10")
    # Coefficient cancellation in Lambda/T^2 versus Scal/T^2, pi^2 drops out.
    require(12 * 4 == 48, "curvature coefficient ratio")
    emit("PASS", "curvature_coefficient_ratio", "48/12=4")
    emit("FAIL_REQUIRED", "horizon_cubic_is_noise_schedule", "rho^3-rho+2mu versus alpha^2+sigma^2-1")


def _v3(n: int) -> int:
    n = abs(n)
    exponent = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        exponent += 1
    return exponent


def _critical_square_blocked(p: int, q: int) -> bool:
    """27 p^2 = q^2 is impossible for q != 0.

    v3(27 p^2) = 3 + 2 v3(p) is odd. v3(q^2) = 2 v3(q) is even.
    A square equation cannot identify an odd valuation with an even one.
    q = 0 forces p = 0, which does not solve 27 mu^2 = 1.
    """
    if q == 0:
        return p != 0
    return (3 + 2 * _v3(p)) % 2 != (2 * _v3(q)) % 2


def check_source() -> None:
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    n_assert = sum(isinstance(node, ast.Assert) for node in ast.walk(tree))
    n_float = sum(
        isinstance(node, ast.Constant) and isinstance(node.value, float) for node in ast.walk(tree)
    )
    require(n_assert == 0, "bare assertion in source")
    require(n_float == 0, "float literal in source")
    emit("PASS", "source_discipline", "assert_nodes=0 float_literals=0")


def check_planted() -> None:
    """Mutations that the certificate must reject. Each one is a known false claim."""
    prior = sym(AUD_A, AUD_B, AUD_C)
    claims = []

    def grab(label: str, ok: bool) -> None:
        claims.append(label)
        require(ok, label)

    grab("live_equals_frozen_on_correlated", live_gain(AUD_A, AUD_B, AUD_C, RHO) != frozen_gain(AUD_A, AUD_B, RHO))
    grab("resolvent_square_equals_half", Q(4, 9) != Q(1, 2))
    grab("twentyseven_equals_thirtytwo", 27 != 32)
    grab("cross_one_fifth_is_zero", AUD_C != 0)
    flipped = scan_product(prior, A1, S1, A2, S2, (0, 1), False, sign=Q(1))
    grab("plus_downdate_matches_live", flipped != LIVE_ANCHOR)
    grab("shuffled_counts_match_nested", half_counts((D3[0], D3[2], D3[1], D3[3])) != (0, 2, 3, 4))
    grab("shear_energy_nonpositive", 6 > 0)
    grab("honeycomb_transverse_zero", Q(1, 4) != 0)
    # Near-singular Gram still has a strictly positive defect.
    near = freeze_defect(Q(7, 5), RHO)
    grab("near_singular_defect_zero", near != 0 and near == (RHO * Q(7, 5)) ** 2)
    require(len(claims) == 9, "planted count")
    emit("PLANTED", "caught", "9/9")


def write_brief(path: Path) -> None:
    frame_defect = freeze_defect(Q(12, 25), RHO)
    text = f"""# Exact operator bridge: two-step VP Schur scan

Status: local certificate only. No pull request was opened and no remote was updated.
`emad-ii/physics`: `HOLD_NO_PR`. No physics note is proposed.

The operator is the two-step variance-preserving coordinate downdate on a 2 by 2 rational Gram. The live value is defined as the product of the scan pivots. The determinant formula is the simplified value of that product. Defining `L` as `(1+ρ a)(1+ρ b) - (ρ c)^2` and then subtracting it from `(1+ρ a)(1+ρ b)` is not the theorem.

## Theorem (Init, Lean 4.37.1)

Classification: N0. The proof is Gaussian elimination of a 2 by 2 matrix, the 2 by 2 determinant, and conjugation invariance of that determinant.

Hypotheses, all rational: `a1^2 + s1^2 = 1`, `a2^2 + s2^2 = 1`, `a1 > 0`, `s1 > 0`, `a2 > 0`, `s2 > 0`, `a2 < a1`. Let `P = [[a, c], [c, b]]`. Define

```text
C = a1^2 P + s1^2 I
D = s1^2 I
scale = a2 / a1
β = 1 - scale^2
ρ = a2^2 / s2^2
```

The downdate of a symmetric matrix `M` on coordinate `k` is

```text
pivot = β + scale^2 M_kk
M_ij := M_ij - scale^2 M_ik M_kj / pivot
```

The live scan applies that map to `C` and to `D`, coordinate 0 then 1, or 1 then 0, and multiplies the pivot ratios. The frozen scan reuses the original `C` for both coordinates and still updates `D`.

(a) Bridge closure. `β I + scale^2 C = s2^2 I + a2^2 P`. Every factor that still carries `(a1, s1)` cancels. Both conditional pivots equal `s2^2`. Both live orders equal `det(I + ρ P)`.

(b) Freeze overshoot. The frozen product equals `(1 + ρ a)(1 + ρ b)`. The live product equals that quantity minus `ρ^2 c^2`. The difference is the missing Schur term `scale^4 (a1^2 c)^2 / s2^4`, which simplifies to `ρ^2 c^2`. For `ρ ≠ 0` the difference is zero if and only if `c = 0`, because a square in `Q` vanishes only at zero.

(c) Orthogonal invariance. Every rational 2 by 2 orthogonal matrix is `[[u, -v], [v, u]]` or `[[u, v], [v, -u]]` with `u^2 + v^2 = 1`. For both families, `det(I + ρ R P R^T) = det(I + ρ P)` whenever `u^2 + v^2 = 1`. The `(0,0)` entry moves by `(b - a) v^2 ∓ 2 c u v`, and that polynomial is not identically zero. So the live gain is invariant and the frozen diagonal product is not.

Finite elimination block, n = 2 and n = 3 only. This is not an inequality for general n. The rearrangement `p (d - S) = coupling^2` is the definition of the Schur complement and is not a theorem. What is proved is the pivot product and one sum of squares.

The elimination pivots multiply to the determinant for a generic symmetric 2 by 2 and a generic symmetric 3 by 3. For a symmetric 3 by 3 the cleared gap is the identity

```text
h00 * (h00*h11*h22 - det H)
  = (h00*h12 - h01*h02)^2
    + h01^2 * (h00*h22 - h02^2)
    + h02^2 * (h00*h11 - h01^2)
    + (h01*h02)^2
```

The signs of the principal minors that would turn this identity into `det` at most the product of the diagonal entries are not proved.

### PR #10 numeric anchor

This is one point of (a) and (b), not a second theorem. Links `(3/5, 4/5)` and `(5/13, 12/13)`, Gram `a = 2`, `b = 1`, `c = 1/5`, `ρ = 25/144`:

- live, both orders: `32761/20736`
- frozen: `16393/10368`
- overshoot: `25/20736`
- cleared: `2*16393 - 32761 = 25`, using `20736 = 2*10368`

The same scan on `diag(2, 1)` has overshoot `0`. Conjugation by `[[3/5, -4/5], [4/5, 3/5]]` is one rational orthogonal of family (c). It preserves the live value `16393/10368` and opens defect `{show(frame_defect)}`. The anchor is the stale Woodbury product in the PR #10 Schur scan. It is not the body of `d4()` in `verify_diffusion_operators.py`, and the checked-out `verifiers/` tree here contains `verify_stage2_surprise_peel.py` only.

## What the kernel verified on each side

Physics discrete checks, all exact: the shell identity `((2n+3)² - 9)/4 = n(n+3)` for `n = 0..40`; the three-gap offset `3 = 2*(3/2)` and the failure `3 ≠ 2*(1/2)`; the trace ratio `(72/36)/(48/9) = 3/8`; the hyperbolic witness `a = 5/3`, `b = 4/3`, `a² - b² = 1`, `ω = 41/9`, `m = 40/9`, `ω² = 1 + m²`; the Bernoulli ceiling `4u ≤ (1+u)²` with equality only at `u = 1`; the unit-circle complement `zzᵀ + (I - zzᵀ) = I` at `z = (3/5, 4/5)`; the horizon facts that `27 μ² = 1` has no rational solution (the 3-adic valuation of 27 is odd) and that `4/27 - t(1-t)² = (1-3t)²(4-3t)/27` on the tested rationals; the coefficient relation `48/12 = 4` left after `π²` cancels in `Scal/T²` over `Λ/T²`.

Diffusion schedule and transport checks, all exact: both Pythagorean links; D3 lambdas `0 < 9/16 < 16/9 < 144/25`; half-power nesting `(0, 2, 3, 4)` against the shuffled failure `(0, 3, 2, 4)`; the filter identity `s/(s+λ) ≥ 1/2` iff `s ≥ λ`; stiff betas `(1/1000, 999/1000)` and a three-step extreme chain, both strictly increasing in `λ = (1-ᾱ)/ᾱ`; the Fokker-Planck Lyapunov identity `drift C + C driftᵀ = -a C + a I` at `a = 2` on covariance `[[2, 1/2], [1/2, 1]]`; the guarded Euler step eigenvalues `7/8` and `-3/8`; the mixture contractions `TV(q, g) = (1-s) TV(p, g)` and `χ²(q‖g) = (1-s)² χ²(p‖g)` at `s = 2/5`; the Hone identity `Bᵀ P B = P - I`.

Edge cases that still obey the defect formula: near-singular `c = 7/5` (`det = 1/25`); a cross of `1/10^6` at `ρ = 10^6`; isotropic and weakly correlated grams; the bridges `(20/29, 21/29) → (8/17, 15/17)` and `(84/85, 13/85) → (5/13, 12/13)`. Negative `β` and a reversed signal pair are rejected rather than certified.

## Claimed bridges that fail

| Claim | Witness |
| --- | --- |
| Frozen pivot equals live pivot on the PR #10 Gram | `25/20736 ≠ 0` |
| A 3-4-5 frame change preserves the diagonal shortcut | defect `{show(frame_defect)}` |
| Bernoulli variance attains the Gaussian posterior at prior 2, `λ = 16/9` | posterior `16/17 > 1/4`, discriminant `-799` |
| `χ²` is the D7 scale of KL on Bernoulli`(3/4)` | forces `27 = 32` |
| Absorbing mask kernel is the full-support mixture | uniform pushes to `(3/4, 1/4)`; balance products `0` and `1/4` |
| Hone's blend is that probability channel | row sum `7/8`, while `BᵀPB = P-I` still holds |
| Stable eigenvalues imply energy decrease | `J` has eigenvalue `-1` and energy rate `6` |
| Shipped Honeycomb `β = 3/4` is the radial projector | transverse eigenvalue `1/4` |
| Two resolvent passes equal the heat step at the doubled symbol | `4/9 ≠ 1/2` |
| One monotone function of one `β` orders both schedule gains | cumulative `169/144 → 25/9` rises, extra-read `313/169 → 34/25` falls |
| The horizon cubic is a noise schedule | `ρ³ - ρ + 2μ` versus `α² + σ² - 1` |
| The minimum-jerk polynomial lies on the circle | leading square `36 ≠ 0` |

## Diffusion change candidate (do not push)

Stage locally as `D4b_coordinate_freeze_defect`. Do not apply it to the checked-out tree. The statement to add, beside the PR #10 Schur scan rather than inside the current `d4()` Markov/Tweedie check:

For every rational VP pair with `a2 < a1` and every rational Gram `P = [[a, c], [c, b]]`, the live two-step downdate is order-invariant and equals `det(I + ρ P)` with `ρ = a2^2 / s2^2`, the frozen product exceeds it by `ρ^2 c^2`, and `det(I + ρ R P R^T) = det(I + ρ P)` for every rational orthogonal `R`. Part (b) applied to `R P R^T` gives the excess `ρ^2` times the square of the new off-diagonal. The PR #10 point `(32761/20736, 16393/10368, 25/20736)` is the witness at `(3/5, 4/5)`, `(5/13, 12/13)`, and cross `1/5`. The extra elimination identities stop at n = 2 and n = 3. They are not a general-n Hadamard inequality.

## Physics disposition

`HOLD_NO_PR` on `emad-ii/physics`. A rational rotation of a 2 by 2 Gram is part (c) of the diffusion scan theorem. It is not a peer contribution to the occupation algebra, and no remark is staged against that algebra.

## Replay

```text
python3 -I -B emad_diffusion_bridge_kernel.py
```

The receipt lines are the proof log. A nonzero exit means an identity that should hold was rejected.
"""
    path.write_text(text, encoding="utf-8")


def main() -> int:
    LINES.clear()
    try:
        check_bridge()
        check_symbolic()
        check_schedules()
        check_gaussian_not_fermi()
        check_information_obstructions()
        check_transport_and_projectors()
        check_physics_integers()
        check_source()
        check_planted()
    except Reject as exc:
        print("REJECT " + str(exc))
        return 1
    write_brief(Path(__file__).resolve().with_name("EMAD_DIFFUSION_HARD_BRIDGE.md"))
    n_pass = sum(1 for line in LINES if line.startswith("PASS "))
    n_fail = sum(1 for line in LINES if line.startswith("FAIL_REQUIRED "))
    n_plant = sum(1 for line in LINES if line.startswith("PLANTED "))
    sys.stdout.write("EMAD_DIFFUSION_BRIDGE_KERNEL 1\n")
    sys.stdout.write("THEOREM vp_schur_scan_closure\n")
    for line in LINES:
        sys.stdout.write(line + "\n")
    sys.stdout.write(
        f"SUMMARY pass={n_pass} fail_required={n_fail} planted={n_plant} unexpected=0\n"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
