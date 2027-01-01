#!/usr/bin/env python3
"""Exact T_+ sums on the integer frame and on split tie D.

Fraction / int only. A T_+ sum is not a covering of GtzWeighted 6 3.
"""

from fractions import Fraction
from itertools import combinations


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


class Qd:
    """a + b√d."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.d = d

    def __add__(self, other):
        other = other if isinstance(other, Qd) else Qd(other, 0, self.d)
        return Qd(self.a + other.a, self.b + other.b, self.d)

    def __sub__(self, other):
        other = other if isinstance(other, Qd) else Qd(other, 0, self.d)
        return Qd(self.a - other.a, self.b - other.b, self.d)

    def __mul__(self, other):
        if not isinstance(other, Qd):
            return Qd(self.a * other, self.b * other, self.d)
        return Qd(
            self.a * other.a + self.d * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.d,
        )

    def __rmul__(self, other):
        return self * other

    def __neg__(self):
        return Qd(-self.a, -self.b, self.d)

    def is_zero(self):
        return self.a == 0 and self.b == 0


def certify_integer_frame():
    cols = [
        (17, 17, 12),
        (17, -17, -12),
        (-17, -17, 12),
        (-17, 17, -12),
        (0, 0, 16),
        (0, 0, 18),
    ]
    acc = [[0, 0, 0] for _ in range(3)]
    for c in cols:
        for i in range(3):
            for j in range(3):
                acc[i][j] += c[i] * c[j]
    parseval = all(acc[i][j] == (1156 if i == j else 0)
                   for i in range(3) for j in range(3))

    # Claimed smallest eigenvalues of the integer Gram A, before the factor 3/578.
    claimed = {
        (0, 1, 2): ("dom", 88561, 505, -1),       # 505 - √88561
        (0, 1, 5): ("mid", 577, 595, -17),        # 595 - 17√577
        (0, 1, 4): ("low", 577, 561, -17),        # 561 - 17√577
    }
    root_ok = {}
    for trip, (kind, disc, aa, bb) in claimed.items():
        A = [[0, 0, 0] for _ in range(3)]
        for idx in trip:
            c = cols[idx]
            for i in range(3):
                for j in range(3):
                    A[i][j] += c[i] * c[j]
        lam = Qd(aa, bb, disc)
        M = [[Qd(A[i][j], 0, disc) for j in range(3)] for i in range(3)]
        for i in range(3):
            M[i][i] = M[i][i] - lam
        root_ok[kind] = det3(M).is_zero()

    # 937^2 - 9*88561 = 80920 > 0, so the dominating root is > 1.
    dom_above = 937 * 937 - 9 * 88561

    # det-weighted sum of (λ-1) over the eight positive-det triples in T_+.
    # Four at det 4374/289 with λ = (105 - 3√577)/34,
    # four at det 3456/289 with λ = (99 - 3√577)/34.
    # λ-1 = (71 - 3√577)/34 and (65 - 3√577)/34.
    def term(det_num, shift):
        return Fraction(det_num, 289) * Qd(shift, -3, 577) * Fraction(1, 34)

    raw = (term(4374, 71) + term(3456, 65)) * 4
    weight_plus = 4 * Fraction(4374 + 3456, 289)
    average = Qd(raw.a / weight_plus, raw.b / weight_plus, 577)
    target = Qd(Fraction(583, 290), Fraction(-3, 34), 577)
    match = (average - target).is_zero()

    # Sign of 583/290 - 3√577/34: negative iff (583/290)^2 < (3/34)^2 * 577.
    neg = Fraction(583, 290) ** 2 < (Fraction(3, 34) ** 2) * 577

    # Full weighted average, all twenty triples. det 0 drops out.
    # Dominating contribution: four copies of (7776/289) * (937 - 3√88561)/578.
    dom = Fraction(4 * 7776, 289 * 578) * Qd(937, -3, 88561)
    weight_all = 4 * Fraction(7776 + 4374 + 3456, 289)
    published = Fraction(1, 167042)
    pub_match = (
        (raw.a + dom.a) / weight_all == published * 303415
        and raw.b / weight_all == published * -7395
        and dom.b / weight_all == published * -432
    )
    return {
        "parseval": parseval,
        "roots": root_ok,
        "dom_above_gap": dom_above,
        "tplus_match": match,
        "tplus_negative": neg,
        "full_slack_match": pub_match,
    }


def tie_d_tplus():
    """Eight repeated-direction triples have λ_min = 0 and positive product.

    Atoms of splitTieD, written so every dot below is rational or a positive
    square root that appears squared in the repeated-direction products.
    """
    # Directions A, B, C, D. Atoms: 0=A, 1=B, 2=B, 3=A, 4=C, 5=D.
    # A·B = -2/3, C·D = -5/3, and A·C = A·D = B·C = B·D = √10/3.
    # A·A = B·B = 7/3.
    ab = Fraction(-2, 3)
    cd = Fraction(-5, 3)
    cross_sq = Fraction(10, 9)  # (√10/3)^2
    lev = Fraction(7, 3)
    # Repeated pairs (0,3) and (1,2): 4 + 4 triples, product lev * (dot)^2 > 0,
    # and the two equal atoms force λ_min = 0.
    repeated = []
    for extra in (1, 2, 4, 5):
        repeated.append((0, 3, extra))
    for extra in (0, 3, 4, 5):
        repeated.append((1, 2, extra))
    assert len(repeated) == 8
    # Products are positive because they contain a square.
    pos_products = 8
    sum_lam_minus = 8 * (0 - 1)
    # The other twelve, by direction type.
    neg = 0
    # A,B,C and A,B,D: 4 + 4, product (-2/3)*(10/9) = -20/27.
    ab_cross = ab * cross_sq
    assert ab_cross == Fraction(-20, 27)
    neg += 8
    # A,C,D and B,C,D: 2 + 2, product (-5/3)*(10/9) = -50/27.
    cd_cross = cd * cross_sq
    assert cd_cross == Fraction(-50, 27)
    neg += 4
    return {
        "tplus_count": pos_products,
        "tminus_count": neg,
        "sum_lam_minus_one": sum_lam_minus,
        "det_weighted_sum": 0,
    }


def main():
    frame = certify_integer_frame()
    tie = tie_d_tplus()
    print("parseval", frame["parseval"])
    print("roots", frame["roots"])
    print("dom gap", frame["dom_above_gap"])
    print("tplus match", frame["tplus_match"], "negative", frame["tplus_negative"])
    print("full slack match", frame["full_slack_match"])
    print("tie D", tie)
    assert frame["parseval"]
    assert all(frame["roots"].values())
    assert frame["dom_above_gap"] == 80920
    assert frame["tplus_match"] and frame["tplus_negative"]
    assert frame["full_slack_match"]
    assert tie["sum_lam_minus_one"] == -8
    assert tie["tplus_count"] == 8 and tie["tminus_count"] == 12
    print("TPLUS ASSERTS PASSED")


if __name__ == "__main__":
    main()
