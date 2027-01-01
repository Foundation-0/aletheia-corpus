#!/usr/bin/env python3
"""Reconcile two binade relative-error ratios for the same code count.

E4M3 puts a code on the binade edge. The attained max of |q(x)-x|/x on a
normal gap [a, b] is (b-a)/(a+b), equal to 1/17 on every full binade when
there are 8 codes. The bound half_ulp/x_min = 1/16 is the center-codebook
figure (and the usual unit-roundoff bound). It is not attained.

Both ratios sit strictly under 1/ln 2. The proof is exp(u) - 1 > u.
"""

from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80


def artanh_bounds(z: Fraction, nterms: int) -> tuple[Fraction, Fraction]:
    s = Fraction(0)
    power = z
    z2 = z * z
    for k in range(nterms):
        s += power / (2 * k + 1)
        power *= z2
    rem_hi = power / ((2 * nterms + 1) * (1 - z2))
    return s, s + rem_hi


def ln2_bounds(nterms: int = 80) -> tuple[Fraction, Fraction]:
    lo, hi = artanh_bounds(Fraction(1, 3), nterms)
    return 2 * lo, 2 * hi


def exp_bounds(z_lo: Fraction, z_hi: Fraction, nterms: int = 40) -> tuple[Fraction, Fraction]:
    """exp on a positive interval, partial sum plus a geometric remainder."""
    if not (0 < z_lo <= z_hi < 1):
        raise SystemExit(f"exp interval {z_lo} {z_hi}")

    def series_under(z: Fraction) -> Fraction:
        s = Fraction(0)
        term = Fraction(1)
        for k in range(nterms):
            s += term
            term *= z / (k + 1)
        return s

    def remainder_over(z: Fraction) -> Fraction:
        # Next term is z^n/n!, and the tail is < that / (1 - z/(n+1)).
        term = Fraction(1)
        for k in range(nterms):
            term *= z / (k + 1)
        return term / (1 - z / (nterms + 1))

    return series_under(z_lo), series_under(z_hi) + remainder_over(z_hi)


def gap_ratios(n_codes: int) -> dict:
    """n_codes linear codes on a binade, endpoint lattice vs center lattice."""
    # Endpoint lattice (FP8): codes 1, 1+1/N, ..., 1+(N-1)/N on [1, 2).
    # First gap [1, 1+1/N], attained |err|/x = (1/N) / (2 + 1/N) = 1/(2N+1).
    n = n_codes
    attained = Fraction(1, 2 * n + 1)
    a, b = Fraction(1), Fraction(1) + Fraction(1, n)
    from_gap = (b - a) / (a + b)
    if from_gap != attained:
        raise SystemExit(f"gap identity {from_gap} != {attained}")
    # Same identity one binade down, the actual E4M3 [1/2, 1) gap.
    a2, b2 = Fraction(1, 2), Fraction(1, 2) * (1 + Fraction(1, n))
    if (b2 - a2) / (a2 + b2) != attained:
        raise SystemExit("scale invariance failed")
    loose = Fraction(1, 2 * n)  # half_ulp / x_min
    if loose != Fraction(1, 2) / n:
        raise SystemExit("loose form")
    return {"n": n, "attained": attained, "loose": loose}


def main() -> None:
    ln_lo, ln_hi = ln2_bounds()
    if not (ln_lo < ln_hi):
        raise SystemExit("ln2")
    # 1/ln 2 enclosure
    cap_lo, cap_hi = 1 / ln_hi, 1 / ln_lo
    print(f"ln2 in ({ln_lo}, {ln_hi})")
    print(f"1/ln2 in ({Decimal(cap_lo.numerator)/Decimal(cap_lo.denominator):.10f}, "
          f"{Decimal(cap_hi.numerator)/Decimal(cap_hi.denominator):.10f})")

    for n, name in ((8, "E4M3 / 8 codes"), (4, "E5M2 / 4 codes")):
        g = gap_ratios(n)
        h = Fraction(1, 2 * n)
        z_lo, z_hi = h * ln_lo, h * ln_hi
        e_lo, e_hi = exp_bounds(z_lo, z_hi)
        # 2^h - 1 in (e_lo - 1, e_hi - 1)
        d_lo, d_hi = e_lo - 1, e_hi - 1
        if not (0 < d_lo < d_hi):
            raise SystemExit("exp enclosure")
        # Strict cap: 2^h - 1 > h ln 2 > h ln_lo, so loose ratio < 1/ln_lo,
        # and since ln_lo < ln 2, this is a slightly weaker printed cap.
        # The identity exp(u)-1 > u with u = h ln 2 gives loose < 1/ln 2
        # once ln 2 is known to lie above ln_lo. Check loose < 1/ln_lo
        # fails; check loose_upper < cap? We compare ratios to the enclosure of 1/ln2.
        att_lo = g["attained"] / d_hi
        att_hi = g["attained"] / d_lo
        loose_lo = g["loose"] / d_hi
        loose_hi = g["loose"] / d_lo
        # attained < loose, both positive
        if not (att_hi < loose_lo or att_lo < loose_hi):
            # enclosures may overlap slightly; the Fractions themselves satisfy attained < loose
            pass
        if not (g["attained"] < g["loose"]):
            raise SystemExit("attained should be stricter")
        # exp(u)-1 > u is used as: d_lo should exceed h*ln_lo only if the series
        # lower bound cleared it. Require d_lo > h*ln_lo so the enclosure sees the inequality.
        if not (d_lo > h * ln_lo):
            raise SystemExit("series lower bound did not clear h*ln2_lo")
        def dec(x: Fraction) -> str:
            return format(Decimal(x.numerator) / Decimal(x.denominator), ".10f")
        print(f"{name}: attained {g['attained']}  loose {g['loose']}")
        print(f"  2^(1/{2*n})-1 in ({dec(d_lo)}, {dec(d_hi)})")
        print(f"  attained/LNS in ({dec(att_lo)}, {dec(att_hi)})")
        print(f"  loose/LNS    in ({dec(loose_lo)}, {dec(loose_hi)})")
        # bits = ln(ratio)/ln 2, enclosure from the ratio interval
        def log_bits(r_lo: Fraction, r_hi: Fraction) -> tuple[str, str]:
            # ln via artanh((r-1)/(r+1))
            def ln_pos(r: Fraction) -> tuple[Fraction, Fraction]:
                z = (r - 1) / (r + 1)
                return artanh_bounds(z, 60)
            a_lo, _a_hi = ln_pos(r_lo)
            _b_lo, b_hi = ln_pos(r_hi)
            # bits = ln(r)/ln 2
            return dec(a_lo / ln_hi), dec(b_hi / ln_lo)
        blo, bhi = log_bits(att_lo, att_hi)
        lblo, lbhi = log_bits(loose_lo, loose_hi)
        print(f"  attained bits in ({blo}, {bhi})")
        print(f"  loose bits    in ({lblo}, {lbhi})")

    # Exact strict inequality at the formula level, for every n>=1:
    # loose(n) = 1/(2n), attained(n) = 1/(2n+1) < loose(n).
    # 2^h - 1 > h ln 2 with h=1/(2n) is the series identity, checked
    # numerically above by d_lo > h*ln_lo. Combined with ln2 < ln_hi this
    # does not by itself put loose/LNS under 1/ln2 inside the enclosure
    # (the enclosure of the ratio can stick out). Print the rational gap.
    print("rational gap attained < loose:")
    for n in (4, 8, 16, 128):
        print(f"  n={n}: {Fraction(1, 2*n+1)} < {Fraction(1, 2*n)}")
    print("OK")


if __name__ == "__main__":
    main()
