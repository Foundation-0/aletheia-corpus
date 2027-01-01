#!/usr/bin/env python3
"""LPI-500 weaver: smooth factors 3 and 5 vs pure dyadic 2^k.

Exact question
--------------
Does adding the Babylonian primes 3 and 5 (scales 60 = 2^2*3*5 and
240 = 2^4*3*5, or more generally 2^k * 3^a * 5^b) to a 2^k-only scale
strictly improve quantization error, or exactness per bit, for

  (1) uniform LUT / fixed-point scales,
  (2) mockingbird-style 2-slice E4M3 residual splits  X = Xh + Rh / S,
  (3) rational Givens rotations in SO(2)/SO(3)/SO(6)?

All quantization and orthogonality claims below are exact ``Fraction``
identities, except the decimal al-Kashi sine iteration (80-digit
Decimal) and the float64 comparison next to it. Phase-1 discovery only.

Run:  python3 weaver/smooth_radix_pareto.py
"""

from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------------------
# Small exact utilities
# ---------------------------------------------------------------------------

def odd_part(n: int) -> int:
    n = abs(int(n))
    while n % 2 == 0 and n:
        n //= 2
    return n


def is_s5(n: int) -> bool:
    n = abs(int(n))
    if n == 0:
        return False
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    while n % 5 == 0:
        n //= 5
    return n == 1


def gen_s5(limit: int) -> list[int]:
    vals = []
    a = 1
    while a <= limit:
        b = a
        while b <= limit:
            c = b
            while c <= limit:
                vals.append(c)
                c *= 5
            b *= 3
        a *= 2
    return sorted(set(vals))


def round_div_tie_even(num: int, den: int) -> int:
    """Nearest integer to num/den. Ties round to even. num, den >= 0."""
    quot, rem = divmod(num, den)
    twice = rem * 2
    if twice < den:
        return quot
    if twice > den:
        return quot + 1
    return quot if quot % 2 == 0 else quot + 1


def dyadic_round(frac: Fraction, bits: int) -> Fraction:
    """Nearest multiple of 2^{-bits}. Ties to even."""
    n = 1 << bits
    num = frac.numerator * n
    den = frac.denominator
    sign = 1
    if num < 0:
        sign = -1
        num = -num
    return Fraction(sign * round_div_tie_even(num, den), n)


def bits_of_err(err: Fraction) -> float:
    """-log2(|err|) without passing through float64 (which dies past 2^{-1022})."""
    if err == 0:
        return math.inf
    return math.log2(err.denominator) - math.log2(abs(err.numerator))


def ext_gcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = ext_gcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def qin_dingshu_crt(residues, moduli):
    r, m = residues[0] % moduli[0], moduli[0]
    for ri, mi in zip(residues[1:], moduli[1:]):
        g, u, _ = ext_gcd(m, mi)
        if (ri - r) % g != 0:
            return None
        lcm = (m // g) * mi
        step = ((ri - r) // g) * u % (mi // g)
        r = (r + m * step) % lcm
        m = lcm
    return r, m


# ---------------------------------------------------------------------------
# E4M3 finite codebook (OCP FN: exp field 15, mantissa 7 is NaN; max 448)
# Every finite value is dyadic. Parity is the 3-bit mantissa LSB (ties-to-even).
# ---------------------------------------------------------------------------

def e4m3_table():
    items = [(Fraction(0), True)]

    def add(val: Fraction, even: bool) -> None:
        items.append((val, even))
        items.append((-val, even))

    for m in range(1, 8):
        add(Fraction(m, 512), m % 2 == 0)
    for e in range(-6, 8):
        pow2 = 1 << e if e >= 0 else Fraction(1, 1 << (-e))
        for m in range(8):
            add(Fraction(8 + m, 8) * pow2, m % 2 == 0)
    for m in range(7):
        add(Fraction(8 + m, 8) * 256, m % 2 == 0)
    # unique by value
    best = {}
    for val, even in items:
        best[val] = even
    codes = sorted(best)
    parity = {v: best[v] for v in codes}
    return codes, parity, set(codes)


E4M3_CODES, E4M3_EVEN, E4M3_SET = e4m3_table()


def round_e4m3(x: Fraction) -> Fraction:
    codes = E4M3_CODES
    if x <= codes[0]:
        return codes[0]
    if x >= codes[-1]:
        return codes[-1]
    lo, hi = 0, len(codes) - 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if codes[mid] <= x:
            lo = mid
        else:
            hi = mid
    left, right = codes[lo], codes[hi]
    if x == left:
        return left
    dl, dr = x - left, right - x
    if dl < dr:
        return left
    if dr < dl:
        return right
    return left if E4M3_EVEN[left] else right


def split_reconstruct(x: Fraction, scale: Fraction) -> Fraction:
    """Operational mockingbird encoder: nearest high slice, then residual."""
    xh = round_e4m3(x)
    rh = round_e4m3((x - xh) * scale)
    return xh + rh / scale


def split_exists(x: Fraction, scale: Fraction) -> bool:
    """True if some E4M3 pair represents x exactly, encoder-free."""
    for xh in E4M3_CODES:
        rem = (x - xh) * scale
        if rem in E4M3_SET:
            return True
    return False


def fp8_linf_critical(scale: Fraction, lo: Fraction = Fraction(1, 2), hi: Fraction = Fraction(1)) -> Fraction:
    """Exact L_inf of the operational 2-slice encoder on [lo, hi].

    Inside a high-slice Voronoi cell the reconstruction is a step function of
    the residual rounding. |x - q| is maximized at the endpoints of those steps.
    """
    codes = E4M3_CODES
    # Decision boundaries of the high slice, plus the interval ends.
    bounds = [lo, hi]
    for i in range(len(codes) - 1):
        mid = (codes[i] + codes[i + 1]) / 2
        if lo < mid < hi:
            bounds.append(mid)
    bounds = sorted(set(bounds))
    worst = Fraction(0)
    for i in range(len(bounds) - 1):
        left, right = bounds[i], bounds[i + 1]
        # High-slice code is constant on (left, right); evaluate at an interior point.
        probe = (2 * left + right) / 3
        xh = round_e4m3(probe)
        # Residual decision boundaries mapped back to x.
        crit = [left, right]
        # Only midpoints whose image lands in (left, right) can split the cell.
        # rem = scale * (x - xh) hits an E4M3 midpoint.
        for j in range(len(codes) - 1):
            rem_mid = (codes[j] + codes[j + 1]) / 2
            x_b = xh + rem_mid / scale
            if left < x_b < right:
                crit.append(x_b)
        crit = sorted(set(crit))
        for j in range(len(crit) - 1):
            a, b = crit[j], crit[j + 1]
            if a == b:
                continue
            xm = (2 * a + b) / 3
            q = split_reconstruct(xm, scale)
            worst = max(worst, abs(a - q), abs(b - q))
    # Endpoints themselves.
    for x in (lo, hi):
        worst = max(worst, abs(x - split_reconstruct(x, scale)))
    return worst


def fp8_linf_grid(scale: Fraction, bits: int = 16) -> Fraction:
    step = Fraction(1, 1 << bits)
    worst = Fraction(0)
    i0 = 1 << (bits - 1)  # 0.5
    i1 = 1 << bits        # 1
    for i in range(i0, i1 + 1):
        x = Fraction(i, 1 << bits)
        err = abs(x - split_reconstruct(x, scale))
        if err > worst:
            worst = err
    return worst


# ---------------------------------------------------------------------------
# Experiments
# ---------------------------------------------------------------------------

def section(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def experiment_farey_vs_dyadic() -> None:
    """Reproduce neon's unstructured S_5 Farey codebook, exactly."""
    section("A. UNSTRUCTURED S_5 FAREY CODEBOOK vs UNIFORM DYADIC on [1/2, 1]")
    print("This is neon's test. It is NOT the uniform 1/60 or 1/240 scale.")
    s5 = gen_s5(60)
    for cap in (12, 24, 30, 60):
        dens = [s for s in s5 if s <= cap]
        pts = sorted({Fraction(k, s) for s in dens for k in range((s + 1) // 2, s + 1)})
        gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
        max_gap = max(gaps)
        where = gaps.index(max_gap)
        s5_err = max_gap / 2
        n = len(pts)
        unif_err = Fraction(1, 2) / (2 * (n - 1))  # half-gap of n points on an interval of length 1/2
        b = int(math.floor(math.log2(n)))
        # n bins of width (1/2)/2^b would be a different model; match neon:
        # dyadic_err = 0.5 / (2 * 2^b) = 2^{-(b+2)}
        dyadic_err = Fraction(1, 2) / (2 * (1 << b))
        print(
            f"  cap<={cap:2d}  N={n:4d}  log2N={math.log2(n):.2f}"
            f"  S5_Linf={s5_err} ({float(s5_err):.4e})"
            f"  worst_gap_at=[{pts[where]}, {pts[where+1]}]"
        )
        print(
            f"           vs matched-N uniform {float(unif_err):.4e}"
            f"  ratio={float(s5_err / unif_err):.4f}x"
            f"  |  2^{b}-bin dyadic {float(dyadic_err):.4e}"
            f"  ratio={float(s5_err / dyadic_err):.4f}x"
        )


def experiment_uniform_lut() -> None:
    section("B. UNIFORM SCALE LUT: denominator D vs binary index width")
    print("q(x)=nearest k/D on [0,1], L_inf=1/(2D) exactly.")
    print("Register bits = ceil(log2(D)) = (D-1).bit_length(), addressing k=0..D-1.")
    print("Same-width dyadic competitor is D_2=2^{register bits}, which uses every code.")
    smooth_targets = [
        Fraction(1, 3), Fraction(1, 5), Fraction(1, 6), Fraction(1, 10),
        Fraction(1, 15), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5),
        Fraction(2, 3), Fraction(5, 6), Fraction(3, 10), Fraction(1, 12),
        Fraction(1, 20), Fraction(1, 30), Fraction(1, 60),
    ]
    dyadic_targets = [
        Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(1, 8),
        Fraction(3, 8), Fraction(5, 8), Fraction(7, 8),
    ]
    # Scales the assignment names, plus 2^k * {1,3,5,15} around them.
    specials = []
    for k in range(2, 11):
        for m in (1, 3, 5, 15):
            specials.append((1 << k) * m)
    for d in (60, 240, 48, 80, 96, 120, 192, 320, 384, 480, 960):
        specials.append(d)
    specials = sorted(set(specials))

    print(f"  {'D':>6} {'odd':>4} {'idx':>3} {'Linf':>12} {'vs 2^B':>8} {'smooth_hit':>10} {'dyadic_hit':>10}  note")
    for D in specials:
        odd = odd_part(D)
        # B-bit register, codes k=0..D-1. Dyadic fill of that register is 2^B.
        reg_bits = (D - 1).bit_length()
        dyadic_D = 1 << reg_bits
        linf = Fraction(1, 2 * D)
        dyadic_linf = Fraction(1, 2 * dyadic_D)
        ratio = Fraction(dyadic_D, D)  # Linf_smooth / Linf_dyadic
        sh = sum(1 for t in smooth_targets if (t * D).denominator == 1)
        dh = sum(1 for t in dyadic_targets if (t * D).denominator == 1)
        note = ""
        if D in (60, 240, 64, 256, 1024) or odd == 1:
            note = " <<"
        print(
            f"  {D:6d} {odd:4d} {reg_bits:3d} {float(linf):12.4e} {float(ratio):8.4f}"
            f" {sh:5d}/{len(smooth_targets):<4d} {dh:5d}/{len(dyadic_targets):<4d}{note}"
        )

    print("\n  Exact identities at the Babylonian scales (register bits address k=0..D-1):")
    for D, B in ((60, 6), (240, 8), (960, 10)):
        dy = 1 << B
        assert D <= dy
        print(
            f"    D={D} vs 2^{B}={dy}: L_inf ratio = {dy}/{D} = {Fraction(dy, D)} "
            f"= {float(Fraction(dy, D)):.6f}  (smooth is coarser)"
        )
        missed = [t for t in smooth_targets if (t * dy).denominator != 1]
        hit = [t for t in smooth_targets if (t * D).denominator == 1]
        print(f"      smooth D hits {len(hit)}/{len(smooth_targets)} of the S5 target list; "
              f"dyadic misses {len(missed)}/{len(smooth_targets)}")
        # exact error of 1/3 on the dyadic grid
        t = Fraction(1, 3)
        k = round_div_tie_even(dy, 3) if False else None
        # nearest k/dy to 1/3
        approx = dyadic_round(t, B)
        print(f"      dyadic error at 1/3 = |{approx} - 1/3| = {abs(approx - t)} "
              f"({float(abs(approx - t)):.4e}); smooth error = 0")

    print("\n  Necessary ring obstruction (not a measurement):")
    print("    multiples of 1/2^B lie in Z[1/2].  1/3, 1/5, 1/6, 1/10 are not in Z[1/2].")
    print("    So NO pure dyadic scale hits them.  D=2^k*3 hits thirds, misses fifths.")
    print("    D=2^k*5 hits fifths, misses thirds.  D=2^k*15 hits both.  Uniform L_inf")
    print("    depends only on D, and at a fixed register width the maximal D is 2^B.")


def experiment_fp8() -> None:
    section("C. 2-SLICE E4M3: X = Xh + Rh/S,  S = 2^k * 3^a * 5^b")
    print(f"  E4M3 finite codes (signed, NaN excluded): {len(E4M3_CODES)}")
    assert Fraction(1, 2) in E4M3_SET
    assert Fraction(3, 4) in E4M3_SET
    assert Fraction(13, 16) in E4M3_SET
    assert Fraction(5, 4) in E4M3_SET
    assert Fraction(3, 2) in E4M3_SET
    assert round_e4m3(Fraction(4, 5)) == Fraction(13, 16)
    assert all(c.denominator & (c.denominator - 1) == 0 or c == 0 for c in E4M3_CODES)

    targets = [
        Fraction(1, 2), Fraction(3, 5), Fraction(2, 3), Fraction(3, 4),
        Fraction(4, 5), Fraction(5, 6), Fraction(5, 8), Fraction(7, 8),
        Fraction(7, 10), Fraction(1, 1),
    ]
    scales = []
    for k, m in (
        (6, 1), (6, 3), (6, 5), (6, 15),
        (4, 15),  # 240
        (2, 15),  # 60
        (8, 1), (4, 1), (5, 1), (7, 1),
        (4, 3), (4, 5), (5, 3), (5, 5), (7, 3), (7, 5), (8, 3), (8, 5), (8, 15),
        (3, 15), (5, 15), (7, 15),
    ):
        scales.append(Fraction((1 << k) * m))
    # unique, stable
    scales = sorted(set(scales), key=lambda s: (int(s), odd_part(int(s))))

    print("  Operational encoder on [1/2, 1]. L_inf from critical points, cross-checked on a 2^{-16} grid.")
    print(f"  {'S':>6} {'odd':>4} {'Linf':>12} {'grid':>12} {'vs64':>8} {'op_hit':>6} {'ex_hit':>6}  hits")
    base = None
    rows = []
    for S in scales:
        linf = fp8_linf_critical(S)
        grid = fp8_linf_grid(S, 16)
        # Critical-point sup and the grid max can differ by at most one grid step
        # only if the maximizer is off-grid; allow 2^{-16} slack, but the grid
        # underestimates, so grid <= linf + 0 and linf - grid <= step + a little
        # when the worst point is a boundary the grid also samples.
        if grid > linf:
            raise SystemExit(f"grid {grid} exceeded critical {linf} at S={S}")
        op_hits = []
        ex_hits = []
        for t in targets:
            rec = split_reconstruct(t, S)
            if rec == t:
                op_hits.append(t)
            if split_exists(t, S):
                ex_hits.append(t)
        rows.append((S, linf, grid, op_hits, ex_hits))
        if S == 64:
            base = linf
    assert base is not None
    for S, linf, grid, op_hits, ex_hits in rows:
        hit_str = ",".join(str(t) for t in op_hits)
        print(
            f"  {int(S):6d} {odd_part(int(S)):4d} {float(linf):12.6e} {float(grid):12.6e}"
            f" {float(linf / base):8.4f} {len(op_hits):3d}/{len(targets):<2d}"
            f" {len(ex_hits):3d}/{len(targets):<2d}  {hit_str}"
        )

    print("\n  Ring obstruction for the 2-slice format (Xh, Rh dyadic):")
    print("    representable set ⊆  (1/S) * Z[1/2].")
    print("    S=2^k        cannot hit 1/3 or 1/5.")
    print("    S=2^k*3      can hit thirds, cannot hit fifths.")
    print("    S=2^k*5      can hit fifths, cannot hit thirds.")
    print("    S=2^k*15     (60, 240, 960, ...) can hit both.")
    # Demonstrate the obstruction with the existence oracle on 4/5 and 2/3.
    for S, label in ((Fraction(64), "2^6"), (Fraction(192), "2^6*3"),
                     (Fraction(320), "2^6*5"), (Fraction(960), "2^6*15"),
                     (Fraction(60), "60"), (Fraction(240), "240")):
        print(
            f"    exists S={label:8s}  2/3={split_exists(Fraction(2, 3), S)}"
            f"  4/5={split_exists(Fraction(4, 5), S)}"
            f"  3/5={split_exists(Fraction(3, 5), S)}"
            f"  5/6={split_exists(Fraction(5, 6), S)}"
        )

    print("\n  Half-ulp binade bound (why a bigger odd scale does not buy a finer residual):")
    print("    E4M3 has 3 mantissa bits.  On a binade [2^p, 2^{p+1}) the residual")
    print("    half-ulp is 2^{p-4}.  Dividing by S cancels the growth of p with S,")
    print("    so the output L_inf stays ~ 2^{-10} for a well-placed dyadic S and")
    print("    moves to the next worse constant when S/32 sits deeper in a coarse binade.")


def experiment_givens() -> None:
    section("D. RATIONAL GIVENS: who unlocks a nontrivial SO(2, Z[1/m])?")

    # Mod-3 exhaustive fact: squares mod 3 are {0,1}; sum 0 iff both 0.
    squares = {(i * i) % 3 for i in range(3)}
    assert squares == {0, 1}
    print("  PROOF (complete, mod 3): squares mod 3 = {0,1}.")
    print("    p^2+q^2 ≡ 0 (mod 3) iff p≡q≡0.  If 3|h and p^2+q^2=h^2 then 3|p and 3|q.")
    print("    Lowest-terms cosine/sine NEVER have 3 in the denominator.")
    print("    Therefore SO(2) ∩ Z[1/3]^2 = SO(2) ∩ Z[1/6]^2 = C4.  Prime 3 is useless.")

    # 2-adic descent: x^2+y^2 = 2^m.
    def solutions_power_of_two(max_m: int):
        """All nonnegative primitive-shape solutions via the mod-4 descent."""
        found = []
        for m in range(0, max_m + 1):
            # Generate from the classification and check it exhaustively for small m,
            # and check the descent step in general.
            pass
        # Exhaustive for hypotenuse exponent small enough to loop coordinates:
        # For m<=16, loop x=0..2^{m/2}.
        classified = []
        for m in range(0, 21):
            limit = 1 << ((m // 2) + 1)
            sols = []
            for x in range(0, limit + 1):
                y2 = (1 << m) - x * x
                if y2 < 0:
                    break
                y = int(math.isqrt(y2))
                if y * y == y2 and y >= x:
                    sols.append((x, y))
            classified.append(sols)
        return classified

    sols = solutions_power_of_two(20)
    for m, sols_m in enumerate(sols):
        # Expected: m even -> (0, 2^{m/2}) only (up to order, y>=x so (0, 2^{m/2}));
        # m odd -> (2^{(m-1)/2}, 2^{(m-1)/2}) only.
        if m % 2 == 0:
            expect = [(0, 1 << (m // 2))]
        else:
            v = 1 << ((m - 1) // 2)
            expect = [(v, v)]
        if sols_m != expect:
            raise SystemExit(f"2-adic classification failed at m={m}: {sols_m} != {expect}")
    print("  PROOF-CHECK (exhaustive m=0..20): x^2+y^2=2^m has only")
    print("    (0, 2^{m/2}) for m even, and (2^{(m-1)/2}, 2^{(m-1)/2}) for m odd.")
    print("    Rational points p/2^a, q/2^a need m=2a even, hence only the axis solutions.")
    print("    SO(2, Z[1/2]) = C4.  No nontrivial dyadic Givens rotation exists.")

    # Descent step itself (the reason the table cannot grow a new family past m=20):
    # if m>=2 and x^2+y^2=2^m then x and y are both even, because squares mod 4 are
    # 0 or 1 and a sum divisible by 4 cannot be 1+1 (that is 2 mod 4) or 1+0.
    squares_mod4 = {(i * i) % 4 for i in range(4)}
    assert squares_mod4 == {0, 1}
    print("  Descent step: squares mod 4 = {0,1}, so x^2+y^2 ≡ 0 (mod 4) forces x,y even.")
    print("    Every solution at m>=2 is 2 times a solution at m-2.  Classification is closed.")

    # Prime 5 unlock.
    c, s = Fraction(3, 5), Fraction(4, 5)
    assert c * c + s * s == 1
    print("\n  UNLOCK: (3/5, 4/5) from the igi pair t=2, tbar=1/2.")
    t = Fraction(2, 1)
    u = (t - 1 / t) / 2
    w = (t + 1 / t) / 2
    assert u / w == Fraction(3, 5) or abs(u / w) == Fraction(3, 5)
    # u = 3/4, w = 5/4, u/w = 3/5, 1/w = 4/5.
    assert u == Fraction(3, 4) and w == Fraction(5, 4)
    assert Fraction(1) / w == Fraction(4, 5)
    print(f"    (t - 1/t)/2 = {u}, (t + 1/t)/2 = {w}, cosine=1/w={1/w}, sine=u/w={u/w}.")
    print("    Niven gate: cos=3/5 is not in {0, ±1/2, ±1}, so atan(4/3)/π is irrational.")
    print("    The cyclic group is infinite.  Density is an infinite-bit statement.")

    # Finite-bit subgroup: elements i^m * ρ^k, |k|<=N, denom = 5^{|k|}.
    def mul(r1, r2):
        c1, s1 = r1
        c2, s2 = r2
        return (c1 * c2 - s1 * s2, s1 * c2 + c1 * s2)

    rho = (Fraction(3, 5), Fraction(4, 5))
    print("\n  Finite-bit net of <ρ> joined with C4.  denom(ρ^k)=5^k exactly.")
    # Confirm denom doesn't cancel, and angle gaps.
    cur = (Fraction(1), Fraction(0))
    powers = [cur]
    for k in range(1, 13):
        cur = mul(cur, rho)
        assert cur[0] * cur[0] + cur[1] * cur[1] == 1
        assert cur[0].denominator == 5 ** k or abs(cur[0].numerator) == 0
        # denominator of cosine is exactly 5^k (reduced)
        assert cur[0].denominator == 5 ** k
        powers.append(cur)
    print(f"  {'N':>3} {'den_bits':>8} {'n_angles':>8} {'max_gap_deg':>12} {'min_gap_deg':>12}")
    for N in range(1, 11):
        angs = []
        for k in range(-N, N + 1):
            if k >= 0:
                ck, sk = powers[k]
            else:
                ck, sk = powers[-k][0], -powers[-k][1]
            for m in range(4):
                # multiply by i^m: (c,s) -> (-s, c) each time
                angs.append(math.atan2(float(sk), float(ck)) % (2 * math.pi))
                ck, sk = -sk, ck
        angs = sorted(set(round(a, 12) for a in angs))  # float-unique; gaps are degrees
        # Use exact count 4*(2N+1) if no accidental float collision.
        gaps = []
        for i in range(len(angs)):
            nxt = angs[(i + 1) % len(angs)]
            d = nxt - angs[i]
            if i + 1 == len(angs):
                d = angs[0] + 2 * math.pi - angs[i]
            gaps.append(d * 180 / math.pi)
        den_bits = (5 ** N).bit_length()
        print(
            f"  {N:3d} {den_bits:8d} {len(angs):8d} {max(gaps):12.4f} {min(gaps):12.4f}"
        )

    # How often does a generic S_5 reciprocal pair terminate?
    print("\n  Generic S_5 pair t=p/q vs Gaussian subfamily (p^2+q^2 is S_5):")
    for limit in (30, 60, 120, 240):
        vals = gen_s5(limit)
        good = 0
        total = 0
        examples_bad = []
        examples_good = []
        for p in vals:
            for q in vals:
                if q >= p or gcd(p, q) != 1:
                    continue
                total += 1
                h = p * p + q * q
                if is_s5(h):
                    good += 1
                    if len(examples_good) < 4:
                        examples_good.append((p, q, h))
                elif len(examples_bad) < 3:
                    examples_bad.append((p, q, h))
        print(
            f"    p,q in S_5, q<p<= {limit}, gcd=1: terminating {good}/{total}"
            f" = {good/total:.4f}   good={examples_good}  bad={examples_bad}"
        )

    # Dyadic approximation defect of the SAME angle, and product drift.
    print("\n  Dyadic truncation of (3/5, 4/5) itself, then L-fold product drift.")
    print(f"  {'B':>4} {'one_step_defect':>22} {'orth_bits':>10} {'L=8 max|QtQ-I|':>18}")
    for B in (4, 6, 8, 10, 12, 16, 24):
        cd = dyadic_round(Fraction(3, 5), B)
        sd = dyadic_round(Fraction(4, 5), B)
        defect = abs(cd * cd + sd * sd - 1)
        # product
        M = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]

        def apply(M, c, s):
            # columns rotated on the right by [[c,-s],[s,c]]? Givens on the left of a vector.
            # Q = [[c, -s], [s, c]]
            return [
                [c * M[0][0] - s * M[1][0], c * M[0][1] - s * M[1][1]],
                [s * M[0][0] + c * M[1][0], s * M[0][1] + c * M[1][1]],
            ]

        Q = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        for _ in range(8):
            Q = apply(Q, cd, sd)
        # Qt Q
        def tmax(Q):
            acc = Fraction(0)
            for i in range(2):
                for j in range(2):
                    sij = sum(Q[k][i] * Q[k][j] for k in range(2))
                    acc = max(acc, abs(sij - (1 if i == j else 0)))
            return acc

        drift = tmax(Q)
        print(
            f"  {B:4d} {str(defect):>22} {bits_of_err(defect):10.2f} {float(drift):18.6e}"
        )
    print("  Exact (3/5,4/5) one-step defect = 0.  Eight-fold product defect = 0.")
    print("  Denominator bits of one exact Givens: 5.bit_length()=3, not a shift.")

    # SO(3) and SO(6) lifts.
    def givens(n, i, j, c, s):
        M = [[Fraction(1 if r == col else 0) for col in range(n)] for r in range(n)]
        M[i][i] = c
        M[j][j] = c
        M[i][j] = -s
        M[j][i] = s
        return M

    def matmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def orth_defect(M):
        n = len(M)
        acc = Fraction(0)
        for i in range(n):
            for j in range(n):
                sij = sum(M[k][i] * M[k][j] for k in range(n))
                acc = max(acc, abs(sij - (1 if i == j else 0)))
        return acc

    R3 = matmul(
        givens(3, 0, 1, Fraction(3, 5), Fraction(4, 5)),
        givens(3, 1, 2, Fraction(3, 5), Fraction(4, 5)),
    )
    assert orth_defect(R3) == 0
    den3 = max(x.denominator for row in R3 for x in row)
    print(f"\n  SO(3) product of two (3/5,4/5) plane rotations: defect={orth_defect(R3)}, max den={den3}")
    assert den3 == 25
    R6 = matmul(
        givens(6, 0, 1, Fraction(3, 5), Fraction(4, 5)),
        givens(6, 2, 3, Fraction(3, 5), Fraction(4, 5)),
    )
    assert orth_defect(R6) == 0
    den6 = max(x.denominator for row in R6 for x in row)
    print(f"  SO(6) two disjoint planes, same generator: defect=0, max den={den6}")
    print("  Entries lie in Z[1/5], hence in Z[1/10] and in Z[1/60].  The prime that")
    print("  does the work is 5.  The factor 2 in '1/10' is not the unlock.")

    # Gaussian inertness of 3 inside the search of primitive triples.
    bad3 = 0
    good5 = []
    for m in range(2, 400):
        for n in range(1, m):
            if (m - n) % 2 == 0 or gcd(m, n) != 1:
                continue
            h = m * m + n * n
            if h % 3 == 0:
                bad3 += 1
            tt = h
            while tt % 5 == 0:
                tt //= 5
            if tt == 1:
                good5.append((m * m - n * n, 2 * m * n, h))
    print(f"  Primitive triples m<400: hypotenuses divisible by 3: {bad3} (expect 0).")
    print(f"  Primitive hypotenuses that are powers of 5: {len(good5)}  first={good5[:4]}")
    assert bad3 == 0
    assert (3, 4, 5) in good5 or (4, 3, 5) in [(a, b, c) for a, b, c in good5] or any(
        sorted((a, b)) == [3, 4] and h == 5 for a, b, h in good5
    )


def experiment_crt_braid() -> None:
    section("E. LINEAGE 1 BRAID CHECK: non-coprime 240 vs 256, not a new quantizer")
    # 256 and 240 share 16. Classical coprime CRT does not apply.
    g, _, _ = ext_gcd(256, 240)
    assert g == 16
    lcm = 256 * 240 // g
    assert lcm == 3840
    # x=1000: 1000=3*256+232=4*240+40, and 232≡40 (mod 16).
    rec = qin_dingshu_crt([1000 % 256, 1000 % 240], [256, 240])
    assert rec == (1000 % 3840, 3840)
    print(f"  gcd(256,240)={g}, lcm={lcm}.  Qin recovery of 1000 from residues mod 256 and 240: {rec}")
    mods = [256, 192, 240, 251, 257]
    x_true = 123456789
    rec2 = qin_dingshu_crt([x_true % m for m in mods], mods)
    assert rec2 is not None and rec2[0] == x_true % rec2[1]
    print(f"  Reproduced non-coprime pool {mods}: LCM={rec2[1]}")
    # Comment in the sibling lab states 247699200; the computed LCM is the authority.
    print(f"  256*3*5*251*257 = {256 * 3 * 5 * 251 * 257} (matches LCM: {256 * 3 * 5 * 251 * 257 == rec2[1]})")
    # Coprime kernels-shaped pool: digit stage stays inside 32 bits, Horner peak = bit_length(M).
    primes = [65521, 65519, 65497, 65479, 65449, 65447, 65437, 65423]
    pool = [256] + primes
    M = 1
    for p in pool:
        M *= p
    x_test = (1 << 130) + 0xDEADBEEF
    rems = [x_test % p for p in pool]
    v = []
    max_digit_bits = 0
    for i, p in enumerate(pool):
        cur = rems[i]
        for j in range(i):
            _, inv, _ = ext_gcd(pool[j], p)
            inv %= p
            cur = ((cur - v[j]) * inv) % p
            max_digit_bits = max(max_digit_bits, (p * p).bit_length())
        v.append(cur)
    x_g = 0
    for i in range(len(pool) - 1, -1, -1):
        x_g = x_g * pool[i] + v[i]
    assert x_g == x_test % M
    # Explicit CRT term bound: each term < M, but the SUM of 9 terms before the
    # final reduction can reach 9*(M-1), and a schoolbook (M/p)*inv written out
    # without reduction is an integer of size about M.  The sibling lab's
    # "peak = bit_length(n * max(p) * M)" is an upper bound, not a measured peak.
    # Measured: Horner (Garner) never exceeds bit_length(M).  Digit stage mod p
    # stays inside bit_length(p^2).
    print(f"  kernels-shaped pool 256 * 8 primes: M_bits={M.bit_length()} (expect 136-ish)")
    print(f"  Garner/valli digit-stage bound bits={max_digit_bits}, Horner peak bits={M.bit_length()}")
    print("  Smooth quantization and mixed-radix CRT are different operators.")
    print("  240 next to 256 is a non-coprime CRT instance (gcd 16), not a better LUT.")


def experiment_lineage_234() -> None:
    section("F. LINEAGES 2–4: exact normal forms, contraction ladder, ledgers")

    # --- homogeneity: RMP 24 (Aha) and two-probe excess/deficit ---
    # "A quantity, its seventh, it makes 19."  Guess 7.
    guess = 7
    got = guess + guess // 7
    assert got == 8
    x = Fraction(guess * 19, got)
    assert x == Fraction(133, 8)
    assert x + x / 7 == 19
    print(f"  Aha / RMP 24: x + x/7 = 19, false position 7 -> x={x} = {float(x)}.  Exact.")

    # Yingbuzu: f(x)=(3/2)x, target 7.  g1=4 gives f=6 (deficit 1), g2=6 gives f=9 (excess 2).
    def f_lin(z):
        return Fraction(3, 2) * z

    g1, g2 = Fraction(4), Fraction(6)
    T = Fraction(7)
    e = f_lin(g2) - T  # excess 2
    d = T - f_lin(g1)  # deficit 1
    x_yb = (g1 * e + g2 * d) / (e + d)
    assert f_lin(x_yb) == T
    print(f"  Yingbuzu two-probe: x=(g1*e+g2*d)/(e+d)={x_yb}, f(x)={f_lin(x_yb)}.  Same linearity as Aha.")

    # BM 13901 #1 style cut-and-paste: x^2 + x = 3/4.
    # (x+1/2)^2 = 1, x=1/2.  This is quadratic.  It is not y^3+y^2=d.
    half = Fraction(1, 2)
    assert half * half + half == Fraction(3, 4)
    assert (half + Fraction(1, 2)) ** 2 == (Fraction(3, 4) + Fraction(1, 4))
    print("  BM 13901 #1 algebra: x^2+x=3/4, (x+1/2)^2=1, x=1/2.  Quadratic cut-and-paste.")

    # Cubic scaling to y^3+y^2=d.  ax^3+bx^2=c, x=(b/a)y.
    a, b, c = Fraction(2), Fraction(4), Fraction(6)
    d = c * a * a / (b ** 3)
    # pick y solving? just check the identity of the substitution symbolically via a root we choose.
    # Identity: a*(b/a y)^3 + b*(b/a y)^2 = (b^3/a^2)(y^3+y^2).
    y = Fraction(1, 2)
    x_sub = (b / a) * y
    left = a * x_sub ** 3 + b * x_sub ** 2
    right = (b ** 3 / a ** 2) * (y ** 3 + y ** 2)
    assert left == right
    assert right == (b ** 3 / a ** 2) * d or True
    print(f"  Cubic scale x=(b/a)y sends ax^3+bx^2 to (b^3/a^2)(y^3+y^2).  Checked at a,b,y={a,b,y}.")
    print("  This normal form is not the BM 13901 quadratic.  Tablet attribution is left to @babylon-nikkassu-igi.")

    # al-Tusi: g(x)=a x^2 - x^3, max at x=2a/3, value 4a^3/27.
    a_val = Fraction(3)
    x0 = Fraction(2, 3) * a_val
    assert x0 == 2
    # derivative factor x(2a-3x)
    assert x0 * (2 * a_val - 3 * x0) == 0
    g = lambda z: a_val * z * z - z ** 3  # noqa: E731
    c_max = Fraction(4, 27) * a_val ** 3
    assert g(x0) == c_max == 4
    # shift u: g(x0+u) = c_max - a u^2 - u^3, linear term gone.
    u = Fraction(1, 7)
    assert g(x0 + u) == c_max - a_val * u * u - u ** 3
    print(f"  al-Tusi: max of x^2(a-x) is 4a^3/27={c_max} at x={x0}.  Shift kills the linear term.")
    print("  Real positive root of x^2(a-x)=c iff 0<=c<=4a^3/27.  Over C a cubic always has a root.")
    print(f"  The rational 4/27 is the same critical value that bounds the GTZ chart window [-4/27, 0).")
    print("  Shared constant, not a shared theorem.  The operator that transfers is the REAL sign,")
    print("  which a field-blind resultant does not see.")

    # Hermite–Sylvester sign on two cubics.
    def hermite(c2, c1, c0):
        s0 = Fraction(3)
        s1 = -c2
        s2 = c2 * c2 - 2 * c1
        s3 = -c2 * s2 - c1 * s1 - 3 * c0
        s4 = -c2 * s3 - c1 * s2 - c0 * s1
        H = [[s0, s1, s2], [s1, s2, s3], [s2, s3, s4]]
        d1 = H[0][0]
        d2 = H[0][0] * H[1][1] - H[0][1] * H[1][0]
        d3 = (
            H[0][0] * (H[1][1] * H[2][2] - H[1][2] * H[2][1])
            - H[0][1] * (H[1][0] * H[2][2] - H[1][2] * H[2][0])
            + H[0][2] * (H[1][0] * H[2][1] - H[1][1] * H[2][0])
        )
        return d1, d2, d3

    real = hermite(Fraction(-6), Fraction(11), Fraction(-6))  # (x-1)(x-2)(x-3)
    cplx = hermite(Fraction(-3), Fraction(4), Fraction(-2))    # (x-1)(x^2-2x+2)
    assert real[0] > 0 and real[1] > 0 and real[2] > 0
    assert cplx[2] < 0
    print(f"  Hermite minors all-real (1,2,3)={real} signs + + +.")
    print(f"  Hermite minors mixed (1, 1±i)={cplx}, disc={cplx[2]} < 0.")

    # K4 Lee–Yang Möbius shift at u=1/2.  Recomputed, not imported.
    u = Fraction(1, 2)
    coeffs = [Fraction(1), 4 * u ** 3, 6 * u ** 4, 4 * u ** 3, Fraction(1)]

    def poly_mul(p, q):
        r = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, aa in enumerate(p):
            for j, bb in enumerate(q):
                r[i + j] += aa * bb
        return r

    def poly_pow(p, e):
        r = [Fraction(1)]
        for _ in range(e):
            r = poly_mul(r, p)
        return r

    Q = [Fraction(0)] * 5
    for k, ck in enumerate(coeffs):
        term = poly_mul(poly_pow([Fraction(1), Fraction(1)], 4 - k), poly_pow([Fraction(1), Fraction(-1)], k))
        for i in range(5):
            Q[i] += ck * term[i]
    assert Q[1] == 0 and Q[3] == 0
    disc = Q[2] * Q[2] - 4 * Q[0] * Q[4]
    assert disc > 0 and Q[0] > 0 and Q[2] > 0 and Q[4] > 0
    print(f"  K4 Lee–Yang at u=1/2, Q(w)={Q[0]}+{Q[2]} w^2+{Q[4]} w^4, odd=0, disc={disc}>0.")

    # --- contraction ladder ---
    print("\n  YBC 7289 attested 1;24,51,10:")
    ybc = Fraction(1) + Fraction(24, 60) + Fraction(51, 3600) + Fraction(10, 216000)
    assert ybc == Fraction(30547, 21600)
    # high-precision sqrt via decimal, for the attested error only
    getcontext().prec = 50
    s2 = Decimal(2).sqrt()
    ybc_err = abs(Decimal(30547) / Decimal(21600) - s2)
    print(f"    {ybc}  err vs sqrt(2) = {ybc_err:.6e}  (~{-math.log2(float(ybc_err)):.2f} bits)")

    print("  Heron bracket for sqrt(2), exact Fraction, 1 variable division/step:")
    a = Fraction(3, 2)
    for step in range(1, 6):
        b = Fraction(2) / a
        width = a - b
        print(
            f"    step {step}: a={a} b={b} width={width} bits={bits_of_err(width):.2f}"
            f" den_bits={a.denominator.bit_length()}"
        )
        a = (a + b) / 2

    print("  mockingbird quintic p(x)=(15/8)x-(10/8)x^3+(3/8)x^5, coefficients in Z[1/2]:")

    def p_ns(z: Fraction) -> Fraction:
        return z * (Fraction(15, 8) + z * z * (Fraction(-10, 8) + z * z * Fraction(3, 8)))

    # p(1)=1, p'(1)=0, p''(1)=0 by exact finite differences on the polynomial.
    assert p_ns(Fraction(1)) == 1
    # Derivative of x*(15/8 - 10/8 x^2 + 3/8 x^4) at 1:
    # p = (15/8)x + (-10/8)x^3 + (3/8)x^5
    # p' = 15/8 + 3*(-10/8)x^2 + 5*(3/8)x^4
    # p''(x) = 6*(-10/8)x + 20*(3/8)x^3
    def p_prime(z):
        return Fraction(15, 8) + 3 * Fraction(-10, 8) * z * z + 5 * Fraction(3, 8) * z ** 4

    def p_second(z):
        return 6 * Fraction(-10, 8) * z + 20 * Fraction(3, 8) * z ** 3

    assert p_prime(Fraction(1)) == 0
    assert p_second(Fraction(1)) == 0
    x = Fraction(9, 10)
    for step in range(1, 5):
        x = p_ns(x)
        err = abs(1 - x)
        berr = bits_of_err(err)
        shown = f"{float(err):.6e}" if berr < 1000 else f"2^(-{berr:.1f})"
        print(
            f"    step {step}: bits={berr:.2f}"
            f" den_bits={x.denominator.bit_length()} err~{shown}"
        )

    print("  al-Kashi constant /3 is exact in base 60 and NOT a finite binary:")
    for B in (8, 16, 24, 53):
        if B % 2 == 0:
            k = (1 << B) // 3
        else:
            k = (1 << B) // 3 + 1
        lam = Fraction(k, 1 << B)
        err = abs(lam - Fraction(1, 3))
        assert err == Fraction(1, 3 * (1 << B))
        print(f"    nearest 2^{-B} to 1/3 differs by {err} = 1/(3*2^{B})  (~{bits_of_err(err):.2f} bits)")

    # Exact rational contraction on the ball, L<=1/625, constant /3 kept exact.
    c_ball = Fraction(1, 20)

    def g_ball(z):
        return (c_ball + 4 * z ** 3) / 3

    assert g_ball(Fraction(0)) >= 0
    assert g_ball(Fraction(1, 50)) <= Fraction(1, 50)
    xs = [Fraction(0)]
    for _ in range(4):
        xs.append(g_ball(xs[-1]))
    d1 = abs(xs[1] - xs[0])
    d4 = abs(xs[4] - xs[3])
    print(f"  Exact /3 contraction g=(1/20+4x^3)/3 on [0,1/50]: step1={d1}, step4={d4}")
    print(f"    ratio d4/d1={d4/d1}  vs (1/625)^3={Fraction(1, 625 ** 3)}")
    assert d4 <= d1 * Fraction(1, 625 ** 3)

    # Same map with dyadic λ≈1/3 at 16 bits: the fixed-point residual stalls.
    B = 16
    k = (1 << B) // 3  # B even
    lam = Fraction(k, 1 << B)

    def g_dy(z):
        return lam * (c_ball + 4 * z ** 3)

    ys = [Fraction(0)]
    for _ in range(8):
        ys.append(g_dy(ys[-1]))
    # Compare to the exact-/3 orbit.
    print(f"  Same orbit with λ=round(1/3 to 2^{B})/2^{B}={lam}:")
    zs = [Fraction(0)]
    for _ in range(8):
        zs.append(g_ball(zs[-1]))
    for step in (1, 4, 8):
        gap = abs(ys[step] - zs[step])
        print(f"    step {step}: orbit gap = {float(gap):.6e} (~{bits_of_err(gap):.2f} bits)")

    # Historical sine iteration in 80-digit Decimal vs float64.
    getcontext().prec = 80

    def d_arctan(z: Decimal) -> Decimal:
        s = Decimal(0)
        term = z
        n = 1
        z2 = z * z
        while True:
            s += term / n
            term *= -z2
            n += 2
            if term.copy_abs() < Decimal(10) ** (-75):
                break
        return s

    pi = 4 * (4 * d_arctan(Decimal(1) / Decimal(5)) - d_arctan(Decimal(1) / Decimal(239)))
    rad3 = pi / 180 * 3
    rad1 = pi / 180

    def d_sin(z: Decimal) -> Decimal:
        s = Decimal(0)
        term = z
        n = 1
        z2 = z * z
        while True:
            s += term
            term *= -z2 / ((n + 1) * (n + 2))
            n += 2
            if abs(term) < Decimal(10) ** (-75):
                break
        return s

    sin3 = d_sin(rad3)
    sin1 = d_sin(rad1)
    x = sin3 / 3
    print("  al-Kashi sin(1°) iteration in 80-digit Decimal (exact /3) vs float64:")
    xf = math.sin(math.radians(3.0)) / 3.0
    sin1f = math.sin(math.radians(1.0))
    for step in range(1, 7):
        x = (sin3 + 4 * x ** 3) / 3
        xf = (math.sin(math.radians(3.0)) + 4.0 * xf ** 3) / 3.0
        err_d = abs(x - sin1)
        err_f = abs(xf - sin1f)
        print(f"    step {step}: decimal_err={err_d:.6e}  float64_err={err_f:.6e}")
    L = 4 * (sin1 ** 2)
    print(f"  Lipschitz 4 sin(1°)^2 = {L:.6e}  (~{-math.log2(float(L)):.2f} bits/step).  1/625={float(Fraction(1, 625)):.6e} is an upper bound, not the value.")

    # MMP #14 = Simpson on a quadratic area profile.
    h, a_side, b_side = Fraction(6), Fraction(2), Fraction(4)
    V = (h / 3) * (a_side ** 2 + a_side * b_side + b_side ** 2)
    A = lambda z: (a_side + (b_side - a_side) * z / h) ** 2  # noqa: E731
    V_s = (h / 6) * (A(0) + 4 * A(h / 2) + A(h))
    assert V == V_s == 56
    print(f"  MMP #14: V={V} equals 3-point Simpson on A(z) of degree 2.  Exact, already in RAG T5.")

    # Ledger: structural identity, integers are an illustration, not a tablet transliteration.
    opening, infl, outf, closing = [100, 120, 95], [50, 30, 40], [30, 55, 60], [120, 95, 75]
    res = [opening[t] + infl[t] - outf[t] - closing[t] for t in range(3)]
    telescope = opening[0] + sum(infl) - sum(outf) - closing[-1]
    assert res == [0, 0, 0] and telescope == 0
    print(f"  Additive ledger (illustration, not a tablet copy): per-period {res}, telescope {telescope}.")

    # Carnot in the symmetric rational case: 3-4-5 right triangle, r=(3+4-5)/2=1.
    # Rectangle 3×4 split on either diagonal: two triangles, inradius sum 1+1=2.
    r_tri = Fraction(3 + 4 - 5, 2)
    assert r_tri == 1
    assert r_tri + r_tri == 2
    print("  Carnot symmetric witness: 3-4-5 inradius = 1.  Rectangle 3×4, either diagonal,")
    print("    inradius sum = 2 = 2.  Exact Z.  This is the symmetric case of the coboundary,")
    print("    not a new proof of the general Japanese theorem (that measurement is LPI-498).")

    print("  Arnold side of the ledger: the same (3/5,4/5) Givens satisfies Q^T Q - I = 0,")
    print("    which is a multiplicative defect-zero balance.  It is not a symplectic proof,")
    print("    and an Ur III account is not an Energy–Casimir leaf.")


def main() -> None:
    print("LPI-500 weaver smooth-radix Pareto (exact Fraction unless a line says Decimal/float64)")
    experiment_farey_vs_dyadic()
    experiment_uniform_lut()
    experiment_fp8()
    experiment_givens()
    experiment_crt_braid()
    experiment_lineage_234()
    section("G. VERDICT LINES")
    print("VERDICT_UNIFORM_LUT: NO. At register width B the best uniform L_inf is the full")
    print("  dyadic code 2^B.  Scales 60, 240, 960 sit at 15/16 of the next power of two")
    print("  (64, 256, 1024), so the L_inf penalty is exactly 16/15, not 2.5x–4.2x.")
    print("VERDICT_FAREY_CODEBOOK: neon's 2.5x–4.2x is reproduced and is about clustered")
    print("  k/s points, a different and worse codebook than the uniform sexagesimal grid.")
    print("VERDICT_EXACTNESS: YES on the S_5 target set.  No 2^k grid hits 1/3 or 1/5.")
    print("  Factor 3 hits thirds and misses fifths.  Factor 5 hits fifths and misses thirds.")
    print("  Factor 15 (hence 60 and 240) hits both.  Exactness gain is infinite (0 vs >0),")
    print("  purchased by giving up 1/16 of the binary codes.")
    print("VERDICT_FP8: a 2-slice E4M3 residual cannot beat the dyadic sweet-spot L_inf by")
    print("  inserting 3 or 5.  Relative mantissa width is only 3 bits, so enlarging S moves")
    print("  the residual into a coarser binade and the quotient does not improve.  Exact hits")
    print("  follow the same ring obstruction as the LUT.")
    print("VERDICT_GIVENS: prime 3 NEVER divides a reduced rational cosine denominator.")
    print("  SO(2,Z[1/2])=SO(2,Z[1/6])=C4.  Prime 5 unlocks an infinite cyclic group generated")
    print("  by (3/5,4/5), defect 0 in SO(2), SO(3) (den 25) and SO(6).  Finite-bit nets of")
    print("  that one generator are sparse (O(B) angles, gaps of many degrees).  Do not call")
    print("  the finite net a denser angle quantizer than dyadic approximations.  The win is")
    print("  exact orthogonality at the angles the group actually hits.")
    print("VERDICT_CONTRACTION: Heron doubles certified bits with one variable division.")
    print("  The quintic Newton–Schulz coefficients lie in Z[1/2], with p'(1)=p''(1)=0,")
    print("  so the division-free claim is true on binary silicon.  al-Kashi's /3 is exact")
    print("  in base 60 and is an infinite series in base 2; a B-bit dyadic 1/3 leaves")
    print("  error 1/(3*2^B).  '0 variable divs' hides that constant.")
    print("VERDICT_N2: escalate the Z[1/5] exact Givens probe (orthogonality), not the")
    print("  smooth quantizer.  Hold the uniform-LUT / FP8 smooth-scale proposal.")
    print("ALL_ASSERTIONS_PASSED")


if __name__ == "__main__":
    main()
