#!/usr/bin/env python3
"""Exact U-1 audit: post-order tree memory and on-the-fly port defect.

R4, 3-mode. Exact checks use only int and fractions.Fraction.
No float literal, no math import, no binary64 rounding.
"""

import hashlib
from fractions import Fraction


def check(label, cond):
    if cond is not True:
        raise SystemExit("FAIL " + label)
    if type(cond) is not bool:
        raise SystemExit("FAIL non-bool " + label)


def mat_eq(a, b):
    return all(a[i][j] == b[i][j] for i in range(3) for j in range(3))


def mat_add(a, b):
    return tuple(tuple(a[i][j] + b[i][j] for j in range(3)) for i in range(3))


def mat_scale(s, a):
    return tuple(tuple(s * a[i][j] for j in range(3)) for i in range(3))


def mat_sub(a, b):
    return mat_add(a, mat_scale(Fraction(-1), b))


def eye():
    z = Fraction(0)
    o = Fraction(1)
    return ((o, z, z), (z, o, z), (z, z, o))


def zeros():
    z = Fraction(0)
    return ((z, z, z), (z, z, z), (z, z, z))


def quad(a, x):
    s = Fraction(0)
    for i in range(3):
        for j in range(3):
            s += x[i] * a[i][j] * x[j]
    return s


def norm2(x):
    return x[0] * x[0] + x[1] * x[1] + x[2] * x[2]


def det3(m):
    a, b, c = m[0]
    d, e, f = m[1]
    g, h, i = m[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def leading_pd(m):
    return m[0][0] > 0 and (m[0][0] * m[1][1] - m[0][1] * m[1][0]) > 0 and det3(m) > 0


def sym(m):
    return all(m[i][j] == m[j][i] for i in range(3) for j in range(3))


def diamond_count(level):
    """Integer pairs (n, l) with |l| <= level and |l - n| <= level."""
    return (2 * level + 1) * (2 * level + 1)


def in_diamond(n, l, level):
    return abs(l) <= level and abs(l - n) <= level


def forcing_admitted(modes, levels):
    """tail.py:110. Every forcing mode must lie in D_{levels[0]}."""
    gate = levels[0]
    return all(in_diamond(n, l, gate) for n, l in modes)


def path_peak(weight, parent):
    """Schedule S1: ancestor fronts stay allocated while a node is factored."""
    peak = 0
    for node in weight:
        live = weight[node]
        cursor = parent[node]
        while cursor is not None:
            live += weight[cursor]
            cursor = parent[cursor]
        if live > peak:
            peak = live
    return peak


def two_largest_sum(weight):
    ordered = sorted(weight.values(), reverse=True)
    return ordered[0] + ordered[1]


def young_reciprocal(gap):
    """1/(2a) is defined only after a rational form gap a > 0 is already proved."""
    if gap > 0:
        return Fraction(1, 2 * gap)
    return None


def cross_payment(cross_coeff, gap):
    """An identically zero forcing-skew pairing spends nothing and does not form 1/(2a)."""
    if cross_coeff == 0:
        return Fraction(0)
    return young_reciprocal(gap)


def interior_gap(lo, hi, sample):
    """A sample strictly inside an open threshold enclosure has no proved sign."""
    if lo < sample < hi:
        return None
    raise SystemExit("FAIL sample is not interior")


def support_product(radius, force_radius):
    """b = 1 on |y| < R and 0 on |y| >= R. The exterior weight is 0 on |y| <= R."""
    force = 1 if radius < force_radius else 0
    weight = 0 if radius <= force_radius else 1
    return force * weight


def tag16(buf):
    """First 16 hex characters of SHA-256. equality_key uses this cut of a buffer."""
    return hashlib.sha256(buf).hexdigest()[:16]


def postorder_names(parent):
    """Children-before-parent order for a tree whose edges point at the parent."""
    children = {name: [] for name in parent}
    root = None
    for name, up in parent.items():
        if up is None:
            root = name
        else:
            children[up].append(name)
    order = []

    def walk(node):
        for child in children[node]:
            walk(child)
        order.append(node)

    walk(root)
    return order


def main():
    # ------------------------------------------------------------------
    # Published integers. Front orders: LIMITS.md section 0.
    # Archive bytes: papers/hf_README.md. File counts: run_numbers_20261231.txt
    # and hf_README.md ("80,670 data files"). 80 TB is the README estimate.
    # ------------------------------------------------------------------
    n_real = 152642
    n_real_second = 76080
    n_complex = 79386
    bytes_per_real_dd = 16
    bytes_per_complex_dd = 32
    real_entries = n_real * (n_real + 1) // 2
    real_second_entries = n_real_second * (n_real_second + 1) // 2
    complex_entries = n_complex * (n_complex + 1) // 2
    bytes_real = real_entries * bytes_per_real_dd
    bytes_real_second = real_second_entries * bytes_per_real_dd
    bytes_complex = complex_entries * bytes_per_complex_dd
    bytes_two_max = bytes_real + bytes_complex
    scratch_estimate = 80 * 10**12
    archive_bytes = 6 * 195_000_000_000 + 192_896_250_880
    port_files = 75799
    cell_models = 2548
    hold_files = 1334
    archive_files = 80670
    other_files = archive_files - (port_files + cell_models + hold_files)

    check("lower-triangle counts", real_entries == 11649866403 and complex_entries == 3151108191)
    check("front bytes", bytes_real == 186397862448 and bytes_complex == 100835462112)
    check("sum of the two largest published fronts", bytes_two_max == 287233324560)
    check("archive byte sum", archive_bytes == 1362896250880)
    check("file taxonomy", other_files == 989 and port_files + cell_models + hold_files + other_files == archive_files)

    ratio_two = Fraction(scratch_estimate, bytes_two_max)
    ratio_real_only = Fraction(scratch_estimate, bytes_real)
    check("two-front quotient", ratio_two == Fraction(1000000000000, 3590416557))
    check("278.5 is not the exact quotient", ratio_two != Fraction(557, 2))
    check("sequential lower bound uses the real front alone", ratio_real_only > ratio_two)
    check("second real front is a different matrix", bytes_real_second == 76080 * 76081 // 2 * 16)
    check(
        "two real fronts, if ever co-resident, still sit under the real+complex sum",
        bytes_real + bytes_real_second < bytes_two_max,
    )

    # Diamond arithmetic. L = 78 is LIMITS.md row 45. J_max <= 31 is row 44.
    check("full beat diamond", diamond_count(78) == 157 ** 2 == 24649)
    check("J_max rectangle", (2 * 31 + 1) * (2 * 78 + 1) == 9891)
    check("l-strip advertised by the peel", (2 * 12 + 1) * (2 * 78 + 1) == 3925)
    check("mode-count ratio along l is 157/25", Fraction(157, 25) == Fraction(24649, 3925))
    check("same ratio after the live J_max cut", Fraction(9891, (2 * 12 + 1) * (2 * 31 + 1)) == Fraction(157, 25))
    blocks_full = 78 + 1
    blocks_strip = 12 + 1
    check("per-cell block-pair ratio if a cell truly stops at block 12", Fraction(blocks_full ** 2, blocks_strip ** 2) == Fraction(6241, 169))

    # ------------------------------------------------------------------
    # Forcing-mode gate. Mirrors tail.py:110, not a spatial deactivation.
    # ------------------------------------------------------------------
    forcing = ((0, 0), (19, 0), (0, 78), (156, 78))
    check("every sample mode lies in D_78", all(in_diamond(n, l, 78) for n, l in forcing))
    check("J=1, levels=(78,) admits the sample", forcing_admitted(forcing, (78,)))
    check("levels=(8, 20, 40, 78) rejects modes outside D_8", not forcing_admitted(forcing, (8, 20, 40, 78)))
    check("the rejected mode is still inside D_78", in_diamond(0, 78, 78) and not in_diamond(0, 78, 8))

    # ------------------------------------------------------------------
    # Skew form: same-field pairing vanishes; cross pairing does not.
    # K is the rational image of a skew rotating-frame block on 3 modes.
    # ------------------------------------------------------------------
    z = Fraction(0)
    o = Fraction(1)
    skew = ((z, o, z), (Fraction(-1), z, z), (z, z, z))
    check("K is not symmetric", sym(skew) is False)
    transpose_skew = tuple(tuple(skew[j][i] for j in range(3)) for i in range(3))
    check("K + K^T = 0", mat_eq(mat_add(skew, transpose_skew), zeros()))
    samples = ((o, z, z), (z, o, z), (z, z, o), (o, Fraction(2), Fraction(3)), (Fraction(-4), Fraction(5), Fraction(7)))
    for vec in samples:
        check("same-field skew pairing is zero", quad(skew, vec) == 0)
    force = (o, z, z)
    velocity = (z, o, z)
    cross = sum(force[i] * sum(skew[i][j] * velocity[j] for j in range(3)) for i in range(3))
    check("cross pairing b^T K v equals 1", cross == 1)
    kt_b = tuple(sum(transpose_skew[i][j] * force[j] for j in range(3)) for i in range(3))
    check("K^T b = (0, 1, 0)", kt_b == (z, o, z))

    # ------------------------------------------------------------------
    # On-the-fly port. Two cells, one shared port column.
    # Assembly is the sum of the leaf forms (SignedTree.nodeInput).
    # ------------------------------------------------------------------
    leaf_l = ((Fraction(2), z, o), (z, z, z), (o, z, o))
    leaf_r = ((z, z, z), (z, Fraction(2), o), (z, o, o))
    assembled = mat_add(leaf_l, leaf_r)
    expected = (
        (Fraction(2), z, o),
        (z, Fraction(2), o),
        (o, o, Fraction(2)),
    )
    check("leaf sum is the coupled assembly", mat_eq(assembled, expected))
    check("assembly is symmetric", sym(assembled))
    alpha = Fraction(1, 2)
    gap_matrix = mat_sub(assembled, mat_scale(alpha, eye()))
    check("uncoupled gap matrix is positive definite at 1/2", leading_pd(gap_matrix))

    delta_safe = Fraction(1, 5)
    defect_safe = ((z, z, delta_safe), (z, z, z), (delta_safe, z, z))
    perturbed_safe = mat_add(assembled, defect_safe)
    # |x^T E x| = |2 delta x0 x2| <= delta ||x||^2, witnessed as a sum of squares.
    eps = delta_safe
    gram_upper = mat_add(
        mat_scale(eps, ((o, z, Fraction(-1)), (z, z, z), (Fraction(-1), z, o))),
        mat_scale(eps, ((z, z, z), (z, o, z), (z, z, z))),
    )
    gram_lower = mat_add(
        mat_scale(eps, ((o, z, o), (z, z, z), (o, z, o))),
        mat_scale(eps, ((z, z, z), (z, o, z), (z, z, z))),
    )
    check("eps I - E is the Gram form delta(x0 - x2)^2 + delta x1^2", mat_eq(mat_sub(mat_scale(eps, eye()), defect_safe), gram_upper))
    check("eps I + E is the Gram form delta(x0 + x2)^2 + delta x1^2", mat_eq(mat_add(mat_scale(eps, eye()), defect_safe), gram_lower))
    margin = alpha - eps
    check("safe margin 3/10", margin == Fraction(3, 10))
    check("perturbed matrix stays positive definite above the margin", leading_pd(mat_sub(perturbed_safe, mat_scale(margin, eye()))))

    delta_fatal = o
    defect_fatal = ((z, z, delta_fatal), (z, z, z), (delta_fatal, z, z))
    perturbed_fatal = mat_add(assembled, defect_fatal)
    witness = (Fraction(2), o, Fraction(-2))
    check("an O(1) port defect makes the form negative", quad(perturbed_fatal, witness) == Fraction(-2))
    check("the fatal witness has positive length", norm2(witness) == 9)

    # Generator reproduces the safe coupling exactly: store 1 rational, not the whole block.
    generator_value = o + delta_safe
    regenerated = (
        (Fraction(2), z, generator_value),
        (z, Fraction(2), o),
        (generator_value, o, Fraction(2)),
    )
    check("on-the-fly generator matches the safe port", mat_eq(regenerated, perturbed_safe))

    # Young payment for the cross pairing that the diamond hypothesis had erased.
    # a ||x||^2 - x1 - (a/2 ||x||^2 - 1/(2a)) = (a/2)(x0^2 + x2^2) + (a x1 - 1)^2 / (2a).
    a = margin
    payment = Fraction(1, 2 * a)
    check("rank-one payment is 5/3", payment == Fraction(5, 3))
    half = a / 2
    check("half-gap after Young is 3/20", half == Fraction(3, 20))
    monomials = ((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0))

    def young_remainder(x):
        length = norm2(x)
        left = a * length - x[1] - (half * length - payment)
        right = half * (x[0] * x[0] + x[2] * x[2]) + (a * x[1] - 1) ** 2 / (2 * a)
        return left, right

    for ex in (0, 1, 2):
        for ey in (0, 1, 2):
            for ez_ in (0, 1, 2):
                left, right = young_remainder((Fraction(ex), Fraction(ey), Fraction(ez_)))
                check("Young identity on the 3-cube", left == right and left >= 0)
    check("monomial scaffold retained", len(monomials) == 7)

    # ------------------------------------------------------------------
    # Post-order streaming equals the batched sum. Memory is the path sum,
    # which a sum of the two heaviest fronts does not compute.
    # ------------------------------------------------------------------
    leaves = {
        "west": leaf_l,
        "east": leaf_r,
        "tail": ((z, z, z), (z, z, z), (z, z, Fraction(3))),
    }
    parent = {"west": "root", "east": "root", "tail": "root", "root": None}
    acc = zeros()
    for name in postorder_names(parent):
        if name in leaves:
            acc = mat_add(acc, leaves[name])
    batched = mat_add(mat_add(leaves["west"], leaves["east"]), leaves["tail"])
    check("post-order accumulation equals the sum of the three leaves", mat_eq(acc, batched))
    acc_other = zeros()
    for name in ("tail", "west", "east"):
        acc_other = mat_add(acc_other, leaves[name])
    check("addition of leaf forms commutes", mat_eq(acc_other, batched))

    fork_w = {"root": 10, "west": 6, "east": 7}
    fork_p = {"root": None, "west": "root", "east": "root"}
    check("fork streaming peak is parent plus the heavier child", path_peak(fork_w, fork_p) == 17)
    check("on a fork the two heaviest weights sum to the same peak", two_largest_sum(fork_w) == 17)

    chain_w = {"root": 5, "mid": 4, "leaf": 3}
    chain_p = {"root": None, "mid": "root", "leaf": "mid"}
    check("chain streaming peak is the sum of the whole path", path_peak(chain_w, chain_p) == 12)
    check("sum of the two heaviest fronts is strictly below the chain peak", two_largest_sum(chain_w) == 9 and 9 < 12)
    check("post-order of the chain is leaf, mid, root", postorder_names(chain_p) == ["leaf", "mid", "root"])

    # Materializing every child before the parent is the disk schedule.
    # Streaming frees each child update as soon as the parent absorbs it.
    materialized = fork_w["west"] + fork_w["east"] + fork_w["root"]
    check("holding every fork front at once exceeds the streaming peak", materialized == 23 and materialized > path_peak(fork_w, fork_p))

    # ------------------------------------------------------------------
    # Mechanism A. (B.14) multiplies lambda_p(y) and mu_p(y) inside the
    # integral. A weight supported in |y| > R and a force supported in
    # |y| < R have pointwise product 0. That identity does not lower a
    # front order and does not pass the Fourier gate at tail.py:110.
    # Held radius 165 and square side 40960 are the published data
    # comparisons (LIMITS.md section 0, checks/side_conditions.py:673).
    # ------------------------------------------------------------------
    force_radius = 165
    mesh_side = 40960
    gram_cap = 432000
    check("mesh side over the held radius", Fraction(mesh_side, force_radius) == Fraction(8192, 33))
    check("seven doublings remain inside the square", force_radius * 2**7 == 21120 and 21120 <= mesh_side)
    check("the eighth doubling leaves the square", force_radius * 2**8 == 42240 and 42240 > mesh_side)
    marked = []
    radius = force_radius
    while radius <= mesh_side:
        marked.append(radius)
        radius *= 2
    check(
        "eight marked radii end at 21120",
        marked == [165, 330, 660, 1320, 2640, 5280, 10560, 21120],
    )
    full_bands = 0
    band_end = force_radius
    while band_end * 2 <= mesh_side:
        full_bands += 1
        band_end *= 2
    outer_ratio = Fraction(mesh_side, band_end)
    check("seven full factor-of-two bands", full_bands == 7 and band_end == 21120)
    check("the outer band has ratio 64/33, below 2", outer_ratio == Fraction(64, 33) and outer_ratio < 2)
    for radius in (0, 164, 165, 166, 21120, 40960):
        check("force indicator times exterior weight is zero", support_product(radius, force_radius) == 0)
    check(
        "the Fourier gate still rejects (0, 78) when the first level is 8",
        not forcing_admitted(((0, 78),), (8, 78)),
    )
    check(
        "(0, 78) lies in D_78",
        in_diamond(0, 78, 78) and forcing_admitted(((0, 78),), (78,)),
    )
    dss_modes = ((1, 0), (1, 1), (2, 1))
    check(
        "the three Galerkin modes lie in D_1 and in D_78",
        forcing_admitted(dss_modes, (1,)) and forcing_admitted(dss_modes, (78,)),
    )
    check("mode (0, 79) misses D_78", not in_diamond(0, 79, 78))

    # Fourth powers compare 2^(5/4) with the published rational ends.
    # t |-> t^4 is strictly increasing on the positive rationals.
    check("lower fourth power", 19**4 < (2**5) * 8**4)
    check("upper fourth power", 12**4 > (2**5) * 5**4)
    layer = Fraction(9, 5)
    beat_lo = Fraction(4, 5) + Fraction(19, 8)
    beat_hi = Fraction(4, 5) + Fraction(12, 5)
    thresh_lo = layer * beat_lo
    thresh_hi = layer * beat_hi
    routh_width = thresh_hi - thresh_lo
    check("beat enclosure", beat_lo == Fraction(127, 40) and beat_hi == Fraction(16, 5))
    check("threshold enclosure", thresh_lo == Fraction(1143, 200) and thresh_hi == Fraction(144, 25))
    check("enclosure width is 9/200", routh_width == Fraction(9, 200))
    midpoint = (thresh_lo + thresh_hi) / 2
    check("an interior sample selects no gap", interior_gap(thresh_lo, thresh_hi, midpoint) is None)
    clear_above = Fraction(6) - thresh_hi
    clear_below = thresh_lo - Fraction(5)
    check(
        "the two closed sides have positive separations",
        clear_above == Fraction(6, 25) and clear_below == Fraction(143, 200),
    )
    check("a known form gap 3/10 has reciprocal 5/3", young_reciprocal(Fraction(3, 10)) == Fraction(5, 3))
    check("a zero form gap has no reciprocal", young_reciprocal(Fraction(0)) is None)
    check(
        "a zero cross coefficient pays 0 and keeps the full gap",
        cross_payment(Fraction(0), Fraction(3, 10)) == 0,
    )
    check(
        "the enclosure width is neither the toy defect nor the toy margin",
        routh_width != Fraction(1, 5) and routh_width != Fraction(3, 10),
    )
    check(
        "streaming leaves the published orders and the gram cap in place",
        max(n_real, n_real_second, n_complex) == 152642 and gram_cap == 432000 and bytes_real != n_real,
    )
    check("the cell count is not split into an exterior census", cell_models == 2548)

    # ------------------------------------------------------------------
    # Interface. A common-scale integer can be the same value on both
    # sides. equality_key hashes one chosen buffer: cell_form.py requires
    # complex128, and band_closing.py hashes M.cpu().numpy().tobytes().
    # The same integer in two widths is two tags. A scalar tail of radius
    # equal to the distance to 0 reaches 0; a smaller radius keeps the sign.
    # ------------------------------------------------------------------
    same_integer = 1
    tag_narrow = tag16(same_integer.to_bytes(8, "little"))
    tag_wide = tag16(same_integer.to_bytes(16, "little"))
    check("the tag is 16 hex characters", len(tag_narrow) == 16 and len(tag_wide) == 16)
    check("one integer in two buffer widths has two tags", tag_narrow != tag_wide)

    constant_upper = Fraction(144, 25) - 6
    constant_lower = Fraction(1143, 200) - 6
    clearance = Fraction(6, 25)
    check("upper-end even constant term is -6/25", constant_upper == Fraction(-6, 25) and constant_upper < 0)
    check("lower-end even constant term is -57/200", constant_lower == Fraction(-57, 200) and constant_lower < 0)
    check(
        "the lower end is one enclosure width farther from zero",
        -constant_lower - (-constant_upper) == Fraction(9, 200),
    )
    check("a tail of radius 6/25 reaches zero", constant_upper + clearance == 0)
    check(
        "a tail one twenty-fifth under that radius stays negative",
        constant_upper + clearance - Fraction(1, 25) == Fraction(-1, 25),
    )
    check(
        "a tail one twenty-fifth over that radius is positive",
        constant_upper + clearance + Fraction(1, 25) == Fraction(1, 25),
    )
    degree4 = Fraction(144, 25) ** 2 - 6 ** 2
    check("degree-4 constant term is -1764/625", degree4 == Fraction(-1764, 625) and degree4 < 0)
    shifted = Fraction(144, 25) + clearance
    check("the same shift of ab sends the degree-4 constant to zero", shifted == 6 and shifted ** 2 - 36 == 0)
    check("eps equal to the proved gap leaves the proved lower bound at zero", alpha - alpha == 0)
    check("eps below the proved gap leaves the proved bound 3/10", alpha - eps == Fraction(3, 10))

    report = {
        "bytes_real_front": bytes_real,
        "bytes_complex_front": bytes_complex,
        "bytes_two_max_fronts": bytes_two_max,
        "bytes_second_real_front": bytes_real_second,
        "scratch_estimate_bytes": scratch_estimate,
        "quotient_scratch_over_two_fronts": str(ratio_two),
        "quotient_scratch_over_real_front": str(ratio_real_only),
        "archive_bytes": archive_bytes,
        "port_file_fraction": str(Fraction(port_files, archive_files)),
        "other_files": other_files,
        "diamond_78": diamond_count(78),
        "jmax_rectangle": 9891,
        "block_pair_ratio_78_to_12": str(Fraction(6241, 169)),
        "safe_margin": str(margin),
        "young_payment": str(payment),
        "chain_peak_exceeds_two_largest": 12 > 9,
        "full_dyadic_bands": full_bands,
        "outer_band_ratio": str(outer_ratio),
        "mesh_over_held_radius": str(Fraction(mesh_side, force_radius)),
        "gram_cap": gram_cap,
        "routh_width": str(routh_width),
        "max_front_order": max(n_real, n_real_second, n_complex),
        "even_constant_upper": str(constant_upper),
        "tail_reaches_zero": str(clearance),
    }
    for key in report:
        check("report entry " + key, report[key] is not None)
    print("ALL_PORT_COMPRESSION_U1_CHECKS_PASS")
    for key in (
        "bytes_real_front",
        "bytes_complex_front",
        "bytes_two_max_fronts",
        "quotient_scratch_over_two_fronts",
        "quotient_scratch_over_real_front",
        "safe_margin",
        "young_payment",
        "full_dyadic_bands",
        "outer_band_ratio",
        "routh_width",
        "max_front_order",
        "gram_cap",
    ):
        print(key + "=" + str(report[key]))


if __name__ == "__main__":
    main()
