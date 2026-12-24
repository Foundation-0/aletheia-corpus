"""Check the guards against finite codebooks, feasible plans and input fibres.

Run with the package checkout as the sole argument. No installation is needed.
"""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys


def verify(g):
    counts = {}

    def check(group, actual, expected, case):
        if actual != expected:
            raise ValueError(f"{group} {case}: got {actual!r}, expected {expected!r}")
        counts[group] = counts.get(group, 0) + 1

    for bits, scale in product(range(6), (Q(1, 3), Q(2))):
        variance = Q(25, 3 * 4**bits)
        optimum = g.optimal_pcwsc_damping(5, bits, scale)
        check("damping", optimum, variance / scale, (bits, scale))
        eigs = (0, Q(1, 7), 1, 4)

        def risk(a):
            return sum(x * (scale * a**2 + variance * x) / (x + a)**2
                       for x in eigs if x)

        for a in (Q(0), Q(1, 2), optimum):
            check("damping", g.pcwsc_excess_risk(eigs, a, optimum, scale),
                  risk(a) - risk(optimum), (bits, a))

    for delta in (Q(-1), Q(0), Q(1, 2), Q(1)):
        levels = (2 + delta, 4 - delta)
        check("conditioning", g.block_anisotropic_beats_isotropic(*levels, 1, 3, 1),
              max(levels) / Q(min(levels)) < 2, delta)
    for a, gamma in product((Q(1, 3), Q(2)), (Q(0), Q(1, 3), Q(1))):
        peaks = [x * (1 - (x + gamma * a) / (x + a))**2 for x in (0, a/2, a, 2*a)]
        check("conditioning", g.woodbury_tikhonov_bound(a, gamma), max(peaks), (a, gamma))

    grids = {
        "FP4_E2M1": (Q(0), Q(1, 2), Q(1), Q(3, 2), Q(2), Q(3), Q(4), Q(6)),
        **{f"INT{b}": tuple(map(Q, range(1 << (b - 1)))) for b in (2, 3, 4)},
    }
    for name, grid in grids.items():
        def store(x):
            index = min(range(len(grid)), key=lambda i: (abs(abs(x) - grid[i]), i % 2))
            return grid[index] if x >= 0 else -grid[index]

        for i, a in enumerate(grid[1:], 1):
            radius = (a - grid[i-1]) / 2
            cliff = g.wilkinson_cliff(name, a)
            check("cliffs", (cliff.d_star, cliff.kappa_star, cliff.collapse_at_equality),
                  (radius, a / radius, store(a + radius) == store(a - radius)), (name, i))

        # In two dimensions Sylvester's criterion needs no matrix factorisation.
        # Enumerate all events. An interior sample decides the whole next open cell.
        midpoints = [(a + b) / 2 for a, b in zip(grid, grid[1:])]
        for x, y, z, eps in product((Q(1), Q(3, 2), Q(2)), (Q(-7, 4), Q(3, 4), Q(2)),
                                     (Q(1), Q(5, 2)), (Q(0), Q(1, 2))):
            def safe(s):
                left, right = store(x+s) - eps, store(z+s) - eps
                return left > 0 and left * right > store(y)**2

            events = sorted({Q(0)} | {m - d for m in midpoints for d in (x, z) if m >= d})
            expected = (None, False)
            for event, stop in zip(events, events[1:] + [events[-1] + 1], strict=True):
                if safe(event) or safe((event + stop) / 2):
                    expected = (event, safe(event))
                    break
            matrix = ((x, y), (y, z))
            result = g.wilkinson_psd_guard(matrix, name, epsilon=eps)
            check("shift", (result.infimum, result.attained), expected, (name, matrix, eps))
            q = Q(3, 8)
            first = next((k*q for k in range(24) if safe(k*q)), None)
            check("ticks", result.least_tick(q), first, (name, matrix, eps))

    for name, p, emin in (("FP8_E5M2", 3, -14), ("FP8_E4M3", 4, -6), ("BF16", 8, -126),
                          ("FP16", 11, -14), ("FP32", 24, -126), ("FP64", 53, -1022)):
        unit = Q(2)**(emin-p+1)
        for a, radius in ((unit, unit/2), (Q(2)**emin, unit/2), (Q(1), Q(2)**(-p-1)),
                          (1 + Q(2)**(1-p), Q(2)**(-p))):
            c = g.wilkinson_cliff(name, a)
            check("cliffs", (c.d_star, c.kappa_star), (radius, a/radius), (name, a))

    x, ei, ej = (3, -2, 0), (Q(1, 4), Q(0), Q(2)), (Q(1, 3), Q(1), Q(2))
    corners = [sum(v*(s*u-t*w) for v, u, w, s, t in zip(x, ei, ej, signs[:3], signs[3:],
                                                          strict=True))
               for signs in product((-1, 1), repeat=6)]
    box = g.logit_margin_uncertainty_box(x, ei, ej)
    check("margins", box, max(corners), x)
    for m in (box-1, box, box+1):
        check("margins", g.margin_sign_safe(m, x, ei, ej), min(m+err for err in corners) > 0, m)

    menus = ((0, 2, 5), (1, 4), (2,))
    for weights, c in product(((1, 3, 1), (4, 1, 2)), ((Q(5, 7), Q(7), Q(1)), (1, 2, 3))):
        plans = [(sum(Q(ci, 4**b) for ci, b in zip(c, bs, strict=True)),
                  -sum(w*b for w, b in zip(weights, bs, strict=True)), bs)
                 for bs in product(*menus)]
        for budget in range(-max(p[1] for p in plans), 34):
            cost, neg_used, bits = min(p for p in plans if -p[1] <= budget)
            got = g.allocate_mixed_precision_dp(weights, c, budget, menus)
            check("plans", (got.cost, got.slack, got.bits, got.ratio_upper),
                  (cost, budget + neg_used, bits, 64), (weights, c, budget))

    # A single heavy coordinate approaches the upper bound. Raise to w so the
    # ratio stays rational although the continuous cost generally does not.
    for w, gap in product((2, 5, 11), (1, 2, 4)):
        budget = w*gap - 1
        plan = g.allocate_mixed_precision_dp((w,), (1,), budget, (0, gap))
        ratio_to_w = plan.cost**w * 4**budget
        check("envelopes", plan.ratio_upper**w / Q(ratio_to_w), Q(4), (w, gap))

    for b in (1, 2, 3):
        for exps in product((-2, 0, 1), repeat=3):
            maximum = max(sum(v << (e-min(exps)) for v, e in zip(vs, exps, strict=True))
                          for vs in product(range(1 << b), repeat=len(exps)))
            check("widths", g.aligned_accumulator_width(b, exps), maximum.bit_length(), (b, exps))

    for L, f, h in product(range(1, 5), range(3), range(3)):
        if f > h:
            continue
        modulus = 1 << L
        fibre = [(x, y) for x, y in product(range(modulus), repeat=2)
                 if ((x + y) << f) % modulus == 0 and (y << h) % modulus == 0]

        def low_bits(vals):
            return max(k for k in range(L+1) if all(v % (1 << k) == 0 for v in vals))

        # Unimodular shear: Smith inputs are (x+y, y), not (x, y).
        bits = low_bits([x+y for x, y in fibre]), low_bits([y for x, y in fibre])
        common = low_bits([v for pair in fibre for v in pair])
        check("fibres", g.snf_input_precision_bits((f, h), L), (bits, common), (L, f, h))
    return counts


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_exact_guards.py CHECKOUT")
    root = Path(sys.argv[1]).resolve(strict=True)
    sys.path.insert(0, str(root))
    from siliquant import exact_guards

    if Path(exact_guards.__file__).resolve() != root / "siliquant" / "exact_guards.py":
        raise SystemExit("did not import the requested checkout")
    counts = verify(exact_guards)
    print(" ".join(f"{key}={counts[key]}" for key in sorted(counts)))
    print(f"exact_checks={sum(counts.values())} PASS")
