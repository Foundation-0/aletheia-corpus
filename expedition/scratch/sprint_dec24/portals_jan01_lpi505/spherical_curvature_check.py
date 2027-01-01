#!/usr/bin/env python3
"""Independent numeric replay of the documented N1 spherical-curvature probe.

Configuration source: DISCOVERY_MAP_N1_CHROMATIC_CANONICAL_PM7.md:113-117.
This uses binary64 math, not exact arithmetic, and is not a proof of Lemma 44.4.
"""
import json
import math


def angles(s, half_degrees):
    t = s / (2 * math.sin(math.radians(half_degrees)))
    normal_triangle = math.acos(math.cos(s) / (1 + math.cos(s)))
    center = math.acos((math.cos(s) - math.cos(t) ** 2) / math.sin(t) ** 2)
    normal = math.acos(
        (math.cos(t) - math.cos(t) * math.cos(s))
        / (math.sin(t) * math.sin(s))
    )
    return tuple(math.degrees(x) for x in (normal_triangle, center, normal))


def sums(s, half_degrees, center_valence):
    normal_triangle, center, normal = angles(s, half_degrees)
    return {
        "s": s,
        "half_degrees": half_degrees,
        "normal_triangle_angle": normal_triangle,
        "center_angle": center,
        "normal_angle": normal,
        "center_sum": center_valence * center,
        "normal_sum": 4 * normal + normal_triangle,
    }


def main():
    cases = [
        (0.01, 17, 10, 340.0156, 352.0071),
        (0.30, 17, 10, 354.5115, 358.5067),
        (0.32, 17, 10, 356.5848, 359.4259),
        (0.40, 17, 10, 366.4646, 363.7710),
        (0.20, 16, 11, 359.4432, 359.0266),
        (0.30, 16, 11, 369.0869, 362.9017),
    ]
    results = []
    for s, half, valence, expected_center, expected_normal in cases:
        result = sums(s, half, valence)
        assert math.isclose(result["center_sum"], expected_center, abs_tol=0.00006)
        assert math.isclose(result["normal_sum"], expected_normal, abs_tol=0.00006)
        result["pass_both_below_360"] = (
            result["center_sum"] < 360 and result["normal_sum"] < 360
        )
        results.append(result)
    print(json.dumps({
        "configuration": "edges s and s/(2 sin(half)); sums center_valence*C and 4*N+A",
        "arithmetic": "binary64, independent formula replay",
        "results": results,
    }, indent=2))


if __name__ == "__main__":
    main()
