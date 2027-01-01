#!/usr/bin/env python3
"""Exact adversarial probe for the Chromatic-7 manuscript's tiling lemma.

Only int and Fraction arithmetic is used.  A point (a,b) below means
(a*sqrt(3), b) in R^2, so every squared distance and dot product is rational.
This checks Proposition 3.1's arithmetic and boundary warning; it does not
check the manuscript's 248-page lower-bound argument or its SAT encoding.
"""
from fractions import Fraction as F
from itertools import product
import json


def add(p, q): return (p[0] + q[0], p[1] + q[1])
def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def scale(t, p): return (t * p[0], t * p[1])
def dot(p, q): return 3 * p[0] * q[0] + p[1] * q[1]
def norm2(p): return dot(p, p)
def rot60(p):
    # Rotation by +60 degrees preserves the (a*sqrt(3),b) representation.
    a, b = p
    return ((a - b) / 2, (3 * a + b) / 2)

def lattice(m, n):
    # s*(m+n*omega), s=sqrt(3)/2, omega=exp(2*pi*i/3).
    return (F(m, 2) - F(n, 4), F(3 * n, 4))

def ell(m, n):
    # s*(2-omega)*(m+n*omega), a nonzero same-color center displacement.
    return (F(5 * m - n, 4), F(9 * n - 3 * m, 4))

def qform(m, n): return m * m - m * n + n * n

# Counterclockwise regular hexagon of circumradius 1/2.
H = [(F(1, 4), F(-1, 4)), (F(1, 4), F(1, 4)), (F(0), F(1, 2)),
     (F(-1, 4), F(1, 4)), (F(-1, 4), F(-1, 4)), (F(0), F(-1, 2))]
V = (F(5, 4), F(-3, 4))       # s*(2-omega)
P = (F(1, 2), F(-1, 2))       # vertex of 2H


def point_segment_dist2(p, a, b):
    d = sub(b, a)
    c = norm2(d)
    if c == 0:
        return norm2(sub(p, a))
    t = dot(sub(p, a), d) / c
    t = max(F(0), min(F(1), t))
    return norm2(sub(sub(p, a), scale(t, d)))


def polygon_dist2(poly, other):
    # The polygons here are disjoint convex hexagons.  For disjoint convex
    # polygons, an endpoint-to-edge minimum attains the polygon minimum.
    vals = []
    for p in poly:
        for i, a in enumerate(other):
            vals.append(point_segment_dist2(p, a, other[(i + 1) % len(other)]))
    for p in other:
        for i, a in enumerate(poly):
            vals.append(point_segment_dist2(p, a, poly[(i + 1) % len(poly)]))
    return min(vals)


def nearest_lex(x, radius=3):
    candidates = [(lattice(m, n), m, n)
                  for m in range(-radius, radius + 1)
                  for n in range(-radius, radius + 1)]
    dmin = min(norm2(sub(x, p)) for p, _, _ in candidates)
    tied = [(p, m, n) for p, m, n in candidates if norm2(sub(x, p)) == dmin]
    # Lexicographic order of real and imaginary coordinates is (a,b) here.
    return min(tied, key=lambda pmn: pmn[0]), dmin, tied


def spindle_graph_probe():
    # Two 4-vertex rhombi share tip 0; their other tips 3 and 7 are joined.
    # Each rhombus has five unit edges and forces its two tips to share a color
    # in any 3-coloring.  This is the combinatorial core of the Moser spindle.
    edges = {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
             (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}
    # Use the standard 7-vertex identification: second rhombus tips are 0,6;
    # the edge between the nonshared tips is 3--6.
    vertices = range(7)
    def proper(coloring):
        return all(coloring[a] != coloring[b] for a, b in edges)
    three = [c for c in product(range(3), repeat=7) if proper(c)]
    four = [c for c in product(range(4), repeat=7) if proper(c)]
    return {"vertices": 7, "edges": len(edges),
            "three_colorings": len(three), "four_colorings": len(four),
            "chromatic_number": 4 if not three and four else None}


def main():
    checks = {}
    checks["index_two_minus_omega_squared"] = 7
    checks["shortest_displacement_norm2"] = str(norm2(V))
    checks["shortest_displacement_expected_norm2"] = str(F(21, 4))
    assert norm2(V) == F(21, 4)
    assert norm2(sub(V, P)) == F(7, 4)
    checks["claimed_gap_endpoint_squared"] = str(norm2(sub(V, P)))

    # The supporting-half-plane calculation in Proposition 3.1.
    supporting = [dot(sub(V, P), sub(scale(2, z), P)) for z in H]
    assert all(x <= 0 for x in supporting)
    checks["supporting_halfplane_max_dot"] = str(max(supporting))

    # Exact quadratic-form census and exact polygon distances for short L vectors.
    census = {}
    distances = {}
    for m, n in product(range(-3, 4), repeat=2):
        if (m, n) == (0, 0):
            continue
        q = qform(m, n)
        if q > 7:
            continue
        v = ell(m, n)
        assert norm2(v) == F(21, 4) * q
        census[q] = census.get(q, 0) + 1
        d2 = polygon_dist2(H, [add(v, z) for z in H])
        distances.setdefault(q, set()).add(str(d2))
    assert census.get(1) == 6
    assert set(distances[1]) == {str(F(7, 4))}
    assert all(F(d) > F(7, 4) for q, ds in distances.items() if q >= 3 for d in ds)
    checks["quadratic_form_census_q_le_7"] = census
    checks["exact_polygon_distance_squared_by_q"] = {str(q): sorted(ds) for q, ds in distances.items()}

    # Closed H has unit antipodal vertex pairs.  Thus the tie rule is not optional.
    antipodal = [(i, i + 3) for i in range(3)]
    assert all(norm2(sub(H[i], H[j])) == 1 for i, j in antipodal)
    boundary = []
    for i, j in antipodal:
        u, minus_u = H[i], H[j]
        (pu, _, _), _, _ = nearest_lex(u)
        (pv, _, _), _, _ = nearest_lex(minus_u)
        point_json = lambda p: [str(p[0]), str(p[1])]
        boundary.append({"pair": [i, j], "selected_at_u": point_json(pu),
                         "selected_at_minus_u": point_json(pv),
                         "both_zero": pu == (F(0), F(0)) and pv == (F(0), F(0))})
        assert not (pu == (F(0), F(0)) and pv == (F(0), F(0)))
    checks["antipodal_boundary_checks"] = boundary

    # Translation invariance of the stated lexicographic center tie-break on
    # sample tied vertices, including a nonzero lattice translation.
    translation_checks = 0
    for x in H:
        (p, _, _), _, _ = nearest_lex(x)
        for t in [lattice(1, 0), lattice(0, 1), lattice(2, -1)]:
            (p2, _, _), _, _ = nearest_lex(add(x, t))
            assert sub(p2, t) == p
            translation_checks += 1
    checks["translation_invariance_checks"] = translation_checks
    checks["moser_spindle_combinatorial_core"] = spindle_graph_probe()
    checks["scope_limit"] = "Finite exact arithmetic only; no verification of the lower-bound proof or SAT supplement."
    print(json.dumps(checks, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
