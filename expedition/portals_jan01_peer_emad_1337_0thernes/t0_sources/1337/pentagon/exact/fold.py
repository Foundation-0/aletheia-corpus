#!/usr/bin/env python3
"""Exact finite obstructions to omitting three of the four side combinations.

Words give the order of travel, so aC means C(a(x)). Lower case letters
are the four pair maps on the right half and upper case their inverses.
Only the pentagon, S and R are inputs to the lower bound.
"""
from pathlib import Path
from verify import (O, ONE, add, analyze, cross, mirror, point, read_table,
                    require, rotate, sides, sub)
from topology import counts

ORIGIN = O, O
TOP = ONE, O
PENTAGON = [rotate(TOP, i) for i in range(5)]
CENTER = point([0, 0, 0, 1, 4])
TYPES = {"a": "++", "b": "-+", "c": "+-", "d": "--"}
WITNESSES = {
    # initial point, words for a set U, all available neighbors after deleting the type
    "a": ([-1, 0, 3, 0, 5], ("", "cc", "BB", "ccbC", "BBCC"), ("c", "B", "ccb", "BBC")),
    "b": ([1, 0, 1, 0, 3], ("", "aC", "CC"), ("a", "C")),
    "c": ([-4, 0, 2, 0, 5], ("",), ()),
}


def turn(x, inverse=False):
    return add(CENTER, rotate(sub(x, CENTER), -2 if inverse else 2))


def follow(x, word):
    for ch in word:
        left, right = TYPES[ch.lower()]
        backwards = ch.isupper()
        if backwards:
            left, right = right, left
        x = turn(mirror(x) if left == "-" else x, backwards)
        if right == "-":
            x = mirror(x)
    return x


def affine(word):
    # Equality on three noncollinear points is equality of affine maps.
    return tuple(follow(p, word) for p in (ORIGIN, TOP, PENTAGON[1]))


def inside(x):
    """Classify points in the open right half, rejecting any ambiguous test."""
    distances = [x[1]]
    for a, b in sides(PENTAGON):
        distances.append(cross(sub(b, a), sub(x, a)))
    m = min(distances)
    require(m != O, "point on the half-pentagon boundary")
    return m > O


def obstruction(exclude, witness):
    start, words, neighbors = witness
    x = point(start)
    points = [follow(x, w) for w in words]
    require(len(set(points)) == len(words), "repeated site")
    require(all(inside(u) for u in points), "site outside the open half-pentagon")
    expected = {affine(w): w or "e" for w in neighbors}
    require(len(expected) == len(neighbors) < len(words), "no deficiency")
    reached = set()
    report = []
    for w, p in zip(words, points):
        arcs = []
        for ch in "aAbBcCdD":
            if ch.lower() == exclude:
                continue
            if inside(follow(p, ch)):
                f = affine(w + ch)
                require(f in expected, "unlisted neighbor")
                reached.add(f)
                arcs.append((ch, expected[f]))
        report.append((w or "e", arcs))
    require(reached == set(expected), "unused neighbor in certificate")
    return report


def lower_bound():
    for ch, proof in WITNESSES.items():
        rows = obstruction(ch, proof)
        sizes = [len(proof[1]), len(proof[2])]
        print("Omit", TYPES[ch], "| sites", sizes[0], "| possible partners", sizes[1])
        for word, arcs in rows:
            print(" ", word, " ".join(f"{label}->{end}" for label, end in arcs) or "(none)")
    print("PASS. At least three side combinations and three interior components are required.")


def side(values):
    if min(values) >= O and max(values) > O:
        return "+"
    if max(values) <= O and min(values) < O:
        return "-"
    raise ValueError("cell crosses the axis or has zero area")


def side_type(poly):
    return side([p[1] for p in poly]) + side([turn(p)[1] for p in poly])


def check_example(name, required, cuts, topology):
    path = Path(__file__).resolve().parent / "Examples" / (name + ".txt")
    cells = read_table(path)
    result = analyze(cells, CENTER, 2)
    types = {side_type(poly) for poly in cells}
    require(types == set(required), "unexpected side types")
    require(result["interior_segments"] == cuts, "incorrect seam count")
    require(result["regions_per_color"] == topology[0] and counts(cells) == topology,
            "incorrect topology")
    print("PASS", name, sorted(types), cuts, "cuts,", topology[0], "interior components,",
          topology[1], "closed components,", topology[2], "boundary runs per color")


if __name__ == "__main__":
    lower_bound()
    check_example("three-types", ("++", "-+", "+-"), 438, (80, 23, 372))
    check_example("two-closed", TYPES.values(), 259, (67, 2, 282))
