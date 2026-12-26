"""Search all positive definite real binary metrics on each supplied grid cap."""

import json
from itertools import combinations
from math import gcd
from pathlib import Path


def form(u, v):
    x, y = u[0]-v[0], u[1]-v[1]
    return x*x, x*y, y*y


def hit(points, k):
    """Is some metric triple-tied at the first point and within the global budget?"""
    adj = [form(points[0], x) for x in points[1:]]
    other = {form(x, y) for x, y in combinations(points[1:], 2)} - set(adj)
    seen = set()
    for u, v, w in combinations(adj, 3):
        a, b, c = (x-y for x, y in zip(u, v))
        d, e, f = (x-y for x, y in zip(u, w))
        A, B, C = b*f-c*e, c*d-a*f, a*e-b*d
        if A < 0:
            A, B, C = -A, -B, -C
        if A == 0 or 4*A*C <= B*B:
            continue
        scale = gcd(A, B, C)
        metric = A//scale, B//scale, C//scale
        if metric in seen:
            continue
        seen.add(metric)
        colors = {A*x+B*y+C*z for x, y, z in adj}
        if len(colors) <= k and len(colors.union(A*x+B*y+C*z for x, y, z in other)) <= k:
            return True
    return False


def census():
    rows = []
    for m, expected, raw in [(10, 156, 1135), (11, 158, 1120), (12, 566, 4348)]:
        orbits = set()
        reps = hits = 0
        for file in sorted(Path(__file__).with_name("grid_data").glob(f"n{m}_*")):
            for line in file.read_text("ascii").splitlines():
                if len(line) != 1+2*m or line[0] not in ".:/-ocx+*":
                    raise ValueError((file, line))
                pts = [(int(c, 36), i//2) for i, c in enumerate(line[1:])]
                if len(set(pts)) != 2*m or any(x >= m for x, _ in pts):
                    raise ValueError("not a grid cap")
                if any((u-x)*(b-y) == (v-y)*(a-x)
                       for (x,y), (u,v), (a,b) in combinations(pts, 3)):
                    raise ValueError("collinear triple")
                images = {tuple(sorted((m-1-x if s else x, m-1-y if t else y)
                                       for P in pts for x, y in [P[::z]]))
                          for s in (0, 1) for t in (0, 1) for z in (-1, 1)}
                if orbits & images:
                    raise ValueError("repeated orbit")
                orbits.update(images)
                reps += 1
                hits += hit(pts, m-1)
        if (reps, len(orbits)) != (expected, raw):
            raise ValueError(("catalogue mismatch", m, reps, len(orbits)))
        rows.append([m, reps, len(orbits), hits])
    return rows


if __name__ == "__main__":
    print(json.dumps(census(), separators=(",", ":")))
