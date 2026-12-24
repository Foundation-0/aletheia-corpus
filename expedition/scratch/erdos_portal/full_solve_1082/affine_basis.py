"""Independent affine oracle: use a moving basis in which three rays have unit norm."""

import json
from itertools import combinations
from pathlib import Path


def area(x, y):
    return x[0]*y[1]-x[1]*y[0]


def fits(P, limit):
    vectors = [(x-P[0][0], y-P[0][1]) for x, y in P[1:]]
    edges = {(x-u, y-v) for (x, y), (u, v) in combinations(P, 2)}
    for i, (u, v) in enumerate(combinations(vectors, 2)):
        den = area(u, v)
        projected = [(area(t, v), area(u, t)) for t in vectors]
        axial = [(a*a+b*b, a*b) for a, b in projected]
        tried = set()
        for ss, ab in axial:
            t = den*den-ss
            if abs(t) >= 2*abs(ab) or (ss, ab) in tried:
                continue
            tried.add((ss, ab))
            # B(u,v)=t/(2ab) for the bilinear form B.
            if len({h*ab+j*t for h, j in axial}) > limit:
                continue
            values = set()
            for e in edges:
                i1, i2 = area(e, v), area(u, e)
                values.add(ab*(i1*i1+i2*i2)+t*i1*i2)
                if len(values) > limit:
                    break
            else:
                return True
    return False


def audit():
    grouped = {}
    directory = Path(__file__).resolve().parent.joinpath("grid_data")
    for src in sorted(directory.iterdir()):
        size = int(src.name.split("_")[0][1:])
        rep_set = grouped.setdefault(size, [])
        for record in src.read_text().split():
            coords = [(row, "0123456789AB".index(c))
                      for row in range(size) for c in record[1+2*row:3+2*row]]
            if len(coords) != 2*size or len(set(coords)) != 2*size:
                raise ValueError(record)
            for p0, p1, p2 in combinations(coords, 3):
                if area(p0, p1) + area(p1, p2) + area(p2, p0) == 0:
                    raise ValueError("bad input triple")
            rep_set.append(coords)
    results = []
    for m, reps in sorted(grouped.items()):
        count = bad = 0
        for points in reps:
            # Orbit size = 8 / stabilizer order. Use rotation and transposition.
            U = set(points)
            rot = U
            stab = 0
            for _ in range(4):
                stab += int(rot == U) + int({(y, x) for x, y in rot} == U)
                rot = {(m-1-y, x) for x, y in rot}
            count += 8//stab
            bad += fits(points[::-1], m-1)
        results.append([m, len(reps), count, bad])
    return results


if __name__ == "__main__":
    print(json.dumps(audit(), separators=(",", ":")))
