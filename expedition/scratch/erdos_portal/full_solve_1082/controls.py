"""Adversarial inputs for the two independent pairs of exact decision procedures."""

from pathlib import Path
from runpy import run_path


def run():
    root = Path(__file__).resolve().parent
    first = run_path(str(root.joinpath("axis_search.py")))["case"]
    second = run_path(str(root.joinpath("independent.py")))["screen"]
    metric_a = run_path(str(root.joinpath("affine_grid.py")))["hit"]
    metric_b = run_path(str(root.joinpath("affine_basis.py")))["fits"]
    neg = pos = 0

    for j in range(2, 14):
        h = (-1)**j * (2**(52+j)+j)
        # Unimodular, extremely ill-conditioned shear, with negative coordinates.
        points = [(x+h*y+h, y-2*h) for x, y in
                  [(0, 0), (2*j, j*j-1), (-2*j, j*j-1), (0, j*j+1)]]
        if j % 2:
            points[1:] = points[:0:-1]
        for oracle in (metric_a, metric_b):
            if oracle(points, 2) or not oracle(points, 3):
                raise ValueError(("pinned/global confusion, or lost exact tie", j))
        neg += 1
        pos += 1

    for x, y in [(2, 1), (2, -1), (3, 1), (3, -1)]:
        pts = [(0, 0), (1, 0), (0, 1), (x, y)]
        if metric_a(pts, 6) or metric_b(pts, 6):
            raise ValueError(("singular/indefinite metric accepted", x, y))
        neg += 1

    for k in [7, 8, 9, 12, 16]:
        odd = 2*k+1
        if first(odd, k, odd+1)[0] or second(odd, k, odd+1):
            raise ValueError("false odd-polygon extension at equality")
        if not first(odd-2, k, odd-1)[0] or not second(odd-2, k, odd-1):
            raise ValueError("excluded the centre of an odd polygon with one spare length")
        neg += 1
        pos += 1

    # A circle of radius two about a vertex intersects a side axis;
    # its noncentral intersection gives an exact cross/chord tie.
    for m in (8, 10, 12, 14, 16):
        if not first(m, m-1, m+1)[0] or not second(m, m-1, m+1):
            raise ValueError("noncentral overlap discarded")
        pos += 1

    for k in [7, 9, 12, 16]:
        for m in [k, 2*k+2]:
            for decide in (first, second):
                try:
                    decide(m, k)
                except ValueError:
                    continue
                raise ValueError(("unsupported lifting domain", k, m))
            neg += 1
    print(f"negative_controls={neg}/{neg} positive_controls={pos}/{pos}")


if __name__ == "__main__":
    run()
