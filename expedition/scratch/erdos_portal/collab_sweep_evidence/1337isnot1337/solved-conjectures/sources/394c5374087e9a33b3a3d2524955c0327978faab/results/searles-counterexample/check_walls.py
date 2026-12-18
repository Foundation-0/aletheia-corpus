"""Check the submitted wall certificates by signed comparison vectors."""
from csv import reader
from itertools import product
from pathlib import Path

def dot(v, w):
    return sum(a * b for a, b in zip(v, w, strict=True))

def support(v, s):
    return sum(1 << i for i, x in enumerate(v) if x == s)

def main():
    w = (35, 73, 96, 143, 192, 402, 420, 804)
    normals = {d: dot(d, w) for d in product((-1, 0, 1), repeat=8) if dot(d, w) > 0}
    assert len(normals) == (3**8 - 1) // 2 == 3280
    with Path(__file__).with_name("witnesses.csv").open(newline="") as src:
        table = list(reader(src))
    assert len(table) == 36
    walls = set()
    for row in table[1:]:
        a, b, *u = map(int, row)
        assert len(u) == 8 and min(u) > 0
        (wall,) = [d for d in normals if dot(d, u) <= 0]
        assert (support(wall, -1), support(wall, 1)) == (a, b)
        scale = -dot(wall, u)
        assert scale > 0
        crossing = tuple(scale * x + normals[wall] * y for x, y in zip(w, u))
        assert min(crossing) > 0
        for d in normals:
            value = dot(d, crossing)
            assert (value == 0 if d == wall else value > 0)
        walls.add(wall)
    assert len(walls) == 35
    print(f"{len(walls)} distinct walls, {len(normals)} oriented comparisons per crossing.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    main()
