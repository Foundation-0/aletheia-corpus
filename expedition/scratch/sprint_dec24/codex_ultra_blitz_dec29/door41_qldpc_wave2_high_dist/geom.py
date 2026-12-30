import json, math, sys, random
from pathlib import Path
from itertools import combinations

for slug in sys.argv[1:]:
    p = Path("designs/" + slug + ".json")
    a = json.loads(p.read_text())
    b = json.loads((Path("scheduling") / Path(a["source"]).name).read_text())
    if any(a[s] != b[s] for s in "XZ"):
        raise ValueError("routing mismatch")
    a["edges"] = b["edges"]
    pts = a["coordinates"]
    pairs = set((i, j) for r in a["X"] + a["Z"] for i, j in combinations(r, 2))

    def bad():
        return [(i, j) for i, j in pairs if math.dist(pts[i], pts[j]) > 7]

    rng = random.Random(2026)
    for _ in range(100000):
        d = bad()
        if not d:
            break
        i = rng.choice(rng.choice(d))
        j = rng.randrange(len(pts))
        pts[i], pts[j] = pts[j], pts[i]
        if len(bad()) > len(d):
            pts[i], pts[j] = pts[j], pts[i]
    if bad():
        raise ValueError("layout")
    print(
        slug,
        len(a["schedule"]),
        list(map(len, a["edges"])),
        max(math.dist(pts[i], pts[j]) for i, j in pairs),
    )
    p.write_text(json.dumps(a, indent=1) + "\n")
