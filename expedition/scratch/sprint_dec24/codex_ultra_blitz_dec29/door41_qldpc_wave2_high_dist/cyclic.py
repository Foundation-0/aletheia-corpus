"""Use a mirrored cyclic offset schedule. Opposite row pairs see even transfer."""

import json
from pathlib import Path

for m, slug, B in [(17, "34-2-7-b", [0, 1, 4, 11]), (22, "44-2-8", [0, 4, 8, 15])]:
    p = Path("designs", slug + ".json")
    doc = json.loads(p.read_text())
    data = [[] for _ in range(10)]
    flags = [[] for _ in range(10)]
    for idx, row in enumerate(doc["X"] + doc["Z"]):
        z = idx >= m - 1
        j = idx % (m - 1) + int(z and m == 17)
        if z:
            order = [m + (j - 1) % m] + [(j - b) % m for b in reversed(B)] + [m + j]
        else:
            order = [j] + [m + (j + b) % m for b in B] + [(j + 1) % m]
        if sorted(order) != row:
            raise ValueError("generator")
        for t, q in zip([1, 2, 4, 5, 7, 8], order):
            data[t].append([idx, q])
        for t, h in [(0, 0), (3, 1), (6, 0), (9, 1)]:
            flags[t].append([idx, h])
    doc.update(schedule=data, flag_schedule=flags)
    p.write_text(json.dumps(doc, indent=1) + "\n")
