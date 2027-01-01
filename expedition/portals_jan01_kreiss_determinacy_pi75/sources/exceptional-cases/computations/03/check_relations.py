"""Recompute both 20-column relations using only the exported integer matrix."""
from pathlib import Path
import csv

names = """D4+4A1 4A2 E8(a8) E7(a4)+A1 2D4 E6(a2)+A2 E8(a3) A5+A2+A1 D8(a1) E7+A1
A8 E8(a4) D5(a1)+A3 E6+A2 E8(a7) E7(a2)+A1 E8(a1) D8(a2) E8(a5) E8""".split()
with Path("elliptic3.tsv").open() as source:
    reader = csv.reader(source, delimiter="\t")
    assert next(reader) == ["row"] + names
    rows = {}
    for key, *values in reader:
        assert len(values) == len(names) and int(key) not in rows
        rows[int(key)] = tuple(map(int, values))

relations = [
    {20: 1, 45: 1, 1: 1, 10: 1, 15: -1, 24: -1, 70: 1, 79: 1},
    {70: 1, 86: 1, 1: 1, 5: 1, 8: 1, 10: 2, 18: 1, 20: 1,
     24: -1, 29: 1, 40: 1, 43: -1, 74: 1},
]
assert set(rows) == set().union(*relations)
print("class\tresidual1\tresidual2")
for j, name in enumerate(names):
    residuals = [sum(rows[i][j] * weight for i, weight in relation.items())
                 for relation in relations]
    print(name, *residuals, sep="\t")
    assert residuals == [0, 0]
print("PASS: 2 identities x 20 columns")
