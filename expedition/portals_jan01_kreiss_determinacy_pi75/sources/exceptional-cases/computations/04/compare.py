"""Compare retained tuples and identify effects of testing extra ratios."""
from collections import Counter
from pathlib import Path
import csv

for n in (2, 4, 6, 7, 8):
    def read(name):
        with Path(f"{name}{n}.tsv").open() as f:
            reader = csv.reader(f, delimiter="\t")
            header = next(reader)
            assert len(header) == 2*n + 8
            result = [tuple(map(int, row)) for row in reader]
        assert all(len(row) == len(header) for row in result)
        bounds = {row[:-3]: row[-3:-1] for row in result}
        assert len(bounds) == len(result)
        return bounds, [row[-1] for row in result], header

    direct, nodes, header = read("rows")
    sat, orbit, _ = read("independent")
    assert direct.keys() == sat.keys()
    assert all(1 <= j <= n for j in orbit)
    differences = []
    for key in sorted(direct):
        assert all(0 <= y <= x for x,y in zip(direct[key],sat[key]))
        if direct[key] != sat[key]:
            differences.append((*key,*direct[key],*sat[key]))
    print(f"rank {n}: {len(direct)} normal and interval tuples agree; "
          f"nodes {sum(nodes)}, max {max(nodes)}; b orbit counts",
          *[orbit.count(j) for j in range(1, n + 1)])
    print("  independent bounds strictly tighter on",len(differences),"tuples")
    if differences:
        with Path(f"tighter{n}.tsv").open("w",newline="") as f:
            w=csv.writer(f,delimiter="\t",lineterminator="\n")
            w.writerow([*header[:-1],"M_a_SAT","M_b_SAT"])
            w.writerows(differences)
