"""Compare the E8 coefficients with Appendix B and test every adjacent-degree graph."""
from collections import Counter, defaultdict
import csv
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys

if sys.argv[1:] != ["8"] or not __debug__:
    raise SystemExit("Run with assertions enabled: python3 -B subset/forest8.py 8")

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from blocks8 import systemcards
from ext8 import real, systems
from lie import V, makeRoots, sub
from simple8 import roots


def check_formulas(cards):
    """Build the C_q and A arrows directly from the formulas in the paper."""
    scalars = list(map(Fraction, ("1", "24/11", "7/2", "64/13", "45/7")))
    for q, index in enumerate((1, 3, 4, 5, 8), start=1):
        labels = [(s, t) for s in range(q + 1) for t in range(q + 1 - s)]
        edges = {}
        for k, (s, t) in enumerate(labels):
            if s:
                edges[k, labels.index((s - 1, t))] = Fraction(1)
            if t:
                edges[k, labels.index((s + 1, t - 1))] = scalars[s]
        assert edges == cards[index][1], f"C_{q} arrows"
    assert cards[2][1] == {
        (4, 2): 1, (5, 2): Fraction(-2, 3), (5, 3): 1,
        (2, 0): 1, (2, 1): 1, (3, 1): 1,
    }, "A arrows"
    print("Checked all C_q and A coefficients.")


def check_appendix(cards):
    """Read the published tables independently of the representation input."""
    tables = {"M": {}, "N": {}}
    with Path(__file__).with_name("appendix-b.tsv").open(newline="") as f:
        reader = csv.reader(f, delimiter="\t")
        assert next(reader) == ["module", "source", "target", "coefficient"]
        for name, source, target, coefficient in reader:
            key = int(source), int(target)
            assert key not in tables[name], (name, key, "duplicate arrow")
            tables[name][key] = Fraction(coefficient)
    for name, index, size in (("M", 6, 93), ("N", 7, 45)):
        table = tables[name]
        assert len(table) == size, (name, len(table), size)
        computed = cards[index][1]
        assert table.keys() == computed.keys(), (name, table.keys() ^ computed.keys())
        for arrow, value in table.items():
            assert value == computed[arrow], (name, arrow, value, computed[arrow])
        print("Checked", name, size, "Appendix B coefficients.")


def check_graphs(cards):
    positive = makeRoots(V)
    roots_full = {
        tuple(sum(a[i] * roots[i][j] for i in V) for j in V) for a in positive
    }
    assert len(roots_full) == 120

    def cover(x, y):
        diff = sub(x, y)
        m = math.gcd(*diff)
        return m > 0 and tuple(v // m for v in diff) in roots_full

    sums = defaultdict(Counter)
    for i, (a, _) in enumerate(cards):
        for j, (b, _) in enumerate(cards):
            if i in (5, 8) and j in (5, 8):
                row = (i, j)
            elif i == j == 7:
                row = "NN"
            elif 7 in (i, j) and {5, 8} & {i, j}:
                row = "NH"
            else:
                row = "other"
            counts = sums[row]
            for t in range(int(i < j), 15):
                counts["tests"] += 1
                complexes = systems(a, b, t)
                counts["complexes"] += len(complexes)
                for degrees in complexes.values():
                    for k, left in degrees.items():
                        counts["terms"] += sum(
                            m for entries in left.values() for _, _, m in entries
                        )
                        right = degrees.get(k + 1, {})
                        if not right:
                            continue
                        counts["nonempty matrices"] += 1
                        classes = {x: {x} for x in [*left, *right]}
                        for x, y in itertools.product(left, right):
                            is_edge = cover(x, y)
                            assert is_edge == real(x, y), (x, y, "cover mismatch")
                            if not is_edge:
                                continue
                            counts["edges"] += 1
                            assert y not in classes[x], (x, y, "cycle")
                            cluster = classes[x] | classes[y]
                            for h in cluster:
                                classes[h] = cluster
    for row, counts in sums.items():
        print(row, dict(counts))
    print("TOTAL", dict(sum(sums.values(), Counter())))
    print("All nonempty consecutive degrees checked. No cycle and no missed cover.")


if __name__ == "__main__":
    cards = systemcards()
    check_formulas(cards)
    check_appendix(cards)
    check_graphs(cards)
