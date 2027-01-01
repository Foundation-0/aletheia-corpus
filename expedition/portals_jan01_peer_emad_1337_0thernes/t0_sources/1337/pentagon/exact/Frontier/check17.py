"""Replay the offset equations for the seventeen-cut search in Wider.md."""
from collections import Counter
import gzip
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "Compass"))
import offset_check


def validate(row, limit=22):
    """Check the line counts, support gap and placement injections."""
    m, family, h, b, c, n, k = row[:7]
    assert m in (2, 3) and family in range(4)
    assert 1 <= n <= k <= limit and len(row) == 7+k+4*n
    assert not (m == 2 and b % 2 and c % 2)
    dirs = set(row[7:7+k])
    assert set(range(0, 5*m, m)) <= dirs
    d = len(dirs)
    assert k-n >= ((d+1)//3 if family == 2 else d//2)
    slots = row[7+k:]
    assert set(slots) == set(range(k))
    assert all(len(set(slots[i:i+n])) == n for i in range(0, 4*n, n))


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    digest = sha256()
    orders, results = Counter(), Counter()
    with gzip.open(ROOT / "seventeen.gz", "rb") as records:
        for line in records:
            digest.update(line)
            row = list(map(int, line.split()))
            validate(row)
            orders[10*row[0]] += 1
            results[offset_check.test(row)] += 1
    print("orders", dict(orders))
    print("offsets", dict(results))
    assert digest.hexdigest() == "13a1b2fab4deba5dbb76b1f42cab9dafe2cfa3c723c2d4f5f13440073a1332be"
    assert orders == {20: 234020, 30: 71694}
    assert results == {"zero apothem": 284606, "coincident lines": 21108}
    offset_check.control(ROOT.parent / "168.json")


if __name__ == "__main__":
    main()
