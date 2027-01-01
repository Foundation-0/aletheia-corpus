"""Check the eighteen-cut search output on stdin. See Wider.md."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import islice
from multiprocessing import Pool
import sys

from check17 import ROOT, offset_check, validate


EXPECTED = {
    20: (731373, "ffce0c66919c6507692bb829665960142af2b7009cdb209b56c643348147ab09"),
    30: (382778, "ebcdcf9ae36d028181abccef908a49f4b13af1728013245e9944471be3aeccd3"),
}


def blocks(records):
    """Authenticate the records as two successive lists in direction order."""
    for order, (count, expected) in EXPECTED.items():
        digest = sha256()
        left = count
        while left:
            rows = list(islice(records, min(left, 4096)))
            assert rows, (order, "missing rows", left)
            digest.update(b"".join(rows))
            yield order, rows
            left -= len(rows)
        assert digest.hexdigest() == expected, order
    assert not records.read(1), "extra rows"


def check(block):
    order, rows = block
    results = Counter()
    for line in rows:
        row = list(map(int, line.split()))
        assert 10*row[0] == order
        validate(row, limit=23)
        results[offset_check.test(row)] += 1
    return order, results


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=1, help="number of Python workers")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    offset_check.control(ROOT.parent / "168.json")
    totals = {order: Counter() for order in EXPECTED}
    with Pool(args.j) as pool:
        for order, counts in pool.imap(check, blocks(sys.stdin.buffer)):
            totals[order].update(counts)
    for order, counts in totals.items():
        print(order, sum(counts.values()), dict(counts))
        assert sum(counts.values()) == EXPECTED[order][0]
        assert set(counts) <= {"zero apothem", "coincident lines"}


if __name__ == "__main__":
    main()
