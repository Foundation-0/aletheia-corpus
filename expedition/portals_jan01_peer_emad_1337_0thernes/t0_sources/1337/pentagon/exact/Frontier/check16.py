"""Check the signed records or the final C++ output at sixteen cuts."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'Compass'))
import offset_check


def two_mirrors(row):
    """Return the directions where the singleton map squares to the identity on a line."""
    m, family, h, b, c, n, k = row[:7]
    assert (m, family, h) == (2, 3, 0)
    assert n in (19, 20) and k == 20 and len(row) == 7+k+4*n
    dirs = row[7:7+k]
    assert dirs == [i//2 for i in range(k)]
    ids = row[7+k:]
    for start in range(0, 4*n, n):
        slots = ids[start:start+n]
        assert min(slots) >= 0 and max(slots) < k and len(set(slots)) == n
    f = dict(zip(ids[2*n:3*n], ids[3*n:]))
    assert all((dirs[x]+dirs[y]-b-c) % (5*m) == 0 for x, y in f.items())
    return {dirs[x] for x, y in f.items() if f.get(y) == x}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--survivors', type=Path,
                        help='check only the plain text output of the C++ geometry pass')
    args = parser.parse_args()
    if args.survivors:
        left = args.survivors.read_bytes().splitlines(keepends=True)
    else:
        counts = Counter()
        digest = sha256()
        left = []
        with gzip.open(ROOT / 'sixteen.gz', 'rb') as stream:
            for line in stream:
                digest.update(line)
                result = offset_check.test(list(map(int, line.split())))
                counts[result] += 1
                if result == 'survives':
                    left.append(line)
        print('offsets', dict(counts))
        assert digest.hexdigest() == 'a1130796266b412926b39752c36f0e293c44c75024f533e0220ec71530e09772'
        assert counts == {'zero apothem': 91389, 'coincident lines': 14158, 'survives': 30}
        offset_check.control(ROOT.parent / '168.json')

    groups = Counter()
    for line in left:
        row = list(map(int, line.split()))
        fixed = two_mirrors(row)
        assert len(fixed) == 10
        groups[tuple(row[3:5])] += 1
    assert groups == {(1, 6): 8, (1, 14): 9, (2, 3): 4, (2, 7): 9}
    assert sha256(b''.join(left)).hexdigest() == '6e42dda2aff07432c0ccf7f1b6c7d52435f3aef199505b103c4310f89b702313'
    print('forced reflections', len(left), dict(groups))


if __name__ == '__main__':
    main()
