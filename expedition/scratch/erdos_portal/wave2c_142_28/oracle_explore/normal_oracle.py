"""Independent exact cover check of compatible binary normals."""

import json
from functools import reduce
from itertools import combinations
from operator import xor


def cover(points, anchored=False):
    """Cover each point once and each unordered pair at most once.

    A row chooses the normal at p. It occupies the pairs {p,q} on which
    this normal fails to separate p and q. No two rows can occupy a pair.
    Each column is stored as a bit mask of the rows containing it.
    """
    points = sorted(points)
    columns = {p: 0 for p in points}
    columns.update({frozenset(pair): 0 for pair in combinations(points, 2)})
    rows = []
    labels = []
    for p in points:
        for v in range(1, 16 if anchored else 32):
            if anchored and (p & v).bit_count() % 2 == 0:
                continue
            row = [p]
            for q in points:
                if p != q and ((p ^ q) & v).bit_count() % 2 == 0:
                    row.append(frozenset((p, q)))
            # After translating p to zero in its hyperplane, all the
            # other points there must have anchored restricted normals.
            if not anchored and len(row) > 12:
                continue
            for col in row:
                columns[col] |= 1 << len(rows)
            rows.append(row)
            labels.append((p, v))

    compatible = []
    for row in rows:
        conflicts = 0
        for col in row:
            conflicts |= columns[col]
        compatible.append(~conflicts)

    def search(live, todo):
        if not todo:
            return []
        count = len(rows) + 1
        for col in todo:
            n = (live & col).bit_count()
            if n == 0:
                return None
            if n < count:
                best = col
                count = n
        rest = todo - {best}
        choices = best & live
        while choices:
            i = choices.bit_length() - 1
            answer = search(live & compatible[i], rest)
            if answer is not None:
                return [labels[i]] + answer
            choices ^= 1 << i
        return None

    primary = frozenset(columns[p] for p in points)
    return search((1 << len(rows)) - 1, primary)


def representatives():
    """Classify the seven omitted points by affine dependence weights.

    At affine dimension three the holes omit one point of a three-flat.
    At dimension five there is one nonempty relation. At dimension four
    the weights of two generators and their sum fix both support sizes
    and their intersection. Any two of the three relations generate.
    Matching the relations up to permutation identifies the configurations
    by an affine map, since they are the kernel after appending a row of ones.
    """
    types = {}
    for d in (3, 4, 5):
        frame = {0} | {2**i for i in range(d)}
        for extra in combinations(sorted(set(range(2**d)) - frame), 6 - d):
            holes = frame.union(extra)
            weights = tuple(k for k in (4, 6)
                            for subset in combinations(holes, k)
                            if reduce(xor, subset) == 0)
            types.setdefault(weights, holes)
    return types


def verify():
    # The three omitted nonzero points have rank two or three.
    base = set(range(1, 16))
    for triple in ({1, 2, 3}, {1, 2, 4}):
        if cover(base - triple, anchored=True) is not None:
            raise AssertionError("twelve anchored points")
    if not any(cover(base.difference(holes), anchored=True)
               for holes in combinations(sorted(base), 4)):
        raise AssertionError("no anchored lower witness")

    types = representatives()
    if set(types) != {(4,) * 7, (4, 4, 4), (4, 4, 6), (4,), (6,)}:
        raise AssertionError("unexpected dependence weights")
    space = set(range(32))
    for holes in types.values():
        if cover(space - holes) is not None:
            raise AssertionError("twenty-five compatible points")

    selected = space - {*range(7), 8}
    witness = dict(cover(selected) or [])
    if set(witness) != selected or len(witness) != 24:
        raise AssertionError("missing lower witness")
    for p, q in combinations(witness, 2):
        delta = p ^ q
        if all(bin(witness[x] & delta).count("1") % 2 == 0 for x in (p, q)):
            raise AssertionError("incompatible normals")
    return {"anchored": 11, "compatible": len(witness), "types": len(types)}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
