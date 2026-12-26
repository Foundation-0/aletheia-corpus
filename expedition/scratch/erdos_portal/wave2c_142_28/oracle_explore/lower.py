"""Check the maximal number of compatible linear forms by exact cover."""

from itertools import combinations
from math import prod


def covers(points, anchored=False):
    """Primary columns are points, secondary columns are unordered pairs."""
    columns = {p: 0 for p in points}
    columns.update({frozenset(pair): 0 for pair in combinations(points, 2)})
    rows = []
    labels = []
    for p in points:
        for v in range(1, 16 if anchored else 32):
            if anchored and (p & v).bit_count() % 2 == 0:
                continue
            line = [p]
            for q in points:
                if p != q and ((p ^ q) & v).bit_count() % 2 == 0:
                    line.append(frozenset((p, q)))
            if not anchored and len(line) > 12:
                continue
            for c in line:
                columns[c] |= 1 << len(rows)
            rows.append(line)
            labels.append((p,v))
    good = []
    for line in rows:
        mask = 0
        for c in line:
            mask |= columns[c]
        good.append(~mask)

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
            answer = search(live & good[i], rest)
            if answer is not None:
                return [labels[i]] + answer
            choices ^= 1 << i
        return None

    return search((1 << len(rows)) - 1, frozenset(columns[p] for p in points))

def reps():
    types = {}
    for r in (3,4,5):
        frame = {0} | {2**i for i in range(r)}
        for extra in combinations(set(range(2**r))-frame, 6-r):
            missing = frame.union(extra)
            shape = []
            for i in (4,6):
                for subset in combinations(missing, i):
                    a=0
                    for x in subset:
                        a ^= x
                    if a==0:
                        shape.append(i)
            types.setdefault(tuple(shape), missing)
    return types

for r in (5,4,3):
    frame = {0} | {2**i for i in range(r)}
    seen = set()
    for extra in combinations(sorted(set(range(2**r))-frame), 7-r):
        missing = frame.union(extra)
        shape = []
        for i in (4,6,8):
            for subset in combinations(missing, i):
                a=0
                for x in subset:
                    a ^= x
                if a==0:
                    shape.append(i)
        if tuple(shape) in seen: continue
        seen.add(tuple(shape))
        print(shape, missing,flush=True)
        solution = covers(set(range(32))-missing)
        if solution:
            print(solution,flush=True)
            quit()
