"""Export explicit certificates, recode the independent table, test a scope limit.

Run after referee_recheck.py. Only the referee code and its own receipt are used.
"""
import ast
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import runpy

root = Path(__file__).resolve().parent
api = runpy.run_path(str(root/'referee_recheck.py'))
need = api['require']


def records():
    sizes, bases, flex = {}, {}, {}
    printed = (root/'receipts/referee_recheck.plain.out').read_text().splitlines()
    need(printed[-1] == 'REFEREE PASS', 'missing clean run')
    for line in printed:
        fields = line.split(' ', 2)
        if fields[0] == 'certificates':
            sizes[int(fields[1])] = int(fields[2].split()[0])
        if fields[0] in ('bases', 'flex'):
            dest = bases if fields[0] == 'bases' else flex
            dest[int(fields[1])] = ast.literal_eval(fields[2])
    def order(group):
        return tuple(sorted((t[::-1] for t in group),
                            key=lambda t: (sum(t), len(t), tuple(-a for a in t))))
    by_d = []
    for d in range(2, 9):
        bases_here = tuple((t, 0) for t in order(bases[d]))
        r = sizes[d]-len(flex[d])-len(bases_here)
        by_d.append((d, sizes[d], r, order(flex[d]), bases_here))
    return sha256(repr(by_d).encode()).hexdigest()


def integer_factors(points):
    # The two factors are affine dependencies on disjoint vertex sets.
    matrix = [x+(1,) for x in points]
    basis = api['null_vectors'](zip(*matrix, strict=True))
    factors = []
    for vect in basis:
        scale = lcm(*(q.denominator for q in vect))
        numerators = [int(q*scale) for q in vect]
        div = gcd(*numerators)
        z = [x//div for x in numerators]
        need(any(z) and all(api['dot'](z, col) == 0 for col in zip(*matrix, strict=True)),
             'bad integer factor')
        factors.append(z)
    need(len(factors) == len(points)-len(matrix[0]) > 0, 'dimension')
    return factors


def explicit(d, parts, seed):
    points = api['locations'](d, parts, seed)
    a = sum(parts[:-1])
    return dict(d=d, parts=parts, sample=seed, points=points, cut=a,
                first_factors=integer_factors(points[:a]), last_factors=integer_factors(points[a:]),
                coordinates_sha256=sha256(repr(points).encode()).hexdigest())


def scope():
    d, t = 13, (4, 4, 7, 17)
    m = sum(t)-d-1
    extra = m*(m+1)//2-api['cost'](t)
    split = api['split_stresses'](d, t)
    over = [max(api['overlap_excess'](m, s) for s in combinations(t, k)) for k in (1, 2, 3)]
    need(0 < extra < split and max(over) <= 0 and all(p[-1] for p in api['pair_tests'](d, t)),
         'scope counterexample')
    log = StringIO()
    with redirect_stdout(log):
        rank = api['witness'](d, t, 600, rational=True, negative=True)
    return dict(d=d, parts=t, slack=extra, split=split, max_excess_O=over, rank=rank,
                rank_receipt=log.getvalue().strip())


def main():
    digest = records()
    need(digest == '29d85b318fe870486abf336b8829177c7d3967f50f12c9dea004d4602fd83703',
         'classification digest', digest)
    data = [explicit(d, t, i) for d, t in api['EXAMPLES'] for i in range(3 if d == 8 else 1)]
    data.extend(explicit(9, t, 500) for t in api['NINE'][1:])
    data.append(explicit(13, (4, 4, 7, 17), 600))
    print(json.dumps(dict(classification_digest=digest, scope=scope(), frameworks=data), indent=1))


if __name__ == '__main__':
    main()
