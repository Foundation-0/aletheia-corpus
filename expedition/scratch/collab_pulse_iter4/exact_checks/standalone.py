from ast import Assert, parse, walk
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parent.parent


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def apply(operator, vector):
    result = defaultdict(int)
    for basis, weight in vector.items():
        for target, value in operator[basis].items():
            result[target] += weight * value
    return {target: value for target, value in result.items() if value}


def combined(*summands):
    output = defaultdict(int)
    for coefficient, vector in summands:
        for target, value in vector.items():
            output[target] += coefficient * value
    return {target: value for target, value in output.items() if value}


def signed_support_algebra(t):
    h = t // 2
    ports = set(range(t))
    basis = list(combinations(range(t), h))
    exchange, closure = {}, {}
    for support in basis:
        missing = ports.difference(support)
        exchange[support] = {
            replacement: (-1) ** (i + replacement.index(new))
            for i in range(h) for new in missing
            for replacement in [tuple(sorted(support[:i] + (new,) + support[i + 1:]))]
        }
        closure[support] = {}
        for disjoint in combinations(sorted(missing), h):
            word = support + disjoint + tuple(sorted(missing.difference(disjoint)))
            inversions = sum(a > b for a, b in combinations(word, 2))
            closure[support][disjoint] = (-1) ** inversions

    for s in basis:
        unit = {s: 1}
        e, c = exchange[s], closure[s]
        e2, c2 = apply(exchange, e), apply(closure, c)
        ec, ce = apply(exchange, c), apply(closure, e)
        if t % 2:
            require(e2 == combined((h * (h + 1), unit), (1, e)), ('odd E²', s))
            require(c2 == combined((h + 1, unit), (-1, e)), ('odd C²', s))
            require(ec == ce == combined((-h, c)), ('odd EC', s))
        else:
            require(e2 == {s: h * h} and c2 == unit, ('even squares', s))
            require(ec == combined((-1, ce)), ('even anticommutation', s))
    return [t, len(basis)]


def pair_quotients_and_isotropic_bound():
    # Distinct kernels on pair fibers give all pairs of field residues.
    quotient_counts = []
    for p in (2,3):
        vectors=list(product(range(p), repeat=3))
        nonzero_forms=vectors[1:]
        independent=0
        for a,b in combinations(nonzero_forms,2):
            if any(tuple((k*x)%p for x in a)==b for k in range(1,p)):
                continue
            images={(sum(x*y for x,y in zip(a,v))%p, sum(x*y for x,y in zip(b,v))%p)
                    for v in vectors}
            require(len(images)==p*p, ('pair quotient surjectivity',p,a,b))
            independent+=1
        quotient_counts.append([p,independent])

    # Enumerate isotropic subspaces by extending each existing one.
    maxima=[]
    for r in range(1,4):
        mask=(1<<r)-1
        def pairing(a,b):
            return (((a&mask)&(b>>r)).bit_count() + ((b&mask)&(a>>r)).bit_count()) % 2
        spaces={frozenset({0})}
        maximum=0
        while spaces:
            maxima_for_dimension={frozenset((*space, *(x^v for x in space)))
                for space in spaces for v in range(1,1<<(2*r))
                if v not in space and all(not pairing(v,x) for x in space)}
            if not maxima_for_dimension:
                break
            maximum+=1
            spaces=maxima_for_dimension
        require(maximum==r, ('isotropic dimension',r,maximum))
        maxima.append([r,maximum,2**(r+1)])
    return [quotient_counts,maxima]



def determinant(rows):
    matrix = [list(map(Q, row)) for row in rows]
    value = Q(1)
    for index, row in enumerate(matrix):
        pivot = next((j for j in range(index, len(matrix)) if matrix[j][index]), None)
        if pivot is None:
            return 0
        if pivot != index:
            matrix[index], matrix[pivot] = matrix[pivot], matrix[index]
            row = matrix[index]
            value = -value
        value *= row[index]
        for later in matrix[index + 1:]:
            ratio = later[index] / row[index]
            later[index:] = [a - ratio * b for a, b in zip(later[index:], row[index:])]
    return value


def dummy_factor():
    counts = []
    for loads in (tuple(range(7)), (0, 1, 3, 4, 8, 10, 13), tuple(range(11))):
        t = len(loads)
        g = (t + 1) // 2 + 1
        Vandermonde = prod(b - a for a, b in combinations(loads, 2))
        falling = [[prod(x-j for j in range(i)) for x in loads] for i in range(t)]
        require(determinant(falling) == Vandermonde, loads)
        if loads == tuple(range(t)):
            aut = prod(prod(range(1, i + 1)) for i in range(1, t))
            counts.append([t, Q((10 - 6) * 2 * 4 ** g * Vandermonde, aut)])
            require(counts[-1][1] == 8 * 4 ** g, g)
    return [[t, str(count)] for t, count in counts]


def lattice_paths(length, path=((0, 0),)):
    if len(path) == length + 1:
        yield path[1:]
        return
    x, y = path[-1]
    for a, b in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
        if (a,b) not in path:
            yield from lattice_paths(length, path + ((a,b),))


def rich_lines(points, h):
    lines = set()
    for (x,y), (u,v) in combinations(points,2):
        a,b = v-y,x-u
        d = gcd(a,b)
        a,b = a//d,b//d
        if a < 0 or (a == 0 and b < 0):
            a,b = -a,-b
        lines.add((a,b,a*x+b*y))
    return {line for line in lines
            if sum(line[0]*x+line[1]*y == line[2] for x,y in points) > h}


def chebyshev(x, degree):
    a,b = Q(1),x
    for _ in range(degree):
        a,b = b,2*x*b-a
    return a


def marble_moments():
    cases = []
    for length in range(3, 8):
        paths = list(lattice_paths(length))
        for h in range(1, length):
            profiles = [rich_lines(points,h) for points in paths]
            histogram = Counter(map(len, profiles))
            bound = Q(4*length,h) + Q(32*length*length,h**3) + 2
            require(max(histogram) <= bound, ('rich-line cap', length, h))
            arg = lambda x: (bound + 1 - 2*x) / (bound - 1)
            for degree in range(1, 6):
                moments = [sum(number * size ** i for size, number in histogram.items())
                           for i in range(degree+1)]
                last, current = moments, [
                    ((bound + 1)*a - 2*b)/(bound - 1) for a,b in zip(moments,moments[1:])]
                for _ in range(2, degree+1):
                    last,current = current, [2*((bound+1)*a-2*b)/(bound-1)-old
                                             for a,b,old in zip(current,current[1:],last)]
                value = sum(number*chebyshev(arg(size),degree) for size,number in histogram.items())
                require(current[0] == value, ('moment recurrence',length,h,degree))
                detector = lambda size: 1-chebyshev(arg(size),degree)/chebyshev(arg(0),degree)
                require(detector(0) == 0, 'zero')
                require(all(abs(detector(size)-1) <= 1/chebyshev(arg(0),degree)
                            for size in histogram if size), ('normalized bound',length,h,degree))
            if length == 3 and h == 1:
                union = sorted(set.union(*profiles))
                direct = sum(sum(a in r and b in r for r in profiles) for a,b in product(union,repeat=2))
                require(direct == sum(len(r)**2 for r in profiles), 'ordered moments with repetition')
        cases.append([length,len(paths)])
    return cases


def archive_table():
    root=ROOT/'source/rank31'
    import re
    rows=re.findall(r"\\rid\{(\d+)(?:--(\d+))?\}&([012]{36})",
                    (root/'coordinates.tex').read_text())
    require(len(rows)==107,'printed rows')
    for i,label in enumerate('AB'):
        data=json.loads((root/f'{label}.json').read_text())
        table={j:word for x,y,word in rows[i:94:2]+rows[94:] for j in range(int(x),int(y or x)+1)}
        expect={j:''.join(map(str,v+[h]))
                for j,(v,h) in enumerate(zip(data['coordinates'],data['height'],strict=True),1)}
        require(len(table)==73 and table==expect,label)


def run_checks():
    upstream = [ROOT/'source/rank31/independent31.py', ROOT/'exact_checks/saxton_exact.py']
    for n in (2574,2575,2576):
        upstream.extend(sorted((ROOT/f'source/solved-conjectures/pr_{n}/research').glob('*/check.py')))
    for path in [Path(__file__), *upstream]:
        require(not any(isinstance(node,Assert) for node in walk(parse(path.read_text()))), f'bare assert in {path}')
    print('signed support algebra', [signed_support_algebra(t) for t in (8,9)])
    print('pair quotients and isotropic dimension',pair_quotients_and_isotropic_bound())
    print('dummy-port determinant',dummy_factor())
    print('marble-walk cap and moment tests',marble_moments())
    B = 2**54
    require(Q(B,B-1)-1 < Q(1,2**53), 'binary64 rounds this ratio to one')
    require(-(-B//(B-1)) == 2,'exact upward rounding')
    archive_table()
    for path in upstream:
        print(path.relative_to(ROOT))
        runpy.run_path(str(path),run_name='__main__')
    print('STAGE1 PASS')


if __name__=='__main__':
    run_checks()
    import resource
    import sys
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    require(peak < 100 * 1024, f'peak RSS {peak} KiB')
    print(peak,file=sys.stderr)
