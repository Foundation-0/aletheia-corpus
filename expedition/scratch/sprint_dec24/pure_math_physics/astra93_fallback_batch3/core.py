"""Exact binary slice and integral orbit checks on the shipped Lean data."""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path

BASE = Path(__file__).resolve().parents[2] / 'play2_open_frontier'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def load(study, name, key):
    path = BASE / study / 'deliverable' / (name + '.lean')
    decl = path.read_text().split('def ' + key + ' :', 1)[1]
    raw = decl.split(':=', 1)[1].split('\n\n', 1)[0].strip()
    return literal_eval(raw.replace('false', 'False').replace('true', 'True'))


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def slices():
    table = load('fmm_tcore_lean', 'TcoreRank/Data', 'coreTable')
    matrices = [[sum((v % 2) << j for j, v in enumerate(row)) for row in m] for m in table]
    out = [[0]*8]
    for m in matrices:
        out += [[a ^ b for a, b in zip(m, s)] for s in out]
    return out


def inverse_action(rows):
    work = [x + (1 << (i + 8)) for i, x in enumerate(rows)]
    for i in range(8):
        j = next(j for j in range(i, 8) if work[j] >> i & 1)
        work[i], work[j] = work[j], work[i]
        for j in range(8):
            if i != j and work[j] >> i & 1:
                work[j] ^= work[i]
    check([x % 256 for x in work] == [1 << i for i in range(8)], 'inverse')
    return [sum(((row >> 8 & v).bit_count() % 2) << i
                for i, row in enumerate(work)) for v in range(256)]


def dot(x, y):
    return (x & y).bit_count() % 2


def geometry():
    matrices = slices()
    full = {i for i, m in enumerate(matrices) if rank(m) == 8}
    planes = {tuple(sorted((x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z)))
              for x, y, z in combinations(full, 3)
              if {x ^ y, x ^ z, y ^ z, x ^ y ^ z} <= full}
    tight = set().union(*planes)
    allowed = [a for a in range(1, 256) if all(any(dot(a, x) for x in p) for p in planes)]
    inv = {x: inverse_action(matrices[x]) for x in tight}
    return planes, tight, allowed, inv


def multiply(a, b):
    return [sum(a[4*i+k]*b[4*k+j] for k in range(4)) for i in range(4) for j in range(4)]


def trace_product(matrices):
    out = matrices[0]
    for matrix in matrices[1:]:
        out = multiply(out, matrix)
    return sum(out[::5])


def data(key):
    return load('fmm_rigidity_lean', 'FmmRigidity/Data444', key)


def conflicts():
    from itertools import permutations
    from functools import lru_cache
    u, v, w, B, A = map(data, ['u2', 'v2', 'w1', 'fractional', 'integral'])
    terms = load('fmm_tcore_lean', 'TcoreRank/Data', 'termsA')
    check(len(A) == len(terms) == 32 and sorted(A+B) == list(range(48)), 'partition')
    check(all(u[i] == [2*x for x in a] and v[i] == [2*x for x in b] and w[i] == c
              for i, (a, b, c) in zip(A, terms)), 'fixed terms disagree')
    edges = data('edges')
    for i, j, flag in edges:
        a, b = (i, j) if flag else (j, i)
        check(trace_product([u[i], v[i], w[a], u[j], v[j], w[b]]) == 8, 'edge')
    groups = {}
    for j in B:
        groups.setdefault(frozenset(i for i, b, _ in edges if b == j), []).append(j)
    check(len(groups) == 2 and set.union(*map(set, groups)) == set(A), 'blocks')

    @lru_cache(None)
    def block(i, j, k):
        return multiply(multiply(u[i], v[j]), w[k])

    def conflict(i, j, k):
        for a, d, g in permutations((i, j, k)):
            for c, f, h in permutations((i, j, k)):
                if trace_product([block(i,a,c), block(j,d,f), block(k,g,h)]) % 64:
                    return True
        return False

    def forbidden(t):
        i, j, k = t
        return conflict(i, j, k) or conflict(j, i, k)

    for blocked, bs in groups.items():
        free = sorted(set(A) - blocked)
        bad = [t for t in combinations(bs + free, 3) if t[0] in bs and forbidden(t)]
        check(len(bs) == 8 and len(free) == 16, 'group sizes')
        counts = Counter(sum(x in bs for x in t) for t in bad)
        check(counts == {1: 384, 2: 256}, 'forbidden triples')
        out = Counter()
        for mask in range(1, 1 << len(bs)):
            selected = {x for i, x in enumerate(bs) if mask >> i & 1}
            excluded = [{x for x in t if x not in bs} for t in bad if all(x in selected or x in free for x in t)]
            if set() in excluded:
                continue

            @lru_cache(None)
            def maxsize(nodes):
                for pair in excluded:
                    if pair <= nodes:
                        return max(maxsize(nodes - {x}) for x in pair)
                return len(nodes)

            out[len(selected), maxsize(frozenset(free))] += 1
        maxima = [max(a for b, a in out if b == i) for i in range(1, 9)]
        check(maxima == [10, 8, 8, 8, 0, 0, 0, 0], 'mixed bound')
        print('B group', bs, 'A caps', maxima)


def obstruction():
    planes, tight, allowed, inv = geometry()
    check(all(any(m) for m in slices()[1:]), 'noninjective flattening')
    check((len(planes), len(tight), len(allowed)) == (16, 52, 89), 'plane filters')
    # Bit c of masks[y] is one iff c^T y = 1.
    masks = [sum(dot(c, y) << c for c in range(256)) for y in range(256)]
    passing = []
    triples = 0
    for a in allowed:
        active = [inv[x] for x in tight if dot(a, x)]
        count = 0
        for b in range(1, 256):
            mask = (1 << 256)-1
            for matrix in active:
                mask &= masks[matrix[b]]
            count += mask.bit_count()
        if count:
            passing.append(a)
            triples += count
    kernel = [x for x in range(1, 256) if not any(dot(a, x) for a in passing)]
    check((len(passing), triples, rank(passing)) == (41, 6216, 6), 'rank-14 obstruction')
    print('Tcore surviving factors', len(passing), 'rank', rank(passing), 'annihilator', kernel)


if __name__ == '__main__':
    obstruction()
    conflicts()
