#!/usr/bin/env python3
"""Offline finite models and independent integer dual verifier. Python standard library.
Run from any directory beside the two credited JSON fixtures listed in SHA256SUMS.
No project imports, external proof code, random choices or floating point.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, product, accumulate
from math import comb, gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
FIXTURE = "7c5d0b49bce7cfd35e2c672b280f977dae8279fe2c91ff59c97e3134c6a38413"


class Invalid(ValueError):
    """An exact gate failed."""


def require(ok, label):
    if not ok:
        raise Invalid(label)


def elements(moduli):
    return list(product(*(range(m) for m in moduli)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def dual(group, n):
    # A character is specified by phase numerators on generators modulo n.
    return list(product(*(range(0, n, n // gcd(k, n)) for k in group)))


def combine(a, b, n):
    return tuple((x + y) % n for x, y in zip(a, b, strict=True))


def in_multiple(element, group, k):
    return all(v % gcd(d, k) == 0 for v, d in zip(element, group, strict=True))


def transfer():
    family = [(2,), (3,), (4,), (5,), (6,), (8,), (16,), (2, 2), (2, 4),
              (4, 4), (2, 2, 2)]
    counts = Counter()
    by_order = {}
    witnesses = {}
    for n in (3, 4, 5, 8, 9, 16):
        m = n if n % 2 else n // 2
        table = Counter()
        for a, b in product(family, repeat=2):
            points = elements(a)
            rows = [dual(a, d) for d in b]
            targets = {x for x in dual(a, n) if all(m * t % n == 0 for t in x)}
            parity = [] if n % 2 else [tuple(m * t for t in r) for r in dual(a, 2) if any(r)]
            upper = dual(b, n)
            for matrix in product(*rows):
                # Primal calculation uses full point images. Dual calculation uses rows.
                kernel = [x for x in points if in_multiple(tuple(dot(r, x) for r in matrix), b, n)]
                erased = [x for x in kernel if in_multiple(x, a, m)]
                obstruction = [x for x in kernel if (n % 2 or in_multiple(x, a, 2))
                               and x not in erased]
                pulls = {tuple(dot(y, col) % n for col in zip(*matrix)) for y in upper}
                direct = targets & pulls
                require(len(targets) * len(erased) == len(direct) * len(kernel), 'index')
                require(direct == {y for y in targets if all(dot(y, x) % n == 0 for x in kernel)},
                        'kernel criterion')
                counts['map_order_pairs'] += 1
                counts['target_characters'] += len(targets)
                counts['direct_missing'] += len(targets - pulls)
                key = (a, b, n, matrix)
                if obstruction:
                    all_lifts = pulls.union(*(set(combine(p, e, n) for p in pulls) for e in parity))
                    require(targets - all_lifts, 'failed descent was repairable')
                    bad = min(targets - all_lifts)
                    require(any(dot(bad, x) % n for x in obstruction), 'missing witness')
                    counts['residual_missing'] += len(targets - all_lifts)
                    counts['partial_repairs_on_blocked_maps'] += len((targets & all_lifts) - direct)
                    table['blocked'] += 1
                    if n % 2 == 0:
                        witnesses.setdefault('blocked', (key, bad, obstruction[0]))
                    continue
                index, rem = divmod(len(kernel), len(erased))
                require(not rem and index & (index - 1) == 0, 'nonbinary feasible index')
                predicted = index.bit_length() - 1
                # Search all subsets up to the first successful width, including equally
                # large but misaligned comparisons. No use of predicted width to stop.
                found = None
                for k in range(len(a) + 1):
                    winners, losers = [], []
                    for obs in combinations(parity, k):
                        span = set(pulls)
                        for e in obs:
                            span |= {combine(p, e, n) for p in span}
                        (winners if targets <= span else losers).append(obs)
                    if winners:
                        found = k
                        if losers:
                            counts['matched_wrong_subsets'] += len(losers)
                            witnesses.setdefault('same_width', (key, winners[0], losers[0]))
                        break
                require(found == predicted, ('width', key, predicted, found))
                table['width_' + str(found)] += 1
                counts['repairs_on_feasible_maps'] += len(targets - direct)
        by_order[n] = dict(table)
    require(counts['direct_missing'] == counts['residual_missing'] +
            counts['partial_repairs_on_blocked_maps'] + counts['repairs_on_feasible_maps'],
            'coverage accounting')
    require(counts['matched_wrong_subsets'] and counts['residual_missing']
            and counts['repairs_on_feasible_maps'] and by_order[4]['width_3'], 'controls absent')
    return dict(counts=counts, by_n=by_order, examples=witnesses, groups=family)


def root_sum(n, phase, length):
    # For a power of two the polynomial relation is X^(n/2) = -1.
    require(n >= 2 and not n & (n - 1) and length > 0, 'cyclotomic domain')
    v = [0] * (n // 2)
    for j in range(length):
        q, r = divmod((j * phase) % n, n // 2)
        v[r] += 1 - 2 * q
    return v


def projectors():
    counts = Counter()
    for n in (2, 4, 8, 16, 32):
        for x, y in product(range(n), repeat=2):
            for length in (n - 1, n, n + 1, 2 * n - 1, 2 * n, n * n):
                v = root_sum(n, x - y, length)
                d = n // gcd(n, x - y)
                expected = [length * int(x == y)] + [0] * (n // 2 - 1)
                require((v == expected) == (length % d == 0), 'resonance')
                counts['period_cases'] += 1
                counts['off_period_leaks'] += int(v != expected)
            for lift in (1, 2, 4):
                # Reduction C_(lift*n) -> C_n sends a generator to one.
                v = root_sum(n * lift, lift * (x - y), n * lift)
                require(v == [n * lift * int(x == y)] + [0] * (n * lift // 2 - 1), 'inflation')
                counts['inflations'] += 1
            good = all(any(root_sum(n, (x - y) * g, n)) for g in (1, 2))
            bad = all(any(root_sum(n, (x - y) * g, n)) for g in (2, 4))
            require(good == (x == y) and bad == (2 * (x - y) % n == 0), 'generators')
            if n >= 8:
                counts['matched_nongenerating_false_accepts'] += int(bad and not good)
    require(counts['off_period_leaks'] > 0 and counts['matched_nongenerating_false_accepts'] > 0,
            'missing negative control')
    return dict(counts)


def rank(matrix):
    # Fraction-free row elimination over Q.
    work = [r[:] for r in matrix]
    i = 0
    for j in range(len(work[0])):
        h = next((k for k in range(i, len(work)) if work[k][j]), None)
        if h is None:
            continue
        work[i], work[h] = work[h], work[i]
        for k in range(i + 1, len(work)):
            a, b = work[i][j], work[k][j]
            work[k] = [a * x - b * y for x, y in zip(work[k], work[i], strict=True)]
        i += 1
    return i


def walsh():
    n = 8
    h = [[1 - 2 * ((i & j).bit_count() % 2) for i in range(n)] for j in range(n)]
    hist = Counter()
    for w in product((-1, 0, 1), repeat=n):
        v = [dot(w, row) for row in h]
        require([dot(v, row) for row in h] == [n * x for x in w], 'Walsh inversion')
        r = rank([[v[i ^ j] for i in range(n)] for j in range(n)])
        require(r == n - w.count(0), 'rank support')
        hist[r] += 1
    def model(pairs):
        v = [sum(a * row[t] for t, a in pairs) for row in h]
        return rank([[v[i ^ j] for i in range(n)] for j in range(n)]), len(set(v))
    controls = {
        'positive_duplicate': model(list(enumerate(range(1, 9))) + [(0, 1)]),
        'negative_duplicate': model(list(enumerate(range(1, 9))) + [(0, -1)]),
        'flat_nonzero_spectrum': model([(i, 1) for i in range(8)]),
        'repeated_label': model([(i % 7, 1) for i in range(8)]),
        'signed_nonzero': model([(i, 1 if i else -1) for i in range(8)])}
    require([v[0] for v in controls.values()] == [8, 7, 8, 7, 8]
            and controls['flat_nonzero_spectrum'][1] == 2, 'rank controls')
    return dict(histogram=dict(hist), cases=sum(hist.values()), rank_distinct_values=controls)


# Problem constants from the finite degree and prefix constraints in the
# Howe–Huffman–Kohlmeyer–Kruer archive, CC BY 4.0. The algorithm below
# enumerates partitions from their largest part, pruning by convexity.
PREFIX = (0, 14, 28, 30, 36, 44, 50, 56, 62, 70, 77, 84, 91, 98)


def partitions(slots, total, limit, cost, cap):
    if slots == 0:
        if not total and cap >= 0:
            yield ()
        return
    if slots * limit < total or cap < 0:
        return
    q, r = divmod(total, slots)
    if (slots - r) * cost(q) + r * cost(q + 1) > cap:
        return
    for last in range((total + slots - 1) // slots, min(total, limit) + 1):
        for head in partitions(slots - 1, total - last, last, cost, cap - cost(last)):
            yield head + (last,)


def profiles():
    columns = [c for c in partitions(15, 115, 13, lambda d: comb(d, 3), 3 * comb(13, 3))
               if sum(PREFIX[x] for x in c) >= 904]
    by_budget = {}
    pairs = set()
    for c in columns:
        budget = sum(PREFIX[x] for x in c)
        if budget not in by_budget:
            by_budget[budget] = list(partitions(13, 115, 15, lambda d: d * (d - 1), budget))
        pairs.update((r, c) for r in by_budget[budget])
    require(len(columns) == 750 and len(pairs) == 6019, 'profile cardinalities')
    return pairs


@cache
def types(side, neighbors, degree):
    values, counts = zip(*sorted(Counter(neighbors).items()))
    result = []
    for hist in product(*(range(c + 1) for c in counts)):
        if sum(hist) != degree:
            continue
        if side == 'row':
            if sum(k * ((v - 1) * (v - 2) // 2) for k, v in zip(hist, values, strict=True)) > 198:
                continue
        else:
            seq = [v - 1 for k, v in reversed(list(zip(hist, values, strict=True))) for _ in range(k)]
            if any(s > PREFIX[i] for i, s in enumerate(accumulate(seq), 1)):
                continue
        result.append(hist)
    return result


def verify_one(item):
    r, c = tuple(item['rows']), tuple(item['columns'])
    rd, cd = sorted(set(r)), sorted(set(c))
    a, b, mat = item['alpha'], item['beta'], item['gamma']
    require(len(a) == len(rd) == len(mat) and len(b) == len(cd)
            and all(len(row) == len(cd) for row in mat), 'shape')
    flat = a + b + [t for row in mat for t in row]
    require(all(type(t) is int for t in flat), 'integer')
    objective = dot(a, [r.count(i) for i in rd]) + dot(b, [c.count(j) for j in cd])
    require(objective < 0, 'objective')
    checks = [0, 0]
    empty = False
    for side, (keys, neighbors, offsets, coeffs) in enumerate(
            ((rd, c, a, mat), (cd, r, b, list(zip(*mat))))):
        for degree, offset, coef in zip(keys, offsets, coeffs, strict=True):
            opts = types(('row', 'column')[side], neighbors, degree)
            empty |= not opts
            checks[side] += len(opts)
            for hist in opts:
                require(offset + (1 - 2 * side) * dot(coef, hist) >= 0, ('row', 'column')[side])
    return (*checks, -objective, sum(t != 0 for t in flat), empty, max(map(abs, flat)))


def coverage(items, expected):
    keys = set()
    for case in items:
        require(all(type(v) is int for v in case['rows'] + case['columns']), 'degree')
        k = (tuple(case['rows']), tuple(case['columns']))
        require(k not in keys, 'duplicate')
        keys.add(k)
    require(keys == expected, 'coverage')


def dual_check():
    data = (ROOT / 'dual_certificates.json').read_bytes()
    require(sha256(data).hexdigest() == FIXTURE, 'fixture digest')
    records = json.loads(data)
    expected = profiles()
    coverage(records, expected)
    counts = Counter()
    margins, supports = Counter(), Counter()
    biggest = 0
    compressed = []
    for case_id, rec in enumerate(records, 1):
        rows, cols, margin, support, empty, absolute = verify_one(rec)
        counts['row_checks'] += rows
        counts['column_checks'] += cols
        counts['has_empty_type'] += int(empty)
        counts['singleton_without_empty_type'] += int(support == 1 and not empty)
        if empty and support > 1:
            short = {k: v if k in ('rows', 'columns') else
                     ([[0] * len(row) for row in v] if k == 'gamma' else [0] * len(v))
                     for k, v in rec.items()}
            for label, first, second, key in [('row', 'rows', 'columns', 'alpha'),
                                               ('column', 'columns', 'rows', 'beta')]:
                loc = next((i for i, d in enumerate(sorted(set(rec[first])))
                            if not types(label, tuple(rec[second]), d)), None)
                if loc is not None:
                    short[key][loc] = -1
                    break
            require(verify_one(short)[3] == 1, 'alternate witness')
            compressed.append(dict(case_1based=case_id, multiplier=key, slot_0based=loc,
                                   value=-1, original_support=support))
        margins[margin] += 1
        supports[support] += 1
        biggest = max(biggest, absolute)
    require((counts['row_checks'], counts['column_checks'], biggest) ==
            (1043055, 189963, 3334), 'type census')
    require(counts['singleton_without_empty_type'] == 0, 'singleton')
    rejected = []
    def negative(expected_error, fn, *args):
        try:
            fn(*args)
        except Invalid as err:
            require(str(err) == expected_error, ('wrong rejection', expected_error, str(err)))
            rejected.append(expected_error)
        else:
            raise Invalid(('accepted mutation', expected_error))
    negative('duplicate', coverage, records[:-1] + records[:1], expected)
    negative('coverage', coverage, records[1:], expected)
    rec = records[0]
    negative('objective', verify_one, dict(rec, beta=[0] * len(rec['beta'])))
    negative('shape', verify_one, dict(rec, gamma=rec['gamma'][:-1]))
    negative('integer', verify_one, dict(rec, alpha=[False] + rec['alpha'][1:]))
    rec = records[1]
    for label, key in [('row', 'alpha'), ('column', 'beta')]:
        negative(label, verify_one, dict(rec, **{key: [v - 100000 for v in rec[key]]}))
    return dict(data_sha256=FIXTURE, degree_pairs=len(records), column_profiles=750,
                minimum_margin=min(margins), maximum_margin=max(margins), maximum_abs=biggest,
                singleton_replacements=compressed, saved_nonzeros=sum(x['original_support'] - 1 for x in compressed),
                support_histogram=dict(supports), counts=dict(counts), rejected=rejected)



def extensions():
    """Exhaustive completion test using all 4-subsets of a prospective common support."""
    raw = (ROOT / 'representatives.json').read_bytes()
    require(sha256(raw).hexdigest() == '24fbfeec586954f20073d3a40ebc55befa7d290fb1092990dba67bde83b861eb',
            'representative digest')
    reps = [tuple(int(x, 2) for x in rows) for rows in json.loads(raw).values()]
    def valid(rows, bound):
        return all((a & b & c).bit_count() <= bound for a, b, c in combinations(rows, 3))
    require(len(set(reps)) == 17, 'representative count')
    mutations = 0
    for base in reps:
        require(len(base) == 8 and sum(map(int.bit_count, base)) == 63 and valid(base, 2), 'base')
        for i, row in enumerate(base):
            for j in range(14):
                if row & (1 << j):
                    continue
                more = list(base)
                more[i] |= 1 << j
                require(not valid(more, 2), 'nonmaximal representative')
                mutations += 1
    # The exceptional matrix in the paper. Row words are little-endian in column index.
    g = (1886, 6588, 10873, 13554, 2021, 6603, 10903, 13359)
    require(sum(map(int.bit_count, g)) == 64 and valid(g, 2), 'exceptional base')
    bases = [g] + [g[:i] + (x ^ (1 << j),) + g[i+1:]
                   for i, x in enumerate(g) for j in range(14) if x & (1 << j)] + reps
    require(len(set(bases)) == 82, 'base census')
    # Generate legal rows as subsets avoiding each existing pair's 4-subsets.
    # Each recursive choice updates the pair list. Equality of successive words
    # is allowed. Weight-first search and the bound are exact, including ties.
    universe = sorted(range(1 << 15), key=lambda x: (x.bit_count(), x), reverse=True)
    def extend(past, pairs, pool, start, need, slots):
        if not slots:
            return need <= 0
        for i in range(start, len(pool)):
            x = pool[i]
            if x.bit_count() * slots < need:
                break
            if any((x & pair).bit_count() > 3 for pair in pairs):
                continue
            new_pairs = pairs + tuple(x & y for y in past)
            if extend(past + (x,), new_pairs, pool, i, need - x.bit_count(), slots - 1):
                return True
        return False
    max_hist = Counter()
    total = 0
    for rows in bases:
        fixed = tuple(w + (1 << 14) for w in rows)
        need = 115 - sum(map(int.bit_count, fixed))
        initial = sorted({u & v for u, v in combinations(fixed, 2)
                          if (u & v).bit_count() >= 4}, key=int.bit_count, reverse=True)
        pool = [x for x in universe if all((x & y).bit_count() < 4 for y in initial)]
        total += len(pool)
        max_hist[pool[0].bit_count()] += 1
        require(not extend(fixed, (), pool, 0, need, 5), 'extension found')
    # A solver that always answers no must fail. Repetition is essential here.
    require(total == 500582, 'extension pool census')
    require(extend((), (), [7], 0, 15, 5) and not extend((), (), [15], 0, 20, 5),
            'extension controls')
    return dict(rejected=len(bases), allowed_row_total=total,
                maximality_flips=mutations, maximum_row_weights=dict(max_hist))


def main():
    results = dict(schema='portal-jenw1n-v1', transfer=transfer(), period=projectors(),
                   translations=walsh(), integer_duals=dual_check(), extensions=extensions(), verdict='PASS')
    payload = (json.dumps(results, sort_keys=True, indent=2) + '\n').encode()
    (ROOT / 'PORTAL_JENW1N_CERT.json').write_bytes(payload)
    # Cover only replay inputs and output. Documentation is sealed separately.
    files = [Path(__file__).resolve(), ROOT / 'dual_certificates.json', ROOT / 'representatives.json', ROOT / 'PORTAL_JENW1N_CERT.json']
    (ROOT / 'SHA256SUMS').write_text(''.join(
        sha256(f.read_bytes()).hexdigest() + '  ' + f.name + '\n' for f in files), encoding='ascii')
    print('PASS', sha256(payload).hexdigest())


if __name__ == '__main__':
    main()
