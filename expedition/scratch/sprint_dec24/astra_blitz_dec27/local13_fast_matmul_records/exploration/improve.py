p='deliverable/oracle_a.py'
s=open(p).read().replace('def fixed_map_facts(old):','def fixed_map_facts(old, ternary):')
s=s.replace('    check(counts == [15, 18, 21], "distinct old forms")','''    check(counts == ([17, 13, 18] if ternary else [15, 18, 21]), "distinct forms")
    if ternary:
        # U row 14 needs an extra intermediate.
        t = set(map(oriented, old[0]))
        t.update(tuple(int(i == j) for i in range(6)) for j in range(6))
        goal = oriented(old[0][13])
        check(sum(map(abs, goal)) == 5, "U row")
        for x, y in combinations_with_replacement(t, 2):
            for sign in (-1, 1):
                check(oriented([a + sign*b for a, b in zip(x, y)]) != goal, "shortcut")''')
s=s.replace('    check(len({tuple(x % 2 for x in v) for v in terminals}) == 37, "residues")','''    size = len(terminals)
    check(len({tuple(x % 2 for x in v) for v in terminals}) == size, "residues")''').replace('range(37)','range(size)')
s=s[:s.index('    check(len(triples)')] + '''    census = Counter(multiplicity.values())
    check(census == ({1: 1097, 2: 19, 3: 1} if ternary else {1: 1320, 2: 17}), "pairs")
    check(len(triples) == (6 if ternary else 5), "triples")
    for h in range(4 if ternary else 5):
        one_helper = sum(sorted(multiplicity.values(), reverse=True)[:h])
        capacity = len(triples) + one_helper + h*(h-1)//2 + h
        check(capacity < counts[2] + h, "helper bound")


''' + s[s.index('def main()'):]
s=s.replace('    for data, height, weights in [(new, 1, [40, 49, 51]), (old, 2, [54, 68, 133])]:','''    prior = load("ternary.txt")
    for data, height, weights in [(new, 1, [40, 49, 51]), (old, 2, [54, 68, 133]),
                                  (prior, 1, [60, 44, 99])] :'''.replace('] :',']:'))
s=s.replace('    fixed_map_facts(old)','    fixed_map_facts(old, False)\n    fixed_map_facts(prior, True)').replace('reference checked','fixed costs >=65, >=59')
open(p,'w').write(s)
p='deliverable/oracle_b.py'
s=open(p).read().replace('def historical_bound(terms):','def historical_bound(terms, bound):')
s=s.replace('    expect(dims, [15, 18, 21])','''    extra = 0
    if bound == 59:
        expect(dims, [17, 13, 18])
        signed = set(a)
        signed.update(tuple(int(i == j) for j in range(6)) for i in range(6))
        signed.update([tuple(-z for z in row) for row in signed])
        blocked = {target for target in a if sum(map(abs, target)) > 1 and
                   all(tuple(v-z for v, z in zip(target, row)) not in signed for row in signed)}
        expect(blocked, {(0, 1, 1, 1, -1, -1)})
        extra = 1
    else:
        expect(dims, [15, 18, 21])''')
s=s.replace('(37, False)','(len(family), False)')
s=s[:s.index('    expect(len(relations)')] + '''    expect(len(relations), 6 if extra else 5)
    expect(sum(len(pairs) == 2 for pairs in ways.values()), 19 if extra else 17)
    expect(sum(len(pairs) == 3 for pairs in ways.values()), extra)
    expect(max(map(len, ways.values())), 2 + extra)
    for h in range(22):
        capacity = len(relations) + min(h, extra) + 3*h + h*(h-1)//2
        if capacity >= dims[2] + h:
            expect(sum(dims) + extra + h + len(terms) - 16, bound)
            break
    else:
        raise RuntimeError("missing bound")


''' + s[s.index('def verify()'):]
s=s.replace('    for terms, size, limit in [(reference, 255, 2), (candidate, 140, 1)]:','''    earlier = decode("ternary.txt")
    for terms, size, limit in [(reference, 255, 2), (earlier, 203, 1), (candidate, 140, 1)]:''')
s=s.replace('    historical_bound(reference)','    historical_bound(reference, 65)\n    historical_bound(earlier, 59)').replace('reference checked','fixed costs >=65, >=59')
open(p,'w').write(s)
