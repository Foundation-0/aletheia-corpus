"""Positive roots in types E7 and E8, with the numbering of Section 3."""

MARKS = {
    7: (2, 2, 3, 4, 3, 2, 1),
    8: (2, 3, 4, 6, 5, 4, 3, 2),
}


def positive_roots(n):
    """Return tuples indexed by the finite nodes 1,...,n. Slot 0 is zero."""
    adjacent = [[] for i in range(n + 1)]
    for a, b in [(1, 3), (2, 4)] + [(i, i + 1) for i in range(3, n)]:
        adjacent[a].append(b)
        adjacent[b].append(a)

    roots = {tuple(int(i == j) for i in range(n + 1)) for j in range(1, n + 1)}
    pending = list(roots)
    while pending:
        root = pending.pop()
        for i in range(1, n + 1):
            pairing = 2 * root[i] - sum(root[j] for j in adjacent[i])
            if pairing < 0:
                assert pairing == -1
                new = root[:i] + (root[i] + 1,) + root[i + 1:]
                if new not in roots:
                    roots.add(new)
                    pending.append(new)

    assert len(roots) == {7: 63, 8: 120}[n]
    assert max(roots, key=sum)[1:] == MARKS[n]
    return sorted(roots)
