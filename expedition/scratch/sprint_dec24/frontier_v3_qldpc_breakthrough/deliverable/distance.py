"""Replayable exhaustive search with a separately checked logical witness."""

import subprocess
from codes import mask, echelon, reduce_row, quotient


def run(binary, rows, labels, roots, limit, costs=None):
    assert max(labels).bit_length() <= 64
    msg = [f"{len(labels)} {len(rows)} {limit} {len(roots)}"]
    msg.extend(" ".join(map(str, [len(r), *r])) for r in rows)
    msg.append(" ".join(map(str, labels)))
    msg.append(" ".join(map(str, costs or [1] * len(labels))))
    msg.extend(f"{a} {b}" for a, b in roots)
    out = subprocess.check_output([str(binary)], input="\n".join(msg) + "\n", text=True)
    nodes, zero, *word = map(int, out.split())
    return dict(limit=limit, calls=nodes, closed=zero, support=sorted(word))


def logical_labels(h, g, n):
    # The dual logicals span ker(G)/row(H). Their pairings separate
    # all words in ker(H)/row(G).
    dual = list(quotient(list(map(mask, g)), list(map(mask, h)), n))
    return [sum(((v >> i) & 1) << j for j, v in enumerate(dual)) for i in range(n)]


def check_word(word, h, g, n):
    assert word and len(set(word)) == len(word) and 0 <= min(word) <= max(word) < n
    v = mask(word)
    assert all((mask(r) & v).bit_count() % 2 == 0 for r in h)
    assert reduce_row(v, echelon(map(mask, g))) != 0


def roots_for(a):
    roots = []
    for size in a["orbits"]:
        start = roots[-1][1] if roots else 0
        roots.append((start, start + size))
    assert roots[-1][1] == a["n"]
    # Verify generators of the simultaneous translations on every block.
    if "shifts" in a:
        p = a["orbits"][0]
        generators = [(p, 1)]
    else:
        from codes import IBM

        l, m = next(v[:2] for v in IBM.values() if v[0] * v[1] * 2 == a["n"])
        generators = [(m, 1), (l * m, m)]
    for mod, step in generators:
        for checks in [a["X"], a["Z"]]:
            assert {tuple(sorted(row)) for row in checks} == {
                tuple(sorted(q // mod * mod + (q + step) % mod for q in row))
                for row in checks
            }
    return roots


def proof(binary, a, sector):
    d, n = a["target"], a["n"]
    g, h = a[sector], a["Z" if sector == "X" else "X"]
    if "orbits" not in a:
        lines = [[i * d + j for j in range(d)] for i in range(d)]
        if sector == "Z":
            lines = list(map(list, zip(*lines)))
        for line in lines:
            check_word(line, h, g, n)
        assert len(set(sum(lines, []))) == d * d
        return dict(lower=d, upper=d, disjoint_lines=lines, support=lines[0])
    labels = logical_labels(h, g, n)
    assert len(echelon(labels)) == a["k"] <= 64
    roots = roots_for(a)
    low = run(binary, h, labels, roots, d - 1)
    assert not low["support"], low
    high = run(binary, h, labels, roots, d)
    check_word(high["support"], h, g, n)
    assert len(high["support"]) == d
    return dict(
        lower=d,
        upper=d,
        exclusion=low,
        support=high["support"],
        positive_calls=high["calls"],
    )
