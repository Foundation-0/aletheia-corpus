from pathlib import Path
p=Path('deliverable/src/oracle.py')
s=p.read_text()
s=s[:s.index('    # The complement')]+'''    # With no repeated row pair each selected qubit is the unique
    # intersection of its incident checks. Delete those intersections
    # while packing odd rows, then restore them on backtracking.
    keep, options = [0], [[]]
    for i, row in enumerate(rows):
        mask = 1 << i
        for q in row:
            other = cols[q] ^ (1 << i)
            require(not (mask & other), 'repeated intersection')
            mask |= other
        keep.append(~mask)
        options.append([])
    changes = []
    for q, (x, bit) in enumerate(single):
        pending = x
        ops = []
        while pending:
            idx = pending.bit_length()
            pending ^= 1 << (idx-1)
            if pending:
                ops.append((idx, pending))
        while len(ops) < 2:
            ops.append((0, 0))
        require(len(ops) == 2, 'degree')
        (a, b), (c, d) = ops
        changes.append((x, bit, a, b, c, d))
    for i, row in enumerate(rows):
        options[i+1] = [changes[q] for q in reversed(row)]
''' +s[s.index('    count = hits'):]
s=s.replace('for x, bit in options[pivot]:','for x, bit, a, b, c, d in options[pivot]:').replace('                visit(s ^ x, live, word | bit, left - 1)','''                keep[a] ^= b
                keep[c] ^= d
                visit(s ^ x, live, word | bit, left - 1)
                keep[c] ^= d
                keep[a] ^= b''')
s=s.replace('        visit(cols[q], available ^ (1 << q), 1 << q, bound - 1)','''        x, bit, a, u, c, v = changes[q]
        keep[a] ^= u
        keep[c] ^= v
        visit(x, available ^ bit, bit, bound - 1)
        keep[c] ^= v
        keep[a] ^= u
        for _, _, a, u, c, v in changes[b:b+period]:
            keep[a] ^= u
            keep[c] ^= v''')
p.write_text(s)
