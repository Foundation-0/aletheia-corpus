from pathlib import Path
a=Path('work/old/src/exhaust.py').read_text().replace('n, witness):','n, witness, period):').replace('    visits = 0','''    last = {}
    for index, syndrome in enumerate(columns):
        last[syndrome] = last.get(syndrome, 0) | (1 << index)
    visits = 0''').replace('        # Greedy','''        if remaining == 1:
            pool = last.get(residual, 0) & ~excluded
            while pool:
                single = pool & -pool
                dfs(0, support | single, 0, 0)
                pool ^= single
            return
        # Greedy''').replace('    for q in range(n):\n        dfs(columns[q], 1 << q, (2 << q) - 1, witness.bit_count() - 2)','''    cap = witness.bit_count() - 1
    if all(c.bit_count() % 2 for c in columns):
        cap -= cap % 2
    for q in range(0, n, period):
        dfs(columns[q], 1 << q, (2 << q) - 1, cap - 1)''').replace('    n = a["n"]','''    n = a["n"]
    p = a["period"]
    require(all(type(a[key]) is int and a[key] > 0
                for key in ("n", "period", "k", "d", "w", "dx", "dz")), "parameters")
    require(n % p == 0 and 5 <= a["w"] <= 8, "period or weight")
    require(a["d"] == min(a["dx"], a["dz"]) >= 8, "distance")
    require(set(a["checks"]) == set(a["witness"]) == {"X", "Z"}, "sectors")''').replace('        mask = 0','''        require(isinstance(row, list) and row, "empty support")
        mask = 0''').replace('    stats = {}','''    # Rotate each block by one position. Both multisets must be invariant.
    for matrix in (x, z):
        table = Counter(matrix)
        rotate = [1 << (i // p * p + (i + 1) % p) for i in range(n)]
        require(Counter(sum(rotate[q] for q in range(n) if row >> q & 1)
                        for row in matrix) == table, "broken rotation")
    stats = {}''').replace('pack(a["witness"][s]))','pack(a["witness"][s]), p)').replace('stats[s]["d"] == a["d"]','stats[s]["d"] == a["d" + s.lower()]').replace('    return dict(n=n,','    require(degree <= a["w"], "degree")\n    return dict(n=n,').replace('    for file in sorted(Path("data/codes").glob("*.json")):', '''    import sys
    files = list(map(Path, sys.argv[1:])) or sorted(Path("data/codes").glob("*.json"))
    require(files, "no data")
    for file in files:''')
b=Path('work/old/src/join.py').read_text().replace('two or three','two').replace('dual, width):','dual, width, step):').replace('    word = sum','    demand(isinstance(w, list) and all(type(j) is int and j in range(width) for j in w))\n    word = sum').replace(' For deeper runs include all triples.','').replace('    depth = 3 if len(w) >= 12 else 2','    depth = 2')
b=b[:b.index('            if depth == 3:')]+b[b.index('\n    cover ='):];b=b.replace('    stack = [(normal[j], flips[j], flips[j]-1, len(w)-2) for j in range(width)]','''    limit = len(w) - 1
    if limit & 1 and not any(x.bit_count() % 2 == 0 for x in normal):
        limit -= 1
    stack = [(normal[j], flips[j], flips[j]-1, limit-1)
             for j in range(step-1, width, step)]''').replace('    cx, cz = transpose(u, n), transpose(v, n)','''    step = a["period"]
    demand(set(a["checks"]) == {"X", "Z"} and sorted(a["witness"]) == ["X", "Z"])
    for key in "n k dx dz d w period".split():
        demand(type(a[key]) == int and a[key] >= 1)
    demand(n % step == 0 and a["w"] in range(5, 9) and a["d"] >= 8)
    cx, cz = transpose(u, n), transpose(v, n)
    # Translation one place backwards in every column block and row block.
    for block in (u, v):
        demand(len(block) % step == 0)
        for index, row in enumerate(block):
            demand(type(row) is list)
            before = index - 1 if index % step else index + step - 1
            demand(sorted(j-1 if j % step else j+step-1 for j in row) == sorted(block[before]))''').replace(', dx, n)',', dx, n, step)').replace(', dz, n)',', dz, n, step)').replace('    demand(x["distance"] == z["distance"] == a["d"])','''    demand((x["distance"], z["distance"]) == (a["dx"], a["dz"]))
    demand(min(x["distance"], z["distance"]) == a["d"])
    demand(all(l.bit_count()+r.bit_count() <= a["w"] for l, r in zip(cx, cz)))''').replace('    for f in sorted(Path("data/codes").glob("*.json")):', '''    from sys import argv
    inputs = [Path(s) for s in argv[1:]] if len(argv) > 1 else sorted(Path("data/codes").glob("*.json"))
    demand(len(inputs) > 0)
    for f in inputs:''')
for k,s in [('a',a),('b',b)]:Path('deliverable/oracle_'+k+'.py').write_text(s)
