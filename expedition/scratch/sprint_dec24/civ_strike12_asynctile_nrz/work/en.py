from pathlib import Path
f=Path('energy.py')
s=f.read_text().replace('ASYNC, SYNC, HERE','family, HERE').replace('SEED = 20261226','''SEED = 20261226


def configure(width):
    global ASYNC, SYNC, K
    K = width
    ASYNC, SYNC = family(K)[:2], family(K)[2:]


configure(4)''')
s=s.replace('for k in range(4)]','for k in range(K)]',1)
i=s.index('def close(')
j=s.index('# ---------',i)
s=s[:i]+'''def periodic(name):
    """Append 40 active products without changing the mask class or leaving a carry across periods."""
    rng = Random(SEED)
    tiles = []
    for _ in range(2000):
        a, b = ([rng.randint(1, 255) for _ in range(K)] for _ in range(2))
        if name == "2:4":
            for i in range(0, K, 4):
                for j in rng.sample(range(i, i + 4), 2):
                    b[j] = 0
        tiles.append((pack(a), pack(b)))
    target = ((-sum(dot(a, b) for a, b in tiles)) & MASK) + MASK + 1
    units, rest = divmod(target - 1, 255)
    pairs = [(1, rest + 1)]
    for i in range(39, 0, -1):
        pairs.append((255, units // i))
        units -= units // i
    while pairs:
        row = [pairs.pop() if name == "dense" or k % 4 < 2 else (1, 0) for k in range(K)]
        tiles.append(tuple(pack(v) for v in zip(*row)))
    return tiles


'''+s[j:]
s=s.replace('        self.tag = "nz" in self.ports','''        self.tag = "nz" in self.ports
        self.leaf = F(self.cap, self.sinks)
        if not self.sync:
            gated = load(SYNC[1 + self.tag])
            self.leaf = F(sum(loads(gated).values()), sum(c[0] in ("ICG", "DFF") for c in gated["cells"]))''').replace('tree = r * F(net.cap, net.sinks)','tree = r * net.leaf').replace('Three internal nets of the Muller gate and its feedback pin move once per token.', 'Three internal nets, feedback and the two additional Muller input loads.').replace('out[0] += 4 * n','out[0] += 6 * n')
s=s.replace('with two drain slots','with one drain slot').replace('(2 if net.sync else 0)','(1 if net.sync else 0)').replace('    need(acc == sum(dot', '    need(acc == sum(dot')
s=s.replace('pairs = [m for m in range(16) if m.bit_count() == 2]', 'pairs = [m for m in range(16) if m.bit_count() == 2]').replace('        m = rng.choice(pairs)\n        return [m >> k & 1 for k in range(4)]','        return [m >> k & 1 for _ in range(K // 4) for m in [rng.choice(pairs)] for k in range(4)]').replace('rng.random() * 100 >= q for _ in range(4)','rng.randrange(100) >= q for _ in range(K)').replace('ones = [1] * 4','ones = [1] * K').replace('ones if rng.random() < .25 else [0] * 4','[v for _ in range(K // 4) for v in ([1] * 4 if rng.randrange(4) == 0 else [0] * 4)]')
i=s.index('def region('); j=s.index('PAIRS =',i)
s=s[:i]+s[j:]
i=s.index('    rng = Random(SEED)',s.index('def measure()')); j=s.index('        coeff = stationary',i)
s=s[:i]+'''    for name in ("dense", "2:4"):
        tiles = periodic(name)
'''+s[j:]
s=s.replace('        report["models"][name] = rep','''        rep["tree_ties"] = {}
        for q in RATES + (100,):
            p = F(q, 100)
            for label, h, lam, f in SCENARIOS[:3]:
                def evaluate(r):
                    return [sum(cost(n, row, F(r), h, lam, f) * p**i * (1-p)**(3-i)
                                for i, row in enumerate(m)) for n, m in zip(nets, coeff)]
                e0, e1 = evaluate(0), evaluate(1)
                for key, i, j in PAIRS:
                    intercept = e0[i] - e0[j]
                    slope = e1[i] - e1[j] - intercept
                    rep["tree_ties"][f"{key}/{label}/{q}"] = [str(-intercept / slope) if slope else None,
                                                             (slope > 0) - (slope < 0)]
        report["models"][name] = rep''')
i=s.index('if __name__')
s=s[:i]+'''def prior():
    """Published paired-zero cost coefficients for the dual-rail 8-bit MAC."""
    with open(os.path.join(HERE, "dualrail.json")) as f:
        rows = json.load(f)
    out = {}
    for tree in TREES:
        diffs = [[], [], []]
        for row in rows:
            core, enc = row[1] + row[2], row[4] + row[5]
            def cost_at(offset, cap):
                a, b, c, ff, icg = row[offset:offset+5]
                return a + b + c + ff + 2*icg + F(tree * cap * (ff+icg), 3600)
            gated, flagged = cost_at(11, 897), cost_at(16, 867)
            for col, x in zip(diffs, (core + enc - gated, core - gated, core - flagged)):
                col.append(x)
        out[str(tree)] = dict(zip(("plain", "tag", "both_tag"), map(crossover, diffs)))
    return out


if __name__ == "__main__":
    rep = {"dual_rail": prior()}
    for width in (4, 8):
        configure(width)
        rep[str(K)] = measure()
    if "--table" in sys.argv:
        for width in ("4", "8"):
            for name, model in rep[width]["models"].items():
                for k, values in model["crossover"].items():
                    for pair, c in values.items():
                        print(width, name, k, pair, c["roots"], c["sign"], c["clustered_tie"])
    else:
        print(json.dumps(rep, sort_keys=True, indent=1))
'''
f.write_text(s)
