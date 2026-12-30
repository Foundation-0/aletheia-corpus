"""Reconstruct each transfer row and check rational SAW bounds. Python 3, stdlib only."""
from fractions import Fraction
import json


ROOT = (__file__.rsplit("/", 1)[0] + "/" if "/" in __file__ else "") + "certificates/"
NAMES = ("square", "cubic", "triangular", "honeycomb", "kagome")
SHORT = {
    "square": (1, 4, 12, 36, 100, 284, 780),
    "cubic": (1, 6, 30, 150, 726, 3534, 16926),
    "triangular": (1, 6, 30, 138, 618, 2730, 11946),
    "honeycomb": (1, 3, 6, 12, 24, 48, 90, 174, 336, 648),
    "kagome": (1, 4, 12, 32, 88, 240, 652, 1744, 4616, 12208),
}
BASE = 128
HEX = (1, BASE, BASE-1, -1, -BASE, 1-BASE)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def bad_number(token):
    raise ValueError("noninteger input")


def spec():
    with open(ROOT + "bounds.json", encoding="ascii") as f:
        data = json.load(f, parse_float=bad_number, parse_constant=bad_number,
                         object_pairs_hook=unique)
    validate(data)
    return data


def validate(data):
    require(type(data) is dict and set(data) == set(NAMES), "lattice list")
    for name, row in data.items():
        fields = {"p", "q", "k", "states", "edges"}
        if name == "honeycomb":
            fields.update(("above", "below", "den"))
        if name == "kagome":
            fields.update(("b", "B", "r", "P", "Q"))
        require(type(row) is dict and set(row) == fields, "parameter list")
        require(all(type(x) is int and x > 0 for x in row.values()), "positive integers")
        require(2 <= row["k"] <= 32, "packing radius")
    h, t = data["honeycomb"], data["kagome"]
    require(all(h[f] == t[f] for f in ("states", "edges", "k")), "shared spine")
    require(1 < t["r"] <= 128 and t["b"] < t["B"], "moment parameters")
    for name in NAMES:
        above_h(data[name]["p"], data[name]["q"])
    above_h(h["above"], h["den"])
    below_h(h["below"], h["den"])
    contact_test(t)
    moment_test(h, t)
    # These rational thresholds test progress, independently of the row checks.
    for name, threshold, denominator in (("square", 2679192495, 10**9),
                                         ("cubic", 47387, 10**4),
                                         ("triangular", 4251419, 10**6)):
        row = data[name]
        require(row["p"]*denominator < threshold*row["q"], "comparison " + name)
    p, q = t["p"], t["q"]
    require(p*p*h["den"] < h["below"]*q*(p+q), "covering comparison")


def above_h(p, q):
    u = p*p - 2*q*q
    require(p > 0 and q > 0 and u > 0 and u*u > 2*q**4, "honeycomb upper")


def below_h(p, q):
    u = p*p - 2*q*q
    require(p > 0 and q > 0 and u > 0 and u*u < 2*q**4, "honeycomb lower")


def contact_test(t):
    p, q, r = t["p"], t["q"], t["r"]
    require(t["B"] * (p*(p+2*q))**r <= t["b"] * (p+q)**(2*r), "contact penalty")


def moment_test(h, t):
    p, q, r = t["p"], t["q"], t["r"]
    left = (q*(p+q))**r * h["above"]**(r-1) * t["P"]
    right = p**(2*r) * h["den"]**(r-1) * t["Q"]
    require(left < right, "moment convergence")


def read_bytes(name, suffix):
    with open(ROOT + name + suffix, "rb") as f:
        return f.read()


def vector(name, row):
    raw = read_bytes(name, ".v")
    require(len(raw) == 6*row["states"], "weight count")
    v = [int.from_bytes(raw[i:i+6], "little") for i in range(0, len(raw), 6)]
    require(min(v) > 0, "nonpositive weight")
    return v


def geometry(name):
    # Directions are packed coordinates. Group elements permute direction indices.
    if name == "cubic":
        steps = (1, -1, BASE, -BASE, BASE**2, -BASE**2)
        group = []
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                for signs in range(8):
                    image = []
                    for a, axis in enumerate((i, j, 3-i-j)):
                        b = 2*axis + ((signs >> a) & 1)
                        image.extend((b, b ^ 1))
                    group.append(tuple(image))
    else:
        steps = (1, BASE, -1, -BASE) if name == "square" else HEX
        d = len(steps)
        group = [tuple((s*i+j) % d for i in range(d))
                 for j in range(d) for s in (1, -1)]
    d = len(steps)
    order = {"cubic": 48, "square": 8, "triangular": 12, "honeycomb": 12}[name]
    require(d == (6 if name == "honeycomb" else SHORT[name][1]), "degree")
    require(len(set(steps)) == d and all(-x in steps for x in steps), "directions")
    require(len(group) == len(set(group)) == order, "group order")
    alphabet = bytes(range(d))
    tables = [[] for _ in steps]
    for g in group:
        require(sorted(g) == list(range(d)), "permutation")
        tables[g.index(0)].append(bytes.maketrans(alphabet, bytes(g)))
    require(all(len(t)*d == order for t in tables), "stabilizer size")
    return steps, tables


def canonical(word, tables):
    # An isometry sending the first symbol to zero always exists.
    maps = tables[word[0]]
    if len(maps) == 2:
        return min(word.translate(maps[0]), word.translate(maps[1]))
    return min(word.translate(m) for m in maps)


def honey_neighbors(x):
    y, a = divmod(x+BASE//2, BASE)
    colour = (a-BASE//2-y) % 3
    require(colour != 2, "deleted honeycomb vertex")
    return tuple(x+s for s in HEX[colour::2])


def kagome_neighbors(edge):
    for a in edge:
        for b in honey_neighbors(a):
            if b not in edge:
                yield (min(a, b), max(a, b))


def short_test(name, steps=None):
    # Direct physical walks. The Kagome site is an unoriented honeycomb edge.
    if name == "kagome":
        start, adjacent = (0, 1), kagome_neighbors
    elif name == "honeycomb":
        start, adjacent = 0, honey_neighbors
    else:
        start = 0

        def adjacent(x):
            return (x+d for d in steps)
    counts = [0]*len(SHORT[name])
    seen = {start}

    def visit(x, i):
        counts[i] += 1
        if i+1 < len(counts):
            for y in adjacent(x):
                if y not in seen:
                    seen.add(y)
                    visit(y, i+1)
                    seen.remove(y)
    visit(start, 0)
    require(tuple(counts) == SHORT[name], "short SAW counts")


def lift_test():
    # A second short Kagome count using runs at distinct honeycomb vertices.
    counts = [1] + [0]*(len(SHORT["kagome"])-1)
    start = (0, 1)

    def extend(spine, edges):
        at = spine[-1]
        for adj in honey_neighbors(at):
            out = (min(at, adj), max(at, adj))
            if out in edges:
                continue
            choices = [edges + (out,)]
            for other in honey_neighbors(at):
                third = (min(at, other), max(at, other))
                if third != out and third not in edges:
                    choices.append(edges + (third, out))
            for path in choices:
                n = len(path)-1
                if n < len(counts):
                    counts[n] += 1
                    if n+1 < len(counts) and adj not in spine:
                        extend(spine + (adj,), path)
    for a in start:
        extend((a,), (start,))
    require(tuple(counts) == SHORT["kagome"], "Kagome lift")


def jumps(mask):
    # A non-prefix subsequence is a list of runs separated by chords.
    keep = [i for i in range(mask.bit_length()) if (mask >> i) & 1]
    return [(i, j) for i, j in zip(keep, keep[1:]) if j > i+1]


def shorten(h, pos, mask, code, cache):
    require(mask & 1 and mask >> len(pos) == 0, "site mask")
    gaps = cache.get(mask)
    if gaps is None:
        gaps = jumps(mask)
        require(gaps, "noncanonical prefix mask")
        cache[mask] = gaps
    start = 0
    t = b""
    for i, j in gaps:
        delta = pos[j]-pos[i]
        require(delta in code, "nonadjacent shortcut")
        t += h[start:i] + code[delta]
        start = j
    return t + h[start:mask.bit_length()-1]


def row_slack(p, q, weight, total):
    require(weight > 0, "nonpositive row weight")
    slack = p*weight - q*total
    require(slack >= 0, "Collatz-Wielandt")
    return slack


def memory(name, row, v, policy):
    steps, tables = geometry(name)
    short_test(name, steps)
    p, q, k = row["p"], row["q"], row["k"]
    width = (k+7)//8
    code = {d: bytes([i]) for i, d in enumerate(steps)}
    cache = {}
    signatures = set()
    states, ids = [b""], {b"": 0}
    cursor = edges = skips = 0
    least = p*v[0]
    for i, h in enumerate(states):
        pos = [0]
        for a in h:
            pos.append(pos[-1] + steps[a])
        total = 0
        targets = []
        for d in steps:
            if d in pos:
                continue
            require(cursor < len(policy), "missing move")
            take = policy[cursor]
            cursor += 1
            if take:
                require(take <= len(pos), "prefix length")
                suffix = h[:take-1]
            else:
                require(cursor+width <= len(policy), "short mask")
                mask = int.from_bytes(policy[cursor:cursor+width], "little")
                cursor += width
                suffix = shorten(h, pos, mask, code, cache)
                skips += 1
            child = canonical(code[-d] + suffix, tables)
            require(len(child) < k, "memory capacity")
            j = ids.get(child)
            if j is None:
                j = len(states)
                require(j < len(v), "unlisted state")
                ids[child] = j
                states.append(child)
            total += v[j]
            targets.append(j)
            edges += 1
        signatures.add(tuple(sorted(targets)))
        least = min(least, row_slack(p, q, v[i], total))
    require(cursor == len(policy), "unused moves")
    require(edges == row["edges"] and len(states) == len(v), "graph size")
    return len(signatures), skips, least


def honey_distances(k):
    dist, queue = {0: 0}, [0]
    for x in queue:
        if dist[x] < k+1:
            for y in honey_neighbors(x):
                if y not in dist:
                    dist[y] = dist[x]+1
                    queue.append(y)
    return dist


def honey(h, t, v, w):
    steps, tables = geometry("honeycomb")
    short_test("honeycomb")
    short_test("kagome")
    lift_test()
    k = h["k"]
    dist = honey_distances(k)
    states, ids = [b""], {b"": 0}
    b, B = t["b"], t["B"]
    factor = (B, b, (b*b+B-1)//B)
    edges = 0
    frequencies = [0, 0, 0]
    signatures = set()
    least = h["p"]*v[0]
    weighted = t["P"]*B*w[0]
    moves = [(d, bytes([steps.index(-d)]), tuple(x for x in honey_neighbors(d) if x))
             for d in honey_neighbors(0)]
    for i, word in enumerate(states):
        pos = [0]
        for a in word:
            pos.append(pos[-1]+steps[a])
        total = tilted = 0
        targets = []
        for d, back, others in moves:
            if d in pos:
                continue
            contacts = (others[0] in pos) + (others[1] in pos)
            frequencies[contacts] += 1
            m = len(word)
            while m+1+dist[d-pos[m]] > k:
                m -= 1
            child = canonical(back + word[:m], tables)
            j = ids.get(child)
            if j is None:
                j = len(states)
                require(j < len(v), "unlisted honeycomb state")
                ids[child] = j
                states.append(child)
            total += v[j]
            tilted += factor[contacts]*w[j]
            targets.append(3*j+contacts)
            edges += 1
        signatures.add(tuple(sorted(targets)))
        least = min(least, row_slack(h["p"], h["q"], v[i], total))
        weighted = min(weighted, row_slack(t["P"]*B, t["Q"], w[i], tilted))
    require(edges == h["edges"] and len(states) == len(v), "spine size")
    return len(signatures), frequencies, least, weighted


def decimal(p, q, upper):
    scale = 10**12
    rounded = (p*scale + (q-1 if upper else 0))//q
    whole, tail = divmod(rounded, scale)
    return str(whole) + "." + str(tail).zfill(12)


def announce(name, row):
    p, q = row["p"], row["q"]
    print(name, "upper", Fraction(p, q), decimal(p, q, True),
          "k", row["k"], "states", row["states"], "moves", row["edges"])


def main():
    data = spec()
    for name in NAMES[:3]:
        row = data[name]
        distinct, skipped, least = memory(name, row, vector(name, row), read_bytes(name, ".keep"))
        announce(name, row)
        print("  distinct rows", distinct, "shortcut moves", skipped, "minimum slack", least)
    h, t = data["honeycomb"], data["kagome"]
    distinct, freq, least, weighted = honey(h, t, vector("honeycomb", h), vector("kagome", t))
    announce("honeycomb", h)
    print("  joint row classes", distinct, "minimum slack", least)
    print("  exact check", Fraction(h["below"], h["den"]), "< sqrt(2+sqrt(2)) <",
          Fraction(h["above"], h["den"]))
    print("  outward", decimal(h["below"], h["den"], False),
          decimal(h["above"], h["den"], True))
    announce("kagome", t)
    print("  contacts 0/1/2", *freq, "moment", t["r"], "weighted upper",
          Fraction(t["P"], t["Q"]), "minimum slack", weighted)
    print("PASS")


if __name__ == "__main__":
    main()
