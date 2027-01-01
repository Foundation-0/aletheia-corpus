"""Run with python3 -I -B. All failures raise, even under optimization."""
from collections import Counter
from itertools import combinations, permutations, product


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


# A. Bit 0 is the first letter. The carry XOR is shifted BEFORE truncation.
def step(n, x):
    r = (x >> 1) | ((x & 1) << (n - 1))
    carry = (x ^ r ^ (x + r + 1)) >> 1
    return (x + (r ^ carry)) % (1 << n)


def ripple(n, x):
    h, g, out = 1, 0, 0
    for i in range(n):
        b, y = (x >> i) & 1, (x >> ((i + 1) % n)) & 1
        h = (b + y + h) // 2
        g, digit = divmod(b + (y ^ h) + g, 2)
        out |= digit << i
    return out


def walk(n, x):
    start = 1 - (x & 1)
    state = 2 * ((x >> start) & 1)
    out = 0
    for i in range(start, n):
        y = (x >> ((i + 1) % n)) & 1
        out |= (y | (state == 1)) << i
        state = min(2, max(0, state + 2*y - 1))
    return out


def ceiling(n):
    return max(n & ~1, n + (n - 3).bit_length() - 4)


def cycle(n):
    m = n - 1
    words = []
    for a in range((m & ~1) + 1):
        x = (1 << (a + 1)) - 2
        words.append(x + sum(1 << i for i in range(a + 2, n, 2)))
    require(len(set(words)) == ((n - 1) | 1), n, words)
    for a, x in enumerate(words):
        require(step(n, x) == words[a-1], "cycle", n, a)
    return words


def on_cycle(n, x):
    m, w = n - 1, x >> 1
    a = (w ^ (w+1)).bit_length() - 1  # initial ones of the tail
    if x & 1 or a > (m & ~1):
        return False
    alternating = 2 * ((1 << ((m-a) & ~1)) - 1) // 3
    return w >> a == alternating


def census(n):
    m, mask = n - 1, (1 << n) - 1
    words = cycle(n)
    depth = [-1] * (mask + 1)
    incoming = [0] * (mask + 1)
    for x in words:
        depth[x] = 0
    for x in range(mask + 1):
        y = step(n, x)
        require(y == ripple(n, x) == walk(n, x), "carries", n, x)
        require(on_cycle(n, x) == (x in words), "cycle test", n, x)
        incoming[y] += 1
        if x in (0, mask):
            require(y == x, "constant", n, x)
            continue
        path = []
        v = x
        while depth[v] == -1:
            depth[v] = -2
            path.append(v)
            v = step(n, v)
        require(depth[v] >= 0, "unexpected cycle", n, x)
        d = depth[v]
        for v in reversed(path):
            d += 1
            depth[v] = d
    require(max(depth) == ceiling(n), "extremum", n)
    require(depth[(1 << m) - 1] == (n & ~1), "odd", n)
    require(depth[2] == m - 2 + max(0, (m - 2).bit_length()-1), "two", n)
    if n % 2:
        require(incoming[words[0]] == 1 and
                all(incoming[x] >= 2 for x in words[2::2]), "symmetry", n)


def carry_tests():
    for n in range(3, 17):
        census(n)
    widths = sorted(set(range(3, 130)) |
                    {2**j + d for j in range(7, 13) for d in (1, 2, 3)})
    for n in widths:
        m = n - 1
        targets = {(1 << j) + j - 1: (1 << ((1 << j)+1)) - 2
                   for j in range(m.bit_length())}
        x, entry = 2, None
        for t in range(max(max(targets), ceiling(n)) + 1):
            if t in targets:
                require(x == targets[t], "checkpoint", n, t)
            if entry is None and on_cycle(n, x):
                entry = t
            x = step(n, x)
        require(entry == m - 2 + max(0, (m - 2).bit_length()-1), n, entry)
    print("A  all words n=3..16, checkpoints at", len(widths), "widths through", max(widths))


# B. A vertex is a list of ordered pairs of distinct projective forms.
# Crossed duality is tested in BOTH directions. No structure theorem assumed.
def frames(q, k):
    atoms = list(product(permutations(range(q+1), 2), repeat=k))

    def meets(u, v):
        return any(i[0] == j[1] for i, j in zip(u, v))

    higher = [sum(1 << j for j in range(i+1, len(atoms))
                  if meets(u, atoms[j]) and meets(atoms[j], u))
              for i, u in enumerate(atoms)]

    def extend(prefix, pool, need):
        if need == 0:
            yield prefix
            return
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            yield from extend(prefix + (atoms[i],), pool & higher[i], need-1)

    return extend((), (1 << len(atoms))-1, 1 << k)


def tensor(*factors):
    v = (1,)
    for f in factors:
        v = tuple(a*b for a in v for b in f)
    return v


def forms(q):
    return [(1, i) for i in range(q)] + [(0, 1)]


def jets(factors):
    yield tensor(*factors)
    for j, (a, b) in enumerate(factors):
        # One complementary vector suffices in a plane.
        yield tensor(*factors[:j], (0, 1) if a else (1, 0), *factors[j+1:])


def rref(rows, q):
    basis = {}
    for row in rows:
        v = tuple(x % q for x in row)
        for i, u in basis.items():
            if v[i]:
                v = tuple((a - v[i]*b) % q for a, b in zip(v, u))
        if not any(v):
            continue
        j = next(i for i, t in enumerate(v) if t)
        inv = pow(v[j], -1, q)
        v = tuple((t*inv) % q for t in v)
        for i, u in basis.items():
            if u[j]:
                basis[i] = tuple((a - u[j]*b) % q for a, b in zip(u, v))
        basis[j] = v
    return tuple(basis[i] for i in sorted(basis))


def annihilator(basis, q):
    pivots = [next(i for i, t in enumerate(row) if t) for row in basis]
    for j in range(9):
        if j not in pivots:
            eq = [0] * 9
            eq[j] = 1
            for i, row in zip(pivots, basis):
                eq[i] = -row[j] % q
            yield tuple(eq)


def diagonal(row):
    # Coefficients in (s^2, st, t^2) x (u^2, uv, v^2).
    out = [0] * 9
    for i, x in enumerate(row):
        out[3*(i >> 2).bit_count() + (i & 3).bit_count()] += x
    return tuple(out)


def planes(q):
    line = forms(q)
    target = tensor((0, 1, -1, 0), (0, 1, -1, 0))
    spaces = Counter()
    for frame in frames(q, 2):
        lift, tangent = [0]*16, []
        for atom in frame:
            factors = tuple(line[i] for pair in atom for i in pair)
            det = 1
            for a, b in zip(factors[::2], factors[1::2]):
                det *= a[0]*b[1] - a[1]*b[0]
            coef = pow(det, -1, q*q)
            lift = [x + coef*y for x, y in zip(lift, tensor(*factors))]
            tangent.extend(jets(factors))
        require(all((x-y) % (q*q) == 0 for x, y in zip(lift, target)), "lift", frame)
        B = rref(map(diagonal, tangent), q)
        require(len(B) + 7 == len(rref(tangent, q)), "full kernel", frame)
        spaces[B] += 1
    large = [B for B in spaces if len(B) == 7]
    for B in spaces:
        require(B in large or any(rref(B+C, q) == C for C in large), "containment", B)
    require((sum(spaces.values()), len(large)) == {2: (45, 18), 3: (396, 84)}[q], q)
    return [tuple(annihilator(B, q)) for B in large]


def failures(q):
    # Tabulate linear forms on each of three triples, then test their sums.
    triples = list(product(range(q), repeat=3))
    forms3 = {a: [sum(x*y for x, y in zip(a, b)) % q for b in triples] for a in triples}
    charts = []
    for eqs in planes(q):
        charts.append(tuple(forms3[eq[i:i+3]] for eq in eqs for i in (0, 3, 6)))
    bad = set()
    for i, j, k in product(range(q**3), repeat=3):
        for a, b, c, d, e, f in charts:
            if (a[i]+b[j]+c[k]) % q == 0 and (d[i]+e[j]+f[k]) % q == 0:
                break
        else:
            bad.add(triples[i] + triples[j] + triples[k])
    return bad


def four_way():
    bad = failures(2)
    counts = Counter()
    masks = [sum((a << i) for i, a in enumerate(tensor(u, u, v, v)))
             for u, v in product(forms(2), repeat=2)]
    for x in range(1 << 16):
        zero = [divmod(i, 3) for i, y in enumerate(masks) if (x & y).bit_count() % 2 == 0]
        matching = all(a != c and b != d for (a, b), (c, d) in combinations(zero, 2))
        coeffs = tuple(t % 2 for t in diagonal([(x >> i) & 1 for i in range(16)]))
        require(matching == (coeffs in bad), "matching", x)
        if matching:
            counts[len(zero)] += 1
    require(counts == {0: 128, 1: 1152, 2: 2304, 3: 768}, counts)
    print("B1  45 frames, 18 maximal spaces, 4352/65536 fail by matching size", sorted(counts.items()))
    bad = failures(3)
    squares = set()
    for a, b, c, d in product(range(3), repeat=4):
        if (a*d-b*c) % 3:
            sq = (a*a, 2*a*b, b*b, 2*a*c, 2*(a*d+b*c), 2*b*d, c*c, 2*c*d, d*d)
            squares.update(tuple(s*x % 3 for x in sq) for s in (1, 2))
    require(bad == squares and len(bad) == 48, "ternary", len(bad))
    # A single pure correction in the first coordinate removes each obstruction.
    for v in bad:
        require(((v[0]+1) % 3, *v[1:]) not in bad, "ternary fifth term", v)
    for q in (3, 5, 7, 11):
        split = [(a*c, a*d+b*c, b*d) for (a, b), (c, d) in combinations(forms(q), 2)]
        normals = [(1, i, j) for i, j in product(range(q), repeat=2)] + [(0, *v) for v in forms(q)]
        counts = Counter(sum(sum(x*y for x, y in zip(v, w)) % q == 0 for v in split)
                         for w in normals)
        require(counts == {q: q+1, (q-1)//2: q*(q+1)//2, (q+1)//2: q*(q-1)//2}, counts)
    print("B1/F3  396 frames, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11")


# Six-way binary tensors. Bit indices are lexicographic with slot 1 most significant.
def pack(v):
    return sum((a & 1) << i for i, a in enumerate(v))


def remainder(pivots, x):
    while x:
        i = x.bit_length() - 1
        if not pivots[i]:
            break
        x ^= pivots[i]
    return x


def insert(pivots, x):
    x = remainder(pivots, x)
    if x:
        pivots[x.bit_length()-1] = x


def six_way():
    line = forms(2)
    top = list(product(permutations(range(3), 2), repeat=3))
    variations, signed, stars = {}, {}, {}
    for term in top:
        v = tuple(line[i] for pair in term for i in pair)
        variations[term] = tuple(map(pack, jets(v)))
        det = 1
        for r, s in zip(v[::2], v[1::2]):
            det *= r[0]*s[1]-r[1]*s[0]
        signed[term] = det
        # Index projective points by the form vanishing there. A jet can
        # repair at most one vanishing factor in a pure product.
        stars[term] = sum(1 << i for i, pt in enumerate(product(range(3), repeat=3))
                          if sum(x in pair for x, pair in zip(pt, term)) <= 1)
    lower = {}
    for frame in frames(2, 2):
        basis = [0]*16
        for term in frame:
            for gen in jets(tuple(line[i] for pair in term for i in pair)):
                insert(basis, pack(gen))
        lower[frame] = basis
    require(len(lower) == 45, "lower frames")
    j = (0, 1, -1, 0)
    q = (1, 1, 0, 1)
    d = tensor((1, 0), (0, 1), (1, 0), (1, 0))
    rank8 = pack(tensor((1, 0), (0, 1), d))
    rank9 = rank8 ^ pack(tensor(j, q, q))
    # Subtract twice this pure tensor to get a rank-eight lift.
    ninth = pack(tensor((0, 1), (1, 0), d))
    repaired = rank9 ^ ninth
    s = pack(tensor(q, q))
    for x, ok in ((0, True), (pack(d), True), (s, False), (s ^ pack(d), True)):
        require(any(remainder(basis, x) == 0 for basis in lower.values()) == ok,
                "four-way block", x)
    marks = [pack(tensor(u, u, v, v, w, w)) for u, v, w in product(line, repeat=3)]
    diag = lambda x: tuple((x & mask).bit_count() & 1 for mask in marks)
    require(diag(rank8) == diag(rank9) and sum(diag(rank8)) == 2, "25 marks")
    target = tensor(j, j, j)
    signbits = sum(1 << i for i, a in enumerate(target) if a < 0)
    parity = pack(target)
    by_support, hits, joins = Counter(), [0, 0, 0], set()
    # Eliminate the outer diagonal blocks first. The remaining generators span
    # the WHOLE intersection of the tangent space with the two-block family.
    outer = (65535 << 48) | 65535
    examples = (rank8, rank9, repaired)
    require(all(x & outer == 0 for x in examples), "block family")
    for frame in frames(2, 3):
        low = high = support = 0
        diag_basis, blocks = [0]*64, [0]*32
        for term in frame:
            support |= stars[term]
            atom = variations[term][0]
            high ^= (low & atom) ^ (atom if signed[term] < 0 else 0)
            low ^= atom
            for x in variations[term]:
                while x & outer:
                    i = (x & outer).bit_length()-1
                    if not diag_basis[i]:
                        diag_basis[i] = x
                        break
                    x ^= diag_basis[i]
                else:
                    insert(blocks, x >> 16)
        require((low, high) == (parity, signbits), "lift mod 4", frame)
        by_support[support.bit_count()] += 1
        for k, x in enumerate(examples):
            hits[k] += remainder(blocks, x >> 16) == 0
        axes = ((0, 2), (2, 0))  # form indices for e0,e1 and e1,e0
        selected = []
        for slot, (a, b) in enumerate(axes):
            # Contract the first two slots against the corresponding basis vectors.
            sub = tuple(sorted(t[1:] for t in frame if t[0][0] != b and t[0][1] != a))
            require(sub in lower, "projected frame", frame, slot)
            selected.append(sub)
            below = lower[sub]
            for x in blocks:
                if x:
                    require(remainder(below, (x >> (16*slot)) & 65535) == 0,
                            "block projection", frame, slot, x)
        if all(t[0] in axes for t in frame):
            # For a direct sum the reverse inclusion holds for every generator.
            joins.add(tuple(selected))
            for slot, sub in enumerate(selected):
                for x in lower[sub]:
                    require(remainder(blocks, x << (16*slot)) == 0,
                            "block inclusion", frame, slot, x)
    require(joins == set(product(lower, repeat=2)), "block joins", len(joins))
    require(sum(by_support.values()) == 17793 and max(by_support) == 17 and
            by_support[17] == 5832 and hits == [3977, 0, 168], by_support, hits)
    print("B2  17793 frames, 5832 attain support 17, 2025 block joins")
    print("    equal 25 marks, rank-8 frame counts for T8, T9, repaired T9", hits)


if __name__ == "__main__":
    carry_tests()
    four_way()
    six_way()
    print("PASS")
