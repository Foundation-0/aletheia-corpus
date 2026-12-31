"""Independent rational witnesses for SWARM_ARCH_CONVERGENCE_REPORT.md.

Run with python3 -I -B. No local imports, external data, randomness or asserts.
Proofs for arbitrary sizes are in the report. Each check below is finite.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

checks = 0


def require(test, name):
    global checks
    checks += 1
    if not test:
        raise ArithmeticError(name)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def mul(a, x):
    return tuple(a*b for b in x)


def basis(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def gram(rows):
    return tuple(tuple(dot(x, y) for y in rows) for x in rows)


def occupancy():
    for n, buckets in product(range(1, 6), range(1, 5)):
        singles = used = distinct = pairs_found = 0
        for addresses in product(range(buckets), repeat=n):
            counts = Counter(addresses)
            singles += sum(c == 1 for c in counts.values())
            used += len(counts)
            distinct += len(counts) == n
            pairs_found += sum(c*(c-1)//2 for c in counts.values())
        assignments = buckets**n
        queries = n * assignments
        free = 1
        for j in range(n):
            free *= max(buckets-j, 0)
        require(distinct == free and F(pairs_found, assignments) == F(n*(n-1), 2*buckets),
                "birthday event and colliding pairs")
        require(F(singles, queries) == F(buckets-1, buckets)**(n-1), "singletons")
        require(F(used, queries) == F(buckets, n)*(1-F(buckets-1, buckets)**n),
                "one retained entry per bucket")
    # Two heads. A shared address duplicates the first one, even with two reads.
    pairs = tuple(product(range(2), repeat=2))
    wins = sum(any(x != y for x, y in zip(a, b)) for a, b in product(pairs, repeat=2))
    require(F(wins, 16) == F(3, 4) and F(wins, 16) > F(1, 2), "independent heads")
    print("M1 occupancy enumeration PASS")


def frame_and_rank():
    for n in range(2, 9):
        for r in range(1, n+1):
            identity = basis(n)
            proj = tuple(identity[i] if i < r else (0,)*n for i in range(n))
            require(F(sum(dot(sub(x, y), sub(x, y)) for x, y in zip(identity, proj)), n)
                    == 1-F(r, n), "rank projection attains minimum")
            # Oblique reconstruction with the same range, measure the excess.
            excess = (n-r)*r
            oblique = proj[:r] + ((1,)*r+(0,)*(n-r),)*(n-r)
            require(sum(dot(sub(x, y), sub(x, y)) for x, y in zip(identity, oblique))
                    == n-r+excess, "orthogonal decomposition")
    a, b = F(3, 5), F(4, 5)
    circle = ((1, 0), (a, b), (-a, b), (-1, 0), (-a, -b), (a, -b))
    require(all(row[i] == 1 and all(t < 1 for j, t in enumerate(row) if j != i)
                for i, row in enumerate(gram(circle))), "rank two perfect top one")
    # Equal mean interference, unequal retrieval. Check the exact frame defect.
    x, y = basis(2)
    for keys in ((x, y, x, y), (x, y, (-1, 0), (0, -1)), circle, (x, x, x, y)):
        n, d = len(keys), 2
        g = gram(keys)
        s = gram(tuple(zip(*keys)))
        off = sum(dot(row, row) for row in g) - n
        defect = sum((v-F(n, d)*(i == j))**2 for i, row in enumerate(s)
                     for j, v in enumerate(row))
        require(off == F(n*n, d)-n+defect, "Welch exact slack")
        require(max(g[i][j]**2 for i in range(n) for j in range(i)) >=
                F(off, n*(n-1)) >= F(n-d, d*(n-1)), "coherence")
        if len(keys) == 4 and keys[1] == y:
            require(off == 4 and sum(row.count(1) == 1 for row in g)
                    == (0 if keys[2] == x else 4), "Welch is not accuracy")
        signs = tuple(product((-1, 1), repeat=n))
        mse = sum((dot(row, z)-z[i])**2 for i, row in enumerate(g) for z in signs)
        require(F(mse, n*len(signs)) == F(off, n), "superposition variance")
        rotated = tuple((a*u-b*v, b*u+a*v) for u, v in keys)
        require(gram(rotated) == g, "orthogonal change of basis")
    # Similar accuracy can coexist with very different linear reconstruction MSE.
    for d in range(1, 6):
        for n, target, v in product(range(d, 16), (F(1, 2), F(1), F(2)), (F(0), F(1, 2))):
            leakage = F(n-d, d)
            require(((leakage+v)*target <= 1) == (n <= d*(1+1/target-v)), "SNR capacity")
    # Enumerate additive noise after a rank-one oblique map A=[1,2;0,0].
    err = 0
    for i, u, v in product(range(2), (-1, 1), (-1, 1)):
        x, y = basis(2)[i]
        delta = (u+2*(y+2*v), -y)
        err += dot(delta, delta)
    require(F(err, 8) == F(5, 2)+1+4*4, "rank baseline plus trace noise")
    # Rational simplex Gram has equal-magnitude off-diagonal entries.
    for n in range(2, 8):
        g = tuple(tuple(1 if i == j else -F(1, n-1) for j in range(n)) for i in range(n))
        require(gram(g) == tuple(mul(F(n, n-1), row) for row in g)
                and all(sum(row) == 0 for row in g), "simplex tight")
        require(g[0][1]**2 == F(1, (n-1)**2), "simplex coherence")
    for n in (64, 256, 1024, 4096, 16384):
        interference = F(max(n-256, 0), 256)
        print("N", n, "d=256 Welch", interference/(n-1), "mean leakage", interference)


def nearest(q, keys, precision, bound=0):
    distances = []
    for i, u in enumerate(keys):
        delta = sub(q, u)
        distances.append((dot(precision, tuple(v*v for v in delta)), i))
    (first, idx), (second, _) = sorted(distances)[:2]
    return idx if second-first > 2*bound else None


def crossover():
    # Clean, corrupted and erased path traces evaluated against one utility.
    a, b = F(3, 5), F(4, 5)
    for n in (2, 3, 5):
        keys = tuple(mul(a, e)+mul(b, e) for e in basis(n))
        for r, lam in product(range(1, n+1), (1, F(1, 4))):
            cutoff = (a*a+lam*b*b)/(lam*b)
            for t in (0, cutoff-F(1, 10), cutoff, cutoff+F(1, 10), 2):
                utility = recovered = 0
                for i, j in permutations(range(n), 2):
                    q = add(keys[i], (0,)*n+mul(t, basis(n)[j]))
                    winner = nearest(q, keys, (1,)*n+(lam,)*n)
                    utility += 0 if winner is None else (1 if winner == i else -1)
                    code = q[:r]
                    recovered += int(any(code) and code.index(max(code)) == i)
                require(F(utility, n*(n-1)) == (t < cutoff)-(t > cutoff), "metric threshold")
                require(F(recovered, n*(n-1)) == F(r, n), "rank r read")
    h, latent = F(3, 4)**2, F(2, 3)
    for other in (h, latent):
        for p in ((1-other)/2, 1-other):
            for bad in (0, -1):
                u = (1-p)+p*bad
                require((u > other) == (p < (1-other)/(1-bad)), "mixture threshold")
    require(1-2*F(1, 5) < latent < 1 and h < latent < F(7, 8)**2, "winner switch")
    # Rank two wins between raw and calibrated M3. The literal rate is one.
    require(h < 1-2*F(1, 5) < latent < 1, "rank wins before calibration")
    for k in (1, 2, 4, 8):
        g = F(3, 4)
        total = prob = 0
        for z in product((0, 1), repeat=k):
            mass = g**sum(z)*(1-g)**(k-sum(z))
            total += mass
            if not any(t == 0 for t in z):
                prob += mass
        require(total == 1 and (k == 1 or g > prob), "repeated vs independent edge")
        require(prob == g**k, "independent edge survival")
        for p in (F(1, 2), g, F(7, 8)):
            require((p*prob > p**(k+1)) == (g > p), "re-read crossing")
    for literal, stale, miss_u, hit_u in product((F(1, 3), F(1)), (F(0), F(1, 2), F(1)),
                                                    (-1, 0, 1), (-1, 0, 1)):
        bypass = literal*(1-2*stale)+(1-literal)*miss_u
        resolver = literal*hit_u+(1-literal)*miss_u
        require(bypass-resolver == literal*(1-2*stale-hit_u), "conditional tag advantage")
    print("M1/M2/M3 common retrieval and M4 coverage crossovers PASS")


E2 = (0, F(1, 2), 1, F(3, 2), 2, 3, 4, 6)
E4 = tuple(F(i, 512) if i < 8 else F(8+i%8, 8)*F(2)**(i//8-7)
           for i in range(127))


def quant(x, grid):
    j = min(range(len(grid)), key=lambda i: (abs(abs(x)-grid[i]), i % 2))
    return (-1 if x < 0 else 1)*grid[j]


def block(x, global_scale):
    require(len(x) == 16 and global_scale > 0, "block domain")
    choices = []
    for m in (6, 4):
        s = global_scale*quant(F(max(map(abs, x)), m)/global_scale, E4)
        out = tuple(s*quant(v/s, E2) if s else 0 for v in x)
        diff = sub(out, x)
        choices.append((dot(diff, diff), m, s, out))
    return min(choices, key=lambda c: c[0])


def observer():
    for grid in (E2, E4):
        require(tuple(sorted(set(grid))) == grid, "ordered magnitudes")
        for i, (l, r) in enumerate(zip(grid, grid[1:])):
            for sign in (-1, 1):
                require(quant(sign*F(l+r, 2), grid) == sign*grid[i+i%2], "ties to even")
    require(E4[-1] == 448 and quant(-9, E2) == -6, "saturation")
    # Integrate each cell, checking independently via half-gap cubes.
    mid = tuple(F(u+v, 2) for u, v in zip(E2, E2[1:]))
    mse = sum(F((r-x)**3-(l-x)**3, 18) for l, x, r in zip((0,)+mid, E2, mid+(6,)))
    require(mse == sum(F((v-u)**3, 72) for u, v in zip(E2, E2[1:])) == F(7, 48),
            "uniform E2M1 integral")
    require(12/mse == F(576, 7), "fixed-scale SQNR")
    for v, m in ((F(3, 4), 4), (1, 6), (3, 6)):
        e, chosen, scale, out = block((6,)+(v,)*15, F(1, 128))
        require((e, chosen, scale) == (0, m, F(6, m)), "dual grid decision")
    require(block((0,)*16, 1)[:3] == (0, 6, 0), "zero scale")
    require(block((6,)+(F(1, 8),)*15, F(1, 448))[0] == F(15, 64), "shared scale")
    # Two blocks share a rationalized tensor scale. Larger layer max can erase a block.
    for peak in (2688, 2688*2048):
        global_scale = max(F(peak, 2688), F(1, 2**126))
        require(block((peak,)*16, global_scale)[0] == 0, "tensor maximum")
        err = block((1,)*16, global_scale)[0]
        require(err == (16 if peak > 2688 else F(0)), "underflow or alternate grid")
    # Same output code can erase a strict ranking.
    require(quant(F(7, 8), E2) == quant(F(9, 8), E2), "lost information")
    x, w = (F(5, 4), F(-7, 8)), (F(7, 4), F(9, 8))
    dx, dw = (sub(tuple(quant(v, E2) for v in z), z) for z in (x, w))
    require(dot(add(x, dx), add(w, dw))-dot(x, w) == dot(dx, w)+dot(x, dw)+dot(dx, dw)
            and dot(dx, dw) != 0, "bilinear quantization")
    # Differential pair at fixed input. Enumerate common and independent noise, ADC.
    for c in (0, 3):
        for s in (F(1, 4), F(1, 2)):
            errors = []
            for z in product((-1, 1), repeat=7):
                plus = tuple(c*z[i]+s*z[i+2] for i in range(2))
                minus = tuple(c*z[i]+s*z[i+4] for i in range(2))
                errors.append(dot(x, sub(plus, minus))+F(z[6], 8))
            power = F(dot(errors, errors), len(errors))
            require(power == 2*s*s*dot(x, x)+F(1, 64), "differential cancellation")
            require((power < mse*dot(x, x)) == (s == F(1, 4)), "analog crossing")
    for gap in range(1, 8):
        y = (gap+2, 2, 0)
        tie = (-F(gap, 2), F(gap, 2), 0)
        require(dot(tie, tie) == F(gap*gap, 2) and add(y, tie)[0] == add(y, tie)[1],
                "sharp energy threshold")
        for b in (F(gap-1, 2), F(gap, 2), F(gap+1, 2)):
            require(all(gap+a-c > 0 for a, c in product((-b, b), repeat=2))
                    == (gap > 2*b), "sharp box threshold")
        for z in product(range(-4, 5), repeat=3):
            if dot(z, z) and F(dot(y, y), dot(z, z)) > F(2*dot(y, y), gap*gap):
                obs = add(y, z)
                require(obs[0] > max(obs[1:]), "SQNR ball certificate")
    # Matched linear observer. C=diag(4,1/16,1/16).
    d = (1, -1, 0)
    var = (4, F(1, 16), F(1, 16))
    opt = tuple(F(v, s) for v, s in zip(d, var))
    for w in tuple(product(range(-2, 3), repeat=3))+(opt,):
        if any(w):
            power = dot(var, tuple(v*v for v in w))
            eta = F(dot(d, w)**2, power)
            require(eta <= dot(d, opt) and (eta == dot(d, opt)) ==
                    (w[2] == 0 and w[1] == -64*w[0]), "matched quotient")
    print("E2M1 MSE", mse, "SQNR", 12/mse, "E4M3, observer and score gates PASS")


SWAPS = {"A": (1, 0, 2), "B": (0, 2, 1)}
EDGES = {(i, t): (j,) for t, perm in SWAPS.items() for i, j in enumerate(perm)}


def walk(i, word, edges=EDGES):
    for t in word:
        dest = edges.get((i, t), ())
        if len(dest) != 1:
            return None
        i = dest[0]
    return i


def apply(t, v):
    return tuple(v[i] for i in SWAPS[t])


def transport(word, v):
    for t in word:
        v = apply(t, v)
    return v


def composition():
    require(walk(0, "AB") == 2 and walk(0, "BA") == 1, "ordered actions")
    require(walk(0, "Z") is None and walk(0, "A", {(0, "A"): (1, 2)}) is None,
            "partial function")
    for k in (1, 2, 4, 8):
        offsets = [(i+1, -i, i*i) for i in range(k+1)]
        for word in product("AB", repeat=k):
            clean = basis(3)[0]
            noisy = add(clean, offsets[0])
            raw = clean
            errors = []
            for i, t in enumerate(word):
                eps = sub(offsets[i+1], apply(t, offsets[i]))
                errors.append(eps)
                raw = add(apply(t, raw), eps)
                noisy = add(apply(t, noisy), eps)
            target = basis(3)[walk(0, word)]
            drift = tuple(map(sum, zip(*(transport(word[i+1:], e)
                                        for i, e in enumerate(errors)))))
            require(sub(raw, target) == drift == sub(offsets[-1], transport(word, offsets[0])),
                    "transported sum")
            require(sub(noisy, offsets[-1]) == target, "gauge cancellation")
            coherent = (0, 0, 0)
            for t in word:
                coherent = add(apply(t, coherent), (1, 1, 1))
            require(coherent == (k, k, k), "coherent drift")
            require(transport(word, basis(3)[1]) != target, "wrong initial ID persists")
        # Independent symmetric flip after each binary transition.
        p = F(1, 4)
        even = sum(p**sum(z)*(1-p)**(k-sum(z)) for z in product((0, 1), repeat=k)
                   if sum(z) % 2 == 0)
        require(even == (1+(1-2*p)**k)/2, "endpoint recovery by parity")
    print("Ordered paths, calibrated cancellation and parity PASS")


IDS = (0, 1, 2)
KEYS = basis(3)
WHITE = (F(1, 4), 16, 16)
EYE = (1,)*3
WORDS = ("", "A", "B", "AB", "BA", "ABAB", "ABABABAB")
TAGS = ("aa", "bb", "cc")


def read_tag(tag, tags):
    # Full string comparison within a bucket. Two different strings can collide.
    if tag is None:
        return None
    bucket = lambda s: ord(s[0]) % 2
    hits = [i for s, i in tags if bucket(s) == bucket(tag) and s == tag]
    return hits[0] if len(hits) == 1 else None


def contrasts(q, precision):
    scores = tuple((2*x-1)*w for x, w in zip(q, precision))
    z = tuple(s-scores[-1] for s in scores)
    return z.index(max(z)) if z.count(max(z)) == 1 else None


def cases():
    for i, signs in product(IDS, product((-1, 1), repeat=3)):
        noise = tuple(F(z, s) for z, s in zip(signs, (F(1, 2), 4, 4)))
        yield "literal", i, TAGS[i], KEYS[(i+1) % 3]
        yield "alias", i, None, add(KEYS[i], noise)
        yield "ambiguous", i, None, (F(1, 2),)*3


def trial(stages="HVWG", tag_perm=IDS, key_perm=IDS, query_perm=IDS, swap=False,
          precision=WHITE, only=None, source=None):
    tags = tuple(zip(TAGS, tag_perm))
    keys = tuple(KEYS[j] for j in key_perm)
    weight = precision if "W" in stages else EYE
    counts = [0, 0, 0]
    scans = 0
    for kind, i, tag, q in cases():
        if only and only != kind:
            continue
        idx = read_tag(tag, tags) if "H" in stages else None
        if idx is not None and source is not None and source.get(tag) != idx:
            # Illustrate a build-time mismatch, quarantined without a fuzzy retry.
            counts[2] += len(WORDS)
            continue
        if idx is None and "V" in stages:
            scans += 1
            idx = nearest(tuple(q[j] for j in query_perm), keys, weight)
        if idx is None and "L" in stages:
            scans += 1
            idx = contrasts(q, weight)
            require(idx == nearest(q, KEYS, weight), "affine rank two decoder")
        for word in WORDS:
            truth = walk(i, word)
            observed = word.translate(str.maketrans("AB", "BA")) if swap else word
            out = walk(idx, observed) if idx is not None and "G" in stages else idx
            counts[2 if out is None else int(out != truth)] += 1
    return (*counts, scans*len(WORDS))


def utility(result):
    return result[0]-result[1]


def braid():
    tags = tuple(zip(TAGS, IDS))
    require(read_tag("ac", tags) is None and read_tag("cc", tags) == 2
            and read_tag("aa", tags+(("aa", 2),)) is None, "tag collision ambiguity")
    main = trial()
    print("mode correct wrong abstain semantic_reads")
    for size in range(16):
        stages = "".join(c for j, c in enumerate("HVWG") if size & (1 << j))
        result = trial(stages)
        print(stages or "-", *result)
        if stages != "HVWG":
            require(utility(result) < utility(main), "subset "+stages)
    for stages in ("LW", "HLWG"):
        result = trial(stages)
        print(stages, *result)
        require(result == trial(stages.replace("L", "V")), "folded metric")
    require(trial("G") == (0, 0, 504, 0), "graph requires ID")
    require(main == (336, 0, 168, 336), "full panel")
    expected = {"tag_perm": (224, 112), "key_perm": (224, 112), "query_perm": (252, 84)}
    for field in expected:
        rows = [trial(**{field: p}) for p in permutations(IDS)]
        avg = tuple(F(sum(col), len(rows)) for col in zip(*rows))
        print("uniform", field, *avg)
        require(all(utility(row) < utility(main) for row in rows[1:]), field)
        require(avg[:2] == expected[field], "null mean")
        require(avg[3] == main[3] and utility(avg) < utility(main), "matched cost")
    for name, kwargs in (("swap", dict(swap=True)),
                         ("reversed", dict(precision=WHITE[::-1]))):
        row = trial(**kwargs)
        print(name, *row)
        require(row[3] == main[3] and utility(row) < utility(main), name)
    # Index vs an exhaustive check for uniqueness. Same information and fallback.
    probes = scan = 0
    for tag in TAGS:
        ids = [i for s, i in tags if tag == s]
        require(ids == [read_tag(tag, tags)], "index and scan")
        probes += sum(ord(s[0]) % 2 == ord(tag[0]) % 2 for s, i in tags)
        scan += len(tags)
    require((probes, scan) == (5, 9), "comparison counts")
    stale = trial(tag_perm=(1, 2, 0))
    require(stale[:3] == trial("VWG")[:3], "stale tags erase literal gain")
    print("stale cycle", *stale, "tag comparisons", probes*56, "vs", scan*56)
    # An independent trusted build manifest is additional information.
    source = dict(zip(TAGS, IDS))
    for mapping in product(IDS, repeat=3):
        intact = sum(i == j for i, j in enumerate(mapping))
        plain = trial(tag_perm=mapping)
        guarded = trial(tag_perm=mapping, source=source)
        require(plain == (168+56*intact, 56*(3-intact), 168, 336), "stale bypass")
        require(guarded == (168+56*intact, 0, 168+56*(3-intact), 336), "quarantine")
        require(trial(tag_perm=mapping, source=dict(zip(TAGS, mapping))) == plain,
                "common build fault undetectable")
    for choice, word in product(IDS+(None,), WORDS):
        answers = [walk(i, word) for i in (0, 1)]
        chosen = walk(choice, word) if choice is not None else None
        u = sum(0 if chosen is None else (1 if chosen == y else -1) for y in answers)
        require(u <= 0, "paired worlds")
    print("27 tag mappings, independent build checks and paired worlds PASS")
    # Strict nearest with margin b=0 can confidently choose the wrong ID.
    require(trial(precision=EYE) == trial("HVG"), "drop isotropic weighting")
    require(trial(precision=(3,)*3) == trial("HVG"), "isotropic rescaling")
    require(trial(only="alias") == trial("VWG", only="alias"), "drop unused tags")
    require(trial(only="literal") == trial("HG", only="literal"), "drop unused resolver")
    # Known calibration law, enumerated over the same support as the alias test.
    sample = [(2*a, F(b, 4), F(c, 4)) for a, b, c in product((-1, 1), repeat=3)]
    cov = gram(tuple(zip(*reversed(sample))))
    require(all(sum(col) == 0 for col in zip(*sample)) and
            all(F(v, len(sample))*WHITE[i] == (i == j)
                for i, row in enumerate(cov) for j, v in enumerate(row)), "calibration")
    # Unseen near twin with exact unit length. Bound is on squared distances.
    twin = ((1, 0), (F(99, 101), F(20, 101)))
    require(dot(twin[1], twin[1]) == 1, "unit distractor")
    require(nearest(twin[0], twin, (1, 1), F(2, 101)) is None and
            nearest(twin[0], twin, (1, 1), F(1, 101)) == 0, "near twin margin")
    require(nearest(twin[1], twin, (1, 1)) == 1 and
            nearest(twin[0], (twin[0], twin[0]), (1, 1)) is None, "alias limit")
    # A wrong covariance can lose against an unweighted clean-margin decision.
    q = (F(3, 4), F(5, 8), 0)
    require(nearest(q, KEYS, EYE) == 0 and nearest(q, KEYS, WHITE) == 1, "mismatch")



def peer_panel():
    """Recount the peer's 30 words with endpoint truth fixed even without G."""
    words = [w for k in range(1, 5) for w in product("AB", repeat=k)]
    rows = [[0, 0, 0] for _ in range(8)]
    radius = 0
    for kind, i, _, q in cases():
        if kind != "alias":
            continue
        def costs(z):
            return [dot(WHITE, tuple(t*t for t in sub(z, x))) for x in KEYS]
        radius = max(radius, *map(abs, sub(costs(q), costs(KEYS[i]))))
        require(costs(q)[i] == 3 and sorted(costs(KEYS[i]))[1] >= F(65, 4) > 4*3,
                "structured noise radius")
        stale = (i+2) % 3
        starts = (i, stale, nearest(q, KEYS, WHITE), nearest(q, KEYS, EYE),
                  nearest(q, KEYS, WHITE[::-1]), nearest(q, KEYS, WHITE, 19))
        for word in words:
            target = walk(i, word)
            answers = [walk(z, word) if z is not None else None for z in starts]+[i, stale]
            for row, answer in zip(rows, answers, strict=True):
                row[2 if answer is None else int(answer != target)] += 1
    require(radius == 19 and rows[:6] == [[720, 0, 0], [0, 720, 0], [720, 0, 0],
                                        [360, 300, 60], [360, 360, 0], [0, 0, 720]],
            "peer direct panel")
    # Independent endpoint histogram via path counting DP, without iterating words.
    for shift, row in zip((0, 2), rows[6:], strict=True):
        hits = 0
        for i in IDS:
            counts = KEYS[i]
            for _ in range(4):
                counts = add(apply("A", counts), apply("B", counts))
                hits += counts[(i+shift) % 3]
        require(row == [8*hits, 720-8*hits, 0], "fixed graph target")
    print("Peer fixed endpoint no graph intact/stale", rows[6], rows[7])


if __name__ == "__main__":
    occupancy()
    frame_and_rank()
    crossover()
    observer()
    composition()
    braid()
    peer_panel()
    print("PASS", checks, "exact checks")
