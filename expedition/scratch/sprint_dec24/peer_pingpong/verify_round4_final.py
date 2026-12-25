"""Round 4. Standalone finite certificates and controls over integers and rationals."""
from collections import Counter
from fractions import Fraction as F
import itertools
import json
import math

counts = Counter()


def check(condition, label):
    if not condition:
        raise RuntimeError(f"{label} failed at predicate {counts[label]+1}")
    counts[label] += 1


def scales(span, q):
    out = []
    while span:
        out.append(span)
        span = (span * q.numerator) // q.denominator
    return tuple(out)


def machines():
    # All transition tables with states distinguished and all roots allowed.
    # Compare direct word images, successive quotients and partition minima.
    def canon(xs):
        d = {}
        return tuple(d.setdefault(x, len(d)) for x in xs)

    census = {}
    for n in (3, 4):
        qs = tuple(range(n))
        parts = sorted({canon(p) for p in itertools.product(qs, repeat=n)})
        check(len(parts) == (5 if n == 3 else 15), 'aut')
        hist = Counter()
        for t in itertools.product(itertools.product(qs, repeat=n), repeat=2):
            relations = []
            for p in parts:
                if all(p[i] != p[j] or all(p[a[i]] == p[a[j]] for a in t)
                       for i, j in itertools.combinations(qs, 2)):
                    relations.append(p)
            level = qs
            words = [qs]
            for h in range(1, n):
                level = canon(tuple(level[a[i]] for a in t) for i in qs)
                words = [tuple(a[j] for j in w) for w in words for a in t]
                check(level == canon(zip(*words)), 'aut')
                least = min(len(set(p)) for p in relations if all(
                    p[i] != p[j] or level[i] == level[j]
                    for i, j in itertools.combinations(qs, 2)))
                check(least == len(set(level)), 'aut')
                check(max(len(set(w)) for w in words) <= least, 'aut')
            hist[least] += 1
            if n == 3:
                # H=1, all 3-state binary machines. States in two
                # protected fibers, with 0 admitting both colors.
                fibers = ({0, 1}, {0, 2})
                decoder = {}
                for c, src in enumerate(fibers):
                    for letter, a in enumerate(t):
                        dst = sorted({a[i] for i in src})
                        matching = next((colors for colors in itertools.permutations(range(2), len(dst))
                                         if all(j in fibers[b] for b, j in zip(colors, dst))), None)
                        check(matching is not None, 'window')
                        for b, j in zip(matching, dst):
                            decoder[c, letter, b] = j
                for (_, _, c), j in decoder.items():
                    for letter, a in enumerate(t):
                        check(any(decoder.get((c, letter, b)) == a[j] for b in range(2)), 'window')
                if least == 1:
                    check(all(len(set(w)) == 1 for w in words), 'window')
        check(sum(hist.values()) == n**(2*n), 'aut')
        census[str(n)] = dict(hist)
    check(census["3"] == {1: 57, 2: 168, 3: 504}, 'aut')
    return census


def necklace_tests():
    # Explicit finite dual certificates: disjoint rotation cycles and
    # equally many vertices hitting every cycle. Only integer weights.
    out = {}
    for n, weights, goal in ((2, None, 3), (3, (0, 1, -1), 4),
                             (9, (0, 643, 985, 866, 342, -342, -866, -985, -643), 60)):
        words = set(itertools.product((0, 1), repeat=n))
        def orbit(w):
            return {w[j:]+w[:j] for j in range(n)}
        def score(w):
            return sum(x*y for x, y in zip(w, weights))
        cycles = {min(orbit(w)) for w in words}
        check(len(cycles) == goal == sum(2**math.gcd(i, n) for i in range(n)) // n, 'idle')
        if weights is None:
            cut = cycles
        else:
            cut = {w for w in words if score(w) >= 0 > score(w[-1:]+w[:-1]) or
                   (w in cycles and all(score(v) == 0 for v in orbit(w)))}
        check(len(cut) == goal, 'idle')
        for w in cycles:
            check(len(orbit(w) & cut) == 1, 'idle')
        live = words-cut
        depth = 0
        while live:
            nxt = {w for w in live if any(w[1:]+(b,) in live for b in (0, 1))}
            check(len(nxt) < len(live), 'idle')
            depth += 1
            live = nxt
        out[str(n)] = {"cycles": goal, "peeling_rounds": depth}
    for w in words:
        # Idle rotates the window, a reset can install any chosen representative.
        def code(v):
            return v[0], tuple(v[j] << (8-j) for j in range(1, 9))
        c, x = code(w)
        v = w[-1:]+w[:-1]
        check(code(v) == (x[-1], (128*c,)+tuple(t >> 1 for t in x[:-1]))
              and min(orbit(v)) == min(orbit(w)), 'idle')
    check(depth == 55, 'idle')
    # H=1, four states, unary cycle (no idle): all words of length two, exact.
    tour = (0, 0, 1, 1)
    check(len({(tour[i-1], tour[i]) for i in range(4)}) == 4, 'idle')
    # H=2 without idle, repeated involution, all possible binary shift rules.
    # Each distinct two-cycle of tasks needs an even cycle in the window graph.
    best = 0
    for rule in range(256):
        succ = [((w << 1) & 7) | ((rule >> w) & 1) for w in range(8)]
        runs = set()
        for w in range(8):
            seen = []
            while w not in seen:
                seen.append(w)
                w = succ[w]
            cycle = seen[seen.index(w):]
            if len(cycle) % 2 == 0:
                runs.add(min(cycle))
        best = max(best, len(runs))
        check(len(runs) <= 2, 'idle')
    check(best == 2, 'idle')
    out["order_3_even_cycle_max"] = best
    return out


def groups():
    # State r^a s^b. All group elements are letters, acting on the right.
    # The phase variable is used by the spec only. Every window decodes it.
    stats = {}
    for name, m, flip, period, alphabet in (
            ('S3', 3, 2, 9, 2), ('D4', 4, 2, 8, 2),
            ('Z16', 16, 1, 8, 2), ('D32_order64', 32, 2, 7, 3),
            ('S3_H2', 3, 2, 3, 3),
            ('D4_H2', 4, 2, 3, 4)):
        states = tuple(itertools.product(range(m), range(flip)))
        def op(x, y):
            a, b = x
            c, d = y
            return ((a-c if b else a+c) % m, b ^ d)
        def emit(j, s, prev):
            a, b = s
            if name == 'S3_H2':
                return (2, b, a)[j]
            if alphabet == 3:
                # One reserved marker, the reflection, then five digits of a.
                return 2 if j == 0 else b if j == 1 else (a >> (j-2)) & 1
            if alphabet == 4:
                payload = b if j == 0 else (a >> (j-1)) & 1
                return 2*int(j == 0) + payload
            if j in (0, 1, 2, 4):
                return int(j in (2, 4))
            if name == 'S3':
                if j == 3:
                    return b
                return a % 2 if j in (5, 7) else prev[0] // 2
            if name == 'D4':
                return {3: b, 5: a % 2, 6: a // 2, 7: 0}[j]
            return (a >> (0 if j == 3 else j-4)) & 1

        check(all({op(s, a) for s in states} == set(states) for a in states), 'group')
        check(all(op(op(x, y), z) == op(x, op(y, z))
                  for x, y, z in itertools.product(states, repeat=3)), 'group')
        check(any(op(x, y) != op(y, x) for x, y in itertools.product(states, repeat=2))
              == (flip == 2), 'group')
        allowed = [{emit(j, s, prev) for s in states for prev in states} for j in range(period)]
        check(set.union(*allowed) == set(range(alphabet)), 'group')
        for shift in range(1, period):
            check(any(not allowed[i] & allowed[(i+shift) % period] for i in range(period)), 'group')
        # All equal-phase pairs co-emitting identical protected windows.
        # For S3 permit arbitrary pre-window history at the first symbol.
        sizes = []
        for start in range(period):
            pairs = {(s, t) for s, t in itertools.combinations(states, 2)
                     if {emit(start, s, u) for u in states} & {emit(start, t, u) for u in states}}
            for j in range(1, period):
                phase = (start+j) % period
                pairs = {(x, y) for s, t in pairs for a in states
                         for x, y in [(op(s, a), op(t, a))]
                         if emit(phase, x, s) == emit(phase, y, t)}
                if not pairs:
                    break
            sizes.append(j+1)
            check(not pairs, 'group')
        # Suffix shift stores old (c,a) as one binary vector at each age.
        bits = (alphabet*len(states)-1).bit_length()
        top = 2 if period == 3 else 128
        for age in range(period-2):
            scale = top >> age
            for l, r in itertools.product((0, scale), repeat=2):
                check(2*abs((l >> 1)-(r >> 1)) <= abs(l-r), 'group')
        check(period-1 <= 8 and (top >> (period-2)) > 0, 'group')
        stats[name] = {"alphabet": alphabet, "protected_bits": (alphabet-1).bit_length(),
                       "words": (period-1)*bits, "top": top,
                       "window": period, "remaining_collision_pairs": len(pairs),
                       "last_separation_by_phase": sizes}
    check(60 < 64 <= 2**9 and 4 < 6 <= 8, 'group')
    return stats


def delay():
    # A FIFO listed newest first. k-1 segments with single-bit relays,
    # then a plain segment whose last entry also masks the parity bit.
    # The optional final segment holds parity-xored bits.
    result = {}
    tests = [(8, n) for n in (12, 16, 17, 25, 26)] + [(16, 12)]
    tests += [(h, n) for h in (1, 2, 3) for n in range(1, 4*h+3)]
    for h, n in tests:
        k = (max(n-h, 0)+1+h)//(h+1)
        r = 1 << k
        tu = 1 << (max(n-h, 0)+1)
        check((r//2)**(h+1) < tu <= r**(h+1), 'delay')
        # k>1 uses k-1 full initial stages, each followed by a relay.
        remain = n - (h+1)*(k-1)
        check(1 <= remain <= 2*h, 'delay')
        lengths = [h]*(k-1)+[min(h, remain), max(0, remain-h)]
        width = sum(lengths)
        check(k+width == n+1, 'delay')
        def encode(x, p):
            c, w = [], []
            for j, size in enumerate(lengths):
                seg, x = x[:size], x[size:]
                if j == k:
                    seg = tuple(v ^ p for v in seg)
                w.append(tuple(v << (h-1-i) for i, v in enumerate(seg)))
                if j < k-1:
                    c.append(x[0])
                    x = x[1:]
                elif j == k-1:
                    c.append(p ^ seg[-1])
            return tuple(c), tuple(w)

        def tick(c, w, u, a):
            # Only these c' updates depend on w. Same-c injection
            # excludes any dependence on w, even for a one-tap segment.
            newc = [int(bool(seg[-1])) for seg in w[:k-1]]
            p = c[-1] ^ int(bool(w[k-1][-1]))
            inject = (a,)+c[:-1]+(c[-1] ^ u,)
            tail = w[k-1]
            mask = inject[k-1] if len(tail) == 1 else int(bool(tail[-2]))
            newc.append(p ^ u ^ mask)
            neww = []
            for j, seg in enumerate(w):
                taps = [inject[j] << (h-1)] if seg else []
                for i, z in enumerate(seg[:-1]):
                    y = z >> 1
                    taps.append((1 << (h-2-i))-y if j == k and u else y)
                neww.append(tuple(taps))
            return tuple(newc), tuple(neww)

        # Certify the local inequality at every possible shifted source,
        # including the reflected branch. Constants have zero difference.
        for size in lengths:
            for j in range(size-1):
                s = 1 << (h-1-j)
                for x, y, u in itertools.product((0, s), (0, s), (0, 1)):
                    def shr(z):
                        return (s-z) >> 1 if u else z >> 1
                    check(s % 2 == 0 and 2*abs(shr(x)-shr(y)) == abs(x-y), 'delay')
        # Gate values are Boolean affine on code bits, so zero and basis
        # vectors already suffice. Also brute-force n=12 and tiny cases.
        exhaustive = n <= 12
        probes = range(1 << (n+1)) if exhaustive else (
            [0]+[1 << j for j in range(n+1)]+[(1 << (n+1))-1])
        seen = set()
        for i in probes:
            x = tuple((i >> j) & 1 for j in range(n))
            p = i >> n
            c, w = encode(x, p)
            seen.add((c, w))
            read = int(bool(w[-1][-1])) if w[-1] else c[-1]
            check(read == p ^ x[-1], 'delay')
            for u, a in itertools.product((0, 1), repeat=2):
                check(tick(c, w, u, a) == encode((a,)+x[:-1], p ^ u), 'delay')
        check(len(seen) == len(probes), 'delay')
        if h >= 8:
            lb = 1
            while lb**(h+1) < tu:
                lb += 1
            result[f'H{h}_n{n}'] = {"image": tu, "alphabet_lower": lb, "protected_bits": k,
                "workspace_words": width, "raw_bits": k+h*width, "digital": n+1,
                "aut_raw": tu.bit_length()-1+h*min(h, n), "transitions": 4*len(probes),
                "exhaustive": exhaustive}
    return result


def packed():
    # Oldest first. Exhaust all signed difference patterns, including zero.
    output = {}
    for weights, width in (((1, 2, 5, 10, 22, 44, 92, 184), 2), ((1, 3, 9, 27), 1)):
        def code(z):
            return tuple(sum(weights[j]*z[j] for j in range(i, len(z), width)) for i in range(width))
        n = len(weights)
        high = code((1,)*n)
        check(max(high) <= 254, 'packed')
        points = {code(x) for x in itertools.product(range(2), repeat=n)}
        check(len(points) == 2**n > 255**(width-1), 'packed')
        for z in itertools.product((-1, 0, 1), repeat=n):
            d = max(map(abs, code(z)))
            for sign in (1, -1):
                nxt = tuple(sign*x for x in z[1:])+(0,)
                check(2*max(map(abs, code(nxt))) <= d, 'packed')
        output[str(n)] = {"width": width, "maxima": high, "difference_vectors": 3**n}
    # Width lower bound after any protected prefix.
    ds = scales(254, F(1, 2))+(0,)
    check(ds == (254, 127, 63, 31, 15, 7, 3, 1, 0), 'packed')
    for n, k, m in ((12, 1, 3), (16, 1, 4), (25, 2, 6)):
        def possible(w):
            return all((1 << (n-j+1)) <= (1 << (k*(j+1)))*(d+1)**w
                       for j, d in enumerate(ds))
        lower = next(w for w in range(m+1) if possible(w))
        check(lower == {12: 2, 16: 3, 25: 4}[n], 'packed')
        check(n+1 < k+8*m < k+8*(n-k+1), 'packed')
        output[f"n{n}"] = {"word_bounds": [lower, m], "bits_upper": k+8*m}
    return output


def rnd(x, mode):
    lo, r = divmod(x.numerator, x.denominator)
    if mode == 'floor':
        return lo
    if mode == 'trunc':
        return lo + int(x < 0 and r != 0)
    more = 2*r-x.denominator
    if more:
        return lo+int(more > 0)
    if mode == 'even':
        return lo+(lo & 1)
    if mode == 'away':
        return lo+int(x > 0)
    if mode == 'up':
        return lo+1
    raise RuntimeError('unknown rounding')


def pair_depth(states, step, letters):
    # Equal protected values are required until the final edge.
    # Distinct next c and distinct next w terminate a path with a
    # workspace disagreement, but cannot be extended as a shared-c pair.
    depth = {}
    for i, j in itertools.combinations(states, 2):
        if i[0] == j[0]:
            depth[i, j] = 0
    for length in range(1, len(depth)+2):
        live = {}
        for i, j in depth:
            for a in letters:
                x, y = sorted((step(i, a), step(j, a)))
                if x[1] != y[1] and (length == 1 or (x, y) in depth):
                    live[i, j] = length
                    break
        if not live:
            return length
        if len(live) == len(depth) and length > 1:
            return None
        depth = live
    return None


def rounding():
    summary = {}
    grid = {F(i, j) for j in range(2, 34) for i in range(1, j)}
    for q in sorted(grid):
        a = F(1, 2*(1-q))
        R = a // 1
        E = R-int(a == R and R % 2 == 1)
        N = R-int(a == R)
        expected = {'floor': ((-F(1, 1-q))//1+1, 0), 'trunc': (0, 0),
                    'even': (-E, E), 'away': (-R, R), 'up': (-N, R)}
        for mode, (lo, hi) in expected.items():
            fixed = []
            for x in range(-40, 41):
                z = rnd(q*x, mode)
                check(min(x, 0) <= z <= max(x, 0), 'round')
                if x == z:
                    fixed.append(x)
                # Outside the fixed interval every iterate moves inward
                # at least one unit and cannot pass its limiting endpoint.
                goal = min(max(x, lo), hi)
                check(min(x, goal) <= z <= max(x, goal) and
                      (z == goal or abs(z-goal) < abs(x-goal)), 'round')
            check(fixed == list(range(lo, hi+1)), 'round')
        check((E == 0) == (q <= F(1, 2)) and (R == 0) == (q < F(1, 2)), 'round')
        for x in range(-40, 41):
            y = q*x
            i = y//1
            p = y-i
            check((1-p)*i+p*(i+1) == y and (1-p)*abs(i)+p*abs(i+1) == q*abs(x), 'SR')
            sticky = (1-p)*int(x == i)+p*int(x == i+1)
            check(sticky == max(0, 1-(1-q)*abs(x)), 'SR')
        if q in {F(1, 2), F(3, 4), F(4, 5), F(5, 6), F(15, 16), F(31, 32)}:
            summary[str(q)] = {"away": R, "even": E, "floor_min": expected["floor"][0],
                               "A8_H": len(scales(254, q)), "Q15_H": len(scales(65535, q))}
    q = F(4, 5)
    law = {1: F(1)}
    for k in range(1, 65):
        nxt = Counter()
        for x, mass in law.items():
            i = (q*x)//1
            p = q*x-i
            nxt[i] += mass*(1-p)
            nxt[i+1] += mass*p
        law = nxt
        check(law[1] == q**k > 0 and law[0] == 1-q**k, 'SR')
    states = [(0, x) for x in range(5)]
    for mode, depth in (('even', None), ('trunc', 4)):
        check(pair_depth(states, lambda s, _: (0, rnd(q*s[1], mode)), [0]) == depth, 'pair')
    check(rnd(q*2, 'trunc')-rnd(q, 'trunc') == 1 > q, 'pair')
    # Signed truncation with a constant input fixes both 1 and 2.
    check(pair_depth([(0, 1), (0, 2)], lambda s, _: (0, rnd(q*s[1]+1, 'trunc')), [0]) is None, 'pair')
    # Each symbol separately reaches a unique fixed point, alternating sustains a pair.
    ab = ((0, 0, 1), (1, 2, 2))
    for letters, depth in (([0], 2), ([1], 2), ([0, 1], None)):
        check(pair_depth(states[:3], lambda s, a: (0, ab[a][s[1]]), letters) == depth, 'pair')
    check(pair_depth([(0, 0), (0, 1), (1, 0), (1, 1)],
                     lambda s, _: (s[1], s[0]), [0]) == 1, 'pair')
    # A same-c input pair can split c' while retaining unequal w'.
    check(pair_depth([(0, 0), (0, 1), (1, 1)], lambda s, _: (s[1], s[1]), [0]) == 2, 'pair')
    # A strict integer contraction on a filled grid is constant along each edge.
    for q in (F(1, 2), F(4, 5), F(31, 32)):
        check(all((abs(z) <= q) == (z == 0) for z in range(-254, 255)), 'pair')
    q = F(31, 32)
    for mode in ('even', 'away'):
        check({rnd(q*x, mode) for x in range(-127, 128) if rnd(q*x, mode) == x}
              == set(range(-16, 17)), 'pair')
    check(len(scales(254, F(15, 16))) == 53 and len(scales(65535, F(15, 16))) == 139, 'pair')
    return {"slopes": len(grid), "radii": summary, "survival_64_at_unit": str(law[1])}


def ternary():
    # Two possible delays. With n=26 the second half sees the previous
    # 9 binary emissions as side information in every 9-symbol window.
    T = ((0, 1, 2, 0, 0, 1, 1, 0), (2, 1, 1, 2, 0, 1, 1, 2))
    sizes = []
    for inc in range(256):
        tables = []
        p = 0
        for i in range(9):
            tables.append((T[p], T[p^1]))
            p ^= (inc >> i) & 1
        seen = {}
        for initial in (0, 1):
            for word in range(1 << 11):
                # word = previous, nine required data bits, known next bit.
                key = word & 1
                for i, pair in enumerate(tables):
                    key = 3*key+pair[initial][(word >> (8-i)) & 7]
                value = initial, (word >> 1) & 511
                check(seen.setdefault(key, value) == value, 'ternary')
        sizes.append(len(seen))
    for n, labels in ((17, 3), (26, 6)):
        check(labels**9 >= 2**(n-7), 'ternary')
        check((2 if n == 17 else 4)**9 < 2**(n-7), 'ternary')
    return {"T": T, "distinct_keys_per_increment_word": [min(sizes), max(sizes)],
            "n17_alphabet": 3, "n26_upper": 6}


def packet():
    # A common construction also handles noninvertible machines of size <=8.
    marker = (0, 1, 1, 1)
    codes = [marker+x for x in itertools.product((0, 1), repeat=3)]
    seen = {}
    for start in range(7):
        for blocks in itertools.product(range(8), repeat=3):
            w = sum((codes[b] for b in blocks), ())[start:start+9]
            i = (4-start) % 7
            packet_id = (start+i)//7
            label = blocks[packet_id]
            check(4*w[i]+2*w[i+1]+w[i+2] == label, 'window')
            check(seen.setdefault(w, (start, label)) == (start, label), 'window')
    return {"states_up_to": 8, "distinct_nine_windows": len(seen)}


def boundaries():
    """Independent controls for the R1/R2 promotion ledger and its arithmetic."""
    def test(cond):
        check(cond, 'boundary')

    # Projective chord identity on one real chart, including the cap threshold.
    def point(w):
        return F(2*w, 1+w*w), F(1-w*w, 1+w*w)

    def chord(u, v):
        return sum((x-y)**2 for x, y in zip(point(u), point(v), strict=True))

    r = F(1, 2)
    for u in map(F, (-4, -2, -1, 0, 1, 2, 4)):
        for v in map(F, (-4, -2, -1, 0, 1, 2, 4)):
            def norm2(w):
                return F(1+r*r+(1-r*r)*point(w)[1], 2)
            test(chord(r*u, r*v)*norm2(u)*norm2(v) == r*r*chord(u, v))
    test(F(chord(1, -1), chord(2, -2)) == F(25, 16))
    test(F(chord(r, -r), chord(1, -1)) == F(16, 25))
    test(F(-(1-r), 1+r) == -F(1, 3))
    test(F(1, 401) < F(1, 9) < F(101, 901) < F(1, 8))
    test(3*F(35, 100)**2 < F(61, 100)**2)
    for L in (127, 32768):
        test(all(rnd(L*point(F(s, 8*L))[0], 'even') == 0 for s in (-1, 1)))
    test(rnd(F(3, 5)*rnd(F(3, 5), 'even'), 'even') == 1 != rnd(F(9, 25), 'even'))
    test(F(1, 131072)*F(262145, 2)-1 == F(1, 262144))

    # Tied fixed point, complementary dampers, collisions and random-write horizon.
    for a, b in ((r, 0), (0, -r), (F(3, 10), F(4, 10))):
        test((a*7+(1-a)*7, b*7-b*7) == (7, 0))
    for d in range(2, 10):
        h, k = (r,)+(1,)*(d-1), (1,)+(r,)*(d-1)
        test(all(x+y == 1+r and x*y == r for x, y in zip(h, k, strict=True)))
        test((h[::-1] == k) == (d == 2))
    survival = F(63, 64)
    test(2*(1-survival**3) <= F(1, 10) < 2*(1-survival**4))
    test(survival**8191 < F(1, 2**180))
    test(8192*4 > 64*32*8 and 8*4 == 32 and 4*48*32 == 6144)
    test(10**2+6**2+6**2+10**2+16**2 == 528)
    test(F(1, 2)**2*2 == F(1, 2))
    test(F(5, 13)**2+F(12, 13)**2 == 1 and 5**2-12**2 < 0)
    test(F(1, 2)*F(1, 2) < F(1, 2))
    # XOR with a retained orientation, action omitted vs present, and PRH spectrum.
    rows = list(itertools.product((0, 1), repeat=2))
    for o in (0, 1):
        cond = [(x, t) for x, t in rows if x ^ t == o]
        test({x for x, _ in cond} == {0, 1} and all((t ^ o) == x for x, t in cond))
        test(sum(F(1, 2)*2*(x-r)**2 for x, _ in cond) == r)
    signs = list(itertools.product((-1, 1), repeat=2))
    for i, j in rows:
        for a, b in signs:
            value = sum(F((2+a*c)*(4+3*b*d), 32)*c**i*d**j for c, d in signs)
            test(value == a**i*b**j*r**i*F(3, 4)**j)
    test(all(sum(a*b*a**i*b**j for a, b in signs) == 0 for i, j in rows[:-1]))
    # Canary epochs count 256 token ticks each. One selected bit-plane per epoch.
    upper = {(lane, bit) for lane in range(16) for bit in range(1, 4)}
    hits = [{p for p in upper if p[1] == (e & 3)} for e in range(4)]
    test(list(map(len, hits)) == [0, 16, 16, 16] and set.union(*hits) == upper)
    test(F(30000, 256*4) == F(1875, 64))
    return {"random_write_limit_d64_mse_tenth": 4, "rotating_plane_coverage": list(map(len, hits))}


def grids():
    # Independent DP on sums of positive odd squares, bounded by 4L^2.
    rect = {}
    for L in range(1, 34):
        target = 4*L*L
        odds = [k*k for k in range(1, 2*L, 2)]
        reachable = 1
        mask = (1 << (target+1))-1
        hit = []
        for d in range(1, 17):
            bits = 0
            for v in odds:
                bits |= reachable << v
            reachable = bits & mask
            attains = bool(reachable >> target)
            check(attains == (d <= target and (d-target) % 8 == 0), 'parity')
            if attains:
                hit.append(d)
        rect[str(L)] = hit
    check(rect["1"] == [4] and 12 % 8 == 4, 'parity')
    check(rect["2"] == [8, 16] and rect["3"] == [4, 12], 'parity')
    def attain(L, d):
        if L < 1 or d < 1:
            raise ValueError("positive dimension and scale required")
        return d <= 4*L*L and (d-4*L*L) % 8 == 0
    try:
        attain(0, 8)
    except ValueError:
        check(True, 'parity')
    else:
        raise RuntimeError('L=0 accepted')
    # Find actual witnesses also at large scale using odd triples.
    examples = {}
    for L in (1, 2, 3, 7, 127, 128, 32768):
        for d in range(1, 17):
            if not attain(L, d):
                continue
            v = 4*L*L-(d-3)
            sol = None
            for x in range((math.isqrt(v-2)-1)//2*2+1, 0, -2):
                for y in range(1, math.isqrt(v-x*x-1)+1, 2):
                    z = math.isqrt(v-x*x-y*y)
                    if z*z == v-x*x-y*y:
                        sol = [x, y, z]+[1]*(d-3)
                        break
                if sol:
                    break
            check(sol is not None and len(sol) == d and all(k & 1 for k in sol)
                  and sum(k*k for k in sol) == 4*L*L, 'parity')
            examples[f'{L}_{d}'] = sol
    check(sum(k*k for k in (255, 21, 7, 3, 3, 1, 1, 1)) == 4*128**2, 'parity')
    check(4*127**2 == sum(k*k for k in [127]*4), 'parity')
    check(F(3, 64516)-F(465, 10**7) == F(3, 32258000000), 'parity')
    check(F(3-F(1, 509), 64516) == F(763, 16419322) < F(465, 10**7), 'parity')
    for d, L, gap, saved in ((3, 127, 1, F(1, 1527)), (4, 2, 4, F(1, 9)),
                              (3, 128, 3, F(1, 513)), (4, 128, 4, F(1, 513))):
        check(min((d-4*L*L) % 8, (4*L*L-d) % 8) == gap, 'parity')
        check(F(gap, d*(4*L+1)) == saved, 'parity')
    for a in range(-4, 5):
        for b in range(-4, 5):
            L = 1+a*a+b*b
            triple = (2*a, 2*b, 1-a*a-b*b)
            for k in (1, 2, 3, 7, 127, 128, 32768):
                for mode in ('even', 'away'):
                    err = sum((F(x, L)-F(rnd(F(x*k, L), mode), k))**2 for x in triple)
                    gap = min((3-4*k*k) % 8, (4*k*k-3) % 8)
                    check(err*4*k*k <= 3-F(gap, 4*k-1) < 3-F(gap, 4*k+1), 'parity')
    # Corner displacements also give a positive gap for d > 4 L^2.
    for L, d in ((1, 12), (1, 16), (2, 24), (3, 44)):
        target = 4*L*L
        check(not attain(L, d) and d > target and (d-target) % 8 in (0, 4), 'parity')
        err = F(target, 4*L*L)
        check(err*4*L*L <= d-F(d-target, 4*L-1), 'parity')
    # Strict signed +1 clips, despite a unit block. Q1.15 cannot store 2^-17.
    check(F(1, 32768)**2 > F(3, 4*32768**2), 'parity')
    check(rnd(F(32768, 131072), 'even') == 0, 'parity')
    return {"L1_to_3": [rect[str(i)] for i in (1, 2, 3)], "DP_cases": len(rect)*16,
            "constructive_examples": examples}


def quadrature():
    gray = ((0, 0), (0, 1), (1, 1), (1, 0))
    vec_square = ((0, 0), (1, 0), (1, 1), (0, 1))
    vec = ((1, 0), (0, 1), (-1, 0), (0, -1))
    luts = (0x10, 0x20, 0x80, 0x40)
    for j, (a, b) in enumerate(gray):
        x, y = vec[j]
        check(gray[(j+1) % 4] == (b, 1-a) and vec[(j+1) % 4] == (-y, x), 'LOP3')
        for mask in (0, 1):
            out = [(v >> (4*mask+2*a+b)) & 1 for v in luts]
            check(out == [mask*int(i == j) for i in range(4)], 'LOP3')
    tbr = {}
    for byte in range(256):
        bins = [(byte & (0x11 << i)).bit_count() for i in range(4)]
        x, y = bins[0]-bins[2], bins[1]-bins[3]
        direct = tuple(sum(vec[i % 4][k] for i in range(8) if byte & (1 << i)) for k in (0, 1))
        check(direct == (x, y) and sum(bins) == byte.bit_count(), 'LOP3')
        tbr[byte] = x*x+y*y
    check(tbr[17] == 4 and tbr[85] == tbr[5] == tbr[10] == 0, 'LOP3')
    # All signed permutations of the square lattice; also the oblique order-3 map.
    orders = Counter()
    for u, v in itertools.product(vec, repeat=2):
        if u[0]*v[0]+u[1]*v[1] != 0:
            continue
        x, y = (1, 0), (0, 1)
        for i in range(1, 5):
            x, y = (tuple(w[0]*a+w[1]*b for a, b in zip(u, v)) for w in (x, y))
            if (x, y) == ((1, 0), (0, 1)):
                orders[i] += 1
                break
    check(orders == {1: 1, 2: 5, 4: 2}, 'LOP3')
    for x, y in vec:
        a, b = x, y
        for j in range(3):
            a, b = -b, a-b
            check(((a, b) == (x, y)) == (j == 2), 'LOP3')
    cycles = {}
    for s in range(1, 9):
        D = 1 << s
        q = F(D-1, D)
        def denom(p):
            return 1+q**(2*p)-2*vec[p % 4][0]*q**p
        for p in range(1, 65):
            check((denom(p) > denom(4)) == (p != 4), 'LOP3')
            if p > 2:
                check(all((1-(sgn*q)**p)**2 > (1-q*q)**2 for sgn in (-1, 1)), 'LOP3')
        gain = F(denom(2), denom(4))
        check(gain == F(D**4, (2*D-1)**2), 'LOP3')
        for x in range(-512, 513):
            u = abs(x)
            tr = (1 if x >= 0 else -1)*(u-((u+D-1) >> s))
            check(tr == rnd(q*x, 'trunc'), 'dyadic')
            bad = x-(x >> s)
            check(bad == -((-q*x)//1) and (bad == x) == (0 <= x < D), 'dyadic')
            check((D*tr == (D-1)*x) == (x % D == 0), 'dyadic')
            # Use widened absolute value. Subtract nearest leak with correct
            # parity of the retained value, not that of the leak.
            l, rem = divmod(u, D)
            even = u-l-int(2*rem > D or (2*rem == D and (u-l) & 1))
            away = u-l-int(2*rem > D)
            check(even == rnd(q*u, 'even') and away == rnd(q*u, 'away'), 'dyadic')
            z, y = x, 0
            for _ in range(4):
                z, y = -(y-(y >> s)), z-(z >> s)
            check(y == 0 and (x == 0 or abs(z) < abs(x)), 'dyadic')
        if s not in (4, 5):
            continue
        check(gain == (F(65536, 961) if s == 4 else F(1048576, 3969)), 'LOP3')
        cycles[str(s)] = {"ideal_power_ratio": str(gain)}
        for mode in ('shift', 'trunc', 'away', 'even', 'mag'):
            def damping(x):
                if mode == 'shift':
                    return x-(x >> s)
                if mode == 'mag':
                    return x-((1 if x >= 0 else -1)*(abs(x) >> s))
                return rnd(q*x, mode)
            # A shared input can preserve a whole cycle of disagreements.
            v0 = int(mode == 'trunc')
            square = [(v0+x, v0+y) for x, y in vec_square]
            for i, (x, y) in enumerate(square):
                check((1+v0-damping(y), v0+damping(x)) == square[(i+1) % 4], 'dyadic')
            for period in (2, 4):
                x = y = 0
                path = []
                while (x, y) not in path:
                    check(len(path) <= D+2, 'dyadic')
                    path.append((x, y))
                    for j in range(period):
                        x, y = -damping(y)+int(j+1 == period), damping(x)
                loop = path[path.index((x, y)):]
                if period == 2:
                    expected = [(1, 0)] if mode == 'trunc' else [(0, 0), (1, 0)]
                else:
                    expected = [({'shift': 1, 'trunc': 1, 'mag': D}.get(mode, D//2+1), 0)]
                check(loop == expected, 'dyadic')
                cycles[str(s)][mode+str(period)] = loop
            # Kick budget on a symmetric signed range.
            for B in (127, 32767):
                bound = max(abs(damping(B)), abs(damping(-B)))
                limit = B-bound
                check(0 <= limit and bound+limit == B < bound+limit+1, 'dyadic')
                if mode == 'trunc':
                    check(limit == ((B+D-1) >> s), 'dyadic')
                if mode == 'shift':
                    check(limit == B >> s, 'dyadic')
        check(damping(1) == 1, 'dyadic')
    check(127-((127+15) >> 4)+9 == 128, 'dyadic')
    check(F(4, 3) > F(4096, 3969), 'LOP3')
    return {"immediates": luts, "signed_permutation_orders": dict(orders),
            "distinct_byte_powers": sorted(set(tbr.values())), "postkick": cycles}


def hall_groups():
    """H=1 independent incidence test. Composition on the right, all six states observable."""
    Q = tuple(range(6))
    perms = tuple(itertools.permutations(range(3)))
    sym = tuple(tuple(perms.index(tuple(p[j] for j in a)) for a in perms) for p in perms)
    cyc = tuple(tuple((x+a) % 6 for a in Q) for x in Q)
    for triple in itertools.combinations(Q, 3):
        check(any({sym[x][a] for x in triple} == set(Q)-set(triple) and sym[a][a] == 0
                  for a in Q), "hall")
    # For K=3 the only possible incidences are vertices and edges of a triangle.
    edges = tuple(itertools.combinations_with_replacement(range(3), 2))

    def incidences(order, alphabet):
        return {q: set(edge) for q, edge in zip(order, alphabet, strict=True)}

    def stars(A, k):
        return [tuple(q for q in Q if i in A[q]) for i in range(k)]

    def matching(A, triple):
        return next((p for p in itertools.product(*(sorted(A[q]) for q in triple))
                     if len(set(p)) == len(triple)), None)

    results = {}
    for name, table, letters, expected in (("S3", sym, Q, 0), ("Z6", cyc, Q, 16),
                                            ("S3_generators_idle", sym, (0, 1, 2), 2)):
        valid = []
        for tail in itertools.permutations(Q[1:]):
            order = (0,)+tail
            A = incidences(order, edges)
            rows = stars(A, 3)
            images = {tuple(sorted(table[q][a] for q in row)) for a in letters for row in rows}
            ok = all(matching(A, image) is not None for image in images)
            check(ok == all(tuple(sorted(set(Q)-set(row))) not in images for row in rows), "hall")
            if ok:
                valid.append((len(images), order))
        check(len(valid) == expected, "hall")
        if name == "S3":
            k, A = 4, incidences(Q, itertools.combinations(range(4), 2))
        else:
            k, A = 3, incidences(min(valid)[1], edges)
            check({n for n, _ in valid} == ({6} if name == "Z6" else {9}), "hall")
        rows = stars(A, k)
        # A workspace word names the translated star. Precompute a fixed injection per word.
        words = sorted({tuple(sorted(table[q][a] for q in row)) for a in letters for row in rows})
        decode, encode = {}, {}
        for w, image in enumerate(words):
            rep = matching(A, image)
            check(rep is not None, "hall")
            for c, q in zip(rep, image, strict=True):
                decode[c, w] = q
                encode[w, q] = c
        check(set(decode.values()) == set(Q), "hall")
        for (c, w), q in decode.items():
            for a in letters:
                neww = words.index(tuple(sorted(table[x][a] for x in rows[c])))
                newq = table[q][a]
                newc = encode[neww, newq]
                check(decode[newc, neww] == newq and newc in A[newq], "hall")
        results[name] = {"min_protected_states": k, "valid_triangle_labelings_of_120": len(valid),
                         "realization_workspace_symbols": len(words)}
    return results



def schur_tests():
    """Linear SNR, sampling under specified laws, covariance shift and rare posteriors."""
    def test(condition):
        check(condition, "SG")

    def snr(v, mu, cov):
        x, y = v
        a, c, d = cov
        return F((x * mu[0] + y * mu[1]) ** 2, a*x*x + 2*c*x*y + d*y*y)

    def positive(cov):
        a, c, d = cov
        return a > 0 and a*d > c*c

    def sample(rows):
        n = len(rows)
        sx = sum(x for x, _ in rows)
        sy = sum(y for _, y in rows)
        return (F(sum(x*x for x, _ in rows), n) - F(sx, n)**2,
                F(sum(x*y for x, y in rows), n) - F(sx*sy, n*n),
                F(sum(y*y for _, y in rows), n) - F(sy, n)**2)

    base = a, c, d = F(1001, 10), F(100), F(1001, 10)
    beta, s = F(c, d), a - F(c*c, d)
    mu, dock = (1, 0), (1001, -1000)
    naive, optimum = snr(mu, mu, base), snr(dock, mu, base)
    test(positive(base) and beta == F(1000, 1001) and s == F(2001, 10010))
    test(naive == F(10, 1001) and optimum == F(1, s) == F(10010, 2001))
    test(F(optimum, naive) == F(1002001, 2001))
    future = (1000, 1001)
    test(snr(dock, future, base) == 0 < snr(future, future, base))
    flip = snr(dock, mu, (a, -c, d))
    test(F(flip, optimum) == F(2001, 4002001) and F(flip, naive) == F(1002001, 4002001))
    # Scalar score with the target fixed. Include a range of signs and exact ties.
    for cov in [base, (a, -c, d), (F(2), F(0), F(3)), (F(5), F(1), F(1))]:
        aa, cc, dd = cov
        b = F(cc, dd)
        residual = aa - b*cc
        for t in [b, 2*b, F(0), *[F(i, 10) for i in range(-21, 22)]]:
            direct = snr((1, -t), mu, cov)
            excess = dd * (t-b)**2
            test(direct == F(1, residual+excess))
            test((direct*residual == 1) == (t == b))
            test((direct*aa > 1) == (abs(t-b) < abs(b)))
            for p in (F(1, 2), F(99, 100), F(1)):
                test((direct*residual >= p) == (p*excess <= residual*(1-p)))
    # Tall isometry preserves covariance on the image. The hub has a null vector.
    q = ((F(3, 5), 0), (F(4, 5), 0), (0, 1))
    cov = ((a, c), (c, d))
    hub = [[sum(x[i]*cov[i][j]*y[j] for i in range(2) for j in range(2))
            for y in q] for x in q]
    for i, j in itertools.product(range(2), repeat=2):
        test(sum(x[i]*x[j] for x in q) == int(i == j))
        test(sum(q[k][i]*hub[k][l]*q[l][j] for k in range(3) for l in range(3))
             == cov[i][j])
    test(all(4*x[0]-3*x[1] == 0 for x in hub))
    # Sharp relative perturbation bound. Whitened target (2,1) attains equality.
    for eta in (F(0), F(1, 10), F(3, 5), F(9, 10)):
        for x in range(1, 10):
            z = (x, 1)
            v = (F(x, 1+eta), F(1, 1-eta))
            retention = F(snr(v, z, (1, 0, 1)), x*x+1)
            test(retention >= 1-eta*eta)
            if x == 2 and eta == F(3, 5):
                test(retention == F(16, 25))

    # Bad samples from a bounded common component of a finite mixture.
    # Show the full empirical rank, the slope error and the failure on true C.
    def common(y, mean_square):
        return -y + y*y - mean_square, y

    m = 5
    support = [F(j, 10*m) for j in range(-m, m+1) if j]
    d0 = F(sum(y*y for y in support), 2*m)
    rows = [common(y, d0) for y in support]
    B = sample(rows)
    test(B[0]+B[2] < F(1, 10) == a-c and B[1] == -d0)
    for size in (3, 4, 6):
        for obs in itertools.combinations(rows, size):
            emp = sample(obs)
            test(positive(emp) and emp[1] < 0)
            t = F(emp[1], emp[2])
            ybar = F(sum(y for _, y in obs), size)
            test(t-beta == F(sum((y-ybar)*(x-beta*y) for x, y in obs), size*emp[2]))
            test(snr((1, -t), mu, base) < naive)
    # E[Y^2] and E[Y^4] for a signed uniform grid. The rare law restores C.
    for m in (5, 10**9):
        second = F((m+1)*(2*m+1), 6*(10*m)**2)
        fourth = F((m+1)*(2*m+1)*(3*m*m+3*m-1), 30*(10*m)**4)
        common_cov = second + fourth - second**2, -second, second
        if m == 5:
            test(common_cov == B)
        eps = F(1, 10**7)
        rare = tuple(F(x-(1-eps)*b, eps) for x, b in zip(base, common_cov))
        test(positive(common_cov) and common_cov[0]+common_cov[2] < a-c)
        test(positive(rare))
        test(tuple(eps*r+(1-eps)*b for r, b in zip(rare, common_cov)) == base)
        # Explicit rational realization using independent symmetric three-point laws.
        def scalar_law(var):
            k = math.isqrt(var.numerator//var.denominator)+1
            p = F(var, 2*k*k)
            return ((-k, p), (0, 1-2*p), (k, p))

        atoms = [(F(rare[1]*y, rare[2])+z, y, py*pz)
                 for y, py in scalar_law(rare[2])
                 for z, pz in scalar_law(rare[0]-F(rare[1]**2, rare[2]))]
        test(all(w > 0 for _, _, w in atoms) and sum(w for _, _, w in atoms) == 1)
        test(sum(x*w for x, _, w in atoms) == 0 == sum(y*w for _, y, w in atoms))
        test((sum(x*x*w for x, _, w in atoms), sum(x*y*w for x, y, w in atoms),
              sum(y*y*w for _, y, w in atoms)) == rare)
    n = 384
    failure_lb = (1-eps)**n * (1-F(n*(n-1), 4*m))
    test(failure_lb > F(9999, 10000))

    # Gaussian in-domain plug-in estimate. Rational bounds on beta probabilities.
    # I_nu(x) = integral from 0 to x of (1-z^2)^(nu/2-1).
    u = F(1, 10)
    r = 1-u*u
    def advance(nu, stop, left, right, power):
        while nu < stop:
            left = F(nu*left + u*power, nu+1)
            right = F(nu*right, nu+1)
            power *= r
            nu += 2
        return F(left, right)

    even = advance(2, 382, u, F(1), r)
    test(F(949783, 10**6) < even < F(949784, 10**6) < F(19, 20))
    root_lower = F(994987, 10**6)
    test(root_lower**2 < r)
    half_pi_upper = 2*sum(F((-1)**k*(F(1, 2)**(2*k+1)+F(1, 3)**(2*k+1)), 2*k+1)
                          for k in range(7))
    odd_lower = advance(1, 383, u+F(u**3, 6), half_pi_upper, root_lower)
    test(odd_lower > F(950080, 10**6) > F(19, 20))
    for nu in (2, 3, 382, 383):
        mean = F(nu, nu+1)
        second_moment = F(nu*(nu+2), (nu+1)*(nu+3))
        test(second_moment-mean**2 == F(2*nu, (nu+1)**2*(nu+3)))

    # Binary posteriors at 0 and 1. All entropies use natural logs.
    e = F(1, 10000)
    b2 = 2*((1-e)*e**2+e*(1-e)**2)
    upper = F(b2, e)
    test(b2 == 2*e*(1-e) and upper == F(19998, 10000))

    def log_interval(x):
        y = F(x-1, x+1)
        test(0 < y < 1)
        lo = sum(F(2*y**i, i) for i in range(1, 18, 2))
        return lo, lo+F(2*y**19, 19*(1-y*y))

    logs = [log_interval(x) for x in (F(2), F(5, 4), F(10000, 9999))]
    test(2**12*F(5, 4)**4 == F(1, e))
    lo, hi = [e*(12*x+4*y)+(1-e)*z for x, y, z in zip(*logs)]
    test(b2 < F(102102903, 10**11) < lo < hi < F(102102904, 10**11) < upper)
    test(1958*hi < upper < 1959*lo)
    return {"snr": str(optimum), "gain": str(F(optimum, naive)),
            "sign_shift_retained": str(F(flip, optimum)), "sharp_retention": "16/25",
            "gaussian_centered_min_n_99pct_with_95pct_confidence": 384,
            "mixture_n384_failure_gt": "9999/10000",
            "rare_spike_upper_over_entropy_open": [1958, 1959]}


def posterior_tests():
    """Exact SNR optimum with a positive binary posterior gap for the same fault."""
    s, d, beta = F(2001, 10010), F(1001, 10), F(1000, 1001)
    middle = F(d-F(5*s, 2), 1-s)
    p = F(middle, 144)
    check(0 < p < 1, "posterior")
    law = [(-1, -2, F(s, 4)), (-1, 2, F(s, 4)), (1, -1, F(s, 4)), (1, 1, F(s, 4)),
           (0, -12, F((1-s)*p, 2)), (0, 12, F((1-s)*p, 2)), (0, 0, (1-s)*(1-p))]
    obs = [(e+beta*y, y, w) for e, y, w in law]
    check(sum(w for _, _, w in obs) == 1, "posterior")
    check(sum(x*w for x, _, w in obs) == 0 == sum(y*w for _, y, w in obs), "posterior")
    check(sum(x*x*w for x, _, w in obs) == d == sum(y*y*w for _, y, w in obs), "posterior")
    check(sum(x*y*w for x, y, w in obs) == 100, "posterior")
    raw, bins = {}, {}
    for label in (-1, 1):
        for x, y, mass in obs:
            raw.setdefault((x+label, y), set()).add(label)
            z = x+label-beta*y
            bins.setdefault(z, []).append((int(label == 1), F(mass, 2)))
    check(all(len(labels) == 1 for labels in raw.values()), "posterior")
    scatter = F(0)
    for z, rows in bins.items():
        total = sum(w for _, w in rows)
        post = F(sum(k*w for k, w in rows), total)
        if z == 0:
            check(post == F(1, 2) and total == F(s, 2), "posterior")
        else:
            check(post == int(z > 0), "posterior")
        direct = 2*sum(w*(k-post)**2 for k, w in rows)
        pairs = 2*sum(F(w*v*(k-j)**2, total)
                      for (k, w), (j, v) in itertools.combinations(rows, 2))
        inc = n = mean = F(0)
        for k, w in rows:
            inc += F(2*n*w*(k-mean)**2, n+w)
            mean = F(n*mean+w*k, n+w)
            n += w
        check(direct == pairs == inc, "posterior")
        check((direct == 0) == (z != 0), "posterior")
        scatter += direct
    check(scatter == F(s, 4), "posterior")
    return {"lost_bits": str(F(s, 2)), "scatter": str(scatter)}


def wy_tests():
    """Realify Gaussian-rational operators into interleaved pairs of coordinates."""
    def test(condition):
        check(condition, "WY")

    def eye(k):
        return [[int(i == j) for j in range(k)] for i in range(k)]

    def tr(A):
        return [list(x) for x in zip(*A, strict=True)]

    def mul(A, *factors):
        for B in factors:
            cols = tr(B)
            A = [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols]
                 for row in A]
        return A

    def add(A, B, scale=1):
        return [[x+scale*y for x, y in zip(a, b, strict=True)]
                for a, b in zip(A, B, strict=True)]

    def scalar(a, b):
        return [[a, -b], [b, a]]

    zero, axis = (0, 0, 0, 0), (1, 0, 0, 0)
    keys = (zero, axis, (F(3, 5), 0, 0, F(4, 5)), (1, 1, 1, 1),
            (F(1, 2), 0, F(1, 3), 0), axis)
    gates = ((1, 0), (F(1, 2), 0), (F(8, 13), F(-12, 13)), (0, 0),
             (1, F(1, 3)), (F(1, 4), F(-1, 8)))
    n = 2*len(keys)
    U, D, E = [], [[0]*n for _ in range(n)], [[0]*n for _ in range(n)]
    direct = wrong = eye(4)
    ledger = [[0]*4 for _ in range(4)]
    # Direct left-to-right stream, with zero key, zero gate and repeated active axis.
    for j, (key, gate) in enumerate(zip(keys, gates, strict=True)):
        x, y, z, w = key
        u = scalar(x, y) + scalar(z, w)
        U.extend(tr(u))
        a, b = gate
        d = scalar(a, b)
        ell = 2*a - (a*a+b*b)*sum(x*x for x in key)
        for i in range(2):
            D[2*j+i][2*j:2*j+2] = d[i]
            E[2*j+i][2*j+i] = ell
        H = add(eye(4), mul(u, d, tr(u)), -1)
        test(add(eye(4), mul(tr(H), H), -1) ==
             mul(u, scalar(ell, 0), tr(u)))
        ledger = add(ledger, mul(tr(direct), u, tr(u), direct), ell)
        direct, wrong = mul(H, direct), mul(wrong, H)
    U = tr(U)
    test(direct != wrong)
    defect = add(eye(4), mul(tr(direct), direct), -1)
    test(ledger == defect)
    G = mul(tr(U), U)
    L = [[x if i//2 > j//2 else 0 for j, x in enumerate(row)] for i, row in enumerate(G)]
    lower = mul(L, D)
    C = eye(n)
    for _ in range(len(keys)-1):
        C = add(eye(n), mul(lower, C), -1)
    test(mul(add(eye(n), lower), C) == eye(n))
    T = mul(D, C)
    test(T == add(D, mul(D, L, T), -1))
    test(direct == add(eye(4), mul(U, T, tr(U)), -1))
    coeff = add(add(T, tr(T)), mul(tr(T), G, T), -1)
    test(coeff == mul(tr(C), E, C))
    test(coeff[0][0] == 2 and all(row[0] == 0 for row in U))
    test(all(x == 0 for x in T[6]) and all(row[6] == 0 for row in T))
    test(defect == mul(U, coeff, tr(U)))
    J = [eye(n)[n-2-2*(i//2)+i%2] for i in range(n)]
    upper = mul(J, T, J)
    test(all(upper[i][j] == 0 for i in range(n) for j in range(n) if i//2 > j//2))
    rev = mul(U, J)
    test(direct == add(eye(4), mul(rev, upper, tr(rev)), -1))
    test(direct != add(eye(4), mul(U, tr(T), tr(U)), -1))
    # Two scalar affine writes and rescaling of the homogeneous coordinate.
    f = lambda x: F(1, 2)*x + F(1, 2)
    test(f(2) != f(1))
    for scale in (F(1, 7), -3, 12):
        x, w = f(2)*scale, scale
        test(F(2*x+3*w, w) == 2*f(2)+3)
    # Damped nonreal scaled rotation via three real rank-one factors.
    r = F(1, 2)
    normal = [[F(3, 5)], [F(4, 5)]]
    reflection = add(eye(2), mul(normal, tr(normal)), -2)
    test(mul(reflection, [[1, 0], [0, r]], [[-r, 0], [0, 1]]) ==
         scalar(F(-7*r, 25), F(24*r, 25)))
    # Chronological aligned factors give state conditioning 2^n.
    for length in (1, 2, 4, 8, 16, 32, 64):
        total = sum(r**(j+1) for j in range(length))
        test(1-total == F(1, 2**length))
        for beta in (F(1, 2), F(2)):
            row = [beta]+[-beta**2*(1-beta)**j for j in range(length-1)]
            inv = [F(1, beta)]+[1]*(length-1)
            test(all(sum(row[j]*inv[i-j] for j in range(i+1)) == int(i == 0)
                     for i in range(length)))
            kappa = sum(map(abs, row))*sum(map(abs, inv))
            test(kappa == ((2*length-1)**2 if beta == 2
                           else beta*(2-r**(length-1))*(length-1+F(1, beta))))
    return {"realified_keys": len(keys), "zero_key_coefficient_defect": int(coeff[0][0]),
            "reversal_changes_product": direct != wrong, "aligned_state_kappa64": 2**64}


def spin_tests():
    """Independent real-density update, coupled tests, and integer path recurrence."""
    def dot(x, y):
        return sum(u * v for u, v in zip(x, y, strict=True))

    def cross(x, y):
        return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))

    def lift(x, y):
        r = x*x + y*y
        return tuple(F(t, 1+r) for t in (2*x, 2*y, 1-r))

    points = [(F(i, 5), F(j, 3)) for i in (-2, 0, 1, 4) for j in (-1, 0, 3, 7)]
    for u in points:
        s = lift(*u)
        check(dot(s, s) == 1 and s[2] != -1, "stereo")
        for v in points:
            t = lift(*v)
            d2 = sum((a-b)**2 for a, b in zip(u, v, strict=True))
            check((2-2*dot(s, t))*(1+dot(u, u))*(1+dot(v, v)) == 4*d2, "stereo")

    # M rho M^* with M=A I + C B.sigma, rho=(I+s.sigma)/2.
    # Compute the trace and spin directly, without a spinor chart or square root.
    def push(s, B, h, a, b):
        z, w = h*a*F(1, 4), -h*b*F(1, 4)
        r, p = dot(B, B), dot(B, s)
        ar, ai = 1+(z*z-w*w)*r, 2*z*w*r
        cr, ci = 2*z, 2*w
        aa, cc = ar*ar+ai*ai, cr*cr+ci*ci
        re, im = cr*ar+ci*ai, ci*ar-cr*ai
        trace = aa+cc*r+2*re*p
        check(trace >= 0, "spin")
        v = tuple((aa-cc*r)*x+2*(cc*p+re)*y+2*im*t
                  for x, y, t in zip(s, B, cross(s, B), strict=True))
        check(dot(v, v) == trace**2, "spin")
        return None if trace == 0 else tuple(F(x, trace) for x in v)

    north = (0, 0, 1)
    south = (0, 0, -1)
    for h in (0, F(1, 2), 1, 2, 4, 10):
        for b in (0, 1, 3):
            check(push(north, north, h, 1, b) == north, "spin")
            check(push(south, north, h, 1, b) == (None if (h, b)==(4, 0) else south), "spin")
            check(push((0, 1, 0), (0, 0, 0), h, 1, b) == (0, 1, 0), "spin")
            z, w = h*F(1, 4), -h*b*F(1, 4)
            den = (1+z)**2+w*w
            real, imag = F(1-z*z-w*w, den), F(-2*w, den)
            c, d = real**2-imag**2, 2*real*imag
            check((c*c+d*d < 1) == (h > 0), "spin")
            check(push((1, 0, 0), north, h, 1, b) == lift(c, d), "spin")
    check(push(lift(100, 0), north, 4, 1, 0) == north, "spin")
    # Coefficients of (1+z)^2 (1-4z+8z^2) - (1-z)^2.
    coeffs = [-1, 2, -1, 0, 0]
    for i, a in enumerate((1, 2, 1)):
        for j, b in enumerate((1, -4, 8)):
            coeffs[i+j] += a*b
    check(coeffs == [0, 0, 0, 12, 8], "spin")

    # Tangent gain about a uniform state with zero exchange field.
    for a, b in ((1, 0), (1, 1), (3, 4), (0, 1)):
        D = a*a+b*b
        for x in [F(j, 16) for j in range(1, 65)] + [F(2*a, D)]:
            r, t = 1-a*x+(a*a-b*b)*x*x*F(1, 2), b*x*(1-a*x)
            f = -2*a+2*a*a*x-a*D*x*x+D*D*x**3*F(1, 4)
            check(r*r+t*t-1 == x*f, "spin")
            check((2*a*a-2*a*D*x+3*D*D*x*x*F(1, 4) > 0) == (a > 0 or x > 0), "spin")
            check((((1-a*x)**2+(b*x)**2) <= 1) == (D*x <= 2*a), "spin")
            if b == 0:
                check((r*r+t*t <= 1) == (a*x <= 2), "spin")
            if a == 0:
                check(r*r+t*t == 1+x**4*F(1, 4), "spin")
            if x*D == 2*a:
                check(D*f == -2*a*b*b, "spin")

    # Frozen explicit Cayley with axis a s×B + b B has identity pole branch.
    # At h=4 the implicit midpoint admits south -> e1 instead.
    s1 = (1, 0, 0)
    mid = tuple(F(x+y, 2) for x, y in zip(south, s1, strict=True))
    check(tuple(-4*x for x in cross(mid, cross(mid, north))) == (1, 0, 1), "spin")

    # Graph stencil: fixed center -20/6. Boundary effects retained for zero padding.
    def stencil(N, wrap):
        adj = []
        for p in range(N*N):
            i, j = divmod(p, N)
            row = []
            for di in (-1, 0, 1):
                for dj in (-1, 0, 1):
                    x, y = i+di, j+dj
                    if (di or dj) and (wrap or (0 <= x < N and 0 <= y < N)):
                        row.append(((x % N)*N+(y % N), 1 if di*dj else 4))
            adj.append(row)
        return adj

    def field(s, adj):
        return [tuple(F(sum(w*s[j][k] for j, w in row)-20*s[i][k], 6)
                      for k in range(3)) for i, row in enumerate(adj)]

    def rk(s, adj, h, a=1, b=0):
        B = field(s, adj)
        mid = [push(t, v, h*F(1, 2), a, b) for t, v in zip(s, B, strict=True)]
        if None in mid:
            return "predictor"
        out = [push(t, v, h, a, b) for t, v in zip(s, field(mid, adj), strict=True)]
        return "corrector" if None in out else out

    def energy(s, adj):
        return sum(w*(1-dot(s[i], s[j])) for i, row in enumerate(adj) for j, w in row if i < j)

    def permute(s, N, turns, flip):
        out = []
        for p in range(N*N):
            i, j = divmod(p, N)
            for _ in range(turns):
                i, j = N-1-j, i
            out.append(s[N*i+(N-1-j if flip else j)])
        return out

    witness = {}
    for N in (4, 6, 8):
        signs = [(-1)**(p//N+p%N) for p in range(N*N)]
        checker = [(0, 0, sign) for sign in signs]
        perturbed = [lift(F(sign, 100), 0) for sign in signs]
        asym = [lift((p*p+2*p+p//N)%3 - 1, (3*p+p//N)%5 - 2) for p in range(N*N)]
        for wrap in (True, False):
            adj = stencil(N, wrap)
            out = rk(asym, adj, F(1, 4), 1, F(3, 5))
            check(isinstance(out, list) and all(dot(v, v) == 1 for v in out), "spin")
            for turns in range(4):
                for flip in (False, True):
                    lhs = rk(permute(asym, N, turns, flip), adj, F(1, 4), 1, F(3, 5))
                    check(lhs == permute(out, N, turns, flip), "spin")
            if wrap:
                check(field(checker, adj) == [(0, 0, F(-16*sign, 3)) for sign in signs], "spin")
                check(rk(checker, adj, F(3, 4)) == "corrector", "spin")
                check(rk(checker, adj, F(3, 2)) == "predictor", "spin")
                check(rk(checker, adj, F(3, 4), 1, 1) == checker, "spin")
            # Single-color exchange: no two active sites are neighbors.
            for ci in (0, 1):
                for cj in (0, 1):
                    active = {p for p in range(N*N) if (p//N%2, p%N%2) == (ci, cj)}
                    after = list(asym)
                    for p in active:
                        row = adj[p]
                        check(all(j not in active for j, _ in row), "spin")
                        B = tuple(F(sum(w*asym[j][k] for j, w in row), 6) for k in range(3))
                        after[p] = push(asym[p], B, F(1, 2), 1, F(3, 5))
                        check(dot(after[p], B) >= dot(asym[p], B), "spin")
                    check(energy(after, adj) <= energy(asym, adj), "spin")
            e0 = energy(perturbed, adj)
            for h in (F(1, 4), F(187, 500), F(1, 2)):
                out = rk(perturbed, adj, h)
                check(e0 > 0 and isinstance(out, list), "spin")
                ep = energy(out, adj)
                check((ep > e0) == (h == F(1, 2) or (not wrap and h == F(187, 500))), "spin")
                witness[f"{N}_{'periodic' if wrap else 'padded'}_{h}"] = (1000*ep)//e0

    # Propagate 20 J or 20 J* on an endpoint impulse, using only integer pairs.
    def mul(x, y):
        a, b = x
        u, v = y
        return a*u-b*v, a*v+b*u

    def power(x, k):
        ans = (1, 0)
        for _ in range(k):
            ans = mul(ans, x)
        return ans

    def hop(v, sign):
        out = []
        for i, (a, b) in enumerate(v):
            x = y = 0
            for j in (i-1, i+1):
                if 0 <= j < len(v):
                    x += v[j][0]-a
                    y += v[j][1]-b
            dx, dy = mul((3, 4*sign), (x, y))
            out.append((20*a+dx, 20*b+dy))
        return out

    previous = 1
    for n in range(2, 33):
        d = n-1
        A = B = [(1, 0)]+[(0, 0)]*d
        for j in range(2*(n//2)):
            A, B = hop(A, 1), hop(B, (-1)**j)
            if j % 2:
                check(sum(dot(z, z) for z in A) == sum(dot(z, z) for z in B), "carrier")
            if j+1 < d:
                check(A[-1] == B[-1] == (0, 0), "carrier")
        u, v = mul(A[-1], power((3, -4), d))
        check(B[-1][1] == 0 and B[-1][0] > 0, "carrier")
        scale = 5**d
        ratio = F(u, scale*B[-1][0])
        if n % 2:
            check(ratio == 1 and v == 0 and B[-1][0] == scale, "carrier")
        else:
            check((u, v) == (2*(7*n+3)*scale**2, -8*d*scale**2), "carrier")
            check(B[-1][0] == 2*(n+5)*scale, "carrier")
            check(previous < ratio == F(7*n+3, n+5) < 7, "carrier")
            check(F(7, 8)*(7*n+3)-2*d > n+5, "carrier")
            previous = ratio
            if n in (6, 8, 12):
                check((A[-1][0] < 0) == (n != 8) and u > 0, "carrier")

    first_negative = {}
    for a, b, c, first in ((99, -20, 101, 8), (99, 20, 101, 12), (9999, -200, 10001, 56),
                            (-1, 0, 1, 2), (0, 1, 1, 4), (1, 0, 1, None)):
        check(a*a+b*b == c*c, "carrier")
        hits = []
        for n in range(2, 129, 2):
            x, y = power((a, b), n-1)
            r = (7*n+3)*x + 4*(n-1)*y
            check(mul((7*n+3, -4*(n-1)), (x, y))[0] == r, "carrier")
            if r < 0:
                hits.append(n)
        check((hits[0] if hits else None) == first, "carrier")
        first_negative[f"({a},{b})/{c}"] = first
    return {"energy_gain_floor_per_mille": witness, "first_negative_even_to_128": first_negative,
            "d4_actions_per_boundary_and_size": 8, "strip_n_inclusive": [2, 32],
            "checkerboard_singular_h": {"predictor": "3/2", "corrector": "3/4"}}


def main():
    suites = (machines, necklace_tests, groups, hall_groups, packet, delay, packed,
              ternary, rounding, schur_tests, posterior_tests, wy_tests, spin_tests,
              grids, quadrature, boundaries)
    results = {suite.__name__: suite() for suite in suites}
    print(json.dumps({"status": "PASS", "arithmetic": "int, Fraction, ordered pairs",
                      "checks_total": sum(counts.values()), "predicates": dict(counts),
                      "groups": len(counts), "witnesses": results},
                     indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
