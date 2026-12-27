#!/usr/bin/env python3
"""Independent CPU certificates. Run in place. Only the four frozen visual
inputs are read outside this directory. No project code or cached answers.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cmp_to_key
from hashlib import sha256
from itertools import combinations, groupby, product
from math import comb, factorial, gcd, isqrt
from pathlib import Path
import json

SELF = Path(__file__).resolve()
CONTROLS = []


def require(ok, name, *witness):
    if not ok:
        raise ValueError((name, *witness))


def reject(name, false_claim):
    require(not false_claim, 'negative control survived', name)
    CONTROLS.append(name)


def inputs():
    tree = ast.parse(SELF.read_text(encoding="utf-8"))
    require(not any(isinstance(o, (ast.Assert, ast.Div)) or
                    (isinstance(o, ast.Constant) and isinstance(o.value, (float, complex)))
                    for o in ast.walk(tree)), 'source audit')
    root = SELF.parents[1].joinpath('eim1_visual_timing/artifacts')
    frozen = {
        'images/08_source-static-83.png': '4234c9f97e356d8a9e8b343610a04a6cc09f239747a118c68002323d02ca7fab',
        'images/10_source-static-122.png': 'f89a179cd24df15c3bd39984dc03f597e35e1117fa7349851990962dd65a289a',
        'braille_register_168_T2b6d.txt': '7620fd65fe15f2ec772f962914c8483082668666505042082dbc49ac56ac5d58',
        'bronze_dial_full.json': '236e436483215684c2c14a0d39c1bacc33af68f034382781acbdf591730b55c4',
    }
    for name, digest in frozen.items():
        require(sha256(root.joinpath(name).read_bytes()).hexdigest() == digest, 'input drift', name)
    slots = []
    for line in root.joinpath('braille_register_168_T2b6d.txt').read_text(encoding='utf-8').splitlines():
        if len(line) >= 20 and all(0x2800 <= ord(c) < 0x2900 for c in line[:20]):
            for i in (0, 3, 1, 4, 2, 5, 6, 7):
                slots.append(tuple((ord(c) >> i) & 1 for c in line[:20]))
    loads = list(map(sum, slots))
    stats = (len(slots), sum(loads), loads.count(0), max(loads),
             max(len(list(run)) for key, run in groupby(loads) if not key),
             sum(comb(x, 2) for x in loads))
    require(stats == (1032, 1038, 498, 9, 215, 875), 'register', stats)
    reject('no11 observed', max(len(list(run)) for key, run in
           groupby(x[13] for x in slots) if key) <= 1)
    require(all(x[13] for x in slots[448:461]), 'register witness')
    pages = json.loads(root.joinpath('bronze_dial_full.json').read_bytes(), parse_float=str)['pages']
    terminals = {k for k, v in pages.items() if v['title'] == 'Rhythm'}
    census = {}
    generated = set()
    for branch, buffers in zip(('A', 'AB', 'ABCD', 'story.AB', 'story.ABCD'),
                               ('AAAAAAAA', 'AABBAABB', 'AABBCCDD', 'ABABABAB', 'ABCDABCD')):
        beats = []
        for cuts in product(('', 'w'), repeat=7):
            w = 'a' + ''.join(c + 'a' for c in cuts) + 'w'
            idx = 0
            lengths = tuple(map(len, w[:-1].split('w')))
            for count in lengths:
                if len(set(buffers[idx:idx+count])) != count:
                    break
                idx += count
            if idx == 8:
                generated.add(branch + w + 'r')
                beats.append(lengths)
        census[branch] = (len(beats), min(beats, key=len))
    require(len(pages) == 926 and generated == terminals and len(terminals) == 159, 'all terminals')
    require(census['AB'][1] == (1, 2, 2, 2, 1), 'first program')
    for tiles in range(1, 17):
        for banks in (1, 2):
            # Shortest schedule with ordered fetch/write ports, independent state search.
            layer = {(0, 0)}
            t = 0
            while (tiles, tiles) not in layer:
                layer = {(f+i, w+j) for f, w in layer for i, j in ((1, 0), (0, 1), (1, 1))
                         if f+i <= tiles and w+j <= f and f-w+i <= banks}
                t += 1
                require(layer and t <= 2*tiles, 'pipeline progress')
            require(t == (tiles+1 if banks == 2 else 2*tiles), 'interlock', banks, tiles)
    reject('12221 unique branch', sum(v[1] == (1, 2, 2, 2, 1) for v in census.values()) == 1)
    print('T0 register', stats, 'dial', census)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mm(a, b, mod=None):
    out = tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)
    return out if mod is None else tuple(tuple(x % mod for x in row) for row in out)


def power(a, k, mod=None):
    result = eye(len(a))
    while k:
        if k & 1:
            result = mm(result, a, mod)
        k >>= 1
        a = mm(a, a, mod)
    return result


def characteristic(a):
    # Newton identities, descending coefficients including leading 1
    traces, c, p = [], [1], eye(len(a))
    for j in range(1, len(a)+1):
        p = mm(p, a)
        traces.append(sum(p[i][i] for i in range(len(a))))
        v = -sum(u*w for u, w in zip(c, reversed(traces)))
        require(v % j == 0, 'integral polynomial')
        c.append(v//j)
    return c


def poly(c, z):
    y = 0
    for u in c:
        y = y*z + u
    return y


def fibre_matrix(B):
    # Integer companion (B-1)A, scaled derivative D=s*M.
    u, s = B-1, (B-1)**(B-1)
    a = tuple(tuple((1 if j == 0 else 2) if i == B-1 else u*int(j == i+1)
                    for j in range(B)) for i in range(B))
    powers = [power(a, k) for k in range(B)]
    D = tuple(tuple(sum((k+1)*u**(B-k-1)*p[i][j] for k, p in enumerate(powers))
                    for j in range(B)) for i in range(B))
    P = [Q(v*s, s**j) for j, v in enumerate(characteristic(D))]
    require(all(c.denominator == 1 for c in P), 'P integral')
    return D, s, list(map(int, P))


def observe(a):
    q = 0
    dots, mag = [], []
    for x in a:
        d = x + q - 1
        q = max(0, d)
        dots.append(int(d >= 0))
        mag.append(abs(d))
    return tuple(dots), tuple(mag), q


def queue():
    for B in range(2, 7):
        D, scale, P = fibre_matrix(B)
        if B == 2:
            require(D == ((1, 2), (2, 5)) and P == [1, -6, 1], 'Pell')
        if B == 3:
            require(P == [4, -56, 24, -3], 'cubic')
            require(all(poly(P, Q(i, j)) != 0 for i in (-3, -1, 1, 3) for j in (1, 2, 4)),
                    'rational root test')
            reject('unscaled integer derivative', all(x % scale == 0 for row in D for x in row))
        H = [B-1]+[-2]*(B-1)+[-1]
        lo, hi = Q(1), Q(4)
        for _ in range(52):
            mid = (lo+hi)*Q(1, 2)
            if poly(H, mid) > 0:
                hi = mid
            else:
                lo = mid
        left, right = [poly(range(B, 0, -1), x) for x in (lo, hi)]
        k = left.numerator*1000//left.denominator
        require(poly(H, lo) < 0 < poly(H, hi) and Q(k, 1000) < left < right < Q(k+1, 1000)
                and poly(P, left) < 0 < poly(P, right), 'rational PF bracket', B)
        print('queue B', B, 'P', P, '1000*lambda in', (k, k+1))
    for B in (1, 2, 3):
        c = Counter()
        for n in range(1, 9):
            images, joint = set(), set()
            for a in product(range(B+1), repeat=n):
                d, b, q = observe(a)
                signs = [v if bit else -v for bit, v in zip(d, b)]
                inv = tuple(x+1-max(0, p) for x, p in zip(signs, [0]+signs))
                require(inv == a and (d, b) not in joint, 'joint inverse')
                joint.add((d, b))
                if q == 0:
                    images.add(d)
                    if all(d):
                        c[sum(x > 0 for x in a)] += 1
            require(len(images) == 1 << n, 'dot image')
        for k in range(1, 8//B+1):
            # Ordered trees with k internal nodes by outdegree counts (cycle lemma)
            value = 0
            for ns in product(range(k+1), repeat=B):
                if sum(ns) == k:
                    L = sum((i+1)*m for i, m in enumerate(ns))
                    den = factorial(L+1-k)
                    for m in ns:
                        den *= factorial(m)
                    value += factorial(L)//den
            require(value == c[k], 'ordered trees', B, k)
    reject('binary dots lossless', observe((2, 0))[0] != observe((1, 1))[0])
    reject('magnitudes lossless', observe((2, 0))[1] != observe((0, 1))[1])
    for ell in range(8):
        counts = Counter(sum(x != 0 for x in a) for a in product(range(3), repeat=ell+1)
                         if observe(a)[1] == (1,)*ell+(0,))
        require(counts == Counter([1] + list(range(1, ell+1))), 'reset', ell)
    print('drained dot images full n<=8, tree and reset fibres exact')


FIB = ((1, 1), (1, 0))


def fib(i):
    a, b = 0, 1
    for _ in range(i):
        a, b = b, a+b
    return a


def wires():
    require(characteristic(FIB) == [1, -1, -1] and
            characteristic(power(FIB, 2)) == [1, -3, 1], 'golden units')
    for d, k in ((0, 1), (0, 3), (0, 4), (1, 1), (1, 2), (1, 7), (2, 7)):
        a = tuple(tuple(int(j == i+1 or (j == 0 and i >= d)) for j in range(k+1))
                  for i in range(k+1))
        c = characteristic(a)
        require(c == [1]+[0]*d+[-1]*(k+1-d), 'RLL polynomial')
        for n in range(1, 13):
            count = sum(all(d <= len(z) <= k for z in format(w, '0%db' % n)[:-1].split('1'))
                        for w in range(1, 1 << n, 2))
            require(power(a, n)[0][0] == count, 'RLL closed path', d, k, n)
    for n in range(1, 15):
        m = power(FIB, n)
        legal = [x for x in range(1 << n) if not x & (x >> 1)]
        require(len(legal) == fib(n+2) and sum(x % 2 == 0 for x in legal) == fib(n+1)
                and sum(not (x & 1 and x >> (n-1)) for x in legal) == m[0][0]+m[1][1], 'Lucas')
        counts = Counter()
        for x in range(1 << n):
            w, twice = x.bit_count(), (x ^ (x << 1)).bit_count()
            counts[w, twice] += 1
        for (w, t), v in counts.items():
            require(t % 2 == 0 and v == (1 if w == 0 else
                    comb(w-1, t//2-1)*comb(n-w+1, t//2)), 'transition enumerator')
    # 69424/100000 < log2(phi) < 69425/100000 by Lucas integer comparisons.
    for num in (69424, 69425):
        p = power(FIB, 100000)
        require((p[0][0]+p[1][1]-1 >= 1 << num) == (num == 69424), 'golden log bracket')
    # Rational activity examples. Tilt u=2 for the golden graph has PF root 2.
    require(characteristic(((1, 2), (1, 0))) == [1, -1, -2], 'tilted')
    require(3**3 > 2**4 and 3**3 < 2**5, 'quarter pulse example')
    for n in range(4, 15):
        for w in range(n//2+1):
            cyclic = sum(x.bit_count() == w and not x & (x >> 1) and
                         not (x & 1 and x >> (n-1)) for x in range(1 << n))
            require(cyclic*(n-w) == n*comb(n-w, w), 'cyclic no11')
    # x=7/4 is below the run-5 root, and strictly above 2^(4/5).
    require(sum(Q(4, 7)**j for j in range(1, 6)) > 1 and Q(7, 4)**5 > 16, 'run 5')
    for v, z in product((1, 2, 3), repeat=2):
        for n in range(1, 9):
            for ban in (0, 1):
                tilted = ((1, v*z), (z, v*(1-ban)))
                paths = power(tilted, n)
                brute = sum(v**x.bit_count()*z**(x ^ (x << 1)).bit_count()
                            for x in range(1 << n) if not (ban and x & (x >> 1)))
                require(paths[0][0]+z*paths[0][1] == brute, 'weighted transfer', n, v, z)
    print('RLL polynomials, Lucas & transition counts PASS; 69424 < 10^5 log2(phi) < 69425')


def metrics(n, words):
    S = frozenset(words)
    require(S and all(0 <= x < (1 << n) for x in S), 'invalid frame')
    hits = sum((x ^ (1 << i)) in S for i in range(n) for x in S)
    return (len(S), Q(sum(x.bit_count() for x in S), len(S)),
            1-Q(hits, n*len(S)), sum(not x & (x >> 1) for x in S),
            Q(sum((x ^ (x << 1)).bit_count() for x in S), len(S)))


def show(name, n, S):
    k, w, D, keep, toggles = metrics(n, S)
    b = k.bit_length()-1
    require(k == 1 << b, 'binary payload', name)
    print(name, 'n,R,W,D,no11,T,W/b', n, Q(b, n), w, D, keep, toggles, w*Q(1, b))


def unordered(S):
    return all((x & y) not in (x, y) for x, y in combinations(S, 2))


def distance(S):
    return min((x ^ y).bit_count() for x, y in combinations(S, 2))


def block10(rd):
    six = [39, 29, 45, 49, 53, 41, 25, 56, 57, 37, 21, 52, 13, 44, 28, 23,
           27, 35, 19, 50, 11, 42, 26, 58, 51, 38, 22, 54, 14, 46, 30, 43]
    four = [11, 9, 5, 12, 13, 10, 6, 14]
    result = {}
    for x, y in product(range(32), range(8)):
        a = six[x]
        if rd == 1 and (a.bit_count() != 3 or x == 7):
            a ^= 63
        mid = rd+2*a.bit_count()-6
        b = four[y]
        if mid == 1 and (b.bit_count() != 2 or y == 3):
            b ^= 15
        if y == 7 and x in ((17, 18, 20) if mid == -1 else (11, 13, 14)):
            b = 7 if mid == -1 else 8
        z = 16*a+b
        out = mid+2*b.bit_count()-4
        require(abs(out) == abs(mid) == 1 and z not in result, 'running disparity')
        result[z] = out
    return result


def polynomial_check(data, g):
    r = data << (g.bit_length()-1)
    out = r
    while r.bit_length() >= g.bit_length():
        r ^= g << (r.bit_length()-g.bit_length())
    return out ^ r


def standards():
    nrzi = set()
    for x in range(16):
        z = 0
        for i in range(4):
            z = 2*z + ((z ^ (x >> i)) & 1)
        nrzi.add(z)
    require(nrzi == set(range(16)), 'differential bijection')
    show('NRZI', 4, nrzi)
    show('Manchester', 8, {sum((1+((x >> i) & 1)) << (2*i) for i in range(4))
                           for x in range(16)})
    fourfive = {30, 9, 20, 21, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 28, 29}
    show('4B5B', 5, fourfive)
    require(all('0000' not in format(x*32+y, '010b') for x, y in product(fourfive, repeat=2)),
            '4B5B zeros')
    rd = {s: block10(s) for s in (-1, 1)}
    for s in (-1, 1):
        show('8B10B RD'+str(s), 10, rd[s])
        for x, final in rd[s].items():
            require(all('111111' not in pair and '000000' not in pair
                        for pair in (format(x*1024+y, '020b') for y in rd[final])), '8B10B run')
    reject('8B10B one flip perfect', metrics(10, rd[-1])[2] == 1)
    show('1of4 parallel', 4, {1, 2, 4, 8})
    for phase in (0, 1):
        ledr = {2*x+(x ^ phase) for x in (0, 1)}
        show('LEDR phase'+str(phase), 2, ledr)
        require(all((x ^ y).bit_count() == 1 for x, y in
                    product(ledr, set(range(4))-ledr)), 'LEDR transition')
    parity = {x for x in range(256) if x.bit_count() % 2 == 0}
    H = {polynomial_check(x, 11) for x in range(16)}
    E = {2*x+(x.bit_count() & 1) for x in H}
    G = {8*x+4-x.bit_count() for x in range(16)}
    require(all(polynomial_check(x, 11) != polynomial_check(y, 11)
                for x, y in combinations(range(16), 2)), 'CRC injective')
    reject('CRC catches generator', 11 not in H)
    require(all((x & -x).bit_length()+3 <= x.bit_length() for x in H if x), 'CRC span')
    require((distance(H), distance(E), distance(G)) == (3, 4, 2) and unordered(G), 'check codes')
    for name, n, S in (('parity', 8, parity), ('Hamming/CRC3', 7, H),
                       ('SECDED', 8, E), ('Berger', 7, G)):
        require(metrics(n, S)[2] == 1, 'check rejection')
        show(name, n, S)
    reject('one flip implies DI', unordered(E))
    reject('swap detected by weight', 2 not in {1, 2, 4, 8})
    reject('DI guarantees glitch rejection', 1 not in {1, 2, 4, 8})


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def lear():
    sites = list(product(range(4), repeat=3))
    lines = {sum(1 << i for i, s in enumerate(sites) if s[:j]+s[j+1:] == p)
             for j in range(3) for p in product(range(4), repeat=2)}
    boxes = {sum(1 << sites.index(s) for s in product(*pairs))
             for pairs in product(list(combinations(range(4), 2)), repeat=3)}
    require((len(lines), rank(lines), len(boxes), rank(boxes)) == (48, 37, 216, 27),
            'tensor dimensions')
    require(all((l & b).bit_count() % 2 == 0 for l in lines for b in boxes), 'dual')
    for rows, r, d in ((lines, 27, 8), (boxes, 37, 4)):
        cols = [sum(((l >> i) & 1) << j for j, l in enumerate(sorted(rows))) for i in range(64)]
        require(0 not in cols and len(set(cols)) == 64, 'single distinct')
        pairs = Counter(cols[i] ^ cols[j] for i, j in combinations(range(64), 2))
        require(not set(cols).intersection(pairs), 'triple dependency')
        fours = sum(comb(v, 2) for v in pairs.values())//3
        require(fours == (48 if d == 4 else 0), 'weight four')
        if d == 8:
            small = {0, *cols, *pairs}
            small.update(x ^ y ^ z for x, y, z in combinations(cols, 3))
            require(len(small) == 43745, 'through three')
        require(all(l.bit_count() % 2 == 0 for l in rows), 'contains all ones')
        print('Lear', r, 'tagged rate, pulse/bit', Q(r+6, 64), Q(32, r+6), 'A4', fours)
    require(comb(55, 10) == 29248649430 and comb(64, 9) == 27540584512 and
            comb(64, 13) == 13136858812224, 'sparse comparisons')
    for payload in (33, 43):
        require(Q(63, 64) > Q(payload, 64) > Q(1, 2) and
                Q(32, 63) < Q(32, payload) < 1, 'parity, tagged, Manchester ordering')
    reject('dual also corrects two', fours == 0)
    require(comb(56, 9) < 1 << 33 <= comb(55, 10) and
            comb(64, 12) < 1 << 43 and comb(64, 8) < 1 << 33, 'payload thresholds')
    require(64+comb(64, 3) == 41728, 'odd tag size')


def vow():
    checks = (0b0011101, 0b0111010, 0b1110100)
    def syndrome(x):
        return tuple((x & row).bit_count() % 2 for row in checks)
    c = {x for x in range(128) if not any(syndrome(x))}
    lookup = {syndrome(1 << i): i for i in range(7)}
    require(len(lookup) == 7 and len(c) == 16 and distance(c) == 3, 'primary')
    whole = {x ^ (1 << j) for x in c for j in range(7)}
    require(metrics(7, whole)[:3] == (112, Q(7, 2), Q(1, 7)), 'vow local')
    for x, i in product(c, range(7)):
        dest = [lookup.get(syndrome(x ^ (1 << i) ^ (1 << j)), 7) for j in range(7)]
        require(set(dest) == set(range(8))-{i}, 'clique graph')
    N = 28**6
    value = 0
    for ch in 'YOURS.':
        value = value*28+'ABCDEFGHIJKLMNOPQRSTUVWXYZ .'.index(ch)
    digits = [value//7**k % 7 for k in range(11)]
    require(''.join(str(v+1) for v in reversed(digits)) == '24424675367', 'posted digits')
    rejected = sum(value+(d-i)*7**k >= N or d == i for k, i in enumerate(digits) for d in range(7))
    # Count accepted ordered pairs differing at a single place by intervals of source values
    silent = 0
    for k in range(11):
        f = 7**k
        full, rem = divmod(N, 7*f)
        silent += full*f*42 + sum(max(0, min(f, rem-max(i, j)*f))
                                  for i in range(7) for j in range(7) if i != j)
    lex = 1-Q(silent, 77*N)
    def optimum(q, m, z):
        a, r = divmod(z, q**(m-1))
        return 1-Q((q**(m-1)-r)*a*(a-1)+r*a*(a+1), q*z)
    for q, l in ((2, 3), (3, 2)):
        alphabet = list(product(range(q), repeat=l))
        for z in range(1, q**l+1):
            e = min(sum(sum(x != y for x, y in zip(u, v)) == 1 for u, v in combinations(S, 2))
                    for S in combinations(alphabet, z))
            require(1-Q(2*e, q*z*l) == optimum(q, l, z), 'Vow optimum')
    best = optimum(7, 11, N)
    require((rejected, lex, best) == (18, Q(2185, 9856), Q(12641, 14336)), 'Vow checks')
    reject('decoder invariance', best == lex)
    require((N << 44).bit_length()-1 == 72 and comb(77, 38) >= N << 44, 'Vow antichain rival')
    # Fixed 72-bit subpayload, 44 primary bits plus 28 tag bits.
    require(1 << 28 <= 7**10 and optimum(7, 11, 1 << 28) == 1, 'binary remap')
    require(comb(77, 32) < 1 << 72 <= comb(77, 33), 'fixed 72 comparison')
    print('Vow N, K, lex, remap, actual', N, N << 44, lex, best, Q(rejected, 77),
          'C(77,38)', comb(77, 38))

def all_costs(n, gap):
    # Enumerate the smaller parity class. For a fixed subset on this side
    # vertices on the other side have additive costs (weight, edge count).
    V = [x for x in range(1 << n) if not (gap and x & (x >> 1))]
    A, B = sorted(([x for x in V if x.bit_count() % 2 == j] for j in (0, 1)), key=len)
    neighbours = [sum(1 << i for i, x in enumerate(A) if (x ^ y).bit_count() == 1) for y in B]
    best = {}
    for mask in range(1 << len(A)):
        W = sum(x.bit_count() for i, x in enumerate(A) if (mask >> i) & 1)
        dp = {(mask.bit_count(), W): 0}
        for y, adj in zip(B, neighbours):
            degree = (adj & mask).bit_count()
            for (m, w), e in list(dp.items()):
                key = m+1, w+y.bit_count()
                dp[key] = min(dp.get(key, 1 << 30), e+degree)
        for key, e in dp.items():
            best[key] = min(best.get(key, 1 << 30), e)
    return best


def gray_oracle(n, gap):
    # Independent full enumeration, toggling one candidate at a time.
    V = [i for i in range(2**n) if not gap or '11' not in bin(i)]
    bits = [bin(x).count('1') for x in V]
    adj = [sum(1 << j for j, y in enumerate(V) if bin(x ^ y).count('1') == 1) for x in V]
    comp = [sum(1 << j for j, y in enumerate(V) if x != y and (x | y) in (x, y)) for x in V]
    table, di = {}, {}
    m = w = e = bad = sel = 0
    for i in range(1 << len(V)):
        if i:
            bit = i & -i
            j = bit.bit_length()-1
            sign = -1 if sel & bit else 1
            m += sign
            w += sign*bits[j]
            e += sign*(sel & adj[j]).bit_count()
            bad += sign*(sel & comp[j]).bit_count()
            sel ^= bit
        if bad == 0 and w < di.get(m, 1 << 30):
            di[m] = w
        if e < table.get((m, w), 1 << 30):
            table[m, w] = e
    return table, di


def minimal_pairs(n, gap, m):
    for r in range(4, n+1):
        if n-r+comb(r, 2)-gap*max(0, 2*r-n-1) >= m:
            rest = (list(range(0, n, 2)) + list(reversed(range(1, n, 2))))[:r]
            single = [1 << i for i in range(n) if i not in rest]
            pairs = [(1 << i)+(1 << j) for i, j in combinations(sorted(rest), 2) if j-i > gap]
            return r, single+pairs[:m-len(single)]
    raise ValueError('outside pair range')


def pareto():
    for n, gap in ((4, 0), (6, 1)):
        best = all_costs(n, gap)
        independent, di = gray_oracle(n, gap)
        require(best == independent, 'all sizes and weights', n)
        print('DI n,gap,min total by M=2,...', n, gap, [di[m] for m in range(2, max(di)+1)])
        rows = []
        for b in range(1, n+1):
            m = 1 << b
            bound = 1 << 40
            for (size, w), edges in sorted(best.items()):
                if size == m and edges < bound:
                    rows.append((b, w, edges, Q(w, m*b), 1-Q(2*edges, n*m)))
                    bound = edges
        for b, w, e, cost, det in rows:
            dominated = any(a > b and x <= cost and y >= det for a, _, _, x, y in rows)
            print('front', n, b, w, e, cost, det, 'cross-dominated' if dominated else '*')
        for m in range(n+1, comb(n-gap, 2)+1):
            r, words = minimal_pairs(n, gap, m)
            require(di[m] == 2*m-n+r, 'sharp DI cost')
            lower = min(2*m-n+r, 2*m-2, 3*m-2*n)
            require(min(w for (s, w), e in best.items() if s == m and e == 0) == lower, 'flip min')
    for n in range(4, 15):
        for gap in (0, 1):
            maxima = defaultdict(int)
            for mask in range(1 << n):
                r = mask.bit_count()
                maxima[r] = max(maxima[r], comb(r, 2)-gap*(mask & (mask >> 1)).bit_count())
            for r in range(n+1):
                require(maxima[r] == comb(r, 2)-gap*max(0, 2*r-n-1), 'induced edges', r)
            for m in range(n+1, comb(n-gap, 2)+1):
                r, words = minimal_pairs(n, gap, m)
                W = sum(v.bit_count() for v in words)
                require(len(words) == len(set(words)) == m and unordered(words) and W == 2*m-n+r,
                        'DI encoder', n, gap, m)
                for i, word in enumerate(words):
                    require(words.index(word) == i and (not gap or not (word & (word >> 1))),
                            'rank inverse')
                    require(all((word ^ (1 << k)) not in words for k in range(n)), 'flip')
                # Independent relaxation over all possible singleton counts.
                def lower(j):
                    return 2*m-n+j+max(0, m-(n-j)-maxima[j])
                require(min(lower(j) for j in range(4, n+1)) == W, 'DI lower')
                require(min(2*m-2, min(lower(j) for j in range(n+1))) == min(W, 2*m-2, 3*m-2*n),
                        'flip lower')
    for n in (7, 8, 9, 10):
        for g in (0, 1):
            if comb(n-g, 2) >= 16:
                r, S = minimal_pairs(n, g, 16)
                show('mixed gap'+str(g), n, S)
                if (n, g) == (9, 1):
                    require(r == 6 and sum(x.bit_count() for x in S) == 29, 'nine lanes')
                    reject('constant weight minimum mean', sum(x.bit_count() for x in S) >= 32)
                    print('9-lane code hex', ' '.join(format(x, '03x') for x in S))
    require(comb(77, 34) < 28**6 << 44 <= comb(77, 35), 'Vow weight')
    require(comb(64, 13) >= 1 << 43 and comb(64, 9) >= 1 << 33, 'Lear weights')
    remaining, total = 1 << 43, 0
    for w in range(0, 19, 2):
        take = min(remaining, comb(65-w, w))
        total += w*take
        remaining -= take
    require(remaining == 0 and total == 144610871562788, 'RLL parity shaping')
    reject('Vow no11 feasible', fib(79) >= 28**6 << 44)
    # Pairing by first-bit toggle or recursion after the forced prefix 010.
    for n in range(1, 18):
        V = {x for x in range(1 << n) if not x & (x >> 1)}
        unmatched = 0
        for x in V:
            i = 0
            while i < n and x & (2 << i):
                i += 3
            if i >= n:
                unmatched += 1
            else:
                require(x ^ (1 << i) in V, 'Fibonacci pairing')
        require(unmatched == len(V) % 2, 'near perfect')
    print('Fibonacci pairing n<=17 PASS')


def cross_rate():
    # DI five-bit lower bound at n=9 under no11, even allowing large weights.
    for s in range(10):
        r = 9-s
        pmax = comb(r, 2)-max(0, 2*r-10)
        for p in range(pmax+1):
            higher = 32-s-p
            if s+2*p+3*higher <= 72:
                missing = pmax-p
                require(missing < 6 and higher > comb(missing, 3), 'nine lane exclusion')
    require((fib(11)+1)//2 < 64 and Q(73, 160) > Q(29, 64), 'DI Pareto')
    for n, gap, wa, ws in ((7, 0, 31, 30), (8, 0, 30, 30), (8, 1, 31, 30),
                            (9, 0, 29, 29), (9, 1, 29, 29), (10, 0, 28, 28), (10, 1, 28, 28)):
        _, code = minimal_pairs(n, gap, 16)
        require(sum(x.bit_count() for x in code) == wa and min(wa, 30, 48-2*n) == ws,
                'four-bit costs')
    for delta in (1, 7, 8, 9, 20):
        costs = {n: Q(n, 4) + Q(sum(x.bit_count() for x in minimal_pairs(n, 1, 16)[1])*delta, 64)
                 for n in (8, 9)}
        require(costs[8]-costs[9] == Q(delta-8, 32), 'energy break-even')
    require(1-Q(29, 32) == Q(3, 32), 'dynamic saving')
    wrong = 0b010111
    reject('low odd sites always optimal', (wrong & (wrong >> 1)).bit_count() == 1)
    # Proper prefixes of an arriving rail set and RTZ completion.
    _, S = minimal_pairs(9, 1, 16)
    for x in S:
        for y in range(512):
            if x & y == y and x != y:
                require(y not in S, 'early match')
            if x != y and x & y in (x, y):
                require(y not in S, 'unidirectional substitution')
    old, new = 0x005, 0x050
    crossed = (old & ~4) | 16
    require(old in S and new in S and crossed not in (old, new), 'crossover setup')
    reject('unchecked RTZ crossover', crossed not in S)
    # Remove DI. The even subcode below dominates the 4-bit point for flip detection only.
    even = [x for x in range(512) if not x & (x >> 1) and x.bit_count() % 2 == 0]
    code = sorted(even, key=int.bit_count)[:32]
    require(metrics(9, code) == (32, Q(68, 32), 1, 32, Q(136, 32)) and
            Q(68, 160) < Q(29, 64) and not unordered(code), 'sampled counterdesign')
    print('DI n=9 higher payload lower bound 73/160 > 29/64')


def periods():
    M = fibre_matrix(2)[0]
    for i in range(1, 121):
        g = gcd(fib(i), fib(i-1)-1)
        p = power(FIB, i)
        require(g == gcd(p[0][0]-1, p[1][0], p[1][1]-1), 'content')
        h = i//2
        expected = ((2 if i % 3 == 0 else 1) if i & 1 else
                    (fib(h-1)+fib(h+1) if h & 1 else fib(h)))
        require(g == expected, 'grid factor')
        for m in range(1, 9):
            require((g % (1 << m) == 0) == (i % (3 << (m-1)) == 0), 'dyadic grid', i, m)
    require(gcd(fib(24), fib(23)-1) == 144, 'g24')
    for width in range(1, 17):
        N = 1 << width
        for matrix in (power(FIB, 3), M):
            require(power(matrix, N, 2*N) == eye(2) and
                    power(matrix, N//2, 2*N) != eye(2), 'exact order', width)
    reject('conjugate mod 4', sum(M[i][i] for i in range(2)) % 4 ==
           sum(power(FIB, 3)[i][i] for i in range(2)) % 4)
    reject('carryless binary time', 1 ^ 1 == 2 % 4)
    print('content g24=144, Q^3 and M2 order 2^h mod 2^(h+1), h<=16')


def table(size):
    # Classical coordinates 1..size. Stop each orbit on its FIRST terminal,
    # then tile the row. Only later rows have been assigned.
    rows = {size: tuple(range(1, size+1))}
    for a in reversed(range(1, size)):
        orbit = [a+1]
        while orbit[-1] != size:
            nxt = rows[orbit[-1]][a]
            require(nxt > orbit[-1], 'ascending orbit')
            orbit.append(nxt)
        require(size % len(orbit) == 0, 'row period')
        rows[a] = tuple(orbit)*(size//len(orbit))
    return [[v % size for v in rows[a or size][-1:]+rows[a or size][:-1]] for a in range(size)]


def laver():
    prev = None
    period = []
    for m in range(1, 8):
        N = 1 << m
        mask = N-1
        a = table(N)
        image = {tuple(t): j for j, t in enumerate(a)}
        require(len(image) == N, 'distinct translation')
        comp = []
        for i, row in enumerate(a):
            require(row[1] == (i+1) % N, 'successor')
            cr = []
            for j in range(N):
                t = tuple(row[x] for x in a[j])
                require(all(t[k] == a[row[j]][row[k]] for k in range(N)), 'LD', i, j)
                require(t in image, 'composition closure')
                cr.append(image[t])
                if prev:
                    for big, small in ((row[j], prev[0]), (cr[-1], prev[1])):
                        require(big % (N//2) == small[i % (N//2)][j % (N//2)], 'projection')
            comp.append(cr)
        prev = (a, comp)
        require(all(comp[mask][x] == comp[x][mask] == mask for x in range(N)), 'zero')
        require(all(comp[-(1 << j) % N][x] == ((x % (1 << j))-(1 << j)) % N
                    for j in range(m+1) for x in range(N)), 'prefix probes')
        period.append(len(set(a[1])))
        maximal = set()
        for u in range(N):
            outs = [mask ^ comp[mask ^ u][mask ^ v] for v in range(N)]
            subs = [w for w in range(N) if w | u == u]
            require(set(outs) <= set(subs), 'row containment')
            if set(outs) == set(subs):
                maximal.add(u)
                require(outs == subs*(N//len(subs)), 'deposit')
        no11 = {i for i in range(N) if not i & (i >> 1)}
        require(maximal & no11 == {i for i in no11 if i.bit_count() <= 2}, 'sparse maximal')
        possible = {(i.bit_count(), j.bit_count()) for i, j in product(maximal, repeat=2)
                    if i & j == 0 and i | j == mask}
        require(possible == {(i, m-i) for i in range(m+1)}, 'partition')
        require(any((u ^ mask) in maximal & no11 for u in maximal & no11) == (m <= 4),
                'two gap tracks')
        if m == 4:
            reject('contiguous split always maximal', 14 in maximal)
        if m == 5:
            reject('10101 maximal', 21 in maximal)
        # Any associative target must collapse every (x*y)*z with x*(y*z).
        # Check that these pairs alone connect every point here.
        edges = {j: set() for j in range(N)}
        for i, j in product(range(N), repeat=2):
            x, y = a[a[i][j]][1], a[i][a[j][1]]
            edges[x].add(y)
            edges[y].add(x)
        seen, todo = {0}, [0]
        while todo:
            for j in edges[todo.pop()]-seen:
                seen.add(j)
                todo.append(j)
        require(len(seen) == N, 'associative quotient')
        clock = [0]
        for _ in range(N-1):
            clock.append(a[clock[-1]][1])
        require(clock == list(range(N)) and len({power(FIB, 3*t, 2*N) for t in clock}) == N,
                'successor factor')
    require(period[:5] == [1, 2, 4, 4, 8], 'Laver periods')
    reject('A4 doubling', period[3] == 8)
    print('A1..7 LD, masks, quotient, deposit PASS. Row one', period)


# Z[t], t^2=1-t, ordered by signs in the positive real embedding
def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c-b*d


def sign(z):
    a, b = z
    c = 2*a-b
    if c*b >= 0:
        return int(c+b > 0)-int(c+b < 0)
    return (1 if c > 0 else -1)*(1 if c*c > 5*b*b else -1)


def angle(j):
    # floor(j*(3-sqrt(5))/2), irrational for positive j
    h = (3*j-isqrt(5*j*j)-int(j > 0))//2
    pair = j-h, -j
    require(sign(pair) >= 0 and sign(sub(pair, (1, 0))) < 0, 'floor')
    return pair


def wheel():
    t = [(1, 0)]
    for _ in range(18):
        t.append(times(t[-1], (0, 1)))
    for m in range(3, 14):
        h = fib(m)
        for s in range(fib(m-1)):
            n = h+s
            points = sorted(map(angle, range(n)), key=cmp_to_key(lambda x, y: sign(sub(x, y))))
            gaps = [sub(x, y) for x, y in zip(points[1:]+[(1, 0)], points)]
            expect = Counter({t[m-2]: fib(m-1)-s, t[m-1]: fib(m-2)+s, t[m]: s})
            require(Counter(gaps) == expect, 'three gaps', m, n)
            require(tuple(map(sum, zip(*gaps))) == (1, 0), 'mass')
            if n in (13, 14):
                print('wheel n', n, 'gap (a,b) means a+b*t', sorted(Counter(gaps).items()))
            if n == 13:
                reject('uniform mesh', all(times((n, 0), x) == (1, 0) for x in gaps))
                # 1/h = (1+t)^k for h=t^k
                inv = [(1, 0)]
                for _ in range(m):
                    inv.append(times(inv[-1], (1, 1)))
                energy = tuple(map(sum, zip(*(inv[t.index(x)] for x in gaps))))
                require(sign(sub(energy, (n*n, 0))) > 0, 'strict energy defect')
                print('13^2 times equal-step energy', energy)
        require(fib(2*m) == fib(m)*(fib(m+1)+fib(m-1)), 'doubling')
    # Verify the local energy factorization after clearing a*b*(a+b).
    for a, b, d, x in product(range(1, 5), range(1, 5), range(-3, 4), range(-3, 4)):
        require((b*x*x+a*(d-x)**2)*(a+b)-a*b*d*d == ((a+b)*x-a*d)**2, 'series residual')
    for i in range(3, 41):
        for j in range(i+1, 81):
            require(gcd(fib(i), fib(j)) == fib(gcd(i, j)), 'strong divisibility')
            if fib(j) % fib(i) == 0:
                require(j >= 2*i and fib(j) >= fib(i)*(fib(i-1)+fib(i+1)), 'MLC obstruction')
    reject('consecutive gap counts are nested', 8 % 5 == 0)
    for i in range(1, 12):
        n = 3 << (i-1)
        require(n <= 3**i and n >= 2**i and n % (n//2 if i > 1 else 1) == 0, 'period bounds')
    # Discrete equilibrium moments in the frozen D1Q3 convention.
    for p, q in product(range(-3, 4), range(1, 6)):
        u = Q(p, q)
        weights = (1-3*u+3*u*u, 4-6*u*u, 1+3*u+3*u*u)
        require(sum(weights) == 6 and weights[2]-weights[0] == 6*u and
                weights[0]+weights[2] == 2+6*u*u, 'D1Q3 moments')
    print('all golden meshes 2..376, strong divisibility, equilibrium PASS')


def main():
    inputs()
    queue()
    wires()
    standards()
    lear()
    vow()
    pareto()
    cross_rate()
    periods()
    laver()
    wheel()
    print('negative controls:', len(CONTROLS), ', '.join(CONTROLS))
    print('PASS')


if __name__ == '__main__':
    main()
