"""Door 19. Standalone exact verification and simulation. No input files."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations, groupby, product
from math import comb, gcd, isqrt


def check(test, message):
    if not test:
        raise ValueError(message)


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("accepted invalid input")


def bits(i, n):
    check(0 <= i < (1 << n), "word size")
    return format(i, "0%db" % n)


def edges(w, last="0"):
    return sum(x != y for x, y in zip(last + w, w))


def run(w):
    return max((len(list(g)) for _, g in groupby(w)), default=0)


def dec(x, n=9):
    z = F(x) * 10**n
    v = z.numerator // z.denominator
    return "%s%d.%0*d" % ("-" if v < 0 else "", abs(v)//10**n, n, abs(v)%10**n)


def enclose(label, lo, hi, places=24):
    check(lo <= hi and dec(lo, places) == dec(hi, places), label)
    print(label, "floor%d" % places, dec(lo, places))


# Rational brackets on log2 via 100 positive terms of 2 atanh(t).
S = 10**65


def ln_unit(x):
    check(1 <= x <= 2, "log domain")
    t = (x - 1)/(x + 1)
    a, b = t.numerator, t.denominator
    p, q, total = a, b, 0
    for i in range(100):
        total += (2*S*p)//((2*i+1)*q)
        p, q = p*a*a, q*b*b
    check(3*p*S < q, "tail")
    return F(total, S), F(total+101, S)


LN2 = ln_unit(F(2))


def log2bound(x):
    x = F(x)
    check(x >= 1, "log")
    n = x.numerator.bit_length()-x.denominator.bit_length()
    n -= x < 2**n
    a, b = ln_unit(x / 2**n)
    return n + a/LN2[1], n + b/LN2[0]


def root(below, left=1, right=2):
    a, b = left*S, right*S
    check(below(a) and not below(b), "root bracket")
    while b-a > 1:
        m = (a+b)//2
        if below(m):
            a = m
        else:
            b = m
    return F(a, S), F(b, S)


def bronze_below(x):
    # I - renewal matrix times x^5. Positive definite iff rho < 1.
    def entry(i, j):
        k = 6-i-j
        return (i == j)*x**5 - (S**k*x**(5-k) if 1 <= k <= 5 else 0)
    a = [[entry(i, j) for j in range(6)] for i in range(6)]
    prev = 1
    for k in range(6):
        t = a[k][k]
        if t <= 0:
            return True
        for i in range(k+1, 6):
            for j in range(k+1, 6):
                v = t*a[i][j]-a[i][k]*a[k][j]
                check(v % prev == 0, "Bareiss")
                a[i][j] = v//prev
        prev = t
    return False


def capacities():
    r2, r5 = isqrt(2*S*S), isqrt(5*S*S)
    for n, r in ((2, r2), (5, r5)):
        check(r*r < n*S*S < (r+1)**2, "sqrt")
    phi = (F(S+r5, 2*S), F(S+r5+1, 2*S))
    cases = [
        ("side.R2", F(3*S+2*r2, S), F(3*S+2*r2+2, S), None),
        ("side.mag=joint.Q1cell", phi[0]**2, phi[1]**2, None),
        ("joint.unbounded.B2", F(3), F(3), None),
        ("no11", *phi, F(3, 8)),
        ("bronze", *root(bronze_below), F(4, 5)),
    ]
    for d, rate in ((1, F(2, 3)), (2, F(1, 2))):
        def below(x):
            return sum(S**j*x**(8-j) for j in range(d+1, 9)) > x**8
        cases.append(("RLL%d7" % d, *root(below), rate))
    for name, a, b, rate in cases:
        lo, hi = log2bound(a)[0], log2bound(b)[1]
        enclose(name+".lambda", a, b)
        enclose(name+".log2", lo, hi)
        if rate:
            check(lo > rate, "capacity")
            enclose(name+".gap", lo-rate, hi-rate)
            enclose(name+".slot_overhead", lo/rate-1, hi/rate-1)
        if name == "no11":
            u, v = F(S, 5*S+r5+1)*2, F(S, 5*S+r5)*2
            enclose("PF.mark/slot", u, v)
            enclose("PF.mark/bit", u/hi, v/lo)
            enclose("PF.edge/bit", 2*u/hi, 2*v/lo)
            # Joint-log literal dot probability 1 - Pr(00 from state 0).
            x, y = 1-(1-u)/a**2, 1-(1-v)/b**2
            enclose("PF.dot/beat", x, y)
            enclose("PF.dot/bit", x/(2*hi), y/(2*lo))
            enclose("PF.dot_NRZ_edges/bit", (1-y)*(1-1/a**2)/hi,
                    (1-x)*(1-1/b**2)/lo)
            enclose("PF.mag_NRZ_edges/bit", u/(b*b*hi), v/(a*a*lo))
            enclose("PF.two_rail_edges/bit", u/hi, v/lo)


# Full Q5 log. No finite cap unless explicitly passed.
def observe(arr, cap=None):
    q, log = 0, []
    for a in arr:
        check(a in (0, 1, 2), "arrival")
        d = q+a-1
        q = max(0, d)
        check(cap is None or q <= cap, "overflow")
        log.append((int(d >= 0), abs(d)))
    check(q == 0, "not drained")
    return tuple(log)


def invert(log, cap=None):
    q, arr = 0, []
    for dot, mag in log:
        check(dot in (0, 1) and mag >= 0 and (dot or mag == 1), "bad sign")
        d = mag if dot else -1
        arr.append(1+d-q)
        q = max(0, d)
    check(observe(arr, cap) == tuple(log), "inconsistent log")
    return tuple(arr)


# (q, arrival) -> two physical slots, q' is the final slot.
PAIR = {(0, 0):"00", (0, 1):"10", (0, 2):"01", (1, 0):"00", (1, 1):"01"}
INV = {(q, w):a for (q, a), w in PAIR.items()}


def serialize(arr):
    q, out = 0, []
    for a in arr:
        check((q, a) in PAIR, "cell overflow")
        w = PAIR[q, a]
        out.append(w)
        q = int(w[1])
    check(not q, "tail")
    return "".join(out)


def parse(w):
    check(len(w) % 2 == 0, "odd")
    q, arr = 0, []
    for i in range(0, len(w), 2):
        u = w[i:i+2]
        check((q, u) in INV, "bad pair")
        arr.append(INV[q, u])
        q = int(u[1])
    check(not q, "positive terminal")
    return tuple(arr)


def queue_checks():
    # Variable length drained busy runs with fixed k, via K and tree recurrence.
    c, row = [1], {0:1}
    for k in range(1, 65):
        nxt = Counter()
        for i, m in row.items():
            for a in (1, 2):
                for j in range(i+a):
                    nxt[j] += m
        row = nxt
        c.append(c[-1]+sum(c[i]*c[k-1-i] for i in range(k)))
        check(row[0] == c[-1] <= 2*k*6**k, "K")
    print("K00.k64", c[-1])
    f, g, total = 1, 1, 0
    for n in range(1, 11):
        f, g = f+g, f+2*g
        seen = set()
        for arr in product(range(3), repeat=n):
            q, peak = 0, 0
            for a in arr:
                q = max(q+a-1, 0)
                peak = max(q, peak)
            if q:
                continue
            total += 1
            log = observe(arr)
            check(invert(log) == arr, "Q5 inverse")
            if peak <= 1:
                w = serialize(arr)
                check("11" not in w and w[-1] == "0" and parse(w) == arr, "pair")
                seen.add(w)
        check(len(seen) == f, "F(2n+1)")
    print("drained_B2_through10", total, "one_cell_n10", f)
    check(observe((0, 1)) != observe((2, 0)) and
          [m for _, m in observe((0, 1))] == [m for _, m in observe((2, 0))], "mag collision")
    x, y = observe((2, 1, 2, 0, 0)), observe((2, 2, 0, 1, 0))
    check(x != y and [(d, bool(m)) for d, m in x] ==
          [(d, bool(m)) for d, m in y], "timestamp collision")
    must_reject(serialize, (2, 2, 0, 0))
    must_reject(invert, ((0, 0),))
    must_reject(parse, "0110")


def marks(seq):
    return sum(1 << (31-i) for i in seq)


# Increasing weight then increasing position tuple. Finite rank and inverse ROM.
ALL = [marks(p) for k in range(1, 4) for p in combinations(range(31), k)
       if all(b-a > 1 for a, b in zip(p, p[1:]))]
ROM = ALL[:4096]
INDEX = {w:i for i, w in enumerate(ROM)}


def encode12(i):
    check(0 <= i < 4096, "12-bit input")
    return bits(ROM[i], 32)


def decode12(w):
    check(len(w) == 32 and set(w) <= set("01") and int(w, 2) in INDEX, "unused")
    return INDEX[int(w, 2)]


def toggle(w, previous):
    out = []
    for c in w:
        previous = str(int(previous)^int(c))
        out.append(previous)
    return "".join(out)


def untoggle(levels, previous):
    return "".join(str(int(x != y)) for x, y in zip(previous+levels, levels))


# Source, not channel coding: rank *all* 16-beat drained one-cell records.
@cache
def suffix(n, last):
    if not n:
        return int(last == 0)
    return suffix(n-1, 0)+(1-last)*suffix(n-1, 1)


def pack_log(log):
    check(len(log) == 16, "record length")
    w = serialize(invert(log, 1))
    rank = sum(suffix(31-j, 0) for j, x in enumerate(w) if x == "1")
    return bits(rank, 22)


def unpack_log(label):
    check(len(label) == 22 and set(label) <= set("01"), "index syntax")
    x, w = int(label, 2), ""
    check(x < suffix(32, 0), "reserved index")
    for n in range(31, -1, -1):
        count = suffix(n, 0)
        if x >= count:
            x -= count
            w += "1"
        else:
            w += "0"
    check(x == 0, "remainder")
    return observe(parse(w), 1)


def qbook():
    check(len(ALL) == sum(comb(32-k, k) for k in range(1, 4)) == 4120, "book size")
    check(2**21 < suffix(32, 0) == 3524578 < 2**22, "source width")
    must_reject(unpack_log, bits(3524578, 22))
    print("source paths", suffix(32, 0), "fixed_width", 22)
    hist, silence = Counter(), [0, 0]
    for i in range(4096):
        w = encode12(i)
        a = parse(w)
        check(unpack_log(pack_log(observe(a, 1))) == observe(a, 1), "log rank")
        check(invert(observe(a, 1), 1) == a and serialize(a) == w and
              decode12(w) == i and edges(w) == 2*w.count("1"), "Q roundtrip")
        hist[w.count("1")] += 1
        silence = [max(silence[0], w.index("1")), max(silence[1], w[::-1].index("1"))]
    for x in ALL[4096:]+[0, 1, 3, 2**32-1]:
        must_reject(decode12, bits(x, 32))
    weight = sum(k*v for k, v in hist.items())
    check(weight == 11791 and sum(silence) == 61, "pulse count")
    print("Q12 histogram", sorted(hist.items()), "max_silence", sum(silence))
    relaxed = (32+2*comb(32, 2)+3*(4096-32-comb(32, 2)))
    check(relaxed == 11728 < weight and comb(32, 3) >= 4096, "weight control")
    print("unguarded.nonempty12 sum_marks", relaxed, "fixed3 choices", comb(32, 3))
    return F(weight, 4096*12)


# A beat of the round-robin dial becomes a run of 1..5 slots.
# Reflect after each run, so the next run is always in the positive direction.
@cache
def ways(n, d, k):
    if k == 0:
        return int(n == d == 0)
    if not k <= n <= 5*k or abs(d) > n:
        return 0
    return sum(ways(n-j, -d-j, k-1) for j in range(1, min(5, 3-d, n)+1))


BINS = [(k, ways(60, 0, k)) for k in range(2, 61, 2) if ways(60, 0, k)]


def encode48(i):
    check(0 <= i < 2**48, "48-bit input")
    for k, count in BINS:
        if i < count:
            break
        i -= count
    w, d, n = "", 0, 60
    while k:
        for j in range(1, min(5, 3-d, n)+1):
            count = ways(n-j, -d-j, k-1)
            if i < count:
                break
            i -= count
        else:
            raise RuntimeError("bad rank")
        w += str(k % 2)*j
        n, d, k = n-j, -d-j, k-1
    check(n == d == i == 0, "unrank")
    return w


def decode48(w):
    check(len(w) == 60 and w[0]+w[-1] == "01" and set(w) == set("01"), "frame")
    runs = [len(list(g)) for _, g in groupby(w)]
    n, d, k = 60, 0, len(runs)
    rank = sum(v for r, v in BINS if r < k)
    for t in runs:
        check(t <= min(5, 3-d), "illegal run")
        rank += sum(ways(n-j, -d-j, k-1) for j in range(1, t))
        n, d, k = n-t, -d-t, k-1
    check(d == 0 and rank < 2**48, "unbalanced or reserved")
    return rank


def bronze():
    # Independent forward bit DP with absolute, unreflected digital sum.
    a = Counter({(0, 1, 0, 0):1})
    for _ in range(60):
        c = Counter()
        for (d, last, t, k), v in a.items():
            for b in ((-1, 1) if t else (-1,)):
                r = t+1 if b == last else 1
                if r <= 5 and abs(d+b) <= 3:
                    c[d+b, b, r, k+int(b != last)] += v
        a = c
    check(BINS == [(k, sum(a[0, 1, j, k] for j in range(1, 6)))
                   for k in range(1, 61) if any(a[0, 1, j, k] for j in range(1, 6))], "DP")
    count, switches, used = 0, 0, []
    for k, size in BINS:
        n = min(2**48-count, size)
        if n:
            used.append((k, n))
            for i in (count, count+n-1):
                w = encode48(i)
                check(decode48(w) == i and edges(w, "1") == k, "bin boundary")
            switches += k*n
            count += n
    check(count == 2**48 and used[-1][0] == 32, "budget")
    must_reject(decode48, "01"*30)
    must_reject(decode48, "0"*30+"1"*30)
    print("B48 full", BINS, "total", sum(v for _, v in BINS))
    print("B48 used", used, "sum_edges", switches)
    return F(switches, 48*count)


# Data octets only. RD is +/-1. Serial order abcdei fghj.
SIX = ("100111 011101 101101 110001 110101 101001 011001 111000 "
       "111001 100101 010101 110100 001101 101100 011100 010111 "
       "011011 100011 010011 110010 001011 101010 011010 111010 "
       "110011 100110 010110 110110 001110 101110 011110 101011").split()
FOUR = "1011 1001 0101 1100 1101 1010 0110 1110".split()


def part(w, rd):
    d = 2*w.count("1")-len(w)
    if rd > 0 and (d or w in ("111000", "1100")):
        w, d = w.translate(str.maketrans("01", "10")), -d
    return w, rd+d


def data10(i, rd):
    x, y = i % 32, i//32
    u, rd = part(SIX[x], rd)
    alt = x in ((17, 18, 20) if rd < 0 else (11, 13, 14))
    v, rd = part("0111" if alt and y == 7 else FOUR[y], rd)
    return u+v, rd


D10 = {(i, r):data10(i, r) for i in range(256) for r in (-1, 1)}


def ten_stats():
    total, worst, peak = 0, 0, 0
    for r in (-1, 1):
        check(len({D10[i, r][0] for i in range(256)}) == 256, "8b injectivity")
        for i in range(256):
            w, s = D10[i, r]
            d = r
            for c in w:
                d += 1 if c == "1" else -1
                peak = max(peak, abs(d))
            check(d == s and abs(s) == 1, "RD")
            for j in range(256):
                v = D10[j, s][0]
                total += edges(v, w[-1])
                worst = max(worst, run(w+v))
    check(worst <= 5 and peak <= 3 and sum(s for w, s in D10.values()) == 0
          and sum(w.count("1") for w, s in D10.values()) == 5*512, "8b limits")
    print("8b10b pairs", 2*256**2, "sum_edges", total, "run", worst, "absRD", peak)
    return F(total, 2*256**2*8)


def rll_rates():
    # Greedy 1,7 exception: x0 0y -> code(xy) 000.
    table = ("101", "100", "001", "010")
    stat = (F(3, 20), F(3, 20), F(1, 4), F(1, 4), F(1, 5))
    dest, w1 = Counter(), F(0)
    def trans(i, j):
        if i == 4:
            return j, ""
        if i % 2 == 0 and j < 2:
            return 4, table[i+j]+"000"
        return j, table[i]
    for i, p in enumerate(stat):
        for j in range(4):
            state, w = trans(i, j)
            dest[state] += p/4
            w1 += p*w.count("1")/4
    check(tuple(dest[i] for i in range(5)) == stat and sum(stat) == 1, "stationary")
    # Reachable states including pending pair and zero gap since last mark.
    seen, todo, gaps = set(), [(4, None)], set()
    while todo:
        i, t = todo.pop()
        if (i, t) in seen:
            continue
        seen.add((i, t))
        for j in range(4):
            s, w = trans(i, j)
            q = t
            for b in w:
                if b == "1":
                    if q is not None:
                        gaps.add(q)
                    q = 0
                elif q is not None:
                    q += 1
                    check(q <= 7, "unbounded 1,7")
            todo.append((s, q))
    check(min(gaps) == 1 and max(gaps) == 7, "1,7 bounds")
    wd = dict(zip("11 10 000 010 011 0011 0010".split(),
                  "1000 0100 100100 000100 001000 00001000 00100100".split()))
    check(sum(F(1, 2**len(x)) for x in wd) == 1, "prefix mass")
    for x, y in product(wd, repeat=2):
        check(x == y or not y.startswith(x), "source prefix")
        w = wd[x]+wd[y]
        check(len(w) == 2*len(x+y) and all(2 <= len(z) <= 7
              for z in w.split("1")[1:-1]), "2,7")
    w2 = sum(F(w.count("1"), 2**len(x)) for x, w in wd.items())
    n2 = sum(F(len(x), 2**len(x)) for x in wd)
    return w1/2, w2/n2


def comparators(q, b):
    e8 = ten_stats()
    r1, r2 = rll_rates()
    # (payload per time unit, active marks, all line edges, CV^2 units).
    # A phase is a stipulated one-way time, including local response.
    rows = {}
    def add(name, rate, marks, e, energy=None):
        rows[name] = (F(rate), marks, F(e), F(e)/2 if energy is None else energy)
    add("NRZ", 1, F(1, 2), F(1, 2))
    add("RZ", 1, F(1, 2), 1)
    for label in ("Manchester", "DiffMan"):
        add(label, F(1, 2), 1, F(3, 2))
    add("8b10b", F(4, 5), F(5, 8), e8)
    add("64b66b", F(32, 33), F(33, 64), F(67, 128))
    for code, rate, p in (("17", F(2, 3), r1), ("27", F(1, 2), r2)):
        add("RLL"+code, rate, p, 2*p)
        add("NRZI"+code, rate, p, p)
    pam = sum(F((i-j)**2, 9) for i, j in product(range(4), repeat=2))/64
    check(pam == F(5, 72), "PAM")
    add("PAM4", 2, F(3, 8), F(3, 8), pam)
    for n in range(2, 6):
        add("PPM%d" % (2**n), F(n, 2**n), F(1, n), F(2, n))
    add("DualRTZ", F(1, 4), 1, 4)
    add("1of4RTZ", F(1, 2), F(1, 2), 2)
    add("LEDR", F(1, 2), "-", 2)
    add("AER8", 2, F(1, 8), 1)
    add("Q12", F(3, 8), q, 2*q)
    add("Q12_toggle", F(3, 8), q, q)
    add("B48", F(4, 5), F(5, 8), b)
    check(2*q < F(1, 2) and q < F(1, 4) and b < F(32, 48) < e8, "wins")
    print("model name rate marks edges E E/NRZ E/8b E/DR | Q_speed Ebase/EQ | B_speed Ebase/EB")
    for name, (rate, marks, e, energy) in rows.items():
        print("model", name, rate, marks, e, energy, *(energy/rows[k][3] for k in
              ("NRZ", "8b10b", "DualRTZ")), "|", rows["Q12"][0]/rate, energy/q,
              "|", rows["B48"][0]/rate, 2*energy/b)
    print("compact name rate marks edges E/NRZ E/8b E/DR")
    for name, (rate, marks, e, energy) in rows.items():
        print("compact", name, rate, marks, dec(e, 6), *(dec(energy/rows[k][3], 6)
              for k in ("NRZ", "8b10b", "DualRTZ")))


def frames():
    # A shared 48-bit stream, carried continuous through all encoders.
    periodic = [int((w*48)[:48], 2) for w in ("01", "10", "001", "1110", "00001", "11001100")]
    corpora = (
        ("zero", [0]*128), ("ones", [2**48-1]*128), ("periodic", periodic*64),
        ("sparse", [1 << (i % 48) for i in range(768)]),
        ("dense", [int.from_bytes(sha256(b"door19"+i.to_bytes(4, "big")).digest()[:6],
                                  "big") for i in range(12288)]))
    rd, last, n, errors = -1, dict(N="0", D="0", Q="0", B="1"), 0, 0
    digest, state, rx = sha256(), "0", "0"
    print("traces: group frames bits N(ones,edges) D(ones,edges) Q(pulses,edges) B(ones,edges)")
    for name, stream in corpora:
        sums = Counter()
        for x in stream:
            n += 1
            u, d, w, z = bits(x, 48), "", "", encode48(x)
            for h in range(0, 48, 8):
                sym, rd = D10[int(u[h:h+8], 2), rd]
                d += sym
            for h in range(0, 48, 12):
                w += encode12(int(u[h:h+12], 2))
            back = "".join(bits(decode12(w[i:i+32]), 12) for i in range(0, 128, 32))
            errors += (int(back, 2)^x).bit_count()+(decode48(z)^x).bit_count()
            levels = toggle(w, state)
            check(untoggle(levels, rx) == w and edges(levels, state) == w.count("1"), "toggle")
            state, rx = levels[-1], levels[-1]
            label = bits(x % suffix(32, 0), 22)
            check(pack_log(unpack_log(label)) == label, "full book rank")
            check(serialize(invert(observe(parse(w), 1), 1)) == w, "Q path")
            check(z.count("1") == 30 and run(z) <= 5 and edges(z, "1") <= 32, "B costs")
            check(edges(w) == 2*w.count("1") and w[-1] == "0", "Q costs")
            for k, v in zip("NDQB", (u, d, w, z)):
                sums[k] += v.count("1")
                sums[k+"e"] += edges(v, last[k])
                last[k] = v[-1]
            digest.update((u+d+w+z).encode("ascii"))
        print("trace", name, len(stream), 48*len(stream),
              *(str(sums[k])+","+str(sums[k+"e"]) for k in "NDQB"))
    check(n >= 10000 and errors == 0, "frames")
    print("frames", n, "bits_each", 48*n, "bit_errors", errors, "digest", digest.hexdigest())
    print("Q12_toggle and 22-bit source rank verified on frames", n)


# Spectra: z=exp(2 pi i/144), exact coefficients in Z[z], z^48=z^24-1.
# Compare real powers by interval evaluation, using equality in the quotient.
N, H = 144, 10**100


def cosines():
    # cos(20 degrees) is the root of 8x^3-6x-1 on [3/4,1].
    a, b = 3*H//4, H
    while b-a > 1:
        m = (a+b)//2
        if 8*m**3-6*m*H**2 < H**3:
            a = m
        else:
            b = m
    for _ in range(3):
        a, b = isqrt((H+a)*H//2), isqrt((H+b)*H//2)+1
    check(b-a <= 3, "cos seed")
    vals = [H, a]
    for _ in range(2, 48):
        vals.append((2*a*vals[-1])//H-vals[-2])
    # For seed error <=3/H, absolute scaled errors obey E'<=2E+Eprev+7.
    err = [0, 3]
    for _ in range(2, 48):
        err.append(2*err[-1]+err[-2]+7)
    return vals, err


COS, ERR = cosines()


def normpoly(hist):
    v = [0]*144
    for i, a in hist.items():
        for j, b in hist.items():
            v[(i-j) % 144] += a*b
    for i in range(143, 47, -1):
        v[i-24] += v[i]
        v[i-48] -= v[i]
    return tuple(v[:48])


@cache
def evaluate(p):
    v = sum(x*c for x, c in zip(p, COS))
    e = sum(abs(x)*c for x, c in zip(p, ERR))
    return v-e, v+e


def spectrum(samples, dc):
    # (time, exponent offset), unit amplitudes. Full unnormalized DFT power.
    best, winners, total = None, [], [0]*48
    for k in range(N):
        p = normpoly(Counter((a-k*t) % N for t, a in samples))
        for j, x in enumerate(p):
            total[j] += x
        if not dc and k == 0:
            continue
        if not best or evaluate(p)[0] > evaluate(best)[1]:
            best, winners = p, [k]
        elif p == best:
            winners.append(k)
        else:
            check(evaluate(p)[1] < evaluate(best)[0], "unresolved spectral comparison")
    check(total == [144*len(samples)]+[0]*47, "Parseval")
    return best, winners


def maxpower(spectra):
    i = max(range(len(spectra)), key=lambda j:evaluate(spectra[j][0])[0])
    p, k = spectra[i]
    check(all(x == p or evaluate(x)[1] < evaluate(p)[0] for x, _ in spectra), "power tie")
    return i, k, p


def power(label, p, divisor):
    a, b = evaluate(p)
    enclose(label, F(a, divisor*H), F(b, divisor*H), 18)
    print("  coefficients", [(i, x) for i, x in enumerate(p) if x], "/", divisor)


def interleave():
    u = [0, 1]
    for _ in range(23):
        u.append(u[-1]+u[-2])
    check(gcd(u[24], u[23]-1) == N and u[10:13] == [55, 89, 144], "grid")
    print("grid U24 U23 g24", u[24], u[23], N)
    maps = {
        "low": [i % 16 for i in range(N)],
        "xor": [(i ^ (i >> 4)) % 16 for i in range(N)],
        "wheel": [(55*i % N)//9 for i in range(N)],
        "fib": [(89*i % N)//9 for i in range(N)],
        "fib32": [(2654435769*i % 2**32) >> 28 for i in range(N)],
    }
    # Distinct simultaneous addresses, uniform over ordered (stride,start).
    strides = [s for s in range(1, N) if N//gcd(s, N) >= 16]
    print("bank legal strides", len(strides), "groups", N*len(strides))
    profiles = {}
    for name, seq in maps.items():
        bins = [[i for i, x in enumerate(seq) if x == j] for j in range(16)]
        check(sorted(i for t in bins for i in t) == list(range(N)), "inverse")
        size = max(map(len, bins))
        check(size == (10 if name == "fib32" else 9), "storage")
        counts = [0]*16
        disk = 0
        for i, x in enumerate(seq, 1):
            counts[x] += 1
            disk = max(disk, max(abs(16*v-i) for v in counts))
        profile, all_groups = {}, Counter()
        for s in strides:
            peaks = Counter()
            for start in range(N):
                v = [0]*16
                for j in range(16):
                    v[seq[(start+j*s) % N]] += 1
                peaks[max(v)] += 1
            profile[s] = (max(peaks), F(N-peaks[1], N),
                          F(sum(x*n for x, n in peaks.items()), N))
            all_groups.update(peaks)
        profiles[name] = profile
        print("bank", name, "depth", size, "prefix_error", F(disk, 16), "hist", sorted(all_groups.items()))
        for s in (1, 4, 8, 9, 15, 17, 20, 55, None):
            n = all_groups.total()
            p = profile[s] if s else (max(all_groups), F(n-all_groups[1], n),
                                      F(sum(x*y for x, y in all_groups.items()), n))
            print("  stride", s or "all", "peak conflict mean", *p)
        i, bins_won, p = maxpower([spectrum([(t, 0) for t in ix], False) for ix in bins])
        power("bank_line."+name+".b%d.k%d" % (i, bins_won[0]), p, 81)
        p, bins_won = spectrum([(t, 9*x) for t, x in enumerate(seq)], True)
        power("phase."+name+".k%d" % bins_won[0], p, N*N)
    check(profiles["wheel"] == profiles["fib"], "mirrored grid")
    check(profiles["wheel"][9] == (1, 0, 1) and profiles["xor"][9][0] == 3
          and profiles["low"][1][0] == 1 and profiles["wheel"][1][0] == 2, "bank witness")
    p, wins = spectrum([(t, 0) for t in range(N)], True)
    check(wins == [0] and p == (N*N,)+(0,)*47, "undithered")


def buffers():
    # First reconstruct the five bronze programs without an analytic count.
    census = []
    for order in ("AAAAAAAA", "AABBAABB", "AABBCCDD", "ABABABAB", "ABCDABCD"):
        beat_counts = Counter()
        for cuts in range(128):
            used, beats = set(), 1
            for j, b in enumerate(order):
                if j and cuts & (1 << (j-1)):
                    used.clear()
                    beats += 1
                if b in used:
                    break
                used.add(b)
            else:
                beat_counts[beats] += 1
        census.append((beat_counts.total(), min(beat_counts)))
    check(census == [(1, 8), (8, 5), (8, 5), (34, 4), (108, 2)], "dial")
    print("dial (count,min)", census)
    for tiles, width in ((1, 1), (2, 7), (16, 64)):
        banks = [[None]*width for _ in range(2)]
        writes, reads, conflicts = {}, [], 0
        for t in range((tiles+1)*width):
            i, j = divmod(t, width)
            if i < tiles:
                banks[i % 2][j] = (i, j)
                writes[i, j] = t
            if i:
                conflicts += int(i < tiles and (i-1) % 2 == i % 2)
                val = banks[(i-1) % 2][j]
                check(val == (i-1, j) and t-writes[val] == width, "bank data")
                reads.append(val)
        n = tiles*width
        check(len(reads) == len(writes) == n and conflicts == 0, "sonogram")
        print("ping", tiles, width, "overlap", (tiles-1)*width, "conflicts", conflicts,
              "issues", t+1, "ops/tick", F(2*n, t+1), "vs_serial", F(2*n, t+1))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]))


def rooted(parents):
    for i in range(1, len(parents)):
        path = set()
        while i:
            if i in path:
                return False
            path.add(i)
            i = parents[i]
    return True


def count_flips(pairs, pins):
    verts = sorted(set(x for p in pairs for x in p))
    graph = {i:[] for i in verts}
    for a, b in pairs:
        graph[a].append(b)
        graph[b].append(a)
    colors, f, consistent = {}, 0, True
    for i in verts:
        if i in colors:
            continue
        colors[i] = 0
        todo, flags = [i], set()
        while todo:
            a = todo.pop()
            if a in pins:
                flags.add(colors[a]^pins[a])
            for b in graph[a]:
                if b in colors:
                    consistent &= colors[a] != colors[b]
                else:
                    colors[b] = 1-colors[a]
                    todo.append(b)
        f += int(not flags)
        consistent &= len(flags) <= 1
    brute = 0
    for v in product((0, 1), repeat=len(verts)):
        x = dict(zip(verts, v))
        brute += int(all(x[a] != x[b] for a, b in pairs)
                     and all(x[a] == b for a, b in pins.items()))
    check(brute == (2**f if consistent else 0), "Q3 parity")
    return brute


def hume():
    # All tight, root 0 and three other vertices. All nonempty parent subsets.
    opts = [[tuple(x for x in range(4) if (1 << x) & m)
             for m in range(1, 16) if not (1 << i) & m] for i in range(1, 4)]
    count = 0
    for groups in product(*opts):
        mat = [[len(g) if i == j else -int(j in g) for j in range(1, 4)]
               for i, g in enumerate(groups, 1)]
        check(det(mat) == sum(rooted((0,)+p) for p in product(*groups)), "Q3 policies")
        count += 1
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    observed = [count_flips(g, p) for g, p in (
        ([(0, 1), (1, 2), (2, 0)], {}), (cycle, {}), (cycle[::2], {}),
        (cycle, {0:1}), (cycle, {0:1, 1:1}))]
    check(observed == [0, 2, 4, 1, 0], "Q3 logs")
    print("Q3 networks", count, "K4", det([[3,-1,-1],[-1,3,-1],[-1,-1,3]]),
          "orders", observed)
    slacks = [(0, 1, 0), (0, 2, 4), (1, 2, 2), (2, 3, 1), (0, 3, 6), (4, 2, 0)]
    for freeze in (False, True):
        es = slacks+([(2, 4, 0)] if freeze else [])
        d = [0]+[100]*4
        for _ in range(4):
            for a, b, s in es:
                d[b] = min(d[b], d[a]+s)
        for h in range(8):
            p = tuple(max(h-t, 0) for t in d)
            feasible = [(h,)+v for v in product(range(h+1), repeat=4)
                        if all(((h,)+v)[b]+s >= ((h,)+v)[a] for a, b, s in es)]
            check(p in feasible and p == tuple(map(min, zip(*feasible))), "Q4 lift")
            if h == 5:
                print("Q4 freeze", freeze, "dist", [x if x < 100 else "inf" for x in d],
                      "p5", p, "buffers_T2", tuple((x+1)//2 for x in p))


if __name__ == "__main__":
    capacities()
    queue_checks()
    comparators(qbook(), bronze())
    frames()
    buffers()
    interleave()
    hume()
    print("PASS Door19 exact digital model")
