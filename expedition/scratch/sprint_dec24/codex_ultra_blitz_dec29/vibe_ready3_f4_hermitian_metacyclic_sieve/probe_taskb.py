import math, time, random

# --- count canonical metacyclic triples (b,m,u), b*m in [48,100] ---
triples = []
for b in range(3, 101):
    for m in range(2, 101):
        if not (48 <= b * m <= 100):
            continue
        for u in range(2, b):
            if math.gcd(u, b) != 1:
                continue
            if pow(u, m, b) != 1:
                continue
            canon = min(pow(u, k, b) for k in range(1, m + 1) if math.gcd(k, m) == 1)
            if canon != u:
                continue
            triples.append((b, m, u))
print("metacyclic canonical triples:", len(triples))
from collections import Counter
print("by order:", sorted(Counter(b * m for b, m, u in triples).items()))

# --- build one order-96 metacyclic group and time primitives ---
def build(b, m, u):
    elems = [(i, j) for i in range(b) for j in range(m)]
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    mt = [[0] * n for _ in range(n)]
    for i in range(n):
        gi = elems[i]
        for j in range(n):
            gj = elems[j]
            mt[i][j] = idx[((gi[0] + pow(u, gi[1], b) * gj[0]) % b, (gi[1] + gj[1]) % m)]
    inv = [0] * n
    for i in range(n):
        i0, j0 = elems[i]
        inv[i] = idx[((-i0 * pow(u, (-j0) % m, b)) % b, (-j0) % m)]
    return elems, mt, inv, 0

t0 = time.monotonic_ns()
elems, mt, inv, e = build(24, 4, 5)
n = len(elems)
t1 = time.monotonic_ns()
print("order", n, "table build ms:", (t1 - t0) // 1000000)

# associativity via row-compare trick
t0 = time.monotonic_ns()
bad = None
for x in range(n):
    mx = mt[x]
    for y in range(n):
        if mt[mx[y]] != [mx[v] for v in mt[y]]:
            bad = (x, y)
            break
    if bad:
        break
t1 = time.monotonic_ns()
print("associativity full check ms:", (t1 - t0) // 1000000, "bad:", bad)

# invariants timing
t0 = time.monotonic_ns()
seen = [False] * n
cs = []
for x in range(n):
    if seen[x]:
        continue
    cls = set()
    for y in range(n):
        cls.add(mt[mt[y][x]][inv[y]])
    for c in cls:
        seen[c] = True
    cs.append(len(cls))
center = sum(1 for x in range(n) if all(mt[x][y] == mt[y][x] for y in range(n)))
comms = set()
for x in range(n):
    xi = inv[x]
    for y in range(n):
        comms.add(mt[mt[mt[x][y]][xi]][inv[y]])
orders = []
for x in range(n):
    k = 1
    cur = x
    while cur != e:
        cur = mt[cur][x]
        k += 1
    orders.append(k)
t1 = time.monotonic_ns()
print("invariants ms:", (t1 - t0) // 1000000, "classes:", len(cs), "center:", center)

# rank timing: 100 rows x 200 bits
rng = random.Random(1)
rows = [rng.getrandbits(200) for _ in range(100)]
def rank_f2(rows, ncols):
    piv = [0] * ncols
    r = 0
    for row in rows:
        x = row
        while x:
            c = (x & -x).bit_length() - 1
            p = piv[c]
            if p:
                x ^= p
            else:
                piv[c] = x
                r += 1
                break
    return r
t0 = time.monotonic_ns()
for _ in range(200):
    rank_f2(rows, 200)
t1 = time.monotonic_ns()
print("rank_f2 us per call:", (t1 - t0) // 1000 // 200)

# structured rows like L_A (sparse)
rows2 = []
for x in range(100):
    r = 0
    for a in (3, 7):
        r |= 1 << ((x * a) % 100)
    for b in (11, 13):
        r |= 1 << (100 + (x * b) % 100)
    rows2.append(r)
t0 = time.monotonic_ns()
for _ in range(200):
    rank_f2(rows2, 200)
t1 = time.monotonic_ns()
print("rank_f2 sparse us per call:", (t1 - t0) // 1000 // 200)

# product count estimate
lib_orders = {'S3': 6, 'D8': 8, 'Q8': 8, 'D10': 10, 'A4': 12, 'D12': 12, 'Dic3': 12,
              'D14': 14, 'D16': 16, 'SL23': 24, 'S4': 24, 'A5': 60}
cnt = 0
for h, o in lib_orders.items():
    for c in range(2, 101):
        if 48 <= o * c <= 100:
            cnt += 1
names = list(lib_orders)
for i in range(len(names)):
    for j in range(i, len(names)):
        if 48 <= lib_orders[names[i]] * lib_orders[names[j]] <= 100:
            cnt += 1
print("product groups:", cnt)
print("dicyclic:", len(range(12, 26)))
