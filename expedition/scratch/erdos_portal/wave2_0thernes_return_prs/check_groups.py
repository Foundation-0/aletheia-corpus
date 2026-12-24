"""Order-16 laws in the numbering of Groups16.lean, independently of the atlas oracle."""
from itertools import combinations, product
from collections import Counter
from math import lcm

G = range(16)
checks = 0


def check(got, expected):
    global checks
    if got != expected:
        raise ArithmeticError((got, expected))
    checks += 1


def mul(i, a, b):
    r, s = divmod(a, 4)
    u, v = divmod(b, 4)
    if i == 3:
        return 4 * (r ^ u ^ ((r // 2) * (v % 2))) + (s + v) % 4
    return 4 * (r ^ u) + (s + v + 2 * (r % 2) * (u // 2)) % 4


for gid in (3, 13):
    t = [[mul(gid, a, b) for b in G] for a in G]
    for a, b, c in product(G, repeat=3):
        check(t[a][t[b][c]], t[t[a][b]][c])
    check(t[0], list(G))
    inv = [t[a].index(0) for a in G]
    z = {a for a in G if all(t[a][b] == t[b][a] for b in G)}
    derived = {t[t[a][b]][inv[t[b][a]]] for a in G}
    check(derived, {0, 4} if gid == 3 else {0, 2})
    check(derived <= z and all(t[d][d] == 0 for d in derived), True)
    powers = [1 if a == 0 else 2 if t[a][a] == 0 else 4 for a in G]
    check(all(t[t[a][a]][t[a][a]] == 0 for a in G), True)
    classes = {frozenset(t[t[x][a]][inv[x]] for x in G) for a in G}
    # Eight linear characters leave two degrees with squares summing to eight.
    linear = 16 // len(derived)
    check((linear, len(classes), 16 - linear), (8, 10, 8))
    center_exp = max(powers[a] for a in z)
    quotient_exp = 2 if all(t[a][a] in derived for a in G) else 4
    check((len(z), center_exp, lcm(*powers), quotient_exp), (4, 2, 4, 4) if gid == 3 else (4, 4, 4, 2))
    patterns = {sum(1 << x for x in (a, t[a][b], t[a][t[b][b]], t[a][inv[b]]))
                for a in G for b in G if powers[b] == 4}
    check(len(patterns), 16)
    sizes = Counter(x.bit_count() for x in range(65536) if all(x & p != p for p in patterns))
    cuts = sum(all(t[x][y] in sub for x in sub for y in sub) for sub in combinations(G, 8))
    alpha = max(sizes)
    check((alpha, sizes[alpha], cuts), (12, 8, 3) if gid == 3 else (10, 768, 7))
    print(gid, 'center', sorted(z), 'center exp', center_exp, 'exp', lcm(*powers), 'derived', sorted(derived),
          'abelianization exp', quotient_exp, 'degrees 1^8 2^2', 'alpha, count, cuts', alpha, sizes[alpha], cuts)
print('Checks', checks)
