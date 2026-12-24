# randomized cross-check of family.is_minimal against a sieve over all kernel points (small boxes)
import random, itertools
from family import is_minimal
random.seed(7)
m, n = 3, 3
pts = [(x, y) for x in range(-m, m+1) for y in range(-n, n+1) if (x, y) != (0, 0)]
checked = atoms = 0
for trial in range(150):
    V = random.sample(pts, 5)
    L = 22
    ker = []
    for a in itertools.product(range(L+1), repeat=5):
        if 0 < sum(a) <= L and sum(c*v[0] for c, v in zip(a, V)) == 0 and sum(c*v[1] for c, v in zip(a, V)) == 0:
            ker.append(a)
    ker.sort(key=sum)
    hb = []
    for a in ker:
        red = any(all(h[i] <= a[i] for i in range(5)) for h in hb)
        if not red: hb.append(a)
        assert is_minimal(V, list(a)) == (not red), (V, a)
        checked += 1; atoms += (not red)
print("checked", checked, "kernel points;", atoms, "atoms; all agree")
