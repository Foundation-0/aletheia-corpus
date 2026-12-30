import itertools
from math import comb
def red_bound(ns, d):
    """max over T subset, P|Q bipartition of T of reducible-quadric count minus outside conditions; also s0."""
    N = sum(ns); m = N - d - 1; k = len(ns)
    s0 = comb(m + 1, 2) - sum(comb(n, 2) for n in ns)
    best, arg = s0, ("maxwell",)
    for lab in itertools.product((0, 1, 2), repeat=k):  # 0 = outside T, 1 = P, 2 = Q
        P = sum(ns[i] for i in range(k) if lab[i] == 1)
        Q = sum(ns[i] for i in range(k) if lab[i] == 2)
        a = max(0, m - P); b = max(0, m - Q)
        g = max(0, m - P - Q)
        val = a * b - comb(g + 1, 2) - sum(comb(ns[i], 2) for i in range(k) if lab[i] == 0)
        if val > best: best, arg = val, lab
    return max(best, 0), arg
