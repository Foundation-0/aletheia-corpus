import sys

sys.path.insert(0, ".")
import numpy as np, scipy.sparse as sp

f = open("work/op", "rb")


def get(n=1, d="<i4"):
    return np.fromfile(f, d, n)


b = [tuple(get(2)) for _ in range(get()[0])]
M = {}
F0 = [1, 2, 0, 0.5, 1.5]
while True:
    r = get(4)
    if not len(r):
        break
    i, l, k, m = r
    n, d = b[i]
    a = get(n + 1)
    t = get(m)
    v = get(m, "<f8")
    M[i, l, k] = sp.csr_matrix((v, t, a), shape=(n, b[l][0]))
print("loaded")
for k in range(9):
    worst = 0
    for (i, l, h), x in M.items():
        if h != k:
            continue
        y = M[l, i, k].T * np.sqrt(b[l][1] / b[i][1])
        worst = max(worst, min(abs(x + y).max(), abs(x - y).max()))
    print(k, worst)
for F0 in [[1, 2, 0, 0.5, 1.5], [1, 1, 1, 1, 1]]:
    tr = tr2 = 0
    g = F0[1] / 2 - 0.5
    for i, (n, d) in enumerate(b):
        y = sum(F0[k] * M[i, i, k] for k in range(5))
        tr += y.diagonal().sum() * d
        tr2 += y.multiply(y).sum() * d
    print(g, tr / 2**18, tr2 / 2**18, (30 + g * g * 24) * 3 / 16)
