```python
from fractions import Fraction as F

def need(ok):
    if not ok:
        raise ValueError("failed check")

def tr(a):
    return list(zip(*a))

def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in tr(b)]
            for r in a]

def add(a, b, t=1):
    return [[x+t*y for x, y in zip(r, s)]
            for r, s in zip(a, b)]

def reduce_rows(a, n):
    a = [list(map(F, r)) for r in a]
    piv = []
    for j in range(n):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[i] = [v/a[i][j] for v in a[i]]
        for k in range(len(a)):
            if k != i:
                a[k] = [x-a[k][j]*y
                        for x, y in zip(a[k], a[i])]
        piv.append(j)
    return piv, a

def solve(a, b):
    n = len(a)
    p, r = reduce_rows(
        [list(x)+list(y) for x, y in zip(a, b)], n)
    need(len(p) == n)
    return [x[n:] for x in r]

def model(data, cap):
    for seq in data.values():
        for a in seq:
            need(len(a) == 2 and all(len(r) == 2 for r in a))
            need(a[0][1] == a[1][0])

    keys = [(p, i, u) for p, s in data.items()
            for i in range(len(s)) for u in range(2)]

    def h(k, l, t=0):
        p, i, u = k
        q, j, v = l
        if p == q and i+j+t < len(data[p]):
            return data[p][i+j+t][u][v]
        return 0

    def cols(t):
        return reduce_rows(
            [[h(k, l, t) for l in keys] for k in keys],
            len(keys))[0]

    basis = [keys[j] for j in cols(0)]
    need(0 < len(basis) <= cap)

    g = [[h(k, l) for l in basis] for k in basis]
    a = [[-k[0]*h(k, l)-h(k, l, 1) for l in basis]
         for k in basis]
    b = [[h(k, (k[0], 0, u)) for u in range(2)]
         for k in basis]

    n = solve(g, [[h(k, l, 1) for l in basis]
                  for k in basis])

    z = g
    for t in range(max(map(len, data.values()))+1):
        need(len(reduce_rows(z, len(g))[0]) == len(cols(t)))
        z = mul(z, n)

    return a, g, b

def reject(f):
    try:
        f()
    except ValueError:
        return
    raise RuntimeError("accepted negative control")

for m in range(1, 6):
    for w in (-2, 1, 3):
        s = {
            F(-2): [[[1, i], [i, i*i]] for i in range(m)],
            F(1, 3): [[[w, 0], [0, -1]]]
        }
        a, g, b = model(s, 4*m+2)
        r = len(g)

        # Reject a budget one below the Hankel rank.
        reject(lambda: model(s, r-1))

        # Reject evaluation at a genuine pole.
        reject(lambda: solve(add(a, g, -2), b))

        for x in map(F, (0, 1, 2, 5)):
            d = add(a, g, x)
            y = [[sum(
                F(c[u][v])/(x-p)**i
                for p, l in s.items()
                for i, c in enumerate(l, 1)
            ) for v in range(2)] for u in range(2)]

            need(mul(tr(b), solve(d, b)) == y)

            # Add an unobservable double pole and affine coupling.
            e = [row+[0, 0] for row in d] + [
                [0]*r+[0, x+4],
                [0]*r+[x+4, -1]
            ]
            f = b+[[0, 0], [0, 0]]
            c = [[F(i+1, 3), F(-1)] for i in range(r+2)]
            t = add(f, mul(e, c))
            corr = add(mul(tr(c), t), mul(tr(f), c))
            need(add(mul(tr(t), solve(e, t)), corr, -1) == y)

# Asymmetric principal coefficients are inadmissible.
reject(lambda: model({0: [[[0, 1], [2, 0]]]}, 2))

# Zero ordinary residue with a rank-one double-pole coefficient.
# The minimum is two interior states.
need(len(model({
    0: [[[0, 0], [0, 0]], [[1, 0], [0, 0]]]
}, 2)[0]) == 2)

print("PASS: 15 families, 60 contrasts, 31 rejections, double pole")
```

**Higher-order signed Schur pencil theorem**

1. Prescribe symmetric rational principal parts \(F(x)=\sum_{p,j\ge1}R_{p,j}(x-p)^{-j}\).
2. Define the local block Hankel matrix \(H_p=(R_{p,i+j+1})_{i,j\ge0}\), padding with zeros.
3. The minimum interior dimension is \(r_{\min}=\sum_p\operatorname{rank}_{\mathbb Q}H_p\).
4. The universal obstruction follows from the Laurent-lift Gram factorization \(H=V^TD_1V\).
5. Distinct poles yield mutually \(D_1\)-orthogonal generalized lift spaces.
6. Independent Hankel rows construct a symmetric affine pencil attaining the rank bound.
7. For \(h_{p,t}=\operatorname{rank}(R_{p,i+j+t+1})_{i,j\ge0}\), the minimal chains of length at least \(t+1\) number \(h_{p,t}-h_{p,t+1}\).
8. Exact-length multiplicities equal \(h_{p,t}-2h_{p,t+1}+h_{p,t+2}\).
9. The oracle passed 15 families, 60 contrast evaluations and 31 negative controls using exact arithmetic.
10. Lean verifies the abstract jet obstruction and basis-conditional realization. Basis extraction and numerical Jordan counts remain unformalized.