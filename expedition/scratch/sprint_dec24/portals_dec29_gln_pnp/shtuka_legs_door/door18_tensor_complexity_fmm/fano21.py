"""Exact Door 16 block kernel. Scalars must be int or Fraction. No tensor library."""
from fractions import Fraction

ORDER = (0, 1, 3, 2, 5, 6, 4)
# At row i of a gate, read sources at i+offset modulo seven.
GATES = ((0, 0, 0, 2, 1), (0, 0, 0, 3, 1), (1, 5, 2, 3, -1),
         (1, 0, 1, 4, -1), (2, 4, 4, 1, -1), (5, 0, 5, 0, 1),
         (6, 0, 5, 3, 1))
OUT = ((7, 0, 1), (5, 5, 1), (3, 3, -1))


def forward(x):
    buf = [[x[i] for i in ORDER]]
    for a, u, b, v, s in GATES:
        buf.append([buf[a][(i+u)%7] + (buf[b][(i+v)%7] if s == 1
                    else -buf[b][(i+v)%7]) for i in range(7)])
    return [[buf[k][(i+u)%7] if s == 1 else -buf[k][(i+u)%7]
             for i in range(7)] for k, u, s in OUT]


def transpose(z):
    adj = [[None]*7 for _ in range(8)]
    for r, (k, u, s) in enumerate(OUT):
        for i in range(7):
            adj[k][(i+u)%7] = z[r][i] if s == 1 else -z[r][i]
    for k in range(7, 0, -1):
        a, u, b, v, s = GATES[k-1]
        for dest, offset, sign in ((a, u, 1), (b, v, s)):
            for i in range(7):
                j = (i+offset)%7
                val = adj[k][i] if sign == 1 else -adj[k][i]
                old = adj[dest][j]
                adj[dest][j] = val if old is None else old + val
    ans = [0]*7
    for i, j in enumerate(ORDER):
        ans[j] = adj[0][i]
    return ans


def cross(u, v):
    """Map two flat width-7B sequences to a tuple, blockwise in default Door 16 order."""
    if not len(u) or len(u) != len(v) or len(u) % 7:
        raise ValueError("expected equal nonempty multiples of seven")
    if any(type(x) not in (int, Fraction) for w in (u, v) for x in w):
        raise TypeError("exact scalars only")
    result = []
    for k in range(0, len(u), 7):
        a, b = forward(u[k:k+7]), forward(v[k:k+7])
        z = [[a[(r+1)%3][i]*b[(r+2)%3][i] for i in range(7)] for r in range(3)]
        for x in transpose(z):
            if type(x) is int:
                q, rem = divmod(x, 8)
                if rem:
                    raise ArithmeticError("inexact division")
                result.append(q)
            else:
                result.append(x / 8)
    return tuple(result)
