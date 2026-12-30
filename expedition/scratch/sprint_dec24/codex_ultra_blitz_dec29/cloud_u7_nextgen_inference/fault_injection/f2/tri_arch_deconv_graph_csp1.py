"""tri_arch_deconv_graph_csp1.py -- NumPy, scalar-first quaternions."""
import numpy as np

U = np.full(4, 0.5)
RHO, Q = 0.965, 0.04


def mul(a, b):
    w, x, y, z = np.moveaxis(a, -1, 0)
    r, i, j, k = np.moveaxis(b, -1, 0)
    return np.stack((w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
                     w*j-x*k+y*r+z*i, w*k+x*j-y*i+z*r), -1)


def prefix(op, *data):
    """Inclusive Brent-Kung scan. op(earlier, later) returns a tuple."""
    v = tuple(np.array(x, copy=True) for x in data)
    n = len(v[0])

    def stage(start, d):
        left = slice(start-d, n-d, 2*d)
        right = slice(start, n, 2*d)
        out = op(tuple(x[left] for x in v), tuple(x[right] for x in v))
        for x, y in zip(v, out, strict=True):
            x[right] = y

    d = 1
    while 2*d <= n:
        stage(2*d-1, d)
        d *= 2
    d //= 2
    while d:
        if 3*d <= n:
            stage(3*d-1, d)
        d //= 2
    return v


def affine(l, r):
    a, b = l
    c, d = r
    return mul(c, a), mul(c, b) + d


def lift(l, r):
    """Bottom row stores two quaternion coefficients and a multiplier."""
    C, B, a = l
    D, E, b = r
    M = D @ C
    F = C.swapaxes(1, 2) @ E + mul(b[:, None], B)
    s = M.max((1, 2))
    return M/s[:, None, None], F/s[:, None, None], mul(b, a)/s[:, None]


def observe(z, r):
    """H already undone. Initial mean and covariance zero."""
    f = RHO**2
    C = np.stack((r*f, r*Q, np.full_like(r, f), Q+r), 1).reshape(-1, 2, 2)
    B = np.stack((f*z, Q*z), 1)
    M, F, _ = prefix(lift, C, B, r[:, None]*RHO*U)
    p = M[:, 0, 1]/M[:, 1, 1]
    m = F[:, 1]/M[:, 1, 1, None]
    return m, p


class Graph:
    """Directed positive integers. Zero deletes. None denotes infinity."""
    def __init__(self, n):
        self.n = n
        self.edges = {}
        self.kv = {}

    def tick(self, event, shift=0):
        u, v, w, s, t = event
        if w < 0 or not all(0 <= i < self.n for i in (u, v, s, t)):
            raise ValueError("bad event")
        key = ((u+shift) % self.n, (v+shift) % self.n)
        if w:
            self.edges[key] = w
        else:
            self.edges.pop(key, None)
        parent = list(range(self.n))

        def root(i):
            while i != parent[i]:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        self.forest = []
        for i, j in self.edges:
            a, b = root(i), root(j)
            if a != b:
                parent[a] = b
                self.forest.append((i, j))
        d = [None]*self.n
        d[s] = 0
        for _ in range(self.n-1):
            old = d.copy()
            for (i, j), cost in self.edges.items():
                if old[i] is not None:
                    h = old[i] + cost + 1
                    if d[j] is None or h < d[j]:
                        d[j] = h
        self.kv[s, t] = (d[t], root(s) == root(t))
        return self.kv[s, t]


def run(n, letters, events, y, r, reverse=False, shift=0):
    def compose(l, h):
        a, b = (h[0], l[0]) if reverse else (l[0], h[0])
        return (np.take_along_axis(b, a, axis=1),)

    perm, = prefix(compose, letters)
    g = Graph(n)
    ans = [g.tick(e, shift) for e in events]
    code = np.array([-1 if d is None else d for d, _ in ans])
    axis = (perm[:, 0] + 2*perm[:, 1] + code) % 4
    inv = np.eye(4)[axis] * np.array([1., -1., -1., -1.])
    z = mul(inv, y)
    m, p = observe(z, r)
    return perm, ans, z, m, p


class PathTree:
    """Power-of-two number of width-k directed layers. Use int and np.inf."""
    @staticmethod
    def join(a, b):
        return np.min(a[:, :, None] + b[None, :, :], axis=1)

    def __init__(self, layers):
        n = len(layers)
        if n == 0 or n & (n-1):
            raise ValueError("layer count")
        self.n = n
        self.tree = [None]*n + [np.array(x, dtype=object) for x in layers]
        for i in range(n-1, 0, -1):
            self.pull(i)

    def pull(self, i):
        self.tree[i] = self.join(self.tree[2*i], self.tree[2*i+1])

    def replace(self, i, layer):
        j = self.n+i
        self.tree[j] = np.array(layer, dtype=object)
        while j > 1:
            j //= 2
            self.pull(j)
        return self.tree[1]


def add_bits(x, y, n):
    if n < 1 or min(x, y) < 0 or max(x, y) >= 1 << n:
        raise ValueError("operand outside width")
    bits = lambda t: np.array([(t >> i) & 1 for i in range(n)])
    a, b = bits(x), bits(y)
    p = a ^ b

    def carry(l, r):
        return r[0] & l[0], r[1] | (r[0] & l[1])

    _, c = prefix(carry, p, a & b)
    return sum(int(t) << i for i, t in enumerate(np.r_[p, 0] ^ np.r_[0, c]))


def horner(coeff, x, modulus=None):
    h = 0
    for v in coeff:
        h = h*x + v
        if modulus is not None:
            h %= modulus
    return h


def same_poly(a, b):
    return all(horner(a, i) == horner(b, i) for i in range(max(len(a), len(b))))


def route(logits, values, adj):
    """Hard forward, softmax surrogate VJP for logits, frozen candidates."""
    p = np.exp(logits - np.max(logits))
    p /= p.sum()
    return values[np.argmax(logits)], p * ((values - p @ values) @ adj)
