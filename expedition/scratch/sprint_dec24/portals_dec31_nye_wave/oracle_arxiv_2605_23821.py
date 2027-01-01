"""arXiv:2605.23821v1. CPU only, integer Haar forms and rational certificates."""
from fractions import Fraction as F
from itertools import product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def dist(a, b):
    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y),
             min(len(a), len(b)))
    return len(a)+len(b)-2*k


def telescope(L, f, exponential):
    nodes = [''.join(w) for i in range(L+1) for w in product('01', repeat=i)]
    K = [[f[dist(a, b)] for b in nodes] for a in nodes]
    # Unnormalized Haar columns. Congruence is enough for signs and inertia.
    cols = [(None, [int(len(x) == r) for x in nodes]) for r in range(L+1)]
    for u in nodes:
        for r in range(1, L-len(u)+1):
            cols.append((u, [(1-2*int(x[len(u)])) if x.startswith(u)
                             and len(x) == len(u)+r else 0 for x in nodes]))
    assert len(cols) == len(nodes)
    forms = {}
    off = 0
    for i, (u, x) in enumerate(cols):
        kx = [dot(row, x) for row in K]
        row = []
        for j, (v, y) in enumerate(cols):
            assert dot(x, y) == (sum(map(abs, x)) if i == j else 0)
            a = dot(kx, y)
            if u == v:
                row.append(a)
            elif i < j:
                assert a == 0
                off += 1
        forms.setdefault(u, []).append(row)
    S, B = forms[None], forms['']
    for u, block in forms.items():
        if u is not None:
            h = L-len(u)
            assert block == [row[:h] for row in B[:h]]
            assert all(a > 0 for row in block for a in row)
    if exponential:
        for i, j in product(range(L+1), repeat=2):
            base = B[i-1][j-1] if i*j else 0
            assert (S[i][j]-base)*S[0][0] == S[0][i]*S[0][j]
    return off, S, B


def pivots(S, t):
    # LDL inertia of scaling block minus t I, in the unnormalized basis.
    A = [[F(v - (t << i) if i == j else v) for j, v in enumerate(row)]
         for i, row in enumerate(S)]
    while A:
        a = A[0][0]
        assert a
        yield a
        A = [[v - row[0]*w/a for v, w in zip(row[1:], A[0][1:])]
             for row in A[1:]]


L = 3
for label, f in [('exp', [2**(6-i) for i in range(7)]),
                 ('linear', list(range(7, 0, -1)))]:
    off, S, B = telescope(L, f, label == 'exp')
    print(label, '15 nodes, 8 blocks, off-block zeros', off, 'split corner', B)
    if label == 'exp':
        # Compare scaling spectrum to finest leader f(0)-f(2).
        p = list(pivots(S, f[0]-f[2]))
        print('K=64*2^-d, threshold 48, scaling pivots', *p,
              'strictly above', sum(x > 0 for x in p))

# App. A.7. Depth 1, f(d)=(7/20)^d. Orthogonal eigenvectors before normalization.
r = F(7, 20)
K = [[1, r, r], [r, 1, r*r], [r, r*r, 1]]
V = [[5, 4, 4], [0, 1, -1], [-8, 5, 5]]
lam = [F(dot(v, K[0]), v[0]) if v[0] else 1-r*r for v in V]
for i, v in enumerate(V):
    assert all(dot(v, w) == 0 for w in V[:i])
    assert [dot(row, v) for row in K] == [lam[i]*x for x in v]
gap = lam[0]-lam[1]
assert gap > 0 and lam[1] > lam[2] > 0
print('spectrum', *lam, 'gap', gap)
for n in (3, 10, 100):
    # Top two orthonormal coordinates. E/gap = [[-a,b],[b,a]].
    a, b = F(2*n*n, (n*n+1)**2), F(n*(n*n-1), (n*n+1)**2)
    eps2 = a*a+b*b
    top, bottom = lam[0]-gap*a, lam[1]+gap*a
    mu = top + gap*b/n
    assert gap*b*n+bottom == mu > top+bottom-mu > lam[2]
    sin2 = F(1, n*n+1)  # perturbed leader (n,1)/sqrt(n^2+1)
    assert eps2 < F(1, 4) and sin2 > eps2
    print('n', n, 'sin²', sin2, '> RHS²', eps2)

# Strict decay alone does not imply PSD. Quadratic witness on a 3-node tree.
v = [-3, 2, 2]
A = [[10, 9, 9], [9, 10, 1], [9, 1, 10]]
w = dot(v, [dot(row, v) for row in A])
assert w < 0
print('f=(1,9/10,1/10), quadratic form', F(w, 10))

# L=2: scaling and root split each contribute one mode above 48.
_, S, B = telescope(2, [64, 32, 16, 8, 4], True)
sp = list(pivots(S, 48))
assert sp == [16, -192, -48] and B[0][0] == 96 and B[0][1] != 0
# Shifted split has zero first diagonal and nonzero cross term, hence det < 0.
det = (B[0][0]-96)*(B[1][1]-192)-B[0][1]**2
assert det < 0 and B[0][0]//2 == 48
x, y = [1,-1,0,0], [0,0,1,-1]
def score(z):
    return (2 + F(dot(x,z)**2, dot(x,x)*dot(z,z)))/3
print('L=2 shifted split det', det, 'g(3) same vs swapped', score(x), score(y))
