"""Check: gln JetFiltration.pos (second-difference of dim(A_i ∩ B_j), value j-i)
equals the relative position {b_k - a_k} of Rees lattices M_A = ⊕ t^{a_k} O e_k, M_B = ⊕ t^{b_k} O g e_k
for two filtrations in general position (computed over Q with sympy, not assuming a common basis)."""
import random, itertools, collections
import sympy as sp
random.seed(1)

def filt(weights, basis):
    # W_j = span of basis vectors (dual forms) with weight >= j, j = 0..max+1
    top = max(weights) + 2
    return [sp.Matrix.hstack(*[basis[:, k] for k in range(len(weights)) if weights[k] >= j]) if any(w >= j for w in weights) else None for j in range(top)]

def dim_int(U, V, n):
    if U is None or V is None: return 0
    return U.rank() + V.rank() - sp.Matrix.hstack(U, V).rank()

def pos(A, B, n):
    L = max(len(A), len(B)) + 1
    get = lambda F, j: F[j] if j < len(F) else None
    d = lambda i, j: (n if (i == 0 and j == 0) else dim_int(get(A, i) if i else sp.eye(n), get(B, j) if j else sp.eye(n), n))
    out = collections.Counter()
    for i in range(L):
        for j in range(L):
            m = d(i, j) - d(i+1, j) - d(i, j+1) + d(i+1, j+1)
            if m > 0: out[j - i] += m
    return out

def rees_relpos(a, b, g):
    # M_A = span t^{a_k} e_k (columns of diag), M_B = g * diag(t^{b_k}); relative position = Smith form of M_A^{-1} M_B over Q[t]_(t)
    t = sp.symbols('t')
    n = len(a)
    MA = sp.diag(*[t**x for x in a]); MB = g * sp.diag(*[t**x for x in b])
    X = MA.inv() * MB
    # elementary divisors via valuations of gcd of k x k minors (determinantal divisors)
    def val(expr):
        expr = sp.factor(sp.together(expr))
        if expr == 0: return 10**9
        num, den = sp.fraction(expr)
        v = lambda p: (sp.Poly(p, t).monoms()[-1][0] if p.has(t) else 0) if p != 0 else 10**9
        return v(sp.expand(num)) - v(sp.expand(den))
    D = [0]
    for k in range(1, n+1):
        D.append(min(val(X.extract(list(r), list(c)).det()) for r in itertools.combinations(range(n), k) for c in itertools.combinations(range(n), k)))
    return collections.Counter(D[k] - D[k-1] for k in range(1, n+1))

ok = 0
for trial in range(40):
    n = random.choice([2, 3])
    a = [random.randint(0, 2) for _ in range(n)]; b = [random.randint(0, 2) for _ in range(n)]
    while True:
        g = sp.Matrix(n, n, lambda i, j: random.randint(-2, 2))
        if g.det() != 0: break
    # forms: A-basis = identity dual basis; B-basis = dual basis transformed by g^{-T}
    A = filt(a, sp.eye(n)); B = filt(b, (g.inv()).T)
    p1 = pos(A, B, n); p2 = rees_relpos(a, b, g)
    ok += (p1 == p2)
    if p1 != p2: print("MISMATCH", n, a, b, g.tolist(), dict(p1), dict(p2))
print(f"{ok}/40 trials: JetFiltration.pos == Rees-lattice relative position (pos value j-i  <->  elementary divisors of M_A^{-1} M_B)")
