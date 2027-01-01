#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["sympy==1.14.0", "numpy==2.6.0"]
# ///
"""Independent CPU checks for the N5 report. Run with uv run --no-project astra_n5_exact.py."""
from __future__ import annotations
import ast
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path
from types import SimpleNamespace
import numpy as np
import sympy as sy
from sympy.polys.matrices import DomainMatrix

BASE = Path(__file__).resolve().parent / "raw_t0" / "n5"
I = sy.I


def rank(m):
    return DomainMatrix.from_Matrix(m).to_field().rank()


def realvec(m):
    return sy.Matrix([a for z in m for a in z.as_real_imag()])


def basis(n, energies):
    """Real basis of im L_H in the energy eigenframe, energies in units of pi."""
    cols = sy.eye(n).columnspace()
    for a in range(1, n):
        yield cols[a]*cols[a].T - cols[0]*cols[0].T
    for a, b in combinations(range(n), 2):
        d = Q(energies[a] - energies[b], 2)
        if d and d.denominator == 1:
            continue
        ab = cols[a]*cols[b].T
        yield ab + ab.T
        yield I*(ab - ab.T)


def orbit_rank(rho, h, vec=None):
    xs = list(basis(rho.rows, h))
    jac = sy.Matrix.hstack(*(realvec(I*(rho*x-x*rho)) for x in xs))
    if vec is None:
        return rank(jac)
    return rank(jac), rank(sy.Matrix.hstack(*(realvec(-I*x*vec) for x in xs)))


def proj(v):
    return v*v.H/(v.H*v)[0]


def pure_loss(h, v):
    occupied = {a for a, x in zip(h, v) if x}
    phases = {a % 2 for a in occupied}
    if len(phases) > 1:
        return 0
    vacant = sum(a % 2 in phases and a not in occupied for a in h)
    return len(occupied) - 1 + 2*vacant


def pure_gram(n):
    axes = sy.eye(n).columnspace()
    ps = [proj(v) for v in axes + [a + z*b for a, b in combinations(axes, 2) for z in (1, I)]]
    gram = sy.Matrix([[sy.trace(u*v) for v in ps] for u in ps])
    assert gram.det() == sy.Rational(1, 4)**comb(n, 2)
    return {"rank":rank(gram), "det":str(gram.det())}


def orbit():
    rows = []
    for eta in range(1, 5):
        n = 1 << eta
        v = sy.ones(n, 1)
        pure, sphere = orbit_rank(proj(v), [0]*n, v)
        rho = sy.diag(*range(n, 0, -1)) / sy.binomial(n+1, 2)
        flag = orbit_rank(rho, [0]*n)
        assert (sphere, pure, flag) == (2*n-1, 2*n-2, n*(n-1))
        rows.append(dict(eta=eta, generators=n*n-1, vector=sphere, pure=pure,
                         nullity=n*n-1-pure, simple=flag))
    flat = sy.ones(4, 4)/4
    rho = sy.diag(4, 3, 2, 1)/10
    shell = (-3, -1, 1, 3)
    pair = (0, 2, Q(1, 2), 1)  # common centering has no effect
    fourier = sy.Matrix(4, 4, lambda i, j: I**(i*j))/2
    rotated = fourier.H*rho*fourier
    cases = [
        ("simple_all", rho, shell, 0), ("flat_all", flat, shell, 3),
        ("paired_simple", rho, pair, 10), ("paired_full_pure", flat, pair, 6),
        ("paired_rotated_simple", rotated, pair, 12),
        ("all_rotated_simple", rotated, shell, 3),
        ("repeated_energy_same_phase", rho, (0, 0, 2, 4), 2),
        ("simple_with_zero", sy.diag(3, 2, 1, 0)/6, [0]*4, 12),
        ("positive_repeated", sy.diag(2, 2, 1, 1)/6, [0]*4, 8)]
    results = {}
    for key, state, h, answer in cases:
        results[key] = orbit_rank(state, h)
        assert results[key] == answer
    checked = 0
    for h in [shell, pair, (0, 0, 2, 2), (0, 0, 1, 2), (0, 0, 0, 0)]:
        for mask in range(1, 16):
            v = sy.Matrix([I**i if mask & (1 << i) else 0 for i in range(4)])
            assert orbit_rank(proj(v), h) == 6 - pure_loss(h, v)
            checked += 1
    x = sy.symbols("x", real=True)
    f = (sy.exp(I*x) - 1)/(I*x)
    assert sy.limit(f, x, 0) == 1 and f.subs(x, 2*sy.pi) == 0
    assert sy.simplify(sy.diff(f, x).subs(x, 2*sy.pi)) == 1/(2*sy.pi)
    # F.5, all pairs of independent draws from 0 and pi Z/2
    plus = sy.Matrix([1, 1])
    sample = [proj(plus), proj(sy.diag(-I, I)*plus)]
    ranks = []
    for a, b in product(sample, repeat=2):
        g = sy.Matrix([[1, sy.trace(a*b)], [sy.trace(b*a), 1]])
        r = rank(g)
        assert g*g == sy.Rational(2, r)*g
        ranks.append(r)
    return dict(ungrouped=rows, gram_N4=pure_gram(4), shell_tests=results,
                support_patterns_checked=checked, F5_two_draw_ranks=ranks)


def vgg_index_runner():
    """Execute the cached constructor/index logic only, pinned by source digest."""
    path = BASE / "QGK/kernels/vgg.py"
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == "b16d364548bbc94070456338cf279638b71511acf78a3bc2a3c1153292f8e722"
    cls = next(x for x in ast.parse(data).body if isinstance(x, ast.ClassDef) and x.name == "VGG")
    methods = {x.name:x.body for x in cls.body if isinstance(x, ast.FunctionDef)}
    statements = [x for x in methods["__init__"] if 31 <= x.lineno <= 44]
    statements += [x for x in methods["build_groups"] if x.lineno == 55 or 66 <= x.lineno <= 69]
    loop = next(x for x in methods["build_groups"] if x.lineno == 74)
    inner = loop.body[0]
    assert inner.body[-1].lineno == 77
    inner.body[-1] = ast.parse("used.append(i)").body[0]
    code = compile(ast.fix_missing_locations(ast.Module(statements + [loop], [])), str(path), "exec")

    def run(eta, groups=None, projection=1):
        env = dict(np=np, self=SimpleNamespace(), eta=eta, groups=groups, projection=projection, used=[])
        exec(code, env)
        d, g = 4**eta-1, env["groups"]
        used = env["used"]
        assert sorted(env["idx"]) == list(range(d))
        assert len(used) == len(set(used)) == d - d % g
        return g, used
    return run


def grouped_at_zero(n, g, ids):
    # Act on the all-ones ket, quotient complex multiples of it by subtracting
    # coordinate 0, and keep only groups free of irrational diagonal weights.
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    groups = np.array(ids).reshape(g, -1).tolist()
    cols = []
    for row in groups:
        if max(row) >= 2*m:
            continue
        v = [0]*(2*n)
        for j in row:
            a, b = pairs[j % m]
            offset = n*(j//m)
            v[offset+a] += 1
            v[offset+b] += 1 if j < m else -1
        cols.append([v[i]-v[k] for k in (0,n) for i in range(k+1,k+n)])
    lower = rank(sy.Matrix(cols))
    assert lower == 2*(n-1)
    # For diagonal simple rho the surviving off-diagonal supports are disjoint.
    mixed = sum(min(row) < 2*m for row in groups)
    return dict(n=n, g=g, rational_rows=len(cols), pure=lower, mixed=mixed)


def group_check():
    run = vgg_index_runner()
    rows = []
    grouped = []
    for eta in range(1, 9):
        n = 1 << eta
        g, ids = run(eta)
        assert g == 3*(n+(-1)**eta) and len(ids) == n*n-1
        if 2 <= eta <= 5:
            grouped.append(grouped_at_zero(n, g, ids))
        if eta <= 4:
            used = run(eta, n)[1]
            rows.append(dict(eta=eta, default_g=g, custom_g=n, omitted=n*n-1-len(used),
                             missing_ids=sorted(set(range(n*n-1))-set(used))))
    for eta, g in ((2, 2), (5, 25)):
        for w in range(eta+1):
            ids = run(eta, g, w)[1]
            assert len(ids) == g*((4**eta-1)//g)
    return {"defaults_verified_through_eta":8, "custom":rows, "at_zero_w1":grouped,
            "ablation_missing":[15-len(run(2, 2)[1]), 1023-len(run(5, 25)[1])]}


S, F = "S", "F"
X = S, F


def app(t, *xs):
    for x in xs:
        t = t, x
    return t


def reducer(gate):
    @lru_cache(65536)
    def step(t):
        if type(t) is str:
            return None
        p, z = t
        if type(p) is tuple and type(p[0]) is tuple:
            (head, a), y = p
            if head == S:
                return ((a,z),(y,z))
            if head == F:
                if type(a) is str:
                    return y
                u, v = a
                exposed = type(u) is str or type(u[0]) is str
                if gate == "all" or (gate == "full" and exposed) or (gate == "X" and a == X):
                    return ((z,u),v)
        left = step(p)
        if left is not None:
            return (left,z)
        right = step(z)
        return None if right is None else (p,right)

    def normalize(t):
        for count in range(256):
            u = step(t)
            if u is None:
                return t, count
            t = u
        raise AssertionError("incomplete census")
    return normalize


@lru_cache(None)
def trees(n):
    if n == 1:
        return (X,)
    return tuple((l,r) for j in range(1,n) for l in trees(j) for r in trees(n-j))


def sf():
    full, small = reducer("full"), reducer("X")
    a = (X,X)
    b = (a,X)
    ef = app(a,b,b)
    es = app(ef,X,ef,(ef,ef))
    short_s = app(b,(b,b),X)
    short_f = (b,(b,(b,(X,b))))
    assert (full(ef),full(es)) == ((F,7),(S,23))
    assert (small(short_s),small(short_f)) == ((S,10),(F,15))
    bad = app(F,app(F,S,S,F),F,F)
    assert full(bad) == (F,2)
    assert reducer("all")(bad) == (app(F,app(F,S,S),F),1)
    k = F,F
    p, q = app(S,k,S), app(S,k,k)
    assert full(p)[1] == full(q)[1] == 0
    for inp in [S,F,p,q]:
        assert full((p,inp))[0] == full((q,inp))[0] == inp
    out = {}
    for label, run, stop in [("full",full,10), ("X_only",small,13)]:
        counts = []
        for n in range(1,stop+1):
            s = f = longest = 0
            for t in trees(n):
                nf, m = run(t)
                s += nf == S
                f += nf == F
                longest = max(longest,m)
            assert len(trees(n)) == comb(2*n-2,n-1)//n
            counts.append([n, len(trees(n)), s, f, longest])
        assert next(c[0] for c in counts if c[2]) == 10
        assert next(c[0] for c in counts if c[3]) == (8 if label == "full" else 13)
        out[label] = counts
    return {"columns":["copies", "trees", "NF_S", "NF_F", "max_steps"], "census":out,
            "source_steps_F_S":[7,23], "X_only_short_witness_steps_S_F":[10,15]}


def history():
    r = sy.Rational(3, 4)
    length = 5
    b = sy.zeros(length-1, length)
    for j in range(length-1):
        b[j,j], b[j,j+1] = -r, 1
    profile = sy.Matrix([r**j for j in range(length)])
    assert b*profile == sy.zeros(length-1, 1)
    z = sy.Symbol("z")
    modes = [1+r*r-2*r*sy.cos(sy.pi*j/length) for j in range(1, length)]
    assert sy.expand((b*b.T).charpoly(z).as_expr() - prod(z-a for a in modes)) == 0
    # Full open spin-1/2 chain including all excitation sectors
    lower = sy.Matrix([[0, 1], [0, 0]])
    ops = [sy.kronecker_product(sy.eye(2**j), lower, sy.eye(2**(length-1-j))) for j in range(length)]
    h = sy.zeros(2**length)
    for x, y in zip(ops, ops[1:]):
        h += (y-r*x).T*(y-r*x)
    assert h.rows - rank(h) == 2
    # ULS bond and cut identities
    sx = sy.Matrix([[0,1,0],[1,0,1],[0,1,0]])/sy.sqrt(2)
    syy = sy.Matrix([[0,-I,0],[I,0,-I],[0,I,0]])/sy.sqrt(2)
    sz = sy.diag(1, 0, -1)
    dot = sum((sy.kronecker_product(s, s) for s in (sx, syy, sz)), sy.zeros(9))
    swap = sy.Matrix(9, 9, lambda i,j: int(int(i)%3*3 + int(i)//3 == int(j)))
    assert dot + dot**2 == sy.eye(9) + swap
    charge = sy.kronecker_product(sy.diag(1, 1, -2)/3, sy.eye(3))
    comm = swap*charge-charge*swap
    double = charge*comm-comm*charge
    assert (double.T*double).is_diagonal() and max((double.T*double).diagonal()) == 1
    return {"length":length, "r":str(r), "open_qubit_nullity":2,
            "mirrored_pair_nullity":4, "BB_star_characteristic":str((b*b.T).charpoly(z).as_expr()),
            "ULS_bond_identity":True, "cut_double_commutator_norm":1}


def recurrence():
    for T, r in product((1, 2, 8, 32), (Q(0), Q(3,4), Q(99,100), Q(1))):
        acc = Q()
        for _ in range(T):
            acc = r*acc+1
        assert acc == ((1-r**T)/(1-r) if r != 1 else T)
    r = sy.Rational(3,4)
    q = sy.Matrix([0, 1])

    def attain(weights):
        norm = sy.sqrt(sum(x*x for x in weights))
        w = q
        keys = []
        for x in reversed(weights):
            t = x/norm
            perp = sy.Matrix([-w[1], w[0]])
            k = ((t*w + sy.sqrt(sy.simplify(w.dot(w)-t*t))*perp)/w.dot(w)).applyfunc(sy.simplify)
            assert sy.simplify(k.dot(k)) == 1 and sy.simplify(k.dot(w)-t) == 0
            w = (w-k*t).applyfunc(sy.simplify)
            keys.append(k)
        return keys[::-1], norm

    def read(keys, decay):
        row = sy.zeros(1,2)
        for k in keys:
            row = decay*row*(sy.eye(2)-k*k.T) + k.T
        return sy.simplify((row*q)[0])

    keys, norm = attain([r**j for j in (2,1,0)])
    assert sy.simplify(read(keys, r)-norm) == 0
    gate_keys, gate_norm = attain([1-r**j for j in (2,1,0)])
    assert sy.simplify(read(gate_keys, 1)-read(gate_keys, r)-gate_norm) == 0
    # Alternating rational key perturbation
    u = Q(1,100)
    c, s = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    runs = []
    for a in (Q(1,2), Q(99,100), Q(1)):
        x = y = Q()
        for t in range(1, 33):
            v = (-1)**t
            residual = v-a*(x*c+y*v*s)
            x, y = a*x+residual*c, a*y+residual*v*s
            assert y == s + 2*a*s*c*c*sum((a*(c*c-s*s))**j for j in range(t-1))
        runs.append(dict(r=str(a), T=32, key_s=str(s), output_approx=float(y),
                         derivative_at_zero=str(1+2*sum(a**j for j in range(1,32)))))
    w = [r**j+r**(31-j) for j in range(32)]
    top = sorted(sorted(range(32), key=w.__getitem__, reverse=True)[:4])
    assert top == [0, 1, 30, 31]
    assert max(range(32), key=lambda j:r**(31-j)) == 31
    return {"attained_value_gain":str(norm), "attained_gate_difference":str(gate_norm),
            "keys":runs, "two_read_top_four":top, "one_read_first_over_last":str(r**31)}


def chirality():
    # Convert *the exact P4 binary64 data* to dyadic rationals before all arithmetic.
    raw = np.random.default_rng(2027).standard_normal((12, 3))
    seeded = [tuple(Q(float(x)) for x in p) for p in raw]
    simple = [(0,0,0),(1,0,0),(0,2,0),(0,0,3)]

    def distances(points):
        return [sum((a-b)**2 for a,b in zip(x,y)) for x,y in combinations(points,2)]

    def det(rows):
        return sy.Matrix(rows).det()

    def volume(pts):
        return det([[a-b for a,b in zip(row,pts[0])] for row in pts[1:4]])

    def check(pts):
        mirror = [tuple(-x for x in p) for p in pts]
        left, right = distances(pts), distances(mirror)
        # Equal nonnegative squared distances imply equal lengths, hence every PSE numerator is zero.
        assert left == right and min(left)>0 and len(set(left)) == len(left)
        assert volume(pts) == -volume(mirror) != 0
        return {"pairs":len(left), "distinct":len(set(left)), "det":str(volume(pts)),
                "det_approx":float(volume(pts)), "PSE":0, "PS":1}
    assert round(float(det(seeded[:3])), 4) == -1.7459
    assert distances(simple) == [1,4,9,5,10,13]
    x,y,z = [sy.Matrix(a) for a in
             ([[0,1],[1,0]], [[0,-I],[I,0]], [[1,0],[0,-1]])]
    def encode(p):
        return (sy.eye(2)+p[0]*x+p[1]*y+p[2]*z)/2
    vectors = [sy.symbols(f"v{i}_0:3", real=True) for i in range(3)]
    triple = sy.trace(prod(map(encode,vectors), start=sy.eye(2)))
    assert sy.expand(4*sy.im(triple) - det(vectors)) == 0
    return {"P4":check(seeded), "origin_det":str(det(seeded[:3])),
            "integral":check(simple), "Pauli_identity":True}


def residual():
    # Enumerate every deterministic Boolean decoder on a constant and on one syntax bit.
    answers = (0, 1)
    best_B = max(sum(pred == y for y in answers) for pred in answers)
    best_C = max(sum(pred[i] == y for i,y in enumerate(answers))
                 for pred in product(answers, repeat=2))
    assert (best_B,best_C) == (1,2)
    return {"B_correct_of_2":best_B, "C_correct_of_2":best_C}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    data = {"A":orbit(), "VGG":group_check(), "history":history(), "B":recurrence(),
            "C":sf(), "residual":residual(), "orientation":chirality()}
    print(json.dumps(data, indent=2))
