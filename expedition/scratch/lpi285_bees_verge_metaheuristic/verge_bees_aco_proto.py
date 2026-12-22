#!/usr/bin/env python3
"""LPI-285 Verge-BeeACO prototype: Bees Algorithm x ACO x exact Verge oracle.

Stdlib only.  Every oracle / certificate check is exact int / Fraction.  Floats
occur ONLY inside sampling weights (pheromone, conductance), which the
certificate gate never sees (Theorem 1).

  python3 -I -B verge_bees_aco_proto.py --self-test
  python3 -I -B verge_bees_aco_proto.py --cross-check-verge /path/to/verge
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, gcd
import random
import sys

COUNTS = {}


def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def check(group, ok, msg):
    need(ok, group + " / " + msg)
    COUNTS[group] = COUNTS.get(group, 0) + 1


def is_exact(x):
    return type(x) in (int, Q)      # excludes bool and float


def seed_int(*parts):
    return int.from_bytes(sha256("|".join(map(str, parts)).encode()).digest()[:8], "big")


# ------------------------------------------------------------------ exact LA

def ldl_psd(M):
    """Exact LDL^T.  Returns [(d, ell)] with d>0 and sum d ell ell^T == M, or None."""
    n = len(M)
    R = [[Q(v) for v in row] for row in M]
    out = []
    for p in range(n):
        d = R[p][p]
        if d < 0 or (d == 0 and any(R[p][j] for j in range(p, n))):
            return None
        if d == 0:
            continue
        ell = [Q(0)] * p + [R[p][j] / d for j in range(p, n)]
        out.append((d, ell))
        for i in range(p, n):
            for j in range(p, n):
                R[i][j] -= d * ell[i] * ell[j]
    return out


def inertia(M):
    """(pos, neg, zero) by exact symmetric congruence with 2x2 hyperbolic pivots."""
    R = [[Q(v) for v in row] for row in M]
    rem, pos, neg = list(range(len(M))), 0, 0
    while rem:
        p = next((i for i in rem if R[i][i] != 0), None)
        if p is None:
            pr = next(((i, j) for i in rem for j in rem if i < j and R[i][j] != 0), None)
            if pr is None:
                return pos, neg, len(rem)
            i, j = pr
            for k in rem:           # row/col i += row/col j makes R[i][i] = 2 R_ij != 0
                R[i][k] += R[j][k]
            for k in rem:
                R[k][i] += R[k][j]
            p = i
        d = R[p][p]
        pos, neg = pos + (d > 0), neg + (d < 0)
        rem.remove(p)
        for i in rem:
            f = R[i][p] / d
            for j in rem:
                R[i][j] -= f * R[p][j]
    return pos, neg, 0


def sym4(G):
    """Elementary symmetric functions e1..e4 of the eigenvalues of a symmetric 4x4."""
    a, b, c, d = G[0]
    _, e, f, g = G[1]
    _, _, h, i = G[2]
    j = G[3][3]
    e1 = a + e + h + j
    e2 = (a*e - b*b) + (a*h - c*c) + (a*j - d*d) + (e*h - f*f) + (e*j - g*g) + (h*j - i*i)

    def m3(p, q, r, s, t, u):       # [[p,q,r],[q,s,t],[r,t,u]]
        return p*(s*u - t*t) - q*(q*u - t*r) + r*(q*t - s*r)
    e3 = m3(a, b, c, e, f, h) + m3(a, b, d, e, g, j) + m3(a, c, d, h, i, j) + m3(e, f, g, h, i, j)

    def d3(A):
        return (A[0]*(A[4]*A[8] - A[5]*A[7]) - A[1]*(A[3]*A[8] - A[5]*A[6])
                + A[2]*(A[3]*A[7] - A[4]*A[6]))
    e4 = (a*d3([e, f, g, f, h, i, g, i, j]) - b*d3([b, f, g, c, h, i, d, i, j])
          + c*d3([b, e, g, c, f, i, d, g, j]) - d*d3([b, e, f, c, f, h, d, g, i]))
    return e1, e2, e3, e4


def neg_from_sym(es):
    """Descartes on a real-rooted characteristic polynomial: exact negative index."""
    s = [1] + [v for v in es if v != 0]
    return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))


def bareiss_jordan(rows):
    """Fraction-free Gauss-Jordan on integer rows. Returns (pivot cols, rows, common pivot)."""
    A = [list(r) for r in rows]
    prev, r, piv = 1, 0, []
    ncol = len(A[0])
    for c in range(ncol):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pr = A[r]
        pv = pr[c]
        for i in range(len(A)):
            if i != r:
                ri = A[i]
                f = ri[c]
                if f:
                    A[i] = [(pv*x - f*y) // prev for x, y in zip(ri, pr)]
                elif pv != prev:
                    A[i] = [(pv*x) // prev for x in ri]
        prev = pv
        piv.append(c)
        r += 1
        if r == len(A):
            break
    return piv, A, prev


class PackedJordan:
    """Same fraction-free elimination with each integer row packed into one big int.

    Packing sum_j x_j 2^(W j) is Z-linear, so row operations and the exact Bareiss division
    act on all fields at once.  W exceeds twice the Hadamard bound, hence no field overlap."""

    def __init__(self, ncol, maxabs, nrow):
        m = min(ncol, nrow)
        had = (m*maxabs*maxabs)**m          # square of the Hadamard bound on every minor
        self.W = had.bit_length() + 4       # intermediate |pv*x - f*y| <= 2 * bound^2
        self.n = ncol
        self.half = 1 << (self.W-1)
        self.mask = (1 << self.W)-1
        self.bias = sum(self.half << (self.W*j) for j in range(ncol))

    def field(self, X, c):
        return (((X + self.bias) >> (self.W*c)) & self.mask) - self.half

    def run(self, packed):
        A, prev, r, piv = list(packed), 1, 0, []
        W, mask, half, bias, nr = self.W, self.mask, self.half, self.bias, len(packed)
        for c in range(self.n):
            sh = W*c
            col = [(((X + bias) >> sh) & mask) - half for X in A]
            p = next((i for i in range(r, nr) if col[i]), None)
            if p is None:
                continue
            A[r], A[p], col[r], col[p] = A[p], A[r], col[p], col[r]
            pr, pv = A[r], col[r]
            for i in range(nr):
                if i != r:
                    if col[i]:
                        A[i] = (pv*A[i] - col[i]*pr) // prev
                    elif pv != prev and A[i]:
                        A[i] = pv*A[i] // prev
            prev = pv
            piv.append(c)
            r += 1
            if r == nr:
                break
        return piv, A, prev


# ------------------------------------------------------------------ gate (Theorem 1)

ALLOWED_RULES = frozenset({"POLY_IDENTITY", "NONNEG_WEIGHT", "LINEAR_SYZYGY", "SUM_FREE_PARTITION",
                           "BLOCK_CERT"})


def di1_ok(steps):
    """DI-1: the inference footprint is recomputed from the steps, not self-declared."""
    return (isinstance(steps, list) and len(steps) > 0
            and all(isinstance(s, dict) and s.get("rule") in ALLOWED_RULES for s in steps))


def gate(problem, payload):
    """THE only way a certificate leaves the engine.

    Arguments are the immutable instance and the payload.  There is no
    parameter through which pheromone, site fitness or RNG state can enter."""
    return payload is not None and di1_ok(payload) and problem.verify(payload)


# ------------------------------------------------------------------ problems
# evaluate(x) -> (defect:int, blame:tuple[bool], closed:tuple[bool])
#   blame[i]  : exact oracle implicates component i in the current defect
#   closed[i] : component i lies in a separable sub-system that is exactly solved

class SOSRounding:
    """Suite A. Separable sextic p = sum_b p_b(x_b). Choose the 3 free Gram parameters of
    each 4x4 block on a rational grid so that the Gram matrix is PSD of rank <= 2, i.e.
    p_b is a sum of only 2 squares: exact zero of e3 on the PSD cone."""
    name, ordinal, certifiable = "A_SOS_PSD_rounding", True, True

    def __init__(self, seed, blocks=2, q=17):
        rng = random.Random(seed_int("A", seed))
        self.k, self.n, self.q = blocks, 3*blocks, [q]*(3*blocks)
        self.G0, self.step, self.poly, self.norm, self.planted = [], [], [], [], []
        for _ in range(blocks):
            while True:
                a = [2*rng.randint(-3, 3) for _ in range(4)]
                b = [2*rng.randint(-3, 3) for _ in range(4)]
                if a[3] and b[0] and any(a[i]*b[j] != a[j]*b[i] for i in range(4) for j in range(4)):
                    break
            Gs = [[a[i]*a[j] + b[i]*b[j] for j in range(4)] for i in range(4)]
            st = [rng.randint(1, 3) for _ in range(3)]
            ks = [rng.randint(3, q-4) for _ in range(3)]
            self.G0.append(self._shift(Gs, [-s*k for s, k in zip(st, ks)]))
            self.step.append(st)
            self.planted += ks
            self.poly.append([sum(Gs[i][t-i] for i in range(4) if 0 <= t-i < 4) for t in range(7)])
            tr = sum(Gs[i][i] for i in range(4))
            self.norm.append(max(1, tr**3 // 16))
        self.cache = {}

    @staticmethod
    def _shift(G, lam):
        G = [list(r) for r in G]
        l1, l2, l3 = lam
        G[0][2] += l1
        G[2][0] += l1
        G[1][1] -= 2*l1
        G[0][3] += l2
        G[3][0] += l2
        G[1][2] -= l2
        G[2][1] -= l2
        G[1][3] += l3
        G[3][1] += l3
        G[2][2] -= 2*l3
        return G

    def gram(self, b, ks):
        return self._shift(self.G0[b], [s*k for s, k in zip(self.step[b], ks)])

    def block_defect(self, b, ks):
        key = (b, ks)
        if key not in self.cache:
            es = sym4(self.gram(b, ks))
            neg = neg_from_sym(es)
            self.cache[key] = 0 if neg == 0 and es[2] == 0 else (
                1 + min(999, 1000*abs(es[2]) // self.norm[b]) + 400*neg)
        return self.cache[key]

    def evaluate(self, x):
        ds = [self.block_defect(b, tuple(x[3*b:3*b+3])) for b in range(self.k)]
        cl = tuple(d == 0 for d in ds for _ in range(3))
        return sum(ds), tuple(not c for c in cl), cl

    def certify(self, x):
        steps = []
        for b in range(self.k):
            sos = ldl_psd(self.gram(b, x[3*b:3*b+3]))
            if sos is None:
                return None
            steps.append({"rule": "NONNEG_WEIGHT", "block": b, "weights": [d for d, _ in sos]})
            steps.append({"rule": "POLY_IDENTITY", "block": b, "forms": [v for _, v in sos]})
        return steps

    def verify(self, steps):
        if len(steps) != 2*self.k:
            return False
        for b in range(self.k):
            w, f = steps[2*b], steps[2*b+1]
            if w["rule"] != "NONNEG_WEIGHT" or f["rule"] != "POLY_IDENTITY" or w["block"] != b or f["block"] != b:
                return False
            ws, fs = w["weights"], f["forms"]
            if len(ws) > 2 or len(ws) != len(fs) or not all(is_exact(d) and d > 0 for d in ws):
                return False
            if not all(len(v) == 4 and all(map(is_exact, v)) for v in fs):
                return False
            for t in range(7):      # expand from scratch, never via the Gram matrix
                if sum(d*v[i]*v[t-i] for d, v in zip(ws, fs) for i in range(4) if 0 <= t-i < 4) != self.poly[b][t]:
                    return False
        return True


class SyzygyPivot:
    """Suite B. Pick one column per slot; maximise exact nullity.  True blocks: 4 columns
    in a plane (nullity 2, weight-3 syzygies).  Decoys: 2^4 choices spanning a 3-space
    (nullity 1, denser weight-4 syzygy) from which no single swap improves."""
    name, ordinal, certifiable = "B_RREF_syzygy", False, True

    def __init__(self, seed, blocks=4, q=5):
        rng = random.Random(seed_int("B", seed))
        n = 4*blocks
        self.k, self.n, self.q, self.rows = blocks, n, [q]*n, n
        cols = {}
        order = list(range(n))
        rng.shuffle(order)
        self.planted = [0]*n

        def vec():
            return [rng.randint(-2, 2) for _ in range(n)]

        def mix(basis):
            while True:
                c = [rng.randint(-2, 2) for _ in basis]
                if all(c):
                    return [sum(a*v[i] for a, v in zip(c, basis)) for i in range(n)]
        for b in range(blocks):
            slots = order[4*b:4*b+4]
            plane, space = [vec(), vec()], [vec(), vec(), vec()]
            coef = rng.sample([(1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1)], 4)
            for t, s in enumerate(slots):
                true = [coef[t][0]*u + coef[t][1]*v for u, v in zip(*plane)]
                opts = [true, mix(space), mix(space)] + [vec() for _ in range(q-3)]
                perm = list(range(q))
                rng.shuffle(perm)
                for lab, o in zip(perm, opts):
                    cols[s, lab] = o
                self.planted[s] = perm[0]
        self.cols = cols
        self.target = 2*blocks
        self.pj = PackedJordan(n, max(abs(v) for c in cols.values() for v in c), n)
        # packed[i, c][r]: contribution of slot i, choice c to packed row r
        self.packed = {(i, c): [v << (self.pj.W*i) for v in col] for (i, c), col in cols.items()}

    def evaluate(self, x):
        piv, A, _ = self.pj.run([sum(t) for t in zip(*[self.packed[i, c] for i, c in enumerate(x)])])
        n, field = self.n, self.pj.field
        free = [c for c in range(n) if c not in piv]
        comp = list(range(n))       # matroid components from fundamental circuits
        for f in free:
            hit = {comp[f]} | {comp[p] for r, p in enumerate(piv) if field(A[r], f)}
            lo = min(hit)
            comp = [lo if c in hit else c for c in comp]
        nul = {}
        for f in free:
            nul[comp[f]] = nul.get(comp[f], 0) + 1
        closed = tuple(nul.get(c, 0)*2 >= comp.count(c) for c in comp)
        return max(0, self.target - len(free)), tuple(not c for c in closed), closed

    def certify(self, x):
        sel = [self.cols[i, c] for i, c in enumerate(x)]
        piv, A, den = bareiss_jordan(list(zip(*sel)))
        steps = []
        for f in range(self.n):
            if f in piv:
                continue
            v = [0]*self.n
            v[f] = den
            for r, p in enumerate(piv):
                v[p] = -A[r][f]
            g = gcd(*v)
            steps.append({"rule": "LINEAR_SYZYGY", "x": tuple(x), "v": [t//g for t in v]})
        return steps

    def verify(self, steps):
        if len(steps) < self.target or any(s["rule"] != "LINEAR_SYZYGY" for s in steps):
            return False
        x = steps[0]["x"]
        if len(x) != self.n or not all(type(c) is int and 0 <= c < q for c, q in zip(x, self.q)):
            return False
        for s in steps:
            v = s["v"]
            if s["x"] != x or len(v) != self.n or not all(map(is_exact, v)):
                return False
            if not 0 < sum(1 for t in v if t) <= 3:
                return False
            if any(sum(v[i]*self.cols[i, x[i]][r] for i in range(self.n)) for r in range(self.rows)):
                return False
        den = 1
        for s in steps:
            for t in s["v"]:
                den = den*Q(t).denominator // gcd(den, Q(t).denominator)
        return len(bareiss_jordan([[int(t*den) for t in s["v"]] for s in steps])[0]) == len(steps)


class SchurQuotient:
    """Suite C (not planted). 4-colour {1..N} with sum-free classes: the translation
    quotient of a triangle-free 4-edge-colouring of K_{N+1}.  S_4 colour symmetry."""
    name, ordinal, certifiable = "C_Schur_quotient", False, True

    def __init__(self, seed, N=32, q=4):
        self.n, self.q, self.colours = N, [q]*N, q
        self.triples = [(a-1, b-1, a+b-1) for a in range(1, N+1) for b in range(a, N+1-a)]

    def evaluate(self, x):
        bad = [t for t in self.triples if x[t[0]] == x[t[1]] == x[t[2]]]
        bl = [False]*self.n
        for t in bad:
            for i in t:
                bl[i] = True
        return len(bad), tuple(bl), (False,)*self.n

    def canon(self, x):
        m = {}
        return tuple(m.setdefault(c, len(m)) for c in x)

    def certify(self, x):
        return [{"rule": "SUM_FREE_PARTITION", "classes": [[i+1 for i, c in enumerate(x) if c == k]
                                                            for k in range(self.colours)]}]

    def verify(self, steps):
        if len(steps) != 1 or steps[0]["rule"] != "SUM_FREE_PARTITION":
            return False
        cl = steps[0]["classes"]
        if len(cl) > self.colours or not all(type(v) is int for c in cl for v in c):
            return False
        if sorted(v for c in cl for v in c) != list(range(1, self.n+1)):
            return False
        col = {v: k for k, c in enumerate(cl) for v in c}
        # Independent route: every triangle of K_{N+1}, colour(i,j) = class(|i-j|).
        return all(not (col[j-i] == col[k-j] == col[k-i]) for i in range(self.n+1)
                   for j in range(i+1, self.n+1) for k in range(j+1, self.n+1))


class ScrambledNull:
    """Suite D. Suite C evaluated at a keyed pseudorandom image of x: identical marginal
    defect law under uniform sampling, zero neighbourhood or component structure."""
    name, ordinal, certifiable = "D_scrambled_null", False, False

    def __init__(self, seed):
        self.base = SchurQuotient(seed)
        self.n, self.q, self.key = self.base.n, self.base.q, b"D%d|" % seed

    def evaluate(self, x):
        h = sha256(self.key + bytes(x)).digest()
        return self.base.evaluate(tuple((h[i >> 2] >> (2*(i & 3))) & 3 for i in range(self.n)))

    def certify(self, x):
        return None

    def verify(self, steps):
        return False


def theta(s):
    """Largest t with P(Bin(s,1/2) >= t) >= 1/s."""
    t = s
    while Q(sum(comb(s, j) for j in range(t, s+1)), 2**s) < Q(1, s):
        t -= 1
    return t


def trap_d(w, s, th):
    return 0 if w == s else (s+1-w if w >= th else 2+w)


class TrapBlocks:
    """Theorem 2 family G(K,s): K concatenated 2-basin traps on hidden s-bit targets."""
    name, ordinal, certifiable = "T_trap_blocks", False, True

    def __init__(self, seed, K, s):
        rng = random.Random(seed_int("T", seed, K, s))
        self.k, self.s, self.n, self.q, self.th = K, s, K*s, [2]*(K*s), theta(s)
        self.planted = [rng.randint(0, 1) for _ in range(self.n)]

    def ds(self, x):
        s = self.s
        return [trap_d(sum(x[i] == self.planted[i] for i in range(b*s, b*s+s)), s, self.th)
                for b in range(self.k)]

    def evaluate(self, x):
        ds = self.ds(x)
        cl = tuple(d == 0 for d in ds for _ in range(self.s))
        return sum(ds), tuple(not c for c in cl), cl

    def matrix(self, x, b):
        """Congruence encoding: negative index of this symmetric matrix is exactly d_b(x)."""
        d, m = self.ds(x)[b], self.s+1
        L = [[1 if i == j else ((i*j + b) % 3 - 1 if j < i else 0) for j in range(m)] for i in range(m)]
        sg = [-1]*d + [1]*(m-d)
        return [[sum(L[i][k]*sg[k]*L[j][k] for k in range(m)) for j in range(m)] for i in range(m)]

    def certify(self, x):
        return [{"rule": "BLOCK_CERT", "x": tuple(x)}]

    def verify(self, steps):
        if len(steps) != 1 or steps[0]["rule"] != "BLOCK_CERT" or len(steps[0]["x"]) != self.n:
            return False
        x = steps[0]["x"]
        return (all(type(c) is int for c in x)
                and all(ldl_psd(self.matrix(x, b)) is not None for b in range(self.k)))


# ------------------------------------------------------------------ budgeted run

class Stop(Exception):
    pass


class Run:
    """Charges one unit per evaluate() call for every solver alike (repeats included)."""

    def __init__(self, problem, budget, rng):
        self.p, self.budget, self.rng = problem, budget, rng
        self.used, self.best, self.best_x, self.cert, self.hit, self.blocked = 0, None, None, None, None, 0
        self.memo = {}

    def __call__(self, x):
        if self.used >= self.budget:
            raise Stop
        x = tuple(x)
        self.used += 1
        r = self.memo.get(x)
        if r is None:
            r = self.memo[x] = self.p.evaluate(x)
        d = r[0]
        if self.best is None or d < self.best:
            self.best, self.best_x = d, x
        if d == 0 and self.p.certifiable:
            c = self.p.certify(x)
            if gate(self.p, c):
                self.cert, self.hit = c, self.used
                raise Stop
            self.blocked += 1       # guidance claimed success, the exact gate refused
        return r

    def uniform(self):
        return [self.rng.randrange(q) for q in self.p.q]


def pick(rng, w):
    r = rng.random()*sum(w)
    for i, v in enumerate(w):
        r -= v
        if r < 0:
            return i
    return len(w)-1


# ------------------------------------------------------------------ solvers

PRM = dict(e=1, m=3, ns=6, nep=8, nsp=4, alpha=0.8, stlim=10,      # Bees (shared with braid)
           ants=10, rho=0.1,                                      # ACO  (rho shared with braid)
           rho_anti=0.3, mix=0.1, mu=0.1)


def random_uniform(run, prm):
    while True:
        run(run.uniform())


def verge_greedy_local(run, prm):
    """First-improvement descent over oracle-blamed single swaps; short neutral walks;
    uniform restart at a swept local optimum."""
    P, rng = run.p, run.rng
    while True:
        x = run.uniform()
        d, blame, _ = run(x)
        neutral = 0
        while True:
            mv = [(i, c) for i in range(P.n) if blame[i] for c in range(P.q[i]) if c != x[i]]
            rng.shuffle(mv)
            flat, moved = None, False
            for i, c in mv:
                y = list(x)
                y[i] = c
                r = run(y)
                if r[0] < d:
                    x, d, blame, moved, neutral = y, r[0], r[1], True, 0
                    break
                if r[0] == d and flat is None:
                    flat = (y, r)
            if not moved:
                if flat is None or neutral >= 5:
                    break
                neutral += 1
                x, blame = flat[0], flat[1][1]


def clampnorm(row, lo):
    row = [max(v, lo) for v in row]
    s = sum(row)
    return [v/s for v in row]


def hcf(tau, x, rho, lo):
    """HCF step tau <- (1-rho) tau + rho e_x with MMAS lower clamp, per component."""
    for i, c in enumerate(x):
        r = rho[i] if isinstance(rho, list) else rho
        if r > 0:
            row = [(1-r)*v for v in tau[i]]
            row[c] += r
            tau[i] = clampnorm(row, lo[i])


def fresh_tau(P):
    return [[1.0/q]*q for q in P.q], [1.0/(P.n*q) for q in P.q]


def aco_mmas_hcf(run, prm, restart=False):
    P, rng = run.p, run.rng
    tau, lo = fresh_tau(P)
    gb, since, it = None, 0, 0
    while True:
        ib = None
        for _ in range(prm["ants"]):
            x = [pick(rng, t) for t in tau]
            d = run(x)[0]
            if ib is None or d < ib[0]:
                ib = (d, x)
        it += 1
        since += 1
        if gb is None or ib[0] < gb[0]:
            gb, since = ib, 0
        hcf(tau, gb[1] if it % 3 == 0 else ib[1], prm["rho"], lo)
        if restart and since > 30:
            tau, lo = fresh_tau(P)
            gb, since = None, 0


def series_parallel_flow(g):
    """Unit current through a chain of parallel bundles: Q_ic = g_ic / sum_c g_ic."""
    out = []
    for row in g:
        s = sum(row)
        out.append([v/s for v in row])
    return out


def aco_physarum(run, prm):
    """Physarum: dD = mu(|Q| - D), g = D/L, L = 1 + EMA of relative defect seen on the edge."""
    P, rng = run.p, run.rng
    D, lo = fresh_tau(P)
    L = [[1.0]*q for q in P.q]
    ref = None
    while True:
        flow = series_parallel_flow([[d/(ln**4) for d, ln in zip(a, b)] for a, b in zip(D, L)])
        flow = [clampnorm(f, l) for f, l in zip(flow, lo)]
        for _ in range(prm["ants"]):
            x = [pick(rng, f) for f in flow]
            d = run(x)[0]
            ref = d if ref is None else 0.95*ref + 0.05*d
            rel = d/(ref + 1e-9)
            for i, c in enumerate(x):
                L[i][c] = 0.9*L[i][c] + 0.1*(0.5 + min(rel, 3.0)/2)
        for i, f in enumerate(flow):
            D[i] = [(1-prm["mu"])*a + prm["mu"]*b for a, b in zip(D[i], f)]


def bees_engine(run, prm, abandon=True, shrink=True, pher=False, anti=False, oracle=False, poison=None):
    """One engine; the canonical Bees Algorithm is all braid flags off.

    pher   : HCF component pheromone; tau-guided scouts and foragers; an abandoned site is
             redeployed keeping exactly-closed components (partial restart of Theorem 2)
    anti   : on abandonment push tau off the dead centre's blamed components + tabu archive
    oracle : blame-directed foraging, S_q canonical centres, exact 1-swap-optimality abandonment
    """
    P, rng = run.p, run.rng
    n = P.n
    ngh0 = float(max(2, n//4))
    tau, lo = fresh_tau(P)
    archive = set()
    canon = P.canon if oracle and hasattr(P, "canon") else None

    def scout(guided):
        for _ in range(20):
            x = [pick(rng, t) for t in tau] if guided else run.uniform()
            if tuple(x) not in archive:
                break
        return x

    def site(x):
        if canon:
            x = canon(x)
        d, bl, cl = run(x)
        return dict(x=list(x), d=d, bl=bl, cl=cl, ngh=ngh0, stag=0, tried=set(), dead=False)

    def options(s, i):
        q, c = P.q[i], s["x"][i]
        if P.ordinal:
            w = max(1, int(q*s["ngh"]/(2*ngh0)))
            return [v for v in range(max(0, c-w), min(q, c+w+1)) if v != c]
        return [v for v in range(q) if v != c]

    def forage(s):
        pos = [i for i in range(n) if s["bl"][i]] if oracle else list(range(n))
        if not pos or (oracle and rng.random() < prm["mix"]):
            pos = list(range(n))
        r = min(len(pos), rng.randint(1, max(1, int(s["ngh"]))))
        y = list(s["x"])
        if r == 1 and oracle:       # untried exact single swaps only
            left = [(i, v) for i in pos for v in options(s, i) if (i, v) not in s["tried"]]
            if not left:
                if len(pos) < n or all(s["bl"]):
                    s["dead"] = True
                r = min(2, len(pos))
            else:
                w = [tau[i][v] for i, v in left] if pher and rng.random() > prm["mix"] else [1]*len(left)
                i, v = left[pick(rng, w)]
                s["tried"].add((i, v))
                y[i] = v
                return y
        for i in rng.sample(pos, r):
            op = options(s, i)
            y[i] = op[pick(rng, [tau[i][v] for v in op])] if pher and rng.random() > prm["mix"] else rng.choice(op)
        return y

    sites = [site(scout(False)) for _ in range(prm["m"])]
    while True:
        sites.sort(key=lambda s: s["d"])
        for rank, s in enumerate(sites):
            best = None
            for _ in range(prm["nep"] if rank < prm["e"] else prm["nsp"]):
                y = forage(s)
                r = run(y)
                if best is None or r[0] < best[1][0]:
                    best = (y, r)
            better = best[1][0] < s["d"]
            if best[1][0] <= s["d"]:
                y = best[0]
                s.update(d=best[1][0], bl=best[1][1], cl=best[1][2], tried=set(), dead=False)
                s["x"] = list(canon(y)) if canon else y     # blame/closed are colour-invariant
            s["stag"] = 0 if better else s["stag"]+1
            if shrink:
                s["ngh"] = max(1.0, prm["alpha"]*s["ngh"])
        if pher:
            top = min(sites, key=lambda s: s["d"])
            hcf(tau, top["x"], [prm["rho"]*(0.25 if b else 1.0) for b in top["bl"]] if oracle else prm["rho"], lo)
        if poison:
            poison(tau, rng)
        new = [site(scout(pher and j % 2 == 0)) for j in range(prm["ns"]-prm["m"])]
        new.sort(key=lambda s: s["d"])
        for k, s in enumerate(sites):
            if abandon and (s["stag"] >= prm["stlim"] or s["dead"]):
                if anti:
                    archive.add(tuple(s["x"]))
                    for i, c in enumerate(s["x"]):
                        if s["bl"][i] or not oracle:
                            row = list(tau[i])
                            row[c] *= 1-prm["rho_anti"]
                            tau[i] = clampnorm(row, lo[i])
                if pher and oracle and any(s["cl"]):
                    x = scout(True)
                    sites[k] = site([a if c else b for a, b, c in zip(s["x"], x, s["cl"])])
                elif new:
                    sites[k] = new.pop(0)
                else:
                    sites[k] = site(scout(pher))
        if new:
            w = max(range(len(sites)), key=lambda k: sites[k]["d"])
            if new[0]["d"] < sites[w]["d"]:
                sites[w] = new[0]


def _bees(**kw):
    return lambda run, prm: bees_engine(run, prm, **kw)


FULL = dict(pher=True, anti=True, oracle=True)
SOLVERS = {
    "random_uniform": random_uniform,
    "verge_greedy_local": verge_greedy_local,
    "aco_mmas_hcf": aco_mmas_hcf,
    "aco_physarum": aco_physarum,
    "bees_canonical": _bees(),
    "bees_no_abandon": _bees(abandon=False),
    "bees_no_shrink": _bees(shrink=False),
    "verge_bee_aco_full": _bees(**FULL),
    "verge_bee_aco_no_antipher": _bees(**{**FULL, "anti": False}),
}
# Supplementary: needed to attribute the braid's behaviour to individual operators.
SUPPLEMENT = {
    "braid_no_pheromone": _bees(oracle=True),
    "braid_no_oracle_coupling": _bees(pher=True, anti=True),
    "braid_no_abandon": _bees(abandon=False, **FULL),
    "braid_no_shrink": _bees(shrink=False, **FULL),
    "aco_mmas_restart": lambda run, prm: aco_mmas_hcf(run, prm, restart=True),
}


def solve(problem, solver, budget, seed, prm=None):
    fn = solver if callable(solver) else (SOLVERS.get(solver) or SUPPLEMENT[solver])
    run = Run(problem, budget, random.Random(seed))
    try:
        fn(run, {**PRM, **(prm or {})})
    except Stop:
        pass
    return run


# ------------------------------------------------------------------ Theorem 2, exact

def bin_half(s):
    return [Q(comb(s, w), 2**s) for w in range(s+1)]


def epoch(s, L):
    """Radius-1 elitist site with stagnation limit L on one trap block.
    Returns per-weight (expected evals to success-or-abandon, success probability)."""
    th = theta(s)
    c, u = [None]*(s+1), [None]*(s+1)
    c[s], u[s] = Q(0), Q(1)
    for w in range(s-1, th-1, -1):
        p = Q(s-w, s)
        miss = (1-p)**L
        c[w], u[w] = (1-miss)/p + (1-miss)*c[w+1], (1-miss)*u[w+1]
    c[0], u[0] = Q(L), Q(0)
    for w in range(1, th):
        if w < th-1:
            p = Q(w, s)
            miss = (1-p)**L
            c[w], u[w] = (1-miss)/p + (1-miss)*c[w-1], Q(0)
        else:                       # every flip improves: up with (s-w)/s, down with w/s
            up = Q(s-w, s)
            c[w] = 1 + up*c[w+1] + (1-up)*c[w-1]
            u[w] = up*u[w+1] + (1-up)*u[w-1]
    return c, u


def block_time(s, L):
    c, u = epoch(s, L)
    mu = bin_half(s)
    return (1 + sum(a*b for a, b in zip(mu, c))) / sum(a*b for a, b in zip(mu, u))


def combined_time(K, s, L):
    return K*(block_time(s, L)-1) + 1


def mutate_law(n, w, p1):
    """P(new weight) when set bits stay set w.p. 1-p1 and clear bits get set w.p. p1."""
    out = [Q(0)]*(n+1)
    for i in range(w+1):            # ones lost
        a = comb(w, i)*p1**i*(1-p1)**(w-i)
        for j in range(n-w+1):      # ones gained
            out[w-i+j] += a*comb(n-w, j)*p1**j*(1-p1)**(n-w-j)
    return out


def aco_chain(n):
    """Exact expected evaluations, best-so-far HCF-MMAS, rho=1, clamp 1/n, K=1."""
    th = theta(n)
    d = [trap_d(w, n, th) for w in range(n+1)]
    h = [None]*(n+1)
    for w in sorted(range(n+1), key=lambda w: d[w]):
        if d[w] == 0:
            h[w] = Q(0)
            continue
        law = mutate_law(n, w, Q(1, n))
        good = [v for v in range(n+1) if d[v] < d[w]]
        h[w] = (1 + sum(law[v]*h[v] for v in good)) / sum(law[v] for v in good)
    return 1 + sum(a*b for a, b in zip(bin_half(n), h)), h


def aco_lower(n, rho):
    """Valid for every fixed 1/n <= rho <= 1 (one ant): 2^-n (1-eps) n^n."""
    x = (1-rho)**n
    eps = Q(1, 2**n)*x/(1-x)
    return Q(1, 2**n)*(1-eps)*n**n, eps


# ------------------------------------------------------------------ self-test

def test_exact_kernels():
    g = "K exact kernels"
    rng = random.Random(1)
    for _ in range(150):
        M = [[0]*4 for _ in range(4)]
        for i in range(4):
            for j in range(i, 4):
                M[i][j] = M[j][i] = rng.randint(-3, 3)
        if rng.random() < .5:       # Gram matrices, so the PSD branch and low rank are exercised
            r = rng.randint(1, 4)
            V = [[rng.randint(-2, 2) for _ in range(4)] for _ in range(r)]
            M = [[sum(v[i]*v[j] for v in V) for j in range(4)] for i in range(4)]
        es = sym4(M)
        pos, neg, zer = inertia(M)
        check(g, neg_from_sym(es) == neg, "Descartes index equals congruence index")
        check(g, (es[2] == 0 and neg == 0) == (neg == 0 and pos <= 2), "e3 rank criterion")
        sos = ldl_psd(M)
        check(g, (sos is not None) == (neg == 0), "LDL decides PSD")
        if sos is not None:
            check(g, len(sos) == pos and all(sum(d*v[i]*v[j] for d, v in sos) == M[i][j]
                  for i in range(4) for j in range(4)), "LDL reconstruction")
    for _ in range(40):
        A = [[rng.randint(-2, 2) for _ in range(6)] for _ in range(5)]
        piv, R, den = bareiss_jordan(A)
        for f in [c for c in range(6) if c not in piv]:
            v = [0]*6
            v[f] = den
            for r, p in enumerate(piv):
                v[p] = -R[r][f]
            check(g, all(sum(a*b for a, b in zip(row, v)) == 0 for row in A), "nullspace vector")
    for seed in range(12):
        P = SyzygyPivot(seed)
        xs = [P.planted] + [[rng.randrange(q) for q in P.q] for _ in range(3)]
        for x in xs:
            rows = list(zip(*[P.cols[i, c] for i, c in enumerate(x)]))
            piv, R, den = bareiss_jordan(rows)
            piv2, R2, den2 = P.pj.run([sum(t) for t in zip(*[P.packed[i, c] for i, c in enumerate(x)])])
            check(g, piv == piv2 and den == den2 and R == [[P.pj.field(r, c) for c in range(P.n)] for r in R2],
                  "packed elimination is identical to plain Bareiss-Jordan")
    # Physarum closed form = exact Kirchhoff solution on a chain of parallel bundles.
    gs = [[Q(1), Q(2), Q(5)], [Q(3), Q(1, 2)], [Q(7), Q(1), Q(1), Q(2)]]
    fl = series_parallel_flow(gs)
    for row, f in zip(gs, fl):
        drop = {a/b for a, b in zip(f, row)}
        check(g, sum(f) == 1 and len(drop) == 1, "KCL and equal potential drop")


def small_problems(seed):
    return [SOSRounding(seed, blocks=1, q=9), SyzygyPivot(seed, blocks=1, q=4),
            SchurQuotient(seed, N=11, q=3), TrapBlocks(seed, 2, 5)]


class Liar:
    """Guidance oracle that falsely reports defect 0 on a third of all inputs."""
    certifiable = True

    def __init__(self, base):
        self.b, self.n, self.q, self.ordinal, self.name = base, base.n, base.q, base.ordinal, base.name

    def evaluate(self, x):
        r = self.b.evaluate(x)
        return (0,)+r[1:] if sha256(bytes(x)).digest()[0] % 3 == 0 else r

    def certify(self, x):
        return self.b.certify(x)

    def verify(self, steps):
        return self.b.verify(steps)


def test_theorem1():
    g = "T1 soundness"
    rng = random.Random(2)
    # (i) guidance zero <=> gate accepts, exhaustively or on samples plus the planted point.
    for P in [SOSRounding(5, blocks=1, q=9), SyzygyPivot(5, blocks=1, q=4), SchurQuotient(5, N=7, q=3),
              TrapBlocks(5, 2, 4)]:
        size = 1
        for q in P.q:
            size *= q
        need(size <= 5000, "exhaustive domain")
        hits = 0
        for code in range(size):
            x, t = [], code
            for q in P.q:
                x.append(t % q)
                t //= q
            ok = gate(P, P.certify(x))
            check(g, (P.evaluate(tuple(x))[0] == 0) == ok, "guidance zero iff gate accepts")
            hits += ok
        check(g, hits >= 1, "instance is feasible")
    for seed in range(4):
        for P in (SOSRounding(seed), SyzygyPivot(seed)):
            check(g, P.evaluate(tuple(P.planted))[0] == 0 and gate(P, P.certify(P.planted)), "planted point")
            for _ in range(25):
                x = tuple(rng.randrange(q) for q in P.q)
                check(g, (P.evaluate(x)[0] == 0) == gate(P, P.certify(x)), "sampled equivalence")

    # (ii) non-interference: poisoned pheromone and lying guidance never leak.
    def poison(tau, r):
        for row in tau:
            for c in range(len(row)):
                row[c] = r.choice([0.0, 1e300, 1e-300, 1.0])
            row[0] += 1e-9
    blocked = 0
    for seed in range(3):
        for P in small_problems(seed):
            for name in list(SOLVERS) + list(SUPPLEMENT):
                r = solve(P, name, 400, seed)
                check(g, (r.cert is None) or gate(P, r.cert), "returned certificate re-verifies")
                check(g, r.used <= 400, "budget respected")
            for fn in (lambda run, prm: bees_engine(run, prm, poison=poison, **FULL), SOLVERS["verge_bee_aco_full"]):
                r = solve(Liar(P), fn, 300, seed)
                blocked += r.blocked
                check(g, r.cert is None or gate(P, r.cert), "liar cannot leak")
    check(g, blocked > 0, "gate actually refused false claims")


def test_tamper():
    g = "X tamper rejection"
    A, B = SOSRounding(3), SyzygyPivot(3)
    ca, cb = A.certify(A.planted), B.certify(B.planted)
    C = SchurQuotient(0, N=13, q=3)
    good = [[1, 4, 10, 13], [2, 3, 11, 12], [5, 6, 7, 8, 9]]
    cc = [{"rule": "SUM_FREE_PARTITION", "classes": good}]
    T = TrapBlocks(3, 2, 5)
    ct = T.certify(T.planted)
    for P, c in ((A, ca), (B, cb), (C, cc), (T, ct)):
        check(g, gate(P, c), "clean certificate accepted")
        check(g, not gate(P, c + [{"rule": "CLASSICAL_CHOICE"}]), "DI-1 inflation")
        check(g, not gate(P, []) and not gate(P, None), "empty certificate")
    w = [dict(s) for s in ca]
    w[0]["weights"] = [float(d) for d in w[0]["weights"]]
    check(g, not gate(A, w), "float weights")
    w = [dict(s) for s in ca]
    w[0]["weights"] = [w[0]["weights"][0] + Q(1, 10**12)] + w[0]["weights"][1:]
    check(g, not gate(A, w), "1e-12 perturbation")
    w = [dict(s) for s in ca]
    w[0]["weights"] = [-w[0]["weights"][0]] + w[0]["weights"][1:]
    check(g, not gate(A, w), "negative square weight")
    # An honest but higher-rank SOS of the same polynomial is not a minimal-support witness.
    ks = list(A.planted[:3])
    found = False
    for i in range(3):
        for dlt in (-1, 1):
            t = list(ks)
            t[i] += dlt
            s = ldl_psd(A.gram(0, t))
            if s is not None and len(s) > 2:
                w = [{"rule": "NONNEG_WEIGHT", "block": 0, "weights": [d for d, _ in s]},
                     {"rule": "POLY_IDENTITY", "block": 0, "forms": [v for _, v in s]}] + ca[2:]
                found = True
                check(g, not gate(A, w), "rank-3+ certificate rejected")
    COUNTS["X rank-3 tamper instance available"] = int(found)
    check(g, not gate(B, cb[:-1]), "missing syzygy")
    check(g, not gate(B, cb[:-1] + [cb[0]]), "duplicated syzygy")
    w = [dict(s) for s in cb]
    w[0]["v"] = [v + (i == 0) for i, v in enumerate(w[0]["v"])]
    check(g, not gate(B, w), "perturbed syzygy")
    check(g, not gate(C, [{"rule": "SUM_FREE_PARTITION", "classes": [good[0][:-1], good[1] + [13], good[2]]}]),
          "moved element")
    check(g, not gate(C, [{"rule": "SUM_FREE_PARTITION", "classes": [good[0][:-1], good[1], good[2]]}]),
          "dropped element")
    w = list(T.planted)
    w[0] ^= 1
    check(g, not gate(T, T.certify(w)), "one flipped trap bit")


def test_theorem2():
    g = "T2 landscape"
    for s in range(4, 41):
        th = theta(s)
        mu = bin_half(s)
        check(g, 2*th > s and sum(mu[th:]) >= Q(1, s), "theta > s/2 and basin volume >= 1/s")
        check(g, trap_d(th, s, th) < trap_d(th-1, s, th) and trap_d(0, s, th) == 2
              and [w for w in range(s+1) if trap_d(w, s, th) < 2] == [s], "lock-in geometry")
    T = TrapBlocks(9, 2, 4)
    for code in range(256):
        x = [(code >> i) & 1 for i in range(8)]
        ds = T.ds(x)
        check(g, all(inertia(T.matrix(x, b))[1] == ds[b] for b in range(2)), "LDL negative index = defect")

    g = "T2a ACO lock-in"
    aco = {}
    for n in range(4, 15):
        e, h = aco_chain(n)
        aco[n] = e
        check(g, h[0] == n**n, "locked hitting time is exactly n^n")
        for rho in (Q(1), Q(1, 2), Q(1, 10), Q(1, n)):
            if rho < Q(1, n):
                continue
            lb, eps = aco_lower(n, rho)
            check(g, eps <= Q(1, 2**n) and lb >= (1-Q(1, 2**n))*Q(n, 2)**n, "general-rho bound")
            if rho == 1:
                check(g, e >= lb, "exact chain respects the bound")
    for n in (4, 5):                # lumping check against the full 2^n chain
        for w in range(n+1):
            x0, law = (1 << w)-1, [Q(0)]*(n+1)
            for y in range(1 << n):
                k = bin(x0 ^ y).count("1")
                law[bin(y).count("1")] += Q(1, n)**k*(1-Q(1, n))**(n-k)
            check(g, law == mutate_law(n, w, Q(1, n)), "weight lumping")

    g = "T2b Bees whole-site restart"
    for s in (5, 6, 8):
        th, mu = theta(s), bin_half(s)
        bbar = sum(mu[th-1:])
        # Exhaustive: from weight < theta-1 no non-worsening single flip ever raises the weight.
        for w in range(0, th-1):
            check(g, trap_d(w+1, s, th) > trap_d(w, s, th), "trap side is absorbing")
        for K in (1, 2, 4, 8, 16, 32):
            _, u = epoch(s, 2*s)
            check(g, sum(a*b for a, b in zip(mu, u)) <= bbar < 1, "epoch success <= betabar")
            check(g, K == 1 or (bbar**-K-1)/2 > (bbar**-(K//2)-1)/2, "lower bound grows")

    g = "T2c Verge-BeeACO polynomial"
    for s in range(4, 33):
        L = 2*s
        c, u = epoch(s, L)
        mu, th = bin_half(s), theta(s)
        E = block_time(s, L)
        check(g, all(v >= Q(5, 6) for v in u[th:]), "in-basin success >= 5/6")
        check(g, max(c) <= L*(s+1), "epoch length bound")
        check(g, E <= Q(6, 5)*s*(2*s*s+2*s+1), "per-block cubic bound")
        for K in (1, 2, 8, 64):
            check(g, combined_time(K, s, L) <= K*Q(6, 5)*s*(2*s*s+2*s+1), "K-block bound")
    for s in (4, 5):                # harmonic equations on the full (bitstring, stagnation) chain
        L, th = 2*s, theta(s)
        E = block_time(s, L)
        c, u = epoch(s, L)

        def val(w, st):             # expected remaining evals incl. later epochs; closed form in st
            if w == s:
                return Q(0)
            imp = [v for v in (w-1, w+1) if 0 <= v <= s and trap_d(v, s, th) < trap_d(w, s, th)]
            pv = {v: Q(w if v == w-1 else s-w, s) for v in imp}
            p, r = sum(pv.values(), Q(0)), L-st
            miss = (1-p)**r
            if p == 0:
                return r + E
            step = sum(q*(c[v] + (1-u[v])*E) for v, q in pv.items())/p
            return (1-miss)/p + (1-miss)*step + miss*E
        for x in range(1 << s):
            w = bin(x).count("1")
            for st in range(L):
                if w == s:
                    continue
                acc = Q(1)
                for i in range(s):
                    v = bin(x ^ (1 << i)).count("1")
                    if trap_d(v, s, th) < trap_d(w, s, th):
                        acc += Q(1, s)*val(v, 0)
                    else:
                        acc += Q(1, s)*(E if st+1 == L else val(w, st+1))
                check(g, acc == val(w, st), "harmonic at every transient state")
        check(g, E == 1 + sum(m*val(w, 0) for w, m in enumerate(bin_half(s))), "renewal closure")

    g = "T2d honest converses"
    # K=1: component memory is vacuous, so the braid's idealisation IS restarting Bees.
    check(g, all(combined_time(1, s, 2*s) == block_time(s, 2*s) for s in range(4, 20)), "K=1 coincidence")
    # Without the trap (additive needle-free blocks) elitist Bees is polynomial: n H_n.
    for n in (8, 16, 32):
        t = sum(Q(n, k) for k in range(1, n+1))
        check(g, t <= n*n, "additive separable landscape is easy for Bees alone")
    # Without abandonment a radius-1 site succeeds with probability < 1, hence infinite mean.
    for s in (5, 8, 12):
        th, mu = theta(s), bin_half(s)
        beta = sum(mu[th:]) + mu[th-1]*Q(s-th+1, s)
        check(g, 0 < beta < 1, "no-abandon mean is infinite")
    return aco


def digest_runs():
    """Deterministic fingerprint of every solver on every suite (small budget)."""
    h = sha256()
    for P in (SOSRounding(1), SyzygyPivot(1), SchurQuotient(1), ScrambledNull(1), TrapBlocks(1, 3, 6)):
        for name in list(SOLVERS) + list(SUPPLEMENT):
            r = solve(P, name, 150, 7)
            h.update(repr((P.name, name, r.used, r.best, r.best_x, r.hit)).encode())
    return h.hexdigest()


def self_test():
    test_exact_kernels()
    test_theorem1()
    test_tamper()
    aco = test_theorem2()
    print("LPI-285 Verge-BeeACO self-test")
    for k, v in COUNTS.items():
        print(f"  {k}: {v}")
    print("  total exact checks:", sum(v for k, v in COUNTS.items() if not k.startswith("X rank-3")))
    print("Theorem 2, regime I (K=1, s=n): expected evaluations (exact, rounded down)")
    for n in (6, 8, 10, 12, 14):
        print(f"  n={n:2d} theta={theta(n):2d}  ACO(rho=1)={int(aco[n])}  locked=n^n={n**n}"
              f"  Bees=BeeACO={int(block_time(n, 2*n))}")
    print("Theorem 2, regime II (s=8, K blocks): Bees lower bound vs BeeACO exact mean")
    s = 8
    bbar = sum(bin_half(s)[theta(s)-1:])
    print(f"  betabar = {bbar}")
    for K in (1, 2, 4, 8, 16, 32):
        print(f"  K={K:2d}  Bees >= {int((bbar**-K-1)/2)}  BeeACO = {int(combined_time(K, s, 2*s))}")
    print("solver fingerprint", digest_runs())
    print("ALL CHECKS PASSED")


def cross_check(root):
    """Optional: compare our PSD gate with the shipped Verge LDL^T prover."""
    sys.path.insert(0, root)
    from verge.lakatos import exact_psd_or_refute_all, verify_sos_exact
    rng, n = random.Random(3), 0
    for _ in range(400):
        k = rng.randint(1, 5)
        V = [[rng.randint(-2, 2) for _ in range(k)] for _ in range(rng.randint(1, k))]
        M = [[Q(sum(v[i]*v[j] for v in V)) for j in range(k)] for i in range(k)]
        if rng.random() < .5:
            i = rng.randrange(k)
            M[i][i] -= rng.randint(1, 3)
        st, _ = exact_psd_or_refute_all(M)
        ours = ldl_psd(M)
        need((st == "CERTIFIED") == (ours is not None), "disagreement with verge")
        need(ours is None or verify_sos_exact(M, ours), "verge rejects our SOS")
        n += 1
    print(f"cross-check vs shipped verge LDL^T: {n}/{n} agree")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    elif len(sys.argv) == 3 and sys.argv[1] == "--cross-check-verge":
        cross_check(sys.argv[2])
    else:
        print(__doc__)
        sys.exit(2)
