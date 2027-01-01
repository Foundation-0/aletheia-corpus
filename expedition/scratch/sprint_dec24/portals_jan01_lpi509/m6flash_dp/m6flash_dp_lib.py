#!/usr/bin/env python3
"""m6flash_dp_lib.py — exact finite-field / combinatorial library for the
M6-FLASH DP-Witt polarization audit (flash-dp-witt-audit).

Pure Python, exact integer arithmetic only. ZERO bare asserts: every
verification goes through check() which raises CheckFailure on violation.

Conventions
-----------
* The operator algebra is A = K[B_1..B_a]/(B_i^2) (commuting square-zero
  generators).  D_- = sum B_i and the divided power D_-^[k] = e_k(B) (the
  k-th elementary symmetric function) because D^k = k! e_k in A.
* A product of p linear forms L_1..L_p (L_j = sum_i c_{j,i} B_i) expands in A
  as  sum_{S, |S|=p} perm(C_S) B_S  where C_S is the p x p matrix
  [c_{j,i}]_{j in [p], i in S} and perm = permanent.  Hence
      e_p(B) = sum_{m=1..M} prod_j L_{m,j}
  iff for every p-subset S:  sum_m perm(C^{(m)}_S) = 1.
  With column vectors v_i^{(m)} = (c^{(m)}_{1,i},...,c^{(m)}_{p,i}) in K^p
  this is:  sum_m perm(v_{i_1}^{(m)},...,v_{i_p}^{(m)}) = 1  for all
  p-subsets {i_1<...<i_p}.  M_K(p,a) = minimal such M over field K.
* For p = 3 the permanent form is T(u,v,w) = w . (u (*) v) with the
  symmetric "cross" product
      (u (*) v) = (u2v3+u3v2, u1v3+u3v1, u1v2+u2v1)   (char 3).
"""

from math import comb, factorial
from itertools import permutations, combinations, combinations_with_replacement


class CheckFailure(RuntimeError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckFailure("CHECK FAILED: " + msg)


# ---------------------------------------------------------------------------
# Finite fields: prime fields F_p and extension fields F_{p^r} = F_p[t]/(m(t))
# Elements are encoded as ints: sum a_i t^i  ->  sum a_i * p^i  (base-p digits).
# ---------------------------------------------------------------------------

class GF:
    def __init__(self, p, mod_poly=None):
        """mod_poly: list of coefficients [c0, c1, ..., cr] of an irreducible
        monic polynomial over F_p (cr = 1).  None => prime field F_p."""
        self.p = p
        if mod_poly is None:
            self.r = 1
            self.q = p
            self.mod = None
        else:
            self.r = len(mod_poly) - 1
            self.q = p ** self.r
            self.mod = list(mod_poly)
            check(self.mod[-1] == 1, "mod poly must be monic")
        self._build_tables()

    def _build_tables(self):
        p, q, r = self.p, self.q, self.r
        self.add_tab = [0] * (q * q)
        self.mul_tab = [0] * (q * q)
        if r == 1:
            for a in range(q):
                for b in range(q):
                    self.add_tab[a * q + b] = (a + b) % p
                    self.mul_tab[a * q + b] = (a * b) % p
        else:
            # decode/encode helpers
            def decode(x):
                ds = []
                for _ in range(r):
                    ds.append(x % p)
                    x //= p
                return ds

            def encode(ds):
                x = 0
                for i in range(r - 1, -1, -1):
                    x = x * p + ds[i]
                return x

            self.decode = decode
            self.encode = encode
            # polynomial multiply mod mod_poly, over F_p
            def mul_poly(a, b):
                da, db = decode(a), decode(b)
                tmp = [0] * (2 * r - 1)
                for i in range(r):
                    if da[i]:
                        for j in range(r):
                            if db[j]:
                                tmp[i + j] = (tmp[i + j] + da[i] * db[j]) % p
                # reduce mod self.mod (degree r)
                for k in range(2 * r - 2, r - 1, -1):
                    c = tmp[k] % p
                    if c:
                        for j in range(r):
                            tmp[k - r + j] = (tmp[k - r + j] - c * self.mod[j]) % p
                return encode([tmp[i] % p for i in range(r)])

            for a in range(q):
                for b in range(q):
                    da, db = decode(a), decode(b)
                    self.add_tab[a * q + b] = encode([(da[i] + db[i]) % p for i in range(r)])
                    self.mul_tab[a * q + b] = mul_poly(a, b)
        # sanity: field axioms spot check
        one = 1
        zero = 0
        for a in range(self.q):
            check(self.mul_tab[a * self.q + one] == a, "mul by 1 failed")
            check(self.add_tab[a * self.q + zero] == a, "add 0 failed")

    def add(self, a, b):
        return self.add_tab[a * self.q + b]

    def mul(self, a, b):
        return self.mul_tab[a * self.q + b]

    def neg(self, a):
        if self.r == 1:
            return (-a) % self.p
        ds = self.decode(a)
        return self.encode([(-x) % self.p for x in ds])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def inv(self, a):
        check(a != 0, "inv(0)")
        for b in range(1, self.q):
            if self.mul_tab[a * self.q + b] == 1:
                return b
        raise CheckFailure("no inverse (not a field?)")

    def pow(self, a, n):
        r = 1
        while n:
            if n & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            n >>= 1
        return r

    def elems(self):
        return list(range(self.q))

    def nonzero(self):
        return list(range(1, self.q))


def make_F3():
    return GF(3)


def make_F9():
    # x^2 + 1 irreducible over F_3 (no root: 0->1, 1->2, 2->2)
    return GF(3, [1, 0, 1])


def make_F27():
    # x^3 + 2x + 1 irreducible over F_3 (no root: 0->1, 1->1, 2->1)
    return GF(3, [1, 2, 0, 1])


def make_F5():
    return GF(5)


def make_F25():
    # x^2 + 2 irreducible over F_5 (roots? 0->2,1->3,2->1,3->1,4->3) none
    return GF(5, [2, 0, 1])


# ---------------------------------------------------------------------------
# vectors over K^d, permanents, the p=3 "cross" product
# ---------------------------------------------------------------------------

def vec_index(K, d):
    """All vectors of K^d (including zero) as tuples, with index map."""
    vecs = []
    idx = {}
    for code in range(K.q ** d):
        x = code
        v = []
        for _ in range(d):
            v.append(x % K.q)
            x //= K.q
        t = tuple(v)
        idx[t] = code
        vecs.append(t)
    return vecs, idx


def dot(K, u, v):
    s = 0
    for a, b in zip(u, v):
        s = K.add(s, K.mul(a, b))
    return s


def cross3(K, u, v):
    """(u (*) v) for p=3: (u2v3+u3v2, u1v3+u3v1, u1v2+u2v1)."""
    return (K.add(K.mul(u[1], v[2]), K.mul(u[2], v[1])),
            K.add(K.mul(u[0], v[2]), K.mul(u[2], v[0])),
            K.add(K.mul(u[0], v[1]), K.mul(u[1], v[0])))


def perm3(K, cols):
    """Permanent of the 3x3 matrix whose COLUMNS are cols[0..2]."""
    (a, b, c) = cols
    # rows: row i = (a[i], b[i], c[i])
    M = [[a[i], b[i], c[i]] for i in range(3)]
    tot = 0
    for sigma in permutations(range(3)):
        t = 1
        for i in range(3):
            t = K.mul(t, M[i][sigma[i]])
        tot = K.add(tot, t)
    return tot


def permN(K, cols):
    """Permanent of the n x n matrix with given columns (n = len(cols) <= 6)."""
    n = len(cols)
    M = [[cols[j][i] for j in range(n)] for i in range(n)]
    tot = 0
    for sigma in permutations(range(n)):
        t = 1
        for i in range(n):
            t = K.mul(t, M[i][sigma[i]])
        tot = K.add(tot, t)
    return tot


def T3(K, u, v, w):
    """The p=3 permanent trilinear form T(u,v,w) = perm([u v w])."""
    return perm3(K, (u, v, w))


# ---------------------------------------------------------------------------
# Clique search for M=1 (and block-sum forms T^{ox M}) with multiplicity <= p-1
# ---------------------------------------------------------------------------

class CliqueSearch:
    """Max-size multiset clique search.

    Form: symmetric trilinear form T on K^d given via 'pairfunc(a, b)' which
    returns the vector n in K^d with  T(c, a, b) = c . n(a,b)  (p = 3 case;
    d = 3M for the block-sum form T^{ox M}).

    A multiset {v_i} (each value at most twice, since T(v,v,v)=0 in char 3)
    is a clique iff T(v_i, v_j, v_k) = 1 for all distinct index triples.

    order: optional explicit list of ALL K^d vectors (tuples) giving the
    index order used for DFS dedup (non-decreasing index multisets).  Used
    for symmetry normalization: put a representative vector at index 0 so
    that every clique containing it is found with it as first element.
    """

    def __init__(self, K, d, pairfunc, target_size=None, max_mult=2, order=None,
                 tfun=None):
        self.K = K
        self.d = d
        self.pairfunc = pairfunc
        self.tfun = tfun  # optional (u,v,w) -> elem for verification
        if order is None:
            self.vecs, self.idx = vec_index(K, d)
        else:
            check(len(order) == K.q ** d, "order must list all vectors")
            check(len(set(order)) == len(order), "order has duplicates")
            self.vecs = list(order)
            self.idx = {t: i for i, t in enumerate(self.vecs)}
        self.N = len(self.vecs)
        self.zero = self.idx[tuple([0] * d)]
        self.nonzero = [i for i in range(self.N) if i != self.zero]
        self.target = target_size
        self.max_mult = max_mult
        # S[n] = bitset of c with c.n = 1   (n ranges over all K^d)
        self.S = [0] * self.N
        self._build_S()
        self._ncache = {}

    def _build_S(self):
        K, N = self.K, self.N
        vecs = self.vecs
        for ncode in range(N):
            n = vecs[ncode]
            if all(x == 0 for x in n):
                self.S[ncode] = 0
                continue
            bits = 0
            for ccode in range(N):
                if dot(K, vecs[ccode], n) == 1:
                    bits |= (1 << ccode)
            self.S[ncode] = bits

    def nvec(self, a, b):
        """pair-functional vector n(a,b) with T(c,a,b) = c.n(a,b); cached."""
        key = (a, b) if a <= b else (b, a)
        r = self._ncache.get(key)
        if r is None:
            r = self.pairfunc(self.vecs[a], self.vecs[b])
            r = self.idx[r]
            self._ncache[key] = r
        return r

    def Q(self, a, b):
        """bitset of c with T(c,a,b) = 1."""
        return self.S[self.nvec(a, b)]

    def search(self, first_choices=None, time_limit_nodes=None):
        """DFS max clique.  Returns (best_multiset_list, nodes_visited).
        first_choices: optional list of vector indices to use as the first
        element (normalization by symmetry); default all nonzero."""
        K = self.K
        best = []
        nodes = [0]
        max_mult = self.max_mult

        def dfs(M, A, lo, Mbits):
            nodes[0] += 1
            if self.target is not None and len(M) >= self.target:
                if len(M) > len(best):
                    best[:] = list(M)
                return True  # found target; caller may stop early
            # upper bound on final size: each candidate c in A can still be
            # added (max_mult - mult_M(c)) more times; doubled values are
            # never in A (T(c,c,c)=0 blocks them via the (c,c) pair).
            cap = max_mult * bin(A).count("1") - bin(A & Mbits).count("1")
            if len(M) + cap <= len(best):
                return False
            if len(M) > len(best):
                best[:] = list(M)
            # iterate candidates c in A with index >= lo
            a = A
            while a:
                low = a & (-a)
                c = low.bit_length() - 1
                a ^= low
                if c < lo:
                    continue
                if c == self.zero:
                    continue
                # newA = A & all Q(c, x) for x in M
                newA = A
                for x in M:
                    newA &= self.Q(c, x)
                    if not newA:
                        break
                # NOTE: even if newA == 0 the addition M+[c] is a valid
                # clique and must be recorded (leaf case) — recurse anyway.
                found = dfs(M + [c], newA, c, Mbits | (1 << c))
                if found and self.target is not None:
                    return True
            return False

        if first_choices is None:
            first_choices = self.nonzero
        for c0 in first_choices:
            if self.target is not None and len(best) >= self.target:
                break
            # M = [c0]: no pairs yet, so A stays "all nonzero >= c0"
            A0 = 0
            for c in self.nonzero:
                if c >= c0:
                    A0 |= (1 << c)
            dfs([c0], A0, c0, 1 << c0)
        return best, nodes[0]

    def verify_clique(self, M):
        """Exact verification of a multiset clique (all distinct-index triples)."""
        K = self.K
        vecs = self.vecs
        n = len(M)
        tf = self.tfun or (lambda u, v, w: perm3(K, (u, v, w)))
        for i, j, k in combinations(range(n), 3):
            t = tf(vecs[M[i]], vecs[M[j]], vecs[M[k]])
            check(t == 1, f"clique violation at triple {(i,j,k)}: T={t}")
        # multiplicity <= max_mult check
        from collections import Counter
        cnt = Counter(M)
        for v, c in cnt.items():
            check(c <= self.max_mult, f"multiplicity {c} > {self.max_mult}")
        return True


# ---------------------------------------------------------------------------
# Min-conflicts local search for cliques of a given size (for M >= 2 forms)
# ---------------------------------------------------------------------------

def min_conflicts_clique(K, d, Tfun, size, vecs, idx, nonzero, trials=2000,
                         max_steps=20000, seed=0, rng=None):
    """Search for a multiset of `size` vectors (values may repeat at most
    twice) with Tfun(v_i,v_j,v_k) = 1 on all distinct-index triples.
    Tfun: function(u, v, w) -> field element.  Returns list of vector
    indices or None."""
    import random
    rnd = rng or random.Random(seed)
    n = size
    triples = list(combinations(range(n), 3))

    def cost(state):
        c = 0
        for (i, j, k) in triples:
            if Tfun(vecs[state[i]], vecs[state[j]], vecs[state[k]]) != 1:
                c += 1
        return c

    for t in range(trials):
        state = [rnd.choice(nonzero) for _ in range(n)]
        # enforce multiplicity <= 2
        from collections import Counter
        cnt = Counter(state)
        bad = [v for v, c in cnt.items() if c > 2]
        while bad:
            v = bad[0]
            # replace extras
            seen = 0
            for i in range(n):
                if state[i] == v:
                    seen += 1
                    if seen > 2:
                        state[i] = rnd.choice(nonzero)
            cnt = Counter(state)
            bad = [v for v, c in cnt.items() if c > 2]
        c = cost(state)
        for step in range(max_steps):
            if c == 0:
                return state
            # pick a violated triple
            viol = [(i, j, k) for (i, j, k) in triples
                    if Tfun(vecs[state[i]], vecs[state[j]], vecs[state[k]]) != 1]
            (i, j, k) = rnd.choice(viol)
            pos = rnd.choice((i, j, k))
            old = state[pos]
            best_c = None
            best_v = None
            # try a sample of candidate replacements
            cands = [rnd.choice(nonzero) for _ in range(24)]
            cands.append(old)
            for v in cands:
                if v == old:
                    continue
                state[pos] = v
                # multiplicity check
                cnt = Counter(state)
                if any(cc > 2 for cc in cnt.values()):
                    state[pos] = old
                    continue
                nc = cost(state)
                if best_c is None or nc < best_c:
                    best_c = nc
                    best_v = v
            if best_v is not None and (best_c < c or rnd.random() < 0.05):
                state[pos] = best_v
                c = best_c
            else:
                state[pos] = old
        # next trial
    return None
