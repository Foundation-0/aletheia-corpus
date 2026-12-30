#!/usr/bin/env python3
"""Blinded, zero-shared-code exact recheck of the classical Terwilliger SDP release.

Pure standard library.  Arithmetic is int / fractions.Fraction only (no floats).
Nothing is imported from, executed from, or written into the audited snapshot:
the snapshot is opened read-only as data.

Usage:
    python3 -I -B blinded_recheck_classical_terwilliger.py [SNAPSHOT_DIR] [REPORT_JSON]

Mathematical model (derived here from first principles, not from the candidate):
  * A nonempty code C of size M is moved by a uniformly random automorphism s.
    For a fixed ordered triple (o,u,v) let x = Pr[o,u,v in sC] / rho, rho = M/V.
    x depends only on the orbit label (sorted pairwise distances, h) and is
    symmetric; the pair variable p_i = x(o,o,u) with d(o,u)=i, p_0 = 1, and
    M = sum_i v_i p_i.
  * PSD sources:  E[z_o z z^T]/rho  (entries x(o,u,v))  and
                  E[(1-z_o) z z^T]/rho (entries p_{d(u,v)} - x(o,u,v)).
    Every block is b_i^T (.) b_j for explicit signed-transversal vectors b
    (constructed and brute-force checked below), hence PSD for every code.
  * Delsarte rows: f^T (sum_i p_i A_i) f >= 0 for common eigenvectors f.
  * Cuts are re-derived from their combinatorial arguments (see cut_row).
"""

import hashlib
import json
import os
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, gcd

DEFAULT_SNAPSHOT = "[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1"
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_REPORT = os.path.join(HERE, "blinded_recheck_report.json")


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ----------------------------------------------------------------------------
# Strict input layer
# ----------------------------------------------------------------------------


def _pairs_no_dupes(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "duplicate JSON key")
        out[k] = v
    return out


def _int_token(tok):
    need(tok != "-0" and len(tok) <= 1000, "forbidden integer token")
    return int(tok)


def _forbidden(tok):
    raise Reject("forbidden JSON token")


def strict_json(raw):
    need(type(raw) is bytes and len(raw) <= 8_000_000, "file size")
    need(raw.isascii(), "non-ASCII byte")
    try:
        obj = json.loads(
            raw.decode("ascii"),
            object_pairs_hook=_pairs_no_dupes,
            parse_int=_int_token,
            parse_float=_forbidden,
            parse_constant=_forbidden,
        )
    except RecursionError:
        raise Reject("JSON nesting too deep") from None
    except ValueError as exc:
        raise Reject("JSON syntax: " + str(exc)[:60]) from None
    stack = [obj]
    while stack:
        x = stack.pop()
        if type(x) is dict:
            for k, v in x.items():
                stack.append(k)
                stack.append(v)
        elif type(x) is list:
            stack.extend(x)
        elif type(x) is str:
            need(all(32 <= ord(ch) <= 126 for ch in x), "non-printable character")
        elif type(x) is int:
            pass
        else:
            raise Reject("forbidden JSON value type")
    return obj


_RAT = re.compile(r"(-?)(0|[1-9][0-9]*)(?:/([1-9][0-9]*))?")


def rat(s):
    need(type(s) is str and len(s) <= 1000, "rational type")
    m = _RAT.fullmatch(s)
    need(m is not None, "rational syntax")
    sign, a, b = m.groups()
    num = int(a)
    den = int(b) if b is not None else 1
    need(not (sign and num == 0), "negative zero")
    if b is not None:
        need(den > 1 and gcd(num, den) == 1, "unreduced rational")
    return Fraction(-num if sign else num, den)


def uint(x):
    need(type(x) is int and x >= 0, "nonnegative integer expected")
    return x


def floor_frac(f):
    return f.numerator // f.denominator


def strict_name_ints(name, prefix, count):
    parts = name.split(".")
    need(len(parts) == count + 1 and parts[0] == prefix, "cut name shape")
    vals = []
    for p in parts[1:]:
        need(re.fullmatch(r"0|[1-9][0-9]*", p) is not None, "cut name integer")
        vals.append(int(p))
    need(name == prefix + "." + ".".join(map(str, vals)), "cut name canonical")
    return vals


# ----------------------------------------------------------------------------
# Exact PSD test: primitive-part Schur complements, last-positive-pivot order
# ----------------------------------------------------------------------------


def psd_rank(Y):
    """Return rank if the integer symmetric matrix Y is PSD, else raise."""
    n = len(Y)
    for row in Y:
        need(type(row) is list and len(row) == n, "matrix shape")
        for x in row:
            need(type(x) is int, "matrix entry type")
    for i in range(n):
        for j in range(i + 1, n):
            need(Y[i][j] == Y[j][i], "asymmetric matrix")
    A = [row[:] for row in Y]
    live = list(range(n))
    rank = 0
    while live:
        for p in live:
            need(A[p][p] >= 0, "negative diagonal in Schur complement")
        for p in live:
            if A[p][p] == 0:
                need(all(A[p][c] == 0 for c in live), "zero pivot with nonzero Schur row")
        live = [p for p in live if A[p][p] != 0]
        if not live:
            break
        piv = live[-1]
        P = A[piv][piv]
        rest = live[:-1]
        g = 0
        for r_ in rest:
            ar = A[r_][piv]
            row = A[r_]
            prow = A[piv]
            for c in rest:
                val = P * row[c] - ar * prow[c]
                row[c] = val
                g = gcd(g, val)
        if g > 1:
            for r_ in rest:
                row = A[r_]
                for c in rest:
                    row[c] //= g
        rank += 1
        live = rest
    return rank


def frac_matrix_psd_rank(M):
    den = 1
    for row in M:
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
    return psd_rank([[int(x * den) for x in row] for row in M])


# ----------------------------------------------------------------------------
# Block coefficients from signed transversals (derivation in module docstring)
# ----------------------------------------------------------------------------


@lru_cache(maxsize=None)
def sig(N, k, i, j, t):
    """(1/2^k) * sum over signed transversal sets S,T of an N-set with k marked
    disjoint pairs, |S|=i, |T|=j, |S cap T|=t, of sign(S)sign(T).

    sigma,tau pick one element per pair (2^k C(k,e) choices with e agreements,
    sign (-1)^(k-e)); the free parts are subsets of the N-2k unmarked elements.
    """
    if not (0 <= k and 2 * k <= N and k <= i <= N - k and k <= j <= N - k):
        return 0
    free = N - 2 * k
    total = 0
    for e in range(k + 1):
        f = t - e
        if f < 0 or f > i - k:
            continue
        rest = j - k - f
        if rest < 0 or rest > free - (i - k):
            continue
        total += (-1) ** (k - e) * comb(k, e) * comb(i - k, f) * comb(free - (i - k), rest)
    return total * comb(free, i - k)


@lru_cache(maxsize=None)
def colour(q, a, m, h):
    """[X^h] (1-X)^a (1+(q-2)X)^m: contrast vs. constant symbol functions."""
    total = 0
    for l in range(min(a, h) + 1):
        if h - l <= m:
            total += (-1) ** l * comb(a, l) * comb(m, h - l) * (q - 2) ** (h - l)
    return total


def lab(i, j, r, h):
    a, b, c = sorted((i, j, r))
    return (a, b, c, h)


def lab_str(L):
    return ".".join(map(str, L))


def n_orderings(L):
    return {1: 1, 2: 3, 3: 6}[len(set(L[:3]))]


# ----------------------------------------------------------------------------
# Code-size bounds for constant-composition sub-codes (cap arguments)
# ----------------------------------------------------------------------------


def canon(groups):
    gs = []
    for g in groups:
        cats = tuple(sorted((r, z) for (r, z) in g if r > 0))
        if cats:
            gs.append(cats)
    return tuple(sorted(gs))


def _min_sq(total, boxes):
    a, b = divmod(total, boxes)
    return boxes * a * a + (2 * a + 1) * b


@lru_cache(maxsize=None)
def maxcode(d, groups):
    """Upper bound on the size of a code with min distance >= d whose words have,
    in each coordinate group of size m, exactly r coordinates carrying symbols of
    a category of z symbols (categories disjoint per coordinate).

    Valid arguments used:  (1) number of words;  (2) Plotkin: the sum of ordered
    pair distances is L*M^2 - sum over (coordinate,symbol) bins of n_bin^2 and
    is >= d*M*(M-1); bins of one category hold M*r occurrences in m*z bins, so
    the square sum is at least its balanced value (Cauchy gives the continuous
    version);  (3) pigeonhole: some bin of category (r,z) holds >= M*r/(m*z)
    words, which agree there and form a code of the reduced instance.
    """
    L = sum(r for g in groups for (r, z) in g)
    if L < d:
        return 1
    best = 1
    for g in groups:
        left = sum(r for r, z in g)
        for r, z in g:
            best *= comb(left, r) * z**r
            left -= r
    avg = Fraction(L)
    for g in groups:
        m = sum(r for r, z in g)
        for r, z in g:
            avg -= Fraction(r * r, m * z)
    if avg < d:
        best = min(best, floor_frac(Fraction(d) / (d - avg)))
        M = best
        while M >= 2:
            sq = 0
            for g in groups:
                m = sum(r for r, z in g)
                for r, z in g:
                    sq += _min_sq(M * r, m * z)
            if L * M * M - sq >= d * M * (M - 1):
                break
            M -= 1
        best = max(M, 1)
    if best <= 1:
        return 1
    for gi, g in enumerate(groups):
        m = sum(r for r, z in g)
        for ci in sorted(set(range(len(g))), key=lambda c: g[c]):
            if ci > 0 and g[ci] == g[ci - 1]:
                continue
            r, z = g[ci]
            sub = list(g)
            sub[ci] = (r - 1, z)
            smaller = canon(list(groups[:gi]) + list(groups[gi + 1:]) + [sub])
            best = min(best, (m * z * maxcode(d, smaller)) // r)
            if best <= 1:
                return 1
    return best


def instance_words(groups):
    count = 1
    for g in groups:
        left = sum(r for r, z in g)
        for r, z in g:
            count *= comb(left, r) * z**r
            left -= r
    return count


def exact_max_code(d, groups, node_budget=400000):
    """Exact maximum by explicit construction + branch and bound (small only)."""
    per_group = []
    for g in groups:
        m = sum(r for r, z in g)
        cats = []
        for ci, (r, z) in enumerate(g):
            cats += [ci] * r
        assigns = set()
        for perm in _multiset_perms(cats):
            for syms in product(*[range(g[c][1]) for c in perm]):
                assigns.add(tuple(zip(perm, syms)))
        per_group.append(sorted(assigns))
    words = [sum(parts, ()) for parts in product(*per_group)]
    n = len(words)
    adj = []
    for a in range(n):
        bits = 0
        wa = words[a]
        for b in range(n):
            if a != b and sum(1 for x, y in zip(wa, words[b]) if x != y) >= d:
                bits |= 1 << b
        adj.append(bits)
    best = [0]
    nodes = [0]

    def colour_bound(cand):
        # greedy colouring bound
        k = 0
        c = cand
        while c:
            k += 1
            q_ = c
            while q_:
                v = (q_ & -q_).bit_length() - 1
                q_ &= ~adj[v] & ~(1 << v)
                c &= ~(1 << v)
        return k

    def expand(size, cand):
        nodes[0] += 1
        need(nodes[0] <= node_budget, "budget")
        if not cand:
            best[0] = max(best[0], size)
            return
        if size + colour_bound(cand) <= best[0]:
            return
        while cand:
            if size + bin(cand).count("1") <= best[0]:
                return
            v = (cand & -cand).bit_length() - 1
            expand(size + 1, cand & adj[v])
            cand &= ~(1 << v)

    try:
        expand(0, (1 << n) - 1)
    except Reject:
        return None
    return best[0]


def _multiset_perms(items):
    items = sorted(items)
    out = []

    def rec(prefix, counter):
        if len(prefix) == len(items):
            out.append(tuple(prefix))
            return
        for x in sorted(counter):
            if counter[x]:
                counter[x] -= 1
                prefix.append(x)
                rec(prefix, counter)
                prefix.pop()
                counter[x] += 1

    rec([], Counter(items))
    return out


# ----------------------------------------------------------------------------
# The association-scheme model
# ----------------------------------------------------------------------------


class Space:
    def __init__(self, q, n, d, w):
        self.q, self.n, self.d, self.w = q, n, d, w
        self.J = w > 0
        if self.J:
            need(q == 2 and d % 2 == 0 and 2 <= d <= 2 * w and 2 * w <= n, "Johnson params")
            self.m = w
            self.low = d // 2
        else:
            need(q in (2, 3, 4) and 1 <= d <= n, "Hamming params")
            self.m = n
            self.low = d
        self.allowed = [0] + list(range(self.low, self.m + 1))
        self.aset = frozenset(self.allowed)
        if self.J:
            self.v = [comb(w, i) * comb(n - w, i) for i in range(w + 1)]
        else:
            self.v = [comb(n, i) * (q - 1) ** i for i in range(n + 1)]
        self.pairs = {i: lab(0, i, i, (w - i) if self.J else 0) for i in self.allowed}
        self.zero = self.pairs[0]
        self.shapes = {}
        self.K = {}
        m = self.m
        for i in range(m + 1):
            for j in range(m + 1):
                lst = []
                if self.J:
                    for t in range(max(0, i + j - w), min(i, j) + 1):
                        for s in range(max(0, i + j - (n - w)), min(i, j) + 1):
                            deg = comb(i, t) * comb(w - i, j - t) * comb(i, s) * comb(n - w - i, j - s)
                            if deg:
                                lst.append(((t, s), i + j - t - s, w - i - j + t, deg))
                else:
                    for t in range(max(0, i + j - n), min(i, j) + 1):
                        for h in range((t if q > 2 else 0) + 1):
                            deg = (comb(i, t) * comb(n - i, j - t) * comb(t, h)
                                   * (q - 2) ** h * (q - 1) ** (j - t))
                            if deg:
                                lst.append(((t, h), i + j - 2 * t + h, h, deg))
                self.shapes[i, j] = lst
                if i in self.aset and j in self.aset:
                    for shape, r, h, deg in lst:
                        if r in self.aset:
                            L = lab(i, j, r, h)
                            k = self.v[i] * deg
                            need(self.K.setdefault(L, k) == k, "orbit size consistency")
        need(self.K[self.zero] == 1, "zero orbit")
        self.free = sorted(L for L in self.K if L != self.zero)
        self.pair_index = {L: i for i, L in self.pairs.items()}
        self._blocks = None

    # -- Delsarte eigenvalues ------------------------------------------------
    def eig(self, k, i):
        q, n, w = self.q, self.n, self.w
        if self.J:
            return sum((-1) ** l * comb(k, l) * comb(w - k, i - l) * comb(n - w - k, i - l)
                       for l in range(min(k, i) + 1))
        return sum((-1) ** l * (q - 1) ** (i - l) * comb(k, l) * comb(n - k, i - l)
                   for l in range(min(k, i) + 1))

    def lp_rows(self):
        return [{self.pairs[i]: self.eig(k, i) for i in self.allowed} for k in range(1, self.m + 1)]

    # -- blocks -----------------------------------------------------------------
    def block_index(self):
        out = []
        q, n, w = self.q, self.n, self.w
        if self.J:
            for a in range(w // 2 + 1):
                for b in range((n - w) // 2 + 1):
                    rows = list(range(max(a, b), min(w - a, n - w - b) + 1))
                    if rows:
                        out.append(((a, b), rows))
        else:
            for a in range(n + 1 if q > 2 else 1):
                for k in range(a, (n + a) // 2 + 1):
                    out.append(((a, k), list(range(k, n + a - k + 1))))
        return out

    def coef(self, blk, i, j, shape):
        if self.J:
            a, b = blk
            t, s = shape
            return sig(self.w, a, i, j, t) * sig(self.n - self.w, b, i, j, s)
        a, k = blk
        t, h = shape
        if t < a:
            return 0
        return (sig(self.n - a, k - a, i - a, j - a, t - a)
                * (self.q - 1) ** (i + j - t - a) * colour(self.q, a, t - a, h))

    def blocks(self):
        """{key: (rows, P_forms, N_forms)}, forms[u][v] = {label: coeff}."""
        if self._blocks is not None:
            return self._blocks
        out = {}
        for blk, rows in self.block_index():
            dim = len(rows)
            P = [[None] * dim for _ in rows]
            N = [[None] * dim for _ in rows]
            for u, i in enumerate(rows):
                for v, j in enumerate(rows):
                    fp, fn = defaultdict(int), defaultdict(int)
                    for shape, r, h, deg in self.shapes[i, j]:
                        c = self.coef(blk, i, j, shape)
                        if not c:
                            continue
                        if i in self.aset and j in self.aset and r in self.aset:
                            L = lab(i, j, r, h)
                            fp[L] += c
                            fn[L] -= c
                        if r in self.aset:
                            fn[self.pairs[r]] += c
                    P[u][v] = {L: c for L, c in fp.items() if c}
                    N[u][v] = {L: c for L, c in fn.items() if c}
            for u in range(dim):
                for v in range(u):
                    need(P[u][v] == P[v][u] and N[u][v] == N[v][u], "block form symmetry")
            key = ".".join(map(str, blk))
            out["P." + key] = (rows, P)
            out["N." + key] = (rows, N)
        self._blocks = out
        return out

    # -- cut groups ----------------------------------------------------------
    def groups_T(self, i, j, shape):
        q, n, w = self.q, self.n, self.w
        if self.J:
            t, s = shape
            return canon([[(i - t, 1), (t, 1)],
                          [(j - t, 1), (w - i - j + t, 1)],
                          [(s, 1), (i - s, 1)],
                          [(j - s, 1), (n - w - i - j + s, 1)]])
        t, h = shape
        return canon([[(i - t, 1), (t - h, 1), (h, q - 2)],
                      [(n - i - (j - t), 1), (j - t, q - 1)]])

    def groups_S(self, i):
        q, n, w = self.q, self.n, self.w
        if self.J:
            return canon([[(w - i, 1), (i, 1)], [(n - w - i, 1), (i, 1)]])
        return canon([[(n - i, 1), (i, q - 1)]])

    # -- local packing enumeration ------------------------------------------
    def shells_around(self, i, a, h, z, R):
        """Words y with d(c,y) <= R around a centre c of profile (a,i-a-h,h,n-i-z,z)
        relative to (o,u); returns {(profile_of_y, d(c,y)): count}.
        Classes: on supp(u): 0 = o's symbol, 1 = u's symbol, 2 = other (q-2);
        off supp(u): 3 = common symbol, 4 = other (q-1)."""
        q, n = self.q, self.n
        size = (1, 1, q - 2, 1, q - 1)
        family = ((0, 1, 2), (0, 1, 2), (0, 1, 2), (3, 4), (3, 4))
        start = (a, i - a - h, h, n - i - z, z)
        need(min(start) >= 0, "centre profile")
        states = {(start, 0): 1}
        for src in range(5):
            m = start[src]
            if not m:
                continue
            opts = [(t, size[t] - (1 if t == src else 0)) for t in family[src]]
            opts = [(t, mu) for t, mu in opts if mu > 0]
            new = defaultdict(int)
            for (prof, r), cnt in states.items():
                cap_ = min(m, R - r)
                for ks in _compositions(len(opts), cap_):
                    tot = sum(ks)
                    ways = factorial(m) // factorial(m - tot)
                    den = 1
                    for k in ks:
                        den *= factorial(k)
                    ways //= den
                    for (t, mu), k in zip(opts, ks):
                        ways *= mu**k
                    p = list(prof)
                    p[src] -= tot
                    for (t, mu), k in zip(opts, ks):
                        p[t] += k
                    new[(tuple(p), r + tot)] += cnt * ways
            states = new
        return states

    def packing_weights(self, mode):
        q, n, d = self.q, self.n, self.d
        b = d // 2
        if d % 2 == 0:
            need(mode == 0, "packing mode")
            return [n // b] * b + [1]
        need(mode in (0, 1), "packing mode")
        if mode == 0:
            return [1] * (b + 1)
        cn = maxcode(d, canon([[(n - b - 1, 1), (b + 1, q - 1)]]))
        cnb = maxcode(d, canon([[(n - 2 * b - 1, 1), (b + 1, q - 1)]]))
        return [cn] * b + [cn - cnb, 1]

    # -- cut rows ------------------------------------------------------------
    def cut_row(self, name, level, upper, used_caps, vacuous_ok=False):
        enhanced = level != "base"
        q, n, d, w = self.q, self.n, self.d, self.w
        kind = name.split(".")[0]
        if kind == "T":
            a1, a2, a3, hh, i = strict_name_ints(name, "T", 5)
            L = (a1, a2, a3, hh)
            need(L in self.K and a1 > 0 and i in L[:3], "T cut label")
            rest = [a1, a2, a3]
            rest.remove(i)
            j, r = sorted(rest)
            hits = [(shape, deg) for shape, rr, h, deg in self.shapes[i, j] if rr == r and h == hh]
            need(len(hits) == 1, "T cut shape")
            shape, deg = hits[0]
            if enhanced:
                G = self.groups_T(i, j, shape)
                c = maxcode(d, G)
                used_caps.add((d, G))
            else:
                c = deg
            need(1 <= c <= deg, "T cap range")
            g = gcd(c, deg)
            return {self.pairs[i]: c // g, L: -(deg // g)}
        if kind == "S":
            need(enhanced, "S cut needs strengthened level")
            (i,) = strict_name_ints(name, "S", 1)
            need(i in self.aset and i > 0, "S cut index")
            G = self.groups_S(i)
            used_caps.add((d, G))
            return {self.zero: maxcode(d, G), self.pairs[i]: -self.v[i]}
        if kind == "D":
            need(enhanced and self.J, "D cut scope")
            (t,) = strict_name_ints(name, "D", 1)
            need(1 <= t <= w - 1, "D cut index")
            G = canon([[(w - t, 1), (n - w, 1)]])
            used_caps.add((d, G))
            c = maxcode(d, G)
            row = defaultdict(int)
            row[self.zero] += comb(w, t) * (c - 1)
            for i in self.allowed[1:]:
                row[self.pairs[i]] -= comb(w - i, t) * self.v[i]
            row = {k: v for k, v in row.items() if v}
            need(vacuous_ok or row, "vacuous D cut")
            return row
        if kind == "B":
            need(enhanced and not self.J and q >= 3 and d in (4, 5, 6), "B cut scope")
            i, a, h, z, mode = strict_name_ints(name, "B", 5)
            need(i in self.aset and 0 <= a and 0 <= h and 2 * a + h <= i and 0 <= z <= n - i,
                 "B cut centre")
            W = self.packing_weights(mode)
            if d % 2 == 1 and mode == 1:
                b = d // 2
                used_caps.add((d, canon([[(n - b - 1, 1), (b + 1, q - 1)]])))
                used_caps.add((d, canon([[(n - 2 * b - 1, 1), (b + 1, q - 1)]])))
            R = len(W) - 1
            row = defaultdict(int)
            row[self.pairs[i]] += W[0]
            for (prof, r), cnt in self.shells_around(i, a, h, z, R).items():
                y0, y1, y2, y3, y4 = prof
                do, du = y1 + y2 + y4, y0 + y2 + y4
                if do in self.aset and du in self.aset:
                    row[lab(i, do, du, y2)] -= W[r] * cnt
            row = {k: v for k, v in row.items() if v}
            # Valid but vacuous rows (no positive pair term or no negative term)
            # are outside the published cut family and are refused.
            need(vacuous_ok or (row.get(self.pairs[i], 0) > 0 and any(v < 0 for v in row.values())),
                 "vacuous B cut")
            return row
        if kind == "O":
            need(level == "odd" and q == 2 and not self.J, "O cut scope")
            (k,) = strict_name_ints(name, "O", 1)
            need(1 <= k <= n, "O cut index")
            S = upper + 1
            need(S % 2 == 1, "odd hypothesis size")
            row = {self.pairs[i]: S * self.eig(k, i) for i in self.allowed}
            row[self.zero] -= 1
            return {kk: v for kk, v in row.items() if v}
        raise Reject("unknown cut family")

    def all_cut_names(self, level):
        """Every cut name of every family for this space (used for code tests)."""
        names = []
        for i in self.allowed[1:]:
            for j in self.allowed[1:]:
                for shape, r, h, deg in self.shapes[i, j]:
                    if r in self.aset and r > 0 and j <= r:
                        names.append("T." + lab_str(lab(i, j, r, h)) + "." + str(i))
        if level != "base":
            names += ["S." + str(i) for i in self.allowed[1:]]
            if self.J:
                names += ["D." + str(t) for t in range(1, self.w)]
            if not self.J and self.q >= 3 and self.d in (4, 5, 6):
                for i in self.allowed:
                    for a in range(i + 1):
                        for h in range(i - 2 * a + 1):
                            for z in range(self.n - i + 1):
                                for mode in range(1 + self.d % 2):
                                    names.append("B.%d.%d.%d.%d.%d" % (i, a, h, z, mode))
        return sorted(set(names))

    # -- code distributions --------------------------------------------------
    def label_of(self, x, y, zz):
        q, n, w = self.q, self.n, self.w
        if self.J:
            dxy = w - bin(x & y).count("1")
            dxz = w - bin(x & zz).count("1")
            dyz = w - bin(y & zz).count("1")
            return lab(dxy, dxz, dyz, bin(x & y & zz).count("1"))
        dxy = sum(1 for s, t in zip(x, y) if s != t)
        dxz = sum(1 for s, t in zip(x, zz) if s != t)
        dyz = sum(1 for s, t in zip(y, zz) if s != t)
        hh = sum(1 for s, t, u in zip(x, y, zz) if s != t and s != u and t != u)
        return lab(dxy, dxz, dyz, hh)

    def distribution(self, code):
        M = len(code)
        cnt = Counter()
        for x in code:
            for y in code:
                for zz in code:
                    cnt[self.label_of(x, y, zz)] += 1
        dist = {}
        for L in self.K:
            dist[L] = Fraction(cnt.get(L, 0), M * self.K[L] * n_orderings(L))
        need(set(cnt) <= set(self.K), "code distance below d")
        need(dist[self.zero] == 1, "distribution normalisation")
        need(sum(self.v[i] * dist[self.pairs[i]] for i in self.allowed) == M, "pair mass")
        return dist


def _compositions(parts, cap):
    if parts == 0:
        yield ()
        return
    for first in range(cap + 1):
        for rest in _compositions(parts - 1, cap - first):
            yield (first,) + rest


def dot(row, x):
    return sum(c * x[L] for L, c in row.items())


# ----------------------------------------------------------------------------
# First-principles self tests
# ----------------------------------------------------------------------------


def _ham_words(q, n):
    return list(product(range(q), repeat=n))


def selftest_block_congruence():
    """Construct the signed-transversal vectors explicitly and compare
    b_i^T M b_j (as label polynomials) with the closed forms used for proofs."""
    checked = 0
    for q, n in [(2, 4), (2, 5), (2, 6), (2, 7), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4)]:
        sp = Space(q, n, 1, 0)
        words = _ham_words(q, n)
        phi = {1: 1, 2: -1, 3: 0}
        for (a, k), rows in sp.block_index():
            pairs = [(a + 2 * l, a + 2 * l + 1) for l in range(k - a)]
            vec = {}
            for u in words:
                wt = sum(1 for s in u if s)
                if wt not in rows:
                    continue
                val = 1
                for c in range(a):
                    val *= phi.get(u[c], 0) if u[c] else 0
                for p0, p1 in pairs:
                    if (u[p0] != 0) == (u[p1] != 0):
                        val = 0
                    elif u[p1]:
                        val = -val
                if val:
                    vec.setdefault(wt, []).append((u, val))
            for i in rows:
                for j in rows:
                    got = defaultdict(int)
                    for u, bu in vec.get(i, []):
                        for v, bv in vec.get(j, []):
                            got[sp.label_of((0,) * n, u, v)] += bu * bv
                    want = defaultdict(int)
                    for shape, r, h, deg in sp.shapes[i, j]:
                        c = sp.coef((a, k), i, j, shape)
                        if c:
                            want[lab(i, j, r, h)] += (2 ** k) * c
                    need({x: y for x, y in got.items() if y} == {x: y for x, y in want.items() if y},
                         "block congruence mismatch q=%d n=%d blk=%s" % (q, n, (a, k)))
                    checked += 1
    for n, w in [(6, 2), (6, 3), (7, 2), (7, 3), (8, 3), (8, 4)]:
        sp = Space(2, n, 2, w)
        A = (1 << w) - 1
        words = [sum(1 << p for p in c) for c in combinations(range(n), w)]
        for (a, b), rows in sp.block_index():
            apairs = [(2 * l, 2 * l + 1) for l in range(a)]
            bpairs = [(w + 2 * l, w + 2 * l + 1) for l in range(b)]
            vec = {}
            for U in words:
                R = A & ~U
                Ad = U & ~A
                i = bin(R).count("1")
                if i not in rows:
                    continue
                val = 1
                for p0, p1 in apairs:
                    x0, x1 = (R >> p0) & 1, (R >> p1) & 1
                    if x0 == x1:
                        val = 0
                    elif x1:
                        val = -val
                for p0, p1 in bpairs:
                    x0, x1 = (Ad >> p0) & 1, (Ad >> p1) & 1
                    if x0 == x1:
                        val = 0
                    elif x1:
                        val = -val
                if val:
                    vec.setdefault(i, []).append((U, val))
            for i in rows:
                for j in rows:
                    got = defaultdict(int)
                    for U, bu in vec.get(i, []):
                        for V, bv in vec.get(j, []):
                            got[sp.label_of(A, U, V)] += bu * bv
                    want = defaultdict(int)
                    for shape, r, h, deg in sp.shapes[i, j]:
                        c = sp.coef((a, b), i, j, shape)
                        if c:
                            want[lab(i, j, r, h)] += (2 ** (a + b)) * c
                    need({x: y for x, y in got.items() if y} == {x: y for x, y in want.items() if y},
                         "Johnson congruence mismatch n=%d w=%d blk=%s" % (n, w, (a, b)))
                    checked += 1
    return checked


def selftest_eigenvectors():
    """A_i f = lambda_k(i) f for explicit common eigenvectors f (all words)."""
    checked = 0
    for q, n in [(2, 6), (3, 4), (4, 3)]:
        sp = Space(q, n, 1, 0)
        words = _ham_words(q, n)
        phi = [1, -1] + [0] * (q - 2)
        for k in range(1, n + 1):
            f = {u: _prod(phi[u[l]] for l in range(k)) for u in words}
            need(any(f.values()), "zero eigenvector")
            for i in range(n + 1):
                lam = sp.eig(k, i)
                for u in words:
                    s = sum(f[v] for v in words if sum(1 for x, y in zip(u, v) if x != y) == i)
                    need(s == lam * f[u], "Krawtchouk eigenvalue q=%d n=%d" % (q, n))
                checked += 1
    for n, w in [(7, 3), (8, 4), (9, 3)]:
        sp = Space(2, n, 2, w)
        words = [sum(1 << p for p in c) for c in combinations(range(n), w)]
        for k in range(1, w + 1):
            def fval(U):
                out = 1
                for l in range(k):
                    out *= ((U >> (2 * l)) & 1) - ((U >> (2 * l + 1)) & 1)
                return out
            f = {U: fval(U) for U in words}
            need(any(f.values()), "zero eigenvector")
            for i in range(w + 1):
                lam = sp.eig(k, i)
                for U in words:
                    s = sum(f[V] for V in words if w - bin(U & V).count("1") == i)
                    need(s == lam * f[U], "Eberlein eigenvalue n=%d w=%d" % (n, w))
                checked += 1
    return checked


def _prod(it):
    out = 1
    for x in it:
        out *= x
    return out


def selftest_shells():
    """Compare the multinomial shell enumeration with explicit word enumeration."""
    checked = 0
    for q, n in [(3, 5), (4, 4)]:
        sp = Space(q, n, 1, 0)
        words = _ham_words(q, n)
        for i in range(n + 1):
            for a in range(i + 1):
                for h in range(i - a + 1):
                    for z in range(n - i + 1):
                        u = (1,) * i + (0,) * (n - i)
                        c = (0,) * a + (1,) * (i - a - h) + (2,) * h + (0,) * (n - i - z) + (1,) * z
                        o = (0,) * n
                        for R in range(4):
                            got = Counter()
                            for y in words:
                                r = sum(1 for s, t in zip(c, y) if s != t)
                                if r <= R:
                                    got[(sp.label_of(o, u, y), r)] += 1
                            want = Counter()
                            for (prof, r), cnt in sp.shells_around(i, a, h, z, R).items():
                                y0, y1, y2, y3, y4 = prof
                                want[(lab(i, y1 + y2 + y4, y0 + y2 + y4, y2), r)] += cnt
                            need(got == want, "shell enumeration mismatch")
                            checked += 1
    return checked


class Rng:
    MASK = (1 << 64) - 1

    def __init__(self, seed):
        self.s = (seed * 0x9E3779B97F4A7C15 + 1) & self.MASK or 1

    def nxt(self):
        x = self.s
        x ^= (x << 13) & self.MASK
        x ^= x >> 7
        x ^= (x << 17) & self.MASK
        self.s = x
        return x

    def shuffle(self, lst):
        for k in range(len(lst) - 1, 0, -1):
            j = self.nxt() % (k + 1)
            lst[k], lst[j] = lst[j], lst[k]


def greedy_code(sp, order, limit):
    code = []
    for x in order:
        ok = True
        for c in code:
            if sp.J:
                dist = 2 * (sp.w - bin(x & c).count("1"))
            else:
                dist = sum(1 for s, t in zip(x, c) if s != t)
            if dist < sp.d:
                ok = False
                break
        if ok:
            code.append(x)
            if len(code) >= limit:
                break
    return code


def selftest_codes():
    """Every block PSD, every LP row and every cut row (all families, base and
    strengthened) nonnegative on actual codes; odd-size rows on odd codes."""
    spaces = [(2, 8, 3, 0), (2, 9, 4, 0), (2, 10, 4, 0), (3, 5, 3, 0), (3, 6, 4, 0), (3, 7, 5, 0),
              (4, 5, 4, 0), (4, 6, 4, 0), (4, 6, 5, 0), (4, 7, 6, 0), (2, 10, 4, 4), (2, 11, 4, 4),
              (2, 12, 6, 5), (2, 12, 4, 3)]
    rng = Rng(20261230)
    stats = dict(codes=0, psd_blocks=0, rows=0, odd_rows=0)
    for q, n, d, w in spaces:
        sp = Space(q, n, d, w)
        if w:
            universe = [sum(1 << p for p in c) for c in combinations(range(n), w)]
        else:
            universe = _ham_words(q, n)
        rows_base = [sp.cut_row(nm, "base", 0, set()) for nm in sp.all_cut_names("base")]
        rows_cut = [sp.cut_row(nm, "cut", 0, set(), vacuous_ok=True) for nm in sp.all_cut_names("cut")]
        lp = sp.lp_rows()
        blocks = sp.blocks()
        for trial in range(4):
            order = list(universe)
            if trial:
                rng.shuffle(order)
            code = greedy_code(sp, order, 60)
            if len(code) < 2:
                continue
            x = sp.distribution(code)
            stats["codes"] += 1
            for key, (rows, forms) in blocks.items():
                dim = len(rows)
                Mx = [[dot(forms[u][v], x) for v in range(dim)] for u in range(dim)]
                frac_matrix_psd_rank(Mx)
                stats["psd_blocks"] += 1
            for row in lp + rows_base + rows_cut:
                need(dot(row, x) >= 0, "valid code violates a row (%s)" % ((q, n, d, w),))
                stats["rows"] += 1
            if not w and q == 2 and len(code) % 2 == 1:
                for k in range(1, n + 1):
                    row = {sp.pairs[i]: len(code) * sp.eig(k, i) for i in sp.allowed}
                    row[sp.zero] -= 1
                    need(dot(row, x) >= 0, "odd-size row violated")
                    stats["odd_rows"] += 1
    return stats


# ----------------------------------------------------------------------------
# Certificate verification
# ----------------------------------------------------------------------------

_SPACES = {}


def space_for(params):
    key = tuple(params)
    if key not in _SPACES:
        _SPACES[key] = Space(*key)
    return _SPACES[key]


STATEMENT_KEYS = {"id", "params", "level", "lp", "bound", "upper", "tag", "witness"}
DOC_KEYS = {"statement", "lp_primal", "lp_dual", "den", "linear", "cuts", "matrices", "slacks", "words"}


def check_statement(st):
    need(type(st) is dict and set(st) == STATEMENT_KEYS, "statement fields")
    need(type(st["params"]) is list and len(st["params"]) == 4, "params")
    q, n, d, w = [uint(x) for x in st["params"]]
    need(q in (2, 3, 4) and 1 <= d <= n <= 24, "param range")
    if w:
        need(q == 2 and d % 2 == 0 and d <= 2 * w <= n, "Johnson param range")
    need(st["level"] in ("base", "cut", "odd"), "level")
    need(st["tag"] == "N0", "tag")
    base = ("J-%d-%d-%d" % (n, d, w)) if w else ("H%d-%d-%d" % (q, n, d))
    want = base + ("" if st["level"] == "base" else "-" + st["level"])
    need(type(st["id"]) is str and st["id"] == want, "id binding")
    B = rat(st["bound"])
    LPv = rat(st["lp"])
    U = uint(st["upper"])
    need(Fraction(1) <= B <= LPv, "bound range")
    need(U == floor_frac(B), "upper is floor of bound")
    need(type(st["witness"]) is str, "witness type")
    if st["level"] == "odd":
        need(q == 2 and not w and (U + 1) % 2 == 1, "odd scope")
    return (q, n, d, w)


def check_lp(sp, doc, st):
    lpr = sp.lp_rows()
    need(type(doc["lp_primal"]) is list and len(doc["lp_primal"]) == len(sp.allowed) - 1, "lp_primal")
    need(type(doc["lp_dual"]) is list and len(doc["lp_dual"]) == sp.m, "lp_dual")
    p = {sp.zero: Fraction(1)}
    for i, s in zip(sp.allowed[1:], doc["lp_primal"]):
        p[sp.pairs[i]] = rat(s)
        need(p[sp.pairs[i]] >= 0, "primal nonnegativity")
    for row in lpr:
        need(dot(row, p) >= 0, "primal Delsarte row")
    y = [rat(s) for s in doc["lp_dual"]]
    need(all(t >= 0 for t in y), "dual nonnegativity")
    for i in sp.allowed[1:]:
        need(sp.v[i] + sum(yk * row[sp.pairs[i]] for yk, row in zip(y, lpr)) <= 0, "dual row")
    primal_val = sum(sp.v[i] * p[sp.pairs[i]] for i in sp.allowed)
    dual_val = 1 + sum(y)
    need(primal_val == dual_val == rat(st["lp"]), "LP optimum equality")
    return primal_val


def check_witness(sp, words, st):
    q, n, d, w = sp.q, sp.n, sp.d, sp.w
    if not st["witness"]:
        need(words == [], "words without witness")
        return None
    need(type(words) is list and len(words) == st["upper"], "witness cardinality")
    alphabet = "".join(str(s) for s in range(q))
    for s in words:
        need(type(s) is str and len(s) == n and all(ch in alphabet for ch in s), "word format")
        if w:
            need(s.count("1") == w, "constant weight")
    need(len(set(words)) == len(words), "duplicate codeword")
    mind = None
    if q == 2:
        ints = [int(s, 2) for s in words]
        for a in range(len(ints)):
            x = ints[a]
            for b in range(a + 1, len(ints)):
                dd = (x ^ ints[b]).bit_count()
                if mind is None or dd < mind:
                    mind = dd
    else:
        planes = []
        for s in words:
            planes.append(tuple(sum(1 << k for k, ch in enumerate(s) if ch == str(sym)) for sym in range(q)))
        for a in range(len(planes)):
            pa = planes[a]
            for b in range(a + 1, len(planes)):
                pb = planes[b]
                eq = 0
                for sym in range(q):
                    eq |= pa[sym] & pb[sym]
                dd = n - eq.bit_count()
                if mind is None or dd < mind:
                    mind = dd
    need(mind is not None and mind >= d, "witness minimum distance")
    return mind


def check_certificate(doc, st):
    need(type(doc) is dict and set(doc) == DOC_KEYS, "certificate fields")
    need(doc["statement"] == st, "statement binding")
    params = check_statement(st)
    sp = space_for(params)
    level = st["level"]
    upper = st["upper"]
    lpv = check_lp(sp, doc, st)
    den = uint(doc["den"])
    need(den > 0, "denominator")
    f = defaultdict(int)
    # Delsarte multipliers
    need(type(doc["linear"]) is list and len(doc["linear"]) == sp.m, "linear length")
    for row, mu in zip(sp.lp_rows(), doc["linear"]):
        uint(mu)
        for L, c in row.items():
            f[L] += mu * c
    # Cuts
    need(type(doc["cuts"]) is dict, "cuts type")
    used_caps = set()
    kinds = Counter()
    for name, mu in sorted(doc["cuts"].items()):
        uint(mu)
        row = sp.cut_row(name, level, upper, used_caps)
        kinds[name.split(".")[0]] += 1
        for L, c in row.items():
            need(L in sp.K, "cut touches non-orbit")
            f[L] += mu * c
    # Blocks
    blocks = sp.blocks()
    need(type(doc["matrices"]) is dict and set(doc["matrices"]) == set(blocks), "block inventory")
    positions = positive = 0
    for key in sorted(blocks):
        rows, forms = blocks[key]
        Y = doc["matrices"][key]
        need(type(Y) is list and len(Y) == len(rows), "block dimension")
        rank = psd_rank(Y)
        positions += len(rows)
        positive += rank
        dim = len(rows)
        for u in range(dim):
            Yu = Y[u]
            Fu = forms[u]
            for v in range(dim):
                y = Yu[v]
                if y:
                    for L, c in Fu[v].items():
                        f[L] += y * c
    # Dual inequalities, slack reproduction, bound
    need(type(doc["slacks"]) is dict, "slacks type")
    want_keys = {lab_str(L) for L in sp.free}
    need(set(doc["slacks"]) == want_keys, "slack orbit inventory")
    mismatches = 0
    min_slack = None
    for L in sp.free:
        if L in sp.pair_index:
            sl = Fraction(-f[L], den * sp.v[sp.pair_index[L]]) - 1
        else:
            sl = Fraction(-f[L], den)
        need(sl >= 0, "dual inequality violated at " + lab_str(L))
        if sl != rat(doc["slacks"][lab_str(L)]):
            mismatches += 1
        if min_slack is None or sl < min_slack:
            min_slack = sl
    bound = 1 + Fraction(f[sp.zero], den)
    need(f.keys() <= set(sp.K), "stray label")
    need(bound == rat(st["bound"]), "dual objective differs from claimed bound")
    need(mismatches == 0, "advertised slack mismatch")
    need(floor_frac(bound) == upper, "floor")
    mind = check_witness(sp, doc["words"], st)
    return dict(
        id=st["id"], params=list(params), level=level, lp=str(lpv), bound=str(bound), upper=upper,
        lp_floor=floor_frac(lpv), gain=floor_frac(lpv) - upper,
        blocks=len(blocks), pivot_positions=positions, positive_pivots=positive,
        free_orbits=len(sp.free), cuts=dict(sorted(kinds.items())),
        cut_multipliers=len(doc["cuts"]), min_slack=str(min_slack),
        witness=st["witness"], witness_words=len(doc["words"]), witness_min_distance=mind,
    ), used_caps


# ----------------------------------------------------------------------------
# Distance-6 constant-weight colouring lower bounds
# ----------------------------------------------------------------------------


def qr_colouring(n, w, p):
    need(p % 2 == 1 and n <= p, "labels must be distinct residues mod odd p")
    classes = defaultdict(list)
    for c in combinations(range(n), w):
        key = (sum(c) % p, sum(x * x for x in c) % p)
        classes[key].append(sum(1 << x for x in c))
    total = comb(n, w)
    pigeon = -(-total // (p * p))
    best_key = max(sorted(classes), key=lambda k: len(classes[k]))
    big = classes[best_key]
    mind = None
    for a in range(len(big)):
        for b in range(a + 1, len(big)):
            dd = 2 * (w - (big[a] & big[b]).bit_count())
            if mind is None or dd < mind:
                mind = dd
    need(mind >= 6, "colour class distance")
    need(len(big) >= pigeon, "pigeonhole")
    # verify the lemma on every class with sampled exhaustive checks of 40 classes
    sample = sorted(classes)[:: max(1, len(classes) // 40)]
    for key in sample:
        cl = classes[key]
        for a in range(len(cl)):
            for b in range(a + 1, len(cl)):
                need(2 * (w - (cl[a] & cl[b]).bit_count()) >= 6, "lemma violated")
    return dict(n=n, d=6, w=w, p=p, subsets=total, classes=len(classes), pigeonhole=pigeon,
                largest_class=len(big), largest_class_min_distance=mind,
                classes_checked_exhaustively=len(sample) + 1)


# ----------------------------------------------------------------------------
# Driver
# ----------------------------------------------------------------------------


def read_file(path):
    need(os.path.isfile(path) and not os.path.islink(path), "regular file expected: " + path)
    with open(path, "rb") as fh:
        return fh.read(8_000_001)


def main(argv):
    snap = argv[1] if len(argv) > 1 else DEFAULT_SNAPSHOT
    out_path = argv[2] if len(argv) > 2 else DEFAULT_REPORT
    report = dict(tool="blinded_recheck_classical_terwilliger", arithmetic="int/Fraction only")

    # 1. integrity: SHA256SUMS covers every file, and every digest matches
    sums = {}
    for line in read_file(os.path.join(snap, "SHA256SUMS")).decode("ascii").splitlines():
        hx, name = line.split(None, 1)
        name = name.lstrip("*")
        need(re.fullmatch(r"[0-9a-f]{64}", hx) is not None and name not in sums, "SHA256SUMS line")
        sums[name] = hx
    present = []
    for root, dirs, files in os.walk(snap):
        dirs.sort()
        for fn in sorted(files):
            rel = os.path.relpath(os.path.join(root, fn), snap)
            if rel != "SHA256SUMS":
                present.append(rel)
    need(sorted(present) == sorted(sums), "SHA256SUMS coverage")
    for rel in sorted(present):
        need(hashlib.sha256(read_file(os.path.join(snap, rel))).hexdigest() == sums[rel],
             "digest mismatch " + rel)
    report["integrity"] = dict(files=len(present), all_digests_match=True)

    # 2. first-principles self tests
    report["selftest"] = dict(
        block_congruence_entries=selftest_block_congruence(),
        eigenvector_checks=selftest_eigenvectors(),
        shell_enumeration_checks=selftest_shells(),
        code_tests=selftest_codes(),
    )
    print("self-tests:", json.dumps(report["selftest"], sort_keys=True))

    # 3. manifest and certificates
    mraw = read_file(os.path.join(snap, "manifest.json"))
    manifest = strict_json(mraw)
    need(type(manifest) is list and manifest, "manifest type")
    names = []
    for rec in manifest:
        need(type(rec) is dict and set(rec) == {"sha256", "statement"}, "manifest record")
        need(type(rec["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", rec["sha256"]) is not None,
             "manifest digest syntax")
        check_statement(rec["statement"])
        names.append(rec["statement"]["id"] + ".json")
    cdir = os.path.join(snap, "certificates")
    need(os.path.isdir(cdir) and not os.path.islink(cdir), "certificate directory")
    need(names == sorted(set(names)) == sorted(os.listdir(cdir)), "certificate inventory")
    results = []
    all_caps = set()
    for rec in manifest:
        raw = read_file(os.path.join(cdir, rec["statement"]["id"] + ".json"))
        need(hashlib.sha256(raw).hexdigest() == rec["sha256"], "certificate digest")
        res, caps = check_certificate(strict_json(raw), rec["statement"])
        results.append(res)
        all_caps |= caps
    report["manifest_sha256"] = hashlib.sha256(mraw).hexdigest()

    # 4. cap instances: exact maxima where small enough (soundness spot check)
    cap_rows = []
    for d, G in sorted(all_caps):
        words = instance_words(G)
        exact = exact_max_code(d, G) if words <= 120 else None
        bound = maxcode(d, G)
        if exact is not None:
            need(bound >= exact, "cap below exact maximum (unsound)")
        cap_rows.append(dict(d=d, groups=[list(map(list, g)) for g in G], words=words,
                             cap=bound, exact=exact))
    report["cap_instances"] = dict(
        distinct=len(cap_rows),
        exact_checked=sum(1 for r in cap_rows if r["exact"] is not None),
        tight=sum(1 for r in cap_rows if r["exact"] is not None and r["exact"] == r["cap"]),
        rows=cap_rows,
    )

    # 5. aggregate claims
    by_params = defaultdict(list)
    for r in results:
        by_params[tuple(r["params"])].append(r)
    fam = Counter()
    for r in results:
        q, n, d, w = r["params"]
        fam["J" if w else "H%d" % q] += 1
    base_gain = sum(1 for ps in by_params.values() if any(r["gain"] > 0 and r["level"] == "base" for r in ps))
    any_gain = sum(1 for ps in by_params.values() if any(r["gain"] > 0 for r in ps))
    totals = dict(
        certificates=len(results),
        parameter_sets=len(by_params),
        certificates_by_family=dict(sorted(fam.items())),
        parameter_sets_with_base_gain=base_gain,
        parameter_sets_with_any_gain=any_gain,
        certificates_with_gain=sum(1 for r in results if r["gain"] > 0),
        sharp_witnesses=sum(1 for r in results if r["witness"]),
        witness_words=sum(r["witness_words"] for r in results),
        dual_blocks=sum(r["blocks"] for r in results),
        free_orbits=sum(r["free_orbits"] for r in results),
        pivot_positions=sum(r["pivot_positions"] for r in results),
        positive_pivots=sum(r["positive_pivots"] for r in results),
        cut_multipliers=sum(r["cut_multipliers"] for r in results),
        all_tags_N0=True,
        all_slacks_reproduced_exactly=True,
    )
    report["totals"] = totals
    report["certificates"] = results
    claimed = dict(certificates=101, parameter_sets=71, parameter_sets_with_base_gain=46,
                   parameter_sets_with_any_gain=53, certificates_with_gain=75, sharp_witnesses=20,
                   witness_words=13747, dual_blocks=4828, free_orbits=10464, pivot_positions=25710,
                   positive_pivots=17990)
    report["claim_comparison"] = {k: dict(claimed=v, recomputed=totals[k], match=totals[k] == v)
                                  for k, v in claimed.items()}

    # 6. distance-6 colouring lower bounds
    report["distance6_colouring"] = [qr_colouring(22, 6, 23), qr_colouring(23, 7, 23), qr_colouring(24, 8, 29)]
    upper_cut = {r["id"]: r["upper"] for r in results}
    for row, cid in zip(report["distance6_colouring"], ["J-22-6-6-cut", "J-23-6-7-cut", "J-24-6-8-cut"]):
        row["certified_upper"] = upper_cut[cid]
        need(row["largest_class"] <= row["certified_upper"], "lower bound exceeds certified upper bound")

    report["verdict"] = "ALL_CHECKS_PASSED" if all(c["match"] for c in report["claim_comparison"].values()) else "COUNT_MISMATCH"
    data = json.dumps(report, indent=1, sort_keys=True) + "\n"
    with open(out_path, "w", encoding="ascii") as fh:
        fh.write(data)
    print("certificates verified:", totals["certificates"], "parameter sets:", totals["parameter_sets"])
    print("dual blocks:", totals["dual_blocks"], "pivot positions:", totals["pivot_positions"],
          "positive pivots:", totals["positive_pivots"], "free orbits:", totals["free_orbits"])
    print("witnesses:", totals["sharp_witnesses"], "words:", totals["witness_words"],
          "gains (base/any/certs):", base_gain, any_gain, totals["certificates_with_gain"])
    print("cap instances:", len(cap_rows), "exact-checked:", report["cap_instances"]["exact_checked"])
    print("distance-6 colouring:", [(r["n"], r["w"], r["p"], r["pigeonhole"], r["largest_class"])
                                    for r in report["distance6_colouring"]])
    print("claim comparison:", "all match" if report["verdict"] == "ALL_CHECKS_PASSED" else
          json.dumps(report["claim_comparison"], sort_keys=True))
    print("report sha256:", hashlib.sha256(data.encode("ascii")).hexdigest())
    print("VERDICT:", report["verdict"])
    return 0 if report["verdict"] == "ALL_CHECKS_PASSED" else 1


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Reject as exc:
        print("REJECTED:", exc)
        sys.exit(2)
