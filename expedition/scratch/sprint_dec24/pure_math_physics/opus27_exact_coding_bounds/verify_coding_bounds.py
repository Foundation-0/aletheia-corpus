#!/usr/bin/env python3
"""Exact verifier for semidefinite code-bound certificates.

Pure Python standard library only: int, fractions.Fraction, math.comb,
itertools, json, hashlib, ast, sys, os.  No floating point, no true division,
no assert statements.

Two families of certificates are supported:

  family "cw" : binary constant-weight codes A(n,d,w), three-point
                (Schrijver / Terwilliger-algebra) semidefinite bound with the
                Delsarte inequalities and elementary linear inequalities.
  family "qary": q-ary codes A_q(n,d), three-point
                (Gijswijt-Schrijver-Tanaka) semidefinite bound with the
                Delsarte inequalities and elementary linear inequalities.

For every certificate the verifier rebuilds the whole program from (n,d,w) or
(n,q,d) alone, reads exact rational dual matrices Q_b and multipliers mu_r,
checks Q_b PSD by exact LDL^T, mu_r >= 0, computes for every variable v the
exact coefficient F_v of x_v in  obj(x) + sum_b <Q_b, M_b(x)> + sum_r mu_r g_r(x),
requires F_v == 0 exactly for all v other than the normalising variable x_0
(so the left side is the constant F_zero + sum_r mu_r * const_r for every x),
and recomputes that constant as the bound.  The bound
must equal the claimed rational exactly and its floor must equal the claimed
integer.  Tight reference certificates additionally carry an explicit code
(constructed here from a generator) whose size and minimum distance are checked.

Usage:  python3 -I -B verify_coding_bounds.py [certificate_dir]
"""
import ast
import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction
from math import comb

ALLOWED_IMPORTS = {"ast", "hashlib", "itertools", "json", "os", "sys", "fractions", "math"}


class VerificationError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# 0. Source self-audit
# ---------------------------------------------------------------------------
def audit_source(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            problems.append("float/complex literal at line %d" % node.lineno)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            problems.append("true division at line %d" % node.lineno)
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            problems.append("true division (augmented) at line %d" % node.lineno)
        if isinstance(node, ast.Assert):
            problems.append("assert statement at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in ALLOWED_IMPORTS:
                    problems.append("non-allowed import %s" % a.name)
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                problems.append("non-allowed import from %s" % node.module)
        if isinstance(node, ast.Name) and node.id == "float":
            problems.append("use of float() at line %d" % node.lineno)
    return problems


# ---------------------------------------------------------------------------
# 1. Combinatorial helpers
# ---------------------------------------------------------------------------
def C(a, b):
    if a < 0 or b < 0 or b > a:
        return 0
    return comb(a, b)


def sgn(e):
    """(-1)**e as an int for any integer e (avoids float results for negative e)."""
    return -1 if e % 2 else 1


def ipow(b, e):
    require(e >= 0, "negative exponent")
    return b ** e


def fact(m):
    r = 1
    for k in range(2, m + 1):
        r *= k
    return r


def beta(m, a, b, k, t):
    """Schrijver's (unnormalised) block coefficient for the Boolean lattice of an m-set."""
    return sum(sgn(u - t) * C(u, t) * C(m - 2 * k, u - k) * C(m - k - u, a - u) * C(m - k - u, b - u)
               for u in range(t, m + 1))


def eberlein(n, w, s, k):
    """Eigenvalue of the distance-s graph of J(n,w) on the k-th eigenspace."""
    return sum(sgn(h) * C(k, h) * C(w - k, s - h) * C(n - w - k, s - h) for h in range(0, s + 1))


def krawtchouk(n, q, s, k):
    return sum(sgn(h) * ipow(q - 1, s - h) * C(k, h) * C(n - k, s - h) for h in range(0, s + 1))


def gst_g(q, t, p, a):
    tot = 0
    for g in range(0, min(p, a) + 1):
        c = C(a, g) * C(t - a, p - g)
        if c:
            tot += sgn(a - g) * c * ipow(q - 2, t - a - p + g)
    return tot


# ---------------------------------------------------------------------------
# 2. Program builders.  Every variable, block and linear constraint has a
#    canonical string identifier so certificates cannot silently re-index.
# ---------------------------------------------------------------------------
def _venn_key(n, w, i, j, p, q):
    reg = {"BXY": p, "BX": w - i - p, "BY": w - j - p, "XY": q, "B": i + j - w + p, "X": i - q, "Y": j - q}
    order = ("BXY", "BX", "BY", "XY", "B", "X", "Y")
    best = None
    for perm in itertools.permutations("BXY"):
        mp = dict(zip("BXY", perm))
        key = []
        for S in order:
            img = "".join(sorted((mp[c] for c in S), key="BXY".index))
            key.append(reg[img])
        key = tuple(key)
        if best is None or key < best:
            best = key
    return "cw:" + ",".join(str(z) for z in best)


def build_cw(n, d, w):
    require(isinstance(n, int) and isinstance(d, int) and isinstance(w, int), "cw parameters must be int")
    require(2 <= d and 1 <= w and 2 * w <= n <= 64 and d % 2 == 0, "cw parameters out of supported range")
    delta = d // 2
    tmap = {}
    for i in range(0, w + 1):
        for j in range(0, w + 1):
            for p in range(max(0, w - i - j), min(w - i, w - j) + 1):
                for q in range(max(0, i + j - (n - w)), min(i, j) + 1):
                    s = w - p - q
                    if any(0 < z < delta for z in (i, j, s)):
                        tmap[(i, j, p, q)] = None
                    else:
                        tmap[(i, j, p, q)] = _venn_key(n, w, i, j, p, q)
    variables = sorted(set(v for v in tmap.values() if v is not None))
    dist = {}
    for (i, j, p, q), v in tmap.items():
        if v is not None:
            dist.setdefault(v, set()).add(tuple(sorted((i, j, w - p - q))))

    def pair(s):
        return tmap.get((0, s, w - s, 0))

    zero = pair(0)
    obj = {}
    for s in range(0, w + 1):
        v = pair(s)
        if v is not None:
            obj[v] = obj.get(v, 0) + C(w, s) * C(n - w, s)
    blocks = {}
    for k in range(0, w // 2 + 1):
        for l in range(0, (n - w) // 2 + 1):
            R = list(range(max(k, l), min(w - k, n - w - l) + 1))
            if not R:
                continue
            L = len(R)
            A = {}
            for a, i in enumerate(R):
                for b, j in enumerate(R):
                    for p in range(max(0, w - i - j), min(w - i, w - j) + 1):
                        for q in range(max(0, i + j - (n - w)), min(i, j) + 1):
                            v = tmap[(i, j, p, q)]
                            if v is None:
                                continue
                            co = beta(w, w - i, w - j, k, p) * beta(n - w, i, j, l, q)
                            if co == 0:
                                continue
                            if v not in A:
                                A[v] = [[0] * L for _ in range(L)]
                            A[v][a][b] += co
            A = {v: M for v, M in A.items() if any(c != 0 for r in M for c in r)}
            blocks["%d,%d" % (k, l)] = (L, A)
    lin = {}
    pairdist = {}
    for s in range(0, w + 1):
        if pair(s) is not None:
            pairdist[s] = pair(s)
    for v in variables:
        if v != zero:
            lin["nonneg:" + v] = (0, {v: 1})
            lin["le1:" + v] = (1, {v: -1})
        for tri in dist[v]:
            for s in set(tri):
                u = pairdist.get(s)
                if u is not None and u != v:
                    lin["lepair:%s:%d" % (v, s)] = (0, {u: 1, v: -1})
            for (a, b) in ((tri[0], tri[1]), (tri[0], tri[2]), (tri[1], tri[2])):
                cd = {v: 1}
                for s in (a, b):
                    u = pairdist.get(s)
                    if u is not None:
                        cd[u] = cd.get(u, 0) - 1
                cd = {x: y for x, y in cd.items() if y != 0}
                if cd and set(cd) != {zero}:   # 1 - x_0 >= 0 is identically 0 at x_0 = 1: omitted
                    lin["incl:%s:%d:%d" % (v, a, b)] = (1, cd)
    for kk in range(1, w + 1):
        cd = {}
        for s, u in pairdist.items():
            cd[u] = cd.get(u, 0) + eberlein(n, w, s, kk)
        cd = {x: y for x, y in cd.items() if y != 0}
        if cd:
            lin["delsarte:%d" % kk] = (0, cd)
    J0 = C(n, w)
    cd = {}
    for s, u in pairdist.items():
        cd[u] = cd.get(u, 0) - C(w, s) * C(n - w, s)
    lin["triv"] = (J0, cd)
    return dict(family="cw", variables=variables, zero=zero, obj=obj, blocks=blocks, lin=lin)


def build_qary(n, q, d):
    require(isinstance(n, int) and isinstance(q, int) and isinstance(d, int), "qary parameters must be int")
    require(3 <= q <= 8 and 2 <= d <= n <= 24, "qary parameters out of supported range")
    tmap = {}
    for i in range(n + 1):
        for j in range(n + 1):
            for t in range(max(0, i + j - n), min(i, j) + 1):
                for p in range(0, t + 1):
                    P = (n - i - j + t, j - t, i - t, p, t - p)
                    if min(P) < 0:
                        continue
                    s = P[1] + P[2] + P[4]
                    if any(0 < z < d for z in (i, j, s)):
                        tmap[(i, j, t, p)] = None
                    else:
                        tri = sorted(P[1:4])
                        tmap[(i, j, t, p)] = "q:%d,%d,%d|%d" % (tri[0], tri[1], tri[2], P[4])
    variables = sorted(set(v for v in tmap.values() if v is not None))
    dist = {}
    for (i, j, t, p), v in tmap.items():
        if v is not None:
            dist.setdefault(v, set()).add(tuple(sorted((i, j, i + j - t - p))))

    def pair(s):
        return tmap.get((0, s, 0, 0))

    zero = pair(0)
    obj = {}
    for s in range(n + 1):
        v = pair(s)
        if v is not None:
            obj[v] = obj.get(v, 0) + C(n, s) * (q - 1) ** s
    blocks = {}
    for a in range(0, n + 1):
        for k in range(a, n + 1):
            if k > n + a - k:
                continue
            R = list(range(k, n + a - k + 1))
            L = len(R)
            A = {}
            for ai, i in enumerate(R):
                for bj, j in enumerate(R):
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        b = beta(n - a, i - a, j - a, k - a, t - a)
                        if b == 0:
                            continue
                        for p in range(0, t + 1):
                            v = tmap.get((i, j, t, p))
                            if v is None:
                                continue
                            g = gst_g(q, t, p, a)
                            if g == 0:
                                continue
                            if v not in A:
                                A[v] = [[0] * L for _ in range(L)]
                            A[v][ai][bj] += b * g * (q - 1) ** (n - t)
            A = {v: M for v, M in A.items() if any(c != 0 for r in M for c in r)}
            blocks["%d,%d" % (a, k)] = (L, A)
    lin = {}
    pairdist = {}
    for s in range(n + 1):
        if pair(s) is not None:
            pairdist[s] = pair(s)
    for v in variables:
        if v != zero:
            lin["nonneg:" + v] = (0, {v: 1})
            lin["le1:" + v] = (1, {v: -1})
        for tri in dist[v]:
            for s in set(tri):
                u = pairdist.get(s)
                if u is not None and u != v:
                    lin["lepair:%s:%d" % (v, s)] = (0, {u: 1, v: -1})
            for (x, y) in ((tri[0], tri[1]), (tri[0], tri[2]), (tri[1], tri[2])):
                cd = {v: 1}
                for s in (x, y):
                    u = pairdist.get(s)
                    if u is not None:
                        cd[u] = cd.get(u, 0) - 1
                cd = {aa: bb for aa, bb in cd.items() if bb != 0}
                if cd and set(cd) != {zero}:   # 1 - x_0 >= 0 is identically 0 at x_0 = 1: omitted
                    lin["incl:%s:%d:%d" % (v, x, y)] = (1, cd)
    for kk in range(1, n + 1):
        cd = {}
        for s, u in pairdist.items():
            cd[u] = cd.get(u, 0) + krawtchouk(n, q, s, kk)
        cd = {aa: bb for aa, bb in cd.items() if bb != 0}
        if cd:
            lin["delsarte:%d" % kk] = (0, cd)
    J0 = q ** (n - d + 1)  # Singleton bound
    cd = {}
    for s, u in pairdist.items():
        cd[u] = cd.get(u, 0) - C(n, s) * (q - 1) ** s
    lin["triv"] = (J0, cd)
    return dict(family="qary", variables=variables, zero=zero, obj=obj, blocks=blocks, lin=lin)


def build(params):
    fam = params.get("family")
    if fam == "cw":
        return build_cw(params["n"], params["d"], params["w"])
    if fam == "qary":
        return build_qary(params["n"], params["q"], params["d"])
    raise VerificationError("unknown family %r" % (fam,))


# ---------------------------------------------------------------------------
# 3. Exact linear algebra
# ---------------------------------------------------------------------------
def is_psd(M):
    """Exact PSD test of a symmetric rational matrix by LDL^T with zero-pivot handling."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    for i in range(n):
        piv = A[i][i]
        if piv < 0:
            return False
        if piv == 0:
            for j in range(i + 1, n):
                if A[i][j] != 0:
                    return False
            continue
        for j in range(i + 1, n):
            if A[j][i] == 0:
                continue
            f = A[j][i] * Fraction(piv.denominator, piv.numerator)
            for k in range(i, n):
                A[j][k] -= f * A[i][k]
    return True


def parse_rat(s, what):
    require(isinstance(s, str), "%s: rational must be a string, got %s" % (what, type(s).__name__))
    require(len(s) < 20000, "%s: rational string too long" % what)
    parts = s.split("/")
    require(len(parts) in (1, 2), "%s: malformed rational %r" % (what, s))
    for prt in parts:
        body = prt[1:] if prt.startswith("-") else prt
        require(body.isdigit() and body.isascii(), "%s: malformed rational %r" % (what, s))
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    require(den > 0, "%s: non-positive denominator" % what)
    return Fraction(num, den)


def _reject_float(x):
    raise VerificationError("floating point number in JSON: %s" % x)


def _reject_const(x):
    raise VerificationError("non-finite constant in JSON: %s" % x)


def load_json(path):
    with open(path, "rb") as fh:
        raw = fh.read()
    return json.loads(raw.decode("utf-8"), parse_float=_reject_float, parse_constant=_reject_const), raw


# ---------------------------------------------------------------------------
# 4. Explicit codes for the tight reference checks
# ---------------------------------------------------------------------------
def cyclic_code_binary(n, gpoly_bits):
    """All codewords of the binary cyclic code generated by g (bit i = coeff of x^i)."""
    deg = gpoly_bits.bit_length() - 1
    k = n - deg
    words = []
    for m in range(1 << k):
        c = 0
        for i in range(k):
            if (m >> i) & 1:
                c ^= gpoly_bits << i
        words.append(c)
    return words


def golay23():
    return cyclic_code_binary(23, (1 << 11) | (1 << 9) | (1 << 7) | (1 << 6) | (1 << 5) | (1 << 1) | 1)


def popcount(x):
    return bin(x).count("1")


def explicit_code(spec):
    name = spec.get("construction")
    if name == "golay23_weight7":
        return 23, [c for c in golay23() if popcount(c) == 7]
    if name == "golay24_weight8":
        out = []
        for c in golay23():
            e = c | ((popcount(c) & 1) << 23)
            if popcount(e) == 8:
                out.append(e)
        return 24, out
    if name == "paley12_weight6":
        # Paley: Jacobsthal matrix Q_ij = chi(j-i) over GF(11); H = [[1, 1^T], [-1, Q+I]] is Hadamard.
        # Negating rows 2..12 normalises the first column; the 11 non-trivial rows and their
        # complements give 22 words of weight 6 with pairwise distance >= 6.
        p = 11
        sq = set((x * x) % p for x in range(1, p))
        chi = [0] + [1 if x in sq else -1 for x in range(1, p)]
        words = []
        for i in range(p):
            row = [1] + [-(1 if i == j else chi[(j - i) % p]) for j in range(p)]
            bits = 0
            for idx, e in enumerate(row):
                if e == -1:
                    bits |= 1 << idx
            words.append(bits)
            words.append(bits ^ ((1 << 12) - 1))
        return 12, words
    raise VerificationError("unknown construction %r" % (name,))


def ternary_golay11():
    # generator polynomial x^5 + x^4 + 2x^3 + x^2 + 2 over GF(3) (coefficients low -> high)
    g = [2, 0, 1, 2, 1, 1]
    n, k = 11, 6
    words = []
    for m in itertools.product(range(3), repeat=k):
        c = [0] * n
        for i, mi in enumerate(m):
            if mi:
                for j, gj in enumerate(g):
                    c[i + j] = (c[i + j] + mi * gj) % 3
        words.append(tuple(c))
    return words


def check_explicit(fam, params, spec, claimed_size):
    if fam == "cw":
        n, words = explicit_code(spec)
        require(n == params["n"], "explicit code length mismatch")
        require(len(set(words)) == len(words), "explicit code has repeated words")
        require(all(popcount(c) == params["w"] for c in words), "explicit code weight mismatch")
        md = min(popcount(a ^ b) for a, b in itertools.combinations(words, 2))
        require(md >= params["d"], "explicit code minimum distance %d < %d" % (md, params["d"]))
        require(len(words) == claimed_size, "explicit code size %d != claimed %d" % (len(words), claimed_size))
        return len(words), md
    if fam == "qary":
        require(spec.get("construction") == "ternary_golay11" and params["q"] == 3 and params["n"] == 11,
                "unknown q-ary construction")
        words = ternary_golay11()
        require(len(set(words)) == len(words), "explicit code has repeated words")
        md = min(sum(1 for x in c if x) for c in words if any(c))  # linear code: min distance = min weight
        require(md >= params["d"], "explicit code minimum distance too small")
        require(len(words) == claimed_size, "explicit code size mismatch")
        return len(words), md
    raise VerificationError("bad family for explicit code")


# ---------------------------------------------------------------------------
# 5. Self-tests of the block-diagonalisation formulas (exact, small cases)
# ---------------------------------------------------------------------------
def selftest_boolean(m):
    """Check that M^t_{a,b} -> (beta blocks) is multiplicative on the Terwilliger algebra of the m-cube."""
    subsets = list(range(1 << m))
    size = [popcount(x) for x in subsets]
    triples = [(a, b, t) for a in range(m + 1) for b in range(m + 1) for t in range(min(a, b) + 1) if a + b - t <= m]
    # structure constants via brute force
    for (a, b, t) in triples:
        for (b2, c, t2) in triples:
            if b2 != b:
                continue
            Xs = [X for X in subsets if size[X] == a]
            Zs = [Z for Z in subsets if size[Z] == c]
            coef = {}
            seen = {}
            for X in Xs:
                for Z in Zs:
                    tt = popcount(X & Z)
                    if tt in seen:
                        continue
                    cnt = 0
                    for Y in subsets:
                        if size[Y] == b and popcount(X & Y) == t and popcount(Y & Z) == t2:
                            cnt += 1
                    seen[tt] = cnt
            for k in range(0, m // 2 + 1):
                if not (k <= a <= m - k and k <= b <= m - k and k <= c <= m - k):
                    continue
                cb = C(m - 2 * k, b - k)
                lhs = Fraction(beta(m, a, b, k, t) * beta(m, b, c, k, t2), cb)
                rhs = sum(cnt * beta(m, a, c, k, tt) for tt, cnt in seen.items())
                require(lhs == rhs, "Boolean block formula fails multiplicativity (m=%d)" % m)
    # trace identity for the identity matrices M^a_{a,a}
    for a in range(m + 1):
        tot = sum(C(m, k) - (C(m, k - 1) if k else 0) for k in range(0, min(a, m - a) + 1)
                  if beta(m, a, a, k, a) == C(m - 2 * k, a - k))
        require(tot == C(m, a), "Boolean block formula: identity not mapped to identity (m=%d)" % m)
    return True


def selftest_gst(n, q):
    """Check multiplicativity of the GST block map on the Terwilliger algebra of H(n,q), brute force."""
    words = list(itertools.product(range(q), repeat=n))

    def key(X, Y):
        i = sum(1 for x in X if x)
        j = sum(1 for y in Y if y)
        t = sum(1 for x, y in zip(X, Y) if x and y)
        p = sum(1 for x, y in zip(X, Y) if x and x == y)
        return (i, j, t, p)

    keys = sorted(set(key(X, Y) for X in words for Y in words))

    def alpha_num(i, j, t, p, a, k):
        # unnormalised: beta_u * g * (q-1)^(n-t); normalised = this / (D_i D_j), D_i^2 = c_i (q-1)^(n-i)
        b = beta(n - a, i - a, j - a, k - a, t - a) if t >= a else 0
        return b * gst_g(q, t, p, a) * (q - 1) ** (n - t)

    rep = {}
    for X in words:
        for Y in words:
            rep.setdefault(key(X, Y), (X, Y))
    for k1 in keys:
        for k2 in keys:
            if k1[1] != k2[0]:
                continue
            (i, j, t, p), (_, l, t2, p2) = k1, k2
            # product (M_k1 M_k2)[X,Z] depends on key(X,Z)
            prod = {}
            for X in words:
                if sum(1 for x in X if x) != i:
                    continue
                for Z in words:
                    kz = key(X, Z)
                    if kz[1] != l or kz in prod:
                        continue
                    prod[kz] = sum(1 for Y in words if key(X, Y) == k1 and key(Y, Z) == k2)
                break
            for a in range(0, n + 1):
                for kk in range(a, n + 1):
                    if kk > n + a - kk:
                        continue
                    if not (kk <= i <= n + a - kk and kk <= j <= n + a - kk and kk <= l <= n + a - kk):
                        continue
                    cj = C(n - a - 2 * (kk - a), j - kk) * (q - 1) ** (n - j)
                    lhs = Fraction(alpha_num(i, j, t, p, a, kk) * alpha_num(j, l, t2, p2, a, kk), cj)
                    rhs = sum(cnt * alpha_num(i, l, kz[2], kz[3], a, kk) for kz, cnt in prod.items())
                    require(lhs == rhs, "GST block formula fails multiplicativity (n=%d,q=%d)" % (n, q))
    return True


# ---------------------------------------------------------------------------
# 6. Certificate verification
# ---------------------------------------------------------------------------
def verify_certificate(path):
    cert, raw = load_json(path)
    require(isinstance(cert, dict), "certificate must be a JSON object")
    for key in ("id", "family", "params", "claim", "dual"):
        require(key in cert, "missing field %s" % key)
    fam = cert["family"]
    params = cert["params"]
    require(isinstance(params, dict), "params must be an object")
    require(params.get("family") == fam, "family mismatch")
    for k, v in params.items():
        if k != "family":
            require(isinstance(v, int) and not isinstance(v, bool), "parameter %s must be an integer" % k)
    prog = build(params)
    claim = cert["claim"]
    require(isinstance(claim, dict), "claim must be an object")
    bound_claim = parse_rat(claim.get("bound"), "claim.bound")
    int_claim = claim.get("integer_bound")
    require(isinstance(int_claim, int) and not isinstance(int_claim, bool), "claim.integer_bound must be an integer")
    dual = cert["dual"]
    require(isinstance(dual, dict) and set(dual.keys()) == {"blocks", "multipliers"}, "dual must have blocks, multipliers")
    qb = dual["blocks"]
    require(isinstance(qb, dict), "dual.blocks must be an object")
    require(set(qb.keys()) == set(prog["blocks"].keys()), "dual blocks do not match the program blocks")
    F = {v: Fraction(prog["obj"].get(v, 0)) for v in prog["variables"]}
    for bkey, (L, A) in sorted(prog["blocks"].items()):
        Qraw = qb[bkey]
        require(isinstance(Qraw, list) and len(Qraw) == L, "block %s has wrong size" % bkey)
        Q = []
        for r, row in enumerate(Qraw):
            require(isinstance(row, list) and len(row) == L, "block %s row %d has wrong length" % (bkey, r))
            Q.append([parse_rat(x, "Q[%s][%d]" % (bkey, r)) for x in row])
        require(is_psd(Q), "dual block %s is not positive semidefinite" % bkey)
        for v, M in A.items():
            acc = Fraction(0)
            for a in range(L):
                Qa = Q[a]
                Ma = M[a]
                for b in range(L):
                    if Ma[b]:
                        acc += Qa[b] * Ma[b]
            F[v] += acc
    mults = dual["multipliers"]
    require(isinstance(mults, dict), "dual.multipliers must be an object")
    const = Fraction(0)
    for rid, sval in sorted(mults.items()):
        require(rid in prog["lin"], "unknown linear constraint id %r" % rid)
        mu = parse_rat(sval, "mu[%s]" % rid)
        require(mu >= 0, "negative multiplier for %s" % rid)
        c0, coefs = prog["lin"][rid]
        const += mu * c0
        for v, co in coefs.items():
            F[v] += mu * co
    zero = prog["zero"]
    for v in prog["variables"]:
        if v != zero:
            # exact identity: every coefficient except that of the normalising variable cancels
            require(F[v] == 0, "identity fails: coefficient of variable %s is %s, not 0" % (v, fmt_frac(F[v])))
    bound = F[zero] + const
    require(bound == bound_claim, "recomputed bound %s differs from claimed %s" % (bound, bound_claim))
    fl = bound.numerator // bound.denominator
    require(fl == int_claim, "floor of bound (%d) differs from claimed integer bound (%d)" % (fl, int_claim))
    explicit = cert.get("explicit_code")
    lb = None
    if explicit is not None:
        lb, md = check_explicit(fam, params, explicit, int_claim)
    # honesty check: the novelty tag must agree with the integer bound and the prior record
    tag = cert.get("tag")
    prior = cert.get("prior_upper_bound_int")
    require(isinstance(tag, str) and isinstance(prior, int) and not isinstance(prior, bool), "tag / prior_upper_bound_int missing")
    if tag == "N0-tight":
        require(lb is not None and int_claim == prior, "N0-tight tag needs an explicit code and bound == prior")
    elif tag.startswith("N0-reproduction"):
        require(int_claim == prior, "reproduction tag needs bound == prior")
    elif tag.startswith("N0-fractional") or tag.startswith("N0-negative"):
        require(int_claim > prior, "fractional/negative tag needs bound > prior record")
    elif tag.startswith("N1"):
        require(int_claim < prior, "N1 tag needs integer bound strictly below the prior record")
    else:
        raise VerificationError("unknown tag %r" % tag)
    digest = hashlib.sha256(raw).hexdigest()
    return dict(bound=bound, int_bound=int_claim, lb=lb, nvar=len(prog["variables"]),
                nblocks=len(prog["blocks"]), nmult=len(mults), sha=digest, cert=cert)


def fmt_frac(x):
    s = "%d/%d" % (x.numerator, x.denominator)
    return s if len(s) <= 60 else s[:28] + "..." + s[-28:]


def decimal_str(x, digits=6):
    sign = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    frac = x - ip
    scaled = (frac.numerator * 10 ** digits) // frac.denominator
    return "%s%d.%0*d" % (sign, ip, digits, scaled)


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    cdir = argv[1] if len(argv) > 1 else os.path.join(here, "certificates")
    out = []
    probs = audit_source(os.path.abspath(__file__))
    out.append("SOURCE AUDIT (floats, true division, assert, imports): %s" % ("PASS" if not probs else "FAIL " + "; ".join(probs)))
    if probs:
        print("\n".join(out))
        return 2
    for m in (2, 3, 4, 5, 6):
        selftest_boolean(m)
    out.append("SELFTEST Boolean-lattice block formula multiplicative, m=2..6: PASS")
    for (n, q) in ((2, 3), (3, 3), (2, 4)):
        selftest_gst(n, q)
    out.append("SELFTEST GST nonbinary block formula multiplicative, (n,q)=(2,3),(3,3),(2,4): PASS")
    files = sorted(f for f in os.listdir(cdir) if f.endswith(".json"))
    require(files, "no certificates found")
    nfail = 0
    for f in files:
        try:
            r = verify_certificate(os.path.join(cdir, f))
            c = r["cert"]
            line = "PASS %-28s %-5s %-22s bound=%s ~ %s  => <= %d  [vars=%d blocks=%d mults=%d] tag=%s prior_U=%s" % (
                c["id"], c["family"], c.get("name", ""), fmt_frac(r["bound"]), decimal_str(r["bound"]), r["int_bound"],
                r["nvar"], r["nblocks"], r["nmult"], c.get("tag", "?"), c.get("prior_upper_bound", "?"))
            out.append(line)
            if r["lb"] is not None:
                out.append("     explicit code of size %d verified => exact value %d" % (r["lb"], r["int_bound"]))
            out.append("     sha256 %s" % r["sha"])
        except VerificationError as e:
            nfail += 1
            out.append("FAIL %s: %s" % (f, e))
        except (ValueError, KeyError, TypeError, ZeroDivisionError, RecursionError) as e:
            nfail += 1
            out.append("FAIL %s: malformed certificate (%s)" % (f, type(e).__name__))
    out.append("SUMMARY: %d certificates, %d passed, %d failed" % (len(files), len(files) - nfail, nfail))
    print("\n".join(out))
    return 0 if nfail == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
