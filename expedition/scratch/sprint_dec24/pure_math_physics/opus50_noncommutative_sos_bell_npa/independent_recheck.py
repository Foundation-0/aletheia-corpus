#!/usr/bin/env python3
"""independent_recheck.py -- second, ZERO-SHARED-CODE exact re-verification of every certificate.

Nothing is imported from verify_nc_sos_bell.py or the generator.  Different algorithms are used on purpose:
  * normal forms by brute-force exploration of the whole commutation class of a word (breadth-first over
    swaps of adjacent commuting letters), cancelling / annihilating any adjacent reducible pair found
    anywhere in the class, then taking the alphabetically least spelling (letter NAMES, not indices);
  * the Bell / contextuality / DI polynomials are re-typed independently from the published tables;
  * PSD of the Gram matrix: Fraction LDL^T in REVERSED index order (Bareiss forward order in the main
    verifier);  PSD of rho: complex Hermitian LDL^T on Gaussian rationals (real embedding in the verifier);
  * classical bounds by enumerating outcome tables per party/setting (or noncontextual assignments).
Pure standard library, no floats.
"""
import ast
import hashlib
import json
import os
import sys
from fractions import Fraction
from itertools import product

ROOT = os.path.dirname(os.path.abspath(__file__))
CDIR = os.path.join(ROOT, "certificates")

# independently typed inventory (must equal the set of files in certificates/ exactly)
INVENTORY = (
    "A01_CHSH", "A02_tilted_CHSH_alpha_2_7", "A03_tilted_CHSH_alpha_14_17", "A04_Mermin3",
    "A05_Svetlichny3", "A06_GYNI_3party", "A07_Peres_Mermin", "A08_KCBS_pentagon", "A09_Elegance_Gisin",
    "A10_Hardy_paradox", "A11_BC3_chained", "A12_BC4_chained",
    "B01_I3322_L1AB", "B02_I3322_L2", "B03_I3322_L3", "B04_CGLMP3_L1AB", "B05_CGLMP3_L2",
    "B06_CGLMP4_L1AB", "B07_CGLMP4_L2", "B08_I4422_L1AB", "B09_I4422_L2",
    "C01_DI_randomness_CHSH_s46_17", "C02_DI_randomness_CHSH_s14_5", "C03_DI_randomness_CHSH_s82_29",
)


class Bad(Exception):
    pass


def chk(c, m):
    if not c:
        raise Bad(m)


def qdiv(a, b):
    """exact quotient of rationals without the '/' operator"""
    a, b = Fraction(a), Fraction(b)
    chk(b != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


DIGITS = "0123456789"


def nat(x):
    """a genuine JSON integer >= 0 (bool is rejected: type(True) is bool, not int)"""
    chk(type(x) is int and x >= 0, "expected non-negative integer")
    return x


def well_formed_rational(s):
    """hand-written scanner (no regex): -?(0|[1-9]d*)(/[1-9]d*)?  over the whole string"""
    i = 1 if s[:1] == "-" else 0
    num = s[i:].split("/")
    if len(num) > 2:
        return False
    for part in num:
        if not part or any(ch not in DIGITS for ch in part):
            return False
    if num[0][0] == "0" and len(num[0]) > 1:
        return False
    if len(num) == 2 and num[1][0] == "0":
        return False
    return True


def strict_json(raw):
    def pairs(kv):
        d = {}
        for k, v in kv:
            chk(k not in d, "duplicate key " + k)
            d[k] = v
        return d

    def nofloat(x):
        raise Bad("float literal " + x)

    def noconst(x):
        raise Bad("non-finite constant " + x)
    chk(raw.isascii(), "non-ASCII bytes")
    obj = json.loads(raw.decode("ascii"), object_pairs_hook=pairs, parse_float=nofloat, parse_constant=noconst)
    stack = [obj]
    while stack:
        x = stack.pop()
        if isinstance(x, str):
            chk(x.isascii() and x.isprintable(), "non-printable / surrogate / non-ASCII string content")
        elif isinstance(x, dict):
            stack.extend(x.keys())
            stack.extend(x.values())
        elif isinstance(x, list):
            stack.extend(x)
    return obj


def q(s):
    chk(type(s) is str, "rational not a string")
    chk(well_formed_rational(s), "malformed rational " + repr(s))
    if "/" in s:
        a, b = s.split("/")
        r = Fraction(int(a), int(b))
    else:
        r = Fraction(int(s))
    chk(str(r) == s, "non-canonical rational " + s)
    return r


# ------------------------------------------------------------------------------------------------ scenarios
class Scen:
    def __init__(self, kinds, commute, orth):
        self.kinds = kinds              # name -> 'inv' | 'proj'
        self.commute = commute          # f(x, y) -> bool  (x != y)
        self.orth = orth                # f(x, y) -> bool
        self.memo = {}

    def nf(self, word):
        word = tuple(word)
        if word in self.memo:
            return self.memo[word]
        out = self._nf(word)
        self.memo[word] = out
        return out

    def _nf(self, word):
        seen = {word}
        frontier = [word]
        while frontier:
            nxt = []
            for w in frontier:
                for i in range(len(w) - 1):
                    x, y = w[i], w[i + 1]
                    if x == y:
                        if self.kinds[x] == "proj":
                            return self.nf(w[:i + 1] + w[i + 2:])
                        return self.nf(w[:i] + w[i + 2:])
                    if self.orth(x, y):
                        return None
                    if self.commute(x, y):
                        sw = w[:i] + (y, x) + w[i + 2:]
                        if sw not in seen:
                            seen.add(sw)
                            nxt.append(sw)
            frontier = nxt
        return min(seen)


def party_scen(kinds, orth_groups=()):
    grp = {}
    for gi, g in enumerate(orth_groups):
        for n in g:
            grp[n] = gi
    return Scen(kinds, lambda x, y: x[0] != y[0] or (x in grp and y in grp and grp[x] == grp[y]),
                lambda x, y: x in grp and y in grp and grp[x] == grp[y] and x != y)


class P:
    """polynomial: dict word(tuple of names) -> Fraction, kept in normal form of scenario S."""

    def __init__(self, S, d=None):
        self.S = S
        self.d = {}
        for w, c in (d or {}).items():
            self.add(w, c)

    def add(self, w, c):
        w = self.S.nf(w)
        if w is None or c == 0:
            return
        v = self.d.get(w, Fraction(0)) + c
        if v == 0:
            self.d.pop(w, None)
        else:
            self.d[w] = v

    def __add__(self, o):
        r = P(self.S, self.d)
        for w, c in o.d.items():
            r.add(w, c)
        return r

    def __sub__(self, o):
        return self + o.scale(-1)

    def scale(self, k):
        return P(self.S, {w: c * Fraction(k) for w, c in self.d.items()})

    def __mul__(self, o):
        r = P(self.S)
        for w1, c1 in self.d.items():
            for w2, c2 in o.d.items():
                r.add(w1 + w2, c1 * c2)
        return r

    def dag(self):
        r = P(self.S)
        for w, c in self.d.items():
            r.add(tuple(reversed(w)), c)
        return r


def one(S):
    return P(S, {(): Fraction(1)})


def let(S, n):
    return P(S, {(n,): Fraction(1)})


def corr(S, *names):
    r = one(S)
    for n in names:
        r = r * let(S, n)
    return r


def chsh(S):
    return corr(S, "A0", "B0") + corr(S, "A0", "B1") + corr(S, "A1", "B0") - corr(S, "A1", "B1")


def inv_kinds(spec):
    return {n: "inv" for n in spec}


def def_chsh(pr):
    S = party_scen(inv_kinds(["A0", "A1", "B0", "B1"]))
    return S, chsh(S), []


def def_tilted(pr):
    S = party_scen(inv_kinds(["A0", "A1", "B0", "B1"]))
    return S, let(S, "A0").scale(q(pr["alpha"])) + chsh(S), []


def def_mermin(pr):
    S = party_scen(inv_kinds(["A0", "A1", "B0", "B1", "C0", "C1"]))
    return S, corr(S, "A0", "B0", "C0") - corr(S, "A0", "B1", "C1") - corr(S, "A1", "B0", "C1") - corr(S, "A1", "B1", "C0"), []


def def_svet(pr):
    S = party_scen(inv_kinds(["A0", "A1", "B0", "B1", "C0", "C1"]))
    # Mitchell-Popescu-Roberts eq.(4): ABC + ABC' + A'BC - A'BC' + AB'C - AB'C' - A'B'C - A'B'C'
    plus = [("A0", "B0", "C0"), ("A0", "B0", "C1"), ("A1", "B0", "C0"), ("A0", "B1", "C0")]
    minus = [("A1", "B0", "C1"), ("A0", "B1", "C1"), ("A1", "B1", "C0"), ("A1", "B1", "C1")]
    r = P(S)
    for t in plus:
        r = r + corr(S, *t)
    for t in minus:
        r = r - corr(S, *t)
    return S, r, []


def def_gyni(pr):
    S = party_scen({n: "proj" for n in ["A0", "A1", "B0", "B1", "C0", "C1"]})
    r = P(S)
    for x1 in (0, 1):
        for x2 in (0, 1):
            x3 = (x1 + x2) % 2
            guess = {"A": (x1, x2), "B": (x2, x3), "C": (x3, x1)}      # (own input, required output)
            t = one(S)
            for party, (xi, ai) in sorted(guess.items()):
                Pm = let(S, "%s%d" % (party, xi))
                t = t * (Pm if ai == 0 else one(S) - Pm)
            r = r + t.scale(Fraction(1, 4))
    return S, r, []


def def_pm(pr):
    names = ["M%d%d" % (i, j) for i in range(1, 4) for j in range(1, 4)]
    S = Scen({n: "inv" for n in names}, lambda x, y: x[1] == y[1] or x[2] == y[2], lambda x, y: False)
    r = P(S)
    for i in "123":
        r = r + corr(S, "M%s1" % i, "M%s2" % i, "M%s3" % i)
    r = r + corr(S, "M11", "M21", "M31") + corr(S, "M12", "M22", "M32") - corr(S, "M13", "M23", "M33")
    return S, r, []


def def_kcbs(pr):
    names = ["P%d" % i for i in range(5)]
    adj = lambda x, y: (int(x[1]) - int(y[1])) % 5 in (1, 4)
    S = Scen({n: "proj" for n in names}, adj, adj)
    r = P(S)
    for n in names:
        r = r + let(S, n)
    return S, r, []


def def_elegant(pr):
    S = party_scen(inv_kinds(["A1", "A2", "A3", "B1", "B2", "B3", "B4"]))
    # Gisin eq.(17): rows = Bob's settings, columns = Alice's
    table = {"B1": (1, 1, 1), "B2": (1, -1, -1), "B3": (-1, 1, -1), "B4": (-1, -1, 1)}
    r = P(S)
    for b, row in table.items():
        for i, s in enumerate(row):
            r = r + corr(S, "A%d" % (i + 1), b).scale(s)
    return S, r, []


def def_hardy(pr):
    S = party_scen({n: "proj" for n in ["A0", "A1", "B0", "B1"]})
    I = one(S)
    A0, A1, B0, B1 = (let(S, n) for n in ("A0", "A1", "B0", "B1"))
    cons = [("P(A0=0,B1=1)", A0 * (I - B1), Fraction(0)), ("P(A1=1,B0=0)", (I - A1) * B0, Fraction(0)),
            ("P(A1=0,B1=0)", A1 * B1, Fraction(0))]
    return S, A0 * B0, cons


def def_chained(pr):
    N = pr["N"]
    S = party_scen(inv_kinds(["A%d" % k for k in range(N)] + ["B%d" % k for k in range(N)]))
    r = P(S)
    for k in range(N):
        r = r + corr(S, "A%d" % k, "B%d" % k)
        r = r + (corr(S, "A%d" % (k + 1), "B%d" % k) if k < N - 1 else corr(S, "A0", "B%d" % k).scale(-1))
    return S, r, []


def cg_table(S, amarg, bmarg, table):
    """table[j][i] = coefficient of A_(i+1) B_(j+1)  (rows Bob, as printed by Collins-Gisin)."""
    r = P(S)
    for i, c in enumerate(amarg):
        r = r + let(S, "A%d" % (i + 1)).scale(c)
    for j, c in enumerate(bmarg):
        r = r + let(S, "B%d" % (j + 1)).scale(c)
    for j, row in enumerate(table):
        for i, c in enumerate(row):
            r = r + corr(S, "A%d" % (i + 1), "B%d" % (j + 1)).scale(c)
    return r


def def_i3322(pr):
    S = party_scen({n: "proj" for n in ["A1", "A2", "A3", "B1", "B2", "B3"]})
    return S, cg_table(S, (-1, 0, 0), (-2, -1, 0), [(1, 1, 1), (1, 1, -1), (1, -1, 0)]), []


def def_i4422(pr):
    S = party_scen({n: "proj" for n in ["A1", "A2", "A3", "A4", "B1", "B2", "B3", "B4"]})
    return S, cg_table(S, (-1, 0, 0, 0), (-3, -2, -1, 0),
                       [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 0), (1, -1, 0, 0)]), []


def def_cglmp(pr):
    d = pr["d"]
    kinds, groups = {}, []
    for p in "AB":
        for x in (0, 1):
            g = ["%s%d_%d" % (p, x, a) for a in range(d - 1)]
            groups.append(g)
            for n in g:
                kinds[n] = "proj"
    S = party_scen(kinds, groups)

    def proj(p, x, a):
        if a < d - 1:
            return let(S, "%s%d_%d" % (p, x, a))
        r = one(S)
        for b in range(d - 1):
            r = r - let(S, "%s%d_%d" % (p, x, b))
        return r

    def pr_rel(x, y, k):
        # P(A_x - B_y = k mod d)
        r = P(S)
        for a in range(d):
            r = r + proj("A", x, a) * proj("B", y, (a - k) % d)
        return r
    # CGLMP eq.(6) with settings 1,2 -> 0,1:
    #  + P(A1=B1+k) + P(B1=A2+k+1) + P(A2=B2+k) + P(B2=A1+k)
    #  - P(A1=B1-k-1) - P(B1=A2-k) - P(A2=B2-k-1) - P(B2=A1-k-1)
    r = P(S)
    for k in range(d // 2):
        w = Fraction(d - 1 - 2 * k, d - 1)
        t = pr_rel(0, 0, k) + pr_rel(1, 0, -(k + 1)) + pr_rel(1, 1, k) + pr_rel(0, 1, -k)
        t = t - pr_rel(0, 0, -(k + 1)) - pr_rel(1, 0, k) - pr_rel(1, 1, -(k + 1)) - pr_rel(0, 1, k + 1)
        r = r + t.scale(w)
    return S, r, []


def def_di(pr):
    S = party_scen({"A0": "inv", "A1": "inv", "B0": "inv", "B1": "inv", "E": "proj"})
    A0, E = let(S, "A0"), let(S, "E")
    # P(A0=+1,E=1) + P(A0=-1,E=0) = (1+A0)/2 E + (1-A0)/2 (1-E) = 1/2 - A0/2 + A0 E   (hand-expanded)
    g = one(S).scale(Fraction(1, 2)) - A0.scale(Fraction(1, 2)) + A0 * E
    return S, g, [("CHSH", chsh(S), q(pr["s"]))]


DEFS = {"CHSH": def_chsh, "tilted_CHSH": def_tilted, "Mermin3": def_mermin, "Svetlichny3": def_svet,
        "GYNI3": def_gyni, "PeresMermin": def_pm, "KCBS": def_kcbs, "Elegant": def_elegant, "Hardy": def_hardy,
        "Chained": def_chained, "I3322": def_i3322, "CGLMP": def_cglmp, "I4422": def_i4422,
        "DI_guess_CHSH": def_di}


# ------------------------------------------------------------------------------------------------ algebra checks
def poly_of(S, js):
    r = P(S)
    for w, c in js:
        r.add(tuple(w), q(c))
    return r


def same(p1, p2):
    return (p1 - p2).d == {}


def psd_reverse(Q):
    """Fraction LDL^T, pivots taken from the LAST index down.  Returns (ok, rank)."""
    n = len(Q)
    A = [list(r) for r in Q]
    rank = 0
    for k in range(n - 1, -1, -1):
        p = A[k][k]
        if p < 0:
            return False, rank
        if p == 0:
            if any(A[k][j] != 0 for j in range(k)):
                return False, rank
            continue
        rank += 1
        col = [A[i][k] for i in range(k)]
        for i in range(k):
            if col[i] != 0:
                f = qdiv(col[i], p)
                Ai = A[i]
                for j in range(i + 1):
                    if col[j] != 0:
                        Ai[j] -= f * col[j]
                for j in range(i + 1):
                    A[j][i] = Ai[j] if j == i else A[j][i]
        # keep symmetric lower triangle authoritative
        for i in range(k):
            for j in range(i):
                A[j][i] = A[i][j]
    return True, rank


# complex Gaussian-rational matrices: list of lists of (re, im)
def cmat(js, d):
    chk(len(js["re"]) == d and len(js["im"]) == d, "matrix size")
    return [[(q(js["re"][i][j]), q(js["im"][i][j])) for j in range(d)] for i in range(d)]


def mmul(X, Y):
    d = len(X)
    out = []
    for i in range(d):
        row = []
        for j in range(d):
            sr, si = Fraction(0), Fraction(0)
            for k in range(d):
                a, b = X[i][k]
                if a == 0 and b == 0:
                    continue
                c, e = Y[k][j]
                if c == 0 and e == 0:
                    continue
                sr += a * c - b * e
                si += a * e + b * c
            row.append((sr, si))
        out.append(row)
    return out


def eye(d):
    return [[(Fraction(1 if i == j else 0), Fraction(0)) for j in range(d)] for i in range(d)]


def herm(X):
    d = len(X)
    return all(X[i][j] == (X[j][i][0], -X[j][i][1]) for i in range(d) for j in range(d))


def tr_mul(X, Y):
    d = len(X)
    sr, si = Fraction(0), Fraction(0)
    for i in range(d):
        for k in range(d):
            a, b = X[i][k]
            c, e = Y[k][i]
            sr += a * c - b * e
            si += a * e + b * c
    return sr, si


def herm_psd_reverse(X):
    """complex Hermitian LDL^*, reversed order."""
    d = len(X)
    A = [list(r) for r in X]
    for k in range(d - 1, -1, -1):
        p, pi = A[k][k]
        chk(pi == 0, "non-real diagonal")
        if p < 0:
            return False
        if p == 0:
            if any(A[i][k] != (0, 0) for i in range(k)):
                return False
            continue
        for i in range(k):
            ar, ai = A[i][k]
            if ar == 0 and ai == 0:
                continue
            for j in range(k):
                br, bi = A[k][j]
                # A_ij -= A_ik A_kj p^-1
                A[i][j] = (A[i][j][0] - qdiv(ar * br - ai * bi, p), A[i][j][1] - qdiv(ar * bi + ai * br, p))
    return True


def classical(name, S, obj, cons, params):
    letters = sorted(S.kinds)
    if name == "KCBS":
        best = None
        for bits in product((0, 1), repeat=5):
            if any(bits[i] and bits[(i + 1) % 5] for i in range(5)):
                continue
            v = sum(bits)
            best = v if best is None or v > best else best
        return Fraction(best)
    if name == "CGLMP":
        d = params["d"]
        best = None
        for outs in product(range(d), repeat=4):
            val = {}
            for (p, x), o in zip([("A", 0), ("A", 1), ("B", 0), ("B", 1)], outs):
                for a in range(d - 1):
                    val["%s%d_%d" % (p, x, a)] = 1 if o == a else 0
            v = evalc(obj, val)
            best = v if best is None or v > best else best
        return best
    target = cons[0][1] if name == "DI_guess_CHSH" else obj
    use_cons = [] if name == "DI_guess_CHSH" else cons
    best = None
    for bits in product((0, 1), repeat=len(letters)):
        val = {}
        for n, b in zip(letters, bits):
            val[n] = (2 * b - 1) if S.kinds[n] == "inv" else b
        if any(evalc(cp, val) != cv for (_, cp, cv) in use_cons):
            continue
        v = evalc(target, val)
        best = v if best is None or v > best else best
    return best


def evalc(p, val):
    s = Fraction(0)
    for w, c in p.d.items():
        t = c
        for n in w:
            t *= val[n]
        s += t
    return s


def recheck(path, pinned):
    with open(path, "rb") as fh:
        raw = fh.read()
    obj = strict_json(raw)
    chk(obj["id"] + ".json" == os.path.basename(path), "id does not match file name")
    chk(obj["id"] in pinned, "id not pinned in MANIFEST.json")
    chk(hashlib.sha256(raw).hexdigest() == pinned[obj["id"]][0], "sha256 differs from MANIFEST.json")
    name = obj["problem"]["name"]
    params = obj["problem"]["params"]
    S, B, cons = DEFS[name](params)
    chk(same(poly_of(S, obj["objective"]), B), "objective differs from independent definition")
    chk(len(obj["constraints"]) == len(cons), "constraint count")
    for cj, (cn, cp, cv) in zip(obj["constraints"], cons):
        chk(same(poly_of(S, cj["poly"]), cp) and q(cj["value"]) == cv, "constraint differs")
    U = q(obj["upper_bound"])
    mus = [q(x) for x in obj["multipliers"]]
    lhs = one(S).scale(U) - B
    for mu, (cn, cp, cv) in zip(mus, cons):
        lhs = lhs + (cp - one(S).scale(cv)).scale(mu)
    for fj, (cn, cp, cv) in zip(obj["ideal_multipliers"], cons):
        f = poly_of(S, fj)
        if f.d:
            chk(cv == 0 and same(cp * cp, cp) and same(cp.dag(), cp), "ideal constraint not a projector")
            lhs = lhs + f * cp + cp * f.dag()
    basis = [tuple(w) for w in obj["basis"]]
    m = len(basis)
    chk(len(set(S.nf(w) for w in basis)) == m and all(S.nf(w) is not None for w in basis), "basis degenerate")
    chk(nat(obj["gram"]["size"]) == m, "gram size")
    Q = [[Fraction(0)] * m for _ in range(m)]
    seen = set()
    for i, j, v in obj["gram"]["entries"]:
        chk(nat(i) <= nat(j) < m and (i, j) not in seen, "gram index")
        seen.add((i, j))
        Q[i][j] = Q[j][i] = q(v)
    for i in range(m):
        wi = tuple(reversed(basis[i]))
        for j in range(m):
            if Q[i][j] != 0:
                lhs.add(wi + basis[j], -Q[i][j])
    chk(lhs.d == {}, "identity residual nonzero (%d words)" % len(lhs.d))
    ok, rank = psd_reverse(Q)
    chk(ok, "Gram not PSD (reverse LDL)")
    # realization
    rz = obj["realization"]
    d = nat(rz["dim"])
    chk(d >= 1, "dim")
    ops = {n: cmat(rz["operators"][n], d) for n in S.kinds}
    chk(set(rz["operators"]) == set(S.kinds), "operator names")
    I = eye(d)
    Z = [[(Fraction(0), Fraction(0))] * d for _ in range(d)]
    names = sorted(S.kinds)
    for n in names:
        X = ops[n]
        chk(herm(X), "operator not Hermitian " + n)
        XX = mmul(X, X)
        chk(XX == (I if S.kinds[n] == "inv" else X), "operator relation fails " + n)
    for a in names:
        for b in names:
            if a < b and (S.commute(a, b) or S.orth(a, b)):
                ab = mmul(ops[a], ops[b])
                chk(ab == mmul(ops[b], ops[a]), "commutation fails %s %s" % (a, b))
                if S.orth(a, b):
                    chk(ab == Z, "orthogonality fails %s %s" % (a, b))
    rho = cmat(rz["rho"], d)
    chk(herm(rho), "rho not Hermitian")
    chk(sum((rho[i][i][0] for i in range(d)), Fraction(0)) == 1 and all(rho[i][i][1] == 0 for i in range(d)), "trace")
    chk(herm_psd_reverse(rho), "rho not PSD")
    cache = {(): I}

    def W(w):
        if w not in cache:
            cache[w] = mmul(ops[w[0]], W(w[1:]))
        return cache[w]

    def ex(p):
        sr, si = Fraction(0), Fraction(0)
        for w, c in p.d.items():
            r_, i_ = tr_mul(rho, W(w))
            sr += c * r_
            si += c * i_
        chk(si == 0, "complex expectation")
        return sr
    L = ex(B)
    for (cn, cp, cv) in cons:
        chk(ex(cp) == cv, "realization violates " + cn)
    chk(L <= U, "L > U")
    cb = classical(name, S, B, cons, params)
    cl = obj["claims"]
    chk(q(cl["upper_bound"]) == U and q(cl["lower_bound"]) == L and q(cl["classical_bound"]) == cb, "claims mismatch")
    chk(nat(cl["gram_rank"]) == rank and nat(cl["basis_size"]) == m and type(cl["sharp"]) is bool
        and cl["sharp"] == (U == L), "structural claims mismatch")
    chk((str(U), str(L)) == pinned[obj["id"]][1:], "(U, L) differs from MANIFEST.json")
    return {"id": obj["id"], "U": str(U), "L": str(L), "gap": str(U - L), "classical": str(cb), "gram_size": m,
            "gram_rank": rank, "dim": d, "identity_residual_words": 0, "status": "RECHECKED",
            "sha256": hashlib.sha256(raw).hexdigest()}


def own_audit():
    """Independent AST audit of this file: no float/complex literals, no '/', no '**', no assert,
    no float()/eval/exec, stdlib allowlist imports only."""
    with open(os.path.abspath(__file__), encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    allowed = {"ast", "hashlib", "json", "os", "sys", "fractions", "itertools", "re", "collections", "pathlib"}
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Constant) and type(nd.value) not in (int, str, bool, bytes, type(None)):
            bad.append("numeric literal line %d" % nd.lineno)
        if isinstance(nd, (ast.BinOp, ast.AugAssign)) and isinstance(nd.op, (ast.Div, ast.Pow)):
            bad.append("div/pow line %d" % nd.lineno)
        if isinstance(nd, ast.Assert):
            bad.append("assert line %d" % nd.lineno)
        if isinstance(nd, ast.Name) and nd.id in ("float", "complex", "eval", "exec", "compile", "__import__"):
            bad.append("forbidden name line %d" % nd.lineno)
        if isinstance(nd, ast.Import):
            bad += ["import %s" % a.name for a in nd.names if a.name.split(".")[0] not in allowed]
        if isinstance(nd, ast.ImportFrom) and (nd.module or "").split(".")[0] not in allowed:
            bad.append("from-import %s" % nd.module)
    return bad


def selftest():
    """Known answers for the reverse-order LDL routines (catch silent breakage)."""
    F = Fraction
    cases = [([[F(1), F(2)], [F(2), F(1)]], False), ([[F(1), F(1)], [F(1), F(1)]], True),
             ([[F(0), F(1)], [F(1), F(0)]], False), ([[F(2), F(1), F(0)], [F(1), F(2), F(1)], [F(0), F(1), F(2)]], True),
             ([[F(1), F(1), F(1)], [F(1), F(1), F(1)], [F(1), F(1), F(0)]], False)]
    ok = all(psd_reverse(M)[0] == want for M, want in cases)
    z = F(0)
    good = [[(F(1), z), (z, F(1))], [(z, F(-1)), (F(1), z)]]
    badm = [[(F(1), z), (z, F(2))], [(z, F(-2)), (F(1), z)]]
    ok = ok and herm_psd_reverse(good) and not herm_psd_reverse(badm)
    return ok


def main():
    out = {"tool": "independent_recheck.py", "results": [], "failures": []}
    out["self_audit_violations"] = own_audit()
    out["selftest_ldl_ok"] = selftest()
    pinned = {}
    try:
        with open(os.path.join(ROOT, "MANIFEST.json"), "rb") as fh:
            man = strict_json(fh.read())
        chk(set(man) == {"schema", "certificates"} and man["schema"] == "nc-sos-bell-manifest/v1", "manifest header")
        for e in man["certificates"]:
            chk(e["file"] == e["id"] + ".json" and e["id"] not in pinned, "manifest entry")
            pinned[e["id"]] = (e["sha256"], str(q(e["upper_bound"])), str(q(e["lower_bound"])))
        chk(tuple(sorted(pinned)) == tuple(sorted(INVENTORY)), "manifest inventory differs from INVENTORY")
        out["manifest"] = "OK"
    except Exception as e:          # noqa: BLE001  (fail closed)
        out["manifest"] = "REJECTED: %s: %s" % (type(e).__name__, e)
    present = sorted(fn for fn in os.listdir(CDIR) if fn.endswith(".json"))
    out["inventory_missing"] = sorted(c + ".json" for c in INVENTORY if c + ".json" not in present)
    out["inventory_unexpected"] = [fn for fn in present if fn[:-5] not in INVENTORY]
    for fn in present:
        try:
            out["results"].append(recheck(os.path.join(CDIR, fn), pinned))
        except Exception as e:          # noqa: BLE001  (fail closed on anything)
            out["failures"].append({"file": fn, "reason": "%s: %s" % (type(e).__name__, e)})
    out["n_rechecked"] = len(out["results"])
    out["n_inventory"] = len(INVENTORY)
    out["ALL_PASS"] = (not out["failures"] and out["n_rechecked"] == len(INVENTORY) and out["manifest"] == "OK"
                       and not out["inventory_missing"] and not out["inventory_unexpected"]
                       and not out["self_audit_violations"] and out["selftest_ldl_ok"])
    sys.stdout.write(json.dumps(out, indent=1, sort_keys=True) + "\n")
    return 0 if out["ALL_PASS"] else 1


if __name__ == "__main__":
    sys.exit(main())
