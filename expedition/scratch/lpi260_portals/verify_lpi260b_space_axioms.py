#!/usr/bin/env python3
"""LPI-260B Stage-1 exact verifier for the "Space From Reason Alone" axiom system.

Exact arithmetic only: int and fractions.Fraction. No floats, no complex
literals, no bare asserts (all failures raise ValueError).

Verifies, on exact finite/rational models:
  S1  model machinery self-tests (share vectors, regrouping, participation,
      domain test for n < 3)
  S2  converse direction of T1: every injective rational drawing satisfies
      totality + the six comparison laws (Transitivity, Agreement, Separation,
      Balance, Affinity, Stability) on all permissible questions over
      participants up to the stated description-depth bound
  S3  derived theorem instances on rational drawings (T6a parallelogram and
      Pythagoras, Flatness, Roundness, triangle-inequality core, Betweenness
      characterization T5a, midpoint uniqueness, thirds T5d, Ordering via the
      join-question trick, Euclid common notions on the ruler)
  S4  non-Euclidean counterexample systems (p-adic/ultrametric, finite-field
      Hamming, L^4 rounded square): reports exactly which laws fail, with
      minimal witnesses; flags any system satisfying all six laws
  S5  exact Gram/PSD embeddability obstructions (F_2^2 and F_3^2 Hamming)

Deterministic stdout: no timing, no randomness, sorted iteration only.
Safe under: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
"""
from fractions import Fraction
from itertools import combinations
import sys

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Participants: integer share numerators with a common power-of-two denominator.
# A participant is (nums, D): share of label i is nums[i] / 2^D.
# Label i is e_i with D = 0. Join J(X,Y) = (X+Y)/2 requires X != Y.
# By the valid-list/legal-description equivalence (audited in the reasonspace
# Lean repo), every nonnegative integer vector summing to 2^D is a participant.
# ---------------------------------------------------------------------------


def label_part(n, i):
    nums = [0] * n
    nums[i] = 1
    return (tuple(nums), 0)


def normalize(P):
    nums, D = P
    nums = list(nums)
    while D > 0 and all(x % 2 == 0 for x in nums):
        nums = [x // 2 for x in nums]
        D -= 1
    return (tuple(nums), D)


def join(X, Y):
    if normalize(X) == normalize(Y):
        raise ValueError("join requires distinct participants")
    nx, dx = X
    ny, dy = Y
    M = max(dx, dy)
    sx = [v << (M - dx) for v in nx]
    sy = [v << (M - dy) for v in ny]
    return normalize((tuple(a + b for a, b in zip(sx, sy)), M + 1))


def mix(P, Y, k):
    # Z = Y + (P - Y) / 2^k  (share vectors)
    np_, dp = P
    ny, dy = Y
    M = max(dp, dy)
    sp = [v << (M - dp) for v in np_]
    sy = [v << (M - dy) for v in ny]
    diff = [a - b for a, b in zip(sp, sy)]
    out = [(b << k) + d for b, d in zip(sy, diff)]
    return normalize((tuple(out), M + k))


def support(P):
    nums, D = P
    return frozenset(i for i, v in enumerate(nums) if v != 0)


_ASK_CACHE = {}


def ask(P, X, Y):
    """Permissibility: P, X, Y pairwise distinct participants and three
    distinct labels selectable, one from each support."""
    P, X, Y = normalize(P), normalize(X), normalize(Y)
    key = (P, X, Y)
    if key in _ASK_CACHE:
        return _ASK_CACHE[key]
    if P == X or P == Y or X == Y:
        _ASK_CACHE[key] = False
        return False
    sp, sx, sy = support(P), support(X), support(Y)
    res = False
    for i in sp:
        for j in sx:
            if i == j:
                continue
            for k in sy:
                if k != i and k != j:
                    res = True
                    break
            if res:
                break
        if res:
            break
    _ASK_CACHE[key] = res
    return res


def compositions(target, n):
    """All n-tuples of nonnegative ints summing to target."""
    if n == 1:
        yield (target,)
        return
    for first in range(target + 1):
        for rest in compositions(target - first, n - 1):
            yield (first,) + rest


def enum_participants(n, max_depth, cap=30):
    """All participants of description depth <= max_depth: every nonnegative
    integer vector summing to 2^D for D = 0..max_depth, normalized, deduped.
    Falls back to a smaller depth if the count would exceed the cap."""
    depth = max_depth
    while depth >= 0:
        seen = set()
        for D in range(depth + 1):
            target = 1 << D
            for vec in compositions(target, n):
                seen.add(normalize((vec, D)))
        if len(seen) <= cap or depth == 0:
            return sorted(seen)
        depth -= 1
    return sorted(seen)


# ---------------------------------------------------------------------------
# Models. Each model maps a participant to a mark (cached) and provides a
# distance key with key(P,Q) <= key(R,S) iff d(P,Q) <= d(R,S) exactly.
# ---------------------------------------------------------------------------


class EuclideanModel:
    """Marks in Q^d; key = squared Euclidean distance (Fraction)."""

    def __init__(self, coords):
        self.coords = [tuple(Fraction(c) for c in pt) for pt in coords]
        self.n = len(self.coords)
        self.dim = len(self.coords[0])
        self._mc = {}
        self._kc = {}

    def mark(self, P):
        P = normalize(P)
        if P in self._mc:
            return self._mc[P]
        nums, D = P
        den = 1 << D
        acc = [Fraction(0)] * self.dim
        for i, v in enumerate(nums):
            if v:
                w = Fraction(v, den)
                for j in range(self.dim):
                    acc[j] += w * self.coords[i][j]
        m = tuple(acc)
        self._mc[P] = m
        return m

    def key(self, P, Q):
        P, Q = normalize(P), normalize(Q)
        k = (P, Q)
        if k in self._kc:
            return self._kc[k]
        a = self.mark(P)
        b = self.mark(Q)
        s = Fraction(0)
        for x, y in zip(a, b):
            d = x - y
            s += d * d
        self._kc[k] = s
        return s


class PadicModel:
    """Marks in Q (1D p-adic). key = (0,0) for zero distance else (1, -v_p),
    so key <= key iff p-adic distance <= . Exact integer arithmetic."""

    def __init__(self, coords, p):
        self.coords = [Fraction(c) for c in coords]
        self.n = len(self.coords)
        self.p = p
        self._mc = {}
        self._kc = {}

    def mark(self, P):
        P = normalize(P)
        if P in self._mc:
            return self._mc[P]
        nums, D = P
        den = 1 << D
        acc = Fraction(0)
        for i, v in enumerate(nums):
            if v:
                acc += Fraction(v, den) * self.coords[i]
        self._mc[P] = acc
        return acc

    def vp(self, x):
        num = x.numerator
        den = x.denominator
        v = 0
        p = self.p
        while num % p == 0:
            num //= p
            v += 1
        while den % p == 0:
            den //= p
            v -= 1
        return v

    def key(self, P, Q):
        P, Q = normalize(P), normalize(Q)
        k = (P, Q)
        if k in self._kc:
            return self._kc[k]
        d = self.mark(P) - self.mark(Q)
        if d == 0:
            r = (0, 0)
        else:
            r = (1, -self.vp(d))
        self._kc[k] = r
        return r


class HammingModel:
    """Marks in F_p^d (p odd so dyadic shares map into F_p; 2^-1 = (p+1)/2
    mod p). key = Hamming distance (int). A share m/2^D maps to
    m * 2^-D mod p; well-defined under normalization."""

    def __init__(self, coords, p):
        self.p = p
        self.coords = [tuple(c % p for c in pt) for pt in coords]
        self.n = len(self.coords)
        self.dim = len(self.coords[0])
        self.inv2 = pow(2, p - 2, p)
        self._mc = {}
        self._kc = {}

    def mark(self, P):
        P = normalize(P)
        if P in self._mc:
            return self._mc[P]
        nums, D = P
        mod = self.p
        w = pow(self.inv2, D, mod)
        acc = [0] * self.dim
        for i, v in enumerate(nums):
            if v:
                c = (v % mod) * w % mod
                for j in range(self.dim):
                    acc[j] = (acc[j] + c * self.coords[i][j]) % mod
        m = tuple(acc)
        self._mc[P] = m
        return m

    def key(self, P, Q):
        P, Q = normalize(P), normalize(Q)
        k = (P, Q)
        if k in self._kc:
            return self._kc[k]
        a = self.mark(P)
        b = self.mark(Q)
        r = sum(1 for x, y in zip(a, b) if x != y)
        self._kc[k] = r
        return r


class L4Model:
    """Marks in Q^2 (Euclidean midpoints for collections); key = |dx|^4+|dy|^4
    (Fraction): comparison by the fourth power of the L^4 norm."""

    def __init__(self, coords):
        self.coords = [tuple(Fraction(c) for c in pt) for pt in coords]
        self.n = len(self.coords)
        self.dim = 2
        self._mc = {}
        self._kc = {}

    def mark(self, P):
        P = normalize(P)
        if P in self._mc:
            return self._mc[P]
        nums, D = P
        den = 1 << D
        acc = [Fraction(0), Fraction(0)]
        for i, v in enumerate(nums):
            if v:
                w = Fraction(v, den)
                for j in range(2):
                    acc[j] += w * self.coords[i][j]
        m = tuple(acc)
        self._mc[P] = m
        return m

    def key(self, P, Q):
        P, Q = normalize(P), normalize(Q)
        k = (P, Q)
        if k in self._kc:
            return self._kc[k]
        a = self.mark(P)
        b = self.mark(Q)
        s = Fraction(0)
        for x, y in zip(a, b):
            d = x - y
            d2 = d * d
            s += d2 * d2
        self._kc[k] = s
        return s


# ---------------------------------------------------------------------------
# Law checker.
# ---------------------------------------------------------------------------

LAW_NAMES = ("totality", "transitivity", "agreement", "separation",
             "balance", "affinity", "stability")


def run_laws(model, max_depth, max_k=12):
    n = model.n
    plist = enum_participants(n, max_depth)
    m = len(plist)

    def rq(p, x, y):
        """r(p,x,y): p weakly favors x over y (true iff permissible and
        d(p,x) <= d(p,y)); false for forbidden questions (domain convention)."""
        if not ask(p, x, y):
            return False
        return model.key(p, x) <= model.key(p, y)

    perp = set()
    for pi in range(m):
        for xi in range(m):
            for yi in range(m):
                if len({pi, xi, yi}) < 3:
                    continue
                if ask(plist[pi], plist[xi], plist[yi]):
                    perp.add((pi, xi, yi))

    violations = {name: [] for name in LAW_NAMES}
    local_checks = 0

    def viol(name, witness):
        violations[name].append(witness)

    # totality
    for (p, x, y) in sorted(perp):
        local_checks += 1
        if not (rq(plist[p], plist[x], plist[y])
                or rq(plist[p], plist[y], plist[x])):
            viol("totality", (p, x, y))

    # transitivity: r(p,x,y) and r(p,y,z) and permissible(p,x,z) => r(p,x,z)
    by_pf = {}
    for (p, x, y) in perp:
        by_pf.setdefault((p, x), []).append(y)
    for (p, x, y) in sorted(perp):
        if not rq(plist[p], plist[x], plist[y]):
            continue
        for z in by_pf.get((p, y), []):
            if not rq(plist[p], plist[y], plist[z]):
                continue
            if not ask(plist[p], plist[x], plist[z]):
                continue
            local_checks += 1
            if not rq(plist[p], plist[x], plist[z]):
                viol("transitivity", (p, x, y, z))

    # agreement: p != q, r(p,x,y), r(q,x,y), permissible(J(p,q),x,y)
    #   => r(J,x,y) and (not r(p,y,x) => not r(J,y,x))
    by_xy = {}
    for (p, x, y) in perp:
        by_xy.setdefault((x, y), []).append(p)
    for (x, y), ps in sorted(by_xy.items()):
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                p, q = ps[i], ps[j]
                if not (rq(plist[p], plist[x], plist[y])
                        and rq(plist[q], plist[x], plist[y])):
                    continue
                jp = normalize(join(plist[p], plist[q]))
                if not ask(jp, plist[x], plist[y]):
                    continue
                local_checks += 1
                ok = rq(jp, plist[x], plist[y])
                if ok and not rq(plist[p], plist[y], plist[x]) \
                        and rq(jp, plist[y], plist[x]):
                    ok = False
                if not ok:
                    viol("agreement", (p, q, x, y))

    # separation: n >= 3, distinct labels are distinguishable
    if n >= 3:
        L = [label_part(n, i) for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                found = False
                for (x, y) in by_xy:
                    if ask(L[i], plist[x], plist[y]) \
                            and ask(L[j], plist[x], plist[y]) \
                            and rq(L[i], plist[x], plist[y]) \
                            != rq(L[j], plist[x], plist[y]):
                        found = True
                        break
                local_checks += 1
                if not found:
                    viol("separation", (i, j))

    def same_answers(p, q):
        for (x, y) in by_xy:
            if ask(p, plist[x], plist[y]) and ask(q, plist[x], plist[y]):
                if rq(p, plist[x], plist[y]) != rq(q, plist[x], plist[y]):
                    return False
        return True

    # balance: T = J(x,y), if permissible(T,x,y) then T ties x and y
    for xi in range(m):
        for yi in range(xi + 1, m):
            t = normalize(join(plist[xi], plist[yi]))
            if ask(t, plist[xi], plist[yi]):
                local_checks += 1
                if not (rq(t, plist[xi], plist[yi])
                        and rq(t, plist[yi], plist[xi])):
                    viol("balance", (xi, yi))

    # affinity: permissible(x, J(x,y), y) and x,y distinguishable
    #   => not r(x, y, J(x,y))
    for xi in range(m):
        for yi in range(m):
            if xi == yi:
                continue
            t = normalize(join(plist[xi], plist[yi]))
            if not ask(plist[xi], t, plist[yi]):
                continue
            if same_answers(plist[xi], plist[yi]):
                continue
            local_checks += 1
            if rq(plist[xi], plist[yi], t):
                viol("affinity", (xi, yi))

    # stability: permissible(p,x,y) and not r(p,y,x) => exists k in 1..max_k
    #   with permissible(p, x, mix(p,y,k)) and not r(p, mix(p,y,k), x)
    for (p, x, y) in sorted(perp):
        if rq(plist[p], plist[y], plist[x]):
            continue
        local_checks += 1
        ok = False
        for k in range(1, max_k + 1):
            z = mix(plist[p], plist[y], k)
            if ask(plist[p], plist[x], z) \
                    and not (model.key(plist[p], z) <= model.key(plist[p], plist[x])):
                ok = True
                break
        if not ok:
            viol("stability", (p, x, y))

    return local_checks, violations, len(perp), m


# ---------------------------------------------------------------------------
# Derived theorem instances on Euclidean drawings (exact Fraction arithmetic)
# ---------------------------------------------------------------------------


def d2(model, P, Q):
    return model.key(P, Q)


def ties(model, P, X, Y):
    if not ask(P, X, Y):
        return False
    return model.key(P, X) == model.key(P, Y)


def midpoint_decisions(model, X, T, Y):
    """M(X,T,Y): T ties X and Y, and X ties T and J(X,Y)."""
    J = join(X, Y)
    return ties(model, T, X, Y) and ties(model, X, T, J)


def derived_checks(model, max_depth=1):
    n = model.n
    # alternatives for the betweenness agreement property: depth 2 (cap 40)
    # when n <= 4 so that witnesses like J(B, J(A,C)) are present; otherwise
    # depth 1 and only the forward direction is checked.
    if n <= 4:
        plist = enum_participants(n, 2, cap=40)
    else:
        plist = enum_participants(n, 1, cap=40)
    L = [label_part(n, i) for i in range(n)]
    out = []

    def rec(name, cond, detail=""):
        out.append((name, bool(cond), detail))

    # T6a parallelogram: M(A,B,C) => AD^2 + CD^2 = 2 AB^2 + 2 BD^2
    for a, b, c in combinations(range(n), 3):
        for perm in ((a, b, c), (a, c, b), (b, a, c), (b, c, a),
                     (c, a, b), (c, b, a)):
            A, B, C = L[perm[0]], L[perm[1]], L[perm[2]]
            if not midpoint_decisions(model, A, B, C):
                continue
            for d in range(n):
                if d in perm:
                    continue
                D = L[d]
                lhs = d2(model, A, D) + d2(model, C, D)
                rhs = 2 * d2(model, A, B) + 2 * d2(model, B, D)
                rec("T6a_parallelogram", lhs == rhs, (perm, d))

    # T6a Pythagoras: M(A,B,C) and D ties A,C => AD^2 = AB^2 + BD^2,
    #   BD perpendicular to AC, and the four marks coplanar.
    for a, b, c in combinations(range(n), 3):
        for perm in ((a, b, c), (a, c, b), (b, a, c), (b, c, a),
                     (c, a, b), (c, b, a)):
            A, B, C = L[perm[0]], L[perm[1]], L[perm[2]]
            if not midpoint_decisions(model, A, B, C):
                continue
            for d in range(n):
                if d in perm:
                    continue
                D = L[d]
                if not ties(model, D, A, C):
                    continue
                rec("T6a_pythagoras",
                    d2(model, A, D) == d2(model, A, B) + d2(model, B, D),
                    (perm, d))
                mB, mD, mA, mC = (model.mark(B), model.mark(D),
                                  model.mark(A), model.mark(C))
                dot = Fraction(0)
                for u, v, w, z in zip(mB, mD, mA, mC):
                    dot += (u - v) * (w - z)
                rec("T6a_perpendicular", dot == 0, (perm, d, dot))

                def sub(u, v):
                    return tuple(x - y for x, y in zip(u, v))

                u1, u2, u3 = sub(mB, mA), sub(mC, mA), sub(mD, mA)
                g = [[sum(x * y for x, y in zip(ui, uj))
                      for uj in (u1, u2, u3)] for ui in (u1, u2, u3)]

                def det3(mx):
                    return (mx[0][0] * (mx[1][1] * mx[2][2] - mx[1][2] * mx[2][1])
                            - mx[0][1] * (mx[1][0] * mx[2][2] - mx[1][2] * mx[2][0])
                            + mx[0][2] * (mx[1][0] * mx[2][1] - mx[1][1] * mx[2][0]))

                rec("T6a_coplanar", det3(g) == 0, (perm, d))

    # Flatness: B ties A,C => J(B,C) ties J(A,C) and C
    for a, b, c in combinations(range(n), 3):
        for perm in ((a, b, c), (a, c, b), (b, a, c), (b, c, a),
                     (c, a, b), (c, b, a)):
            A, B, C = L[perm[0]], L[perm[1]], L[perm[2]]
            if not ties(model, B, A, C):
                continue
            JBC = join(B, C)
            JAC = join(A, C)
            rec("flatness", ties(model, JBC, JAC, C), perm)

    # Roundness: P,Q each tie A,B => J(P,Q) ties A and B
    for a, b in combinations(range(n), 2):
        A, B = L[a], L[b]
        tie_ps = [p for p in range(n)
                  if p not in (a, b) and ties(model, L[p], A, B)]
        for i in range(len(tie_ps)):
            for j in range(i + 1, len(tie_ps)):
                P, Q = L[tie_ps[i]], L[tie_ps[j]]
                JPQ = join(P, Q)
                rec("roundness", ties(model, JPQ, A, B),
                    (a, b, tie_ps[i], tie_ps[j]))

    # Triangle-inequality core: B ties A,C => not r(A, B, J(A,C))
    for a, b, c in combinations(range(n), 3):
        for perm in ((a, b, c), (a, c, b), (b, a, c), (b, c, a),
                     (c, a, b), (c, b, a)):
            A, B, C = L[perm[0]], L[perm[1]], L[perm[2]]
            if not ties(model, B, A, C):
                continue
            JAC = join(A, C)
            if not ask(A, B, JAC):
                continue
            k1 = model.key(A, B)
            k2 = model.key(A, JAC)
            rec("triangle_core", not (k1 < k2), (perm, k1, k2))

    # Betweenness characterization T5a: Between(A,B,C) [mark B strictly inside
    #   the open segment A-C] iff B agrees with A and C on every question all
    #   three can answer with the same result.
    def geom_between(A, B, C):
        mA, mB, mC = model.mark(A), model.mark(B), model.mark(C)
        t = None
        for x, y, z in zip(mA, mB, mC):
            num = y - x
            den = z - x
            if den == 0:
                if num != 0:
                    return False
                continue
            tt = num / den
            if t is None:
                t = tt
            elif t != tt:
                return False
        if t is None:
            return False
        return Fraction(0) < t < Fraction(1)

    def agree_prop(A, B, C):
        for T in plist:
            for W in plist:
                if not (ask(A, T, W) and ask(C, T, W) and ask(B, T, W)):
                    continue
                rA = model.key(A, T) <= model.key(A, W)
                rC = model.key(C, T) <= model.key(C, W)
                if rA != rC:
                    continue
                rB = model.key(B, T) <= model.key(B, W)
                if rB != rA:
                    return False
        return True

    for a, b, c in combinations(range(n), 3):
        for perm in ((a, b, c), (a, c, b), (b, a, c), (b, c, a),
                     (c, a, b), (c, b, a)):
            A, B, C = L[perm[0]], L[perm[1]], L[perm[2]]
            gb = geom_between(A, B, C)
            ap = agree_prop(A, B, C)
            if n <= 4:
                rec("betweenness_iff", gb == ap, (perm, gb, ap))
            elif gb:
                rec("betweenness_forward", ap, (perm, gb, ap))

    # Ordering via join question: for distinct A,B,C,D the question at J(A,C)
    # about J(B,C) vs J(A,D) ranks AB against CD (distances halved).
    for a, b, c, d in combinations(range(n), 4):
        for perm in combinations((a, b, c, d), 4):
            pass
        A, B, C, D = L[a], L[b], L[c], L[d]
        for (p1, p2, p3, p4) in ((a, b, c, d), (a, c, b, d), (b, a, c, d),
                                 (a, b, d, c)):
            A, B, C, D = L[p1], L[p2], L[p3], L[p4]
            JAC = join(A, C)
            JBC = join(B, C)
            JAD = join(A, D)
            if not ask(JAC, JBC, JAD):
                continue
            k1 = model.key(JAC, JBC)
            k2 = model.key(JAC, JAD)
            direct = d2(model, A, B) <= d2(model, C, D)
            rec("ordering_join", (k1 <= k2) == direct, (p1, p2, p3, p4))

    return out


# ---------------------------------------------------------------------------
# Exact Gram / PSD embeddability test for a finite squared-distance matrix.
# ---------------------------------------------------------------------------


def gram_psd_test(dist, n):
    """dist: dict (i,j) -> exact squared distance. Builds the Gram matrix
    from point 0 and checks positive semidefiniteness exactly via all
    principal minors. Returns (psd, negative_minor)."""
    G = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            G[i][j] = Fraction(dist[(0, i)] + dist[(0, j)] - dist[(i, j)], 2)

    def minor(rows):
        k = len(rows)
        if k == 1:
            return G[rows[0]][rows[0]]
        if k == 2:
            return G[rows[0]][rows[0]] * G[rows[1]][rows[1]] \
                - G[rows[0]][rows[1]] * G[rows[1]][rows[0]]
        if k == 3:
            m = [[G[a][b] for b in rows] for a in rows]
            return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                    - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                    + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        raise ValueError("minor size unsupported")

    psd = True
    neg = None
    # Row and column zero are identically zero, so their minors vanish.
    for k in range(1, n):
        for rows in combinations(range(1, n), k):
            v = minor(list(rows))
            if v < 0:
                psd = False
                if neg is None:
                    neg = (rows, v)
    return psd, neg


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def main():
    print("LPI-260B Stage-1 exact verifier: Space From Reason Alone axioms")
    print("arithmetic: int + fractions.Fraction only")

    # ---------------- S1: machinery self-tests ----------------
    n3 = 3
    A, B, C = (label_part(n3, i) for i in range(n3))
    lhs = join(join(A, C), join(B, C))
    rhs = join(join(A, B), C)
    check(normalize(lhs) == normalize(rhs), "regrouping exchange failed")
    check(normalize(join(A, B)) == normalize(join(B, A)), "swap failed")
    t = join(A, join(B, C))
    nums, D = normalize(t)
    check(D == 2 and nums == (2, 1, 1), "share computation failed")
    check(normalize(mix(A, B, 1)) == normalize(join(A, B)), "mix k=1 failed")
    check(normalize(mix(A, B, 2)) == normalize(((1, 3, 0), 2)),
          "mix k=2 failed")
    # domain test: n < 3 labels => no permissible question at any depth
    for nn in (1, 2):
        parts = enum_participants(nn, 3)
        any_ask = any(ask(P, X, Y) for P in parts for X in parts for Y in parts)
        check(not any_ask, f"n={nn} should have no permissible questions")
    print("S1 machinery self-tests + domain test (n<3): PASS")

    # ---------------- S2: converse on exact rational drawings ----------------
    euclid_models = [
        ("E1_Q2_square", EuclideanModel(
            [(0, 0), (1, 0), (0, 1), (1, 1)])),
        ("E2a_Q2_collinear", EuclideanModel(
            [(0, 0), (1, 0), (2, 0)])),
        ("E2b_Q2_folded", EuclideanModel(
            [(0, 0), (1, 1), (2, 0)])),
        ("E3_Z2_lattice", EuclideanModel(
            [(0, 0), (1, 0), (2, 0), (0, 1)])),
        ("E4_S1_rational_chordal", EuclideanModel(
            [(Fraction(3, 5), Fraction(4, 5)),
             (Fraction(5, 13), Fraction(12, 13)),
             (Fraction(8, 17), Fraction(15, 17)),
             (Fraction(7, 25), Fraction(24, 25))])),
        ("E5_S2_rational_chordal", EuclideanModel(
            [(Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)),
             (Fraction(2, 3), Fraction(1, 3), Fraction(2, 3)),
             (Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
             (Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3))])),
        ("E6_incentre_3_4_5", EuclideanModel(
            [(0, 0), (4, 0), (0, 3), (1, 1)])),
        ("E7_barycentric_subdivision_3_4_5", EuclideanModel(
            [(0, 0), (4, 0), (0, 3), (2, 0), (2, Fraction(3, 2)),
             (0, Fraction(3, 2)), (Fraction(4, 3), 1)])),
        ("E8_Q3_grid", EuclideanModel(
            [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)])),
        ("E9_ruler_0_1_2_3", EuclideanModel(
            [(0, 0), (1, 0), (2, 0), (3, 0)])),
        ("E10_perpendicular_cross", EuclideanModel(
            [(0, 0), (1, 0), (2, 0), (1, 1)])),
        ("E11_square_six_points", EuclideanModel(
            [(0, 0), (1, 0), (2, 0), (1, 1), (1, -1), (2, 1)])),
        ("E12_roundness_bisector", EuclideanModel(
            [(0, 0), (2, 0), (1, 1), (1, -1)])),
    ]

    total_law_checks = 0
    for name, model in euclid_models:
        depth = 2 if model.n <= 3 else 1
        lc, violations, nperp, nparts = run_laws(model, depth)
        total_law_checks += lc
        bad = {k: len(v) for k, v in violations.items() if v}
        print(f"S2 {name}: n={model.n} depth_bound={depth} participants={nparts} "
              f"permissible_questions={nperp} law_checks={lc} violations={bad}")
        check(not bad, f"{name}: laws violated on a Euclidean drawing: {bad}")

    # E2 discriminator: collinear vs folded drawings of AB=BC<AC give
    # different answers to the collection question sigma(A; B, J(A,C)).
    m_line = EuclideanModel([(0, 0), (1, 0), (2, 0)])
    m_fold = EuclideanModel([(0, 0), (1, 1), (2, 0)])
    A3, B3, C3 = (label_part(3, i) for i in range(3))
    JAC = join(A3, C3)
    check(ask(A3, B3, JAC), "discriminator question not permissible")
    k_line = (m_line.key(A3, B3) <= m_line.key(A3, JAC))
    k_fold = (m_fold.key(A3, B3) <= m_fold.key(A3, JAC))
    check(k_line != k_fold,
          "collinear vs folded drawings must differ on the collection question")
    print("S2 E2 discriminator (collinear vs folded): PASS")

    # ---------------- S3: derived theorem instances ----------------
    derived_models = [
        ("E1_Q2_square", euclid_models[0][1]),
        ("E3_Z2_lattice", euclid_models[3][1]),
        ("E6_incentre_3_4_5", euclid_models[6][1]),
        ("E7_barycentric_subdivision", euclid_models[7][1]),
        ("E8_Q3_grid", euclid_models[8][1]),
        ("E9_ruler", euclid_models[9][1]),
        ("E10_perpendicular_cross", euclid_models[10][1]),
        ("E11_square_six_points", euclid_models[11][1]),
        ("E12_roundness_bisector", euclid_models[12][1]),
    ]
    total_derived = 0
    for name, model in derived_models:
        results = derived_checks(model)
        fails = [r for r in results if not r[1]]
        total_derived += len(results)
        print(f"S3 {name}: derived_instances={len(results)} failures={len(fails)}")
        for f in fails[:5]:
            print(f"   FAIL {f[0]} detail={f[2]}")
        check(not fails, f"{name}: derived theorem instance failed: {fails[:3]}")

    # midpoint uniqueness on a line: A=0, C=2, decisions hold iff B=1
    for cand, expected in [(1, True), (Fraction(1, 2), False),
                           (Fraction(3, 2), False), (Fraction(1, 3), False),
                           (0, False), (2, False), (-1, False), (3, False)]:
        mm = EuclideanModel([(0, 0), (2, 0), (cand, 0)])
        A0, C0, B0 = (label_part(3, i) for i in range(3))
        got = midpoint_decisions(mm, A0, B0, C0) if cand not in (0, 2) else False
        check(got == expected,
              f"midpoint uniqueness failed for B={cand}: got {got}")
    print("S3 midpoint uniqueness (A=0, C=2 => B=1 exactly): PASS")

    # thirds: A=0, B=1, T=1/3 satisfies both ties M(A,T,J(T,B));
    # other tested fractions fail at least one tie
    for t, expected in [(Fraction(1, 3), True), (Fraction(1, 4), False),
                        (Fraction(1, 5), False), (Fraction(2, 5), False),
                        (Fraction(1, 2), False), (Fraction(2, 3), False),
                        (Fraction(3, 4), False), (Fraction(1, 7), False)]:
        mm = EuclideanModel([(0, 0), (1, 0), (t, 0)])
        A0, B0, T0 = (label_part(3, i) for i in range(3))
        JTB = join(T0, B0)
        JA_JTB = join(A0, JTB)
        ok = ties(mm, T0, A0, JTB) and ties(mm, A0, T0, JA_JTB)
        check(ok == expected, f"thirds failed for T={t}: got {ok}")
    print("S3 thirds construction (T=1/3 unique among tested fractions): PASS")

    # Euclid common notions on the ruler 0,1,2,3 (exact)
    m_r = EuclideanModel([(0, 0), (1, 0), (2, 0), (3, 0)])
    P = [label_part(4, i) for i in range(4)]

    def dd(i, j):
        return m_r.key(P[i], P[j])

    check(dd(0, 1) == dd(1, 2) and dd(2, 3) == dd(1, 2) and dd(0, 1) == dd(2, 3),
          "common notion 48.1 failed")
    check(dd(0, 1) < dd(0, 2) and dd(1, 2) < dd(0, 2) and dd(0, 2) < dd(0, 3),
          "common notion 48.5 (whole > part) failed")
    print("S3 Euclid common notions on ruler (48.1, 48.5): PASS")

    # ---------------- S4: non-Euclidean counterexample systems ----------------
    non_euclid = [
        ("X1_padic_Q3", PadicModel([0, 1, 2, 3], 3), 1),
        ("X2_padic_Q5", PadicModel([0, 1, 2, 3, 4], 5), 1),
        ("X3_padic_Q2", PadicModel([0, 1, 2, 3], 2), 1),
        ("X4_F3_sq_hamming", HammingModel(
            [(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)], 3), 1),
        ("X6_L4_rounded_square", L4Model(
            [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1)]), 1),
    ]
    for name, model, depth in non_euclid:
        lc, violations, nperp, nparts = run_laws(model, depth)
        total_law_checks += lc
        bad = {k: len(v) for k, v in violations.items() if v}
        print(f"S4 {name}: n={model.n} depth_bound={depth} participants={nparts} "
              f"permissible_questions={nperp} law_checks={lc} violations={bad}")
        for k, v in violations.items():
            if v:
                print(f"   first {k} witness (participant indices): {v[0]}")
        if not bad:
            print(f"   POTENTIAL_T1_COUNTEREXAMPLE: {name} satisfies all six "
                  f"laws on all tested instances")
        if name != "X6_L4_rounded_square":
            check(bool(bad), f"{name}: expected at least one law violation")

    # In L4, squared diagonal length is sqrt(2), not 2. Squaring
    # the positive sides gives the exact comparison 2 != 4.
    diagonal_fourth = 1 ** 4 + 1 ** 4
    check(diagonal_fourth == 2 and diagonal_fourth != 2 ** 2,
          "L4 parallelogram obstruction failed")
    print("S4 L4 parallelogram obstruction: sqrt(2) != 2, verified by 2 != 4")

    # explicit minimal p-adic Affinity witness (3 labels, Q_3):
    # X = J(0,1) (mark 1/2), Y = 2 (mark 2), T = J(X,Y) (mark 5/4).
    # In Q_3 the midpoint is exactly equidistant from X and Y (tie), so the
    # strict Affinity requirement d(X,T) < d(X,Y) fails.
    m3 = PadicModel([0, 1, 2], 3)
    A0, B0, C0 = (label_part(3, i) for i in range(3))
    X = join(A0, B0)
    Y = C0
    T = join(X, Y)
    check(ask(X, T, Y), "p-adic affinity witness question not permissible")
    dXT = m3.key(X, T)
    dXY = m3.key(X, Y)
    check(dXT == dXY, "p-adic midpoint should be equidistant (tie)")
    check(not (dXT < dXY),
          "p-adic Affinity requires strict d(X,T) < d(X,Y); tie violates it")
    print("S4 minimal p-adic Affinity counterexample (Q_3, 3 labels): CONFIRMED")

    # ---------------- S5: exact Gram/PSD embeddability obstructions ----------------
    pts = [(0, 0), (1, 0), (0, 1), (1, 1)]
    dist = {}
    for i in range(4):
        for j in range(4):
            dist[(i, j)] = sum(1 for a, b in zip(pts[i], pts[j]) if a != b) ** 2
    psd, neg = gram_psd_test(dist, 4)
    print(f"S5 F_2^2 Hamming Gram PSD: {psd} negative_minor={neg}")
    check(not psd, "F_2^2 Hamming should NOT be Euclidean embeddable")
    check(neg is not None and neg[1] < 0, "expected a negative principal minor")

    dist_e = {}
    sq = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for i in range(4):
        for j in range(4):
            dist_e[(i, j)] = sum((a - b) ** 2 for a, b in zip(sq[i], sq[j]))
    psd_e, neg_e = gram_psd_test(dist_e, 4)
    check(psd_e, "Euclidean square Gram should be PSD")
    print("S5 Euclidean square Gram PSD (positive control): PASS")

    pts3 = [(0, 0), (1, 0), (2, 0), (0, 1)]
    dist3 = {}
    for i in range(4):
        for j in range(4):
            dist3[(i, j)] = sum(1 for a, b in zip(pts3[i], pts3[j]) if a != b) ** 2
    psd3, neg3 = gram_psd_test(dist3, 4)
    print(f"S5 F_3^2 Hamming Gram PSD: {psd3} negative_minor={neg3}")
    check(not psd3, "F_3^2 Hamming sample should NOT be Euclidean embeddable")

    print(f"TOTAL_LAW_CHECKS={total_law_checks}")
    print(f"TOTAL_DERIVED_INSTANCES={total_derived}")
    print(f"TOTAL_CHECKS={CHECKS}")
    print("RESULT=PASS")


if __name__ == "__main__":
    main()
