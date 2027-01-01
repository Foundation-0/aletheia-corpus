#!/usr/bin/env python3
# Exact Wave-6C miner. Standard library only. No bare asserts.
# R4: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.

from fractions import Fraction
import math


def xgcd(a, b):
    s0, s1, t0, t1 = 1, 0, 0, 1
    aa, bb = a, b
    while bb != 0:
        q = aa // bb
        aa, bb = bb, aa - q * bb
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
    if aa < 0:
        aa, s0, t0 = -aa, -s0, -t0
    return aa, s0, t0


def snf_of_diagonal(diag):
    """Invariant factors of a diagonal matrix, zeros kept at the end."""
    vals = [abs(int(v)) for v in diag]
    nonzero = [v for v in vals if v != 0]
    zero_count = len(vals) - len(nonzero)
    changed = True
    while changed:
        changed = False
        nonzero.sort()
        for i in range(len(nonzero) - 1):
            a = nonzero[i]
            b = nonzero[i + 1]
            if a != 0 and b % a != 0:
                g = math.gcd(a, b)
                nonzero[i] = g
                nonzero[i + 1] = a // g * b
                changed = True
                break
    nonzero.sort()
    return nonzero + [0] * zero_count


def smith_normal_form(matrix):
    """Return (invariant_factors, det) for an integer matrix.

    invariant_factors has length min(nrows, ncols), each entry >= 0,
    with the divisibility chain on the nonzero prefix and zeros trailing.
    det is the determinant when the matrix is square, else 0.
    """
    if not matrix:
        return [], 0
    m = len(matrix)
    n = len(matrix[0])
    A = [list(row) for row in matrix]
    det_sign = 1
    square = m == n

    def add_row(i, j, k):
        if k == 0:
            return
        ri = A[i]
        rj = A[j]
        for c in range(n):
            ri[c] += k * rj[c]

    def add_col(i, j, k):
        if k == 0:
            return
        for r in range(m):
            A[r][i] += k * A[r][j]

    def swap_row(i, j):
        nonlocal det_sign
        if i == j:
            return
        A[i], A[j] = A[j], A[i]
        if square:
            det_sign = -det_sign

    def swap_col(i, j):
        nonlocal det_sign
        if i == j:
            return
        for r in range(m):
            A[r][i], A[r][j] = A[r][j], A[r][i]
        if square:
            det_sign = -det_sign

    def neg_row(i):
        nonlocal det_sign
        for c in range(n):
            A[i][c] = -A[i][c]
        if square:
            det_sign = -det_sign

    t = 0
    limit = m if m < n else n
    while t < limit:
        pr = None
        pc = None
        best = None
        for i in range(t, m):
            row = A[i]
            for j in range(t, n):
                v = row[j]
                if v != 0:
                    av = -v if v < 0 else v
                    if best is None or av < best:
                        best = av
                        pr = i
                        pc = j
                        if best == 1:
                            break
            if best == 1:
                break
        if pr is None:
            break
        swap_row(t, pr)
        swap_col(t, pc)
        if A[t][t] < 0:
            neg_row(t)
        guard = 0
        while True:
            guard += 1
            if guard > 1000000:
                raise SystemExit("snf-guard-exceeded")
            pivot = A[t][t]
            progressed = False
            for i in range(t + 1, m):
                v = A[i][t]
                if v == 0:
                    continue
                q = v // pivot
                if q != 0:
                    add_row(i, t, -q)
                    v = A[i][t]
                if v != 0:
                    swap_row(t, i)
                    if A[t][t] < 0:
                        neg_row(t)
                    progressed = True
                    break
            if progressed:
                continue
            pivot = A[t][t]
            for j in range(t + 1, n):
                v = A[t][j]
                if v == 0:
                    continue
                q = v // pivot
                if q != 0:
                    add_col(j, t, -q)
                    v = A[t][j]
                if v != 0:
                    swap_col(t, j)
                    if A[t][t] < 0:
                        neg_row(t)
                    progressed = True
                    break
            if progressed:
                continue
            pivot = A[t][t]
            bad_i = None
            bad_j = None
            for i in range(t + 1, m):
                row = A[i]
                for j in range(t + 1, n):
                    if row[j] % pivot != 0:
                        bad_i = i
                        bad_j = j
                        break
                if bad_i is not None:
                    break
            if bad_i is None:
                break
            add_row(t, bad_i, 1)
        t += 1
    diag = []
    for i in range(limit):
        diag.append(A[i][i])
    factors = snf_of_diagonal(diag)
    det = 0
    if square:
        prod = det_sign
        for v in diag:
            prod *= v
            if prod == 0:
                break
        det = prod
    return factors, det


def factors_compact(factors):
    """Drop trailing ones? No: keep every factor, but compress runs for printing.

    Print the full divisibility chain with zeros omitted from the tail marker.
    Format: rank, torsion product, then the factors that are not 1, with multiplicity,
    then zero-count. Also the raw tail of nontrivial factors.
    """
    nonzero = [f for f in factors if f != 0]
    zeros = len(factors) - len(nonzero)
    torsion = [f for f in nonzero if f != 1]
    prod = 1
    for f in nonzero:
        prod *= f
    return nonzero, torsion, zeros, prod


def fmt_factors(factors):
    nonzero, torsion, zeros, prod = factors_compact(factors)
    torsion_s = ",".join(str(t) for t in torsion) if torsion else "-"
    return "rank=%d zeros=%d torsion_prod=%d torsion=%s" % (
        len(nonzero),
        zeros,
        prod,
        torsion_s,
    )


def check_snf_samples():
    samples = []

    def run(name, M, expect_torsion, expect_det):
        fac, det = smith_normal_form(M)
        _, torsion, _, prod = factors_compact(fac)
        ok_t = torsion == expect_torsion
        ok_d = det == expect_det
        # divisibility
        nz = [f for f in fac if f != 0]
        ok_div = True
        for i in range(len(nz) - 1):
            if nz[i + 1] % nz[i] != 0:
                ok_div = False
        samples.append((name, ok_t and ok_d and ok_div, torsion, det, prod))
        return ok_t and ok_d and ok_div

    run("zero2", [[0, 0], [0, 0]], [], 0)
    run("id3", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], 1)
    run("d248", [[2, 0, 0], [0, 4, 0], [0, 0, 8]], [2, 4, 8], 64)
    run("d236", [[2, 0, 0], [0, 3, 0], [0, 0, 6]], [6, 6], 36)
    run("d46", [[4, 0], [0, 6]], [2, 12], 24)
    run("block", [[2, 4], [6, 8]], [2, 4], -8)
    run("rank1", [[2, 2], [2, 2]], [2], 0)
    run("swap", [[0, 2], [3, 0]], [6], -6)
    # 2x2 minors are 6, 6, -6, so the second factor is 6 and the first is 1.
    run("rect", [[2, 4, 6], [0, 3, 3]], [6], 0)
    # classical: coker of multiplication by 2 on Z^2 is (Z/2)^2, factors 2,2
    run("two", [[2, 0], [0, 2]], [2, 2], 4)
    all_ok = True
    lines = []
    for name, ok, torsion, det, prod in samples:
        lines.append(
            "SNF_SELFTEST %s %s torsion=%s det=%s prod=%s"
            % (name, "PASS" if ok else "FAIL", torsion, det, prod)
        )
        if not ok:
            all_ok = False
    return all_ok, lines


# ---------------------------------------------------------------------------
# Groups. Elements are ints. mult[a][b] = a*b. inv[a] = a^{-1}.
# ---------------------------------------------------------------------------

class Group(object):
    def __init__(self, name, n, mult, labels):
        self.name = name
        self.n = n
        self.mult = mult
        self.labels = labels
        self.inv = [0] * n
        self.ident = None
        for a in range(n):
            for b in range(n):
                if mult[a][b] == b and mult[b][a] == b:
                    # a is left and right identity if this holds for all b; check later
                    pass
        for e in range(n):
            if all(mult[e][b] == b and mult[b][e] == b for b in range(n)):
                self.ident = e
                break
        if self.ident is None:
            raise SystemExit("no-identity %s" % name)
        for a in range(n):
            found = None
            for b in range(n):
                if mult[a][b] == self.ident and mult[b][a] == self.ident:
                    found = b
                    break
            if found is None:
                raise SystemExit("no-inverse %s %s" % (name, a))
            self.inv[a] = found
        mtab = self.mult
        for a in range(n):
            for b in range(n):
                ab = mtab[a][b]
                for c in range(n):
                    if mtab[ab][c] != mtab[a][mtab[b][c]]:
                        raise SystemExit("nonassociative %s %d %d %d" % (name, a, b, c))
        self.order_of = []
        for a in range(n):
            p = a
            k = 1
            seen = 0
            while p != self.ident:
                p = mult[p][a]
                k += 1
                seen += 1
                if seen > n + 1:
                    raise SystemExit("order-loop %s" % name)
            self.order_of.append(k)

    def commutes(self, a, b):
        return self.mult[a][b] == self.mult[b][a]

    def commutator(self, a, b):
        # a^{-1} b^{-1} a b
        m = self.mult
        return m[m[self.inv[a]][self.inv[b]]][m[a][b]]

    def derived_subgroup(self):
        gens = []
        seen_g = set()
        for a in range(self.n):
            for b in range(self.n):
                c = self.commutator(a, b)
                if c not in seen_g:
                    seen_g.add(c)
                    gens.append(c)
        # BFS subgroup
        e = self.ident
        members = {e}
        queue = [e]
        while queue:
            g = queue.pop()
            for s in gens:
                h = self.mult[g][s]
                if h not in members:
                    members.add(h)
                    queue.append(h)
        return members

    def abelianization(self):
        derived = self.derived_subgroup()
        # cosets as frozensets via representative BFS
        e = self.ident
        rep_of = [-1] * self.n
        reps = []
        for start in range(self.n):
            if rep_of[start] != -1:
                continue
            rid = len(reps)
            reps.append(start)
            # coset = start * derived
            stack = [start]
            rep_of[start] = rid
            while stack:
                g = stack.pop()
                for d in derived:
                    h = self.mult[g][d]
                    if rep_of[h] == -1:
                        rep_of[h] = rid
                        stack.append(h)
        nab = len(reps)
        # multiplication of cosets
        mult = [[0] * nab for _ in range(nab)]
        for i in range(nab):
            for j in range(nab):
                prod = self.mult[reps[i]][reps[j]]
                mult[i][j] = rep_of[prod]
        labels = ["ab:%s" % self.labels[reps[i]] for i in range(nab)]
        return Group(self.name + "^ab", nab, mult, labels), rep_of

    def pow(self, a, k):
        e = self.ident
        if k == 0:
            return e
        if k < 0:
            a = self.inv[a]
            k = -k
        r = e
        base = a
        while k:
            if k & 1:
                r = self.mult[r][base]
            base = self.mult[base][base]
            k >>= 1
        return r


def left_sum_matrix(group, gens):
    """Matrix of I - sum_{s in gens} lambda(s), lambda(s): g |-> s*g.

    Duplicate generators are repeated (multiset).
    """
    n = group.n
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][i] = 1
    m = group.mult
    for s in gens:
        for g in range(n):
            h = m[s][g]
            A[h][g] -= 1
    return A


def op_I_minus_sum(group, gens):
    return left_sum_matrix(group, gens)


def op_ordered_product(group, s, t):
    """Matrix of lambda((1-s)(1-t)) = I - L_t - L_s + L_{s*t}."""
    st = group.mult[s][t]
    n = group.n
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][i] = 1
    m = group.mult
    for g in range(n):
        A[m[t][g]][g] -= 1
        A[m[s][g]][g] -= 1
        A[m[st][g]][g] += 1
    return A


def describe_gens(group, gens):
    parts = []
    for g in gens:
        parts.append("%s/o%d" % (group.labels[g], group.order_of[g]))
    commute = True
    for i in range(len(gens)):
        for j in range(i + 1, len(gens)):
            if not group.commutes(gens[i], gens[j]):
                commute = False
    return " ".join(parts), commute


def torsion_signature(group, gens):
    fac, det = smith_normal_form(op_I_minus_sum(group, gens))
    nonzero, torsion, zeros, prod = factors_compact(fac)
    labels, commute = describe_gens(group, gens)
    return {
        "labels": labels,
        "commute": commute,
        "torsion": torsion,
        "zeros": zeros,
        "rank": len(nonzero),
        "det": det,
        "prod": prod,
        "factors": fac,
    }


# ---------------------------------------------------------------------------
# Group constructors
# ---------------------------------------------------------------------------

def make_dihedral(n):
    # elements (k, p) -> index 2*k+p? k=0..n-1, p=0..1 reflection bit
    # index = k + n*p
    N = 2 * n

    def mul(a, b):
        ka, pa = a % n, a // n
        kb, pb = b % n, b // n
        # (k,1)*(m,*) = (k-m, 1-p? )
        if pa == 0:
            kc = (ka + kb) % n
            pc = pb
        else:
            kc = (ka - kb) % n
            pc = 1 - pb
        return kc + n * pc

    mult = [[mul(a, b) for b in range(N)] for a in range(N)]
    labels = []
    for a in range(N):
        k, p = a % n, a // n
        labels.append("r%d" % k if p == 0 else "r%ds" % k)
    return Group("D_%d" % n, N, mult, labels)


def make_affine(n):
    units = [a for a in range(n) if math.gcd(a, n) == 1]
    # element index in list of (a,b)
    elts = [(a, b) for a in units for b in range(n)]
    index = {elts[i]: i for i in range(len(elts))}

    def mul_elts(e, f):
        a, b = e
        c, d = f
        return ((a * c) % n, (a * d + b) % n)

    N = len(elts)
    mult = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            mult[i][j] = index[mul_elts(elts[i], elts[j])]
    labels = ["(%d,%d)" % elts[i] for i in range(N)]
    G = Group("Aff_%d" % n, N, mult, labels)
    G.elts = elts
    G.units = units
    return G


def make_heisenberg(p):
    elts = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    index = {elts[i]: i for i in range(len(elts))}

    def mul_elts(e, f):
        x, y, z = e
        a, b, c = f
        return ((x + a) % p, (y + b) % p, (z + c + x * b) % p)

    N = len(elts)
    mult = [[0] * N for _ in range(N)]
    for i, e in enumerate(elts):
        for j, f in enumerate(elts):
            mult[i][j] = index[mul_elts(e, f)]
    labels = ["(%d,%d,%d)" % elts[i] for i in range(N)]
    G = Group("Heis_%d" % p, N, mult, labels)
    G.elts = elts
    return G


def make_sl2(p):
    elts = []
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    if (a * d - b * c) % p == 1:
                        elts.append((a, b, c, d))
    index = {elts[i]: i for i in range(len(elts))}

    def mul_elts(e, f):
        a, b, c, d = e
        e1, f1, g1, h1 = f
        return (
            (a * e1 + b * g1) % p,
            (a * f1 + b * h1) % p,
            (c * e1 + d * g1) % p,
            (c * f1 + d * h1) % p,
        )

    N = len(elts)
    mult = [[0] * N for _ in range(N)]
    for i, e in enumerate(elts):
        for j, f in enumerate(elts):
            mult[i][j] = index[mul_elts(e, f)]
    labels = ["[%d %d|%d %d]" % elts[i] for i in range(N)]
    G = Group("SL2_%d" % p, N, mult, labels)
    G.elts = elts
    return G


def make_quaternion():
    # Q8 = {±1, ±i, ±j, ±k}
    # index 0..7: 1,-1,i,-i,j,-j,k,-k
    names = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
    # multiplication table via pairs
    # 1=0, -1=1, i=2, -i=3, j=4, -j=5, k=6, -k=7
    sign = {0: 1, 1: -1}
    # represent as (s, basis) basis 0,1,2,3 for 1,i,j,k and sign ±1
    def decode(idx):
        pairs = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
        return pairs[idx]

    def encode(sgn, basis):
        table = {(1, 0): 0, (-1, 0): 1, (1, 1): 2, (-1, 1): 3, (1, 2): 4, (-1, 2): 5, (1, 3): 6, (-1, 3): 7}
        return table[(sgn, basis)]

    # basis mult: 1,i,j,k
    # i*j=k, j*i=-k, j*k=i, k*j=-i, k*i=j, i*k=-j, i*i=-1, j*j=-1, k*k=-1
    bm = [[(1, 0) for _ in range(4)] for _ in range(4)]
    bm[0][0] = (1, 0)
    bm[0][1] = (1, 1)
    bm[0][2] = (1, 2)
    bm[0][3] = (1, 3)
    bm[1][0] = (1, 1)
    bm[1][1] = (-1, 0)
    bm[1][2] = (1, 3)
    bm[1][3] = (-1, 2)
    bm[2][0] = (1, 2)
    bm[2][1] = (-1, 3)
    bm[2][2] = (-1, 0)
    bm[2][3] = (1, 1)
    bm[3][0] = (1, 3)
    bm[3][1] = (1, 2)
    bm[3][2] = (-1, 1)
    bm[3][3] = (-1, 0)
    N = 8
    mult = [[0] * N for _ in range(N)]
    for a in range(N):
        sa, ba = decode(a)
        for b in range(N):
            sb, bb = decode(b)
            ms, mb = bm[ba][bb]
            mult[a][b] = encode(sa * sb * ms, mb)
    return Group("Q8", N, mult, names)


def make_symmetric4():
    # S4 on {0,1,2,3}, perms as tuples
    import itertools
    elts = list(itertools.permutations(range(4)))
    elts.sort()
    index = {elts[i]: i for i in range(len(elts))}

    def mul(p, q):
        # composition p after q: (p*q)(x) = p(q(x)). Left-to-right action.
        return tuple(p[q[x]] for x in range(4))

    N = len(elts)
    mult = [[0] * N for _ in range(N)]
    for i, p in enumerate(elts):
        for j, q in enumerate(elts):
            mult[i][j] = index[mul(p, q)]
    labels = ["".join(str(x) for x in elts[i]) for i in range(N)]
    G = Group("S4", N, mult, labels)
    G.elts = elts
    return G


def make_alternating4(S4):
    # even perms
    def sign_perm(p):
        inv = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if p[i] > p[j]:
                    inv += 1
        return inv % 2

    even = [i for i, p in enumerate(S4.elts) if sign_perm(p) == 0]
    index = {even[k]: k for k in range(len(even))}
    N = len(even)
    mult = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            prod = S4.mult[even[i]][even[j]]
            mult[i][j] = index[prod]
    labels = [S4.labels[even[i]] for i in range(N)]
    return Group("A4", N, mult, labels)


# ---------------------------------------------------------------------------
# World 1 sweeps
# ---------------------------------------------------------------------------

def emit(line, out):
    out.append(line)


def world1_dihedral(out):
    emit("SECTION WORLD1_DIHEDRAL", out)
    emit(
        "OP M(S)=I-sum_{s in S} L_s on the left regular Z-module. "
        "torsion = invariant factors > 1. "
        "comm_ctrl uses a commuting pair of the same orders when one exists.",
        out,
    )
    for n in range(3, 25):
        G = make_dihedral(n)
        # r = (1,0) index 1, s = (0,1) index n
        r = 1
        s = n  # k=0,p=1
        rs = G.mult[r][s]
        # noncommuting involution pair when both order 2: s and r*s
        pair_nc = (s, rs)
        info_nc = torsion_signature(G, pair_nc)
        # commuting control
        if n % 2 == 0:
            r_half = (n // 2)  # r^{n/2}, p=0, index n/2
            pair_c = (s, r_half)
            info_c = torsion_signature(G, pair_c)
            c_label = info_c["labels"]
            c_tor = info_c["torsion"]
            c_comm = info_c["commute"]
            c_det = info_c["det"]
            c_zeros = info_c["zeros"]
        else:
            # no central involution; commuting control is (r, r^{-1}) both order n
            pair_c = (r, G.inv[r])
            info_c = torsion_signature(G, pair_c)
            c_label = info_c["labels"]
            c_tor = info_c["torsion"]
            c_comm = info_c["commute"]
            c_det = info_c["det"]
            c_zeros = info_c["zeros"]
        # mixed rotation-reflection, the asymmetric Cayley pair
        info_m = torsion_signature(G, (r, s))
        ab, rep = G.abelianization()
        # images of the nc pair on abelianization, as a multiset
        ab_gens = [rep[pair_nc[0]], rep[pair_nc[1]]]
        info_ab = torsion_signature(ab, ab_gens)
        abm_gens = [rep[r], rep[s]]
        info_abm = torsion_signature(ab, abm_gens)
        emit(
            "D_n n=%d |G|=%d |ab|=%d nc_involutions=[%s] commute=%s %s det=%d zeros=%d"
            % (
                n,
                G.n,
                ab.n,
                info_nc["labels"],
                str(info_nc["commute"]).lower(),
                fmt_factors(info_nc["factors"]),
                info_nc["det"],
                info_nc["zeros"],
            ),
            out,
        )
        emit(
            "D_n n=%d comm_ctrl=[%s] commute=%s %s det=%d zeros=%d"
            % (
                n,
                c_label,
                str(c_comm).lower(),
                fmt_factors(info_c["factors"]),
                c_det,
                c_zeros,
            ),
            out,
        )
        emit(
            "D_n n=%d mixed_r_s=[%s] commute=%s %s det=%d"
            % (
                n,
                info_m["labels"],
                str(info_m["commute"]).lower(),
                fmt_factors(info_m["factors"]),
                info_m["det"],
            ),
            out,
        )
        emit(
            "D_n n=%d ab_of_nc_involutions=[%s] |ab|=%d %s det=%d"
            % (
                n,
                info_ab["labels"],
                ab.n,
                fmt_factors(info_ab["factors"]),
                info_ab["det"],
            ),
            out,
        )
        emit(
            "D_n n=%d ab_of_mixed=[%s] %s det=%d"
            % (
                n,
                info_abm["labels"],
                fmt_factors(info_abm["factors"]),
                info_abm["det"],
            ),
            out,
        )


def find_elt(G, pred):
    for i in range(G.n):
        if pred(i):
            return i
    return None


def world1_affine(out):
    emit("SECTION WORLD1_AFFINE", out)
    emit(
        "Aff(Z/nZ) = {(a,b): gcd(a,n)=1}, (a,b)*(c,d)=(ac, ad+b). "
        "mixed = translation t=(1,1) plus dilation d=(u,0), u a unit != 1. "
        "comm_trans = (t, t^2). comm_dil = (d, d^2) when d^2 != d and d^2 != 1, else (d, d). "
        "ab = images of the mixed pair on Aff^ab.",
        out,
    )
    for n in [3, 4, 5, 6, 7, 8, 9, 10, 12]:
        G = make_affine(n)
        # locate t=(1,1), d=(u,0)
        def is_t(i):
            return G.elts[i] == (1, 1)

        t = find_elt(G, is_t)
        units = [u for u in G.units if u != 1]
        # prefer primitive-ish: smallest u>1
        u = units[0]
        d = find_elt(G, lambda i, u=u: G.elts[i] == (u, 0))
        t2 = G.mult[t][t]
        d2 = G.mult[d][d]
        info_m = torsion_signature(G, (d, t))
        info_ct = torsion_signature(G, (t, t2))
        info_cd = torsion_signature(G, (d, d2))
        ab, rep = G.abelianization()
        info_ab = torsion_signature(ab, [rep[d], rep[t]])
        # also the two involutions (-1,0), (-1,1) when -1 is a unit (always) and distinct
        if n > 2:
            inv0 = find_elt(G, lambda i: G.elts[i] == (n - 1, 0))
            inv1 = find_elt(G, lambda i: G.elts[i] == (n - 1, 1))
            info_inv = torsion_signature(G, (inv0, inv1))
            if n % 2 == 0:
                invc = find_elt(G, lambda i: G.elts[i] == (n - 1, n // 2))
                info_invc = torsion_signature(G, (inv0, invc))
            else:
                info_invc = None
        else:
            info_inv = None
            info_invc = None
        emit(
            "Aff n=%d |G|=%d |ab|=%d u=%d mixed=[%s] commute=%s %s det=%d"
            % (
                n,
                G.n,
                ab.n,
                u,
                info_m["labels"],
                str(info_m["commute"]).lower(),
                fmt_factors(info_m["factors"]),
                info_m["det"],
            ),
            out,
        )
        emit(
            "Aff n=%d comm_trans=[%s] commute=%s %s det=%d"
            % (
                n,
                info_ct["labels"],
                str(info_ct["commute"]).lower(),
                fmt_factors(info_ct["factors"]),
                info_ct["det"],
            ),
            out,
        )
        emit(
            "Aff n=%d comm_dil=[%s] commute=%s %s det=%d"
            % (
                n,
                info_cd["labels"],
                str(info_cd["commute"]).lower(),
                fmt_factors(info_cd["factors"]),
                info_cd["det"],
            ),
            out,
        )
        emit(
            "Aff n=%d ab_mixed=[%s] |ab|=%d %s det=%d"
            % (
                n,
                info_ab["labels"],
                ab.n,
                fmt_factors(info_ab["factors"]),
                info_ab["det"],
            ),
            out,
        )
        if info_inv is not None:
            emit(
                "Aff n=%d nc_involutions=[%s] commute=%s %s det=%d"
                % (
                    n,
                    info_inv["labels"],
                    str(info_inv["commute"]).lower(),
                    fmt_factors(info_inv["factors"]),
                    info_inv["det"],
                ),
                out,
            )
        if info_invc is not None:
            emit(
                "Aff n=%d comm_involutions=[%s] commute=%s %s det=%d"
                % (
                    n,
                    info_invc["labels"],
                    str(info_invc["commute"]).lower(),
                    fmt_factors(info_invc["factors"]),
                    info_invc["det"],
                ),
                out,
            )


def world1_heisenberg(out):
    emit("SECTION WORLD1_HEISENBERG", out)
    emit(
        "Heis(Z/pZ), (x,y,z)*(a,b,c)=(x+a,y+b,z+c+x*b). "
        "mixed X=(1,0,0), Y=(0,1,0) do not commute. "
        "comm_ctrl X and X^2, and X with the central Z=(0,0,1). "
        "ab is (Z/p)^2.",
        out,
    )
    for p in [3, 5]:
        G = make_heisenberg(p)
        def loc(trip):
            return find_elt(G, lambda i, trip=trip: G.elts[i] == trip)
        X = loc((1, 0, 0))
        Y = loc((0, 1, 0))
        Z = loc((0, 0, 1))
        X2 = G.mult[X][X]
        info_m = torsion_signature(G, (X, Y))
        info_c = torsion_signature(G, (X, X2))
        info_z = torsion_signature(G, (X, Z))
        ab, rep = G.abelianization()
        info_ab = torsion_signature(ab, [rep[X], rep[Y]])
        # asymmetric three-generator: X, Y, X*Y (non-normal, not a union of classes)
        XY = G.mult[X][Y]
        info_3 = torsion_signature(G, (X, Y, XY))
        info_3c = torsion_signature(G, (X, X2, G.mult[X2][X]))
        emit(
            "Heis p=%d |G|=%d |ab|=%d mixed=[%s] commute=%s %s det=%d"
            % (p, G.n, ab.n, info_m["labels"], str(info_m["commute"]).lower(), fmt_factors(info_m["factors"]), info_m["det"]),
            out,
        )
        emit(
            "Heis p=%d comm_XX2=[%s] commute=%s %s det=%d"
            % (p, info_c["labels"], str(info_c["commute"]).lower(), fmt_factors(info_c["factors"]), info_c["det"]),
            out,
        )
        emit(
            "Heis p=%d comm_XZ=[%s] commute=%s %s det=%d"
            % (p, info_z["labels"], str(info_z["commute"]).lower(), fmt_factors(info_z["factors"]), info_z["det"]),
            out,
        )
        emit(
            "Heis p=%d ab_mixed=[%s] %s det=%d"
            % (p, info_ab["labels"], fmt_factors(info_ab["factors"]), info_ab["det"]),
            out,
        )
        emit(
            "Heis p=%d triple_XY_XY=[%s] commute=%s %s det=%d"
            % (p, info_3["labels"], str(info_3["commute"]).lower(), fmt_factors(info_3["factors"]), info_3["det"]),
            out,
        )
        emit(
            "Heis p=%d triple_comm=[%s] commute=%s %s det=%d"
            % (p, info_3c["labels"], str(info_3c["commute"]).lower(), fmt_factors(info_3c["factors"]), info_3c["det"]),
            out,
        )


def world1_sl2(out):
    emit("SECTION WORLD1_SL2", out)
    for p in [3, 5]:
        G = make_sl2(p)
        def loc(mat):
            return find_elt(G, lambda i, mat=mat: G.elts[i] == mat)
        U = loc((1, 1, 0, 1))
        V = loc((1, 0, 1, 1))
        # commuting: U and U^2
        U2 = G.mult[U][U]
        # W = [[0,-1],[1,0]] = (0, p-1, 1, 0)
        W = loc((0, p - 1, 1, 0))
        info_m = torsion_signature(G, (U, V))
        info_c = torsion_signature(G, (U, U2))
        info_w = torsion_signature(G, (U, W))
        ab, rep = G.abelianization()
        info_ab = torsion_signature(ab, [rep[U], rep[V]])
        emit(
            "SL2 p=%d |G|=%d |ab|=%d mixed_UV=[%s] commute=%s %s det=%d"
            % (p, G.n, ab.n, info_m["labels"], str(info_m["commute"]).lower(), fmt_factors(info_m["factors"]), info_m["det"]),
            out,
        )
        emit(
            "SL2 p=%d comm_UU2=[%s] commute=%s %s det=%d"
            % (p, info_c["labels"], str(info_c["commute"]).lower(), fmt_factors(info_c["factors"]), info_c["det"]),
            out,
        )
        emit(
            "SL2 p=%d mixed_UW=[%s] commute=%s %s det=%d"
            % (p, info_w["labels"], str(info_w["commute"]).lower(), fmt_factors(info_w["factors"]), info_w["det"]),
            out,
        )
        emit(
            "SL2 p=%d ab_UV=[%s] %s det=%d"
            % (p, info_ab["labels"], fmt_factors(info_ab["factors"]), info_ab["det"]),
            out,
        )


def world1_small(out):
    emit("SECTION WORLD1_Q8_S4_A4", out)
    Q = make_quaternion()
    # i index 2, j index 4, -1 index 1, k index 6
    i = 2
    j = 4
    m1 = 1
    info = torsion_signature(Q, (i, j))
    info_c = torsion_signature(Q, (i, Q.mult[i][i]))  # i and i^2=-1, they commute
    ab, rep = Q.abelianization()
    info_ab = torsion_signature(ab, [rep[i], rep[j]])
    emit(
        "Q8 mixed_ij=[%s] commute=%s %s det=%d |ab|=%d"
        % (info["labels"], str(info["commute"]).lower(), fmt_factors(info["factors"]), info["det"], ab.n),
        out,
    )
    emit(
        "Q8 comm_i_i2=[%s] commute=%s %s det=%d"
        % (info_c["labels"], str(info_c["commute"]).lower(), fmt_factors(info_c["factors"]), info_c["det"]),
        out,
    )
    emit(
        "Q8 ab_ij=[%s] %s det=%d"
        % (info_ab["labels"], fmt_factors(info_ab["factors"]), info_ab["det"]),
        out,
    )
    # sanity: i^2 = -1
    emit(
        "Q8_REL i^2=%s j^2=%s ij=%s ji=%s commute_ij=%s"
        % (
            Q.labels[Q.mult[i][i]],
            Q.labels[Q.mult[j][j]],
            Q.labels[Q.mult[i][j]],
            Q.labels[Q.mult[j][i]],
            str(Q.commutes(i, j)).lower(),
        ),
        out,
    )
    S4 = make_symmetric4()
    A4 = make_alternating4(S4)
    # transposition (01) and (02), 3-cycle (012), double transp (01)(23)
    def perm_index(G, tup):
        return find_elt(G, lambda i, tup=tup: G.elts[i] == tup)
    t01 = perm_index(S4, (1, 0, 2, 3))
    t02 = perm_index(S4, (2, 1, 0, 3))
    t23 = perm_index(S4, (0, 1, 3, 2))
    c3 = perm_index(S4, (1, 2, 0, 3))  # (012)
    dbl = perm_index(S4, (1, 0, 3, 2))  # (01)(23)
    info = torsion_signature(S4, (t01, t02))
    # (01) and (23) commute
    info_c = torsion_signature(S4, (t01, t23))
    ab, rep = S4.abelianization()
    info_ab = torsion_signature(ab, [rep[t01], rep[t02]])
    info_m = torsion_signature(S4, (t01, c3))
    emit(
        "S4 nc_transpositions=[%s] commute=%s %s det=%d |ab|=%d"
        % (info["labels"], str(info["commute"]).lower(), fmt_factors(info["factors"]), info["det"], ab.n),
        out,
    )
    emit(
        "S4 comm_disjoint_transp=[%s] commute=%s %s det=%d"
        % (info_c["labels"], str(info_c["commute"]).lower(), fmt_factors(info_c["factors"]), info_c["det"]),
        out,
    )
    emit(
        "S4 ab_nc_transp=[%s] %s det=%d"
        % (info_ab["labels"], fmt_factors(info_ab["factors"]), info_ab["det"]),
        out,
    )
    emit(
        "S4 mixed_transp_3cycle=[%s] commute=%s %s det=%d"
        % (info_m["labels"], str(info_m["commute"]).lower(), fmt_factors(info_m["factors"]), info_m["det"]),
        out,
    )
    # A4: 3-cycles (012) and (013)
    # A4 elements are even perms of S4 but different indexing.
    # Rebuild from labels via a fresh A4 multiplication using tuples.
    a_elts_labels = A4.labels
    # Use S4 even perms directly through A4. We stored labels as S4 label strings.
    # Find by label.
    def by_label(G, lab):
        for i, L in enumerate(G.labels):
            if L == lab:
                return i
        return None
    # (012) = tuple (1,2,0,3) label "1203"
    # (013) = (1,0,3,2)? (013): 0->1, 1->0, 3->? Let's compute tuple.
    # (012) sends 0->1,1->2,2->0,3->3 so tuple (1,2,0,3) label 1203
    # (013) sends 0->1,1->0,2->2,3->3? No (013) is 0->1, 1->3, 3->0, 2->2 so image tuple (1,3,2,0)
    c012 = by_label(A4, "1203")
    c013 = by_label(A4, "1320")
    # double transpositions in A4: (01)(23) = tuple (1,0,3,2) label "1032"
    # (02)(13) = (2,3,0,1) label "2301"
    d1 = by_label(A4, "1032")
    d2 = by_label(A4, "2301")
    if c012 is None or c013 is None or d1 is None or d2 is None:
        emit("A4_LOOKUP_FAIL labels=%s" % ",".join(a_elts_labels), out)
        return
    info = torsion_signature(A4, (c012, c013))
    info_c = torsion_signature(A4, (d1, d2))  # Klein four, commuting
    ab, rep = A4.abelianization()
    info_ab = torsion_signature(ab, [rep[c012], rep[c013]])
    emit(
        "A4 nc_3cycles=[%s] commute=%s %s det=%d |ab|=%d"
        % (info["labels"], str(info["commute"]).lower(), fmt_factors(info["factors"]), info["det"], ab.n),
        out,
    )
    emit(
        "A4 comm_klein=[%s] commute=%s %s det=%d"
        % (info_c["labels"], str(info_c["commute"]).lower(), fmt_factors(info_c["factors"]), info_c["det"]),
        out,
    )
    emit(
        "A4 ab_3cycles=[%s] %s det=%d"
        % (info_ab["labels"], fmt_factors(info_ab["factors"]), info_ab["det"]),
        out,
    )


# ---------------------------------------------------------------------------
# World 2. Closed complexes, Jacobian of F = linear coboundary part + bilinear.
# ---------------------------------------------------------------------------

def snf_torsion_only(M):
    if not M or not M[0]:
        return [], 0, 0
    fac, det = smith_normal_form(M)
    _, torsion, zeros, prod = factors_compact(fac)
    return torsion, prod, zeros


class Surface(object):
    def __init__(self, name, nV, edges, faces):
        # edges: list of (lo, hi) with lo < hi, undirected
        # faces: list of triples (a,b,c) oriented
        self.name = name
        self.nV = nV
        self.edges = list(edges)
        self.faces = list(faces)
        self.eindex = {e: i for i, e in enumerate(self.edges)}

    def edge_id(self, a, b):
        if a < b:
            return self.eindex[(a, b)], 1
        else:
            return self.eindex[(b, a)], -1


def octahedron():
    # 0=N, 1=S, 2,3,4,5 equator
    edges = []
    for eq in range(2, 6):
        edges.append((0, eq))
        edges.append((1, eq))
    edges.append((2, 3))
    edges.append((3, 4))
    edges.append((4, 5))
    edges.append((2, 5))
    faces = []
    eq = [2, 3, 4, 5]
    for i in range(4):
        a = eq[i]
        b = eq[(i + 1) % 4]
        faces.append((0, a, b))
        faces.append((1, b, a))
    return Surface("octahedron_S2", 6, edges, faces)


def flip_edge(surface, ea, eb):
    """2-2 flip across undirected edge ea-eb. Returns a new Surface or None if illegal."""
    e = (ea, eb) if ea < eb else (eb, ea)
    if e not in surface.eindex:
        return None
    incident = []
    for f in surface.faces:
        a, b, c = f
        verts = {a, b, c}
        if ea in verts and eb in verts:
            incident.append(f)
    if len(incident) != 2:
        return None
    others = []
    for f in incident:
        for v in f:
            if v != ea and v != eb:
                others.append(v)
    if len(others) != 2:
        return None
    p, q = others
    new_e = (p, q) if p < q else (q, p)
    if new_e in surface.eindex:
        return None  # not a simplicial flip
    edges = [ed for ed in surface.edges if ed != e]
    edges.append(new_e)
    faces = [f for f in surface.faces if f not in incident and (f[1], f[2], f[0]) not in incident and (f[2], f[0], f[1]) not in incident]
    # remove by vertex set
    inc_sets = [frozenset(f) for f in incident]
    faces = [f for f in surface.faces if frozenset(f) not in inc_sets]
    # new faces: (p, ea, q) and (p, q, eb) chosen so boundary orientation matches
    # Original faces: each is (apex, ea, eb) in some order.
    # Boundary cycle of the quad: p-ea-q-eb.
    # We orient new faces (ea, p, q) and (eb, q, p) so the internal new edge cancels.
    faces.append((ea, p, q))
    faces.append((eb, q, p))
    return Surface(surface.name + "_flip_%d_%d" % (p, q), surface.nV, edges, faces)


def torus33():
    # vertices (i,j) index 3*i+j, i,j in 0,1,2
    def vid(i, j):
        return (i % 3) * 3 + (j % 3)

    edges = []
    eindex = {}

    def add_edge(a, b):
        e = (a, b) if a < b else (b, a)
        if e not in eindex:
            eindex[e] = len(edges)
            edges.append(e)

    faces = []
    for i in range(3):
        for j in range(3):
            v00 = vid(i, j)
            v10 = vid(i + 1, j)
            v11 = vid(i + 1, j + 1)
            v01 = vid(i, j + 1)
            add_edge(v00, v10)
            add_edge(v10, v11)
            add_edge(v00, v11)
            add_edge(v00, v01)
            add_edge(v01, v11)
            faces.append((v00, v10, v11))
            faces.append((v00, v11, v01))
    return Surface("torus_3x3", 9, edges, faces)


def flip_specific_diagonal(surface, diagonal, new_edge, old_faces_vs, new_faces):
    e = diagonal if diagonal[0] < diagonal[1] else (diagonal[1], diagonal[0])
    ne = new_edge if new_edge[0] < new_edge[1] else (new_edge[1], new_edge[0])
    if e not in surface.eindex or ne in surface.eindex:
        return None
    edges = [ed for ed in surface.edges if ed != e] + [ne]
    drop = set(old_faces_vs)
    faces = [f for f in surface.faces if frozenset(f) not in drop]
    faces.extend(new_faces)
    return Surface(surface.name + "_flip", surface.nV, edges, faces)


def jacobian(surface, x, mode):
    """Rows = faces, cols = edges.

    mode 'linear': F = u+v+w
    mode 'bilinear': F = u+v+w + u*v
    mode 'cubic': F = u+v+w + u*v*w
    u,v,w are signed cochain values on oriented boundary edges ab,bc,ca.
    """
    nE = len(surface.edges)
    nF = len(surface.faces)
    J = [[0] * nE for _ in range(nF)]
    for fi, (a, b, c) in enumerate(surface.faces):
        specs = []
        for p, q in ((a, b), (b, c), (c, a)):
            eid, sgn = surface.edge_id(p, q)
            specs.append((eid, sgn))
        # signed values
        vals = []
        for eid, sgn in specs:
            vals.append(sgn * x[eid])
        u, v, w = vals
        # derivatives of F w.r.t. u,v,w
        if mode == "linear":
            du, dv, dw = 1, 1, 1
        elif mode == "bilinear":
            # F = u+v+w + u*v
            du, dv, dw = 1 + v, 1 + u, 1
        elif mode == "cubic":
            # F = u+v+w + u*v*w
            du = 1 + v * w
            dv = 1 + u * w
            dw = 1 + u * v
        else:
            raise SystemExit("bad-mode")
        derivs = (du, dv, dw)
        for (eid, sgn), dF in zip(specs, derivs):
            J[fi][eid] += dF * sgn
    return J


def cochain_from_heights(surface, h):
    x = [0] * len(surface.edges)
    for i, (a, b) in enumerate(surface.edges):
        # stored a<b, value x = h(b)-h(a) so it is a coboundary in the low-to-high orientation
        x[i] = h[b] - h[a]
    return x


def euler(surface):
    nE = len(surface.edges)
    nF = len(surface.faces)
    # V - E + F. For a closed surface each edge in 2 faces.
    return surface.nV - nE + nF


def edge_link_count(surface):
    counts = [0] * len(surface.edges)
    for a, b, c in surface.faces:
        for p, q in ((a, b), (b, c), (c, a)):
            eid, _sgn = surface.edge_id(p, q)
            counts[eid] += 1
    return counts


def world2(out):
    emit("SECTION WORLD2_PACHNER_JACOBIAN", out)
    emit(
        "F_f = u+v+w (linear) or u+v+w+u*v (bilinear) or u+v+w+u*v*w (cubic), "
        "u,v,w signed edge values on the oriented boundary. "
        "J is the integer Jacobian at a cochain x. "
        "linear at every x equals the coboundary matrix. "
        "A torsion factor present for bilinear/cubic and absent for linear is the nonlinear excess.",
        out,
    )
    base = octahedron()
    flipped = flip_edge(base, 2, 3)
    emit(
        "octa V=%d E=%d F=%d euler=%d link=%s"
        % (base.nV, len(base.edges), len(base.faces), euler(base), edge_link_count(base)),
        out,
    )
    if flipped is None:
        emit("octa_flip FAIL", out)
    else:
        emit(
            "octa_flip V=%d E=%d F=%d euler=%d link=%s edges_added_ok=%s"
            % (
                flipped.nV,
                len(flipped.edges),
                len(flipped.faces),
                euler(flipped),
                edge_link_count(flipped),
                str(len(flipped.edges) == len(base.edges)).lower(),
            ),
            out,
        )
    tor = torus33()
    emit(
        "torus33 V=%d E=%d F=%d euler=%d"
        % (tor.nV, len(tor.edges), len(tor.faces), euler(tor)),
        out,
    )
    # flip diagonal of square (0,0): verts v00=0, v10=3, v11=4, v01=1 if vid=3*i+j?
    # vid(i,j)=(i%3)*3+(j%3). vid(0,0)=0, vid(1,0)=3, vid(1,1)=4, vid(0,1)=1.
    # diagonal (0,4), anti-diagonal (3,1)
    v00, v10, v11, v01 = 0, 3, 4, 1
    tor_flip = flip_specific_diagonal(
        tor,
        (v00, v11),
        (v10, v01),
        [frozenset((v00, v10, v11)), frozenset((v00, v11, v01))],
        [(v00, v10, v01), (v10, v11, v01)],
    )
    if tor_flip is None:
        emit("torus_flip FAIL", out)
    else:
        emit(
            "torus_flip V=%d E=%d F=%d euler=%d"
            % (tor_flip.nV, len(tor_flip.edges), len(tor_flip.faces), euler(tor_flip)),
            out,
        )

    def report(tag, surface, x, modes):
        for mode in modes:
            J = jacobian(surface, x, mode)
            torsion, prod, zeros = snf_torsion_only(J)
            tor_s = ",".join(str(t) for t in torsion) if torsion else "-"
            emit(
                "%s mode=%s %s torsion=%s torsion_prod=%d zeros=%d"
                % (tag, mode, "x=" + ",".join(str(v) for v in x), tor_s, prod, zeros),
                out,
            )

    modes = ["linear", "bilinear", "cubic"]
    # octahedron cochains
    z = [0] * len(base.edges)
    report("octa", base, z, modes)
    # height (1,0,0,0,0,0)
    h = [0] * base.nV
    h[0] = 1
    report("octa", base, cochain_from_heights(base, h), modes)
    h2 = [0, 0, 1, 0, 0, 0]
    report("octa", base, cochain_from_heights(base, h2), modes)
    # single edge
    e1 = [0] * len(base.edges)
    e1[0] = 1
    report("octa", base, e1, modes)
    e2 = [0] * len(base.edges)
    e2[0] = 2
    e2[1] = -1
    report("octa", base, e2, modes)
    # all-one weights
    ones = [1] * len(base.edges)
    report("octa", base, ones, modes)
    if flipped is not None:
        zf = [0] * len(flipped.edges)
        report("octa_flip", flipped, zf, modes)
        # transport is not edge-id stable; evaluate the same patterns on the flipped edge set
        report("octa_flip", flipped, cochain_from_heights(flipped, h), modes)
        report("octa_flip", flipped, cochain_from_heights(flipped, h2), modes)
        onesf = [1] * len(flipped.edges)
        report("octa_flip", flipped, onesf, modes)
        # the edge that was the equator 2-3 is gone; put weight 1 on every old-type pattern:
        xf = [0] * len(flipped.edges)
        xf[0] = 1
        report("octa_flip", flipped, xf, modes)

    zt = [0] * len(tor.edges)
    report("torus", tor, zt, modes)
    ht = [0] * tor.nV
    ht[0] = 1
    report("torus", tor, cochain_from_heights(tor, ht), modes)
    ht2 = [0] * tor.nV
    # a non-constant closed direction: heights = i coordinate
    for i in range(3):
        for j in range(3):
            ht2[i * 3 + j] = i
    report("torus", tor, cochain_from_heights(tor, ht2), modes)
    # flux through one horizontal family: set all edges equal to 1
    report("torus", tor, [1] * len(tor.edges), modes)
    # sparse
    xs = [0] * len(tor.edges)
    xs[0] = 1
    xs[1] = 3
    report("torus", tor, xs, modes)
    if tor_flip is not None:
        report("torus_flip", tor_flip, [0] * len(tor_flip.edges), modes)
        report("torus_flip", tor_flip, cochain_from_heights(tor_flip, ht), modes)
        report("torus_flip", tor_flip, cochain_from_heights(tor_flip, ht2), modes)
        report("torus_flip", tor_flip, [1] * len(tor_flip.edges), modes)

    # Compare linear vs bilinear torsion on a grid of small cochains for the octahedron.
    # Record cases where bilinear torsion is not equal to linear torsion.
    emit("SUBSECTION WORLD2_EXCESS_SEARCH", out)
    excess_hits = 0
    checked = 0
    examples = []
    # box on 12 edges is 3^12 huge. Use height functions plus low-weight edge vectors of weight <= 2.
    height_set = []
    for mask in range(64):
        hh = []
        for v in range(6):
            hh.append((mask >> v) & 1)
        height_set.append(hh)
    # also {-1,0,1} on vertex 0 and equator differences
    for a in range(-2, 3):
        for b in range(-2, 3):
            hh = [a, b, 0, 0, 0, 0]
            height_set.append(hh)
    seen_x = set()
    for hh in height_set:
        xx = tuple(cochain_from_heights(base, hh))
        seen_x.add(xx)
    # single and double edge spikes
    for i in range(len(base.edges)):
        xx = [0] * len(base.edges)
        xx[i] = 1
        seen_x.add(tuple(xx))
        xx[i] = 2
        seen_x.add(tuple(xx))
        xx[i] = -1
        seen_x.add(tuple(xx))
    for i in range(len(base.edges)):
        for j in range(i + 1, len(base.edges)):
            xx = [0] * len(base.edges)
            xx[i] = 1
            xx[j] = -1
            seen_x.add(tuple(xx))
    for xx in sorted(seen_x):
        checked += 1
        Jl = jacobian(base, xx, "linear")
        Jb = jacobian(base, xx, "bilinear")
        tl, pl, zl = snf_torsion_only(Jl)
        tb, pb, zb = snf_torsion_only(Jb)
        if tl != tb or zl != zb:
            excess_hits += 1
            if len(examples) < 12:
                examples.append((xx, tl, tb, zl, zb, pl, pb))
    emit(
        "octa_excess_search checked=%d excess_hits=%d"
        % (checked, excess_hits),
        out,
    )
    for xx, tl, tb, zl, zb, pl, pb in examples:
        emit(
            "octa_excess x=%s linear_torsion=%s bilinear_torsion=%s linear_zeros=%d bilinear_zeros=%d linear_prod=%d bilinear_prod=%d"
            % (
                ",".join(str(v) for v in xx),
                ",".join(str(t) for t in tl) if tl else "-",
                ",".join(str(t) for t in tb) if tb else "-",
                zl,
                zb,
                pl,
                pb,
            ),
            out,
        )

    # torus excess on height functions only (cochains from Z/3-valued and small heights)
    excess_t = 0
    checked_t = 0
    examples_t = []
    height_t = []
    for mask in range(512):
        hh = []
        for v in range(9):
            hh.append((mask >> v) & 1)
        height_t.append(hh)
    for a in range(-2, 3):
        for b in range(-2, 3):
            hh = [0] * 9
            hh[0] = a
            hh[4] = b
            height_t.append(hh)
            hh2 = [0] * 9
            for i in range(3):
                for j in range(3):
                    hh2[i * 3 + j] = a * i + b * j
            height_t.append(hh2)
    seen_t = set()
    for hh in height_t:
        seen_t.add(tuple(cochain_from_heights(tor, hh)))
    for i in range(len(tor.edges)):
        xx = [0] * len(tor.edges)
        xx[i] = 1
        seen_t.add(tuple(xx))
    for xx in sorted(seen_t):
        checked_t += 1
        tl, pl, zl = snf_torsion_only(jacobian(tor, xx, "linear"))
        tb, pb, zb = snf_torsion_only(jacobian(tor, xx, "bilinear"))
        if tl != tb or zl != zb:
            excess_t += 1
            if len(examples_t) < 8:
                examples_t.append((xx, tl, tb, zl, zb, pl, pb))
    emit(
        "torus_excess_search checked=%d excess_hits=%d" % (checked_t, excess_t),
        out,
    )
    for xx, tl, tb, zl, zb, pl, pb in examples_t:
        emit(
            "torus_excess x=%s linear_torsion=%s bilinear_torsion=%s linear_zeros=%d bilinear_zeros=%d linear_prod=%d bilinear_prod=%d"
            % (
                ",".join(str(v) for v in xx),
                ",".join(str(t) for t in tl) if tl else "-",
                ",".join(str(t) for t in tb) if tb else "-",
                zl,
                zb,
                pl,
                pb,
            ),
            out,
        )

    # 3D: boundary of the 4-simplex, then 1-4, then a legal 2-3.
    emit("SUBSECTION WORLD2_3D_PACHNER", out)
    world2_3d(out)


def tet_faces(tet):
    a, b, c, d = tet
    # oriented boundary faces, outward for the sorted orientation sign
    # standard: even perm of (a,b,c,d) has positive orientation if we take
    # faces (b,c,d), -(a,c,d), (a,b,d), -(a,b,c) when (a,b,c,d) is positive.
    return [(b, c, d), (a, d, c), (a, b, d), (a, c, b)]


def complex_from_tets(name, tets):
    """Build edge list and face list (each internal face once) from tet vertex tuples."""
    face_count = {}
    for tet in tets:
        for f in tet_faces(tet):
            key = frozenset(f)
            face_count[key] = face_count.get(key, 0) + 1
    # oriented representative: first time we see it
    faces = []
    seen = set()
    for tet in tets:
        for f in tet_faces(tet):
            key = frozenset(f)
            if key not in seen:
                seen.add(key)
                faces.append(f)
    edges = []
    eindex = {}
    for f in faces:
        a, b, c = f
        for p, q in ((a, b), (b, c), (c, a)):
            e = (p, q) if p < q else (q, p)
            if e not in eindex:
                eindex[e] = len(edges)
                edges.append(e)
    verts = set()
    for tet in tets:
        verts.update(tet)
    return {
        "name": name,
        "tets": list(tets),
        "faces": faces,
        "edges": edges,
        "eindex": eindex,
        "nV": len(verts),
        "face_count": face_count,
    }


def surface_from_complex(comp):
    return Surface(comp["name"], comp["nV"], comp["edges"], comp["faces"])


def world2_3d(out):
    # S^3 = boundary of 4-simplex on vertices 0,1,2,3,4
    tets0 = []
    verts = [0, 1, 2, 3, 4]
    for i in range(5):
        tet = tuple(v for v in verts if v != i)
        tets0.append(tet)
    c0 = complex_from_tets("S3_5", tets0)
    fc = c0["face_count"]
    bad = [k for k, v in fc.items() if v != 2]
    emit(
        "S3_5 V=%d E=%d F=%d T=%d faces_not_double=%d euler_3d=%d"
        % (
            c0["nV"],
            len(c0["edges"]),
            len(c0["faces"]),
            len(c0["tets"]),
            len(bad),
            c0["nV"] - len(c0["edges"]) + len(c0["faces"]) - len(c0["tets"]),
        ),
        out,
    )
    # 1-4 on tet (0,1,2,3), new vertex 5
    tets1 = [tet for tet in tets0 if set(tet) != set((0, 1, 2, 3))]
    tets1.extend([(5, 0, 1, 2), (5, 0, 1, 3), (5, 0, 2, 3), (5, 1, 2, 3)])
    c1 = complex_from_tets("S3_14", tets1)
    fc1 = c1["face_count"]
    bad1 = [k for k, v in fc1.items() if v != 2]
    emit(
        "S3_14 V=%d E=%d F=%d T=%d faces_not_double=%d euler_3d=%d"
        % (
            c1["nV"],
            len(c1["edges"]),
            len(c1["faces"]),
            len(c1["tets"]),
            len(bad1),
            c1["nV"] - len(c1["edges"]) + len(c1["faces"]) - len(c1["tets"]),
        ),
        out,
    )
    # 2-3: tets (0,1,2,4) and (5,0,1,2) share face 012, apexes 4 and 5, edge 45 absent.
    share = frozenset((0, 1, 2))
    has_a = (0, 1, 2, 4) in [tuple(sorted(t)) for t in tets1] or any(set(t) == set((0, 1, 2, 4)) for t in tets1)
    has_b = any(set(t) == set((5, 0, 1, 2)) for t in tets1)
    edge45 = (4, 5) in c1["eindex"]
    emit(
        "S3_23_legal share012=%s tet0124=%s tet5012=%s edge45_already=%s"
        % (str(True).lower(), str(has_a).lower(), str(has_b).lower(), str(edge45).lower()),
        out,
    )
    tets2 = [t for t in tets1 if set(t) != set((0, 1, 2, 4)) and set(t) != set((5, 0, 1, 2))]
    tets2.extend([(0, 1, 4, 5), (0, 2, 4, 5), (1, 2, 4, 5)])
    c2 = complex_from_tets("S3_23", tets2)
    fc2 = c2["face_count"]
    bad2 = [k for k, v in fc2.items() if v != 2]
    emit(
        "S3_23 V=%d E=%d F=%d T=%d faces_not_double=%d euler_3d=%d edge45=%s"
        % (
            c2["nV"],
            len(c2["edges"]),
            len(c2["faces"]),
            len(c2["tets"]),
            len(bad2),
            c2["nV"] - len(c2["edges"]) + len(c2["faces"]) - len(c2["tets"]),
            str((4, 5) in c2["eindex"]).lower(),
        ),
        out,
    )
    # Jacobian on the 2-skeleton at zero and at a height function, three modes.
    for comp in (c0, c1, c2):
        surf = surface_from_complex(comp)
        # renumber vertices are not 0..nV-1 necessarily (vertex 5). Heights keyed by max vertex id.
        maxv = 0
        for a, b in surf.edges:
            if a > maxv:
                maxv = a
            if b > maxv:
                maxv = b
        for face in surf.faces:
            for v in face:
                if v > maxv:
                    maxv = v
        h0 = [0] * (maxv + 1)
        x0 = cochain_from_heights(surf, h0)
        h1 = [0] * (maxv + 1)
        h1[0] = 1
        if maxv >= 5:
            h1[5] = 2
        x1 = cochain_from_heights(surf, h1)
        ones = [1] * len(surf.edges)
        for mode in ("linear", "bilinear", "cubic"):
            for tag, xx in (("zero", x0), ("height", x1), ("ones", ones)):
                torsion, prod, zeros = snf_torsion_only(jacobian(surf, xx, mode))
                tor_s = ",".join(str(t) for t in torsion) if torsion else "-"
                emit(
                    "%s x=%s mode=%s torsion=%s torsion_prod=%d zeros=%d rows=%d cols=%d"
                    % (comp["name"], tag, mode, tor_s, prod, zeros, len(surf.faces), len(surf.edges)),
                    out,
                )

    # Nonlinear 1-4 defect on one tet: Phi of four new edge weights.
    # Image gaps beyond the gcd of the six old edge weights.
    emit("SUBSECTION WORLD2_14_QUADRATIC_IMAGE", out)
    quadratic_image_search(out)


def phi_14(coeff, p, q, r, s):
    # coeff = (x_AB, x_AC, x_AD, x_BC, x_BD, x_CD) = (c, b, d, a, e, f)
    # Phi = p*q*c + p*r*b + p*s*d + q*r*a + q*s*e + r*s*f
    c, b, d, a, e, f = coeff
    return p * q * c + p * r * b + p * s * d + q * r * a + q * s * e + r * s * f


def quadratic_image_search(out):
    """Search small coeff vectors for an image that is not the gcd ideal."""
    # Exact certificate on a finite box, plus an algebraic reduction when it factors.
    hits = []
    checked = 0
    # coeffs in -2..2, not all zero, up to symmetry we just brute 5^6 = 15625
    for vals in range(-2, 3):
        pass
    from itertools import product
    for coeff in product(range(-2, 3), repeat=6):
        if all(v == 0 for v in coeff):
            continue
        g = 0
        for v in coeff:
            g = math.gcd(g, abs(v))
        if g == 0:
            continue
        checked += 1
        # image mod g is 0. Search whether every multiple of g up to a bound is hit,
        # inside the box {-3..3}^4. Also record the generated subgroup (gcd of attained values).
        attained_gcd = 0
        attained = set()
        for p, q, r, s in product(range(-3, 4), repeat=4):
            val = phi_14(coeff, p, q, r, s)
            attained.add(val)
            attained_gcd = math.gcd(attained_gcd, abs(val))
        # subgroup index candidate: attained_gcd / g  (g always divides attained)
        if attained_gcd != g:
            # values miss a whole residue tower: image sits in attained_gcd Z, stricter than gZ
            if len(hits) < 15:
                hits.append((coeff, g, attained_gcd, "thinner_ideal"))
        else:
            # gcd matches, but the set may still miss small elements of gZ (quadratic gaps)
            missing = []
            for k in range(-6, 7):
                if (g * k) not in attained:
                    missing.append(g * k)
            if missing and len(hits) < 15:
                hits.append((coeff, g, attained_gcd, "gap:" + ",".join(str(m) for m in missing)))
    emit(
        "phi14_box coeff in {-2..2}^6 new_edges in {-3..3}^4 checked=%d recorded=%d"
        % (checked, len(hits)),
        out,
    )
    for coeff, g, ag, kind in hits:
        emit(
            "phi14_hit coeff=%s gcd_coeff=%d gcd_values=%d kind=%s"
            % (",".join(str(c) for c in coeff), g, ag, kind),
            out,
        )
    # Targeted exact families, proved by exhaustion on a stated box AND an algebraic factor.
    # Family A: coeff = (0,0,0,0,0,N) so Phi = N*r*s. Image on Z is N*Z. No gap beyond gcd.
    # Family B: coeff = (k, k, k, k, k, k). Phi = k*psi, psi represents 1, so image = kZ.
    # Family C: a quadratic gap. Search mod 4 obstructions.
    emit("SUBSECTION WORLD2_14_EXACT_FAMILIES", out)
    # Prove image of psi = pq+pr+ps+qr+qs+rs is all of Z, by psi(n,1,0,0)=n.
    for n in [-5, -1, 0, 1, 2, 7]:
        val = phi_14((1, 1, 1, 1, 1, 1), n, 1, 0, 0)
        emit("phi14_universal n=%d psi=%d" % (n, val), out)
    # Mod 2: if every coeff is even, Phi is even. That is the gcd.
    # Extra gap mod 4: all coeff ≡ 2 mod 4. Then Phi/2 = sum of products of coeffs/2.
    # If every coeff ≡ 2 (mod 4), write coeff=2*odd? 2 mod 4 means 2*(odd).
    # Phi = 2*Phi_half where Phi_half has all-odd coefficients.
    # All-odd: pq+... each product of two new-edges. Look mod 2.
    # Certificate: coeff all equal to 2. gcd=2. Does Phi hit 2?
    # phi = 2*psi, psi hits 1, so Phi hits 2. No extra gap.
    val = phi_14((2, 2, 2, 2, 2, 2), 1, 1, 0, 0)
    emit("phi14_all2_hits %d" % val, out)
    # Genuine gap search: the FORM pq + rs represents all Z.
    # The form 2pq+2rs represents all of 2Z.
    # Try coeff (2,0,0,0,0,2): Phi = 2*q*r? Wait mapping:
    # c,b,d,a,e,f = xAB,xAC,xAD,xBC,xBD,xCD
    # Phi = pq c + pr b + ps d + qr a + qs e + rs f
    # (2,0,0,0,0,2) => Phi = 2*p*q + 2*r*s. Hits 2 at p=q=1,r=s=0.
    val = phi_14((2, 0, 0, 0, 0, 2), 1, 1, 0, 0)
    emit("phi14_two_edges_hits %d" % val, out)
    # Coupled gap from the dihedral-style square: fix three new edges and vary one.
    # Report the exact image of Phi for several frozen coeff, by factoring as a linear form in one variable.
    # Phi is bilinear. As a function of (p,q,r,s) it is the off-diagonal pairing.
    # Complete: treat as (1/2) X^T A X.
    # For fixed (q,r,s), Phi is linear in p: p*(q*c + r*b + s*d) + (qr*a + qs*e + rs*f).
    # So the image is the set of all integer linear values as the coefficient of p runs through the ideal
    # generated by... the coefficient of p is an arbitrary? No, q,r,s vary, so the linear coefficient
    # runs through the ideal generated by c,b,d only if q,r,s can isolate them.
    # Image contains cZ, bZ, dZ, aZ, eZ, fZ by setting one pair to 1 and the rest 0.
    # Therefore image CONTAINS gZ where g = gcd of the six coeffs, and image is CONTAINED in gZ.
    # Hence image = gZ exactly, for every coeff, over all of Z^4 (not just a box).
    # This kills a "quadratic floor" claim for the 1-4 face-product sum: it is the gcd ideal.
    emit(
        "phi14_theorem image_equals_gcd because each coeff is attained: "
        "Phi(1,1,0,0)=c, Phi(1,0,1,0)=b, Phi(1,0,0,1)=d, Phi(0,1,1,0)=a, Phi(0,1,0,1)=e, Phi(0,0,1,1)=f",
        out,
    )
    for coeff, (p, q, r, s), which in [
        ((3, 0, 0, 0, 0, 0), (1, 1, 0, 0), "c"),
        ((0, 5, 0, 0, 0, 0), (1, 0, 1, 0), "b"),
        ((0, 0, -4, 0, 0, 0), (1, 0, 0, 1), "d"),
        ((0, 0, 0, 6, 0, 0), (0, 1, 1, 0), "a"),
        ((0, 0, 0, 0, 8, 0), (0, 1, 0, 1), "e"),
        ((0, 0, 0, 0, 0, -2), (0, 0, 1, 1), "f"),
        ((2, 4, 6, 8, 10, 12), (1, 1, 0, 0), "c_of_gcd2"),
    ]:
        emit(
            "phi14_attain which=%s coeff=%s pqrs=%d,%d,%d,%d Phi=%d"
            % (
                which,
                ",".join(str(c) for c in coeff),
                p, q, r, s,
                phi_14(coeff, p, q, r, s),
            ),
            out,
        )
    # So pure face-product sum is N0 (gcd). Record it as a killed control, not a claim.
    # The coupled object that can still be nonclassical is the JACOBIAN torsion, already printed.
    emit("phi14_status KILLED_AS_GCD_IDEAL do_not_claim", out)


# ---------------------------------------------------------------------------
# World 3. SL2(Z) and M3 words, max-plus sync, SNF of the word lattice.
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(p):
            aik = A[i][k]
            if aik == 0:
                continue
            Bk = B[k]
            Ci = C[i]
            for j in range(m):
                Ci[j] += aik * Bk[j]
    return C


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_eq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def mat_tr(A):
    s = 0
    for i in range(len(A)):
        s += A[i][i]
    return s


def mat_pow(A, k):
    n = len(A)
    R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = A
    while k:
        if k & 1:
            R = mat_mul(R, B)
        B = mat_mul(B, B)
        k >>= 1
    return R


def vec_of(A):
    v = []
    for row in A:
        for x in row:
            v.append(x)
    return v


def maxplus_mul(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            best = None
            for k in range(p):
                s = A[i][k] + B[k][j]
                if best is None or s > best:
                    best = s
            C[i][j] = best
    return C


def trop_rank1(M):
    """All rows differ by a constant: M_ij - M_i0 == M_0j - M_00 for every i,j.
    Equivalently every 2x2 tropical minor vanishes.
    """
    rows = len(M)
    cols = len(M[0])
    for i in range(rows):
        shift = M[i][0] - M[0][0]
        for j in range(cols):
            if M[i][j] - M[0][j] != shift:
                return False
    return True


def all_words(A, B, L, mode):
    """Return list of length-L products. mode 'ord' or 'maxplus'."""
    cur = [A, B] if L == 1 else None
    if L == 1:
        return [A, B]
    level = [A, B]
    mul = mat_mul if mode == "ord" else maxplus_mul
    for _ in range(1, L):
        nxt = []
        for M in level:
            nxt.append(mul(M, A))
            nxt.append(mul(M, B))
        level = nxt
    return level


def word_lattice_snf(words):
    if not words:
        return [], 0
    cols = len(words)
    rows = len(vec_of(words[0]))
    # matrix is rows x cols; our snf handles rectangular
    M = [[0] * cols for _ in range(rows)]
    for j, W in enumerate(words):
        v = vec_of(W)
        for i in range(rows):
            M[i][j] = v[i]
    fac, _det = smith_normal_form(M)
    return fac


def residue_obstruction(A, B, mod, max_len):
    """BFS the semigroup generated by A,B inside M_n(Z/mod). Return trace set and size."""
    n = len(A)
    def norm(M):
        return tuple(tuple(M[i][j] % mod for j in range(n)) for i in range(n))
    def mul_mod(P, Q):
        R = [[0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                pik = P[i][k]
                if pik == 0:
                    continue
                for j in range(n):
                    R[i][j] = (R[i][j] + pik * Q[k][j]) % mod
        return tuple(tuple(row) for row in R)
    start = [norm(A), norm(B)]
    seen = set()
    queue = []
    traces = set()
    for s in start:
        if s not in seen:
            seen.add(s)
            queue.append(s)
            traces.add(sum(s[i][i] for i in range(n)) % mod)
    # Full semigroup, not length-bounded, but cap the state count.
    head = 0
    while head < len(queue):
        M = queue[head]
        head += 1
        if len(seen) > 20000:
            break
        for G in start:
            N = mul_mod(M, G)
            if N not in seen:
                seen.add(N)
                queue.append(N)
                traces.add(sum(N[i][i] for i in range(n)) % mod)
    return traces, len(seen)


def factorize_small(n):
    n = abs(int(n))
    if n <= 1:
        return []
    fac = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            c = 0
            while n % p == 0:
                n //= p
                c += 1
            fac.append((p, c))
        p += 1 if p == 2 else 2
    if n > 1:
        fac.append((n, 1))
    return fac


def world3(out):
    emit("SECTION WORLD3_SEMIGROUP", out)
    I2 = [[1, 0], [0, 1]]
    pairs = [
        ("EF_nc", [[1, 1], [0, 1]], [[1, 0], [1, 1]], False),
        ("E_E2_comm", [[1, 1], [0, 1]], [[1, 2], [0, 1]], True),
        ("A_B_tr3", [[2, 1], [1, 1]], [[1, 1], [1, 2]], False),
        ("U_S", [[1, 2], [0, 1]], [[0, -1], [1, 1]], False),
        ("U_S_comm_ctrl", [[1, 2], [0, 1]], [[1, 4], [0, 1]], True),
    ]
    # verify commute flags and det 1
    for name, A, B, expect_comm in pairs:
        comm = mat_eq(mat_mul(A, B), mat_mul(B, A))
        emit(
            "PAIR %s detA=%d detB=%d commute=%s expect_comm=%s trA=%d trB=%d"
            % (name, mat_det2(A), mat_det2(B), str(comm).lower(), str(expect_comm).lower(), mat_tr(A), mat_tr(B)),
            out,
        )
        if comm != expect_comm or mat_det2(A) != 1 or mat_det2(B) != 1:
            emit("PAIR_CHECK_FAIL %s" % name, out)

    # M3 pairs
    Mpairs = [
        ("M3_nc", [[1, 1, 0], [0, 1, 1], [1, 0, 1]], [[1, 0, 1], [1, 1, 0], [0, 1, 1]]),
        ("M3_comm", [[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[1, 2, 0], [0, 1, 0], [0, 0, 1]]),
        ("M3_nc2", [[2, 1, 0], [0, 2, 1], [1, 0, 2]], [[2, 0, 1], [1, 2, 0], [0, 1, 2]]),
    ]
    for name, A, B in Mpairs:
        comm = mat_eq(mat_mul(A, B), mat_mul(B, A))
        emit(
            "PAIR %s commute=%s trA=%d trB=%d"
            % (name, str(comm).lower(), mat_tr(A), mat_tr(B)),
            out,
        )

    emit("SUBSECTION WORLD3_MAXPLUS_SYNC", out)
    # synchronization threshold: smallest L in 1..12 such that every max-plus word is tropically rank 1.
    # Also the count.
    all_pairs = [(n, A, B) for (n, A, B, _f) in pairs] + [(n, A, B) for (n, A, B) in Mpairs]
    for name, A, B in all_pairs:
        sync = None
        for L in range(1, 15):
            words = all_words(A, B, L, "maxplus")
            rank1 = 0
            for W in words:
                if trop_rank1(W):
                    rank1 += 1
            emit(
                "SYNC %s L=%d words=%d rank1=%d"
                % (name, L, len(words), rank1),
                out,
            )
            if rank1 == len(words) and sync is None:
                sync = L
        emit("SYNC_THRESHOLD %s L=%s" % (name, str(sync) if sync is not None else "none_to_14"), out)

    emit("SUBSECTION WORLD3_WORD_LATTICE", out)
    # SNF of the lattice generated by vec(word) for ordinary products, L=1..10 for SL2 (4 rows), L=1..8 for M3.
    for name, A, B, _f in pairs:
        for L in range(1, 15):
            words = all_words(A, B, L, "ord")
            fac = word_lattice_snf(words)
            _, torsion, zeros, prod = factors_compact(fac)
            tor_s = ",".join(str(t) for t in torsion) if torsion else "-"
            # trace set
            traces = sorted(set(mat_tr(W) for W in words))
            # forbidden? just record min, max, count, and gcd of all traces
            gtr = 0
            for t in traces:
                gtr = math.gcd(gtr, abs(t))
            emit(
                "LATTICE %s L=%d %s torsion=%s zeros=%d torsion_prod=%d tr_count=%d tr_gcd=%d tr_min=%d tr_max=%d"
                % (
                    name,
                    L,
                    fmt_factors(fac),
                    tor_s,
                    zeros,
                    prod,
                    len(traces),
                    gtr,
                    traces[0],
                    traces[-1],
                ),
                out,
            )
    for name, A, B in Mpairs:
        for L in range(1, 12):
            words = all_words(A, B, L, "ord")
            fac = word_lattice_snf(words)
            _, torsion, zeros, prod = factors_compact(fac)
            tor_s = ",".join(str(t) for t in torsion) if torsion else "-"
            traces = sorted(set(mat_tr(W) for W in words))
            gtr = 0
            for t in traces:
                gtr = math.gcd(gtr, abs(t))
            emit(
                "LATTICE %s L=%d %s torsion=%s torsion_prod=%d tr_count=%d tr_gcd=%d tr_min=%d tr_max=%d"
                % (
                    name,
                    L,
                    fmt_factors(fac),
                    tor_s,
                    prod,
                    len(traces),
                    gtr,
                    traces[0],
                    traces[-1],
                ),
                out,
            )

    emit("SUBSECTION WORLD3_TRACE_RESIDUE", out)
    # For each SL2 pair and moduli 2..12, the trace set of the FULL semigroup inside SL/M mod m,
    # and whether a residue is missing. Also the odd-length-only check is NOT claimed.
    for name, A, B, _f in pairs:
        for mod in range(2, 13):
            traces, size = residue_obstruction(A, B, mod, 14)
            missing = [r for r in range(mod) if r not in traces]
            miss_s = ",".join(str(r) for r in missing) if missing else "-"
            hit_s = ",".join(str(r) for r in sorted(traces))
            emit(
                "RESIDUE %s mod=%d semigroup=%d traces=%s missing=%s"
                % (name, mod, size, hit_s, miss_s),
                out,
            )

    emit("SUBSECTION WORLD3_FIBONACCI_FILTER", out)
    # Compare torsion products and trace gcds against Fibonacci/Lucas so a later claim can say
    # whether the sequence IS that recurrence. F_1=1,F_2=1,... and L_1=1,L_2=3,L_3=4,...
    fib = [1, 1]
    while len(fib) < 30:
        fib.append(fib[-1] + fib[-2])
    luc = [2, 1]
    while len(luc) < 30:
        luc.append(luc[-1] + luc[-2])
    emit("FIB " + ",".join(str(x) for x in fib), out)
    emit("LUC " + ",".join(str(x) for x in luc), out)
    # alternating word trace for EF: tr((EF)^k) and tr of the length-L alternating word
    A = [[1, 1], [0, 1]]
    B = [[1, 0], [1, 1]]
    alt = []
    M = [[1, 0], [0, 1]]
    for i in range(14):
        M = mat_mul(M, A if i % 2 == 0 else B)
        alt.append(mat_tr(M))
    emit("ALT_EF_TR " + ",".join(str(t) for t in alt), out)
    # Mark which alt traces sit on Fibonacci.
    on_fib = []
    for t in alt:
        on_fib.append("1" if abs(t) in fib else "0")
    emit("ALT_EF_ON_FIB " + ",".join(on_fib), out)


def world1_formula_probe(out):
    """After the raw tables, test a few exact integer formulae against the dihedral mixed operator.

    This section is filled by direct computation of small closed forms the tables suggest.
    It reruns D_n for n<=24 on the mixed pair (r, s) and the involution pair, and
    compares torsion products to explicit formulae. A formula is recorded only with
    the list of n where it matches and where it fails.
    """
    emit("SECTION WORLD1_FORMULA_CHECKS", out)
    # We do not assume a formula. We test candidates that are NOT merely |G|, n, gcd, or F_n.
    # Candidates are computed from the data inside this same process: read nothing external.
    # The checks call the same smith form, so they are certificates, not guesses printed as facts.
    rows = []
    for n in range(3, 21):
        G = make_dihedral(n)
        r = 1
        s = n
        rs = G.mult[r][s]
        fac_m, det_m = smith_normal_form(op_I_minus_sum(G, (r, s)))
        fac_i, det_i = smith_normal_form(op_I_minus_sum(G, (s, rs)))
        _, tor_m, zeros_m, prod_m = factors_compact(fac_m)
        _, tor_i, zeros_i, prod_i = factors_compact(fac_i)
        rows.append((n, tor_m, prod_m, det_m, zeros_m, tor_i, prod_i, det_i, zeros_i))
        emit(
            "FORMULA_RAW n=%d mixed_torsion=%s mixed_prod=%d mixed_det=%d mixed_zeros=%d inv_torsion=%s inv_prod=%d inv_det=%d inv_zeros=%d"
            % (
                n,
                ",".join(str(t) for t in tor_m) if tor_m else "-",
                prod_m,
                det_m,
                zeros_m,
                ",".join(str(t) for t in tor_i) if tor_i else "-",
                prod_i,
                det_i,
                zeros_i,
            ),
            out,
        )
    # Candidate tests. Each returns a list of (n, predicted, actual, match).
    # C1: mixed torsion product == |n^2 - 4| or similar. We test a menu and report mismatches.
    fib = [1, 1]
    while len(fib) < 40:
        fib.append(fib[-1] + fib[-2])
    fib_set = set(fib)

    def report_candidate(name, pairs):
        bad = [p for p in pairs if not p[3]]
        good = [p for p in pairs if p[3]]
        emit(
            "CANDIDATE %s match=%d fail=%d"
            % (name, len(good), len(bad)),
            out,
        )
        for n, pred, actual, ok in pairs:
            if not ok:
                emit(
                    "CANDIDATE_FAIL %s n=%d predicted=%s actual=%s" % (name, n, pred, actual),
                    out,
                )

    # Menu of simple expressions. These are filters, not claims.
    menu_results_note = []
    c_prod_nm4 = []
    c_prod_n2 = []
    c_prod_2n = []
    c_zeros_2 = []
    for n, tor_m, prod_m, det_m, zeros_m, tor_i, prod_i, det_i, zeros_i in rows:
        c_prod_nm4.append((n, abs(n * n - 4), prod_m, abs(n * n - 4) == prod_m))
        c_prod_n2.append((n, n * n, prod_m, n * n == prod_m))
        c_prod_2n.append((n, 2 * n, prod_m, 2 * n == prod_m))
        c_zeros_2.append((n, 0, zeros_m, zeros_m == 0))
    report_candidate("mixed_prod_eq_|n^2-4|", c_prod_nm4)
    report_candidate("mixed_prod_eq_n^2", c_prod_n2)
    report_candidate("mixed_prod_eq_2n", c_prod_2n)
    report_candidate("mixed_full_rank", c_zeros_2)
    # Is the torsion product a Fibonacci number?
    fib_hits = []
    for n, tor_m, prod_m, det_m, zeros_m, tor_i, prod_i, det_i, zeros_i in rows:
        fib_hits.append((n, prod_m, prod_m in fib_set))
    emit(
        "MIXED_PROD_IN_FIB "
        + " ".join("%d:%s" % (n, "Y" if flag else "N") for n, prod, flag in fib_hits),
        out,
    )
    inv_fib = []
    for n, tor_m, prod_m, det_m, zeros_m, tor_i, prod_i, det_i, zeros_i in rows:
        inv_fib.append((n, prod_i, prod_i in fib_set))
    emit(
        "INV_PROD_IN_FIB "
        + " ".join("%d:%s" % (n, "Y" if flag else "N") for n, prod, flag in inv_fib),
        out,
    )


def main():
    out = []
    emit("WAVE6C_NONABELIAN_SPECTRAL_LAB", out)
    emit("arithmetic=exact_int", out)
    ok, lines = check_snf_samples()
    for line in lines:
        emit(line, out)
    emit("SNF_SELFTEST_ALL %s" % ("PASS" if ok else "FAIL"), out)
    if not ok:
        text = "\n".join(out) + "\n"
        sys_stdout_write(text)
        raise SystemExit(1)
    world1_dihedral(out)
    world1_affine(out)
    world1_heisenberg(out)
    world1_sl2(out)
    world1_small(out)
    world1_formula_probe(out)
    world2(out)
    world3(out)
    emit("WAVE6C_LAB_END", out)
    sys_stdout_write("\n".join(out) + "\n")


def sys_stdout_write(text):
    import sys
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
