#!/usr/bin/env python3
"""Independent blinded audit of the 3D frustrated-magnet cluster certificates.

Zero shared code with the candidate package: this file never imports, execs or
runpy-loads any candidate module inside its own process.  It only *reads* the
candidate's JSON certificates (data) and, in the separate ``--attacks`` mode,
drives the candidate verifier in child processes (``python3 -I``) against a
temporary copy of the snapshot to test its rejection behaviour.

Arithmetic in the verification path uses ``int`` and ``fractions.Fraction``
only.  No float is created anywhere in this file (checked by --self-float-scan).

Usage
  python3 -I -B independent_audit_3d_magnets.py [SNAPSHOT_DIR]            # full independent verification
  python3 -I -B independent_audit_3d_magnets.py --attacks [SNAPSHOT_DIR]  # adversarial suite (temp copy)
  python3 -I -B independent_audit_3d_magnets.py --self-float-scan         # AST float scan of this file
"""
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_SNAP = Path(os.environ.get("HOME", "/")) / ".cache/aletheia-snaps/magnets_3d_blinded_r1"


class AuditFailure(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise AuditFailure(msg)


# ---------------------------------------------------------------------------
# 0. Strict data loading (own parser rules)
# ---------------------------------------------------------------------------
RAT_RE = re.compile(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?")


def no_float(_):
    raise AuditFailure("float/constant literal in JSON")


def no_dup(pairs):
    keys = [k for k, _ in pairs]
    need(len(keys) == len(set(keys)), "duplicate JSON key")
    return dict(pairs)


def rat(s):
    need(isinstance(s, str) and RAT_RE.fullmatch(s) is not None, "bad rational %r" % (s,))
    num, _, den = s.partition("/")
    q = Q(int(num), int(den) if den else 1)
    need(str(q) == s, "non-canonical rational %r" % (s,))
    return q


def load_json(path):
    raw = path.read_bytes()
    obj = json.loads(raw.decode("ascii"), parse_float=no_float, parse_constant=no_float,
                     object_pairs_hook=no_dup)
    return obj, raw


# ---------------------------------------------------------------------------
# 1. Crystallography from first principles
# ---------------------------------------------------------------------------
# Coordinates: integer Cartesian.  Pyrochlore/hyperkagome conventional cube side 4
# (NN distance^2 = 2), FCC cube side 2 (NN^2 = 2), simple cubic side 1 (NN^2 = 1).
# The pyrochlore is generated as the set of midpoints of diamond-lattice bonds
# (diamond cube side 8), mapped by x = ((1,1,1) - m)/2.  The breathing A/B label
# of an NN bond is the diamond sublattice of the tetrahedron centre containing it.

def vadd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def vsub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def vmod(a, m):
    return (a[0] % m, a[1] % m, a[2] % m)


def n2(a):
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2]


def in_f8(d):
    return all(c % 4 == 0 for c in d) and (d[0] + d[1] + d[2]) % 8 == 0


def in_diamond(d):
    return in_f8(d) or in_f8(vsub(d, (2, 2, 2)))


HALF_BONDS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))


def diamond_ends(x):
    """Diamond endpoints of the bond whose midpoint corresponds to pyrochlore site x."""
    m = (1 - 2 * x[0], 1 - 2 * x[1], 1 - 2 * x[2])
    for w in HALF_BONDS:
        a, b = vadd(m, w), vsub(m, w)
        if in_diamond(a) and in_diamond(b):
            return (a, b)
    return None


def is_pyro(x):
    return diamond_ends(x) is not None


def is_fcc(x):
    return (x[0] + x[1] + x[2]) % 2 == 0


def is_sc(x):
    return True


def pyro_tet_centre(x, y):
    ex, ey = diamond_ends(x), diamond_ends(y)
    common = set(ex) & set(ey)
    need(len(common) == 1, "NN bond without unique tetrahedron")
    return common.pop()


# Hyperkagome: 12 sites per cube of side 4.  Coordinates are the published
# Parymuda-Krokhmalskii-Derzhko Eq. (1) set times four (DATA ONLY); they are
# proven below to be congruent to a first-principles 3/4 depletion of the
# pyrochlore with chiral cubic point group O (P4_132/P4_332), i.e. a hyperkagome.
HK_DATA = ((-2, 0, 2), (-1, 3, 2), (-2, 3, 1), (-1, 1, 0), (-2, 1, 3), (-1, 2, 3),
           (-3, 2, 1), (0, 2, 2), (0, 1, 1), (-3, 3, 0), (0, 0, 0), (-3, 0, 3))
HK_SET = frozenset(vmod(p, 4) for p in HK_DATA)


def is_hyper(x):
    return vmod(x, 4) in HK_SET


LATTICE = {
    "pyro": dict(member=is_pyro, side=4),
    "hyper": dict(member=is_hyper, side=4),
    "sc": dict(member=is_sc, side=1),
    "fcc": dict(member=is_fcc, side=2),
}
# Hamiltonian shells (squared distance -> label); found & validated below as the
# first / second shells of each lattice.
ACTIVE_SHELLS = {"pyro": {2: "NN", 6: "J2"}, "hyper": {2: "J1"}, "sc": {1: "J1", 2: "J2"},
                 "fcc": {2: "J1"}}


def cell_sites(lat):
    m = LATTICE[lat]["side"]
    mem = LATTICE[lat]["member"]
    return sorted(p for p in itertools.product(range(m), repeat=3) if mem(p))


def shells_of(lat, radius2=12):
    """Return list of (d2, coordination) for each basis site."""
    mem = LATTICE[lat]["member"]
    r = 4
    out = []
    for s in cell_sites(lat):
        cnt = {}
        for d in itertools.product(range(-r, r + 1), repeat=3):
            dd = n2(d)
            if 0 < dd <= radius2 and mem(vadd(s, d)):
                cnt[dd] = cnt.get(dd, 0) + 1
        out.append(tuple(sorted(cnt.items())))
    return out


def bond_kind(lat, x, y, breathing):
    """Coupling label of the pair (x,y) or None."""
    d2 = n2(vsub(x, y))
    lab = ACTIVE_SHELLS[lat].get(d2)
    if lab is None:
        return None
    if lat == "pyro" and lab == "NN":
        if not breathing:
            return "A"  # uniform: A and B carry equal coupling; label A for both
        c = pyro_tet_centre(x, y)
        return "A" if in_f8(c) else "B"
    return lab


def coupling_of(lat, js, x, y, breathing):
    k = bond_kind(lat, x, y, breathing)
    if k is None:
        return Q(0)
    return js[k]


SIGNED_PERMS = tuple(
    (p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3))


def apply_R(R, x):
    p, s = R
    return (s[0] * x[p[0]], s[1] * x[p[1]], s[2] * x[p[2]])


def det_R(R):
    p, s = R
    sign = 1
    lst = list(p)
    for i in range(3):
        for j in range(i + 1, 3):
            if lst[i] > lst[j]:
                sign = -sign
    return sign * s[0] * s[1] * s[2]


def space_group(lat, breathing=False, site_set=None):
    """All x -> R x + t (R signed permutation, t in Z_m^3) mapping the lattice to itself
    (and, if breathing, A bonds to A bonds).  Brute force over ALL translations."""
    m = LATTICE[lat]["side"]
    sites = cell_sites(lat) if site_set is None else sorted(site_set)
    sset = set(sites)
    nn = []
    if breathing:
        mem = LATTICE[lat]["member"]
        for s in sites:
            for d in itertools.product(range(-1, 2), repeat=3):
                if n2(d) == 2 and mem(vadd(s, d)):
                    nn.append((s, vadd(s, d)))
    ops = []
    for R in SIGNED_PERMS:
        rot = [apply_R(R, s) for s in sites]
        for t in itertools.product(range(m), repeat=3):
            if all(vmod(vadd(r, t), m) in sset for r in rot):
                if breathing:
                    ok = True
                    for a, b in nn:
                        a2, b2 = vadd(apply_R(R, a), t), vadd(apply_R(R, b), t)
                        if bond_kind("pyro", a, b, True) != bond_kind("pyro", a2, b2, True):
                            ok = False
                            break
                    if not ok:
                        continue
                ops.append((R, t))
    return ops


def tetrahedra_mod4():
    """The 8 tetrahedra per conventional pyrochlore cube (as frozensets of residues)."""
    sites = cell_sites("pyro")
    tets = set()
    centres = set()
    for s in sites:
        for c in diamond_ends(s):
            centres.add(vmod(c, 8))
    for c in centres:
        verts = set()
        for w in HALF_BONDS:
            for sgn in (1, -1):
                m = vadd(c, (sgn * w[0], sgn * w[1], sgn * w[2]))
                # midpoint m -> site x
                if (1 - m[0]) % 2 == 0 and (1 - m[1]) % 2 == 0 and (1 - m[2]) % 2 == 0:
                    x = ((1 - m[0]) // 2, (1 - m[1]) // 2, (1 - m[2]) // 2)
                    if is_pyro(x) and c in [vmod(e, 8) for e in diamond_ends(x)]:
                        verts.add(vmod(x, 4))
        need(len(verts) == 4, "tetrahedron size")
        tets.add(frozenset(verts))
    return sorted(tets, key=sorted)


def hyperkagome_first_principles():
    """Enumerate 3/4 depletions of the pyrochlore cube (one site removed per tetrahedron),
    classify by symmetry, and show HK_DATA is congruent to a chiral-cubic one."""
    sites = cell_sites("pyro")
    tets = tetrahedra_mod4()
    need(len(sites) == 16 and len(tets) == 8, "pyrochlore cell content")
    sols = []
    for rem in itertools.combinations(sites, 4):
        rs = set(rem)
        if all(len(rs & t) == 1 for t in tets):
            sols.append(frozenset(set(sites) - rs))
    classes = []
    for keep in sols:
        ops = space_group("pyro", site_set=keep)  # symmetry of the depleted set
        dets = sorted(set(det_R(R) for R, _ in ops))
        classes.append((keep, len(ops), dets))
    chiral_cubic = [c for c in classes if c[1] == 24 and c[2] == [1]]
    # congruence of HK_DATA (mod 4) with some chiral-cubic depletion
    match = None
    for keep, _, _ in chiral_cubic:
        for R in SIGNED_PERMS:
            img = [apply_R(R, p) for p in HK_SET]
            for t in itertools.product(range(4), repeat=3):
                if {vmod(vadd(x, t), 4) for x in img} == set(keep):
                    match = (R, t)
                    break
            if match:
                break
        if match:
            break
    hk_ops = space_group("hyper")
    return dict(depletions=len(sols), symmetry_orders=sorted(set(c[1] for c in classes)),
                chiral_cubic=len(chiral_cubic), hk_congruent=match is not None,
                hk_group_order=len(hk_ops), hk_dets=sorted(set(det_R(R) for R, _ in hk_ops)))


def hyper_loops():
    """Shortest cycles through a site in the hyperkagome NN graph that are not triangles."""
    mem = is_hyper
    start = (0, 0, 0)

    def nbrs(x):
        return [vadd(x, d) for d in itertools.product(range(-1, 2), repeat=3)
                if n2(d) == 2 and mem(vadd(x, d))]
    # BFS for girth beyond triangles: count chordless cycles of length L through start
    best = None
    for L in range(4, 13):
        found = 0
        stack = [(start, (start,))]
        while stack:
            x, path = stack.pop()
            if len(path) == L:
                if start in nbrs(x) and path[1] < path[-1]:
                    # chordless?
                    ok = True
                    for i in range(L):
                        for j in range(i + 2, L):
                            if (i, j) == (0, L - 1):
                                continue
                            if n2(vsub(path[i], path[j])) == 2:
                                ok = False
                    if ok:
                        found += 1
                continue
            for y in nbrs(x):
                if y not in path:
                    stack.append((y, path + (y,)))
        if found:
            best = (L, found)
            break
    return best


# ---------------------------------------------------------------------------
# 2. Covering identity (three independent formulations)
# ---------------------------------------------------------------------------
def cover_translation_classes(lat, js, breathing, pts, terms, ops):
    """Method A: sum over G (mod cube translations) of (b/|G|) K_g, tallied per
    translation class of unordered pairs (site residue, full displacement)."""
    m = LATTICE[lat]["side"]
    b = len(cell_sites(lat))
    w = Q(b, len(ops))

    def key(x, y):
        k1 = (vmod(x, m), vsub(y, x))
        k2 = (vmod(y, m), vsub(x, y))
        return min(k1, k2)
    tally = {}
    for R, t in ops:
        img = [vadd(apply_R(R, p), t) for p in pts]
        need(len(set(img)) == len(img), "non-injective image")
        for (i, j), q in terms.items():
            k = key(img[i], img[j])
            tally[k] = tally.get(k, Q(0)) + q * w
    target = {}
    mem = LATTICE[lat]["member"]
    for s in cell_sites(lat):
        for d in itertools.product(range(-3, 4), repeat=3):
            y = vadd(s, d)
            if d != (0, 0, 0) and mem(y):
                c = coupling_of(lat, js, s, y, breathing)
                if c:
                    target[key(s, y)] = c
    bad = [k for k in set(tally) | set(target) if tally.get(k, Q(0)) != target.get(k, Q(0))]
    return dict(ok=not bad, weight=w, classes=len(tally), mismatches=len(bad))


def cover_orbit_sums(lat, js, breathing, pts, terms, ops):
    """Method B: per space-group orbit O of unordered pairs, coefficient on each bond
    of O equals b * sum_{(i,j) in O} q_ij / |O per cell|."""
    m = LATTICE[lat]["side"]
    b = len(cell_sites(lat))

    def tkey(x, y):
        return min((vmod(x, m), vsub(y, x)), (vmod(y, m), vsub(x, y)))

    def orbit(x, y):
        return frozenset(tkey(vadd(apply_R(R, x), t), vadd(apply_R(R, y), t)) for R, t in ops)
    sums = {}
    for (i, j), q in terms.items():
        o = orbit(pts[i], pts[j])
        sums[o] = sums.get(o, Q(0)) + q
    ok = True
    for o, s in sums.items():
        coeff = b * s / len(o)
        (x, d) = next(iter(o))
        want = coupling_of(lat, js, x, vadd(x, d), breathing)
        # coupling must be constant on the orbit
        for (x2, d2) in o:
            need(coupling_of(lat, js, x2, vadd(x2, d2), breathing) == want, "orbit not uniform")
        if coeff != want:
            ok = False
    # every Hamiltonian orbit must be hit (else its coefficient would be 0 != J)
    mem = LATTICE[lat]["member"]
    hit = set().union(*sums.keys()) if sums else set()
    for s in cell_sites(lat):
        for d in itertools.product(range(-2, 3), repeat=3):
            y = vadd(s, d)
            if d != (0, 0, 0) and mem(y) and coupling_of(lat, js, s, y, breathing):
                if tkey(s, y) not in hit:
                    ok = False
    return dict(ok=ok, orbits=len(sums))


def cover_finite_torus(lat, js, breathing, pts, terms, ops, k):
    """Method C: explicit operator identity on an L^3 torus (L = side*k) built by an
    independent minimum-image neighbour scan; no aliasing allowed."""
    m = LATTICE[lat]["side"]
    L = m * k
    mem = LATTICE[lat]["member"]
    sites = [p for p in itertools.product(range(L), repeat=3) if mem(p)]
    w = Q(len(cell_sites(lat)), len(ops))
    tally = {}
    n_images = 0
    for R, t in ops:
        base = [vadd(apply_R(R, p), t) for p in pts]
        for T in itertools.product(range(0, L, m), repeat=3):
            img = [vmod(vadd(x, T), L) for x in base]
            need(len(set(img)) == len(img), "image not injective on torus")
            n_images += 1
            for (i, j), q in terms.items():
                d = vsub(base[j], base[i])
                need(all(2 * abs(c) < L for c in d), "torus too small (alias)")
                e = (img[i], img[j]) if img[i] < img[j] else (img[j], img[i])
                tally[e] = tally.get(e, Q(0)) + q * w
    ham = {}
    for a in sites:
        for d in itertools.product(range(-2, 3), repeat=3):
            if d == (0, 0, 0):
                continue
            bb = vmod(vadd(a, d), L)
            if not mem(bb) or not (a < bb):
                continue
            c = coupling_of(lat, js, a, vadd(a, d), breathing)
            if c:
                need((a, bb) not in ham, "Hamiltonian alias")
                ham[(a, bb)] = c
    bad = [e for e in set(tally) | set(ham) if tally.get(e, Q(0)) != ham.get(e, Q(0))]
    return dict(ok=not bad, L=L, spins=len(sites), images=n_images,
                weight_times_images=n_images * w, mismatches=len(bad),
                bonds=len(ham))


def count_torus_bonds(lat, js_labels, breathing, k):
    """Bond counts by label on a k^3-cell torus (for the 'bonds' metadata cross-check)."""
    m = LATTICE[lat]["side"]
    L = m * k
    mem = LATTICE[lat]["member"]
    cnt = {}
    for a in itertools.product(range(L), repeat=3):
        if not mem(a):
            continue
        for d in itertools.product(range(-2, 3), repeat=3):
            if d == (0, 0, 0):
                continue
            bb = vmod(vadd(a, d), L)
            if mem(bb) and a < bb:
                lab = bond_kind(lat, a, vadd(a, d), breathing)
                if lab is not None:
                    cnt[lab] = cnt.get(lab, 0) + 1
    return cnt


# ---------------------------------------------------------------------------
# 3. Spin operators, SU(2), exact PSD
# ---------------------------------------------------------------------------
def scale_den(terms, lower):
    d = lower.denominator
    for q in terms.values():
        d = d * (4 * q.denominator) // math.gcd(d, 4 * q.denominator)
    return d


def k_apply(x, iterms, ishift):
    """Integer action of den*(K - L) on basis config x; returns dict."""
    out = {}
    diag = ishift
    for i, j, q4 in iterms:  # q4 = den*q/4 (integer)
        if ((x >> i) ^ (x >> j)) & 1:
            diag -= q4
            y = x ^ ((1 << i) | (1 << j))
            out[y] = out.get(y, 0) + 2 * q4
        else:
            diag += q4
    if diag:
        out[x] = out.get(x, 0) + diag
    return out


def integer_terms(terms, lower):
    den = scale_den(terms, lower)
    it_ = []
    for (i, j), q in terms.items():
        v = q * den / 4
        need(v.denominator == 1, "scaling")
        it_.append((i, j, v.numerator))
    sh = -lower * den
    need(sh.denominator == 1, "scaling")
    return den, it_, sh.numerator


def su2_commutator_zero(n, iterms):
    """Check [K, S^-_total] = 0 exactly on all 2^n states (bit=1 means up)."""
    def smin(vec):
        out = {}
        for x, c in vec.items():
            for i in range(n):
                if x >> i & 1:
                    y = x ^ (1 << i)
                    out[y] = out.get(y, 0) + c
        return out

    def kvec(vec):
        out = {}
        for x, c in vec.items():
            for y, v in k_apply(x, iterms, 0).items():
                out[y] = out.get(y, 0) + c * v
        return out
    for x in range(1 << n):
        a = kvec(smin({x: 1}))
        b = smin(kvec({x: 1}))
        a = {k: v for k, v in a.items() if v}
        b = {k: v for k, v in b.items() if v}
        if a != b:
            return False
    return True


def bareiss_psd(A):
    """Own full-matrix fraction-free elimination.  Returns (psd, nullity, positive pivots)
    or raises AuditFailure('inexact') if a division is not exact (then caller falls back).
    Zero pivot: the entire remaining row AND column must vanish."""
    n = len(A)
    M = [row[:] for row in A]
    for i in range(n):
        for j in range(i):
            need(M[i][j] == M[j][i], "matrix not symmetric")
    prev = 1
    null = 0
    pos = 0
    for k in range(n):
        p = M[k][k]
        if p < 0:
            return (False, null, pos)
        if p == 0:
            if any(M[k][j] for j in range(k + 1, n)) or any(M[i][k] for i in range(k + 1, n)):
                return (False, null, pos)
            null += 1
            continue
        rk = M[k]
        for i in range(k + 1, n):
            ri = M[i]
            mik = ri[k]
            for j in range(k + 1, n):
                num = p * ri[j] - mik * rk[j]
                qq, r = divmod(num, prev)
                if r:
                    raise AuditFailure("inexact")
                ri[j] = qq
            ri[k] = 0
        prev = p
        pos += 1
    return (True, null, pos)


def fraction_ldl_psd(A):
    """Second, different algorithm: exact rational LDL^T with Fractions."""
    n = len(A)
    M = [[Q(v) for v in row] for row in A]
    null = 0
    pos = 0
    for k in range(n):
        d = M[k][k]
        if d < 0:
            return (False, null, pos)
        if d == 0:
            if any(M[i][k] for i in range(k + 1, n)) or any(M[k][j] for j in range(k + 1, n)):
                return (False, null, pos)
            null += 1
            continue
        for i in range(k + 1, n):
            l = M[i][k] / d
            if l:
                ri, rk = M[i], M[k]
                for j in range(k + 1, n):
                    if rk[j]:
                        ri[j] -= l * rk[j]
            M[i][k] = Q(0)
        pos += 1
    return (True, null, pos)


def psd(A, second=False):
    try:
        res = bareiss_psd(A)
    except AuditFailure as e:
        if str(e) != "inexact":
            raise
        res = fraction_ldl_psd(A)
    if second:
        res2 = fraction_ldl_psd(A)
        need(res == res2, "Bareiss and Fraction-LDL disagree")
    return res


def config_perm(n, p, configs):
    out = {}
    for x in configs:
        y = 0
        for i in range(n):
            if x >> i & 1:
                y |= 1 << p[i]
        out[x] = y
    return out


def popcount(x):
    return bin(x).count("1")


def dot(u, v):
    if len(u) > len(v):
        u, v = v, u
    return sum(c * v.get(x, 0) for x, c in u.items())


def primitive_vec(v):
    v = {x: c for x, c in v.items() if c}
    if not v:
        return None
    g = 0
    for c in v.values():
        g = math.gcd(g, c)
    first = v[min(v)]
    s = 1 if first > 0 else -1
    return {x: s * c // g for x, c in v.items()}


def symmetry_blocks(n, k_up, terms, gens, extra):
    """Own character decomposition of the sector with k_up up-spins.  Returns list of
    (label, columns) with columns as integer dicts.  Label encoding follows the
    certificate's documented convention (bit g of the character <-> generator g,
    spin flip last when present; split labels 3c, 3c+1 (+1), 3c+2 (-1))."""
    configs = [x for x in range(1 << n) if popcount(x) == k_up]
    flip = (2 * k_up == n)
    for p in list(gens) + list(extra):
        need(sorted(p) == list(range(n)), "not a permutation")
        need(all(p[p[i]] == i for i in range(n)), "not an involution")
        img = {}
        for (i, j), q in terms.items():
            a, b = p[i], p[j]
            img[(min(a, b), max(a, b))] = q
        need(img == terms, "generator is not a symmetry of K")
    for p in gens:
        for r in gens:
            need(all(p[r[i]] == r[p[i]] for i in range(n)), "generators do not commute")
    moves = [config_perm(n, p, configs) for p in gens]
    if flip:
        full = (1 << n) - 1
        moves.append({x: x ^ full for x in configs})
    r = len(moves)
    seen = set()
    blocks = {}
    for root in configs:
        if root in seen:
            continue
        imgs = []
        for g in range(1 << r):
            x = root
            for b in range(r):
                if g >> b & 1:
                    x = moves[b][x]
            imgs.append(x)
        orb = set(imgs)
        seen |= orb
        ncols = 0
        for c in range(1 << r):
            v = {}
            for g, x in enumerate(imgs):
                v[x] = v.get(x, 0) + (-1 if popcount(c & g) % 2 else 1)
            pv = primitive_vec(v)
            if pv is None:
                continue
            blocks.setdefault(c, []).append(pv)
            ncols += 1
        need(ncols == len(orb), "orbit characters do not span orbit")
    need(len(seen) == len(configs), "sector not covered")
    out = sorted(blocks.items())
    for p in extra:
        pm = config_perm(n, p, configs)
        new = []
        for c, cols in out:
            norms = [dot(v, v) for v in cols]
            invariant = True
            for v in cols:
                pv = {pm[x]: a for x, a in v.items()}
                res = dict(pv)
                for u, nu in zip(cols, norms):
                    co = Q(dot(u, pv), nu)
                    if co:
                        for x, a in u.items():
                            res[x] = res.get(x, 0) - co * a
                if any(res.values()):
                    invariant = False
                    break
            if not invariant:
                new.append((3 * c, cols))
                continue
            parts = {1: [], -1: []}
            for s in (1, -1):
                seenv = set()
                for v in cols:
                    pv = {pm[x]: a for x, a in v.items()}
                    w = dict(v)
                    for x, a in pv.items():
                        w[x] = w.get(x, 0) + s * a
                    prim = primitive_vec(w)
                    if prim is None:
                        continue
                    key = tuple(sorted(prim.items()))
                    if key in seenv:
                        continue
                    seenv.add(key)
                    parts[s].append(prim)
                # orthogonality inside the part; Gram-Schmidt fallback if needed
                vecs = parts[s]
                if any(dot(vecs[i], vecs[j]) for i in range(len(vecs)) for j in range(i)):
                    parts[s] = gram_schmidt(vecs)
            need(len(parts[1]) + len(parts[-1]) == len(cols), "split changes dimension")
            if parts[1]:
                new.append((3 * c + 1, parts[1]))
            if parts[-1]:
                new.append((3 * c + 2, parts[-1]))
        out = new
    return configs, out


def gram_schmidt(vecs):
    basis = []
    for v in vecs:
        w = {x: Q(a) for x, a in v.items()}
        for u in basis:
            co = Q(dot(u, w), dot(u, u))
            if co:
                for x, a in u.items():
                    w[x] = w.get(x, Q(0)) - co * a
        w = {x: a for x, a in w.items() if a}
        if w:
            den = 1
            for a in w.values():
                den = den * a.denominator // math.gcd(den, a.denominator)
            basis.append(primitive_vec({x: int(a * den) for x, a in w.items()}))
    return basis


def verify_blocks(n, k_up, terms, lower, gens, extra, second=False):
    """Full independent symmetry-block proof that K - lower >= 0 on a sector."""
    den, iterms, ishift = integer_terms(terms, lower)
    configs, blocks = symmetry_blocks(n, k_up, terms, gens, extra)
    # global orthogonality, nonzero norms, completeness
    owner = {}
    allcols = []
    for bi, (_, cols) in enumerate(blocks):
        for v in cols:
            allcols.append(v)
    by_conf = {}
    for ci, v in enumerate(allcols):
        need(v, "zero column")
        for x, a in v.items():
            need(popcount(x) == k_up, "column outside sector")
            by_conf.setdefault(x, []).append((ci, a))
    gram = {}
    for x, lst in by_conf.items():
        for ia in range(len(lst)):
            for ib in range(ia + 1):
                (i, a), (j, b) = lst[ia], lst[ib]
                key = (min(i, j), max(i, j))
                gram[key] = gram.get(key, 0) + a * b
    for (i, j), g in gram.items():
        if i == j:
            need(g > 0, "PtP diagonal not positive")
        else:
            need(g == 0, "columns not orthogonal")
    need(len(allcols) == len(configs) == math.comb(n, k_up), "dimension mismatch")
    results = []
    tot_null = 0
    tot_piv = 0
    for label, cols in blocks:
        norms = [dot(v, v) for v in cols]
        idx = {}
        disjoint = True
        for j, v in enumerate(cols):
            for x, a in v.items():
                if x in idx:
                    disjoint = False
                idx[x] = (j, a)
        Mrows = []
        for i, v in enumerate(cols):
            kv = {}
            for x, a in v.items():
                for y, val in k_apply(x, iterms, ishift).items():
                    kv[y] = kv.get(y, 0) + a * val
            kv = {y: val for y, val in kv.items() if val}
            row = [dot(u, kv) for u in cols]
            # residual: kv - sum_j row[j]/norm_j * u_j must be exactly zero
            res = {y: Q(val) for y, val in kv.items()}
            for u, nu, rj in zip(cols, norms, row):
                if rj:
                    co = Q(rj, nu)
                    for x, a in u.items():
                        res[x] = res.get(x, Q(0)) - co * a
            need(not any(res.values()), "block leakage / non-invariant block")
            Mrows.append(row)
        ok, null, pos = psd(Mrows, second=second)
        need(ok, "block %d not PSD" % label)
        tot_null += null
        tot_piv += len(cols)
        results.append((label, len(cols), null))
    return dict(den=den, blocks=results, pivots=tot_piv, nullity=tot_null)


def dense_sector_psd(n, k_up, terms, lower):
    den, iterms, ishift = integer_terms(terms, lower)
    configs = [x for x in range(1 << n) if popcount(x) == k_up]
    pos = {x: i for i, x in enumerate(configs)}
    A = [[0] * len(configs) for _ in configs]
    for x in configs:
        for y, v in k_apply(x, iterms, ishift).items():
            A[pos[x]][pos[y]] += v
    return psd(A)


# ---------------------------------------------------------------------------
# 4. Variational upper endpoints
# ---------------------------------------------------------------------------
def pyro_kind_torus(x, y, P):
    """Kind for a pair on the (8,8,12) torus using minimum image."""
    d = tuple(((y[i] - x[i] + P[i] // 2) % P[i]) - P[i] // 2 for i in range(3))
    return bond_kind("pyro", x, vadd(x, d), True), d


def find_hexagon_tiling(P=(8, 8, 12)):
    """Independent exact cover of the periodic pyrochlore box by disjoint hexagons."""
    sites = [p for p in itertools.product(range(P[0]), range(P[1]), range(P[2])) if is_pyro(p)]
    sset = set(sites)
    need(len(sites) == 192, "box site count")

    def nb(x):
        out = []
        for d in itertools.product(range(-1, 2), repeat=3):
            if n2(d) == 2:
                y = tuple((x[i] + d[i]) % P[i] for i in range(3))
                if y in sset:
                    out.append(y)
        return out
    nbr = {x: nb(x) for x in sites}
    hexes = set()
    for s in sites:
        stack = [(s, (s,))]
        while stack:
            x, path = stack.pop()
            if len(path) == 6:
                if s in nbr[x]:
                    # chordless and planar regular hexagon
                    unwrapped = [path[0]]
                    for a in path[1:]:
                        prev = unwrapped[-1]
                        d = tuple(((a[i] - prev[i] + P[i] // 2) % P[i]) - P[i] // 2 for i in range(3))
                        unwrapped.append(vadd(prev, d))
                    ok = all(n2(vsub(unwrapped[i], unwrapped[(i + 2) % 6])) == 6 and
                             n2(vsub(unwrapped[i], unwrapped[(i + 3) % 6])) == 8 for i in range(6))
                    if ok:
                        hexes.add(frozenset(path))
                continue
            for y in nbr[x]:
                if y not in path:
                    stack.append((y, path + (y,)))
    hexes = list(hexes)
    by_site = {x: [h for h in hexes if x in h] for x in sites}
    chosen = []
    covered = set()
    sys.setrecursionlimit(10000)

    def solve():
        if len(covered) == len(sites):
            return True
        x = min((s for s in sites if s not in covered),
                key=lambda s: sum(1 for h in by_site[s] if not (h & covered)))
        for h in by_site[x]:
            if h & covered:
                continue
            chosen.append(h)
            covered.update(h)
            if solve():
                return True
            chosen.pop()
            covered.difference_update(h)
        return False
    need(solve(), "no hexagon tiling found")
    return hexes, chosen, P


def order_ring(h, P):
    """Cyclic order of a hexagon with bond (0,1) of breathing type A."""
    h = list(h)
    start = min(h)
    ring = [start]
    while len(ring) < 6:
        x = ring[-1]
        for y in h:
            if y not in ring:
                k, d = pyro_kind_torus(x, y, P)
                if n2(d) == 2 and (len(ring) < 2 or True):
                    if len(ring) >= 1:
                        ring.append(y)
                        break
    # verify cycle
    for i in range(6):
        k, d = pyro_kind_torus(ring[i], ring[(i + 1) % 6], P)
        need(n2(d) == 2, "ring order")
    if pyro_kind_torus(ring[0], ring[1], P)[0] != "A":
        ring = ring[1:] + ring[:1]
    for i in range(6):
        k = pyro_kind_torus(ring[i], ring[(i + 1) % 6], P)[0]
        need(k == ("A" if i % 2 == 0 else "B"), "hexagon bonds do not alternate A/B")
    return ring


def expectation_SS(wave, i, j):
    """<psi| S_i.S_j |psi> * norm (exact), wave: config->int amplitude."""
    tot = Q(0)
    for x, c in wave.items():
        if ((x >> i) ^ (x >> j)) & 1:
            tot += Q(-c * c, 4) + Q(c * wave.get(x ^ (1 << i) ^ (1 << j), 0), 2)
        else:
            tot += Q(c * c, 4)
    return tot


def hexagon_upper(js, amps):
    confs = [x for x in range(64) if popcount(x) == 3]
    need(len(amps) == 20, "20 amplitudes")
    wave = dict(zip(confs, amps))
    norm = sum(c * c for c in amps)
    need(norm > 0, "zero state")
    # one-point functions: <S^z_i> = 0, <S^+-> = 0 by fixed Sz
    for i in range(6):
        sz = sum(Q(c * c, 2) * (1 if x >> i & 1 else -1) for x, c in wave.items())
        need(sz == 0, "nonzero <Sz_i> on ring")
    e = Q(0)
    for i in range(6):
        for j in range(i + 1, 6):
            dd = (j - i) % 6
            dd = min(dd, 6 - dd)
            if dd == 1:
                lab = "A" if (min(i, j) % 2 == 0 and (j - i) == 1) else "B"
                if (i, j) == (0, 5):
                    lab = "B"
                J = js["A"] if lab == "A" else js["B"]
            elif dd == 2:
                J = js["J2"]
            else:
                J = Q(0)
            if J:
                e += J * expectation_SS(wave, i, j)
    return e / norm  # ring energy; per-site energy = ring energy / 6


def dimer_upper(lat, js, pattern, t):
    """Product of dimers |up,down> - t|down,up>, oriented by a sign pattern.
    Independent infinite-lattice bond enumeration on a periodic window."""
    t = Q(t)
    norm = 1 + t * t
    internal = Q(-1, 4) - t / norm
    mz = (1 - t * t) / (2 * norm)
    if lat == "sc":
        partner = lambda x: (x[0] + 1 if x[0] % 2 == 0 else x[0] - 1, x[1], x[2])
        cell = list(itertools.product(range(2), repeat=3))
        shells = {1: js["J1"], 2: js["J2"]}
    else:
        partner = lambda x: (x[0] + (1 if x[0] % 2 == 0 else -1), x[1] + (1 if x[1] % 2 == 0 else -1), x[2])
        cell = [p for p in itertools.product(range(2), repeat=3) if is_fcc(p)]
        shells = {2: js["J1"]}
    sign = {"neel": lambda x: (-1) ** ((x[0] + x[1] + x[2]) % 2),
            "stripe": lambda x: (-1) ** ((x[0] + x[1]) % 2),
            "typeI": lambda x: (-1) ** (x[0] % 2)}[pattern]
    mem = LATTICE[lat]["member"]
    tot = Q(0)
    for a in cell:
        pa = partner(a)
        need(mem(pa) and partner(pa) == a and n2(vsub(pa, a)) == min(shells), "dimer geometry")
        need(sign(a) == -sign(pa), "dimer orientation")
        for d in itertools.product(range(-2, 3), repeat=3):
            J = shells.get(n2(d))
            if not J:
                continue
            b = vadd(a, d)
            if not mem(b):
                continue
            if b == pa:
                tot += J * internal / 2
            else:
                tot += J * sign(a) * sign(b) * mz * mz / 2
    return tot / len(cell)


def hyper_singlet_matching():
    """Find a periodic (period = cube) perfect NN matching of the hyperkagome."""
    sites = sorted(HK_SET)
    edges = []
    for s in sites:
        for d in itertools.product(range(-1, 2), repeat=3):
            if n2(d) == 2 and is_hyper(vadd(s, d)):
                edges.append((s, vmod(vadd(s, d), 4), d))
    match = {}

    def solve():
        free = [s for s in sites if s not in match]
        if not free:
            return True
        s = free[0]
        for a, b, d in edges:
            if a == s and b not in match and b != a:
                match[a] = (b, d)
                match[b] = (a, (-d[0], -d[1], -d[2]))
                if solve():
                    return True
                del match[a]
                del match[b]
        return False
    need(solve(), "no matching")
    # lift check: partner(partner(x)) == x in the infinite lattice
    for s, (b, d) in match.items():
        b2, d2 = match[b]
        need(b2 == s and vadd(d, d2) == (0, 0, 0), "matching not an involution")
    return match


# ---------------------------------------------------------------------------
# 5. Problem definitions (independent of the candidate's tables)
# ---------------------------------------------------------------------------
# id -> (lattice, couplings, expected motif sizes) ; couplings from the report ledger
def model_for(cid):
    one = Q(1)
    if cid[0] == "P":
        return "pyro", {"A": one, "B": one, "J2": Q(0)}, False
    if cid[0] == "B":
        return "pyro", {"A": one, "B": Q(int(cid[1:]), 10), "J2": Q(0)}, True
    if cid.startswith("Jm"):
        return "pyro", {"A": one, "B": one, "J2": -Q(int(cid[2:]), 100)}, False
    if cid[0] == "J":
        return "pyro", {"A": one, "B": one, "J2": Q(int(cid[1:]), 100)}, False
    if cid[0] == "H":
        return "hyper", {"J1": one}, False
    if cid[0] == "S":
        j = {"S00": Q(0), "S04": Q(1, 4), "S08": Q(1, 4)}.get(cid, Q(int(cid[1:]), 100))
        return "sc", {"J1": one, "J2": j}, False
    if cid[0] == "F":
        return "fcc", {"J1": one}, False
    raise AuditFailure("unknown id")


def couplings_as_cert(lat, js):
    return {k: str(v) for k, v in js.items()}


# ---------------------------------------------------------------------------
# 6. Main independent verification
# ---------------------------------------------------------------------------
def log(*a):
    print(*a, flush=True)


def main_verify(snap):
    summary = {}
    log("== snapshot:", "<snapshot>/" if snap == DEFAULT_SNAP else snap.name)
    man = (snap / "SHA256SUMS").read_bytes()
    summary["SHA256SUMS_sha256"] = hashlib.sha256(man).hexdigest()
    manifest_ok = True
    for line in man.decode("ascii").splitlines():
        h, name = line.split("  ", 1)
        if hashlib.sha256((snap / name).read_bytes()).hexdigest() != h:
            manifest_ok = False
    summary["manifest_entries"] = len(man.decode("ascii").splitlines())
    summary["manifest_ok"] = manifest_ok
    unlisted = sorted(str(p.relative_to(snap)) for p in snap.rglob("*") if p.is_file()
                      and str(p.relative_to(snap)) not in
                      {l.split("  ", 1)[1] for l in man.decode("ascii").splitlines()} | {"SHA256SUMS"})
    summary["unlisted_files"] = unlisted
    log("manifest ok:", manifest_ok, "entries:", summary["manifest_entries"], "unlisted:", unlisted)

    # ---- crystallography
    cryst = {}
    for lat in ("pyro", "hyper", "sc", "fcc"):
        sh = shells_of(lat)
        need(len(set(sh)) == 1, "non-uniform shells " + lat)
        first = sh[0][:3]
        cryst[lat] = dict(basis=len(cell_sites(lat)), shells=first)
        log("lattice", lat, "basis", len(cell_sites(lat)), "first shells (d2,z):", first)
    need(cryst["pyro"]["shells"][:2] == ((2, 6), (6, 12)), "pyro shells")
    need(cryst["hyper"]["shells"][0] == (2, 4), "hyper shells")
    need(cryst["sc"]["shells"][:2] == ((1, 6), (2, 12)), "sc shells")
    need(cryst["fcc"]["shells"][0] == (2, 12), "fcc shells")
    # pyrochlore A/B: every site in exactly one A and one B tetrahedron (3 A + 3 B bonds)
    for s in cell_sites("pyro"):
        labs = [bond_kind("pyro", s, vadd(s, d), True) for d in itertools.product(range(-1, 2), repeat=3)
                if n2(d) == 2 and is_pyro(vadd(s, d))]
        need(sorted(labs) == ["A"] * 3 + ["B"] * 3, "A/B coordination")
    hk = hyperkagome_first_principles()
    loops = hyper_loops()
    log("hyperkagome derivation:", hk, "shortest non-triangle chordless loop (len, count through site):", loops)
    need(hk["hk_congruent"] and hk["hk_group_order"] == 24 and hk["hk_dets"] == [1], "hyperkagome identity")
    need(loops[0] == 10, "hyperkagome decagon loops")
    groups = {}
    for lat, br in (("pyro", False), ("pyro", True), ("hyper", False), ("sc", False), ("fcc", False)):
        groups[(lat, br)] = space_group(lat, br)
    group_orders = {("%s%s" % (l, "-breathing" if b else "")): len(g) for (l, b), g in groups.items()}
    log("space-group orders mod cube translations:", group_orders)
    need(group_orders == {"pyro": 192, "pyro-breathing": 96, "hyper": 24, "sc": 48, "fcc": 192}, "group orders")
    summary["crystallography"] = dict(cryst=cryst, hyperkagome=hk, hyper_loop=loops, group_orders=group_orders)

    # ---- certificates
    certs = sorted(p.stem for p in (snap / "certificates").glob("*.json"))
    need(len(certs) == 24, "24 certificates")
    tot = dict(certs=0, proofs=0, blocks=0, pivots=0, nullity=0, max_block=0,
               full_space_proofs=0, full_space_states=0, sector_proofs=0)
    per = {}
    hex_cache = None
    payload = 0
    for cid in certs:
        obj, raw = load_json(snap / "certificates" / (cid + ".json"))
        payload += len(raw)
        lat, js, breathing = model_for(cid)
        need(obj["id"] == cid and obj["lattice"] == lat and obj["spins"] == "S=1/2", "header " + cid)
        need(obj["couplings"] == couplings_as_cert(lat, js), "couplings " + cid)
        ops = groups[(lat, breathing)]
        # torus metadata check (candidate torus sizes 4,4,6,6 cubes)
        kmeta = {"pyro": 4, "hyper": 4, "sc": 6, "fcc": 6}[lat]
        # ---- upper endpoint
        tr = obj["trial"]
        if lat == "pyro":
            if hex_cache is None:
                hexes, tiling, P = find_hexagon_tiling()
                rings = [order_ring(h, P) for h in tiling]
                hex_cache = (len(hexes), len(tiling))
                log("hexagons in 8x8x12 box:", len(hexes), "independent exact cover uses", len(tiling))
            amps = tr["amplitudes"]
            need(all(type(a) is int for a in amps), "amplitudes ints")
            confs = [x for x in range(64) if popcount(x) == 3]
            need(all(dict(zip(confs, amps))[63 - x] == -a for x, a in zip(confs, amps)),
                 "ring state not spin-reversal odd")
            eu = hexagon_upper(js, amps) / 6
        elif lat == "hyper":
            need(tr["pattern"] == "singlet" and tr["t"] == "1", "hyper trial")
            match = hyper_singlet_matching()
            eu = Q(-3, 4) * js["J1"] / 2  # one singlet per two sites, other correlations vanish
        else:
            eu = dimer_upper(lat, js, tr["pattern"], rat(tr["t"]))
        need(rat(tr["upper"]) == eu, "upper endpoint mismatch %s: %s vs %s" % (cid, tr["upper"], eu))
        per[cid] = dict(upper=str(eu), proofs=[])
        for part in obj["proofs"]:
            pts = [tuple(p) for p in part["points"]]
            n = len(pts)
            mem = LATTICE[lat]["member"]
            need(all(mem(p) for p in pts) and len(set(pts)) == n, "cluster sites")
            terms = {}
            for i, j, w in part["terms"]:
                need(type(i) is int and type(j) is int and 0 <= i < j < n, "term indices")
                need((i, j) not in terms, "duplicate term")
                q = rat(w)
                need(q != 0, "zero weight")
                terms[(i, j)] = q
            lower = rat(part["lower"])
            # SU(2): only isotropic S_i.S_j terms exist by format; check commutator explicitly
            den, iterms, ishift = integer_terms(terms, lower)
            su2 = su2_commutator_zero(n, iterms)
            need(su2, "K not SU(2) invariant")
            # covering identity, three ways
            ext = max(max(abs(c) for c in vsub(pts[a], pts[b])) for a in range(n) for b in range(n))
            m = LATTICE[lat]["side"]
            k = 2
            while m * k <= 2 * ext + 4 or k < 3:
                k += 1
            cA = cover_translation_classes(lat, js, breathing, pts, terms, ops)
            cB = cover_orbit_sums(lat, js, breathing, pts, terms, ops)
            cC = cover_finite_torus(lat, js, breathing, pts, terms, ops, k)
            need(cA["ok"] and cB["ok"] and cC["ok"], "cover failure %s/%s: %s %s %s" % (cid, part["motif"], cA, cB, cC))
            need(cC["weight_times_images"] == cC["spins"], "images*weight != N")
            need(str(cA["weight"]) == part["cover"]["image_weight"] and
                 len(ops) == part["cover"]["motions"], "cover metadata")
            bonds = count_torus_bonds(lat, js, breathing, kmeta)
            want_b = {("A" if lat == "pyro" else "J1"): None}
            if lat == "pyro":
                bb = count_torus_bonds(lat, js, True, kmeta)
                need(bb == part["cover"]["bonds"], "bond metadata")
            else:
                need(bonds == part["cover"]["bonds"], "bond metadata")
            # spectral proof in the minimal-|Sz| sector via own symmetry blocks
            gens = [tuple(p) for p in part["permutations"]]
            extra = [tuple(p) for p in part["split"]]
            res = verify_blocks(n, n // 2, terms, lower, gens, extra, second=(n <= 10))
            mine = sorted(res["blocks"])
            cert = sorted((b["char"], b["dim"], b["null"]) for b in part["proof"]["blocks"])
            need(mine == cert, "block structure differs %s/%s" % (cid, part["motif"]))
            tot["blocks"] += len(mine)
            tot["pivots"] += res["pivots"]
            tot["nullity"] += res["nullity"]
            tot["max_block"] = max(tot["max_block"], max(d for _, d, _ in mine))
            # full Hilbert space: n <= 10 -> dense check of EVERY Sz sector (2^n states)
            fs = None
            if n <= 10:
                states = 0
                for kk in range(n + 1):
                    ok, null, _ = dense_sector_psd(n, kk, terms, lower)
                    need(ok, "full-space check failed %s/%s sector %d" % (cid, part["motif"], kk))
                    states += math.comb(n, kk)
                need(states == 1 << n, "states")
                fs = "all %d states (dense, every Sz)" % states
                tot["full_space_proofs"] += 1
                tot["full_space_states"] += states
            else:
                # every Sz >= 0 sector via own symmetry blocks (Sz<0 by exact spin-flip symmetry)
                for kk in range(n // 2 + (n % 2), n + 1):
                    if kk == n // 2:
                        continue
                    verify_blocks(n, kk, terms, lower, gens, extra)
                fs = "every Sz>=0 sector (symmetry blocks) + [K,S-]=0"
                tot["sector_proofs"] += 1
            need(lower <= eu, "sandwich")
            tot["proofs"] += 1
            per[cid]["proofs"].append(dict(motif=part["motif"], n=n, lower=str(lower), blocks=len(mine),
                                            pivots=res["pivots"], null=res["nullity"],
                                            covers=[cA["classes"], cB["orbits"], cC["L"]], full=fs))
            log("  %-5s %-7s n=%2d L=%-22s blocks=%2d piv=%4d null=%d cover(A:%d cls, B:%d orbits, C:L=%d %d images) su2=%s full=%s" %
                (cid, part["motif"], n, part["lower"], len(mine), res["pivots"], res["nullity"],
                 cA["classes"], cB["orbits"], cC["L"], cC["images"], su2, fs))
        tot["certs"] += 1
        log("%s upper %s (%s) ok" % (cid, per[cid]["upper"], tr.get("pattern")))
    summary["totals"] = tot
    summary["payload_bytes"] = payload
    summary["per_certificate"] = per
    summary["hexagons"] = hex_cache
    log("TOTALS", json.dumps(tot, sort_keys=True), "payload", payload)
    return summary


# ---------------------------------------------------------------------------
# 7. Report-arithmetic audit (doc consistency, exact)
# ---------------------------------------------------------------------------
def anderson_reference(cid, js):
    if cid[0] in "P":
        return Q(-3, 4)
    if cid[0] == "B":
        return Q(-3, 8) * (1 + js["B"])
    if cid[0] == "J":
        j = js["J2"]
        return Q(-3, 4) + 6 * (Q(-3, 4) * j if j >= 0 else j / 4)
    if cid[0] == "H":
        return Q(-1, 2)
    if cid[0] == "S":
        j = js["J2"]
        return Q(-1) if j == 0 else min(Q(-3, 2) + Q(3, 2) * j, Q(-9, 2) * j)
    if cid[0] == "F":
        return Q(-3, 2)


def audit_report(snap, summary):
    txt = (snap / "CANDIDATE_3D_MAGNETS_REPORT.md").read_text(encoding="utf-8")
    issues = []
    rows = re.findall(r"^\| \[(\w+)\]\(certificates/\w+\.json\) \| (N\d) \| [^|]+\| (\w+) \| (\S+) \([^)]*\) \| (\S+) \([^)]*\) \| (\S+) \(", txt, re.M)
    need(len(rows) == 24, "ledger rows %d" % len(rows))
    per = summary["per_certificate"]
    tags = {}
    for cid, tag, motif, L, U, dA in rows:
        lat, js, _ = model_for(cid)
        tags[cid] = tag
        best = max(rat(p["lower"]) for p in per[cid]["proofs"])
        if rat(L) != best:
            issues.append("%s ledger L %s is not the best proof %s" % (cid, L, best))
        if rat(U) != rat(per[cid]["upper"]):
            issues.append("%s ledger U mismatch" % cid)
        if rat(dA) != rat(L) - anderson_reference(cid, js):
            issues.append("%s L-Anderson %s != %s" % (cid, dA, rat(L) - anderson_reference(cid, js)))
    # numerical comparisons C - L
    comp = re.findall(r"^\| (\w+) \| ([^|]+) \| (-?[0-9.]+) \| (\S+) \(", txt, re.M)
    ncomp = 0
    for cid, ref, c, diff in comp:
        if cid not in per:
            continue
        ncomp += 1
        C = Q(c)  # exact decimal string -> Fraction (no float)
        Lb = rat(next(r[3] for r in rows if r[0] == cid))
        if C - Lb != rat(diff):
            issues.append("%s/%s C-L %s != %s" % (cid, ref.strip(), diff, C - Lb))
        if not Lb <= C:
            issues.append("%s/%s L > C" % (cid, ref.strip()))
    # Kranitz-Penc comparison
    p12 = rat("-14059891/25000000")
    for c, d in (("-0.560048", "58691/25000000"), ("-0.549832", "314091/25000000")):
        if Q(c) - p12 != rat(d):
            issues.append("KP difference %s" % c)
    tot = summary["totals"]
    for pat, val in ((r"cover (\d+) blocks", tot["blocks"]), (r"(\d+) pivots", tot["pivots"]),
                     (r"including (\d+) zeros", tot["nullity"]), (r"maximum block dimension of (\d+)", tot["max_block"])):
        mm = re.search(pat, txt)
        if not mm or int(mm.group(1)) != val:
            issues.append("report count %s != %s" % (pat, val))
    mm = re.search(r"\*\*([0-9,]+) bytes\*\*", txt)
    if not mm or int(mm.group(1).replace(",", "")) != summary["payload_bytes"]:
        issues.append("payload bytes")
    n0 = sum(1 for t in tags.values() if t == "N0")
    n1 = sum(1 for t in tags.values() if t == "N1")
    return dict(ledger_rows=len(rows), numeric_comparisons=ncomp, N0=n0, N1=n1, issues=issues)


# ---------------------------------------------------------------------------
# 8. Adversarial suite against the candidate verifier (child processes only)
# ---------------------------------------------------------------------------
CHILD = r'''
import json, runpy, sys
from fractions import Fraction as F
root = sys.argv[1]
v = type("V", (), runpy.run_path(root + "/verify_3d_magnets.py"))
req = json.loads(sys.stdin.read())
out = []
for case in req:
    kind = case["kind"]
    try:
        if kind == "verify":
            r = v.verify(case["key"], case["obj"]); out.append(["accepted", None])
        elif kind == "spectrum":
            terms = {tuple(map(int, k.split(","))): F(q) for k, q in case["terms"].items()}
            r = v.spectrum(case["n"], terms, F(case["lower"]), [tuple(p) for p in case["gens"]],
                           [tuple(p) for p in case["extra"]]); out.append(["accepted", None])
        elif kind == "ldl":
            r = v.ldl([row[:] for row in case["a"]], case["den"]); out.append(["accepted", r["null"]])
        elif kind == "parse":
            v.parse(case["raw"].encode("utf-8")); out.append(["accepted", None])
        elif kind == "rational":
            v.rational(case["s"]); out.append(["accepted", None])
    except v.Invalid as e:
        out.append(["rejected", str(e)])
    except Exception as e:
        out.append(["crash", type(e).__name__ + ": " + str(e)])
print(json.dumps(out))
'''


def run_child(root, cases):
    r = subprocess.run([sys.executable, "-I", "-B", "-c", CHILD, str(root)], input=json.dumps(cases),
                       capture_output=True, text=True, env=dict(os.environ, CUDA_VISIBLE_DEVICES="",
                                                                PYTHONDONTWRITEBYTECODE="1"))
    need(r.returncode == 0, "child failed: " + r.stderr[-2000:])
    return json.loads(r.stdout)


def true_min_ok(n, terms, lower):
    """Independent truth: is K - lower >= 0 on the whole 2^n space?"""
    for kk in range(n + 1):
        ok, _, _ = dense_sector_psd(n, kk, terms, lower)
        if not ok:
            return False
    return True


def main_attacks(snap):
    work = HERE / "attack_tmp_snapshot"
    if work.exists():
        shutil.rmtree(work)
    shutil.copytree(snap, work)
    for p in work.rglob("*"):
        os.chmod(p, 0o755 if p.is_dir() else 0o644)
    os.chmod(work, 0o755)
    certs = {p.stem: json.loads(p.read_text()) for p in (work / "certificates").glob("*.json")}
    table = []

    home = os.environ.get("HOME", "/nonexistent")

    def record(name, expect, got, sound_note):
        if isinstance(got[1], str):
            got = [got[0], got[1].replace(str(work), "<tmp-copy>").replace(home, "~")]
        verdict = "OK" if (got[0] == expect or (expect == "rejected*" and got[0] == "rejected")) else "UNEXPECTED"
        table.append(dict(attack=name, expected=expect, result=got[0], reason=got[1], verdict=verdict,
                          note=sound_note))
        log("%-62s expect=%-9s got=%-9s %-28s %s" % (name, expect, got[0], str(got[1])[:28], verdict))

    def mutated(key, fn):
        o = json.loads(json.dumps(certs[key]))
        fn(o)
        return o

    cases = []
    names = []

    def add_verify(name, key, fn, expect="rejected", note=""):
        cases.append(dict(kind="verify", key=key, obj=mutated(key, fn)))
        names.append((name, expect, note))

    def add_spec(name, n, terms, lower, gens, extra, expect, note=""):
        cases.append(dict(kind="spectrum", n=n, terms={"%d,%d" % k: str(q) for k, q in terms.items()},
                          lower=str(lower), gens=[list(g) for g in gens], extra=[list(e) for e in extra]))
        names.append((name, expect, note))

    # 0 positive control
    add_verify("control: unmodified P07", "P07", lambda o: None, "accepted")
    # 1 tiny violation L + 1e-12 on saturated controls (spectrum level => pure PSD gate)
    for key in ("P04", "P07", "H03", "F04", "S00"):
        part = certs[key]["proofs"][0]
        n = len(part["points"])
        terms = {(t[0], t[1]): rat(t[2]) for t in part["terms"]}
        L = rat(part["lower"]) + Q(1, 10 ** 12)
        truth = true_min_ok(n, terms, L)
        add_spec("tiny violation L+1e-12 (spectrum) %s/%s" % (key, part["motif"]), n, terms, L,
                 part["permutations"], part["split"], "accepted" if truth else "rejected",
                 "independent dense truth: K-L>=0 is %s" % truth)
    # 2 full-document L+1e-12 on non-saturated proof (true bound, but proof digest must change)
    add_verify("L+1e-12 on non-saturated P10 (still true; digest gate)", "P10",
               lambda o: o["proofs"][0].__setitem__("lower", str(rat(o["proofs"][0]["lower"]) + Q(1, 10 ** 12))))
    # 3 non-symmetry / non-involution / non-commuting generators
    p = certs["P10"]["proofs"][0]
    n10 = len(p["points"])
    t10 = {(t[0], t[1]): rat(t[2]) for t in p["terms"]}
    add_spec("non-symmetry permutation generator (P10)", n10, t10, rat(p["lower"]),
             [[1, 0] + list(range(2, n10))], [], "rejected")
    add_spec("3-cycle (non-involution) split generator (P10)", n10, t10, rat(p["lower"]),
             p["permutations"], [[1, 2, 0] + list(range(3, n10))], "rejected")
    # 4 rank-deficient / missing-sector attack: try every symmetric involution of P07 as split with a
    #   FALSE lower bound (true min + 1e-9): must be rejected by the PSD gate
    p7 = certs["P07"]["proofs"][0]
    t7 = {(t[0], t[1]): rat(t[2]) for t in p7["terms"]}
    syms = []
    for perm in itertools.permutations(range(7)):
        if all(perm[perm[i]] == i for i in range(7)):
            img = {(min(perm[i], perm[j]), max(perm[i], perm[j])): q for (i, j), q in t7.items()}
            if img == t7 and perm != tuple(range(7)):
                syms.append(perm)
    false_L = rat(p7["lower"]) + Q(1, 10 ** 9)
    need(not true_min_ok(7, t7, false_L), "false bound must be false")
    for e in syms:
        add_spec("false bound + extra split %s (P07)" % (list(e),), 7, t7, false_L, p7["permutations"], [e], "rejected")
    add_spec("false bound + non-commuting gens as split (P07)", 7, t7, false_L, [], syms[:3], "rejected")
    # 5 zero pivot with nonzero trailing entry
    cases.append(dict(kind="ldl", a=[[0, 0, 3], [0, 0, 0], [3, 0, 5]], den=1)); names.append(("ldl: zero pivot, nonzero trailing entry (row 0, col 2)", "rejected", ""))
    cases.append(dict(kind="ldl", a=[[1, 1, 0], [1, 1, 1], [0, 1, 1]], den=1)); names.append(("ldl: Schur zero pivot with nonzero coupling", "rejected", ""))
    cases.append(dict(kind="ldl", a=[[1, 0], [0, -1]], den=1)); names.append(("ldl: negative pivot", "rejected", ""))
    cases.append(dict(kind="ldl", a=[[2, 1], [1, 1]], den=1)); names.append(("ldl: PD control", "accepted", ""))
    # 6 breathing A/B swap: invert the B05 tree (maps A tetrahedra to B)
    add_verify("breathing A<->B swap via inversion of cluster (B05 tree)", "B05",
               lambda o: o["proofs"][0].__setitem__("points", [[-x for x in q] for q in o["proofs"][0]["points"]]))
    add_verify("breathing coupling B=1/2 -> 1/5 in couplings (B05)", "B05",
               lambda o: o["couplings"].__setitem__("B", "1/5"))
    # 7 inactive-shell coupling leak: add tiny J2 term in P10 between two sites at d2=6
    def leak(o):
        pr = o["proofs"][0]
        pts = pr["points"]
        for a in range(len(pts)):
            for b in range(a + 1, len(pts)):
                if n2(vsub(tuple(pts[a]), tuple(pts[b]))) == 6 and [a, b] not in [t[:2] for t in pr["terms"]]:
                    pr["terms"].append([a, b, "1/1000000"])
                    pr["terms"].sort(key=lambda t: (t[0], t[1]))
                    return
    add_verify("inactive J2 shell leak +1e-6 (P10)", "P10", leak)
    # 8 lattice multiplicity / metadata
    add_verify("image_weight metadata 1/12 -> 1/6 (P10)", "P10",
               lambda o: o["proofs"][0]["cover"].__setitem__("image_weight", "1/6"))
    add_verify("all term weights doubled (multiplicity x2)", "P04",
               lambda o: [t.__setitem__(2, str(2 * rat(t[2]))) for t in o["proofs"][0]["terms"]])
    add_verify("off-lattice cluster site (P04)", "P04",
               lambda o: o["proofs"][0]["points"].__setitem__(3, [1, 1, 1]))
    # 9 variational state corruption
    add_verify("ring amplitudes all zero (normalisation)", "P04",
               lambda o: o["trial"].__setitem__("amplitudes", [0] * 20))
    add_verify("ring amplitudes break spin-reversal (one-point != 0)", "P04",
               lambda o: o["trial"]["amplitudes"].__setitem__(0, o["trial"]["amplitudes"][0] + 1))
    add_verify("ring amplitudes scaled x2 (same state; should pass)", "P04",
               lambda o: o["trial"].__setitem__("amplitudes", [2 * a for a in o["trial"]["amplitudes"]]), "accepted",
               "scale-invariant Rayleigh quotient: correct to accept")
    add_verify("upper endpoint lowered by 1e-12", "S25",
               lambda o: o["trial"].__setitem__("upper", str(rat(o["trial"]["upper"]) - Q(1, 10 ** 12))))
    add_verify("dimer t = 2 (outside [0,1])", "S25", lambda o: o["trial"].__setitem__("t", "2"))
    add_verify("fcc trial pattern neel (wrong orientation)", "F04", lambda o: o["trial"].__setitem__("pattern", "neel"))
    # 10 lower above upper (sandwich)
    add_verify("lower raised above upper (H03)", "H03", lambda o: o["proofs"][0].__setitem__("lower", "-1/4"))
    # 11 parser
    for s, exp in (("+1/2", "rejected"), ("1/2 ", "rejected"), ("1_0", "rejected"), ("1/0", "rejected"),
                   ("-0", "rejected"), ("2/4", "rejected"), ("0x10", "rejected"), ("\u0661", "rejected"), ("-3/4", "accepted")):
        cases.append(dict(kind="rational", s=s)); names.append(("rational(%r)" % s, exp, ""))
    raw = (work / "certificates" / "H03.json").read_bytes().decode("ascii")
    for nm, rr in (("JSON with -0.0 float", raw.replace('"spins"', '"x":-0.0,"spins"')),
                   ("JSON with 1e400", raw.replace('"spins"', '"x":1e400,"spins"')),
                   ("JSON with Infinity", raw.replace('"spins"', '"x":Infinity,"spins"')),
                   ("JSON BOM prefix", "\ufeff" + raw),
                   ("JSON trailing whitespace", raw + " "),
                   ("JSON 5000-digit integer", raw.replace('"supercell":[4,4,4]', '"supercell":[4,4,' + "9" * 5000 + ']'))):
        exp = "crash" if "5000-digit" in nm else "rejected"
        cases.append(dict(kind="parse", raw=rr)); names.append((nm, exp, "ValueError escapes parse() (not Invalid); "
                                                                  "main() still maps it to status invalid -> fail-closed; hardening H1"
                                                                  if exp == "crash" else ""))
    results = run_child(work, cases)
    for (nm, exp, note), got in zip(names, results):
        record(nm, exp, got, note)

    # 12 R4.json / manifest tampering (full-program runs on the temp copy)
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")

    def run_prog(args):
        r = subprocess.run([sys.executable, "-I", "-B"] + args, cwd=work, capture_output=True, text=True, env=env)
        last = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
        return r.returncode, r.stdout.strip()[:160], last[-200:]

    def reseal():
        lines = []
        for ln in (work / "SHA256SUMS").read_text().splitlines():
            h, name = ln.split("  ", 1)
            lines.append(hashlib.sha256((work / name).read_bytes()).hexdigest() + "  " + name)
        (work / "SHA256SUMS").write_text("\n".join(lines) + "\n")

    r4 = (work / "R4.json").read_bytes()
    (work / "R4.json").write_bytes(r4.replace(b'"attacks":688', b'"attacks":689'))
    rc, out, err = run_prog(["verify_3d_magnets.py"])
    record("R4.json tampered, manifest NOT resealed -> verify", "rejected",
           ["rejected" if rc else "accepted", out], "")
    reseal()
    rc, out, err = run_prog(["verify_3d_magnets.py"])
    record("R4.json tampered + SHA256SUMS resealed -> verify", "accepted",
           ["rejected" if rc else "accepted", out],
           "expected limitation: verify does not bind R4 semantics; replay does")
    rc, out, err = run_prog(["replay_3d_magnets.py"])
    record("R4.json tampered + SHA256SUMS resealed -> replay", "rejected",
           ["rejected" if rc else "accepted", (out or err)[:160]], "replay catches R4 mismatch")
    (work / "R4.json").write_bytes(r4)
    reseal()
    h03 = (work / "certificates" / "H03.json").read_bytes()
    (work / "certificates" / "H03.json").write_bytes(h03.replace(b'"supercell":[4,4,4]', b'"supercell":[4,4,' + b"9" * 5000 + b']'))
    reseal()
    rc, out, err = run_prog(["verify_3d_magnets.py"])
    record("5000-digit integer certificate + resealed -> verify (program level)", "rejected",
           ["rejected" if rc and not err else "accepted-or-stderr", out], "fail-closed via main() ValueError handler")
    (work / "certificates" / "H03.json").write_bytes(h03)
    reseal()
    # report tampering (non-semantic doc) + reseal: verifier cannot detect wrong prose
    rep = (work / "CANDIDATE_3D_MAGNETS_REPORT.md").read_text()
    (work / "CANDIDATE_3D_MAGNETS_REPORT.md").write_text(rep.replace("-0.562396", "-0.462396"))
    reseal()
    rc, out, err = run_prog(["verify_3d_magnets.py"])
    record("report decimal falsified + resealed -> verify", "accepted",
           ["rejected" if rc else "accepted", out], "expected: prose is not machine-bound to certificates")
    shutil.rmtree(work)
    bad = [r for r in table if r["verdict"] != "OK"]
    log("ATTACKS", len(table), "unexpected:", len(bad))
    return table


def self_float_scan():
    import ast
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    hits = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            hits.append(node.lineno)
        if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "float":
            hits.append(node.lineno)
        if isinstance(node, ast.Assert):
            hits.append(("assert", node.lineno))
    print(json.dumps({"float_literals_or_calls_or_asserts": hits}))
    return hits


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    snap = Path(args[0]) if args else DEFAULT_SNAP
    if "--self-float-scan" in sys.argv:
        sys.exit(1 if self_float_scan() else 0)
    if "--attacks" in sys.argv:
        tab = main_attacks(snap)
        (HERE / "logs").mkdir(exist_ok=True)
        (HERE / "logs" / "attacks.json").write_text(json.dumps(tab, indent=1, ensure_ascii=True) + "\n")
        sys.exit(1 if any(r["verdict"] != "OK" for r in tab) else 0)
    try:
        s = main_verify(snap)
        s["report_audit"] = audit_report(snap, s)
        log("REPORT AUDIT", json.dumps(s["report_audit"], sort_keys=True))
        (HERE / "logs").mkdir(exist_ok=True)
        (HERE / "logs" / "independent_summary.json").write_text(json.dumps(s, indent=1, sort_keys=True, default=str) + "\n")
        log("STATUS: INDEPENDENT VERIFICATION PASSED")
    except AuditFailure as e:
        log("STATUS: AUDIT FAILURE:", e)
        sys.exit(2)
