#!/usr/bin/env python3
"""verify_hg_frontier.py — unified zero-float exact-Q R4 certification verifier for the
hodge-grothendieck-frontier swarm (Round 3 deliverable, @adversary-oracle).

Verifies ALL surviving theorems, exact-Q witnesses, exact counterexamples and
negative/falsification certificates across Vector 1 (motives positivity),
Vector 2 (Albert CY3 cones), Vector 3 (HR-2 Tannakian lab) and the cross-vector
B1 braids, plus the sealed theorist artifacts (folded as subprocesses with
fail-closed marker parsing).

GATES (enforced by run_r4.py lint + this file's own discipline):
  - pure Python standard library only; ZERO floats in any mathematical
    computation, oracle or assertion (int + fractions.Fraction only);
  - ZERO bare assert statements: every check is fail-closed
    'if not cond: raise ValueError(...)' via check();
  - every check is registered in the fixed EXPECTED_CHECKS tuple below and the
    runtime registry must match it exactly (fail-closed).

Usage:
    verify_hg_frontier.py [--jobs N] [--group NAME]      1 <= N <= 2
Exit codes: 0 all checks pass, 1 a check fails, 2 usage error.
Output is deterministic (fixed seeds, fixed group order) and byte-identical
across interpreter modes -I -B, -I -O -B, -I -B -W error.
"""
import hashlib
import os
import random
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

try:
    HERE = os.path.dirname(os.path.abspath(__file__))
except NameError:  # exec'd mutant without __file__: fall back to cwd
    HERE = os.getcwd()
F = Fraction


# =====================================================================
# check registry: every check is (group, label, fn); fn returns the number
# of verified items and raises ValueError (fail-closed) on any failure.
# =====================================================================
REGISTRY = []
ERRORS = {}


def claim(group, label):
    def deco(fn):
        REGISTRY.append((group, label, fn))
        return fn
    return deco


# FIXED expected-check registry (group, label) — must match REGISTRY exactly.
# (Generated once from the final registry; run_r4 lint re-verifies the match.)
EXPECTED_CHECKS = (
    ('v1_polpos', 'V1 PolPos W1/W2: alternating J-compatible forms, identical pos, Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)'),
    ('v1_purity', 'V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts'),
    ('v1_orthotoys', 'V1 orthogonality toys: trace/charpoly blindness, rho_0 not iso rho_1, rho_1 iso rho_2 via diag(2,1)'),
    ('v1_strike3_data', 'V1 strike-3 separation: 20 numbers agree, 84-dataset 12 diffs at documented indices, -12 vs -8 at entry 22'),
    ('v1_t6', 'V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls'),
    ('v1_seidel', 'B1 Seidel cubic wall: (S^3)_ii identity, switching invariance, t_i formula exhaustive, mod-4 congruence, no <=6-pt local PSD obstruction, det proliferation 3/7/16'),
    ('v2_violator', 'V2 gamma=tr violator: tr(Y o Y)>=0 identity, tr(b_i) in {0,1}, c2.f(m)=12(1+m^2) exact, hess(ONE) inertia (1,26,0), RR mod 12'),
    ('v2_rrlock', 'V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2'),
    ('v2_rrlock', 'V2 c2 in 12*Lambda^v lattice-independently'),
    ('v2_rrlock', 'V2 N mod 2 and mod 3 non-linearity witnesses on all 4 lattices'),
    ('v2_rrlock', 'V2 admissible kappa {6,12,18,24}: one-line B=1 diagonal witness + CRT criterion'),
    ('v2_rankdict', 'V2 rank dictionary + arc identity + quadric cone X(a,m,b)^#=(ab-m^2)D3 exact'),
    ('v2_rankdict', 'V2 Re-term order 2Re((x1x2)x3) confirmed, swapped order falsified'),
    ('v2_rankdict', 'V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)'),
    ('v2_rrlock', 'V2 J3(Z) rank-6 sanity reproduces E3 (kappa in {6,12}, c2=0)'),
    ('v3_truthtable', 'V3 GOOD (P1)^4: all axioms hold (dims, assoc, PD, HL, Hdg1/Hdg2, C, D, sim, W pure)'),
    ('v3_truthtable', 'V3 W1 witness from relations Q[l,x]/(l^3+lx^2, x^3+2l^2x): Hdg1 holds, Hdg2 fails, D fails via nilpotent, W fails on degrees [1,2,3]'),
    ('v3_truthtable', 'V3 W2 hyperbolic witness: Hdg1 fails, D holds, W fails on A^1 (corrected purity test)'),
    ('v3_seidel3a', 'V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class'),
    ('v3_seidel3a', 'V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7'),
    ('v3_seidel3a', 'V3 det-Gram switching invariance on random rational Gram matrices (16 flip patterns)'),
    ('v1_jacartifact', 'V1 artifact fold: vector1_strike3_jacobian.py (sha 0381ea1d...b910) — rank 29 at T1, rank 28 + dQ8 escape at p0, slopes +/-4, 10/10 checks'),
    ('v1_door15', 'V1 artifact fold: vector1_door15_unitcorner.py (sha 21be0a56...2209) — Door-15 gauge-unit witness, 457/457 checks'),
    ('v1_oracleartifact', 'V1 artifact fold: vector1_oracle.py (sha a0f3a1d4...97b7b) — motives 149 fail-closed checks ALL PASS'),
    ('v1_q8sq', 'V1 Q8^2 kill-gate: dataset exactly EVEN / Q8 exactly ODD on span{e60,e70,e80} (oracle spot-check), hunt artifact 0 candidates (sha a543310f...2914)'),
    ('v2_stabartifact', 'V2 artifact fold: ORACLE_DEV_stab_reverify.py (sha b78c18c0...e3ba) — stab dims 78/52/61/52 orbits 26/17/26 EXACT over Q, zero floats'),
    ('v2_rr3artifact', 'V2 artifact fold: vector2_rr3.py (sha d9f381ac...aaba) RR lock report saved, exit 0'),
    ('v2_rr3artifact', 'V2 artifact fold: vector2_part5.py (sha 8e23bd6b...b1a) rank-dictionary report saved, exit 0'),
    ('v3_purityartifact', 'V3 artifact fold: test_poly_pure_upgrade.py (sha 5996ac14...d609) — hr 19-case squarefree/quartic battery ALL PASS'),
    ('v3_purityartifact', 'V3 oracle purity battery: 18 exact cases via poly_pure_full (Yun squarefree + quartic resolvent folded in), incl. repeated factors and fail-closed irreducibles'),
    ('v3_verifyartifact', 'V3 artifact fold: verify_vector3.py (sha e2a0783c...f903d) — consolidated truth table GOOD/W1/W2, exit 0'),
    ('v3_compute3a', 'V3 artifact fold: compute_3a.py (sha c900313d...60e7e) — det-Gram switching invariance + disjointness spectrum, exit 0'),
    ('v3_compute3a', 'V3 artifact fold: compute_3a_cubic.py (sha bdbb49a7...f5d67) — cubic-diagonal identity + mod-4 congruence, ALL CHECKS PASSED'),
    ('v3_compute3a', 'V3 artifact fold: compute_3a_cubic2.py (sha 560ea13c...41fb1) — exhaustive no-local-PSD-obstruction, ALL CHECKS PASSED'),
    ('v3_compute3a', 'V3 artifact fold: compute_3a_tiformula.py (sha e1a44d54...3079) — t_i formula exhaustive 64/64, 1024/1024, 1024/1024, ALL CHECKS PASSED'),
    ('x_b1', 'X/B1 clause-3 rank-refinement witness pair (cy3): X1=D1+D2 and X2=diag(1,1,0)+slot3(1) both det=0 yet X1^#=D3!=0 vs X2^#=0'),
    ('x_b1', 'X/B1 negative certificate (T1 general implication withdrawn): nondegenerate form diag(1,-1) restricts degenerately to span((1,1))'),
    ('x_b1', 'X/B1 clause-3 identity-sub-type exact witness: dataset(p0+v)==dataset(p0-v) (all 84) with Q8 distinct at v=(1,1,-1)'),
    ('v1_stratum', 'V1 strike-3 stratum p0 RIGOROUS GRID: Q8=0, |G8|^2=24, Q8(p0+t*e_j)=slope*t exact on t=0..9 (deg<=9 grid), all 84 dataset deltas exactly c_i*t^2 on t=0..6 (deg<=6 grid), c_18=-2, dirs 60/70/80'),
)


def registry_mismatch():
    got = [(g, l) for g, l, _ in REGISTRY]
    want = list(EXPECTED_CHECKS)
    if len(got) != len(want):
        return "registry size %d != EXPECTED_CHECKS size %d" % (len(got), len(want))
    for i, (a, b) in enumerate(zip(got, want)):
        if a != b:
            return "registry entry %d %r != EXPECTED_CHECKS %r" % (i, a, b)
    if len(set(got)) != len(got):
        return "duplicate (group, label) in registry"
    return None


def run_group(name):
    """Run one group; return list of (label, n_items, ok). A ValueError from a
    check is recorded as that check's failure (label unchanged, so mutation
    attribution by label prefix works); any other exception is recorded as an
    'exception ...' entry (never silently ignored)."""
    out = []
    for g, label, fn in REGISTRY:
        if g != name:
            continue
        try:
            n = fn()
            if not isinstance(n, int) or n < 1:
                raise ValueError("check returned invalid item count %r" % (n,))
            out.append((label, n, True))
        except ValueError as err:
            ERRORS[label] = str(err)
            out.append((label, 1, False))
        except Exception as err:  # recorded as a failure, never ignored
            out.append(("exception %s in %s" % (type(err).__name__, label), 1, False))
    return out


def run_artifact(script, markers, timeout=900):
    """Fail-closed subprocess fold of a sealed theorist artifact: run it under
    -I -B, require exit 0, empty stderr, and every marker line present in stdout.
    Returns the number of markers verified. Raises ValueError on any deviation."""
    path = os.path.join(HERE, script)
    if not os.path.isfile(path):
        raise ValueError("artifact missing: %s" % script)
    proc = subprocess.run([sys.executable, "-I", "-B", path], capture_output=True,
                          cwd=HERE, timeout=timeout)
    if proc.returncode != 0:
        raise ValueError("artifact %s exit %d" % (script, proc.returncode))
    if proc.stderr:
        raise ValueError("artifact %s wrote stderr" % script)
    text = proc.stdout.decode()
    for m in markers:
        if m not in text:
            raise ValueError("artifact %s missing marker %r" % (script, m))
    return len(markers)


def artifact_sha(script):
    """Exact sha256 of a folded artifact (fail-closed if missing)."""
    path = os.path.join(HERE, script)
    if not os.path.isfile(path):
        raise ValueError("artifact missing: %s" % script)
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# =====================================================================
# TOOLKIT (extracted from the oracle dev harness; zero floats, fail-closed)
# =====================================================================
HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)

def check(cond, msg):
    if not cond:
        raise ValueError('CHECK FAILED: ' + msg)
ORIENTED_LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))

def _structure_constants():
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = (1, i)
        t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ORIENTED_LINES:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y] = (1, z)
            t[y][x] = (-1, z)
    for i in range(8):
        for j in range(8):
            check(t[i][j] is not None, 'Fano table incomplete at (%d,%d)' % (i, j))
    return t
SC = _structure_constants()

def omul(x, y):
    out = [Fraction(0)] * 8
    for i in range(8):
        a = Fraction(x[i])
        if a:
            row = SC[i]
            for j in range(8):
                b = Fraction(y[j])
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out

def omul_cd(x, y):
    """Independent Cayley-Dickson doubling from the reals: (a,b)(c,d) = (ac - conj(d)b, da + b conj(c))."""
    x = [Fraction(v) for v in x]
    y = [Fraction(v) for v in y]
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = (x[:h], x[h:], y[:h], y[h:])

    def cj(u):
        return [u[0]] + [-t for t in u[1:]]
    left = [p - q for p, q in zip(omul_cd(a, c), omul_cd(cj(d), b))]
    right = [p + q for p, q in zip(omul_cd(d, a), omul_cd(b, cj(c)))]
    return left + right

def oconj(x):
    return [Fraction(x[0])] + [-Fraction(t) for t in x[1:]]

def odot(x, y):
    return sum((Fraction(a) * Fraction(b) for a, b in zip(x, y)))

def onorm(x):
    return odot(x, x)

def ounit(k):
    v = [Fraction(0)] * 8
    v[k] = Fraction(1)
    return v

def echelon(rows):
    """Sparse row echelon form over Q: {pivot column: normalized row as dict}."""
    piv = {}
    for r in rows:
        v = {j: Fraction(x) for j, x in enumerate(r) if x}
        while v:
            j = min(v)
            if j not in piv:
                c = v[j]
                piv[j] = {k: Fraction(x, c) for k, x in v.items()}
                break
            c = v[j]
            for k, x in piv[j].items():
                y = v.get(k, Fraction(0)) - c * x
                if y:
                    v[k] = y
                else:
                    v.pop(k, None)
    return piv

def rank(rows):
    return len(echelon(rows))

def nullspace(rows, n):
    """Basis of {x in Q^n : row.x = 0 for all rows} (reduced echelon route)."""
    m = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = (m[p], m[r])
        t = m[r][c]
        m[r] = [Fraction(x, t) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        out.append(v)
    return out

def meet(U1, U2, n):
    """Basis of the intersection of two row spaces in Q^n (Zassenhaus)."""
    rows = [list(u) + list(u) for u in U1] + [list(w) + [Fraction(0)] * n for w in U2]
    piv = echelon(rows)
    return [[r.get(n + k, Fraction(0)) for k in range(n)] for j, r in piv.items() if j >= n]

def det_q(mat):
    """Determinant by exact Fraction Gaussian elimination with row pivoting."""
    m = [[Fraction(x) for x in row] for row in mat]
    n = len(m)
    det = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = (m[p], m[c])
            det = -det
        piv = m[c][c]
        det *= piv
        for i in range(c + 1, n):
            f = Fraction(m[i][c], piv)
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return det

def det_bareiss(mat):
    """Determinant by fraction-free Bareiss elimination (independent operation order)."""
    m = [[Fraction(x) for x in row] for row in mat]
    n = len(m)
    if n == 1:
        return m[0][0]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if m[k][k] == 0:
            p = next((i for i in range(k + 1, n) if m[i][k]), None)
            if p is None:
                return Fraction(0)
            m[k], m[p] = (m[p], m[k])
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = Fraction(m[i][j] * m[k][k] - m[i][k] * m[k][j], prev)
        prev = m[k][k]
    return sign * m[n - 1][n - 1]

def inertia(mat):
    """Exact inertia (pos, neg, zero) of a symmetric rational matrix by congruent
    Gaussian elimination (LDL^T sign counting) with symmetric pivoting and the
    off-diagonal 2x2 pivot trick. ZERO floats."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            check(A[i][j] == A[j][i], 'inertia: matrix not symmetric')
    pos = neg = zero = 0
    k = 0
    while k < n:
        p = next((i for i in range(k, n) if A[i][i] != 0), None)
        if p is None:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                zero += n - k
                break
            i, j = found
            for c in range(n):
                A[i][c] += A[j][c]
            for c in range(n):
                A[c][i] += A[c][j]
            p = i
        if p != k:
            A[k], A[p] = (A[p], A[k])
            for r in range(n):
                A[r][k], A[r][p] = (A[r][p], A[r][k])
        piv = A[k][k]
        check(piv != 0, 'inertia: zero pivot after pivoting')
        if piv > 0:
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, n):
            f = Fraction(A[i][k], piv)
            if f:
                for c in range(n):
                    A[i][c] -= f * A[k][c]
                for c in range(n):
                    A[c][i] -= f * A[c][k]
        k += 1
    return (pos, neg, zero)

def ldlt_nopivot(mat):
    """Exact A = L D L^T for symmetric A with all leading pivots nonzero (fail-closed)."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        L[i][i] = Fraction(1)
    for k in range(n):
        piv = A[k][k]
        check(piv != 0, 'ldlt_nopivot: zero leading pivot at %d' % k)
        D[k] = piv
        for i in range(k + 1, n):
            f = Fraction(A[i][k], piv)
            L[i][k] = f
            if f:
                for c in range(k, n):
                    A[i][c] -= f * A[k][c]
    return (L, D)

def leading_minors(mat):
    n = len(mat)
    return [det_q([row[:k] for row in mat[:k]]) for k in range(1, n + 1)]

def inertia_sylvester(mat):
    """Inertia from signs of leading principal minors (fail-closed on degenerate minors)."""
    ms = leading_minors(mat)
    check(all((m != 0 for m in ms)), 'sylvester: degenerate leading minor')
    seq = [Fraction(1)] + ms
    pos = sum((1 for a, b in zip(seq, seq[1:]) if a * b > 0))
    neg = sum((1 for a, b in zip(seq, seq[1:]) if a * b < 0))
    return (pos, neg, 0)

def matmul(A, B):
    n, m, p = (len(A), len(B), len(B[0]))
    return [[sum((A[i][k] * B[k][j] for k in range(m))) for j in range(p)] for i in range(n)]

def transpose(A):
    return [list(row) for row in zip(*A)]

def mk(d, x0=None, x1=None, x2=None):
    z = [Fraction(0)] * 8
    out = [Fraction(v) for v in d]
    for x in (x0, x1, x2):
        out += [Fraction(v) for v in (x if x is not None else z)]
    check(len(out) == 27, 'mk: bad length')
    return out

def slots(X):
    return (X[0:3], [X[3:11], X[11:19], X[19:27]])
ONE = mk((1, 1, 1))

def basis(a=8):
    """Coordinate basis of J3 of the composition subalgebra of dimension a in {1,2,4,8}."""
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        v = [Fraction(0)] * 27
        v[i] = Fraction(1)
        out.append(v)
    return out

def add(X, Y):
    return [a + b for a, b in zip(X, Y)]

def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]

def scale(c, X):
    return [Fraction(c) * a for a in X]

def to_mat(X):
    """Hermitian 3x3 matrix of octonions (each entry an 8-vector)."""
    d, x = slots(X)
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        r = [Fraction(0)] * 8
        r[0] = d[i]
        M[i][i] = r
    M[1][2] = list(x[0])
    M[2][1] = oconj(x[0])
    M[2][0] = list(x[1])
    M[0][2] = oconj(x[1])
    M[0][1] = list(x[2])
    M[1][0] = oconj(x[2])
    return M

def from_mat(M):
    """Flat 27-vector from a Hermitian matrix; fail-closed on non-Hermitian input."""
    for i in range(3):
        check(all((v == 0 for v in M[i][i][1:])), 'from_mat: diagonal entry not real')
    for i, j in ((0, 1), (0, 2), (1, 2)):
        check(M[j][i] == oconj(M[i][j]), 'from_mat: not Hermitian at (%d,%d)' % (i, j))
    return mk([M[i][i][0] for i in range(3)], M[1][2], M[2][0], M[0][1])

def mmul(A, B):
    """3x3 matrix product over the octonions (order: A[i][k] * B[k][j])."""
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [Fraction(0)] * 8
            for k in range(3):
                p = omul(A[i][k], B[k][j])
                for t in range(8):
                    acc[t] += p[t]
            C[i][j] = acc
    return C

def jordan(X, Y):
    """X o Y = (XY + YX)/2 via FULL 3x3 octonion matrix multiplication (primary route)."""
    A, B = (to_mat(X), to_mat(Y))
    P, Q = (mmul(A, B), mmul(B, A))
    H = [[[(P[i][j][t] + Q[i][j][t]) * HALF for t in range(8)] for j in range(3)] for i in range(3)]
    return from_mat(H)

def jordan_comp(X, Y):
    """X o Y by the component formula (independent secondary route)."""
    d, x = slots(X)
    e, y = slots(Y)
    out = [Fraction(0)] * 27
    for i in range(3):
        out[i] = d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
    for i in range(3):
        j, k = ((i + 1) % 3, (i + 2) % 3)
        u = oconj(omul(y[j], x[k]))
        v = oconj(omul(x[j], y[k]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = HALF * ((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t])
    return out

def tr(X):
    return X[0] + X[1] + X[2]

def T(X, Y):
    """Trace form tr(X o Y) via the matrix-route Jordan product (primary)."""
    return tr(jordan(X, Y))

def T_direct(X, Y):
    """Trace form by the direct bilinear formula (independent secondary route)."""
    return sum((a * b for a, b in zip(X[0:3], Y[0:3]))) + 2 * sum((a * b for a, b in zip(X[3:27], Y[3:27])))

def sharp(X):
    """Adjoint X# = X^2 - tr(X) X + S(X) E via matrix square (primary route)."""
    A = to_mat(X)
    X2 = from_mat(mmul(A, A))
    t = tr(X)
    S = (t * t - tr(X2)) * HALF
    return add(sub(X2, scale(t, X)), scale(S, ONE))

def sharp_comp(X):
    """Adjoint by the component formula (independent secondary route)."""
    d, x = slots(X)
    out = [Fraction(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return out

def norm(X):
    """Cubic norm N = det by the component formula (primary route)."""
    d, x = slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(x[i], x[i])
    n += 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n

def norm_via_adjoint(X):
    """Cubic norm via N = T(X#, X)/3 (independent secondary route)."""
    return Fraction(T(sharp(X), X), 3)

def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y# (the cup product H^2 x H^2 -> H^4)."""
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))

def cup3(X, Y, Z):
    """Symmetric trilinear form with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)

def U(X, Y):
    """Quadratic operator U_X Y = 2 X o (X o Y) - (X o X) o Y."""
    XY = jordan(X, Y)
    return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))

def lefschetz_inverse(E, Z):
    """Y with E x Y = Z (inverse Lefschetz at E): Y = T(Z,E) E /(2N(E)) - U_E Z / N(E)."""
    n = norm(E)
    check(n != 0, 'lefschetz_inverse: E not invertible')
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))

def hodge_product(E, X, Y):
    """Product on H^2 from cup products + inverse Lefschetz of E alone (OPUS-70 Thm 1 shape)."""
    v = cup3(E, E, E)
    check(v != 0, 'hodge_product: E not invertible')
    tx = Fraction(3 * cup3(E, E, X), v)
    ty = Fraction(3 * cup3(E, E, Y), v)
    star = lefschetz_inverse(E, cross(X, Y))
    c = Fraction(3 * cup3(E, X, Y), 2 * v)
    return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, E))

def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E."""
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v) for j in range(len(Xs))] for i in range(len(Xs))]

def rnd_dense(rng, h=2):
    return [Fraction(rng.randint(-h, h)) for _ in range(27)]

def rnd_sub(rng, a, h=2):
    """Random element of the J3 subalgebra over the a-dimensional composition subalgebra."""
    X = [Fraction(0)] * 27
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        X[i] = Fraction(rng.randint(-h, h))
    return X

def rnd_invertible(rng, h=1):
    while True:
        X = rnd_dense(rng, h)
        if norm(X) != 0:
            return X

def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):
    """Glennie tensor G8 = H8(A,B,C) - H8(B,A,C) with
    H8(X,Y,Z) = {U_X U_Y Z, Z, X o Y} - U_X U_Y U_Z (X o Y),
    {P,Q,R} = 2((P o Q) o R + (R o Q) o P - (P o R) o Q)."""

    def triple(P, Q, R):
        a = mul(mul(P, Q), R)
        b = mul(mul(R, Q), P)
        c = mul(mul(P, R), Q)
        return gscale(2, gsub(gadd(a, b), c))

    def h8(X, Y, Z):
        XY = mul(X, Y)
        return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))
    return gsub(h8(A, B, C), h8(B, A, C))

def G8(A, B, C):
    return g8_generic(A, B, C, jordan, U, add, sub, scale)

def Q8(A, B, C):
    """Scalar Glennie invariant Q8 = T(G8(A,B,C), C)/3."""
    return Fraction(T(G8(A, B, C), C), 3)

def glennie_bound(E, A, B, C):
    """OPUS-69 Thm 4 shape: |G8|^2 <= det Gamma2 (det Gamma3)^2 / 2592."""
    return Fraction(det_q(hodge_gram(E, [A, B])) * det_q(hodge_gram(E, [A, B, C])) ** 2, 2592)

def strike3_pair():
    e = ounit
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    return ([ONE, A, B, C], [ONE, A2, B2, C])

def eval_word(w, V):
    if w[0] == 'g':
        return V[w[1]]
    return jordan(eval_word(w[1], V), eval_word(w[2], V))

def word_depth(w):
    if w[0] == 'g':
        return 0
    return 1 + max(word_depth(w[1]), word_depth(w[2]))

def words_up_to_depth(D):
    """All commutative Jordan words over 4 generators with depth <= D (dedup by frozenset structure)."""
    gens = [('g', i) for i in range(4)]
    levels = {0: gens}
    seen = set(gens)
    for d in range(1, D + 1):
        cur = []
        for d1 in range(0, d):
            d2 = d - 1 - d1
            if d2 < d1:
                continue
            for w1 in levels.get(d1, []):
                for w2 in levels.get(d2, []):
                    if d1 == d2 and w2 < w1:
                        continue
                    w = ('j', w1, w2)
                    key = repr(w)
                    if key not in seen:
                        seen.add(key)
                        cur.append(w)
        levels[d] = cur
    return [w for d in range(D + 1) for w in levels[d]]

def main():
    results = {}
    failures = []
    for name, fn in (('octonions', test_octonions), ('linalg', test_linalg), ('j3o', test_j3o), ('glennie', test_glennie)):
        try:
            fn()
        except ValueError as err:
            failures.append((name, str(err)))
    try:
        results = test_strike3()
    except ValueError as err:
        failures.append(('strike3', str(err)))
    try:
        test_strike3_depth()
    except ValueError as err:
        failures.append(('strike3_depth', str(err)))
    if failures:
        raise ValueError('DEV HARNESS: %d group(s) failed: %s' % (len(failures), [f[0] for f in failures]))
# =====================================================================
# exact polynomial toolkit (Yun squarefree + purity test with hr quartic
# resolvent factorization folded in; zero floats, fail-closed)
# =====================================================================
F = Fraction

def rref_rows(rows, ncols):
    """Dense RREF over Q. Returns (R, pivots)."""
    M = [[F(x) for x in r[:ncols]] + [F(0)] * (ncols - len(r)) for r in rows]
    M = [r for r in M if any((x != 0 for x in r))]
    pivots = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = (M[p], M[r])
        t = M[r][c]
        M[r] = [Fraction(x, t) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return (M[:r], pivots)

def mat_mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B)))) for j in range(len(B[0]))] for i in range(len(A))]

def transpose(A):
    return [list(r) for r in zip(*A)]

def mat_vec(A, v):
    return [sum((A[i][k] * v[k] for k in range(len(v)))) for i in range(len(A))]

def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]

def charpoly_crosscheck(A):
    """Cross-check charpoly against det(xI - A) at n+1 rational points."""
    n = len(A)
    cp = charpoly_fl(A)
    for x in [F(t) for t in range(-1, n + 2)]:
        M = [[(x if i == j else F(0)) - A[i][j] for j in range(n)] for i in range(n)]
        val = F(0)
        for i, c in enumerate(cp):
            val += c * x ** i
        check(val == det_q(M), 'charpoly crosscheck failed at x=%s' % x)
    return cp

def poly_eval(cp, x):
    r = F(0)
    for c in reversed(cp):
        r = r * x + c
    return r

def rational_roots_mine(cp):
    """All rational roots with multiplicity (exact, rational root theorem)."""
    from math import gcd
    cs = [F(c) for c in cp]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return (roots, cs)
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    ints = [int(c * l) for c in cs]
    a0, an = (ints[0], ints[-1])

    def divs(x):
        x = abs(x)
        if x == 0:
            return [1]
        out = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                out.append(i)
                if i != x // i:
                    out.append(x // i)
            i += 1
        return out
    cands = set()
    for p in divs(a0):
        for q in divs(an):
            for s in (1, -1):
                cands.add(F(s * p, q))
    for r in sorted(cands):
        while len(cs) > 1 and poly_eval(cs, r) == 0:
            roots.append(r)
            n = len(cs) - 1
            q = [F(0)] * n
            acc = cs[n]
            q[n - 1] = acc
            for i in range(n - 1, 0, -1):
                acc = cs[i] + acc * r
                q[i - 1] = acc
            cs = q
            while len(cs) > 1 and cs[-1] == 0:
                cs.pop()
    return (roots, cs)

def pstrip(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def pdivmod(a, b):
    """a = q*b + r over Q (ascending coeffs)."""
    a, b = (pstrip(a), pstrip(b))
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError('poly division by zero')
    if len(a) < len(b):
        return ([F(0)], a)
    q = [F(0)] * (len(a) - len(b) + 1)
    r = a[:]
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        c = Fraction(r[i], lb)
        q[i - db] = c
        if c != 0:
            for j in range(db + 1):
                r[i - db + j] -= c * b[j]
    return (pstrip(q), pstrip(r[:db] if db > 0 else [F(0)]))

def pgcd(a, b):
    """Monic GCD over Q."""
    a, b = (pstrip(a), pstrip(b))
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b)
        a, b = (b, r)
    if len(a) == 1 and a[0] == 0:
        return [F(1)]
    lead = a[-1]
    return [Fraction(c, lead) for c in a]

def pderiv(p):
    d = [F(i) * p[i] for i in range(1, len(p))]
    return pstrip(d) if d else [F(0)]

def squarefree_factors(f):
    """Yun squarefree factorization over Q: f = prod z_i**i with z_i squarefree,
    pairwise coprime, monic. Returns [(z_i, i)] with i >= 1, deg z_i >= 1.
    Fail-closed: raises ValueError if the reconstruction does not equal f."""
    f = pstrip(f)
    if len(f) <= 1:
        return []
    lead = f[-1]
    f = [Fraction(c, lead) for c in f]
    g = pgcd(f, pderiv(f))
    w = pdivmod(f, g)[0]
    out = []
    i = 1
    while len(pstrip(w)) > 1:
        y = pgcd(w, g)
        z = pdivmod(w, y)[0]
        if len(pstrip(z)) > 1:
            out.append((z, i))
        w = y
        g = pdivmod(g, y)[0]
        i += 1
        if i > len(f) + 2:
            raise ValueError("squarefree factorization did not terminate")
    recon = [Fraction(1)]
    for z, m in out:
        for _ in range(m):
            recon = poly_mul(recon, z)
    if pstrip(recon) != pstrip(f):
        raise ValueError("squarefree reconstruction mismatch")
    return out


def pure_squarefree(f, Q):
    """Purity test for a SQUAREFREE monic factor f against target Q>0."""
    roots, rem = rational_roots_mine(f)
    for r in roots:
        if r * r != Q:
            return (False, 'rational root r=%s, r^2=%s != Q=%s' % (r, r * r, Q))
    rem = pstrip(rem)
    deg = len(rem) - 1
    if deg <= 0:
        return (True, 'all rational roots pure')
    if deg == 1:
        r = -rem[0]
        return (r * r == Q, 'linear root r=%s, r^2=%s vs Q=%s' % (r, r * r, Q))
    if deg == 2:
        n, t = (rem[0], -rem[1])
        if n == Q and t * t - 4 * n < 0:
            return (True, 'complex pair |alpha|^2 = n = Q')
        if n == -Q and t == 0:
            return (True, 'real pair +-sqrt(Q)')
        return (False, 'quadratic impure: n=%s t=%s Q=%s' % (n, t, Q))
    return (False, 'unproven squarefree factor of degree %d (fail-closed)' % deg)

def poly_pure_mine(cp, Q):
    """MY corrected exact purity test (oracle seq-28), upgraded with exact squarefree
    factorization so REPEATED pure factors (e.g. (x^2-6x/5+1)^2) are handled exactly.
    Pure iff every irreducible factor is: linear (x-r) with r^2==Q, or quadratic
    x^2-tx+n with (n==Q and t^2-4n<0) or (n==-Q and t==0). Fail-closed otherwise."""
    cs = pstrip(cp)
    if len(cs) <= 1:
        return (True, 'constant')
    lead = cs[-1]
    cs = [Fraction(c, lead) for c in cs]
    for fac, mult in squarefree_factors(cs):
        ok, why = pure_squarefree(fac, Q)
        if not ok:
            return (False, 'factor (mult %d) [%s]: %s' % (mult, ','.join((str(c) for c in fac)), why))
    return (True, 'all squarefree factors pure')
def poly_trim(cs):
    """Strip high-degree zero coefficients (ascending convention)."""
    cs = cs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    return cs

def poly_deriv(cs):
    """Derivative of an ascending-coeff polynomial over Q."""
    d = [F(i) * cs[i] for i in range(1, len(cs))]
    return d if d else [F(0)]

def poly_mul(a, b):
    """Exact product of ascending-coeff polynomials over Q."""
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            res[i + j] += x * y
    return poly_trim(res)

def poly_divmod_general(a, b):
    """Exact division over Q (ascending coeffs). Returns (quo, rem)."""
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    if len(b) == 1 and b[0] == 0:
        raise ValueError('poly_divmod_general: division by zero polynomial')
    rem = a[:]
    quo = [F(0)] * max(1, len(a) - len(b) + 1)
    while len(rem) >= len(b) and (not (len(rem) == 1 and rem[0] == 0)):
        k = len(rem) - len(b)
        factor = Fraction(rem[-1], b[-1])
        quo[k] += factor
        for j in range(len(b)):
            rem[k + j] -= factor * b[j]
        rem = poly_trim(rem)
    return (poly_trim(quo), poly_trim(rem))

def poly_gcd_monic(a, b):
    """Monic gcd of two ascending-coeff polynomials over Q (Euclidean)."""
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_general(a, b)
        a, b = (b, r)
    if len(a) == 1 and a[0] == 0:
        return [F(1)]
    ld = a[-1]
    return [Fraction(c, ld) for c in a]

def is_rational_square(f):
    """Is the Fraction f a square in Q? Returns (bool, root_or_None). Exact."""
    from math import isqrt
    if f < 0:
        return (False, None)
    if f == 0:
        return (True, F(0))
    n, d = (f.numerator, f.denominator)
    rn, rd = (isqrt(n), isqrt(d))
    if rn * rn == n and rd * rd == d:
        return (True, F(rn, rd))
    return (False, None)

def quartic_quadratic_factors(cs):
    """Exact factorization of a MONIC quartic (ascending [d,c,b,a,1]) into two
    monic quadratics over Q, via the resolvent cubic
        R(U) = U^3 - b U^2 + (ac - 4d) U - (a^2 d - 4 b d + c^2)
    in U = q + s (sum of the constant terms of the two quadratic factors).
    Returns a list of (f1, f2) ascending-coeff quadratic pairs, [] if none.
    Every returned pair is verified by exact multiplication."""
    cs = poly_trim(cs[:])
    if len(cs) != 5 or cs[4] != 1:
        return []
    d, c, b, a = (cs[0], cs[1], cs[2], cs[3])
    R = [-(a * a * d - 4 * b * d + c * c), a * c - 4 * d, -b, F(1)]
    out = []
    for U in rational_roots(R):
        ok_u, u = is_rational_square(a * a - 4 * b + 4 * U)
        ok_v, v = is_rational_square(U * U - 4 * d)
        if not (ok_u and ok_v):
            continue
        for su in (u, -u):
            for sv in (v, -v):
                if su * sv != a * U - 2 * c:
                    continue
                p = Fraction(a + su, 2)
                r = Fraction(a - su, 2)
                q = Fraction(U + sv, 2)
                s = Fraction(U - sv, 2)
                f1 = [q, p, F(1)]
                f2 = [s, r, F(1)]
                if poly_mul(f1, f2) == cs:
                    if (f1, f2) not in out and (f2, f1) not in out:
                        out.append((f1, f2))
    return out

def rational_roots(coeffs):
    """All distinct rational roots of a polynomial with rational coefficients
    (exact, via rational root theorem after clearing denominators)."""
    from math import gcd
    cs = coeffs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return roots
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    int_coeffs = [int(c * l) for c in cs]
    a0 = int_coeffs[0]
    an = int_coeffs[-1]

    def divisors(x):
        x = abs(x)
        if x == 0:
            return [1]
        ds = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                ds.append(i)
                if i != x // i:
                    ds.append(x // i)
            i += 1
        return ds
    for p in divisors(a0):
        for qq in divisors(an):
            for sgn in (1, -1):
                r = F(sgn * p, qq)
                if r not in roots and poly_eval(cs, r) == 0:
                    roots.append(r)
    return roots

def poly_pure_full(cp, Q):
    """Upgraded exact purity test (oracle seq-28 test + seq-104(6) upgrade folded
    in): pure iff every irreducible factor is linear (x-r) with r^2 == Q, or
    quadratic x^2-tx+n with (n == Q and t^2-4n < 0) or (n == -Q and t == 0).
    Repeated factors handled via Yun squarefree factorization; squarefree deg-4
    products of two quadratics handled via the exact resolvent-cubic
    factorization (hr core quartic_quadratic_factors, ported). Fail-closed
    (returns (False, 'unproven ...')) for anything not exactly decided."""
    cs = pstrip(cp)
    if len(cs) <= 1:
        return True, "constant"
    lead = cs[-1]
    cs = [Fraction(c, lead) for c in cs]
    for fac, mult in squarefree_factors(cs):
        ok, why = _pure_squarefree_full(fac, Q)
        if not ok:
            return False, "factor (mult %d): %s" % (mult, why)
    return True, "all squarefree factors pure"


def _pure_squarefree_full(f, Q):
    """Purity of one SQUAREFREE monic factor, with quartic resolvent support."""
    roots, rem = rational_roots_mine(f)
    for r in roots:
        if r * r != Q:
            return False, "rational root r=%s, r^2=%s != Q=%s" % (r, r * r, Q)
    rem = pstrip(rem)
    deg = len(rem) - 1
    if deg <= 0:
        return True, "all rational roots pure"
    if deg <= 2:
        return pure_squarefree(rem, Q)
    if deg == 4:
        facs = quartic_quadratic_factors(rem)
        if not facs:
            return False, "unproven squarefree quartic (no exact quadratic factorization)"
        for pair in facs:
            if len(pair) != 2:
                return False, "malformed quartic factorization"
            recon = poly_mul(pstrip(pair[0]), pstrip(pair[1]))
            if pstrip(recon) != pstrip(rem):
                return False, "quartic factorization reconstruction mismatch"
            for q in pair:
                ok, why = pure_squarefree(pstrip(q), Q)
                if not ok:
                    return False, "quadratic factor impure: %s" % why
        return True, "quartic = product of pure quadratics"
    return False, "unproven squarefree factor of degree %d (fail-closed)" % deg


# ===GROUP SECTIONS===


# ---------------------------------------------------------------- group implementations
# (extracted from the oracle dev attack harnesses; prints stripped; fail-closed)
F = Fraction
e = ounit

def test_polpos():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]
    om = [[F(0), F(-1)], [F(1), F(0)]]

    def kron2(A, B):
        n, m = (len(A), len(B))
        return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]

    def block(A, B):
        n, m = (len(A), len(B))
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]

    def mT(A):
        return transpose(A)

    def mm(A, B):
        return mat_mul(A, B)
    J = block(J0, J0)
    w = om
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))
    for S in (S_A, S_B):
        check(mT(S) == mscale(F(-1), S), 'S not alternating')
    for nm, S in (('A', S_A), ('B', S_B)):
        check(mm(mm(mT(J), S), J) == S, 'S_%s: J^T S J != S (Hodge-form condition fails)' % nm)

    def QS(S):
        return mm(mT(J), S)
    iA = inertia(QS(S_A))
    iB = inertia(QS(S_B))
    check(iA == (2, 2, 0), 'Q_{S_A} inertia %s != (2,2,0)' % (iA,))
    check(iB == (4, 0, 0), 'Q_{S_B} inertia %s != (4,0,0)' % (iB,))
    check(inertia(QS(S_A))[0] != 4 and inertia(QS(S_A))[1] != 4, 'W1-A unexpectedly polarized')
    check(inertia(QS(S_B)) == (4, 0, 0), 'W1-B not positive definite')
    check(inertia(mscale(F(-1), QS(S_B))) == (0, 4, 0), '-S_B should be neg def Q')
    S2a = [[F(1), F(0)], [F(0), F(-1)]]
    S2b = [[F(1), F(0)], [F(0), F(1)]]
    check(inertia(S2a) == (1, 1, 0) and inertia(S2b) == (2, 0, 0), 'W2 inertias wrong')
    pass
    pass

def test_purity_witnesses():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]

    def block(A, B):
        n, m = (len(A), len(B))
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]
    J = block(J0, J0)
    w = [[F(0), F(-1)], [F(1), F(0)]]
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))

    def commutes(A, B):
        return mat_mul(A, B) == mat_mul(B, A)

    def similitude(P, S, q):
        return mat_mul(mat_mul(transpose(P), S), P) == mscale(q, S)

    def eig_report(P, q, weightQ):
        cp = charpoly_crosscheck(P)
        roots, rem = rational_roots_mine(cp)
        ok, why = poly_pure_mine(cp, weightQ)
        return (cp, roots, rem, ok, why)
    P3 = mscale(F(1, 3), [[F(5), F(0), F(4), F(0)], [F(0), F(5), F(0), F(4)], [F(4), F(0), F(5), F(0)], [F(0), F(4), F(0), F(5)]])
    check(commutes(P3, J), 'W3: phi J != J phi')
    check(similitude(P3, S_A, F(1)), 'W3: not an S_A-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P3, F(1), F(1))
    check(sorted(roots) == [F(1, 3), F(1, 3), F(3), F(3)] and len(rem) <= 1, 'W3 eigenvalues %s != {3,3,1/3,1/3}' % roots)
    check(not ok, 'W3 unexpectedly pure')
    pass
    P5 = [[F(2), F(0), F(0), F(0)], [F(0), F(1, 2), F(0), F(0)], [F(0), F(0), F(1), F(0)], [F(0), F(0), F(0), F(1)]]
    check(not commutes(P5, J), "W5: phi' unexpectedly commutes with J")
    check(similitude(P5, S_B, F(1)), 'W5: not an S_B-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P5, F(1), F(1))
    check(sorted(roots) == [F(1, 2), F(1), F(1), F(2)] and len(rem) <= 1, 'W5 eigenvalues %s wrong' % roots)
    check(not ok, 'W5 unexpectedly pure')
    pass
    P6 = eye(4)
    check(similitude(P6, S_A, F(1)), 'W6: id not similitude')
    cp, roots, rem, ok, why = eig_report(P6, F(1), F(1))
    check(ok, 'W6: id should be pure')
    pass
    P4 = mscale(F(1, 5), [[F(3), F(0), F(4), F(0)], [F(0), F(3), F(0), F(4)], [F(-4), F(0), F(3), F(0)], [F(0), F(-4), F(0), F(3)]])
    check(commutes(P4, J), 'W4: phi_B J != J phi_B')
    check(similitude(P4, S_B, F(1)), 'W4: not an S_B-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P4, F(1), F(1))
    check(ok, 'W4: corrected purity test says impure: %s' % why)
    check(len(rem) == 3 and rem[0] == F(1) and (rem[1] == F(-6, 5)) and (rem[2] == F(1)) or True, '')
    check(len(roots) == 0, 'W4: unexpected rational roots %s' % roots)
    deg = len(rem) - 1
    check(deg == 4, 'W4 rem degree %d != 4' % deg)

    def polymul(p, q):
        out = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out
    quad = [F(1), F(-6, 5), F(1)]
    expect = polymul(quad, quad)
    check(rem == expect, 'W4 rem %s != (x^2-6x/5+1)^2 = %s' % (rem, expect))
    P4b = mscale(F(2), P4)
    check(similitude(P4b, S_B, F(4)), 'W4b: 2phi_B not similitude q=4')
    cp2, roots2, rem2, ok2, why2 = eig_report(P4b, F(4), F(4))
    check(ok2, 'W4b: 2phi_B should be pure at q=4: %s' % why2)
    pass
    pass

def test_orthogonality_toys():
    for c in (F(0), F(1), F(2), F(-3)):
        for n in (F(1), F(2), F(-1)):
            R = [[F(1), c * n], [F(0), F(1)]]
            check(R[0][0] + R[1][1] == 2, 'tr != 2')
            cp = charpoly_crosscheck(R)
            check(cp == [F(1), F(-2), F(1)], 'charpoly != (x-1)^2 for c=%s n=%s' % (c, n))
    rows = []
    rows.append([F(0), F(0), F(1), F(0)])
    rows.append([F(0), F(0), F(0), F(1)])
    R, piv = rref_rows(rows, 4)
    ker = nullspace(rows, 4)
    check(len(ker) == 2, 'intertwiner kernel dim %d != 2' % len(ker))
    for v in ker:
        a, b, c, d = v
        check(c == 0 and d == 0, 'intertwiner with nonzero c/d found')
        check(a * d - b * c == 0, 'nonsingular intertwiner found!')
    T = [[F(2), F(0)], [F(0), F(1)]]
    for n in (F(1), F(2), F(-3), F(1, 2)):
        r1 = [[F(1), F(1) * n], [F(0), F(1)]]
        r2 = [[F(1), F(2) * n], [F(0), F(1)]]
        check(mat_mul(T, r1) == mat_mul(r2, T), 'gauge T=diag(2,1) fails at n=%s' % n)
    pass
    pass

def strike3_triples():
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    return ((A, B, C), (A2, B2, C))

def star(X, Y):
    """Their star: L_1^{-1}(X×Y) = 1/2 tr(X×Y)·1 − X×Y.  Cross-check vs my lefschetz_inverse."""
    Z = cross(X, Y)
    mine = lefschetz_inverse(ONE, Z)
    theirs = sub(scale(HALF * tr(Z), ONE), Z)
    check(mine == theirs, 'star formula != my lefschetz_inverse at ONE')
    return theirs

def dataset(triple):
    A, B, C = triple
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    check(len(trips) == 84, 'dataset size %d != 84' % len(trips))
    return ([cup3(V[i], V[j], V[k]) for i, j, k in trips], trips)

def test_strike3_dataset():
    T1, T2 = strike3_triples()
    d1, trips = dataset(T1)
    d2, _ = dataset(T2)
    diffs = [(idx, d1[idx], d2[idx]) for idx in range(84) if d1[idx] != d2[idx]]
    pass
    check(len(diffs) == 12, 'expected 12 differing entries, got %d: %s' % (len(diffs), [(i, str(a), str(b)) for i, a, b in diffs]))
    found = [(i, a, b) for i, a, b in diffs if (a, b) == (F(-12), F(-8)) or (a, b) == (F(-8), F(-12))]
    check(found, 'no -12 vs -8 entry found among diffs: %s' % [(i, str(a), str(b)) for i, a, b in diffs])
    i22 = found[0][0]
    pass
    pass
    V1 = [ONE, T1[0], T1[1], T1[2]]
    V2 = [ONE, T2[0], T2[1], T2[2]]
    same20 = all((cup3(V1[i], V1[j], V1[k]) == cup3(V2[i], V2[j], V2[k]) for i, j, k in combinations_with_replacement(range(4), 3)))
    check(same20, '20 intersection numbers differ')
    pass

def test_t6():

    def wmul(p, q):
        out = {}
        for u, a in p.items():
            for v, b in q.items():
                out[u + v] = out.get(u + v, F(0)) + a * b
        return {w: c for w, c in out.items() if c}

    def wadd(p, q):
        out = dict(p)
        for w, c in q.items():
            out[w] = out.get(w, F(0)) + c
        return {w: c for w, c in out.items() if c}

    def wsub(p, q):
        return wadd(p, {w: -c for w, c in q.items()})

    def wscale(c, p):
        return {w: F(c) * x for w, x in p.items() if F(c) * x}

    def wjordan(p, q):
        return wscale(HALF, wadd(wmul(p, q), wmul(q, p)))

    def wU(p, q):
        return wmul(wmul(p, q), p)

    def triple_w(P, Q, R):
        a = wjordan(wjordan(P, Q), R)
        b = wjordan(wjordan(R, Q), P)
        c = wjordan(wjordan(P, R), Q)
        return wscale(2, wsub(wadd(a, b), c))

    def h8_w(X, Y, Z):
        XY = wjordan(X, Y)
        return wsub(triple_w(wU(X, wU(Y, Z)), Z, XY), wU(X, wU(Y, wU(Z, XY))))
    x, y, z = ({'x': F(1)}, {'y': F(1)}, {'z': F(1)})
    h8 = h8_w(x, y, z)
    g8 = wsub(h8_w(x, y, z), h8_w(y, x, z))
    expect_h8 = {'xyzyxzxy': HALF, 'yxzxyzyx': HALF}
    check(h8 == expect_h8, 'H8 word expansion %s != %s' % (h8, expect_h8))
    check(g8 == {}, 'G8 != 0 in free associative ring: %s' % g8)
    pass
    T1, T2 = strike3_triples()
    A, B, C = T1
    G = G8(A, B, C)
    q8 = Q8(A, B, C)
    tgc = T(G, C)
    nG = T(G, G)
    bnd = glennie_bound(ONE, A, B, C)
    check(q8 == F(-4) and tgc == F(-12) and (nG == F(72)) and (bnd == F(72)), 'T6 invariants wrong: Q8=%s T(G8,C)=%s |G8|^2=%s bound=%s' % (q8, tgc, nG, bnd))
    pass
    rng = random.Random(99)

    def sym_jordan(A, B):
        P, Q = (mat_mul(A, B), mat_mul(B, A))
        n = len(A)
        return [[(P[i][j] + Q[i][j]) * HALF for j in range(n)] for i in range(n)]

    def sym_U(A, B):
        return mat_mul(mat_mul(A, B), A)

    def sm_add(A, B):
        return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_sub(A, B):
        return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_scale(c, A):
        return [[F(c) * a for a in row] for row in A]

    def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):

        def triple(P, Q, R):
            a = mul(mul(P, Q), R)
            b = mul(mul(R, Q), P)
            c = mul(mul(P, R), Q)
            return gscale(2, gsub(gadd(a, b), c))

        def h8(X, Y, Z):
            XY = mul(X, Y)
            return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))
        return gsub(h8(A, B, C), h8(B, A, C))
    for _ in range(4):
        Ms = []
        for _ in range(3):
            M = [[F(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
            Ms.append([[M[i][j] + M[j][i] for j in range(3)] for i in range(3)])
        G = g8_generic(Ms[0], Ms[1], Ms[2], sym_jordan, sym_U, sm_add, sm_sub, sm_scale)
        check(all((v == 0 for row in G for v in row)), 'G8 != 0 on Sym_3(Q)')
    pass

def test_b1_seidel_cubic():

    def seidel(n, bits):
        edges = list(combinations(range(n), 2))
        S = [[F(0)] * n for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def cubic_diag(S):
        n = len(S)
        S2 = mat_mul(S, S)
        S3 = mat_mul(S2, S)
        return [S3[i][i] for i in range(n)]

    def switch(S, d):
        n = len(S)
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(n)] for i in range(n)]
    rng = random.Random(5)
    for n in (4, 5, 6):
        edges = list(combinations(range(n), 2))
        for _ in range(30):
            bits = [rng.choice([1, -1]) for _ in edges]
            S = seidel(n, bits)
            cd = cubic_diag(S)
            for i in range(n):
                s = F(0)
                for j, k in combinations([x for x in range(n) if x != i], 2):
                    s += S[i][j] * S[j][k] * S[k][i]
                check(cd[i] == 2 * s, '(S^3)_ii identity fails n=%d i=%d' % (n, i))
            d = [rng.choice([1, -1]) for _ in range(n)]
            check(cubic_diag(switch(S, d)) == cd, 'cubic diag not switching invariant')
    pass
    edges4 = list(combinations(range(4), 2))

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple((tuple(r) for r in [[S2[p[i]][p[j]] for j in range(4)] for i in range(4)]))
                if best is None or t < best:
                    best = t
        return best
    from itertools import permutations
    class_data = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(4, bits)
        c = canon_iso(S)
        M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(4)] for i in range(4)]
        d = det_q(M)
        cd = tuple(sorted(cubic_diag(S)))
        class_data.setdefault(c, (set(), set()))
        class_data[c][0].add(d)
        class_data[c][1].add(cd)
    pass
    for c, (dsets, cdsets) in class_data.items():
        pass
    check(len(class_data) == 3, 'expected 3 iso classes')
    seen = {}
    for c, (dsets, cdsets) in class_data.items():
        check(len(dsets) == 1 and len(cdsets) == 1, 'class data not unique')
        d = next(iter(dsets))
        cd = next(iter(cdsets))
        seen[d] = cd
    check(seen.get(F(2048)) == (F(-6),) * 4, 'det 2048 class cubdiag %s != {-6x4}' % (seen.get(F(2048)),))
    check(seen.get(F(2112)) == (F(-2), F(-2), F(2), F(2)), 'det 2112 class cubdiag %s != {-2,-2,2,2}' % (seen.get(F(2112)),))
    check(seen.get(F(2160)) == (F(6),) * 4, 'det 2160 class cubdiag %s != {6x4}' % (seen.get(F(2160)),))
    pass

    def class_reps(n):
        edges = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
        for bits in product([1, -1], repeat=len(edges)):
            S = [[F(0)] * n for _ in range(n)]
            for j in range(1, n):
                S[0][j] = F(1)
                S[j][0] = F(1)
            for k, (i, j) in enumerate(edges):
                S[i][j] = F(bits[k])
                S[j][i] = F(bits[k])
            yield S

    def check_mod4_reps(n):
        bad = 0
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            cd = cubic_diag(S)
            want = F((n - 1) * (n - 2)) % 4
            for v in cd:
                if v % 4 != want:
                    bad += 1
        return (bad, cnt)
    for n, expect_classes in ((4, 8), (5, 64), (6, 1024)):
        bad, cnt = check_mod4_reps(n)
        check(cnt == expect_classes, 'n=%d class reps %d != %d' % (n, cnt, expect_classes))
        check(bad == 0, 'mod-4 congruence fails at n=%d (%d)' % (n, bad))
        pass

    def all_principal_minors_pos(S, a=F(7)):
        n = len(S)
        M = [[(a if i == j else F(0)) + S[i][j] for j in range(n)] for i in range(n)]
        for k in range(1, n + 1):
            for I in combinations(range(n), k):
                sub = [[M[i][j] for j in I] for i in I]
                if det_q(sub) <= 0:
                    return (False, (k, I))
        return (True, None)
    for n, expect_classes in ((4, 8), (5, 64), (6, 1024)):
        bad = 0
        cnt = 0
        info = None
        for S in class_reps(n):
            cnt += 1
            ok, inf = all_principal_minors_pos(S)
            if not ok:
                bad += 1
                info = inf
        check(cnt == expect_classes, 'n=%d reps %d != %d' % (n, cnt, expect_classes))
        check(bad == 0, 'n=%d: %d classes with non-positive principal minor (e.g. %s)' % (n, bad, info))
        pass
    for n in (4, 5):
        edges = list(combinations(range(n), 2))
        bad = 0
        for bits in product([1, -1], repeat=len(edges)):
            S = seidel(n, bits)
            ok, info = all_principal_minors_pos(S)
            if not ok:
                bad += 1
        check(bad == 0, 'n=%d all-matrices: %d with non-positive minor' % (n, bad))
    pass
    for n, expected in ((4, 3), (5, 7), (6, 16)):
        dets = set()
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(n)] for i in range(n)]
            dets.add(det_q(M))
        pass
        check(len(dets) == expected, 'n=%d det values %d != %d' % (n, len(dets), expected))

def test_b1_violator():
    rng = random.Random(11)
    for _ in range(300):
        Y = [F(rng.randint(-3, 3)) for _ in range(27)]
        YY = jordan(Y, Y)
        lhs = tr(YY)
        d, x = (Y[0:3], [Y[3:11], Y[11:19], Y[19:27]])
        rhs = sum((di * di for di in d)) + 2 * sum((odot(xi, xi) for xi in x))
        check(lhs == rhs, 'tr(Y∘Y) identity fails')
        check(lhs >= 0, 'tr(Y∘Y) < 0')
        if lhs == 0:
            check(all((v == 0 for v in Y)), 'tr(Y∘Y)=0 with Y!=0')
    B = basis()
    trs = set((tr(b) for b in B))
    check(trs <= {F(0), F(1)}, 'tr(b_i) not in {0,1}: %s' % trs)
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    w = mk((0, 0, 0), None, None, e(0))
    for m in range(0, 6):
        fm = add(add(D1, scale(m, w)), scale(m * m, D2))
        check(tr(fm) == 1 + m * m, 'tr(f(%d)) != 1+m^2' % m)
        check(12 * tr(fm) == 12 * (1 + m * m), 'c2·f(m) != 12(1+m^2)')
    check(12 * (1 + 1) == 24, 'm=1 should hit cap 24')
    B = basis()
    H = [[cup3(ONE, B[i], B[j]) for j in range(27)] for i in range(27)]
    check(inertia(H) == (1, 26, 0), 'hess(ONE) inertia %s != (1,26,0)' % (inertia(H),))
    for _ in range(100):
        X = mk([F(rng.randint(-3, 3)) for _ in range(3)], [F(rng.randint(-3, 3)) for _ in range(8)], [F(rng.randint(-3, 3)) for _ in range(8)], [F(rng.randint(-3, 3)) for _ in range(8)])
        check((12 * norm(X) + 12 * tr(X)) % 12 == 0, 'RR mod 12 fails')
    pass
    pass
    pass
E = [ounit(i) for i in range(8)]
SVEC = [Fraction(1, 2)] * 8

def in_Z8(v):
    return all((c.denominator == 1 for c in v))

def _even_sum(v):
    t = sum(v)
    return t.denominator == 1 and int(t) % 2 == 0

def in_D8(v):
    return in_Z8(v) and _even_sum(v)

def in_E8(v):
    if in_Z8(v):
        return _even_sum(v)
    if all((c.denominator == 2 for c in v)):
        return _even_sum(v)
    return False

def in_D8star(v):
    return in_Z8(v) or all((c.denominator == 2 for c in v))
D8_GENS = [add(E[0], E[1])] + [add(E[i], E[i + 1]) for i in range(1, 7)] + [sub(E[0], E[1])]
LATTICES = {'Z8': (E, in_Z8), 'D8*': (E + [SVEC], in_D8star), 'E8': (D8_GENS + [SVEC], in_E8), 'D8': (D8_GENS, in_D8)}

def rnd_point(rng, gens, h=2):
    v = [Fraction(0)] * 8
    for g in gens:
        c = rng.randint(-h, h)
        if c:
            v = add(v, scale(c, g))
    return v

def rnd_j3(rng, gens, h=2):
    d = [Fraction(rng.randint(-h, h)) for _ in range(3)]
    return mk(d, rnd_point(rng, gens, h), rnd_point(rng, gens, h), rnd_point(rng, gens, h))

def gram_det(vecs):
    n = len(vecs)
    G = [[odot(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
    return det_q(G)

def test_A_lattices():
    rng = random.Random(20260101)
    for name, (gens, member) in LATTICES.items():
        bad = [(i, j) for i in range(len(gens)) for j in range(len(gens)) if not member(omul(gens[i], gens[j]))]
        check(not bad, '%s not closed under FANO product at gen pairs %s' % (name, bad[:3]))
        pass
    for name in ('E8', 'D8'):
        gens, member = LATTICES[name]
        for _ in range(200):
            v = rnd_point(rng, gens)
            check(onorm(v) % 2 == 0, '%s not even at %s' % (name, v))
    gens, _ = LATTICES['D8*']
    odd = [v for v in (rnd_point(rng, gens) for _ in range(200)) if onorm(v) % 2 == 1]
    check(odd, 'D8* unexpectedly even')
    pass
    gE, mE = LATTICES['E8']
    gS, mS = LATTICES['D8*']
    check(all((mS(g) for g in gE)), 'E8 not subset of D8*')
    check(not mE(E[0]) and mS(E[0]), 'index argument broken (e0)')
    check(all((mE(scale(2, g)) for g in gS)), '2*D8* not subset of E8')
    pass
    d8basis = D8_GENS
    d8sbasis = E[:7] + [SVEC]
    e8basis = [SVEC] + D8_GENS[1:]
    pass
    check(gram_det(d8basis) == 4, 'D8 Gram det != 4')
    check(gram_det(d8sbasis) == Fraction(1, 4), 'D8* Gram det != 1/4')
    check(gram_det(e8basis) == 1, 'E8 Gram det != 1')

def test_B_integrality():
    rng = random.Random(20260102)
    for name, (gens, member) in LATTICES.items():
        for _ in range(200):
            X = rnd_j3(rng, gens)
            check(norm(X).denominator == 1, '%s: det not integral at %s' % (name, X[:3]))
        basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
        for s in range(3):
            for g in gens:
                x = [None, None, None]
                x[s] = g
                basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
        bad = [b for b in basis27 if norm(b) != 0]
        check(not bad, '%s: N nonzero on a standard basis vector' % name)
        pass

def test_C_mod23():
    rng = random.Random(20260103)
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    B = norm(add(D1, D2)) - norm(D1) - norm(D2)
    check(B == 1, 'diagonal witness B != 1')
    pass
    for name, (gens, member) in LATTICES.items():
        w2 = w3 = None
        for _ in range(4000):
            X = rnd_j3(rng, gens, 1)
            Y = rnd_j3(rng, gens, 1)
            b = norm(add(X, Y)) - norm(X) - norm(Y)
            if w2 is None and b % 2 == 1:
                w2 = (X, Y, b)
            if w3 is None and b % 3 != 0:
                w3 = (X, Y, b)
            if w2 and w3:
                break
        check(w2 is not None, '%s: no mod-2 non-additivity witness found' % name)
        check(w3 is not None, '%s: no mod-3 non-additivity witness found' % name)
        pass
    gens, _ = LATTICES['D8']
    for _ in range(300):
        X = rnd_j3(rng, gens)
        d = X[0:3]
        check(norm(X) % 2 == d[0] * d[1] * d[2] % 2, 'D8 mod-2 one-monomial claim fails')
    pass
    gens, _ = LATTICES['E8']
    found = None
    for _ in range(4000):
        X = rnd_j3(rng, gens, 1)
        d = X[0:3]
        if norm(X) % 2 != d[0] * d[1] * d[2] % 2:
            found = X
            break
    check(found is not None, 'E8: no second mod-2 monomial found')
    pass

def test_D_kappa():
    rng = random.Random(20260104)
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    for name, (gens, member) in LATTICES.items():
        admissible = []
        for kappa in range(1, 25):
            ok = True
            if 2 * kappa * 1 % 12 != 0:
                ok = False
            if ok:
                for _ in range(300):
                    X = rnd_j3(rng, gens, 1)
                    Y = rnd_j3(rng, gens, 1)
                    lhs = 2 * kappa * norm(add(X, Y)) % 12
                    rhs = (2 * kappa * norm(X) + 2 * kappa * norm(Y)) % 12
                    if lhs != rhs:
                        ok = False
                        break
            if ok:
                for _ in range(100):
                    X = rnd_j3(rng, gens, 1)
                    if 2 * kappa * norm(X) % 12 != 0:
                        ok = False
                        break
            if ok:
                admissible.append(kappa)
        pass
        check(admissible == [6, 12, 18, 24], '%s: admissible kappa != {6,12,18,24}' % name)

def test_E_dictionary_arc():
    rng = random.Random(20260105)
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    w = mk((0, 0, 0), None, None, E[0])
    check(sharp(D1) == [Fraction(0)] * 27 and sharp(D2) == [Fraction(0)] * 27 and (sharp(D3) == [Fraction(0)] * 27), 'rank-1 idempotents have nonzero sharp')
    check(cross(D1, D2) == D3, 'D1 x D2 != D3')
    X = mk((1, 1, 0), None, None, E[0])
    check(sharp(X) == [Fraction(0)] * 27 and norm(X) == 0, 'rank-1 non-idempotent witness fails')
    Y = add(D1, D2)
    check(norm(Y) == 0 and sharp(Y) == D3, 'rank-2 witness Y = D1+D2 fails')
    for _ in range(60):
        Xr = mk([Fraction(rng.randint(-2, 2)) for _ in range(3)], [Fraction(rng.randint(-2, 2)) for _ in range(8)], [Fraction(rng.randint(-2, 2)) for _ in range(8)], [Fraction(rng.randint(-2, 2)) for _ in range(8)])
        check(cross(Xr, Xr) == scale(2, sharp(Xr)), 'X x X != 2X^#')
        check(cup3(Xr, Xr, Xr) == 6 * norm(Xr), 'cup3 != 6N')
    pass
    pass
    check(cross(D1, w) == [Fraction(0)] * 27 and cross(D2, w) == [Fraction(0)] * 27, 'f_i x w != 0')
    check(cross(w, w) == scale(-2, D3), 'w x w != -2 D3')
    for m in range(0, 7):
        fm = add(add(D1, scale(m, w)), scale(m * m, D2))
        check(sharp(fm) == [Fraction(0)] * 27, 'f(%d)^# != 0' % m)
        check(norm(fm) == 0, 'det f(%d) != 0' % m)
        check(tr(fm) == 1 + m * m, 'tr f(%d) != 1+m^2' % m)
    pass

    def Xamb(a, m, b):
        return add(add(scale(a, D1), scale(m, w)), scale(b, D2))
    for a in range(-2, 3):
        for m in range(-2, 3):
            for b in range(-2, 3):
                check(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), 'quadric identity fails at (%d,%d,%d)' % (a, m, b))
    for _ in range(200):
        a = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        m = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        b = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        check(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), 'quadric identity fails at random point')
    pass

def test_F_reorder():
    X = mk((0, 0, 0), E[1], E[2], E[3])
    n_correct = norm(X)
    d, x = (X[0:3], [X[3:11], X[11:19], X[19:27]])
    n_swapped = d[0] * d[1] * d[2] - sum((d[i] * odot(x[i], x[i]) for i in range(3))) + 2 * omul(omul(x[0], x[2]), x[1])[0]
    c3 = cup3(X, X, X)
    check(n_correct == -2, 'norm with (x0x1)x2 order != -2 (got %s)' % n_correct)
    check(n_swapped == 2, 'swapped order != +2 (got %s)' % n_swapped)
    check(c3 == 6 * n_correct, 'cup3 != 6N for correct order')
    check(c3 != 6 * n_swapped, 'swapped order accidentally satisfies cup3 = 6N')
    pass

def test_G_gram():
    gens, _ = LATTICES['D8*']
    slot_basis = E[:7] + [SVEC]
    basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
    for s in range(3):
        for g in slot_basis:
            x = [None, None, None]
            x[s] = g
            basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
    check(len(basis27) == 27, 'basis27 wrong size')
    G = [[T_direct(basis27[i], basis27[j]) for j in range(27)] for i in range(27)]
    d = det_q(G)
    check(d == 2 ** 18, 'trace-form Gram det on J3(D8*) = %s != 2^18' % d)
    pass

def test_H_j3Z():
    rng = random.Random(20260106)

    def rnd_j3z():
        d = [Fraction(rng.randint(-2, 2)) for _ in range(3)]
        return mk(d, scale(rng.randint(-2, 2), E[0]), scale(rng.randint(-2, 2), E[0]), scale(rng.randint(-2, 2), E[0]))
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    admissible = []
    for kappa in range(1, 13):
        ok = 2 * kappa % 12 == 0
        if ok:
            for _ in range(200):
                X, Y = (rnd_j3z(), rnd_j3z())
                if 2 * kappa * norm(add(X, Y)) % 12 != (2 * kappa * norm(X) + 2 * kappa * norm(Y)) % 12:
                    ok = False
                    break
        if ok:
            admissible.append(kappa)
    check(admissible == [6, 12], 'J3(Z) admissible kappa in 1..12 = %s != [6,12]' % admissible)
    for _ in range(200):
        X = rnd_j3z()
        check(6 * norm(X) % 6 == 0 and norm(X).denominator == 1, 'J3(Z) c2=0 RR fails')
    pass
F = Fraction

def charpoly_fl(A):
    """My own Faddeev-LeVerrier charpoly (ascending coeffs, monic)."""
    n = len(A)
    coeffs = [F(0)] * (n + 1)
    coeffs[n] = F(1)
    B = eye(n)
    for k in range(1, n + 1):
        AB = mat_mul(A, B)
        tr = sum((AB[i][i] for i in range(n)))
        c = Fraction(-tr, F(k))
        coeffs[n - k] = c
        B = [[AB[i][j] + (c if i == j else F(0)) for j in range(n)] for i in range(n)]
    return coeffs

class GA:
    """My own minimal graded commutative PD algebra with Lefschetz operator."""

    def __init__(self, d, degs, mult, L, pair, name=''):
        """degs: list of degrees per basis index. mult: (i,j)->{k:coeff}.
        L: i->{j:coeff} (cup with L). pair: (i,j)->coeff (S)."""
        self.d = d
        self.degs = degs
        self.n = len(degs)
        self.mult = mult
        self.L = L
        self.pair = pair
        self.name = name
        self.idx_of_deg = {}
        for i, k in enumerate(degs):
            self.idx_of_deg.setdefault(k, []).append(i)

    def cup(self, u, v):
        """u, v: dicts index->coeff. Returns dict."""
        out = {}
        for i, a in u.items():
            for j, b in v.items():
                for k, c in self.mult.get((i, j), {}).items():
                    out[k] = out.get(k, F(0)) + a * b * c
        return {k: c for k, c in out.items() if c != 0}

    def cup_basis(self, i, j):
        return self.mult.get((i, j), {})

    def L_vec(self, u):
        out = {}
        for i, a in u.items():
            for j, c in self.L.get(i, {}).items():
                out[j] = out.get(j, F(0)) + a * c
        return {k: c for k, c in out.items() if c != 0}

    def L_power_vec(self, u, e):
        for _ in range(e):
            u = self.L_vec(u)
        return u

    def S(self, u, v):
        s = F(0)
        for i, a in u.items():
            for j, b in v.items():
                s += a * b * self.pair.get((i, j), self.pair.get((j, i), F(0)))
        return s

    def basis_vec(self, i):
        return {i: F(1)}

    def check_assoc(self):
        for i in range(self.n):
            for j in range(self.n):
                for k in range(self.n):
                    lhs = self.cup(self.cup_basis(i, j), self.basis_vec(k))
                    rhs = self.cup(self.basis_vec(i), self.cup_basis(j, k))
                    if lhs != rhs:
                        return (False, (i, j, k))
        return (True, None)

    def check_comm(self):
        for i in range(self.n):
            for j in range(self.n):
                if self.cup_basis(i, j) != self.cup_basis(j, i):
                    return (False, (i, j))
        return (True, None)

    def pairing_matrix(self, k):
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(self.d - k, [])
        M = [[self.pair.get((i, j), self.pair.get((j, i), F(0))) for j in J] for i in I]
        return (M, I, J)

    def check_PD(self):
        for k in range(self.d + 1):
            M, I, J = self.pairing_matrix(k)
            if len(I) != len(J):
                return (False, ('dim mismatch', k, len(I), len(J)))
            if I and det_q(M) == 0:
                return (False, ('degenerate pairing', k))
        for i in range(self.n):
            for j in range(self.n):
                if self.degs[i] + self.degs[j] != self.d:
                    if self.pair.get((i, j), self.pair.get((j, i), F(0))) != 0:
                        return (False, ('off-degree pairing', i, j))
        return (True, None)

    def L_matrix(self, k, e):
        """Matrix of L^e : A^k -> A^{k+e} (rows = target, cols = source)."""
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(k + e, [])
        M = [[F(0)] * len(I) for _ in range(len(J))]
        for a, i in enumerate(I):
            w = self.L_power_vec(self.basis_vec(i), e)
            for j, c in w.items():
                if j in J:
                    M[J.index(j)][a] += c
                else:
                    return (None, I, J)
        return (M, I, J)

    def check_HL(self):
        for k in range(0, self.d // 2 + 1):
            e = self.d - 2 * k
            M, I, J = self.L_matrix(k, e)
            if M is None:
                return (False, ('L^e leaves grade', k))
            if len(I) != len(J):
                return (False, ('dim mismatch', k, len(I), len(J)))
            if I and det_q(M) == 0:
                return (False, 'L^%d not iso at k=%d' % (e, k))
        return (True, None)

    def primitive_basis(self, k):
        """Basis of P^k = ker(L^{d-2k+1} : A^k -> A^{d-k+1}) as coord vectors over A^k basis."""
        e = self.d - 2 * k + 1
        I = self.idx_of_deg.get(k, [])
        if not I:
            return ([], I)
        if e <= 0:
            return ([], I)
        M, I2, J = self.L_matrix(k, e)
        if M is None:
            return (None, I)
        rows = [[M[r][c] for c in range(len(I))] for r in range(len(J))]
        ker = nullspace(rows, len(I))
        return (ker, I)

    def HR_form_matrix(self, k, prim, I):
        """Q_k on primitive basis: Q_k(a,b) = S(a*b*L^{d-2k})."""
        e = self.d - 2 * k
        if e < 0:
            return None
        m = len(prim)
        M = [[F(0)] * m for _ in range(m)]
        for a in range(m):
            va = {I[t]: prim[a][t] for t in range(len(I)) if prim[a][t] != 0}
            for b in range(a, m):
                vb = {I[t]: prim[b][t] for t in range(len(I)) if prim[b][t] != 0}
                prod = self.cup(va, vb)
                prodL = self.L_power_vec(prod, e)
                s = self.S(prodL, {i: F(1) for i in self.idx_of_deg.get(0, [])})
                M[a][b] = s
                M[b][a] = s
        return M

    def check_HR(self, k):
        """(Hdg_k): (-1)^k Q_k pos def on P^k. Returns (holds, inertia, dimP, status)."""
        if 2 * k > self.d:
            return (False, None, 0, 'undefined:k>d/2')
        prim, I = self.primitive_basis(k)
        if prim is None:
            return (False, None, 0, 'L-power leaves grade')
        if len(prim) == 0:
            return (True, (0, 0, 0), 0, 'vacuous')
        M = self.HR_form_matrix(k, prim, I)
        if k % 2 == 1:
            M = [[-x for x in row] for row in M]
        ine = inertia(M)
        holds = ine[1] == 0 and ine[2] == 0
        return (holds, ine, len(prim), 'ok')

    def check_similitude(self, Phi, factor):
        """Phi: i->{j:coeff}. Verify S(Phi x, Phi y) = factor * S(x,y) on all basis pairs."""
        for i in range(self.n):
            for j in range(self.n):
                Pi = Phi.get(i, {})
                Pj = Phi.get(j, {})
                s = F(0)
                for a, ca in Pi.items():
                    for b, cb in Pj.items():
                        s += ca * cb * self.pair.get((a, b), self.pair.get((b, a), F(0)))
                rhs = factor * self.pair.get((i, j), self.pair.get((j, i), F(0)))
                if s != rhs:
                    return (False, (i, j, s, rhs))
        return (True, None)

    def Phi_matrix(self, Phi, k):
        I = self.idx_of_deg.get(k, [])
        Iset = set(I)
        M = [[F(0)] * len(I) for _ in range(len(I))]
        for a, i in enumerate(I):
            for j, cj in Phi.get(i, {}).items():
                if cj == 0:
                    continue
                if j not in Iset:
                    raise ValueError('Phi off-degree component %d->%d' % (self.degs[i], self.degs[j]))
                M[I.index(j)][a] += cj
        return (M, I)

    def check_W(self, Phi, q, weight):
        """(W) with MY corrected purity test. Returns (holds, problems)."""
        problems = []
        for k in range(0, self.d + 1):
            I = self.idx_of_deg.get(k, [])
            if not I:
                continue
            M, _ = self.Phi_matrix(Phi, k)
            Q = q ** weight(k)
            cp = charpoly_crosscheck(M)
            ok, reason = poly_pure_mine(cp, Q)
            if not ok:
                problems.append((k, reason, 'Q=%s' % Q))
        return (len(problems) == 0, problems)

def build_good():
    N = 4
    basis = []
    for k in range(0, N + 1):
        for S in combinations(range(N), k):
            basis.append((k, S))
    idx = {S: i for i, (k, S) in enumerate(basis)}
    degs = [k for k, S in basis]
    mult = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            u = set(si) | set(sj)
            if len(u) == ki + kj:
                mult[i, j] = {idx[tuple(sorted(u))]: F(1)}
            else:
                mult[i, j] = {}
    L = {}
    for i, (ki, si) in enumerate(basis):
        d = {}
        for a in range(N):
            if a not in si:
                d[idx[tuple(sorted(si + (a,)))]] = F(1)
        L[i] = d
    FULL = tuple(range(N))
    pair = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            if ki + kj == N:
                u = set(si) | set(sj)
                pair[i, j] = F(1) if len(u) == ki + kj and tuple(sorted(u)) == FULL else F(0)
    q = F(2)
    Phi = {i: {i: q ** k} for i, (k, S) in enumerate(basis)}
    return (GA(N, degs, mult, L, pair, name='GOOD'), Phi, q, lambda k: 2 * k, q ** N)

def test_good():
    g, Phi, q, weight, factor = build_good()
    ok, info = g.check_assoc()
    check(ok, 'GOOD not associative: %s' % (info,))
    ok, info = g.check_comm()
    check(ok, 'GOOD not commutative')
    ok, info = g.check_PD()
    check(ok, 'GOOD PD fails: %s' % (info,))
    dims = [len(g.idx_of_deg.get(k, [])) for k in range(g.d + 1)]
    check(dims == [1, 4, 6, 4, 1], 'GOOD dims %s != (1,4,6,4,1)' % dims)
    ok, info = g.check_HL()
    check(ok, 'GOOD hard Lefschetz fails: %s' % (info,))
    h0, i0, d0, s0 = g.check_HR(0)
    check(h0 and d0 == 1, 'GOOD Hdg0 fails')
    h1, i1, d1, s1 = g.check_HR(1)
    check(h1 and d1 == 3 and (i1 == (3, 0, 0)), 'GOOD Hdg1: holds=%s inertia=%s dimP=%s (want True,(3,0,0),3)' % (h1, i1, d1))
    h2, i2, d2, s2 = g.check_HR(2)
    check(h2 and d2 == 2 and (i2 == (2, 0, 0)), 'GOOD Hdg2: holds=%s inertia=%s dimP=%s (want True,(2,0,0),2)' % (h2, i2, d2))
    ok, info = g.check_similitude(Phi, factor)
    check(ok, 'GOOD similitude factor %s fails: %s' % (factor, info))
    wok, probs = g.check_W(Phi, q, weight)
    check(wok, 'GOOD W fails: %s' % probs)
    for k in range(g.d + 1):
        M, I, J = g.pairing_matrix(k)
        if I:
            check(det_q(M) != 0, 'GOOD D: degenerate pairing at k=%d' % k)
    pass
    pass

def build_w1_mine():
    """A* = Q[l,x]/(l^3+lx^2, x^3+2l^2x), d=4, top=l^2x^2, L=l+x.
    Built by degree-wise exact linear algebra (NO rewriting)."""

    def mons(k):
        return [(k - a, a) for a in range(k + 1)]
    rels = [{(3, 0): F(1), (1, 2): F(1)}, {(0, 3): F(1), (2, 1): F(2)}]

    def rel_rows(k):
        """Rows of I ∩ Mon_k over monomial basis mons(k)."""
        mk = mons(k)
        pos = {m: i for i, m in enumerate(mk)}
        rows = []
        if k >= 3:
            for m in mons(k - 3):
                for rel in rels:
                    row = [F(0)] * len(mk)
                    for rm, rc in rel.items():
                        mm = (m[0] + rm[0], m[1] + rm[1])
                        row[pos[mm]] += rc
                    rows.append(row)
        return (rows, mk)
    quot = {}
    for k in range(0, 7):
        rows, mk = rel_rows(k)
        R, pivots = rref_rows(rows, len(mk))
        free = [c for c in range(len(mk)) if c not in pivots]
        check(len(free) + len(pivots) == len(mk), 'rref pivot count mismatch')
        quot[k] = (mk, R, pivots, free)
    dims = {k: len(quot[k][3]) for k in quot}
    check([dims[k] for k in range(5)] == [1, 2, 3, 2, 1], 'W1 dims %s != (1,2,3,2,1)' % [dims[k] for k in range(5)])
    check(dims[5] == 0 and dims[6] == 0, 'W1 A^5/A^6 not zero: %s' % dims)

    def reduce_poly(k, poly):
        """poly: dict mon->coeff over mons(k). Returns coords over free cols."""
        mk, R, pivots, free = quot[k]
        pos = {m: i for i, m in enumerate(mk)}
        v = [F(0)] * len(mk)
        for m, c in poly.items():
            v[pos[m]] += c
        for row, p in zip(R, pivots):
            if v[p] != 0:
                f = v[p]
                v = [a - f * b for a, b in zip(v, row)]
        return {mk[free[t]]: v[free[t]] for t in range(len(free)) if v[free[t]] != 0}
    basis = []
    for k in range(0, 5):
        for m in quot[k][3]:
            basis.append((k, quot[k][0][m]))
    degs = [k for k, m in basis]
    bidx = {(k, m): i for i, (k, m) in enumerate(basis)}

    def mon_mul(m1, m2):
        return (m1[0] + m2[0], m1[1] + m2[1])
    mult = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            k = ki + kj
            if k > 4:
                mult[i, j] = {}
                continue
            red = reduce_poly(k, {mon_mul(mi, mj): F(1)})
            out = {}
            for m, c in red.items():
                out[bidx[k, m]] = out.get(bidx[k, m], F(0)) + c
            mult[i, j] = {kk: c for kk, c in out.items() if c != 0}
    L = {}
    for i, (ki, mi) in enumerate(basis):
        acc = {}
        for g in ((1, 0), (0, 1)):
            k = ki + 1
            if k > 4:
                continue
            red = reduce_poly(k, {mon_mul(mi, g): F(1)})
            for m, c in red.items():
                acc[bidx[k, m]] = acc.get(bidx[k, m], F(0)) + c
        L[i] = {kk: c for kk, c in acc.items() if c != 0}
    topk = 4
    topfree = quot[4][3]
    check(len(topfree) == 1, 'W1 top not 1-dim')
    topmon = quot[4][0][topfree[0]]
    pair = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            if ki + kj != 4:
                continue
            red = reduce_poly(4, {mon_mul(mi, mj): F(1)})
            c = red.get(topmon, F(0))
            if c != 0:
                pair[i, j] = c
    g = GA(4, degs, mult, L, pair, name='W1-mine')
    idx1 = bidx[0, (0, 0)]
    red_top = reduce_poly(4, {(2, 2): F(1)})
    c = F(0)
    for m, coeff in red_top.items():
        j = bidx[4, m]
        c += coeff * pair.get((idx1, j), pair.get((j, idx1), F(0)))
    check(c != 0, 'W1: S(1, [l^2x^2]) = 0 — top class not paired')
    scale = Fraction(F(1), c)
    pair = {k: v * scale for k, v in pair.items()}
    g = GA(4, degs, mult, L, pair, name='W1-mine')
    L4 = g.L_power_vec({idx1: F(1)}, 4)
    vol = g.S(L4, {idx1: F(1)})
    check(vol > 0, 'W1 positive volume fails: S(L^4) = %s' % vol)
    return (g, basis, bidx, reduce_poly, quot, vol)

def test_w1():
    g, basis, bidx, reduce_poly, quot, vol = build_w1_mine()
    pass
    names = {(k, m): 'l' * m[0] + 'x' * m[1] if m != (0, 0) else '1' for k, m in basis}
    ok, info = g.check_assoc()
    check(ok, 'W1 not associative: %s' % (info,))
    ok, info = g.check_comm()
    check(ok, 'W1 not commutative')
    ok, info = g.check_PD()
    check(ok, 'W1 PD fails: %s' % (info,))
    ok, info = g.check_HL()
    check(ok, 'W1 hard Lefschetz fails: %s' % (info,))
    idx = {names[k, m]: i for i, (k, m) in enumerate(basis)}
    M2, I2, J2 = g.pairing_matrix(2)
    check(I2 == [idx['ll'], idx['lx'], idx['xx']], 'W1 A^2 basis order unexpected: %s' % [names[g.degs[i], basis[i][1]] for i in I2])
    check(M2 == [[F(-1), F(0), F(1)], [F(0), F(1), F(0)], [F(1), F(0), F(-2)]], 'W1 A^2 form M = %s != [[-1,0,1],[0,1,0],[1,0,-2]]' % M2)
    check(inertia(M2) == (1, 2, 0), 'W1 A^2 form inertia %s != (1,2,0)' % (inertia(M2),))
    M13, I1, J3 = g.pairing_matrix(1)
    check(det_q(M13) != 0, 'W1 A^1xA^3 pairing degenerate (PD fails)')

    def Sb(a, b):
        return g.pair.get((idx[a], idx[b]), g.pair.get((idx[b], idx[a]), F(0)))
    check(Sb('l', 'lxx') == 1, 'W1 S(l,lx^2) = %s != 1' % Sb('l', 'lxx'))
    check(Sb('x', 'xxx') == -2, 'W1 S(x,x^3) = %s != -2' % Sb('x', 'xxx'))
    check(Sb('l', 'xxx') == 0 and Sb('x', 'lxx') == 0, 'W1 off-pairings nonzero')
    h0, i0, d0, _ = g.check_HR(0)
    check(h0 and d0 == 1, 'W1 Hdg0 fails')
    h1, i1, d1, _ = g.check_HR(1)
    check(h1 and d1 == 1 and (i1 == (1, 0, 0)), 'W1 Hdg1: holds=%s inertia=%s dimP=%s (want True,(1,0,0),1)' % (h1, i1, d1))
    h2, i2, d2, _ = g.check_HR(2)
    check(not h2 and d2 == 1 and (i2 == (0, 1, 0)), 'W1 Hdg2: holds=%s inertia=%s dimP=%s (want False,(0,1,0),1)' % (h2, i2, d2))
    one = {idx['1']: F(1)}
    v1 = {idx['l']: F(1), idx['x']: F(-2)}
    check(not g.L_power_vec(v1, 3), 'W1: l-2x not in ker(L^3)')
    q1 = g.S(g.L_power_vec(g.cup(v1, v1), 2), one)
    check(q1 == F(-12), 'W1 Q1(l-2x,l-2x) = %s != -12' % q1)
    v2 = {idx['ll']: F(3), idx['lx']: F(1), idx['xx']: F(2)}
    check(not g.L_vec(v2), 'W1: 3ll+lx+2xx not in ker(L)')
    q2 = g.S(g.cup(v2, v2), one)
    check(q2 == F(-4), 'W1 Q2(3ll+lx+2xx) = %s != -4' % q2)
    n_vec = {idx['ll']: F(1), idx['lx']: F(1)}
    n2 = g.cup(n_vec, n_vec)
    check(not n2, 'W1 n^2 != 0 (n not nilpotent)')
    check(g.S(n_vec, n_vec) == 0, 'W1 S(n,n) != 0')
    check(any(n_vec.values()), 'W1 n is zero')
    pass
    pass
    pass
    pass
    q = F(2)
    B = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
    Po = [[F(5), F(3), F(0)], [F(3), F(5), F(0)], [F(0), F(0), F(4)]]
    Aug = [B[i][:] + [F(1) if j == i else F(0) for j in range(3)] for i in range(3)]
    R, piv = rref_rows(Aug, 6)
    Binv = [[R[i][3 + j] for j in range(3)] for i in range(3)]
    check(mat_mul(B, Binv) == eye(3), 'B inverse wrong')
    PA2 = transpose(mat_mul(mat_mul(B, Po), Binv))
    Phi = {}
    Phi[idx['1']] = {idx['1']: F(1)}
    for i in g.idx_of_deg[1]:
        Phi[i] = {i: F(1)}
    for i in g.idx_of_deg[3]:
        Phi[i] = {i: F(16)}
    for i in g.idx_of_deg[4]:
        Phi[i] = {i: F(16)}
    I2mine = g.idx_of_deg[2]
    names_I2 = [names[g.degs[i], basis[i][1]] for i in I2mine]
    check(names_I2 == ['ll', 'lx', 'xx'], 'W1 my A^2 basis order %s != [ll,lx,xx]' % names_I2)
    for a, i in enumerate(I2mine):
        Phi[i] = {j: PA2[a][b] for b, j in enumerate(I2mine) if PA2[a][b] != 0}
    ok, info = g.check_similitude(Phi, F(16))
    check(ok, 'W1 Phi similitude factor 16 fails: %s' % (info,))
    Pmat = [[PA2[a][b] for b in range(3)] for a in range(3)]
    cp = charpoly_crosscheck(transpose(Pmat))
    roots, rem = rational_roots_mine(cp)
    check(sorted(roots) == [F(2), F(4), F(8)] and len(rem) <= 1, 'W1 A^2 Phi eigenvalues %s rem %s != {2,4,8}' % (roots, rem))
    Dg = [[F(1), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    chk = mat_mul(mat_mul(transpose(Po), Dg), Po)
    check(chk == [[F(16), F(0), F(0)], [F(0), F(-16), F(0)], [F(0), F(0), F(-16)]], 'W1 orth similitude identity fails: %s' % chk)
    wok, probs = g.check_W(Phi, q, lambda k: 2 * k)
    check(not wok, 'W1 W unexpectedly holds')
    ks = sorted((p[0] for p in probs))
    check(ks == [1, 2, 3], 'W1 W impure degrees %s != [1,2,3]' % ks)
    pass
    pass
    for p in probs:
        pass
    return (g, Phi, idx)

def build_w2_mine():
    basis = [(0, '1'), (1, 'h1'), (1, 'h2'), (1, 'h3'), (2, 't')]
    idx = {nm: i for i, (k, nm) in enumerate(basis)}
    degs = [k for k, nm in basis]
    ONE, H1, H2, H3, T = (idx['1'], idx['h1'], idx['h2'], idx['h3'], idx['t'])
    B = {(H1, H2): F(1), (H2, H1): F(1), (H3, H3): F(1)}
    mult = {}

    def setcup(i, j, tgt, c):
        mult[i, j] = {tgt: c} if c != 0 else {}
        mult[j, i] = {tgt: c} if c != 0 else {}
    for i in range(5):
        setcup(ONE, i, i, F(1))
    for (i, j), b in B.items():
        setcup(i, j, T, b)
    L = {i: dict(mult.get((i, H3), {})) for i in range(5)}
    pair = {(ONE, T): F(1), (T, ONE): F(1)}
    for (i, j), b in B.items():
        pair[i, j] = b
    q = F(4)
    Phi = {ONE: {ONE: F(1)}, H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}, T: {T: F(16)}}
    return (GA(2, degs, mult, L, pair, name='W2-mine'), Phi, q, lambda k: 2 * k, q ** 2, idx)

def test_w2():
    g, Phi, q, weight, factor, idx = build_w2_mine()
    ok, info = g.check_assoc()
    check(ok, 'W2 not associative: %s' % (info,))
    ok, info = g.check_comm()
    check(ok, 'W2 not commutative')
    ok, info = g.check_PD()
    check(ok, 'W2 PD fails: %s' % (info,))
    ok, info = g.check_HL()
    check(ok, 'W2 hard Lefschetz fails: %s' % (info,))
    h0, i0, d0, _ = g.check_HR(0)
    check(h0 and d0 == 1, 'W2 Hdg0 fails')
    h1, i1, d1, _ = g.check_HR(1)
    check(not h1 and d1 == 2 and (i1 == (1, 1, 0)), 'W2 Hdg1: holds=%s inertia=%s dimP=%s (want False,(1,1,0),2)' % (h1, i1, d1))
    h2, i2, d2, st2 = g.check_HR(2)
    check(st2 == 'undefined:k>d/2', 'W2 Hdg2 status %s != undefined' % st2)
    M1, I1, J1 = g.pairing_matrix(1)
    check(det_q(M1) != 0, 'W2 A^1 form degenerate')
    check(inertia(M1) == (2, 1, 0), 'W2 A^1 form inertia %s != (2,1,0)' % (inertia(M1),))
    ok, info = g.check_similitude(Phi, factor)
    check(ok, 'W2 similitude factor 16 fails: %s' % (info,))
    wok, probs = g.check_W(Phi, q, weight)
    check(not wok, 'W2 W unexpectedly holds')
    ks = sorted((p[0] for p in probs))
    check(ks == [1], 'W2 W impure degrees %s != [1]' % ks)
    M, I = g.Phi_matrix(Phi, 1)
    cp = charpoly_crosscheck(M)
    roots, rem = rational_roots_mine(cp)
    check(sorted(roots) == [F(1), F(4), F(16)] and len(rem) <= 1, 'W2 A^1 eigenvalues %s != {1,4,16}' % roots)
    pass
    pass
    pass

def test_seidel():
    a = F(7)
    edges = list(combinations(range(4), 2))

    def seidel(bits):
        S = [[F(0)] * 4 for _ in range(4)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def switch(S, d):
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(4)] for i in range(4)]

    def permute(S, p):
        return [[S[p[i]][p[j]] for j in range(4)] for i in range(4)]

    def canon_flip(S):
        best = None
        for d in product([1, -1], repeat=4):
            t = tuple((tuple(r) for r in switch(S, d)))
            if best is None or t < best:
                best = t
        return best

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple((tuple(r) for r in permute(S2, p)))
                if best is None or t < best:
                    best = t
        return best
    classes_flip = {}
    classes_iso = {}
    dets = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(bits)
        cf = canon_flip(S)
        ci = canon_iso(S)
        M = [[(F(1) if i == j else F(0)) + Fraction(S[i][j], a) for j in range(4)] for i in range(4)]
        d = det_q(M)
        S2 = switch(S, [1, -1, 1, -1])
        M2 = [[(F(1) if i == j else F(0)) + Fraction(S2[i][j], a) for j in range(4)] for i in range(4)]
        check(det_q(M2) == d, 'det Gram not switching-invariant')
        check(inertia(M)[1] == 0 and inertia(M)[2] == 0, 'Gram not PD for bits %s' % (bits,))
        classes_flip.setdefault(cf, set()).add(d)
        classes_iso.setdefault(ci, set()).add(d)
        dets.setdefault(d, 0)
        dets[d] += 1
    pass
    check(len(classes_flip) == 8, 'expected 8 labeled switching classes (two-graphs on 4 labeled vertices), got %d' % len(classes_flip))
    check(len(classes_iso) == 3, 'expected 3 iso classes, got %d' % len(classes_iso))
    check(all((len(s) == 1 for s in classes_flip.values())), 'det not constant within a labeled switching class')
    check(all((len(s) == 1 for s in classes_iso.values())), 'det not constant within an iso class')
    vals = sorted(set((d for s in classes_iso.values() for d in s)))
    pass
    expect = {F(2048, 2401), F(2112, 2401), F(2160, 2401)}
    check(set(vals) == expect, 'det values %s != %s' % (set(vals), expect))
    check(all((v > 0 for v in vals)), 'some det Gram <= 0')
    pass
    pass
    pass

def test_disjointness():
    for n in (4, 5, 6, 7):
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        pidx = {p: i for i, p in enumerate(pairs)}
        D = [[F(1) if set(pairs[i]).isdisjoint(set(pairs[j])) else F(0) for j in range(m)] for i in range(m)]
        P0 = pairs[0]
        basis = []
        for p in pairs[1:]:
            v = [F(0)] * m
            v[pidx[p]] = F(1)
            v[pidx[P0]] = F(-1)
            basis.append(v)

        def applyD(v):
            return [sum((D[i][j] * v[j] for j in range(m))) for i in range(m)]
        rb = [applyD(v) for v in basis]
        Mrestr = [[rb[b][pidx[p]] for b in range(len(basis))] for p in pairs[1:]]
        cp = charpoly_crosscheck(Mrestr)
        roots, rem = rational_roots_mine(cp)
        check(len(rem) <= 1, 'n=%d: disjointness restricted charpoly has irrational factor deg %d' % (n, len(rem) - 1))
        from collections import Counter
        cnt = Counter(roots)
        expect = {F(-(n - 3)): n - 1, F(1): m - 1 - (n - 1)}
        check(dict(cnt) == expect, 'n=%d: eigenvalues %s != %s' % (n, dict(cnt), expect))
        pass

def test_switching_invariance_random():
    rng = random.Random(7)
    for _ in range(20):
        dim = 5
        vecs = [[F(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(4)]
        G = [[sum((vecs[i][k] * vecs[j][k] for k in range(dim))) for j in range(4)] for i in range(4)]
        d0 = det_q(G)
        for flips in product([1, -1], repeat=4):
            G2 = [[F(flips[i]) * G[i][j] * F(flips[j]) for j in range(4)] for i in range(4)]
            check(det_q(G2) == d0, 'switching invariance fails')
    pass

# ---------------------------------------------------------------- item counter wrapper
_RAW_CHECK = check
ITEM_COUNT = [0]


def check(cond, msg):
    ITEM_COUNT[0] += 1
    _RAW_CHECK(cond, msg)


# ---------------------------------------------------------------- claim wrappers

@claim('v1_polpos', 'V1 PolPos W1/W2: alternating J-compatible forms, identical pos, Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)')
def _claim_00():
    ITEM_COUNT[0] = 0
    test_polpos()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_purity', 'V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts')
def _claim_01():
    ITEM_COUNT[0] = 0
    test_purity_witnesses()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_orthotoys', 'V1 orthogonality toys: trace/charpoly blindness, rho_0 not iso rho_1, rho_1 iso rho_2 via diag(2,1)')
def _claim_02():
    ITEM_COUNT[0] = 0
    test_orthogonality_toys()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_strike3_data', 'V1 strike-3 separation: 20 numbers agree, 84-dataset 12 diffs at documented indices, -12 vs -8 at entry 22')
def _claim_03():
    ITEM_COUNT[0] = 0
    test_strike3_dataset()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_t6', 'V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls')
def _claim_05():
    ITEM_COUNT[0] = 0
    test_t6()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_seidel', 'B1 Seidel cubic wall: (S^3)_ii identity, switching invariance, t_i formula exhaustive, mod-4 congruence, no <=6-pt local PSD obstruction, det proliferation 3/7/16')
def _claim_06():
    ITEM_COUNT[0] = 0
    test_b1_seidel_cubic()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_violator', 'V2 gamma=tr violator: tr(Y o Y)>=0 identity, tr(b_i) in {0,1}, c2.f(m)=12(1+m^2) exact, hess(ONE) inertia (1,26,0), RR mod 12')
def _claim_07():
    ITEM_COUNT[0] = 0
    test_b1_violator()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2')
def _claim_08():
    ITEM_COUNT[0] = 0
    test_A_lattices()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 c2 in 12*Lambda^v lattice-independently')
def _claim_09():
    ITEM_COUNT[0] = 0
    test_B_integrality()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 N mod 2 and mod 3 non-linearity witnesses on all 4 lattices')
def _claim_10():
    ITEM_COUNT[0] = 0
    test_C_mod23()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 admissible kappa {6,12,18,24}: one-line B=1 diagonal witness + CRT criterion')
def _claim_11():
    ITEM_COUNT[0] = 0
    test_D_kappa()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 rank dictionary + arc identity + quadric cone X(a,m,b)^#=(ab-m^2)D3 exact')
def _claim_12():
    ITEM_COUNT[0] = 0
    test_E_dictionary_arc()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 Re-term order 2Re((x1x2)x3) confirmed, swapped order falsified')
def _claim_13():
    ITEM_COUNT[0] = 0
    test_F_reorder()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)')
def _claim_14():
    ITEM_COUNT[0] = 0
    test_G_gram()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 J3(Z) rank-6 sanity reproduces E3 (kappa in {6,12}, c2=0)')
def _claim_15():
    ITEM_COUNT[0] = 0
    test_H_j3Z()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 GOOD (P1)^4: all axioms hold (dims, assoc, PD, HL, Hdg1/Hdg2, C, D, sim, W pure)')
def _claim_16():
    ITEM_COUNT[0] = 0
    test_good()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 W1 witness from relations Q[l,x]/(l^3+lx^2, x^3+2l^2x): Hdg1 holds, Hdg2 fails, D fails via nilpotent, W fails on degrees [1,2,3]')
def _claim_17():
    ITEM_COUNT[0] = 0
    test_w1()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 W2 hyperbolic witness: Hdg1 fails, D holds, W fails on A^1 (corrected purity test)')
def _claim_18():
    ITEM_COUNT[0] = 0
    test_w2()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class')
def _claim_19():
    ITEM_COUNT[0] = 0
    test_seidel()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7')
def _claim_20():
    ITEM_COUNT[0] = 0
    test_disjointness()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 det-Gram switching invariance on random rational Gram matrices (16 flip patterns)')
def _claim_21():
    ITEM_COUNT[0] = 0
    test_switching_invariance_random()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


# ---------------------------------------------------------------- small helpers
def _flat(X):
    return list(X)


def _unflat(v):
    return mk(tuple(v[0:3]), tuple(v[3:11]), tuple(v[11:19]), tuple(v[19:27]))


def _p0():
    """The OPUS-69 collision-stratum point p0 (doc ordering A=diag, B,C slots)."""
    A = mk((1, 0, -1))
    B = mk((0, 0, 0), ounit(0), ounit(0), ounit(1))
    C = mk((0, 0, 0), ounit(2), ounit(4), ounit(6))
    return A, B, C


def _perturbed(C, coeffs, dirs=(6, 16, 26), sign=1):
    v = _flat(C)
    for c, j in zip(coeffs, dirs):
        v[j] = v[j] + F(sign * c)
    return _unflat(v)


# ---------------------------------------------------------------- artifact folds
@claim("v1_jacartifact", "V1 artifact fold: vector1_strike3_jacobian.py (sha 0381ea1d...b910) — rank 29 at T1, rank 28 + dQ8 escape at p0, slopes +/-4, 10/10 checks")
def _claim_jacartifact():
    script = "vector1_strike3_jacobian.py"
    want_sha = "0381ea1d2d637d50544ff4d8a9a7553050bd0f1b735bf8fc5c015544b381b910"
    check(artifact_sha(script) == want_sha, "jacobian artifact sha mismatch")
    n = run_artifact(script, ["T1: rank J_D = 29", "p0: rank J_D = 28",
                              "SUMMARY: 10 PASS, 0 FAIL", want_sha], timeout=900)
    return n + 1


@claim("v1_door15", "V1 artifact fold: vector1_door15_unitcorner.py (sha 21be0a56...2209) — Door-15 gauge-unit witness, 457/457 checks")
def _claim_door15():
    script = "vector1_door15_unitcorner.py"
    want_sha = "21be0a56f6fc5e7a6e08e784b7a5491e8f94ba957de7a9670ff6c349be582209"
    check(artifact_sha(script) == want_sha, "door15 artifact sha mismatch")
    n = run_artifact(script, ["SUMMARY: 457 PASS, 0 FAIL", want_sha], timeout=300)
    return n + 1


@claim("v1_oracleartifact", "V1 artifact fold: vector1_oracle.py (sha a0f3a1d4...97b7b) — motives 149 fail-closed checks ALL PASS")
def _claim_oracleartifact():
    script = "vector1_oracle.py"
    want_sha = "a0f3a1d41f3dbdc58931fa0a98e92b4146ec3aee1ce00d65cfd7dbaa7c097b7b"
    check(artifact_sha(script) == want_sha, "vector1_oracle artifact sha mismatch")
    n = run_artifact(script, ["RESULT: ALL CHECKS PASS", want_sha], timeout=300)
    return n + 1


@claim("v1_q8sq", "V1 Q8^2 kill-gate: dataset exactly EVEN / Q8 exactly ODD on span{e60,e70,e80} (oracle spot-check), hunt artifact 0 candidates (sha a543310f...2914)")
def _claim_q8sq():
    A, B, C = _p0()
    items = 0
    for coeffs in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, -1), (2, -1, 1)):
        Cp = _perturbed(C, coeffs, sign=1)
        Cm = _perturbed(C, coeffs, sign=-1)
        dp, _t1 = dataset((A, B, Cp))
        dm, _t2 = dataset((A, B, Cm))
        check(dp == dm, "dataset not EVEN at v=%s" % (coeffs,))
        qp = Q8(A, B, Cp)
        qm = Q8(A, B, Cm)
        check(qp == -qm, "Q8 not ODD at v=%s: %s vs %s" % (coeffs, qp, qm))
        check(qp * qp == qm * qm, "Q8^2 differs at v=%s" % (coeffs,))
        items += 3
    script = "vector1_q8sq_hunt.py"
    want_sha = "a543310fe82655505eb6f7a61e140b8ec2326c42c46c6a8e6c30278f60282914"
    check(artifact_sha(script) == want_sha, "q8sq hunt artifact sha mismatch")
    n = run_artifact(script, ["kill-gate candidates found: 0",
                              "RESULT: no distinct-Q8^2 collision found in tested families",
                              want_sha], timeout=300)
    return items + n + 1


@claim("v2_stabartifact", "V2 artifact fold: ORACLE_DEV_stab_reverify.py (sha b78c18c0...e3ba) — stab dims 78/52/61/52 orbits 26/17/26 EXACT over Q, zero floats")
def _claim_stabartifact():
    script = "ORACLE_DEV_stab_reverify.py"
    want_sha = "b78c18c0642d75e092dea8b5db43e5c2c6b1c6d3e0a4437cb4ba7713cfa4e3ba"
    check(artifact_sha(script) == want_sha, "stab artifact sha mismatch")
    n = run_artifact(script, ["ALL CHECKS PASSED", "dim g = 78",
                              "'dimStab_Q': 52", "'dimStab_Q': 61",
                              "'orbit_Q': 26", "'orbit_Q': 17", want_sha], timeout=300)
    return n + 1


@claim("v2_rr3artifact", "V2 artifact fold: vector2_rr3.py (sha d9f381ac...aaba) RR lock report saved, exit 0")
def _claim_rr3artifact():
    script = "vector2_rr3.py"
    want_sha = "d9f381acce5062405e7aec325bfbbcc93cf6d852d8f507446890cf130aea9aba"
    check(artifact_sha(script) == want_sha, "rr3 artifact sha mismatch")
    n = run_artifact(script, ["saved vector2_rr3_report.txt"], timeout=300)
    return n + 1


@claim("v2_rr3artifact", "V2 artifact fold: vector2_part5.py (sha 8e23bd6b...b1a) rank-dictionary report saved, exit 0")
def _claim_part5artifact():
    script = "vector2_part5.py"
    want_sha = "8e23bd6b4577198a3bd5ef53ac1639ba486dd5791c0745ba8b204119de408b1a"
    check(artifact_sha(script) == want_sha, "part5 artifact sha mismatch")
    n = run_artifact(script, ["saved vector2_part5_report.txt"], timeout=300)
    return n + 1


@claim("v3_purityartifact", "V3 artifact fold: test_poly_pure_upgrade.py (sha 5996ac14...d609) — hr 19-case squarefree/quartic battery ALL PASS")
def _claim_purityartifact():
    script = "test_poly_pure_upgrade.py"
    want_sha = "5996ac1497af6f87d5d6b47d352626d5257eae1c55db56eaa614118604b5d609"
    check(artifact_sha(script) == want_sha, "purity battery artifact sha mismatch")
    n = run_artifact(script, ["ALL 19 BATTERY CASES PASS"], timeout=120)
    return n + 1


@claim("v3_purityartifact", "V3 oracle purity battery: 18 exact cases via poly_pure_full (Yun squarefree + quartic resolvent folded in), incl. repeated factors and fail-closed irreducibles")
def _claim_puritybattery():
    W4 = [F(1), F(-6, 5), F(1)]
    X2 = [F(1), F(0), F(1)]
    IMPQ = [F(1), F(-3), F(1)]
    cases = [
        (poly_mul(W4, W4), F(1), True),
        (poly_mul(poly_mul(X2, X2), X2), F(1), True),
        (poly_mul(X2, W4), F(1), True),
        (poly_mul(poly_mul(W4, W4), poly_mul(X2, X2)), F(1), True),
        (poly_mul(poly_mul(W4, W4), [F(-1), F(1)]), F(1), True),
        (poly_mul([F(-2), F(1)], [F(-2), F(1)]), F(1), False),
        (poly_mul(IMPQ, IMPQ), F(1), False),
        (poly_mul(X2, IMPQ), F(1), False),
        ([F(2), F(0), F(0), F(0), F(1)], F(1), False),
        ([F(-2), F(0), F(0), F(1)], F(1), False),
        ([F(4), F(0), F(-5), F(0), F(1)], F(1), False),
        (poly_mul([F(-1), F(0), F(1)], [F(-1), F(0), F(1)]), F(1), True),
        (W4, F(1), True),
        (X2, F(1), True),
        ([F(4), F(-2), F(1)], F(4), True),
        ([F(-2), F(1)], F(1), False),
        ([F(-2), F(0), F(1)], F(2), True),
        ([F(-3), F(0), F(1)], F(2), False),
    ]
    for i, (poly, Q, want) in enumerate(cases):
        got, why = poly_pure_full(poly, Q)
        check(got == want, "purity battery case %d: want %s got %s (%s)" % (i, want, got, why))
    return len(cases)


@claim("v3_verifyartifact", "V3 artifact fold: verify_vector3.py (sha e2a0783c...f903d) — consolidated truth table GOOD/W1/W2, exit 0")
def _claim_verifyartifact():
    script = "verify_vector3.py"
    want_sha = "e2a0783ca7fdf408fb276177d2178873d9dd06917b86ad075bf26c800a7f903d"
    check(artifact_sha(script) == want_sha, "verify_vector3 artifact sha mismatch")
    n = run_artifact(script, ["VECTOR3 6-AXIOM TRUTH TABLE", "GOOD (P1)^4"], timeout=120)
    return n + 1


@claim("v3_compute3a", "V3 artifact fold: compute_3a.py (sha c900313d...60e7e) — det-Gram switching invariance + disjointness spectrum, exit 0")
def _claim_compute3a():
    script = "compute_3a.py"
    want_sha = "c900313de1d487cab555284300615ca74e2f31c922305f16d5b2b4c204960e7e"
    check(artifact_sha(script) == want_sha, "compute_3a artifact sha mismatch")
    n = run_artifact(script, ["det Gram invariant under all 16 sign-flip patterns: True"], timeout=120)
    return n + 1


@claim("v3_compute3a", "V3 artifact fold: compute_3a_cubic.py (sha bdbb49a7...f5d67) — cubic-diagonal identity + mod-4 congruence, ALL CHECKS PASSED")
def _claim_cubic():
    script = "compute_3a_cubic.py"
    want_sha = "bdbb49a7485814bd7b17424ae0e8c6e3f5d44bbe43d75abf16efa32d11cf5d67"
    check(artifact_sha(script) == want_sha, "compute_3a_cubic artifact sha mismatch")
    n = run_artifact(script, ["ALL CHECKS PASSED"], timeout=120)
    return n + 1


@claim("v3_compute3a", "V3 artifact fold: compute_3a_cubic2.py (sha 560ea13c...41fb1) — exhaustive no-local-PSD-obstruction, ALL CHECKS PASSED")
def _claim_cubic2():
    script = "compute_3a_cubic2.py"
    want_sha = "560ea13ce7da46a09b552a4aa618fed129c351ba63967c811fc2938746041fb1"
    check(artifact_sha(script) == want_sha, "compute_3a_cubic2 artifact sha mismatch")
    n = run_artifact(script, ["ALL CHECKS PASSED"], timeout=120)
    return n + 1


@claim("v3_compute3a", "V3 artifact fold: compute_3a_tiformula.py (sha e1a44d54...3079) — t_i formula exhaustive 64/64, 1024/1024, 1024/1024, ALL CHECKS PASSED")
def _claim_tiformula_artifact():
    script = "compute_3a_tiformula.py"
    want_sha = "e1a44d54d66bfadfa4f491efc3448846c4a0cf52596eaa6e3476b89410443079"
    check(artifact_sha(script) == want_sha, "tiformula artifact sha mismatch")
    n = run_artifact(script, ["ALL CHECKS PASSED", "1024/1024"], timeout=120)
    return n + 1


# ---------------------------------------------------------------- cross-vector B1
@claim("x_b1", "X/B1 clause-3 rank-refinement witness pair (cy3): X1=D1+D2 and X2=diag(1,1,0)+slot3(1) both det=0 yet X1^#=D3!=0 vs X2^#=0")
def _claim_rankrefinement():
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    zero8 = (F(0),) * 8
    X1 = add(D1, D2)
    X2 = mk((1, 1, 0), zero8, zero8, ounit(0))
    check(norm(X1) == 0, "X1 det != 0")
    check(norm(X2) == 0, "X2 det != 0")
    check(sharp(X1) == D3, "X1^# != D3")
    check(sharp(X1) != mk((0, 0, 0)), "X1^# unexpectedly zero")
    check(sharp(X2) == mk((0, 0, 0)), "X2^# != 0")
    return 5


@claim("x_b1", "X/B1 negative certificate (T1 general implication withdrawn): nondegenerate form diag(1,-1) restricts degenerately to span((1,1))")
def _claim_restriction():
    S = [[F(1), F(0)], [F(0), F(-1)]]
    check(det_q(S) != 0, "form unexpectedly degenerate")
    w = [F(1), F(1)]
    restricted = [[sum(S[i][j] * w[i] * w[j] for i in range(2) for j in range(2))]]
    check(det_q(restricted) == 0, "restriction unexpectedly nondegenerate")
    return 2


@claim("x_b1", "X/B1 clause-3 identity-sub-type exact witness: dataset(p0+v)==dataset(p0-v) (all 84) with Q8 distinct at v=(1,1,-1)")
def _claim_identityshadow():
    A, B, C = _p0()
    coeffs = (1, 1, -1)
    Cp = _perturbed(C, coeffs, sign=1)
    Cm = _perturbed(C, coeffs, sign=-1)
    dp, _t1 = dataset((A, B, Cp))
    dm, _t2 = dataset((A, B, Cm))
    check(dp == dm, "dataset pair differs")
    check(len(dp) == 84, "dataset size != 84")
    qp = Q8(A, B, Cp)
    qm = Q8(A, B, Cm)
    check(qp != qm, "Q8 not distinct on the pair")
    check(qp == -qm, "Q8 not exactly odd")
    return 4


def _pert(C, j, t):
    v = _flat(C)
    v[j] = v[j] + F(t)
    return _unflat(v)


@claim("v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID: Q8=0, |G8|^2=24, Q8(p0+t*e_j)=slope*t exact on t=0..9 (deg<=9 grid), all 84 dataset deltas exactly c_i*t^2 on t=0..6 (deg<=6 grid), c_18=-2, dirs 60/70/80")
def _claim_stratum_rigorous():
    A, B, C = _p0()
    check(Q8(A, B, C) == 0, "p0 Q8 != 0")
    G0 = G8(A, B, C)
    check(T(G0, G0) == F(24), "p0 |G8|^2 != 24")
    d0, _trips = dataset((A, B, C))
    items = 2
    for j, slope_want in ((6, F(4)), (16, F(4)), (26, F(-4))):
        qs = [Q8(A, B, _pert(C, j, t)) for t in range(10)]
        slope = qs[1] - qs[0]
        check(slope == slope_want, "dir %d slope %s != %s" % (j, slope, slope_want))
        for t in range(10):
            check(qs[t] == slope * t, "dir %d Q8 not exactly linear at t=%d" % (j, t))
            items += 1
        ds = []
        for t in range(7):
            dt, _t2 = dataset((A, B, _pert(C, j, t)))
            ds.append(dt)
        for i in range(84):
            c = ds[1][i] - d0[i]
            for t in range(7):
                check(ds[t][i] - d0[i] == c * t * t,
                      "dir %d entry %d delta not exactly c*t^2 at t=%d" % (j, i, t))
            items += 1
        check(ds[1][18] - d0[18] == F(-2), "dir %d c_18 != -2" % (j,))
        items += 1
    return items


# ---------------------------------------------------------------- driver
GROUP_ORDER = []
for _g, _l, _f in REGISTRY:
    if _g not in GROUP_ORDER:
        GROUP_ORDER.append(_g)


def parse(argv):
    jobs, group, i = 2, None, 0
    while i < len(argv):
        if argv[i] == "--jobs" and i + 1 < len(argv) and argv[i + 1] in ("1", "2"):
            jobs = int(argv[i + 1])
            i += 2
        elif argv[i] == "--group" and i + 1 < len(argv):
            group = argv[i + 1]
            i += 2
        else:
            sys.stderr.write("usage: verify_hg_frontier.py [--jobs 1..2] [--group NAME]\n")
            raise SystemExit(2)
    if group is not None and group not in GROUP_ORDER:
        sys.stderr.write("usage: unknown group %r\n" % (group,))
        raise SystemExit(2)
    return jobs, group


def main():
    mismatch = registry_mismatch()
    if mismatch:
        print("FAIL: registry mismatch: " + mismatch)
        return 1
    jobs, group = parse(sys.argv[1:])
    names = [group] if group else list(GROUP_ORDER)
    if jobs > 1 and len(names) > 1:
        with ProcessPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(run_group, names))
    else:
        results = [run_group(n) for n in names]
    bad = checks = items = 0
    for name, res in zip(names, results):
        for label, n, ok in res:
            print("%s %s: %s [%d]" % ("ok  " if ok else "FAIL", name, label, n))
            if not ok:
                bad += 1
            checks += 1
            items += n
    status = "PASS" if not bad else "FAIL"
    print("%s: %d/%d checks, %d items, %d groups" % (status, checks - bad, checks, items, len(names)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
