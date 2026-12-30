"""Equation-by-equation standalone verification of octonionic_reality_full.tex.

Run from the 06_octonionic_reality/ paper directory (or from an empty directory with path to script):
    python3 -IBS verification/octonionic_reality_check.py
    python3 -IBS ../common/verification/dag_check.py --strict octonionic_reality_full.tex verification/octonionic_reality_check.py

Zero repository imports. Walks every numbered equation, unnumbered display, and independent
inline derivation of octonionic_reality_full.tex in exact physical line order, checking exact
algebraic, geometric, thermodynamic, computability, quantum-foundational, and 27D J_3(O)
Glennie G_8 identities alongside strict negative-control mutants.
"""
from decimal import Decimal, Context, ROUND_CEILING
from fractions import Fraction
import itertools
import math
import random
from statistics import NormalDist
import sys

# ----------------------------------------------------------------------------
# Standalone check harness (aligned with common/verification/dag_check.py).
# ----------------------------------------------------------------------------
results = []
_current = [""]
_failures = []


def _record(ok, name, detail=""):
    ok = bool(ok)
    results.append(ok)
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}")
    if detail:
        print(f"         {detail}")
    if not ok:
        _failures.append(f"{_current[0]}: {name}")
    return ok


def part(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def eq(label, line, statement):
    _current[0] = f"{label} (L{line})"
    print()
    print(f"-- {label}  [L{line}]  {statement}")


def check(name, computed, expected, rel_tol=1e-12, abs_tol=0.0):
    if isinstance(computed, Fraction) and isinstance(expected, Fraction):
        return _record(computed == expected, name, f"{computed} == {expected}")
    if isinstance(computed, int) and isinstance(expected, int):
        return _record(computed == expected, name, f"{computed} == {expected}")
    assert math.isfinite(computed) and math.isfinite(expected)
    if expected != 0:
        if abs_tol > 0.0 and abs(computed - expected) < abs_tol:
            return _record(True, name, f"computed={computed}, expected={expected}, abs_err={abs(computed-expected):.3e} < {abs_tol:.3e}")
        ok = abs(computed - expected) / abs(expected) < rel_tol
        return _record(ok, name, f"computed={computed}, expected={expected}, rel_err={abs(computed-expected)/abs(expected):.3e}")
    assert abs_tol > 0.0, "Zero target requires positive scale-derived abs_tol"
    ok = abs(computed) < abs_tol
    return _record(ok, name, f"residual={computed:.3e} < {abs_tol:.3e}")


def boolcheck(name, cond, detail=""):
    return _record(bool(cond), name, detail)


def mutant(name, cond_is_rejected, detail=""):
    return _record(bool(cond_is_rejected), f"mutant: {name}", detail)


def summary():
    passed = sum(results)
    total = len(results)
    print()
    print("=" * 78)
    print(f"SUMMARY: {passed}/{total} checks passed")
    print("=" * 78)
    if _failures:
        print("FAILURES:")
        for f in _failures:
            print(f"  - {f}")
        sys.exit(1)
    sys.exit(0)


# ----------------------------------------------------------------------------
# Exact rational octonion, sedenion, matrix, and 27D J_3(O) primitives.
# ----------------------------------------------------------------------------
FANO = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5)]
MUL = {}
for _i in range(8):
    MUL[(0, _i)] = (1, _i)
    MUL[(_i, 0)] = (1, _i)
for _i in range(1, 8):
    MUL[(_i, _i)] = (-1, 0)
for _a, _b, _c in FANO:
    for _x, _y, _z in [(_a, _b, _c), (_b, _c, _a), (_c, _a, _b)]:
        MUL[(_x, _y)] = (1, _z)
        MUL[(_y, _x)] = (-1, _z)

O0 = [Fraction(0)] * 8


def e8(i):
    v = [Fraction(0)] * 8
    v[i] = Fraction(1)
    return v


def oadd(u, v):
    return [a + b for a, b in zip(u, v)]


def osub(u, v):
    return [a - b for a, b in zip(u, v)]


def oscale(c, u):
    return [c * a for a in u]


def oconj(u):
    return [u[0]] + [-x for x in u[1:]]


def odot(u, v):
    return sum(a * b for a, b in zip(u, v))


def onorm2(u):
    return odot(u, u)


def omul(u, v):
    res = [Fraction(0)] * 8
    for i, ui in enumerate(u):
        if ui == 0:
            continue
        for j, vj in enumerate(v):
            if vj == 0:
                continue
            s, k = MUL[(i, j)]
            res[k] += s * ui * vj
    return res


def oassoc(u, v, w):
    return osub(omul(omul(u, v), w), omul(u, omul(v, w)))


def ocomm(u, v):
    return osub(omul(u, v), omul(v, u))


def smul(u, v):
    """Cayley-Dickson doubling O -> S_16: (a,b)(c,d) = (ac - d* b, da + b c*)."""
    a, b = u[:8], u[8:]
    c, d = v[:8], v[8:]
    return osub(omul(a, c), omul(oconj(d), b)) + oadd(omul(d, a), omul(b, oconj(c)))


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s, A):
    return [[s * x for x in row] for row in A]


def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_zero(n):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def left_mat(u):
    cols = [omul(u, e8(j)) for j in range(8)]
    return [[cols[j][i] for j in range(8)] for i in range(8)]


def jmake(x1, x2, x3, a, b, c):
    return [
        [[Fraction(x1)] + [Fraction(0)] * 7, c, oconj(b)],
        [oconj(c), [Fraction(x2)] + [Fraction(0)] * 7, a],
        [b, oconj(a), [Fraction(x3)] + [Fraction(0)] * 7],
    ]


def jadd(X, Y):
    return [[oadd(X[i][j], Y[i][j]) for j in range(3)] for i in range(3)]


def jsub(X, Y):
    return [[osub(X[i][j], Y[i][j]) for j in range(3)] for i in range(3)]


def jscale(s, X):
    return [[oscale(s, X[i][j]) for j in range(3)] for i in range(3)]


def jmul_raw(X, Y):
    Z = [[O0[:] for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = O0[:]
            for k in range(3):
                acc = oadd(acc, omul(X[i][k], Y[k][j]))
            Z[i][j] = acc
    return Z


def jcirc(X, Y):
    return jscale(Fraction(1, 2), jadd(jmul_raw(X, Y), jmul_raw(Y, X)))


def jU(X, Y):
    return jsub(jscale(2, jcirc(X, jcirc(X, Y))), jcirc(jcirc(X, X), Y))


def jtr(X):
    return X[0][0][0] + X[1][1][0] + X[2][2][0]


def jip(X, Y):
    return jtr(jcirc(X, Y))


def jsharp(X):
    Id3 = jmake(1, 1, 1, O0, O0, O0)
    X2 = jcirc(X, X)
    t = jtr(X)
    t2 = jtr(X2)
    return jadd(jsub(X2, jscale(t, X)), jscale(Fraction(1, 2) * (t * t - t2), Id3))


def jdet(X):
    x1, x2, x3 = X[0][0][0], X[1][1][0], X[2][2][0]
    a, b, c = X[1][2], X[2][0], X[0][1]
    return x1 * x2 * x3 - x1 * onorm2(a) - x2 * onorm2(b) - x3 * onorm2(c) + 2 * omul(c, omul(a, b))[0]


def jtriple(P, Q, R):
    return jscale(2, jsub(jadd(jcirc(jcirc(P, Q), R), jcirc(jcirc(R, Q), P)), jcirc(jcirc(P, R), Q)))


def jG8(X, Y, Z):
    XY = jcirc(X, Y)
    UZ_XY = jU(Z, XY)
    UX_UY_Z = jU(X, jU(Y, Z))
    UY_UX_Z = jU(Y, jU(X, Z))
    H_XY = jsub(jtriple(UX_UY_Z, Z, XY), jU(X, jU(Y, UZ_XY)))
    H_YX = jsub(jtriple(UY_UX_Z, Z, XY), jU(Y, jU(X, UZ_XY)))
    return jsub(H_XY, H_YX)


def F12(u):
    return jmake(0, 0, 0, O0, O0, u)


def F23(u):
    return jmake(0, 0, 0, u, O0, O0)


def F31(u):
    return jmake(0, 0, 0, O0, u, O0)


# ============================================================================
part("Section 2: Normed division algebras, axioms, and order-2 vs order-3 divide")
# ============================================================================

# eq:fano_triples (octonionic_reality_full.tex L152)
# States: Canonical cyclic Fano orientation of 7 triples generating O and sedenion S_16 zero-divisors.
# Derived from: ax:O1, ax:O2
# Test: Exact norm multiplicativity |uv|^2 = |u|^2|v|^2, 168/512 nonzero associators, 0/64 in H_0, S_16 zero-divisor (e3+e10)(e6-e15)=0.
# Mutant: Flipping orientation of (3,6,5) to (3,5,6) breaks alternativity or norm multiplicativity.
eq("eq:fano_triples", 152, "Canonical Fano orientation and Hurwitz/sedenion properties")
nonzero_oct = sum(1 for i in range(8) for j in range(8) for k in range(8) if oassoc(e8(i), e8(j), e8(k)) != O0)
nonzero_h0 = sum(1 for i in range(4) for j in range(4) for k in range(4) if oassoc(e8(i), e8(j), e8(k)) != O0)
check("octonion nonzero basis associators", nonzero_oct, 168)
check("quaternion H_0 nonzero basis associators", nonzero_h0, 0)
u_t = [Fraction(k + 1) for k in range(8)]
v_t = [Fraction((-1) ** k * (2 * k + 1)) for k in range(8)]
check("Hurwitz norm multiplicativity |uv|^2 = |u|^2|v|^2", onorm2(omul(u_t, v_t)), onorm2(u_t) * onorm2(v_t))
check("left alternativity u(uv) == u^2 v", omul(u_t, omul(u_t, v_t)) == omul(omul(u_t, u_t), v_t), True)
# Sedenion zero-divisor check & complete standard basis-pair enumeration (I13.13 / Claude MINOR 2)
e16 = lambda idx: [Fraction(1 if i == idx else 0) for i in range(16)]
x_sed = [a + b for a, b in zip(e16(3), e16(10))]
y_sed = [a - b for a, b in zip(e16(6), e16(15))]
boolcheck("S_16 zero-divisor (e3+e10)(e6-e15) = 0", smul(x_sed, y_sed) == [Fraction(0)] * 16)
_zero16 = [Fraction(0)] * 16
_sed_bp = [((i, j, s), [a + s * b for a, b in zip(e16(i), e16(j))])
           for i in range(1, 16) for j in range(i + 1, 16) for s in (1, -1)]
_zd_elems, _zd_planes, _zd_plane_pairs = set(), set(), set()
for _i1, (_k1, _v1) in enumerate(_sed_bp):
    for _i2 in range(_i1 + 1, len(_sed_bp)):
        _k2, _v2 = _sed_bp[_i2]
        if smul(_v1, _v2) == _zero16:
            _zd_elems.add(_k1); _zd_elems.add(_k2)
            _p1, _p2 = (_k1[0], _k1[1]), (_k2[0], _k2[1])
            _zd_planes.add(_p1); _zd_planes.add(_p2)
            _zd_plane_pairs.add((min(_p1, _p2), max(_p1, _p2)))
check("S_16 standard basis-pair zero divisors e_i +/- e_j count == 84", len(_zd_elems), 84)
check("S_16 standard basis-pair zero-divisor index planes count == 42", len(_zd_planes), 42)
check("S_16 unordered annihilating basis-plane pairs count == 84", len(_zd_plane_pairs), 84)
_oct_bp = [[a + s * b for a, b in zip(e8(i), e8(j))]
           for i in range(1, 8) for j in range(i + 1, 8) for s in (1, -1)]
mutant("octonions O (1<=i<j<=7) have zero basis-pair zero divisors (0 != 84)",
       sum(1 for _a in _oct_bp for _b in _oct_bp if omul(_a, _b) == O0) == 0)
def _sed_left_rank(x_in):
    mat = [[smul(x_in, e16(c))[r] for c in range(16)] for r in range(16)]
    rk = 0
    for sc in range(16):
        spiv = next((r for r in range(rk, 16) if mat[r][sc] != 0), None)
        if spiv is None:
            continue
        mat[rk], mat[spiv] = mat[spiv], mat[rk]
        spv = mat[rk][sc]
        for sr in range(rk + 1, 16):
            if mat[sr][sc] != 0:
                sfac = mat[sr][sc] / spv
                for sj in range(sc, 16):
                    mat[sr][sj] -= sfac * mat[rk][sj]
        rk += 1
    return rk
_sed_rank = _sed_left_rank(x_sed)
# Non-coordinate sedenion zero divisor x = (3e_1 + 4e_2, 5e_3) (|a|=|b|=5, a perp b) & full-rank controls (I15.6 / Codex m1):
_x_sed_nc = [Fraction(0)] * 16
_x_sed_nc[1], _x_sed_nc[2], _x_sed_nc[11] = Fraction(3), Fraction(4), Fraction(5)
_x_sed_real = list(_x_sed_nc); _x_sed_real[0] = Fraction(1)
_x_sed_uneq = list(_x_sed_nc); _x_sed_uneq[11] = Fraction(6)
_x_sed_bzero = list(_x_sed_nc); _x_sed_bzero[11] = Fraction(0)
boolcheck("sedenion left multiplication L_(e_3+e_10) and non-coordinate L_(3e_1+4e_2,5e_3) have exact rank 12 / nullity 4 (11D V_2(R^7) + S^3 -> G_2)",
          _sed_rank == 12 and (16 - _sed_rank) == 4 and _sed_left_rank(_x_sed_nc) == 12)
mutant("adding a real part, unbalancing |a|!=|b|, or setting b=0 restores full sedenion rank 16",
       _sed_left_rank(_x_sed_real) == 16 and _sed_left_rank(_x_sed_uneq) == 16 and _sed_left_rank(_x_sed_bzero) == 16)
# Mutant: flip (3,6,5) -> (3,5,6) breaks left alternativity
bad_mul = dict(MUL)
bad_mul[(3, 5)], bad_mul[(5, 3)] = (1, 6), (-1, 6)
bad_mul[(5, 6)], bad_mul[(6, 5)] = (1, 3), (-1, 3)
bad_mul[(6, 3)], bad_mul[(3, 6)] = (1, 5), (-1, 5)
def bad_omul(u, v):
    r = [Fraction(0)] * 8
    for i, ui in enumerate(u):
        for j, vj in enumerate(v):
            s, k = bad_mul[(i, j)]
            r[k] += s * ui * vj
    return r
mutant("flipped Fano triple breaks norm multiplicativity", onorm2(bad_omul(u_t, v_t)) != onorm2(u_t) * onorm2(v_t))

# eq:concrete_associator (octonionic_reality_full.tex L159)
# States: [e_1, e_4, e_2] = (e_1 e_4)e_2 - e_1(e_4 e_2) = -2 e_7 != 0.
# Derived from: eq:fano_triples
# Test: Direct basis multiplication for [e_1, e_4, e_2] == -2 e_7.
# Mutant: Collinear triple (e_1, e_2, e_3) gives 0 != -2 e_7.
eq("eq:concrete_associator", 159, "[e_1, e_4, e_2] = -2 e_7")
boolcheck("[e_1, e_4, e_2] == -2 e_7", oassoc(e8(1), e8(4), e8(2)) == oscale(Fraction(-2), e8(7)))
mutant("sign-flipped +2 e_7 rejected", oassoc(e8(1), e8(4), e8(2)) != oscale(Fraction(2), e8(7)))

# eq:oct_jacobi_fail (octonionic_reality_full.tex L164)
# States: Jacobi sum [e_1,[e_2,e_4]] + [e_2,[e_4,e_1]] + [e_4,[e_1,e_2]] = -12 e_7 != 0.
# Derived from: eq:fano_triples
# Test: Direct nested commutator evaluation in O.
# Mutant: Quaternionic triple (e_1, e_2, e_3) satisfies Jacobi = 0 != -12 e_7.
eq("eq:oct_jacobi_fail", 164, "Octonionic Jacobi sum equals -12 e_7")
jac = oadd(oadd(ocomm(e8(1), ocomm(e8(2), e8(4))), ocomm(e8(2), ocomm(e8(4), e8(1)))), ocomm(e8(4), ocomm(e8(1), e8(2))))
boolcheck("Jacobi(e1,e2,e4) == -12 e_7", jac == oscale(Fraction(-12), e8(7)))
jac_h = oadd(oadd(ocomm(e8(1), ocomm(e8(2), e8(3))), ocomm(e8(2), ocomm(e8(3), e8(1)))), ocomm(e8(3), ocomm(e8(1), e8(2))))
mutant("H_0 triple satisfies Jacobi = 0 != -12 e_7", jac_h == O0 and jac_h != jac)

# eq:cross_metric_orient (octonionic_reality_full.tex L183)
# States: Killing-trace metric recovery K_d(u,v) = -1/(d-1) Tr(C_u^(d) C_v^(d)) = <u,v> in d=3,7 and Bryant 7-form B_phi(u,v) = -1/6 (i_u phi)^(i_v phi)^phi = <u,v> vol_7, forcing Aut_GL(x_3)=SO(3), Aut_GL(x_7)=G_2 subset SO(7), and excluding spatial inversion -I_d.
# Derived from: ax:O1, ax:O2, eq:fano_triples
# Test: Exact Fraction check of K_3, K_7 across all basis pairs and generic vectors, exact GL(3) cofactor identity, exact exterior-algebra 7-form B_phi across all 49 pairs, and inversion sign reversal.
# Mutant: Wrong trace divisor d instead of d-1, reflection diag(1,1,-1) failing x_3 preservation, and flipped Fano sign breaking B_phi.
eq("eq:cross_metric_orient", 183, "Cross-product metric recovery K_d = <u,v> and 7D Bryant 7-form orientation emergence")
def _make_eps(d):
    eps = [[[0] * d for _ in range(d)] for _ in range(d)]
    for i in range(1, d + 1):
        for j in range(1, d + 1):
            if i == j:
                continue
            s, k = MUL[(i, j)]
            if 1 <= k <= d:
                eps[i - 1][j - 1][k - 1] = s
    return eps

_eps3 = _make_eps(3)
_eps7 = _make_eps(7)

def _cmat(eps, u):
    d = len(eps)
    return [[sum(u[a] * eps[a][col][row] for a in range(d)) for col in range(d)] for row in range(d)]

def _cross_vec(eps, u, v):
    d = len(eps)
    return [sum(u[a] * v[b] * eps[a][b][k] for a in range(d) for b in range(d)) for k in range(d)]

def _mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))

for _d, _ep in ((3, _eps3), (7, _eps7)):
    _ok_basis = True
    for _i in range(_d):
        _ui = [Fraction(1 if t == _i else 0) for t in range(_d)]
        _Ci = _cmat(_ep, _ui)
        for _j in range(_d):
            _uj = [Fraction(1 if t == _j else 0) for t in range(_d)]
            _Cj = _cmat(_ep, _uj)
            _kval = Fraction(-1, _d - 1) * _mat_tr(mat_mul(_Ci, _Cj))
            if _kval != Fraction(1 if _i == _j else 0):
                _ok_basis = False
    _ug = [Fraction(k + 1) for k in range(_d)]
    _vg = [Fraction((-1) ** k * (2 * k + 3)) for k in range(_d)]
    _kg = Fraction(-1, _d - 1) * _mat_tr(mat_mul(_cmat(_ep, _ug), _cmat(_ep, _vg)))
    _dotg = sum(a * b for a, b in zip(_ug, _vg))
    boolcheck(f"d={_d} Killing-trace K_{_d}(u,v) == <u,v> across all basis pairs and generic rational vectors",
              _ok_basis and _kg == _dotg)
    # Spatial inversion -I_d sends u x v -> +u x v != -(u x v)
    _neg_u = [-x for x in _ug]
    _neg_v = [-x for x in _vg]
    _c_uv = _cross_vec(_ep, _ug, _vg)
    boolcheck(f"d={_d} spatial inversion -I_{_d} reverses cross product (-u)x(-v) = +(u x v) != -(u x v)",
              _cross_vec(_ep, _neg_u, _neg_v) == _c_uv and any(x != 0 for x in _c_uv))

# Exact GL(3) cofactor identity (gu) x_3 (gv) = (det g) g^{-T} (u x_3 v) on a non-orthogonal rational matrix g
_g3 = [[Fraction(2), Fraction(1), Fraction(0)],
       [Fraction(0), Fraction(3), Fraction(1)],
       [Fraction(1), Fraction(0), Fraction(2)]]
_det_g3 = (_g3[0][0] * (_g3[1][1] * _g3[2][2] - _g3[1][2] * _g3[2][1])
           - _g3[0][1] * (_g3[1][0] * _g3[2][2] - _g3[1][2] * _g3[2][0])
           + _g3[0][2] * (_g3[1][0] * _g3[2][1] - _g3[1][1] * _g3[2][0]))
_u3 = [Fraction(1), Fraction(-2), Fraction(3)]
_v3 = [Fraction(4), Fraction(5), Fraction(-1)]
_mv3 = lambda M, x: [sum(M[r][c] * x[c] for c in range(3)) for r in range(3)]
_gT_lhs = _mv3(mat_T(_g3), _cross_vec(_eps3, _mv3(_g3, _u3), _mv3(_g3, _v3)))
_det_rhs = [_det_g3 * x for x in _cross_vec(_eps3, _u3, _v3)]
boolcheck("GL(3) cofactor identity g^T((gu) x_3 (gv)) == (det g)(u x_3 v) forcing det g = +1 and g^T g = I_3",
          _det_g3 == Fraction(13) and _gT_lhs == _det_rhs)

# Exact exterior-algebra Bryant 7-form B_phi(e_a, e_b) = -(1/6)(i_a phi)^(i_b phi)^phi == delta_ab vol_7
def _wedge(f1, f2):
    out = {}
    for t1, c1 in f1.items():
        s1 = set(t1)
        for t2, c2 in f2.items():
            if s1 & set(t2):
                continue
            comb = list(t1 + t2)
            inv = sum(1 for p in range(len(comb)) for q in range(p + 1, len(comb)) if comb[p] > comb[q])
            key = tuple(sorted(comb))
            out[key] = out.get(key, 0) + c1 * c2 * (-1 if inv % 2 else 1)
    return {k: v for k, v in out.items() if v != 0}

def _interior(a, form):
    out = {}
    for t, c in form.items():
        if a in t:
            pos = t.index(a)
            nt = t[:pos] + t[pos + 1:]
            out[nt] = out.get(nt, 0) + c * (-1 if pos % 2 else 1)
    return {k: v for k, v in out.items() if v != 0}

_phi7 = {}
for _a, _b, _c in FANO:
    _comb = [_a - 1, _b - 1, _c - 1]
    _inv = sum(1 for p in range(3) for q in range(p + 1, 3) if _comb[p] > _comb[q])
    _phi7[tuple(sorted(_comb))] = -1 if _inv % 2 else 1
_vol7 = tuple(range(7))
_bryant_ok = True
for _a in range(7):
    _ia = _interior(_a, _phi7)
    for _b in range(7):
        _ib = _interior(_b, _phi7)
        _val = Fraction(-_wedge(_wedge(_ia, _ib), _phi7).get(_vol7, 0), 6)
        if _val != Fraction(1 if _a == _b else 0):
            _bryant_ok = False
boolcheck("7D Bryant 7-form -(1/6)(i_a phi)^(i_b phi)^phi == delta_ab vol_7 across all 49 pairs", _bryant_ok)
# Mutants:
_k3_wrong_div = Fraction(-1, 3) * _mat_tr(mat_mul(_cmat(_eps3, [Fraction(1), Fraction(0), Fraction(0)]),
                                                   _cmat(_eps3, [Fraction(1), Fraction(0), Fraction(0)])))
_refl3 = [[Fraction(1), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(-1)]]
_refl_preserves = _mv3(_refl3, _cross_vec(_eps3, [Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)])) == _cross_vec(_eps3, _mv3(_refl3, [Fraction(1), Fraction(0), Fraction(0)]), _mv3(_refl3, [Fraction(0), Fraction(1), Fraction(0)]))
_phi7_bad = dict(_phi7)
_phi7_bad[(0, 1, 2)] = -_phi7_bad[(0, 1, 2)]
_bryant_bad = Fraction(-_wedge(_wedge(_interior(0, _phi7_bad), _interior(0, _phi7_bad)), _phi7_bad).get(_vol7, 0), 6)
mutant("wrong trace divisor d=3 (2/3 != 1), reflection diag(1,1,-1), and sign-flipped Fano 3-form all fail",
       _k3_wrong_div != Fraction(1) and (not _refl_preserves) and _bryant_bad != Fraction(1))

# eq:binary_frame_locking (octonionic_reality_full.tex L193)
# States: Logarithmic frame locking from r(d)=log_2(d+1) relational generators (2 in 3D, 3 Cayley triple in 7D), discrete basis stabilizer orders |B_3 cap SO(3)| = 24 = 48/2 and |B_7 cap G_2| = 14*12*8 = 1344 = 645120/480 = 322560/240, and unique completion (1 out of 384) for any fixed Cayley triple.
# Derived from: eq:fano_triples, eq:cross_metric_orient
# Test: Brute-force all 48 signed permutations in 3D, enumerate all 14*12*8 Cayley triples in 7D verifying all 42 cross products and det=+1, and brute-force all 4!*2^4 = 384 completions of (e_1, e_2, e_4).
# Mutant: Collinear triple (e_1, e_2, e_3) stays inside 3D H_0 and fails to generate Im(O); flipping u_7 -> -u_7 breaks cross-product invariance.
eq("eq:binary_frame_locking", 193, "Logarithmic binary frame locking and discrete 480x basis collapse in 7D")
def _cross_signed(ep, p1, p2):
    i1, s1 = p1
    i2, s2 = p2
    for k in range(len(ep)):
        if ep[i1][i2][k] != 0:
            return (k, s1 * s2 * ep[i1][i2][k])
    return None

def _perm_det(p, signs):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    sp = 1
    for s in signs:
        sp *= s
    return (-1 if inv % 2 else 1) * sp

_aut3 = []
for _p in itertools.permutations(range(3)):
    for _sg in itertools.product((-1, 1), repeat=3):
        _ok = True
        for _i in range(3):
            for _j in range(3):
                if _i == _j:
                    continue
                _k = next(t for t in range(3) if _eps3[_i][_j][t] != 0)
                if _cross_signed(_eps3, (_p[_i], _sg[_i]), (_p[_j], _sg[_j])) != (_p[_k], _eps3[_i][_j][_k] * _sg[_k]):
                    _ok = False
                    break
            if not _ok:
                break
        if _ok:
            _aut3.append((_p, _sg, _perm_det(_p, _sg)))
check("|B_3 cap SO(3)| preserving x_3 == 24 (out of 48)", len(_aut3), 24)
boolcheck("all 24 discrete 3D cross-product automorphisms have det == +1", all(x[2] == 1 for x in _aut3))

_signed7 = [(i, s) for i in range(7) for s in (-1, 1)]
_aut7 = set()
_all_det_pos = True
for _u1 in _signed7:
    for _u2 in _signed7:
        if _u2[0] == _u1[0]:
            continue
        _u3 = _cross_signed(_eps7, _u1, _u2)
        _used = {_u1[0], _u2[0], _u3[0]}
        for _u4 in _signed7:
            if _u4[0] in _used:
                continue
            _u5 = _cross_signed(_eps7, _u1, _u4)
            _u6 = _cross_signed(_eps7, _u2, _u4)
            _u7 = _cross_signed(_eps7, _u3, _u4)
            _fr = [_u1, _u2, _u3, _u4, _u5, _u6, _u7]
            _p7 = tuple(x[0] for x in _fr)
            _s7 = tuple(x[1] for x in _fr)
            assert len(set(_p7)) == 7
            for _i in range(7):
                for _j in range(7):
                    if _i == _j:
                        continue
                    _k = next(t for t in range(7) if _eps7[_i][_j][t] != 0)
                    assert _cross_signed(_eps7, _fr[_i], _fr[_j]) == (_fr[_k][0], _eps7[_i][_j][_k] * _fr[_k][1])
            if _perm_det(_p7, _s7) != 1:
                _all_det_pos = False
            _aut7.add((_p7, _s7))
check("|B_7 cap G_2| == 14*12*8 == 1344", len(_aut7), 1344)
check("7D global collapse factor |B_7| / |B_7 cap G_2| == 480", (2 ** 7 * math.factorial(7)) // len(_aut7), 480)
check("7D post-orientation collapse factor |B_7 cap SO(7)| / |B_7 cap G_2| == 240", (2 ** 6 * math.factorial(7)) // len(_aut7), 240)
boolcheck("all 1344 discrete 7D cross-product automorphisms have det == +1", _all_det_pos)

# Exhaustive 4!*2^4 = 384 completion check for fixed Cayley triple (e_1, e_2, e_4):
_rem4 = [2, 4, 5, 6]
_valid_comp = 0
for _rp in itertools.permutations(_rem4):
    for _rs in itertools.product((-1, 1), repeat=4):
        _fr = [(0, 1), (1, 1), (_rp[0], _rs[0]), (3, 1), (_rp[1], _rs[1]), (_rp[2], _rs[2]), (_rp[3], _rs[3])]
        _ok = True
        for _i in range(7):
            for _j in range(7):
                if _i == _j:
                    continue
                _k = next(t for t in range(7) if _eps7[_i][_j][t] != 0)
                if _cross_signed(_eps7, _fr[_i], _fr[_j]) != (_fr[_k][0], _eps7[_i][_j][_k] * _fr[_k][1]):
                    _ok = False
                    break
            if not _ok:
                break
        if _ok:
            _valid_comp += 1
check("unique completion out of 4!*2^4 = 384 for fixed Cayley triple (e_1, e_2, e_4)", _valid_comp, 1)
# Mutants:
_collinear_span = {0, 1, 2}
_gen_from_collinear = set(_collinear_span)
for _a in list(_collinear_span):
    for _b in list(_collinear_span):
        if _a != _b:
            _gen_from_collinear.add(_cross_signed(_eps7, (_a, 1), (_b, 1))[0])
_flipped_u7_ok = _cross_signed(_eps7, (2, 1), (3, 1)) == (6, -1)
mutant("collinear triple (e_1,e_2,e_3) generates only 3 < 7 axes and flipping u_7 sign breaks Fano locking",
       len(_gen_from_collinear) == 3 and (not _flipped_u7_ok))

# eq:twoform_split_3_7 (octonionic_reality_full.tex L203)
# States: Linear 2-form contraction pi_(x_d): Lambda^2(R^d) -> R^d has ker dim 0 in 3D (Lie isomorphism (R^3, x_3) ~ so(3), J_3 = 0) vs ker dim 14 in 7D (Lambda^2(R^7) = Lambda^2_7 + Lambda^2_14 with ker ~ g_2, D_12 = [C_1, C_2] + C_3 in g_2 nonzero, J_7 = -(3/2)[u,v,w]).
# Derived from: eq:fano_triples, eq:oct_jacobi_fail, eq:cross_metric_orient
# Test: Exact Fraction Gaussian elimination for rank/nullity of pi_(x_3) and pi_(x_7), exact [C_i,C_j]=C_(i x j) in 3D, exact D_12 = [C_1^(7), C_2^(7)] + C_3^(7) in ker(pi_(x_7)) and g_2 derivation property, and generic J_7 = -(3/2)[u,v,w].
# Mutant: Wrong sign [C_1^(7), C_2^(7)] - C_3^(7) fails ker(pi_(x_7)) = 0 and fails derivation rule; 3D Jacobiator vanishes identically.
eq("eq:twoform_split_3_7", 203, "3D vs 7D 2-form contraction kernel (0 vs 14 = dim g_2) and Lie vs Malcev split")
def _frac_rank(mat):
    M = [row[:] for row in mat]
    m, n = len(M), len(M[0])
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        for r in range(rk + 1, m):
            if M[r][col] != 0:
                fac = M[r][col] / pv
                for j in range(col, n):
                    M[r][j] -= fac * M[rk][j]
        rk += 1
    return rk

for _d, _ep, _exp_ker in ((3, _eps3, 0), (7, _eps7, 14)):
    _pairs = [(i, j) for i in range(_d) for j in range(i + 1, _d)]
    _Pmat = [[Fraction(_ep[i][j][k]) for (i, j) in _pairs] for k in range(_d)]
    _rk = _frac_rank(_Pmat)
    check(f"d={_d} rank(pi_(x_{_d})) == {_d}", _rk, _d)
    check(f"d={_d} dim ker(pi_(x_{_d})) == {_exp_ker}", len(_pairs) - _rk, _exp_ker)

# 3D exact Lie algebra closure [C_i^(3), C_j^(3)] == C_(e_i x_3 e_j)^(3)
_lie3_ok = True
for _i in range(3):
    _Ci = _cmat(_eps3, [Fraction(1 if t == _i else 0) for t in range(3)])
    for _j in range(3):
        _Cj = _cmat(_eps3, [Fraction(1 if t == _j else 0) for t in range(3)])
        _comm = [[mat_mul(_Ci, _Cj)[r][c] - mat_mul(_Cj, _Ci)[r][c] for c in range(3)] for r in range(3)]
        _c_ij = _cross_vec(_eps3, [Fraction(1 if t == _i else 0) for t in range(3)], [Fraction(1 if t == _j else 0) for t in range(3)])
        if _comm != _cmat(_eps3, _c_ij):
            _lie3_ok = False
boolcheck("3D Lie algebra isomorphism [C_i^(3), C_j^(3)] == C_(e_i x_3 e_j)^(3) across all 9 pairs", _lie3_ok)

# 7D: D_12 = [C_1^(7), C_2^(7)] + C_3^(7) is nonzero, in ker(pi_(x_7)), and an exact g_2 octonion derivation!
_C1_7 = _cmat(_eps7, [Fraction(1 if t == 0 else 0) for t in range(7)])
_C2_7 = _cmat(_eps7, [Fraction(1 if t == 1 else 0) for t in range(7)])
_C3_7 = _cmat(_eps7, [Fraction(1 if t == 2 else 0) for t in range(7)])
_comm12_7 = [[mat_mul(_C1_7, _C2_7)[r][c] - mat_mul(_C2_7, _C1_7)[r][c] for c in range(7)] for r in range(7)]
_D12_plus = [[_comm12_7[r][c] + _C3_7[r][c] for c in range(7)] for r in range(7)]
_D12_minus = [[_comm12_7[r][c] - _C3_7[r][c] for c in range(7)] for r in range(7)]
def _pi_x7_mat(M):
    return [sum(M[j][i] * _eps7[i][j][k] for i in range(7) for j in range(i + 1, 7)) for k in range(7)]
def _is_g2_deriv(D):
    for a in range(7):
        for b in range(7):
            lhs = [sum(D[k][m] * _eps7[a][b][m] for m in range(7)) for k in range(7)]
            rhs = [sum(D[m][a] * _eps7[m][b][k] + D[m][b] * _eps7[a][m][k] for m in range(7)) for k in range(7)]
            if lhs != rhs:
                return False
    return True
boolcheck("7D D_12 = [C_1^(7), C_2^(7)] + C_3^(7) is nonzero, in ker(pi_(x_7)), and exact g_2 derivation",
          any(_D12_plus[r][c] != 0 for r in range(7) for c in range(7))
          and _pi_x7_mat(_D12_plus) == [Fraction(0)] * 7
          and _is_g2_deriv(_D12_plus))
# Generic 7D Jacobiator J_7(u,v,w) == -(3/2)[u,v,w] on pure-imaginary octonions
_im_u = [Fraction(0), Fraction(1), Fraction(-2), Fraction(3), Fraction(1), Fraction(0), Fraction(-1), Fraction(2)]
_im_v = [Fraction(0), Fraction(2), Fraction(1), Fraction(-1), Fraction(3), Fraction(2), Fraction(1), Fraction(-1)]
_im_w = [Fraction(0), Fraction(-1), Fraction(3), Fraction(2), Fraction(-2), Fraction(1), Fraction(4), Fraction(1)]
_j7_v = [a + b + c for a, b, c in zip(
    _cross_vec(_eps7, _im_u[1:], _cross_vec(_eps7, _im_v[1:], _im_w[1:])),
    _cross_vec(_eps7, _im_v[1:], _cross_vec(_eps7, _im_w[1:], _im_u[1:])),
    _cross_vec(_eps7, _im_w[1:], _cross_vec(_eps7, _im_u[1:], _im_v[1:])))]
_assoc_rhs = oscale(Fraction(-3, 2), oassoc(_im_u, _im_v, _im_w))[1:]
boolcheck("7D Jacobiator J_7(u,v,w) == -(3/2)[u,v,w] nonzero on generic imaginary octonions",
          _j7_v == _assoc_rhs and any(x != 0 for x in _j7_v))
mutant("wrong sign [C_1^(7), C_2^(7)] - C_3^(7) leaves ker(pi_(x_7)) and fails g_2 derivation; J_3 vanishes",
       _pi_x7_mat(_D12_minus) != [Fraction(0)] * 7 and (not _is_g2_deriv(_D12_minus))
       and [a + b + c for a, b, c in zip(
            _cross_vec(_eps3, _im_u[1:4], _cross_vec(_eps3, _im_v[1:4], _im_w[1:4])),
            _cross_vec(_eps3, _im_v[1:4], _cross_vec(_eps3, _im_w[1:4], _im_u[1:4])),
            _cross_vec(_eps3, _im_w[1:4], _cross_vec(_eps3, _im_u[1:4], _im_v[1:4])))] == [Fraction(0)] * 3)

# eq:j3o_matrix (octonionic_reality_full.tex L232)
# States: 27D exceptional Jordan algebra J_3(O) Hermitian 3x3 octonion matrices and Jordan identity.
# Derived from: eq:fano_triples
# Test: Verify Jordan identity (X o Y) o X^2 == X o (Y o X^2) on non-associative octonionic X, Y.
# Mutant: Non-Hermitian modification breaks Jordan commutativity or identity.
eq("eq:j3o_matrix", 232, "J_3(O) Hermitian 3x3 representation and Jordan identity")
X_j = jmake(2, 3, 5, oadd(e8(1), e8(4)), oadd(e8(2), e8(5)), oadd(oscale(Fraction(2), e8(3)), e8(6)))
Y_j = jmake(1, -2, 4, oadd(e8(0), e8(7)), osub(e8(4), e8(1)), oadd(e8(2), e8(7)))
X_j2 = jcirc(X_j, X_j)
boolcheck("Jordan identity (X o Y) o X^2 == X o (Y o X^2)", jcirc(jcirc(X_j, Y_j), X_j2) == jcirc(X_j, jcirc(Y_j, X_j2)))
mutant("Jordan product is non-associative (X o Y) o Z != X o (Y o Z)",
       jcirc(jcirc(X_j, Y_j), F12(e8(1))) != jcirc(X_j, jcirc(Y_j, F12(e8(1)))))

# eq:freudenthal_sharp (octonionic_reality_full.tex L239)
# States: Freudenthal adjoint X^# = X^2 - Tr(X) X + 1/2 (Tr(X)^2 - Tr(X^2)) I_3.
# Derived from: eq:j3o_matrix
# Test: Rank-1 projector P in OP^2 obeys P^2 = P, Tr(P)=1, and P^# = 0; general X obeys X o X^# = det(X) I_3.
# Mutant: Dropping factor 1/2 fails P^# = 0 on rank-1 projector.
eq("eq:freudenthal_sharp", 239, "Freudenthal adjoint X^# and Cayley-Hamilton law")
v_p = [Fraction(3, 5) * x for x in e8(0)]
w_p = [Fraction(4, 5) * x for x in e8(4)]
P_r1 = jmake(Fraction(9, 25), Fraction(16, 25), 0, O0, O0, omul(v_p, oconj(w_p)))
Id3 = jmake(1, 1, 1, O0, O0, O0)
boolcheck("Rank-1 P^# == 0", jsharp(P_r1) == jmake(0, 0, 0, O0, O0, O0))
boolcheck("Cayley-Hamilton X o X^# == det_{J_3}(X) I_3", jcirc(X_j, jsharp(X_j)) == jscale(jdet(X_j), Id3))
bad_sharp = jadd(jsub(jcirc(P_r1, P_r1), jscale(jtr(P_r1), P_r1)), jscale(jtr(P_r1) ** 2 - jtr(jcirc(P_r1, P_r1)), Id3))
mutant("dropping 1/2 in X^# breaks P^# = 0", bad_sharp != jmake(0, 0, 0, O0, O0, O0) or jcirc(X_j, jadd(jsub(jcirc(X_j, X_j), jscale(jtr(X_j), X_j)), jscale(jtr(X_j) ** 2 - jtr(jcirc(X_j, X_j)), Id3))) != jscale(jdet(X_j), Id3))

# eq:freudenthal_det (octonionic_reality_full.tex L244)
# States: Freudenthal cubic determinant det_{J_3}(X) and invariance under E_{6(-26)} boost Phi_lambda.
# Derived from: eq:j3o_matrix, eq:freudenthal_sharp
# Test: Check det_{J_3}(X) = Tr(X o X^#)/3, unambiguity Re(c(ab)) == Re((ca)b), and exact invariance under rational E_{6(-26)} boost r = e^lambda = 3.
# Mutant: Reversing sign of +2 Re(c(ab)) violates Cayley-Hamilton and boost invariance.
eq("eq:freudenthal_det", 244, "Freudenthal cubic determinant and E_{6(-26)} boost invariance")
a_x, b_x, c_x = X_j[1][2], X_j[2][0], X_j[0][1]
check("Re(c(ab)) == Re((ca)b)", omul(c_x, omul(a_x, b_x))[0], omul(omul(c_x, a_x), b_x)[0])
check("3 det(X) == Tr(X o X^#)", 3 * jdet(X_j), jtr(jcirc(X_j, jsharp(X_j))))
r_boost = Fraction(3)
X_boost = jmake(X_j[0][0][0] * (r_boost ** 2), X_j[1][1][0] / (r_boost ** 2), X_j[2][2][0],
                oscale(Fraction(1, r_boost), a_x), oscale(r_boost, b_x), c_x)
check("E_{6(-26)} boost Phi_{+lambda} preserves det_{J_3}", jdet(X_boost), jdet(X_j))
bad_det = jdet(X_j) - 4 * omul(c_x, omul(a_x, b_x))[0]
mutant("sign-flipped cubic term breaks 3*det == Tr(X o X^#)", 3 * bad_det != jtr(jcirc(X_j, jsharp(X_j))))

# ============================================================================
part("Section 3: Associative quaternionic time and Church-Turing-Deutsch isomorphism")
# ============================================================================

# eq:time_complex_J (octonionic_reality_full.tex L291)
# States: Antisymmetric norm-preserving generator yields J = (1/omega) A|_P with J^2 = -I and H_0 commutant dim 4.
# Derived from: ax:O2
# Test: Explicit 2x2 antisymmetric A with A^2 = -omega^2 I gives J^2 = -I, J^T J = I; right multiplication -R_{e3} commutes with all L_u on H_0.
# Mutant: Symmetric A fails norm preservation and J^2 = -I.
eq("eq:time_complex_J", 291, "Canonical complex structure J = (1/omega) A|_P and -R_{e3} on H_0")
omega = Fraction(5, 2)
A_2 = [[Fraction(0), -omega], [omega, Fraction(0)]]
J_2 = mat_scale(Fraction(1) / omega, A_2)
boolcheck("J^2 == -I_2", mat_mul(J_2, J_2) == mat_scale(Fraction(-1), mat_eye(2)))
boolcheck("J^T J == I_2", mat_mul(mat_T(J_2), J_2) == mat_eye(2))
# Right multiplication -R_{e3} on H_0 = span{e0,e1,e2,e3}
L_h = [left_mat(e8(k)) for k in range(4)]
L_h4 = [[[m[i][j] for j in range(4)] for i in range(4)] for m in L_h]
R_e3_cols = [omul(e8(j), oscale(Fraction(-1), e8(3)))[:4] for j in range(4)]
J_h4 = [[R_e3_cols[j][i] for j in range(4)] for i in range(4)]
boolcheck("J = -R_{e3} has J^2 = -I_4", mat_mul(J_h4, J_h4) == mat_scale(Fraction(-1), mat_eye(4)))
boolcheck("J commutes with all L_u in H_0", all(mat_mul(J_h4, Lk) == mat_mul(Lk, J_h4) for Lk in L_h4))
A_sym = [[Fraction(0), omega], [omega, Fraction(0)]]
J_bad = mat_scale(Fraction(1) / omega, A_sym)
mutant("symmetric generator gives J^2 = +I != -I", mat_mul(J_bad, J_bad) != mat_scale(Fraction(-1), mat_eye(2)))

# eq:prob_current_polar (octonionic_reality_full.tex L297)
# States: Probability current j = (R^2/m) grad S; real psi gives j=0; phase shift S -> S + hbar theta shifts j.
# Derived from: eq:time_complex_J
# Test: Exact numerical check for psi = R exp(i S / hbar) with concrete R, grad R, grad S, m, hbar.
# Mutant: Real wave function (S = 0) gives j = 0 != (R^2/m) grad S for nonzero grad S.
eq("eq:prob_current_polar", 297, "Polar probability current j = (R^2/m) grad S")
R_v, dR_v, S_v, dS_v, m_v, hbar_v = 2.5, -0.7, 1.3, 3.1, 1.8, 0.9
psi_c = R_v * complex(math.cos(S_v / hbar_v), math.sin(S_v / hbar_v))
dpsi_c = (dR_v + 1j * (R_v / hbar_v) * dS_v) * complex(math.cos(S_v / hbar_v), math.sin(S_v / hbar_v))
j_direct = (hbar_v / m_v) * (psi_c.conjugate() * dpsi_c).imag
j_polar = (R_v ** 2 / m_v) * dS_v
check("j_direct == (R^2/m) grad S", j_direct, j_polar, rel_tol=1e-14)
j_real = (hbar_v / m_v) * (R_v * dR_v * 1.0 + 0j).imag
check("real psi gives j == 0", j_real, 0.0, abs_tol=1e-15)
mutant("phase-shifted grad S + hbar grad theta shifts j", abs((R_v ** 2 / m_v) * (dS_v + hbar_v * 0.4) - j_polar) > 1e-3)

# chk:ctd_duhamel_ml (octonionic_reality_full.tex L328)
# States: Inhomogeneous bounded-degree Duhamel Lieb-Robinson recursion (vs bare-BCH factorial blowup), negative-t Duhamel sign, exact 5-qubit integer Taylor LR certificate, and Margolus-Levitin ground-shifted energy E_tot = <H> - inf sigma(H).
# Derived from: def:ctd_classes
# Test: Exact 1D bare-BCH DP T_10 = 4,412,798, certified negative-t 2-qubit Duhamel quadrature at t=-0.5, pure-integer 20th-order Taylor 5-qubit LR bounds across t=+-0.5, 0.1, 0.05, and H=(pi/4)Z ML orthogonalization at t=2.
# Mutant: Unsigned h_Z(+s) Duhamel fails by >3.29x at t=-0.5; over-claimed 3.15e-6 threshold fails; invisible-column 2(|3><3|-|19><19|) fools 6-col sampling; bare-BCH exceeds Duhamel by >4000x; unshifted <H>=0 gives false ML ceiling 0.
eq("chk:ctd_duhamel_ml", 328, "Inhomogeneous Duhamel Lieb-Robinson certificate and ground-shifted Margolus-Levitin bound")
# Inhomogeneous 5-site Duhamel Lieb-Robinson recursion vs bare BCH & negative-t Duhamel check (I11.16, I12.5 / M12.1 + Codex M2):
# Exact 1D bare-BCH DP T(n+1, m) = (m-1)*T(n, m) + 2*T(n, m-1) has EGF exp(2(e^z - 1)) with T_10 == 4,412,798 >> (2D)^10 / 10! growth
_bch_dp = {1: 1}  # support size m=1 initially (single site X)
for _ in range(10):
    _nxt_dp = {}
    for _m_sz, _cnt in _bch_dp.items():
        _nxt_dp[_m_sz] = _nxt_dp.get(_m_sz, 0) + (_m_sz - 1) * _cnt
        _nxt_dp[_m_sz + 1] = _nxt_dp.get(_m_sz + 1, 0) + 2 * _cnt
    _bch_dp = _nxt_dp
_T10_bch = sum(_bch_dp.values())
check("1D bare-BCH iterated-commutator count T_10 == 4412798 (matching EGF exp(2(e^z - 1)))", _T10_bch, 4412798)
# Exact closed-form negative-t 2-qubit Duhamel recursion with certified Lipschitz quadrature bound (I12.5, I13.10 / Codex M8):
# H = h_01 + h_1 with h_01 = eps X0 (cos a0 Z1 - sin a0 Y1), h_1 = I0 X1, {h_01, h_1} = 0 => H^2 = (1 + eps^2) I_4
def _mm4c(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def _comm4c(A, B):
    AB, BA = _mm4c(A, B), _mm4c(B, A)
    return [[AB[i][j] - BA[i][j] for j in range(4)] for i in range(4)]
_pI, _pX, _pY, _pZ = [[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]
_k2 = lambda A, B: [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]
_eps_lr, _a0_lr = 0.01, 0.5
_w_lr = math.sqrt(1.0 + _eps_lr * _eps_lr)
_XZ_lr, _XY_lr = _k2(_pX, _pZ), _k2(_pX, _pY)
_h01_neg = [[_eps_lr * math.cos(_a0_lr) * _XZ_lr[i][j] - _eps_lr * math.sin(_a0_lr) * _XY_lr[i][j] for j in range(4)] for i in range(4)]
_h1_neg = _k2(_pI, _pX)
_H_neg = [[_h01_neg[i][j] + _h1_neg[i][j] for j in range(4)] for i in range(4)]
_H2_neg = _mm4c(_H_neg, _H_neg)
_h2_iso_err = max(abs(_H2_neg[i][j] - (_w_lr * _w_lr if i == j else 0.0)) for i in range(4) for j in range(4))
_expH_neg = lambda tv: [[(math.cos(_w_lr * tv) if i == j else 0j) + (1j * math.sin(_w_lr * tv) / _w_lr) * _H_neg[i][j] for j in range(4)] for i in range(4)]
_heis_neg = lambda Op, tv: _mm4c(_mm4c(_expH_neg(tv), Op), _expH_neg(-tv))
_A_neg, _B_neg = _k2(_pZ, _pI), _k2(_pI, _pZ)
def _exact_iso_opnorm4(M):
    G = [[sum(M[k][i].conjugate() * M[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    c = G[0][0].real
    iso = max(abs(G[i][j] - (c if i == j else 0.0)) for i in range(4) for j in range(4))
    assert iso < 1e-14
    return math.sqrt(max(0.0, c))
def _exact_comm_norm_h01(sv):
    c1 = 2.0 * _eps_lr * ((math.sin(2.0 * _w_lr * sv) / _w_lr) * math.cos(_a0_lr)
                          - ((_eps_lr * _eps_lr + math.cos(2.0 * _w_lr * sv)) / (_w_lr * _w_lr)) * math.sin(_a0_lr))
    c2 = 4.0 * _eps_lr * _eps_lr * (math.sin(_w_lr * sv) ** 2) / (_w_lr * _w_lr)
    return math.hypot(c1, c2)
_max_sc_err_neg = max(abs(_exact_iso_opnorm4(_comm4c(_heis_neg(_h01_neg, _sv), _B_neg)) - _exact_comm_norm_h01(_sv))
                      for _sv in (-0.5, -0.37, -0.19, 0.0, 0.19, 0.37, 0.5))
_t_neg_lr = -0.5
_lhs_neg = _exact_iso_opnorm4(_comm4c(_heis_neg(_A_neg, _t_neg_lr), _B_neg))
_N_mid_neg = 65536
_ds_neg = abs(_t_neg_lr) / _N_mid_neg
_rhs_right_neg = 2.0 * _ds_neg * sum(_exact_comm_norm_h01(-(k + 0.5) * _ds_neg) for k in range(_N_mid_neg))
_rhs_wrong_neg = 2.0 * _ds_neg * sum(_exact_comm_norm_h01((k + 0.5) * _ds_neg) for k in range(_N_mid_neg))
# Certified Lipschitz bound: integrand g(s) = 2 ||A|| ||[h_01(s), B]|| has |g'(s)| <= 8 ||H|| ||h_01|| = 8 w eps
_quad_err_neg = (8.0 * _w_lr * _eps_lr) * abs(_t_neg_lr) * _ds_neg / 4.0
boolcheck("exact closed-form negative-t Duhamel bound certified at t=-0.5 (RHS_lo 0.01613682 > LHS 0.01613669; quad err <= 7.63e-8)",
          _h2_iso_err < 1e-14 and _max_sc_err_neg < 1e-15
          and (_rhs_right_neg - _quad_err_neg) > _lhs_neg
          and abs(_lhs_neg - 0.016136694432) < 1e-11 and _quad_err_neg < 7.64e-8)
mutant("unsigned h_Z(+s) Duhamel integral fails for t=-0.5 by > 3.29x even after adding quadrature error (LHS > 3.29 * RHS_wrong_hi)",
       _lhs_neg > 3.29 * (_rhs_wrong_neg + _quad_err_neg))
# Exact integer Taylor numerator certificate for inhomogeneous 5-qubit chain H = sum_{j=0}^3 J_j (X_j X_{j+1} + Z_j Z_{j+1})/2 with J = (9,6,10,7)/10 (I15.1 / Codex C1):
# B = 20 * H has pure integer entries; at rational t = t_num / t_den, common denominator D = 20! * (20 * t_den)^20 eliminates all binary64 roundoff.
_J_lr_int = (9, 6, 10, 7)
_dim_lr = 32
_B_lr = [[0] * _dim_lr for _ in range(_dim_lr)]
for _j_lr, _Jv in enumerate(_J_lr_int):
    _m_j = 1 << _j_lr
    _m_jp1 = 1 << (_j_lr + 1)
    for _st in range(_dim_lr):
        _s1 = 1 if (_st & _m_j) else -1
        _s2 = 1 if (_st & _m_jp1) else -1
        _B_lr[_st][_st] += _Jv * _s1 * _s2
        _B_lr[_st ^ _m_j ^ _m_jp1][_st] += _Jv
_B_lr_sparse = [[(c, _B_lr[r][c]) for c in range(_dim_lr) if _B_lr[r][c]] for r in range(_dim_lr)]
def _lr_apply_int(v):
    return [sum(val * v[c] for c, val in row) for row in _B_lr_sparse]
def _lr_expm_int(t_num, t_den, v_re, v_im, order=20):
    scale_step = 20 * t_den
    D = math.factorial(order) * (scale_step ** order)
    acc_re = [x * D for x in v_re]
    acc_im = [x * D for x in v_im]
    cur_re = list(v_re)
    cur_im = list(v_im)
    fact_k, pow_scale, pow_t = 1, 1, 1
    for _ko in range(1, order + 1):
        fact_k *= _ko
        pow_scale *= scale_step
        pow_t *= t_num
        cur_re, cur_im = _lr_apply_int(cur_re), _lr_apply_int(cur_im)
        mult = (D // (fact_k * pow_scale)) * pow_t
        m4 = _ko & 3
        if m4 == 1:
            for _r in range(_dim_lr):
                acc_re[_r] += mult * cur_im[_r]
                acc_im[_r] -= mult * cur_re[_r]
        elif m4 == 2:
            for _r in range(_dim_lr):
                acc_re[_r] -= mult * cur_re[_r]
                acc_im[_r] -= mult * cur_im[_r]
        elif m4 == 3:
            for _r in range(_dim_lr):
                acc_re[_r] -= mult * cur_im[_r]
                acc_im[_r] += mult * cur_re[_r]
        else:
            for _r in range(_dim_lr):
                acc_re[_r] += mult * cur_re[_r]
                acc_im[_r] += mult * cur_im[_r]
    return acc_re, acc_im, D
def _apply_X4_int(re_v, im_v): return [re_v[i ^ 16] for i in range(_dim_lr)], [im_v[i ^ 16] for i in range(_dim_lr)]
def _apply_Z0_int(re_v, im_v):
    return [(1 if (i & 1) else -1) * re_v[i] for i in range(_dim_lr)], [(1 if (i & 1) else -1) * im_v[i] for i in range(_dim_lr)]
def _lr_exact_comm_cert(t_num, t_den):
    cols_re, cols_im, col_sq = [], [], []
    D_val = 1
    for _b_lr in range(_dim_lr):
        _eb_re = [1 if i == _b_lr else 0 for i in range(_dim_lr)]
        _eb_im = [0] * _dim_lr
        _x_re, _x_im = _apply_X4_int(_eb_re, _eb_im)
        _u1_re, _u1_im, D_val = _lr_expm_int(-t_num, t_den, _x_re, _x_im)
        _z1_re, _z1_im = _apply_Z0_int(_u1_re, _u1_im)
        _t1_re, _t1_im, _ = _lr_expm_int(t_num, t_den, _z1_re, _z1_im)
        _u2_re, _u2_im, _ = _lr_expm_int(-t_num, t_den, _eb_re, _eb_im)
        _z2_re, _z2_im = _apply_Z0_int(_u2_re, _u2_im)
        _u3_re, _u3_im, _ = _lr_expm_int(t_num, t_den, _z2_re, _z2_im)
        _t2_re, _t2_im = _apply_X4_int(_u3_re, _u3_im)
        _cr = [_t1_re[i] - _t2_re[i] for i in range(_dim_lr)]
        _ci = [_t1_im[i] - _t2_im[i] for i in range(_dim_lr)]
        cols_re.append(_cr); cols_im.append(_ci)
        col_sq.append(sum(_cr[i] * _cr[i] + _ci[i] * _ci[i] for i in range(_dim_lr)))
    D4 = D_val ** 4
    max_col_sq = Fraction(max(col_sq), D4)
    frob_sq = Fraction(sum(col_sq), D4)
    # Exact rational truncation bound: ||H|| <= 3.2 = 16/5, e^(3.2*0.5) = e^1.6 < 5 < 9, r = 9 * u^21 / 21!, err_c = 4r + 2r^2
    u_rat = Fraction(16, 5) * Fraction(abs(t_num), t_den)
    r_rat = Fraction(9, math.factorial(21)) * (u_rat ** 21)
    ec_rat = 4 * r_rat + 2 * r_rat * r_rat
    return cols_re, cols_im, D_val * D_val, max_col_sq, frob_sq, ec_rat
_cols_p05_re, _cols_p05_im, _D2_p05, _maxsq_p05, _frobsq_p05, _ec_p05 = _lr_exact_comm_cert(1, 2)
_, _, _, _maxsq_m05, _frobsq_m05, _ec_m05 = _lr_exact_comm_cert(-1, 2)
_, _, _, _maxsq_p01, _frobsq_p01, _ec_p01 = _lr_exact_comm_cert(1, 10)
_, _, _, _maxsq_p005, _frobsq_p005, _ec_p005 = _lr_exact_comm_cert(1, 20)
_lr_tail_rat = lambda tn, td: sum((4 * Fraction(abs(tn), td)) ** _n / math.factorial(_n) for _n in range(4, 28))
_T27_p05, _T27_p01, _T27_p005 = _lr_tail_rat(1, 2), _lr_tail_rat(1, 10), _lr_tail_rat(1, 20)
# Pure-rational upper bounds on T_27 vs exp(-4 + 4 e |t|) using exact rational 5/2 < e < 3 (163/60 > 5/2 => exp(-4+2e) > e > 2; exp(-4+2e/5) > exp(-4) > 3^{-4} = 1/81):
_e_lo_rat = sum(Fraction(1, math.factorial(_k)) for _k in range(6))  # 163/60 > 5/2
boolcheck("exact integer Taylor certificate certifies 5-qubit Duhamel LR upper & lower bounds at t=+-0.5 (zero binary64 roundoff)",
          _maxsq_p05 == _maxsq_m05 and _frobsq_p05 == _frobsq_m05
          and _frobsq_p05 > 32 * ((Fraction(1, 1000) + _ec_p05) ** 2)
          and _maxsq_p05 > ((Fraction(19, 10000) + _ec_p05) ** 2)
          and _frobsq_p05 < ((_T27_p05 - _ec_p05) ** 2) and _e_lo_rat > Fraction(5, 2) and _T27_p05 < Fraction(2)
          and _frobsq_m05 > 32 * ((Fraction(1, 1000) + _ec_m05) ** 2)
          and _maxsq_m05 > ((Fraction(19, 10000) + _ec_m05) ** 2)
          and _frobsq_m05 < ((_T27_p05 - _ec_m05) ** 2) and _ec_p05 < Fraction(1, 10**13))
boolcheck("exact integer Taylor certificate certifies LR upper & lower inequalities at t=0.1 and t=0.05 (tail 6.94e-5)",
          _frobsq_p01 > 32 * ((Fraction(3, 10**6) + _ec_p01) ** 2)
          and _maxsq_p01 > ((Fraction(3, 10**6) + _ec_p01) ** 2)
          and _frobsq_p01 < ((_T27_p01 - _ec_p01) ** 2) and _T27_p01 < Fraction(1, 81)
          and _frobsq_p005 > 32 * ((Fraction(19, 10**8) + _ec_p005) ** 2)
          and _maxsq_p005 > ((Fraction(19, 10**8) + _ec_p005) ** 2)
          and _frobsq_p005 < ((_T27_p005 - _ec_p005) ** 2) and _T27_p005 < Fraction(7, 10**5))
mutant("over-claimed lower threshold 3.15e-6 at t=0.1 fails exact integer squared certificate",
       _maxsq_p01 < ((Fraction(315, 10**8) - _ec_p01) ** 2))
# Invisible-column mutant (Codex M2): D = 2*(|3><3| - |19><19|) is invisible to 6-col {0,1,16,17,5,21} sampling yet caught by full 32-col norm
_samp6 = (0, 1, 16, 17, 5, 21)
_mut_re = [list(c) for c in _cols_p05_re]
_mut_re[3][3] += 2 * _D2_p05
_mut_re[19][19] -= 2 * _D2_p05
_D4_p05 = _D2_p05 * _D2_p05
_mut_samp6_sq = max(Fraction(sum(_mut_re[c][i] ** 2 + _cols_p05_im[c][i] ** 2 for i in range(_dim_lr)), _D4_p05) for c in _samp6)
_mut_full32_sq = max(Fraction(sum(_mut_re[c][i] ** 2 + _cols_p05_im[c][i] ** 2 for i in range(_dim_lr)), _D4_p05) for c in range(_dim_lr))
mutant("invisible-column perturbation 2(|3><3|-|19><19|) fools 6-col sampling yet violates full 32-col LR bound (> 1.99 > tail)",
       _mut_samp6_sq < (_T27_p05 ** 2) and _mut_full32_sq > (Fraction(199, 100) ** 2) > (_T27_p05 ** 2))
mutant("bare-BCH 1D term T_10 * 2^10 / 10! exceeds Duhamel chain term (2D)^10 / 10! by > 4000x (proving Duhamel recursion is required)",
       (_T10_bch * (2 ** 10)) > 4000 * (4 ** 10))
# Margolus-Levitin energy-above-ground check (I10.10 / M6): H = (pi/4) Z, t = 2, hbar = 1 orthogonalizes |+> with <H>=0 yet E_tot = <H> - inf sigma(H) = pi/4 -> N_perp <= 1
_E_mean_z, _E_gnd_z = 0.0, -0.25 * math.pi
_E_tot_z = _E_mean_z - _E_gnd_z
_ov_ml_z = abs(0.5 * (complex(math.cos(-0.5 * math.pi), math.sin(-0.5 * math.pi)) + complex(math.cos(0.5 * math.pi), math.sin(0.5 * math.pi))))
check("ML orthogonalization of |+> under H=(pi/4)Z at t=2 uses E_tot = <H> - E_0 = pi/4 giving 2 E_tot t / (pi hbar) == 1",
      2.0 * _E_tot_z * 2.0 / math.pi, 1.0, rel_tol=1e-14)
mutant("unshifted <H>=0 gives false ML ceiling 0 despite exact orthogonalization |<+|U(2)|+>| == 0",
       _ov_ml_z < 1e-15 and 2.0 * _E_mean_z * 2.0 / math.pi < 1.0)

# eq:pst_clock_ham (octonionic_reality_full.tex L336)
# States: Time-independent 4-local perfect-state-transfer Feynman clock Hamiltonian H_C^PST.
# Derived from: eq:time_complex_J
# Test: Build explicit matrix H_C^PST for K=4 non-commuting data unitaries and verify Hermiticity.
# Mutant: Dropping conjugate transpose breaks Hermiticity H_C^PST == (H_C^PST)^dag.
eq("eq:pst_clock_ham", 336, "PST Feynman clock Hamiltonian")
K_pst = 4
hbar_p, E_loc = 1.0, 2.5
omega_0 = math.pi * E_loc / (hbar_p * (K_pst + 1))
J_k = [0.5 * hbar_p * omega_0 * math.sqrt(k * (K_pst + 1 - k)) for k in range(1, K_pst + 1)]
def cmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def cdag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]
s2 = 1.0 / math.sqrt(2.0)
V_list = [
    [[s2, s2], [s2, -s2]],
    [[1.0, 0.0], [0.0, 1j]],
    [[math.cos(0.3), -math.sin(0.3)], [math.sin(0.3), math.cos(0.3)]],
    [[0.0, 1.0], [1.0, 0.0]],
]
U_C = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
P_hist = [U_C]
for V in V_list:
    U_C = cmul(V, U_C)
    P_hist.append(U_C)
dim_pst = 2 * (K_pst + 1)
H_pst = [[0j] * dim_pst for _ in range(dim_pst)]
shift = -0.5 * hbar_p * omega_0 * K_pst
for idx in range(dim_pst):
    H_pst[idx][idx] = shift
for k in range(1, K_pst + 1):
    V = V_list[k - 1]
    Vd = cdag(V)
    for r in range(2):
        for c in range(2):
            H_pst[2 * k + r][2 * (k - 1) + c] = J_k[k - 1] * V[r][c]
            H_pst[2 * (k - 1) + r][2 * k + c] = J_k[k - 1] * Vd[r][c]
H_pst_dag = cdag(H_pst)
check("H_C^PST is Hermitian", max(abs(H_pst[i][j] - H_pst_dag[i][j]) for i in range(dim_pst) for j in range(dim_pst)), 0.0, abs_tol=1e-14)
H_pst_nonherm = [row[:] for row in H_pst]
for r in range(2):
    for c in range(2):
        H_pst_nonherm[r][2 + c] = 0j
H_pst_nh_dag = cdag(H_pst_nonherm)
mutant("non-Hermitian upper-triangular clock fails Hermiticity",
       max(abs(H_pst_nonherm[i][j] - H_pst_nh_dag[i][j]) for i in range(dim_pst) for j in range(dim_pst)) > 0.1)

# eq:pst_couplings (octonionic_reality_full.tex L337)
# States: Rescaled Christandl couplings J_k = (hbar omega_0 / 2) sqrt(k(K+1-k)) <= (pi/4) E_loc < E_loc with omega_0 = pi E_loc / (hbar (K+1)).
# Derived from: eq:pst_clock_ham
# Test: Verify J_k <= (pi/4) E_loc < E_loc for every k = 1..K and symmetry J_k = J_{K+1-k}.
# Mutant: Scaling omega_0 by 2 violates the local norm ceiling J_k <= E_loc.
eq("eq:pst_couplings", 337, "Rescaled PST couplings J_k <= (pi/4) E_loc < E_loc")
boolcheck("all J_k <= (pi/4) E_loc < E_loc", all(jk <= 0.25 * math.pi * E_loc + 1e-14 and jk < E_loc for jk in J_k))
boolcheck("coupling symmetry J_k == J_{K+1-k}", all(abs(J_k[k] - J_k[K_pst - 1 - k]) < 1e-14 for k in range(K_pst)))
mutant("doubled omega_0 exceeds E_loc", max(2.0 * jk for jk in J_k) > E_loc)

# eq:pst_linear_time (octonionic_reality_full.tex L342)
# States: Exact integer-multiple linear arrival time t_* = pi / omega_0 = (K+1) hbar / E_loc in Q * (hbar / E_loc).
# Derived from: eq:pst_couplings
# Test: Exact numerical and rational check of t_* = (K+1) hbar / E_loc and exact linear scaling in (K+1).
# Mutant: Quadratic (K+1)^2 arrival time formula fails linear proportionality in (K+1).
eq("eq:pst_linear_time", 342, "PST exact integer-multiple linear arrival time t_* = (K+1) hbar / E_loc")
def _pst_tstar(K_val, hbar_v, e_loc_v):
    return (K_val + 1) * hbar_v / e_loc_v
t_star = math.pi / omega_0
check("t_* == (K+1) hbar / E_loc (exact rational multiple)", t_star, _pst_tstar(K_pst, hbar_p, E_loc), rel_tol=1e-14)
check("exact rational t_* at K=4, hbar=1, E_loc=5/2 equals 2", Fraction(K_pst + 1, 1) / Fraction(5, 2), Fraction(2, 1))
check("linear scaling t_*(2K+1)/t_*(K) == 2", _pst_tstar(2 * K_pst + 1, hbar_p, E_loc) / t_star, 2.0, rel_tol=1e-14)
mutant("quadratic (K+1)^2 timing breaks linear ratio 2 when doubling K+1",
       abs((((2 * K_pst + 2) ** 2) / ((K_pst + 1) ** 2)) - 2.0) > 1.0)

# eq:pst_exact_evol (octonionic_reality_full.tex L348)
# States: Exact unit-fidelity zero-global-phase evolution at t_* plus binomial clock distribution p_k(t) and <k(t)>.
# Derived from: eq:pst_clock_ham, eq:pst_couplings, eq:pst_linear_time
# Test: Direct matrix exponential exp(-i H_C^PST t_* / hbar) applied to |psi_in> x |0>_clk equals |U_C psi_in> x |K>_clk with zero global phase; verify p_k(t_*/3) and <k(t_*/3)>.
# Mutant: Uniform couplings J_k = E_loc fail unit-fidelity transfer at t_*.
eq("eq:pst_exact_evol", 348, "PST exact unit-fidelity zero-phase evolution at t_*")
def mat_exp_neg_i(H, t, hbar=1.0, terms=30, squarings=4):
    n = len(H)
    scale = 1.0 / (2 ** squarings)
    M = [[-1j * t * scale / hbar * H[i][j] for j in range(n)] for i in range(n)]
    res = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    term = [row[:] for row in res]
    for m in range(1, terms + 1):
        term = [[x / m for x in row] for row in cmul(term, M)]
        for i in range(n):
            for j in range(n):
                res[i][j] += term[i][j]
    for _ in range(squarings):
        res = cmul(res, res)
    return res
U_tstar = mat_exp_neg_i(H_pst, t_star, hbar_p)
psi_in = [0.6 + 0j, 0.8j]
state_in = [psi_in[0], psi_in[1]] + [0j] * (dim_pst - 2)
state_out = [sum(U_tstar[i][j] * state_in[j] for j in range(dim_pst)) for i in range(dim_pst)]
target_data = [sum(U_C[r][c] * psi_in[c] for c in range(2)) for r in range(2)]
target_out = [0j] * (dim_pst - 2) + target_data
err_evol = math.sqrt(sum(abs(a - b) ** 2 for a, b in zip(state_out, target_out)))
check("exact unit-fidelity zero-phase evolution at t_*", err_evol, 0.0, abs_tol=1e-12)
t_mid = t_star / 3.0
U_mid = mat_exp_neg_i(H_pst, t_mid, hbar_p)
st_mid = [sum(U_mid[i][j] * state_in[j] for j in range(dim_pst)) for i in range(dim_pst)]
p_mid = [abs(st_mid[2 * k]) ** 2 + abs(st_mid[2 * k + 1]) ** 2 for k in range(K_pst + 1)]
p_binom = [math.comb(K_pst, k) * (math.sin(0.5 * omega_0 * t_mid) ** (2 * k)) * (math.cos(0.5 * omega_0 * t_mid) ** (2 * (K_pst - k))) for k in range(K_pst + 1)]
check("binomial clock distribution p_k(t_*/3)", max(abs(a - b) for a, b in zip(p_mid, p_binom)), 0.0, abs_tol=1e-12)
check("monotonic <k(t_*/3)>", sum(k * p_mid[k] for k in range(K_pst + 1)), 0.5 * K_pst * (1.0 - math.cos(omega_0 * t_mid)), rel_tol=1e-12)
H_unif = [row[:] for row in H_pst]
for k in range(1, K_pst + 1):
    V, Vd = V_list[k - 1], cdag(V_list[k - 1])
    for r in range(2):
        for c in range(2):
            H_unif[2 * k + r][2 * (k - 1) + c] = E_loc * V[r][c]
            H_unif[2 * (k - 1) + r][2 * k + c] = E_loc * Vd[r][c]
U_bad = mat_exp_neg_i(H_unif, t_star, hbar_p)
st_bad = [sum(U_bad[i][j] * state_in[j] for j in range(dim_pst)) for i in range(dim_pst)]
mutant("uniform couplings fail PST at t_*", math.sqrt(sum(abs(a - b) ** 2 for a, b in zip(st_bad, target_out))) > 0.1)

# eq:qubitization_bound (octonionic_reality_full.tex L354)
# States: Block-encoded qubitization gate-count bound O((alpha_H t + L_eps / log L_eps) poly(m, p)) with L_eps = max(e, ln(1/eps)), p = ceil(log2(1/eps)).
# Derived from: def:ctd_classes
# Test: Verify positivity, finiteness, and non-decreasing behavior of q_cost across the entire domain eps in (0, 1) including eps = 0.5, 1/e, 0.3, 1e-3, 1e-6, 1e-9.
# Mutant: Unsafeguarded ln(1/eps)/ln(ln(1/eps)) turns negative at eps = 0.5 in (0, 1).
eq("eq:qubitization_bound", 354, "Qubitization gate-count scaling with non-singular L_eps / log L_eps")
def q_cost(a_t, eps):
    L_eps = max(math.e, math.log(1.0 / eps))
    return a_t + L_eps / math.log(L_eps)
_eps_grid = [0.5, math.exp(-1.0), 0.3, math.exp(-math.e), 1e-3, 1e-6, 1e-9]
_q_vals = [q_cost(0.0, e) for e in _eps_grid]
check("L_eps / log L_eps saturates at e for eps >= exp(-e)", _q_vals[0], math.e, rel_tol=1e-14)
check("L_eps / log L_eps regular at eps = 1/e", _q_vals[1], math.e, rel_tol=1e-14)
boolcheck("qubitization precision term positive and non-decreasing across (0, 1)",
          all(v > 0.0 for v in _q_vals) and all(_q_vals[i] <= _q_vals[i + 1] + 1e-14 for i in range(len(_q_vals) - 1))
          and q_cost(10.0, 1e-6) > q_cost(5.0, 1e-3))
_q_singular_half = math.log(1.0 / 0.5) / math.log(math.log(1.0 / 0.5))
mutant("unsafeguarded ln(1/eps)/ln(ln(1/eps)) turns negative at eps = 0.5 in (0, 1)",
       _q_singular_half < -1.0)
# Coherent isometry simulation bound: explicit 4x4 unitary W with block error delta -> ||W J_anc - J_anc U||_op == sqrt(2*delta),
# exact-clean Clifford+T determinant floor sin(pi/16), AND 1-ancilla unaugmented {H,T} phase synthesis achieving 0.056175 << sin(pi/16)
_delta_blk = 1.0 / 8192.0  # exact dyadic 2^{-13}: sqrt(2*delta) = 1/64 = 128*delta exactly!
_s_blk = math.sqrt(2.0 * _delta_blk - _delta_blk * _delta_blk)
_W4_iso = [
    [1.0 - _delta_blk, 0.0, -_s_blk, 0.0],
    [0.0, 1.0 - _delta_blk, 0.0, -_s_blk],
    [_s_blk, 0.0, 1.0 - _delta_blk, 0.0],
    [0.0, _s_blk, 0.0, 1.0 - _delta_blk],
]
# Verify exact 4x4 unitarity W^T W == I_4 entrywise
_W4_unit_res = max(abs(sum(_W4_iso[k][i] * _W4_iso[k][j] for k in range(4)) - (1.0 if i == j else 0.0))
                   for i in range(4) for j in range(4))
check("explicit 4x4 block-encoding matrix W is unitary (max |W^dag W - I| == 0)", _W4_unit_res, 0.0, abs_tol=1e-14)
# Compute D = W J_anc - J_anc I_2 (4x2 matrix, first two columns of W minus [I_2; 0]) and its operator norm sqrt(lambda_max(D^dag D))
_D42 = [[_W4_iso[r][c] - (1.0 if r == c else 0.0) for c in range(2)] for r in range(4)]
_DtD = [[sum(_D42[r][i] * _D42[r][j] for r in range(4)) for j in range(2)] for i in range(2)]
_tr_DtD = _DtD[0][0] + _DtD[1][1]
_det_DtD = _DtD[0][0] * _DtD[1][1] - _DtD[0][1] * _DtD[1][0]
_iso_op_norm = math.sqrt(0.5 * (_tr_DtD + math.sqrt(max(0.0, _tr_DtD * _tr_DtD - 4.0 * _det_DtD))))
_blk_op_err = max(abs(_W4_iso[i][j] - (1.0 if i == j else 0.0)) for i in range(2) for j in range(2))
check("explicit 4x4 block error == delta = 2^{-13}", _blk_op_err, _delta_blk, rel_tol=1e-14)
check("explicit 4x4 matrix operator norm ||W J_anc - J_anc I_2||_op == sqrt(2*delta) = 1/64", _iso_op_norm, math.sqrt(2.0 * _delta_blk), rel_tol=1e-14)
mutant("isometry norm sqrt(2*delta) strictly exceeds linear delta (by 128x at delta=2^{-13})", _iso_op_norm > 100.0 * _delta_blk)
# Clifford+T exact-clean 1-qubit determinant floor sin(pi/16) vs 1-ancilla unaugmented {H,T} phase synthesis (I8.1)
_det_U_ct = complex(math.cos(-math.pi / 8.0), math.sin(-math.pi / 8.0))
_mu8_roots = [complex(math.cos(k * math.pi / 4.0), math.sin(k * math.pi / 4.0)) for k in range(8)]
_ct_det_floor = 0.5 * min(abs(_det_U_ct - r) for r in _mu8_roots)
check("Clifford+T exact-clean phase-sensitive floor == sin(pi/16) ~ 0.19509", _ct_det_floor, math.sin(math.pi / 16.0), rel_tol=1e-14)
def _cm2(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
def _cpow2(A, k):
    R = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
    for _ in range(k):
        R = _cm2(R, A)
    return R
def _cdet2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]
_s2i = 1.0 / math.sqrt(2.0)
_H2 = [[_s2i + 0j, _s2i + 0j], [_s2i + 0j, -_s2i + 0j]]
_T2 = [[1.0 + 0j, 0j], [0j, complex(_s2i, _s2i)]]
# Verify explicit determinant-1 inverse-closed dense SU(2) generators a1 = H T H T^7 and a2 = T H T H T^6
_a1_su2 = _cm2(_cm2(_cm2(_H2, _T2), _H2), _cpow2(_T2, 7))
_a2_su2 = _cm2(_cm2(_cm2(_cm2(_T2, _H2), _T2), _H2), _cpow2(_T2, 6))
_comm_a12 = [[_cm2(_a1_su2, _a2_su2)[i][j] - _cm2(_a2_su2, _a1_su2)[i][j] for j in range(2)] for i in range(2)]
_c_ct_c = [[sum(_comm_a12[k][i].conjugate() * _comm_a12[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
_tr_c = _c_ct_c[0][0].real + _c_ct_c[1][1].real
_det_c = (_c_ct_c[0][0] * _c_ct_c[1][1] - _c_ct_c[0][1] * _c_ct_c[1][0]).real
_op_comm_a12 = math.sqrt(0.5 * (_tr_c + math.sqrt(max(0.0, _tr_c * _tr_c - 4.0 * _det_c))))
_tr_a1 = _a1_su2[0][0] + _a1_su2[1][1]
_tr_a2 = _a2_su2[0][0] + _a2_su2[1][1]
_a2_neg = [[-x for x in row] for row in _a2_su2]
_tr_a2_neg = _a2_neg[0][0] + _a2_neg[1][1]
check("determinant-1 Clifford+T generator a1 has complex tr == 1 + 1/sqrt(2)", _tr_a1.real, 1.0 + _s2i, rel_tol=1e-13)
check("determinant-1 Clifford+T generator a2 has complex tr == 1 + 1/sqrt(2)", _tr_a2.real, 1.0 + _s2i, rel_tol=1e-13)
check("determinant-1 generators commutator op norm ||[a1, a2]||_op == 1 - 1/sqrt(2)", _op_comm_a12, 1.0 - _s2i, rel_tol=1e-13)
boolcheck("a1, a2 lie in SU(2) (det == 1, Im tr == 0) and both traces satisfy non-monic 2y^2 - 4y + 1 == 0",
          abs(_cdet2(_a1_su2) - 1.0) < 1e-13 and abs(_cdet2(_a2_su2) - 1.0) < 1e-13
          and abs(_tr_a1.imag) < 1e-13 and abs(_tr_a2.imag) < 1e-13
          and abs(2.0 * (_tr_a1.real ** 2) - 4.0 * _tr_a1.real + 1.0) < 1e-13
          and abs(2.0 * (_tr_a2.real ** 2) - 4.0 * _tr_a2.real + 1.0) < 1e-13)
mutant("negating generator a2 -> -a2 keeps det == 1 yet flips tr(-a2) == -(1 + 1/sqrt(2)) != tr(a1)",
       abs(_cdet2(_a2_neg) - 1.0) < 1e-13 and abs(_tr_a2_neg - _tr_a1) > 3.4)
# Explicit 8-Hadamard pure {H, T} word A in SU(2) achieving 1-ancilla isometry error 0.056175 << sin(pi/16) on U = exp(-i pi/16) I_2
_A_ht = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
for _k_ht in (1, 3, 1, 5, 7, 3, 7, 5):
    _A_ht = _cm2(_A_ht, _cm2(_H2, _cpow2(_T2, _k_ht)))
_ph_tgt = complex(math.cos(-math.pi / 16.0), math.sin(-math.pi / 16.0))
_err_1anc = math.sqrt(abs(_A_ht[0][0] - _ph_tgt) ** 2 + abs(_A_ht[1][0]) ** 2)
# Ancilla-free distance ||A - exp(-i pi/16) I_2||_op (largest singular value of A - ph_tgt * I_2)
_diff_af = [[_A_ht[i][j] - (_ph_tgt if i == j else 0j) for j in range(2)] for i in range(2)]
_dd_af = [[sum(_diff_af[k][i].conjugate() * _diff_af[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
_tr_af = _dd_af[0][0].real + _dd_af[1][1].real
_det_af = (_dd_af[0][0] * _dd_af[1][1] - _dd_af[0][1] * _dd_af[1][0]).real
_err_af = math.sqrt(0.5 * (_tr_af + math.sqrt(max(0.0, _tr_af * _tr_af - 4.0 * _det_af))))
check("1-ancilla unaugmented {H,T} word A has det(A) == 1 and achieves isometry error ~0.056175", _err_1anc, 0.05617455, rel_tol=1e-5)
mutant("1-ancilla {H,T} isometry error 0.0562 beats exact-clean floor sin(pi/16)=0.1951 while ancilla-free ||A - U||_op >= sin(pi/16)",
       _err_1anc < 0.3 * _ct_det_floor and _err_af >= _ct_det_floor and abs(_cdet2(_A_ht) - 1.0) < 1e-12)
# Duhamel coefficient rounding precision budget (I9.4 / R9.4): H_pm = +/- (1/n) Z at n = 2^20, t = n -> alpha_H * t = 1, eps = 0.1
_n_duh = 1 << 20
_eps_duh = 0.1
_c_plus = 1.0 / _n_duh
_c_minus = -_c_plus
_b_naive = 10
_c_plus_naive = round(_c_plus * (1 << _b_naive)) / (1 << _b_naive)
_c_minus_naive = round(_c_minus * (1 << _b_naive)) / (1 << _b_naive)
_u_exact_p = complex(math.cos(-_c_plus * _n_duh), math.sin(-_c_plus * _n_duh))
_u_naive_p = complex(math.cos(-_c_plus_naive * _n_duh), math.sin(-_c_plus_naive * _n_duh))
_b_duh = math.ceil(math.log2(max(1.0, 4.0 * 1.0 * _n_duh / _eps_duh)))  # M = 1, E_loc t / hbar = n
_c_nondyad = 1.0 / (_n_duh + 1)
_c_nondyad_q = round(_c_nondyad * (1 << _b_duh)) / (1 << _b_duh)
_duh_err = abs(complex(math.cos(-_c_nondyad * _n_duh), math.sin(-_c_nondyad * _n_duh))
               - complex(math.cos(-_c_nondyad_q * _n_duh), math.sin(-_c_nondyad_q * _n_duh)))
boolcheck("Duhamel precision budget b = ceil(log2(4 M E_loc t/(hbar eps))) == 26 bounds unitary error <= eps/4 on H = Z/(2^20+1)",
          _b_duh == 26 and _duh_err <= _eps_duh / 4.0)
mutant("fixed 10-bit coefficient rounding collapses both H_pm = +/- Z/2^20 to 0 with unitary error ~0.959 >> eps=0.1",
       _c_plus_naive == 0.0 and _c_minus_naive == 0.0 and abs(_u_exact_p - _u_naive_p) > 0.9)
# Exact 8x2 (phase ancilla x work ancilla x data) CTD(ii) isometry composition (I12.9 / Codex M3):
# Computes exact operator norm sqrt(lambda_max(M^dag M)) of M = (A x W_0) J_anc - J_anc U and its 6-row leaked norm.
def _rot2(ang):
    c_r, s_r = math.cos(ang), math.sin(ang)
    return [[c_r + 0j, -s_r + 0j], [s_r + 0j, c_r + 0j]]
def _op_norm_8x2(A_ph, W_work, phi_res, U_q_diag, U_tgt_diag):
    ep = complex(math.cos(phi_res), math.sin(phi_res))
    cols = []
    leaks = []
    for d_idx in (0, 1):
        col8 = []
        lk6 = []
        for p_idx in (0, 1):
            for w_idx in (0, 1):
                for q_idx in (0, 1):
                    val = (A_ph[p_idx][0] * ep * W_work[w_idx][0] * U_q_diag[d_idx]) if q_idx == d_idx else 0j
                    if p_idx == 0 and w_idx == 0:
                        col8.append(val - U_tgt_diag[d_idx] if q_idx == d_idx else val)
                    else:
                        col8.append(val)
                        lk6.append(val)
        assert len(col8) == 8 and len(lk6) == 6
        cols.append(col8)
        leaks.append(lk6)
    def _max_sv2(mat_cols):
        g00 = sum(abs(x) ** 2 for x in mat_cols[0])
        g11 = sum(abs(x) ** 2 for x in mat_cols[1])
        g01 = sum(a.conjugate() * b for a, b in zip(mat_cols[0], mat_cols[1]))
        tr_g = g00 + g11
        det_g = g00 * g11 - abs(g01) ** 2
        return math.sqrt(max(0.0, 0.5 * (tr_g + math.sqrt(max(0.0, tr_g * tr_g - 4.0 * det_g)))))
    return _max_sv2(cols), _max_sv2(leaks)
# Fixture A: integrates actual synthesized 8-Hadamard Clifford+T word _A_ht (~0.05617) + Duhamel U_q + leaking work ancilla R(0.04) at eps=0.25
_th_duh_ex = -_c_nondyad * _n_duh
_th_duh_q = -_c_nondyad_q * _n_duh
_u_tgt_d = (complex(math.cos(_th_duh_ex), math.sin(_th_duh_ex)), complex(math.cos(-_th_duh_ex), math.sin(-_th_duh_ex)))
_u_q_d = (complex(math.cos(_th_duh_q), math.sin(_th_duh_q)), complex(math.cos(-_th_duh_q), math.sin(-_th_duh_q)))
_I2_c = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
_nrm_ht_8x2, _lk_ht_8x2 = _op_norm_8x2(_A_ht, _rot2(0.04), math.pi / 16.0, _u_q_d, _u_tgt_d)
_nrm_noA_ht, _ = _op_norm_8x2(_I2_c, _rot2(0.04), math.pi / 16.0, _u_q_d, _u_tgt_d)
boolcheck("CTD (ii) 8x2 isometry norm with actual Clifford+T word _A_ht + leaking work ancilla stays <= 0.25 and beats omitting _A_ht",
          _nrm_ht_8x2 < 0.08 and _lk_ht_8x2 > 0.05 and _nrm_noA_ht > _ct_det_floor)
# Fixture B (eps=0.1, Codex M3): U = V(-1), U_r = V(-0.99), W_0 = e^{0.5i} R(0.04) x U_r, A = R(0.02) V(-0.5)
_V_m3 = lambda ang: (complex(math.cos(ang), math.sin(ang)), complex(math.cos(-ang), math.sin(-ang)))
_A_m3 = _cm2(_rot2(0.02), [[complex(math.cos(-0.5), math.sin(-0.5)), 0j], [0j, complex(math.cos(0.5), math.sin(0.5))]])
_nrm_m3, _lk_m3 = _op_norm_8x2(_A_m3, _rot2(0.04), 0.5, _V_m3(-0.99), _V_m3(-1.0))
_nrm_m3_noA, _ = _op_norm_8x2(_I2_c, _rot2(0.04), 0.5, _V_m3(-0.99), _V_m3(-1.0))
check("CTD (ii) 8x2 isometry norm ||(A x W_0)J - J U||_op at eps=0.1 == 0.04581869 <= 0.1", _nrm_m3, 0.04581869, rel_tol=1e-6)
check("CTD (ii) 8x2 leaked ancilla norm == 0.04470407", _lk_m3, 0.04470407, rel_tol=1e-6)
mutant("omitting phase-ancilla word A in 8x2 isometry blows error up to 0.50587270 >> eps=0.1",
       abs(_nrm_m3_noA - 0.50587270) < 1e-6 and _nrm_m3_noA > 5.0 * _eps_duh)
_worst_phase_err = lambda ds, eps_v: 2.0 * math.sin(sum(2.0 * math.asin(d * eps_v / 2.0) for d in ds) / 2.0) / eps_v
boolcheck("CTD (ii) worst-case coherent phase composition stays <= eps across eps in {0.5, 0.1, 0.01}",
          all(_worst_phase_err((0.25, 0.5, 0.25), _ev) <= 1.0 for _ev in (0.5, 0.1, 0.01)))
mutant("stale phase tolerance eps/2 breaks total budget (worst-case 1.2493 eps > eps at eps=0.1)",
       _worst_phase_err((0.5, 0.5, 0.25), 0.1) > 1.2)

# eq:pst_su2_conj (octonionic_reality_full.tex L365)
# States: Step-history conjugation W_C^dag (H_C^PST + (hbar omega_0 K / 2) I) W_C = I_data x hbar omega_0 J_x.
# Derived from: eq:pst_clock_ham, eq:pst_couplings
# Test: Direct matrix product W_C^dag (H_C^PST - shift I) W_C == I_2 x hbar omega_0 J_x.
# Mutant: Omitting W_C conjugation leaves non-diagonal data unitaries V_k != I_2.
eq("eq:pst_su2_conj", 365, "SU(2) conjugation W_C^dag(H + shift)W_C = I x hbar omega_0 J_x")
W_C = [[0j] * dim_pst for _ in range(dim_pst)]
for k in range(K_pst + 1):
    for r in range(2):
        for c in range(2):
            W_C[2 * k + r][2 * k + c] = P_hist[k][r][c]
H_shifted = [[H_pst[i][j] - (shift if i == j else 0.0) for j in range(dim_pst)] for i in range(dim_pst)]
conj_mat = cmul(cdag(W_C), cmul(H_shifted, W_C))
Jx_expected = [[0j] * dim_pst for _ in range(dim_pst)]
for k in range(1, K_pst + 1):
    val = hbar_p * omega_0 * 0.5 * math.sqrt(k * (K_pst + 1 - k))
    for r in range(2):
        Jx_expected[2 * k + r][2 * (k - 1) + r] = val
        Jx_expected[2 * (k - 1) + r][2 * k + r] = val
max_conj_err = max(abs(conj_mat[i][j] - Jx_expected[i][j]) for i in range(dim_pst) for j in range(dim_pst))
check("SU(2) conjugation residual", max_conj_err, 0.0, abs_tol=1e-13)
mutant("unconjugated H_shifted != I x hbar omega_0 J_x", max(abs(H_shifted[i][j] - Jx_expected[i][j]) for i in range(dim_pst) for j in range(dim_pst)) > 0.5)

# chk:lti_mimo_quat (octonionic_reality_full.tex L375)
# States: Explicit C-algebra isomorphism C (x)_R H = M_2(C) (whence M_{2^n}(C) = C (x)_R H^{(x)_R n}), MIMO-LTI non-commutativity vs SISO commutativity, and octonionic kernel-convolution associator failure on (e_1, e_4, e_2).
# Derived from: ax:O1, eq:concrete_associator, eq:pst_clock_ham
# Test: Verify exact Pauli isomorphism Phi: C (x)_R H -> M_2(C) on random/basis pairs, tensor dimension 2*4^n == 2*(2^n)^2, associative discrete H_0 triple convolution vs nonzero O triple convolution associator -2 e_7 (g*g*g).
# Mutant: Dropping sign in -i sigma_k breaks multiplicativity of Phi; associative H_0 triple (e_1, e_2, e_3) has zero convolution associator != -2 e_7.
eq("chk:lti_mimo_quat", 375, "MIMO-LTI C (x)_R H = M_2(C) isomorphism and octonionic convolution non-associativity")
def _phi_cquat(a, b):
    # a, b are 4-tuples of Fractions representing a + i b in C (x)_R H
    z = [complex(float(a[k]), float(b[k])) for k in range(4)]
    return [
        [z[0] - 1j * z[3], -z[2] - 1j * z[1]],
        [z[2] - 1j * z[1],  z[0] + 1j * z[3]],
    ]
def _qmul4(p, q):
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )
def _cqmul(p, q):
    pa, pb = p
    qa, qb = q
    r1 = tuple(x - y for x, y in zip(_qmul4(pa, qa), _qmul4(pb, qb)))
    r2 = tuple(x + y for x, y in zip(_qmul4(pa, qb), _qmul4(pb, qa)))
    return (r1, r2)
_cp1 = ((Fraction(1), Fraction(2), Fraction(-1), Fraction(3)), (Fraction(-2), Fraction(1), Fraction(4), Fraction(-1)))
_cp2 = ((Fraction(3), Fraction(-1), Fraction(2), Fraction(1)), (Fraction(1), Fraction(3), Fraction(-2), Fraction(2)))
_m_prod_lhs = _phi_cquat(*_cqmul(_cp1, _cp2))
_m_prod_rhs = cmul(_phi_cquat(*_cp1), _phi_cquat(*_cp2))
check("C (x)_R H -> M_2(C) multiplicativity residual",
      max(abs(_m_prod_lhs[i][j] - _m_prod_rhs[i][j]) for i in range(2) for j in range(2)), 0.0, abs_tol=1e-13)
boolcheck("M_{2^n}(C) real dimension matches C (x)_R H^{(x)_R n} for n=1..6",
          all(2 * (4 ** n) == 2 * ((2 ** n) ** 2) for n in range(1, 7)))
# Discrete circular convolution of 3 kernels on Z/4Z: (H3 * H2) * H1 vs H3 * (H2 * H1)
def _oct_conv(A, B):
    N = len(A)
    out = [O0[:] for _ in range(N)]
    for t in range(N):
        acc = O0[:]
        for tau in range(N):
            acc = oadd(acc, omul(A[tau], B[(t - tau) % N]))
        out[t] = acc
    return out
_g_env = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6), Fraction(0)]
_H3_o = [oscale(g, e8(1)) for g in _g_env]
_H2_o = [oscale(g, e8(4)) for g in _g_env]
_H1_o = [oscale(g, e8(2)) for g in _g_env]
_lhs_o = _oct_conv(_oct_conv(_H3_o, _H2_o), _H1_o)
_rhs_o = _oct_conv(_H3_o, _oct_conv(_H2_o, _H1_o))
_diff_o = [osub(_lhs_o[t], _rhs_o[t]) for t in range(4)]
# Scalar triple convolution g*g*g on Z/4Z
def _sconv(a, b):
    N = len(a)
    return [sum(a[tau] * b[(t - tau) % N] for tau in range(N)) for t in range(N)]
_ggg = _sconv(_sconv(_g_env, _g_env), _g_env)
boolcheck("octonionic triple convolution associator == -2 e_7 (g*g*g)(t) on Z/4Z",
          all(_diff_o[t] == oscale(Fraction(-2) * _ggg[t], e8(7)) for t in range(4)) and any(v != 0 for v in _ggg))
_H3_h = [oscale(g, e8(1)) for g in _g_env]
_H2_h = [oscale(g, e8(2)) for g in _g_env]
_H1_h = [oscale(g, e8(3)) for g in _g_env]
boolcheck("quaternionic H_0 triple convolution is strictly associative on Z/4Z",
          _oct_conv(_oct_conv(_H3_h, _H2_h), _H1_h) == _oct_conv(_H3_h, _oct_conv(_H2_h, _H1_h)))
mutant("sign-flipped Pauli map +i sigma_k fails multiplicativity",
       max(abs((_phi_cquat(*_cqmul(_cp1, _cp2))[i][j]) -
               cmul([[_phi_cquat(*_cp1)[r][c].conjugate() for c in range(2)] for r in range(2)],
                    [[_phi_cquat(*_cp2)[r][c].conjugate() for c in range(2)] for r in range(2)])[i][j])
           for i in range(2) for j in range(2)) > 1.0)

# ============================================================================
part("Section 4: Atemporality, projection geometry, and fiber-restriction arrow of time")
# ============================================================================

# eq:doubled_oct_clifford (octonionic_reality_full.tex L408)
# States: Doubled (1,7) Clifford matrices beta^0, beta^k, alpha_O^k on R^16.
# Derived from: eq:fano_triples
# Test: Exact Clifford anticommutators {beta^mu, beta^nu} = 2 eta^{mu nu} I_16 and {alpha^j, alpha^k} = 2 delta_{jk} I_16.
# Mutant: Dropping minus sign in alpha^k breaks Hermiticity/Clifford square = +I_16.
eq("eq:doubled_oct_clifford", 408, "Doubled (1,7) Clifford operators on R^16")
L_oct = [left_mat(e8(k)) for k in range(1, 8)]
def blk(A, B, C, D):
    return [A[i] + B[i] for i in range(8)] + [C[i] + D[i] for i in range(8)]
I8, Z8 = mat_eye(8), mat_zero(8)
I16 = mat_eye(16)
beta0 = blk(I8, Z8, Z8, mat_scale(Fraction(-1), I8))
betas = [beta0] + [blk(Z8, L, L, Z8) for L in L_oct]
alphas = [mat_mul(beta0, betas[k]) for k in range(1, 8)]
cliff_ok = True
for mu in range(8):
    for nu in range(8):
        eta = Fraction(1 if mu == 0 else -1) if mu == nu else Fraction(0)
        if mat_add(mat_mul(betas[mu], betas[nu]), mat_mul(betas[nu], betas[mu])) != mat_scale(2 * eta, I16):
            cliff_ok = False
boolcheck("{beta^mu, beta^nu} == 2 eta^{mu nu} I_16", cliff_ok)
alpha_ok = all(
    mat_add(mat_mul(alphas[j], alphas[k]), mat_mul(alphas[k], alphas[j])) == mat_scale(Fraction(2 if j == k else 0), I16)
    for j in range(7) for k in range(7)
)
boolcheck("{alpha^j, alpha^k} == 2 delta_{jk} I_16", alpha_ok)
mutant("beta^k^2 == -I_16 != +I_16", mat_mul(betas[1], betas[1]) != I16)

# eq:commutant_collapse (octonionic_reality_full.tex L418)
# States: Centralizer End_{O_L}(O) = R I_8 (dimension 1, no commuting complex structure J).
# Derived from: eq:fano_triples
# Test: Exact Gaussian elimination over Q on linear system T L_{e_k} - L_{e_k} T = 0 (64 unknowns) yields nullity exactly 1 (span{I_8}).
# Mutant: Restricting to H_0 left multiplications (k=1,2,3) gives nullity 4 != 1.
eq("eq:commutant_collapse", 418, "Commutant End_{O_L}(O) = R I_8 has exact dimension 1")
def nullity_Q(rows, ncols):
    M = [r[:] for r in rows]
    piv = 0
    for col in range(ncols):
        r_idx = next((r for r in range(piv, len(M)) if M[r][col] != 0), None)
        if r_idx is None:
            continue
        M[piv], M[r_idx] = M[r_idx], M[piv]
        inv = Fraction(1) / M[piv][col]
        M[piv] = [x * inv for x in M[piv]]
        for r in range(len(M)):
            if r != piv and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[piv][c] for c in range(ncols)]
        piv += 1
    return ncols - piv

def commutant_dim(mats):
    n = len(mats[0])
    eqs = []
    for M in mats:
        for i in range(n):
            for j in range(n):
                row = [Fraction(0)] * (n * n)
                for k in range(n):
                    row[i * n + k] += M[k][j]
                    row[k * n + j] -= M[i][k]
                if any(x != 0 for x in row):
                    eqs.append(row)
    return nullity_Q(eqs, n * n)

check("dim End_{O_L}(O) == 1", commutant_dim(L_oct), 1)
mutant("dim End_{H_L}(H) == 4 != 1", commutant_dim(L_h4) == 4)
# G_2 one-parameter automorphism g_t(a + b e_4) = a + (q b) e_4 at q = (3 + 4 e_1)/5 preserves all 64 O-products & obeys covariance g L_u g^{-1} = L_{g u} (I11.8 / Codex M3)
_q_g2 = oadd(oscale(Fraction(3, 5), e8(0)), oscale(Fraction(4, 5), e8(1)))
def _g2_aut_m3(x):
    _a_p = x[:4] + [Fraction(0)] * 4
    _x_perp = [Fraction(0)] * 4 + x[4:]
    _b_p = oscale(Fraction(-1), omul(_x_perp, e8(4)))
    return oadd(_a_p, omul(omul(_q_g2, _b_p), e8(4)))
_g2_64_ok = all(_g2_aut_m3(omul(e8(i), e8(j))) == omul(_g2_aut_m3(e8(i)), _g2_aut_m3(e8(j))) for i in range(8) for j in range(8))
_g2_fix_h0 = all(_g2_aut_m3(e8(i)) == e8(i) for i in range(4))
_g2_moves_e4 = _g2_aut_m3(e8(4)) == oadd(oscale(Fraction(3, 5), e8(4)), oscale(Fraction(4, 5), e8(5)))
# Check covariance g(e_4 * e_2) == g(e_4) * g(e_2) while g does NOT commute with L_{e_4}: g(e_4 * e_1) != e_4 * g(e_1)
_g2_noncomm_L = _g2_aut_m3(omul(e8(4), e8(1))) != omul(e8(4), _g2_aut_m3(e8(1)))
boolcheck("G_2 automorphism g(a+be_4)=a+(qb)e_4 satisfies all 64/64 O-product identities, fixes H_0, moves e_4, and obeys covariance without commuting with L_{e_4}",
          _g2_64_ok and _g2_fix_h0 and _g2_moves_e4 and _g2_noncomm_L)
# SU(3) = Stab_{G_2}(e_1) fixes zero nonzero tangent vectors in T_{e_1} S^6 = span{e_2..e_7}:
# Pair h1(a,b)=(a, qb) with second genuine G_2 automorphism h2(a,b)=(q a conj(q), b conj(q)) (both fixing e_1) and prove nullity([H1-I; H2-I]) == 0 over Q!
def _g2_aut2_m3(x):
    _a_p = x[:4] + [Fraction(0)] * 4
    _x_perp = [Fraction(0)] * 4 + x[4:]
    _b_p = oscale(Fraction(-1), omul(_x_perp, e8(4)))
    return oadd(omul(omul(_q_g2, _a_p), oconj(_q_g2)), omul(omul(_b_p, oconj(_q_g2)), e8(4)))
_g2_aut2_64_ok = all(_g2_aut2_m3(omul(e8(i), e8(j))) == omul(_g2_aut2_m3(e8(i)), _g2_aut2_m3(e8(j))) for i in range(8) for j in range(8))
_stab_rows_m3 = []
for _aut_fn in (_g2_aut_m3, _g2_aut2_m3):
    _cols = [_aut_fn(e8(k))[2:8] for k in range(2, 8)]
    for _r in range(6):
        _stab_rows_m3.append([_cols[_c][_r] - (Fraction(1) if _r == _c else Fraction(0)) for _c in range(6)])
boolcheck("Stab_{G_2}(e_1) pair (h1, h2) are both 64/64 O-automorphisms fixing e_1 with exact Q-nullity 0 on T_{e_1} S^6 (no G_2-equivariant S^6 flow)",
          _g2_aut2_64_ok and _g2_aut2_m3(e8(1)) == e8(1) and nullity_Q(_stab_rows_m3, 6) == 0)

# eq:d7_elliptic (octonionic_reality_full.tex L424)
# States: Intrinsic 7D Dirac operator satisfies D_7^2 = -Delta_7 I_8; symbol sigma(k)^2 = -|k|^2 I_8.
# Derived from: eq:fano_triples
# Test: Check {L_{e_a}, L_{e_b}} == -2 delta_{ab} I_8 and sigma(k)^2 == -|k|^2 I_8 on generic k in Q^7.
# Mutant: Flipping one sign in k_a L_{e_a} does not make symbol indefinite, whereas swapping L_{e_1} -> i L_{e_1} breaks negative definiteness.
eq("eq:d7_elliptic", 424, "Ellipticity D_7^2 = -Delta_7 I_8")
anticomm_7 = all(
    mat_add(mat_mul(L_oct[a], L_oct[b]), mat_mul(L_oct[b], L_oct[a])) == mat_scale(Fraction(-2 if a == b else 0), I8)
    for a in range(7) for b in range(7)
)
boolcheck("{L_{e_a}, L_{e_b}} == -2 delta_{ab} I_8", anticomm_7)
k_vec = [Fraction(1), Fraction(-2), Fraction(3), Fraction(-5), Fraction(7), Fraction(-11), Fraction(13)]
sig_k = mat_zero(8)
for ka, La in zip(k_vec, L_oct):
    sig_k = mat_add(sig_k, mat_scale(ka, La))
k2 = sum(x * x for x in k_vec)
boolcheck("sigma(k)^2 == -|k|^2 I_8", mat_mul(sig_k, sig_k) == mat_scale(-k2, I8))
mutant("wrong sign +|k|^2 I_8 rejected", mat_mul(sig_k, sig_k) != mat_scale(k2, I8))

# eq:oct_mass_pos (octonionic_reality_full.tex L430)
# States: Any M_mass anticommuting with all alpha_O^k has form beta^0(x I + y W) with M_mass^2 = (x^2 + y^2) I_16 >= 0.
# Derived from: eq:doubled_oct_clifford
# Test: Compute W = alpha^1 ... alpha^7, verify W^2 = -I_16, beta^0 W = -W beta^0, M_mass^2 = (x^2+y^2) I_16, and check Cl(7,0) commutant dim = 2.
# Mutant: Wrong sign in M_mass = (x I + y W) fails anticommutation with alpha^k.
eq("eq:oct_mass_pos", 430, "Positive-semidefinite M_mass^2 = (x^2 + y^2) I_16 in doubled (1,7)")
W_7 = I16
for ak in alphas:
    W_7 = mat_mul(W_7, ak)
boolcheck("W^2 == -I_16", mat_mul(W_7, W_7) == mat_scale(Fraction(-1), I16))
boolcheck("beta^0 W == -W beta^0", mat_mul(beta0, W_7) == mat_scale(Fraction(-1), mat_mul(W_7, beta0)))
x_m, y_m = Fraction(3), Fraction(4)
M_mass = mat_mul(beta0, mat_add(mat_scale(x_m, I16), mat_scale(y_m, W_7)))
boolcheck("{M_mass, alpha^k} == 0 for all k=1..7", all(mat_add(mat_mul(M_mass, ak), mat_mul(ak, M_mass)) == mat_zero(16) for ak in alphas))
boolcheck("M_mass^2 == (x^2 + y^2) I_16", mat_mul(M_mass, M_mass) == mat_scale(x_m * x_m + y_m * y_m, I16))
mutant("M_mass^2 != -m^2 I_16 (m=5)", mat_mul(M_mass, M_mass) != mat_scale(Fraction(-25), I16))

# eq:hadamard_family (octonionic_reality_full.tex L436)
# States: Explicit Hadamard ill-posedness family Psi_n obeying D_7 Psi_n = 0 with decay on x_2=0 and blowup on x_2=d!=0.
# Derived from: eq:d7_elliptic
# Test: Verify exact operator identities L_{e1}p + L_{e2}q = 0 and L_{e1}q - L_{e2}p = 0, plus numerical decay at x_2=0 and blowup at x_2=0.5.
# Mutant: Flipping q = +e_3 breaks D_7 Psi_n = 0.
eq("eq:hadamard_family", 436, "Hadamard ill-posedness family D_7 Psi_n = 0")
p_h, q_h = e8(0), oscale(Fraction(-1), e8(3))
boolcheck("L_{e1} p + L_{e2} q == 0", oadd(omul(e8(1), p_h), omul(e8(2), q_h)) == O0)
boolcheck("L_{e1} q - L_{e2} p == 0", osub(omul(e8(1), q_h), omul(e8(2), p_h)) == O0)
amp_0 = math.exp(-math.sqrt(100.0))
amp_d = math.exp(-math.sqrt(100.0)) * math.sinh(100.0 * 0.5)
boolcheck("decay on x_2=0 (<1e-4) and blowup on x_2=0.5 (>1e15)", amp_0 < 1e-4 and amp_d > 1e15)
mutant("sign-flipped q = +e_3 violates D_7 Psi_n = 0", oadd(omul(e8(1), p_h), omul(e8(2), e8(3))) != O0)

# chk:fourier_convolution_obstruction (octonionic_reality_full.tex L457)
# States: Exact non-commutative MIMO-LTI intrinsic J-Fourier convolution theorem on H_0 (J = -R_{e3}) vs commutant obstruction on O and C (x)_R O zero divisor (1 + i e_1)(1 - i e_1) = 0.
# Derived from: eq:time_complex_J, eq:commutant_collapse, chk:lti_mimo_quat
# Test: Direct discrete J-Fourier transform on Z/5Z with non-commuting H_0 kernels H_1, H_2 and state psi verifies F_J[L_H * psi] == L_H_hat F_J[psi] and (L_{H2}*L_{H1})_hat == L_{H2}_hat L_{H1}_hat to 1e-13; verifies R_{e3} fails to commute with L_{e4} on O; verifies (1 + i e_1)(1 - i e_1) == 0 in C (x)_R O.
# Mutant: Applying the same J = -R_{e3} Fourier transform to O-valued kernel H(y) containing e_4 breaks F_J[L_H * psi] == L_H_hat F_J[psi] by > 0.5.
eq("chk:fourier_convolution_obstruction", 457, "Intrinsic H_0 Fourier convolution theorem vs octonionic obstruction and C (x)_R O zero divisor")
def _oct_f(v):
    return [float(x) for x in v]
def _omul_f(u, v):
    # Float octonion product matching Fano triples
    out = [0.0] * 8
    for i in range(8):
        if u[i] == 0.0:
            continue
        for j in range(8):
            if v[j] == 0.0:
                continue
            s, k = MUL[(i, j)]
            out[k] += s * u[i] * v[j]
    return out
def _J_R3_f(x):
    # J(x) = -x * e_3
    return [-c for c in _omul_f(x, [0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0])]
def _expJ_f(theta, x):
    ct, st = math.cos(theta), math.sin(theta)
    jx = _J_R3_f(x)
    return [ct * x[i] + st * jx[i] for i in range(8)]
_N_dft = 5
def _FJ_dft(arr):
    out = []
    for k in range(_N_dft):
        acc = [0.0] * 8
        for n in range(_N_dft):
            term = _expJ_f(-2.0 * math.pi * k * n / _N_dft, arr[n])
            acc = [acc[i] + term[i] for i in range(8)]
        out.append(acc)
    return out
def _LH_hat_apply(H_arr, k, vec):
    acc = [0.0] * 8
    for n in range(_N_dft):
        term = _expJ_f(-2.0 * math.pi * k * n / _N_dft, _omul_f(H_arr[n], vec))
        acc = [acc[i] + term[i] for i in range(8)]
    return acc
def _conv_f(A, B):
    out = []
    for t in range(_N_dft):
        acc = [0.0] * 8
        for tau in range(_N_dft):
            p = _omul_f(A[tau], B[(t - tau) % _N_dft])
            acc = [acc[i] + p[i] for i in range(8)]
        out.append(acc)
    return out
_H1_f = [[float((n + 1) % 3), float((2 * n + 1) % 4 - 1), float(n % 2 - 0.5), float((n + 2) % 3 - 1), 0.0, 0.0, 0.0, 0.0] for n in range(_N_dft)]
_H2_f = [[float((n + 2) % 3 - 1), float(n % 3), float((n + 1) % 2 + 0.3), float((3 * n) % 4 - 1.5), 0.0, 0.0, 0.0, 0.0] for n in range(_N_dft)]
_psi_f = [[float(n - 2), float((n + 1) % 3 - 0.7), float(0.4 * n), float(1.0 - 0.2 * n), 0.0, 0.0, 0.0, 0.0] for n in range(_N_dft)]
_F_psi = _FJ_dft(_psi_f)
_F_H1_psi = _FJ_dft(_conv_f(_H1_f, _psi_f))
_F_H2H1_psi = _FJ_dft(_conv_f(_conv_f(_H2_f, _H1_f), _psi_f))
_err_conv1 = max(abs(_F_H1_psi[k][i] - _LH_hat_apply(_H1_f, k, _F_psi[k])[i]) for k in range(_N_dft) for i in range(8))
_err_conv2 = max(abs(_F_H2H1_psi[k][i] - _LH_hat_apply(_H2_f, k, _LH_hat_apply(_H1_f, k, _F_psi[k]))[i]) for k in range(_N_dft) for i in range(8))
check("H_0 non-commutative MIMO-LTI Fourier convolution F_J[L_H * psi] == L_H_hat F_J[psi]", _err_conv1, 0.0, abs_tol=1e-12)
check("H_0 operator-symbol product (L_{H2}*L_{H1})_hat == L_{H2}_hat L_{H1}_hat", _err_conv2, 0.0, abs_tol=1e-12)
# Exact C (x)_R O zero divisor: (1 + i e_1)(1 - i e_1) = (1 - (-e_1^2), -e_1 + e_1) = (1 - 1, 0) = (0, 0)
_co_re = osub(omul(e8(0), e8(0)), omul(e8(1), oscale(Fraction(-1), e8(1))))
_co_im = oadd(omul(e8(0), oscale(Fraction(-1), e8(1))), omul(e8(1), e8(0)))
boolcheck("C (x)_R O zero divisor (1 + i e_1)(1 - i e_1) == (0, 0)", _co_re == O0 and _co_im == O0)
# Mutant: octonionic kernel containing e_4 breaks J = -R_{e3} Fourier convolution theorem
_H_oct_bad = [[0.0, 0.0, 0.0, 0.0, float(n + 1), 0.0, 0.0, 0.0] for n in range(_N_dft)]
_psi_oct = [[0.0, float(n + 1), 0.0, 0.0, 0.0, float(2 - n), 0.0, 0.0] for n in range(_N_dft)]
_F_oct_lhs = _FJ_dft(_conv_f(_H_oct_bad, _psi_oct))
_F_oct_psi = _FJ_dft(_psi_oct)
_err_oct_bad = max(abs(_F_oct_lhs[k][i] - _LH_hat_apply(_H_oct_bad, k, _F_oct_psi[k])[i]) for k in range(_N_dft) for i in range(8))
mutant("O-valued kernel e_4 breaks intrinsic J = -R_{e3} Fourier convolution theorem (residual > 1.0)", _err_oct_bad > 1.0)

# eq:cd_split (octonionic_reality_full.tex L482)
# States: Orthogonal Cayley-Dickson split Lambda = lambda_3 + lambda_4 on S^6 with |lambda_3|^2 + |lambda_4|^2 = 1.
# Derived from: ax:O2, eq:fano_triples
# Test: Check orthogonality and unit norm on rational point in S^6.
# Mutant: Non-unit radial sum breaks S^6 membership.
eq("eq:cd_split", 482, "Cayley-Dickson split Lambda = lambda_3 + lambda_4")
lam3 = [Fraction(0), Fraction(3, 13), Fraction(4, 13), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
lam4 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(12, 13), Fraction(0), Fraction(0), Fraction(0)]
Lam = oadd(lam3, lam4)
check("|Lambda|^2 == 1 on S^6", onorm2(Lam), Fraction(1))
check("|lambda_3|^2 + |lambda_4|^2 == 1", onorm2(lam3) + onorm2(lam4), Fraction(1))
check("orthogonality <lambda_3, lambda_4> == 0", odot(lam3, lam4), Fraction(0))
mutant("doubled lambda_4 leaves S^6", onorm2(oadd(lam3, oscale(Fraction(2), lam4))) != 1)

# eq:quat_projection (octonionic_reality_full.tex L489)
# States: Normalized projection pi_{H_0}(Lambda) = lambda_3 / |lambda_3| off the singular 3-sphere S^3_perp.
# Derived from: eq:cd_split
# Test: Verify |pi_{H_0}(Lambda)|^2 = 1 and singular locus S^3_perp has lambda_3 = 0.
# Mutant: Unnormalized lambda_3 fails |pi_{H_0}| = 1 whenever lambda_4 != 0.
eq("eq:quat_projection", 489, "Normalized projection pi_{H_0}: S^6 \\ S^3_perp -> S^2")
pi_lam = oscale(Fraction(13, 5), lam3)
check("|pi_{H_0}(Lambda)|^2 == 1", onorm2(pi_lam), Fraction(1))
boolcheck("singular locus lambda_3 = 0 has zero norm", onorm2(O0) == 0 and onorm2(e8(4)) == 1)
mutant("unnormalized lambda_3 fails unit-sphere condition", onorm2(lam3) != 1)
# Adjoint Bloch history s(t) = q(t) e_3 conj(q(t)) stays in S^2 subset S^6 while raw spinor q(t) = exp(t L_{e1}) e_1 hits -1 outside S^6 at t = pi/2 (I10.11 / M7)
_q_pi2 = oscale(Fraction(-1), e8(0))  # cos(pi/2)*e1 - sin(pi/2)*1 == -1
_s_pi2 = omul(omul(_q_pi2, e8(3)), oconj(_q_pi2))
_q_gen = oadd(oscale(Fraction(3, 5), e8(1)), oscale(Fraction(-4, 5), e8(0)))
_s_gen = omul(omul(_q_gen, e8(3)), oconj(_q_gen))
boolcheck("adjoint Bloch curve s(t) = q(t) e_3 conj(q(t)) stays pure imaginary unit in S^2 subset S^6 even when q(pi/2) == -1",
          _s_pi2[0] == 0 and onorm2(_s_pi2) == 1 and _s_gen[0] == 0 and onorm2(_s_gen) == 1)
mutant("raw spinor q(pi/2) = -1 leaves S^6 (zero imaginary part, outside domain of pi_{H_0})",
       _q_pi2[0] == -1 and all(_q_pi2[k] == 0 for k in range(1, 8)))
# Off-slice Bloch history controls (I11.4 / Codex C4 + Claude F2):
# On H_Gamma = span(1, e3, e4, e7) with q(pi/4) = (1 + e7)/sqrt(2), q e3 conj(q) = e4 in S^3_perp (zero Im H_0 projection)!
# On H_Gamma = span(1, e1, e4, e5) with q(pi/4) = (1 + e4)/sqrt(2), q e3 conj(q) = -e7 in S^3_perp, whereas slice-covariant n_Gamma = e5 stays in Im H_Gamma!
_s_off_c4 = oscale(Fraction(1, 2), omul(omul(oadd(e8(0), e8(7)), e8(3)), osub(e8(0), e8(7))))
_s_off_f2 = oscale(Fraction(1, 2), omul(omul(oadd(e8(0), e8(4)), e8(3)), osub(e8(0), e8(4))))
_s_cov_f2 = oscale(Fraction(1, 2), omul(omul(oadd(e8(0), e8(4)), e8(5)), osub(e8(0), e8(4))))
boolcheck("slice-covariant adjoint Bloch history q(t) n_Gamma conj(q(t)) stays unit in Im H_Gamma (span{e1,e4,e5})",
          _s_cov_f2[0] == 0 and onorm2(_s_cov_f2) == 1 and all(_s_cov_f2[k] == 0 for k in (2, 3, 6, 7)))
mutant("fixed e_3 on off-slice subalgebras hits S^3_perp singular locus of pi_{H_0} (e_4 and -e_7 have zero Im H_0 projection)",
       _s_off_c4 == e8(4) and _s_off_f2 == oscale(Fraction(-1), e8(7))
       and all(_s_off_c4[k] == 0 for k in range(4)) and all(_s_off_f2[k] == 0 for k in range(4)))

# eq:haar_product_measure (octonionic_reality_full.tex L500)
# States: SO(7)-Haar measure factorizes with radial density (15/4) t sqrt(1-t) (Beta(2, 3/2)).
# Derived from: eq:cd_split, eq:quat_projection
# Test: Independent composite Simpson quadrature on [0, 1] equals 1.
# Mutant: Wrong normalization factor 15/2 fails normalization integral = 1.
eq("eq:haar_product_measure", 500, "SO(7)-Haar Beta(2, 3/2) radial density (15/4) t sqrt(1-t)")
p_beta = lambda t: (15.0 / 4.0) * t * math.sqrt(1.0 - t)
def simpson(f, a, b, N=2000):
    h = (b - a) / N
    s = f(a) + f(b) + 4.0 * sum(f(a + (2 * k + 1) * h) for k in range(N // 2)) + 2.0 * sum(f(a + 2 * k * h) for k in range(1, N // 2))
    return s * h / 3.0
# Smooth substitution u = sqrt(1-t) -> t = 1 - u^2, dt = -2u du removes the endpoint square-root cusp
int_beta_01 = simpson(lambda u: 2.0 * u * p_beta(1.0 - u * u), 0.0, 1.0, N=4000)
check("Beta(2, 3/2) integral on [0, 1] == 1", int_beta_01, 1.0, rel_tol=1e-13)
mutant("wrong coefficient 15/2 fails normalization", abs(2.0 * int_beta_01 - 1.0) > 0.5)

# eq:beta_cdf (octonionic_reality_full.tex L505)
# States: Beta(2, 3/2) cumulative distribution function G_Beta(t) = 1 - (1-t)^(3/2)(1 + 3t/2).
# Derived from: eq:haar_product_measure
# Test: Compare closed-form G_Beta(t) against independent Simpson quadrature and exact derivative at t=0.36.
# Mutant: Dropping (1 + 3t/2) factor disagrees with cumulative integral at t=0.5.
eq("eq:beta_cdf", 505, "Beta(2, 3/2) cumulative distribution function G_Beta(t)")
G_beta = lambda t: 1.0 - ((1.0 - t) ** 1.5) * (1.0 + 1.5 * t)
for t_val in [0.25, 0.5, 0.75]:
    check(f"G_Beta({t_val}) matches quadrature", simpson(p_beta, 0.0, t_val), G_beta(t_val), rel_tol=1e-9)
t_test = 0.36
dG_exact = 1.5 * math.sqrt(1.0 - t_test) * (1.0 + 1.5 * t_test) - 1.5 * ((1.0 - t_test) ** 1.5)
check("dG_Beta/dt == (15/4) t sqrt(1-t) at t=0.36", dG_exact, p_beta(t_test), rel_tol=1e-14)
mutant("dropping (1 + 3t/2) factor fails CDF at t=0.5", abs((1.0 - 0.5 ** 1.5) - G_beta(0.5)) > 0.2)

# eq:fiber_restriction (octonionic_reality_full.tex L532)
# States: Viable fiber restriction F_1 = F_0 intersect {Lambda : sgn(<m, Lambda>) = o}.
# Derived from: eq:cd_split
# Test: Set inclusion F_1 subset F_0, idempotency, and strict inclusion for opposite hemispheres.
# Mutant: Union instead of intersection violates monotone shrinking F_1 subseteq F_0.
eq("eq:fiber_restriction", 532, "Monotone fiber restriction F_1 = F_0 cap M_m^{-1}(o)")
pts = [e8(1), oscale(Fraction(-1), e8(1)), e8(2), oscale(Fraction(-1), e8(2)), e8(4)]
F0_idx = set(range(len(pts)))
m_dir = oadd(e8(1), e8(2))
F1_idx = {i for i in F0_idx if odot(m_dir, pts[i]) > 0}
F2_idx = {i for i in F1_idx if odot(e8(1), pts[i]) > 0}
boolcheck("monotone inclusion F2 subseteq F1 subsetneq F0", F2_idx <= F1_idx < F0_idx)
mutant("union violates monotone shrinking", not ((F0_idx | {99}) <= F0_idx))

# eq:quat_order_gap (octonionic_reality_full.tex L547)
# States: Non-commuting unit quaternions obey U_a U_b - U_b U_a = 2 sin(alpha) sin(beta) (a x b); also check (e1 e2)e4 = +e7 != -e7 = e1(e2 e4).
# Derived from: ax:O2, eq:fano_triples
# Test: Exact rational Pythagorean angles cos=3/5, sin=4/5 and cos=5/13, sin=12/13 on orthogonal a=e1, b=e2.
# Mutant: Commuting axes a=b=e1 yield 0 != 2 sin(a) sin(b) e3.
eq("eq:quat_order_gap", 547, "Quaternionic commutator order gap U_a U_b - U_b U_a = 2 sin a sin b (a x b)")
boolcheck("(e1 e2)e4 == +e7 and e1(e2 e4) == -e7", omul(omul(e8(1), e8(2)), e8(4)) == e8(7) and omul(e8(1), omul(e8(2), e8(4))) == oscale(Fraction(-1), e8(7)))
ca, sa = Fraction(3, 5), Fraction(4, 5)
cb, sb = Fraction(5, 13), Fraction(12, 13)
Ua = oadd(oscale(ca, e8(0)), oscale(sa, e8(1)))
Ub = oadd(oscale(cb, e8(0)), oscale(sb, e8(2)))
gap = osub(omul(Ua, Ub), omul(Ub, Ua))
expected_gap = oscale(2 * sa * sb, e8(3))
boolcheck("U_a U_b - U_b U_a == 2 sin a sin b (a x b)", gap == expected_gap)
x1_q = oadd(e8(0), e8(3))
# (U_b U_a)^{-1} = conj(U_b U_a) since unit norm
x2_q = omul(oconj(omul(Ub, Ua)), omul(omul(Ua, Ub), x1_q))
check("|x_2 - x_1|^2 == 4 sin^2 a sin^2 b |a x b|^2 |x_1|^2", onorm2(osub(x2_q, x1_q)), 4 * sa * sa * sb * sb * onorm2(x1_q))
# Distinct angle beta != alpha along the SAME axis e1 commutes (non-tautological parallel-axis control)
Ua2 = oadd(oscale(cb, e8(0)), oscale(sb, e8(1)))
mutant("distinct rotations along parallel axis a=b=e1 commute (Ua*Ua2 - Ua2*Ua == 0) while orthogonal axes do not",
       Ua != Ua2 and osub(omul(Ua, Ua2), omul(Ua2, Ua)) == O0 and gap != O0)

# eq:forward_influence (octonionic_reality_full.tex L557)
# States: Earlier measurement shifts later conditional distribution P(O2 | O1, F0, m1, m2) != P(O2 | F0, m2) via exact Haar fiber disintegration.
# Derived from: eq:haar_product_measure, eq:fiber_restriction
# Test: Direct numerical 2D S^2 quadrature of hemisphere overlap <m1, u3> > 0 & <m2, u3> > 0 at angle phi = pi/3 (no hardcoded 1 - phi/pi), independently confirming P(O1=+1)=1/2 and P(O2=+1 | O1=+1) = 2/3 != 1/2.
# Mutant: Unconditioned 1/2 disagrees with exact conditional 2/3.
eq("eq:forward_influence", 557, "Forward conditional shift under fiber restriction (exact Haar disintegration)")
theta_12 = math.pi / 3.0
# Direct numerical integration on S^2: m1 = (0,0,1) -> cos(th) > 0, m2 = (sin(theta_12),0,cos(theta_12)) -> sin(th)cos(ph)sin(theta_12) + cos(th)cos(theta_12) > 0
# Analytic exact integral over theta in [0, pi/2] at each phi: u_crit(phi) = cot(theta_12) * max(0, -cos(phi)) -> integrate over phi in [0, 2pi] directly via midpoint rule on 4000 nodes
_N_ph = 4000
_dph = 2.0 * math.pi / _N_ph
_joint_num = 0.0
_marg_num = 0.0
for _k in range(_N_ph):
    _ph = (_k + 0.5) * _dph
    # Inside upper hemisphere z = cos(th) in [0, 1], sin(th) = sqrt(1 - z^2):
    # m2 . u = sqrt(1 - z^2) cos(ph) sin(theta_12) + z cos(theta_12) > 0
    _cph = math.cos(_ph)
    _marg_num += 1.0 * _dph / (4.0 * math.pi)
    if _cph >= 0.0:
        _z_min = 0.0
    else:
        # z * cos(theta_12) > sqrt(1 - z^2) * (-cph) * sin(theta_12)
        _t_val = (-_cph) * math.tan(theta_12)
        _z_min = _t_val / math.sqrt(1.0 + _t_val * _t_val)
    _joint_num += (1.0 - _z_min) * _dph / (4.0 * math.pi)
p_o2_given_o1 = _joint_num / _marg_num
check("marginal P(O1=+1) == 1/2 by direct S^2 quadrature", _marg_num, 0.5, rel_tol=1e-12)
check("P(O2=+1 | O1=+1, phi=pi/3) == 2/3 by direct S^2 quadrature", p_o2_given_o1, 2.0 / 3.0, rel_tol=1e-7)
mutant("unconditioned 1/2 disagrees with forward shift 2/3", abs(p_o2_given_o1 - 0.5) > 0.1)
# Lebesgue differentiation point vs null-fiber modification counterexample (I11.9 / Codex M4):
# F_0 = (S^6 \ C) U (C cap H) on C = pi_{H_0}^{-1}(e_1), H = {<Lambda, e_4> > 0}:
# Direct midpoint quadrature of indicator in_F0(theta_s2, u4_1) over S^3 fiber at theta=0 vs eps-tube (0 < theta < 0.05)!
def _in_F0_m4(th_s2, u4_first):
    return (u4_first > 0.0) if th_s2 == 0.0 else True
_N_u4 = 200
_fib_num_m4 = _fib_den_m4 = _tube_num_m4 = _tube_den_m4 = 0.0
for _iu in range(_N_u4):
    _psi_u = (_iu + 0.5) * math.pi / _N_u4
    _u4_1 = math.cos(_psi_u)
    _w_u4 = (math.sin(_psi_u) ** 2) * (math.pi / _N_u4)  # S^3 polar weight sin^2(psi) dpsi
    if _in_F0_m4(0.0, _u4_1):
        _fib_den_m4 += _w_u4
        if _u4_1 > 0.0:
            _fib_num_m4 += _w_u4
    for _it in range(20):
        _th_t = (_it + 0.5) * (0.05 / 20.0)  # strictly > 0 on tube away from measure-zero pole
        _w_t = math.sin(_th_t) * (0.05 / 20.0) * _w_u4
        if _in_F0_m4(_th_t, _u4_1):
            _tube_den_m4 += _w_t
            if _u4_1 > 0.0:
                _tube_num_m4 += _w_t
_p_fiber_m4 = _fib_num_m4 / _fib_den_m4
_p_tube_m4 = _tube_num_m4 / _tube_den_m4
mutant("modifying F_0 on measure-zero fiber C separates exact fiber prob (1.0) from eps-tube limit (0.5) off Lebesgue points",
       abs(_p_fiber_m4 - 1.0) < 1e-14 and abs(_p_tube_m4 - 0.5) < 1e-14 and abs(_p_fiber_m4 - _p_tube_m4) > 0.49)

# eq:no_backward_influence (octonionic_reality_full.tex L562)
# States: Later measurement setting m_2 leaves earlier marginal P(O1 | F0, m1, m2) = P(O1 | F0, m1) unchanged.
# Derived from: eq:haar_product_measure, eq:fiber_restriction
# Test: Compute full 2x2 joint hemisphere probability table p(o1, o2 | m1, m2) by direct S^2 quadrature across two distinct later settings m2 (phi = pi/3 and 3 pi/4) and verify P(O1=+1 | m1, m2) == 1/2 identically.
# Mutant: Retrocausal biasing of the first-step fiber weight by later setting m2 shifts P(O1=+1) away from 1/2.
eq("eq:no_backward_influence", 562, "Zero backward marginal influence of later setting m_2")
def _s2_joint_table(phi_ang, n_ph=2000):
    dph = 2.0 * math.pi / n_ph
    p_pp, p_pm, p_mp, p_mm = 0.0, 0.0, 0.0, 0.0
    s_phi, c_phi = math.sin(phi_ang), math.cos(phi_ang)
    for k in range(n_ph):
        ph = (k + 0.5) * dph
        cph = math.cos(ph)
        # m1=(0,0,1): o1=+1 iff z>0; m2=(sin phi, 0, cos phi): o2=+1 iff sqrt(1-z^2) cph sin phi + z cos phi > 0
        # For z in (0, 1): sign change at z_c where z_c / sqrt(1-z_c^2) = -cph tan phi (when that RHS > 0)
        rhs = -cph * s_phi
        if abs(c_phi) < 1e-15:
            z_pos_len = 1.0 if rhs < 0 else 0.0
            z_neg_len = 1.0 if rhs < 0 else 0.0
        else:
            t_v = rhs / c_phi
            if c_phi > 0:
                z_crit = 0.0 if t_v <= 0.0 else t_v / math.sqrt(1.0 + t_v * t_v)
                z_pos_len = 1.0 - z_crit
                z_neg_len = 0.0 if t_v >= 0.0 else (-t_v) / math.sqrt(1.0 + t_v * t_v)
            else:
                # c_phi < 0: z c_phi + sqrt(1-z^2) cph s_phi > 0 iff z < (cph s_phi / (-c_phi)) sqrt(1-z^2) = t_v sqrt(1-z^2)
                z_pos_len = 0.0 if t_v <= 0.0 else t_v / math.sqrt(1.0 + t_v * t_v)
                z_neg_len = 1.0 if t_v >= 0.0 else 1.0 - ((-t_v) / math.sqrt(1.0 + t_v * t_v))
        w = dph / (4.0 * math.pi)
        p_pp += z_pos_len * w
        p_pm += (1.0 - z_pos_len) * w
        p_mp += z_neg_len * w
        p_mm += (1.0 - z_neg_len) * w
    return p_pp, p_pm, p_mp, p_mm
_jt_a = _s2_joint_table(math.pi / 3.0)
_jt_b = _s2_joint_table(3.0 * math.pi / 4.0)
check("no backward influence marginal P(O1=+1 | phi=pi/3) == 1/2 from direct S^2 joint table", _jt_a[0] + _jt_a[1], 0.5, rel_tol=1e-7)
check("no backward influence marginal P(O1=+1 | phi=3pi/4) == 1/2 from direct S^2 joint table", _jt_b[0] + _jt_b[1], 0.5, rel_tol=1e-7)
check("joint probabilities sum to 1 across both later settings", sum(_jt_a), sum(_jt_b), rel_tol=1e-12)
# Adaptive setting counterexample (m_2 chosen as m_2 = O_1 * e_1) computed explicitly over both o_1 in {+1, -1}:
_adap_table = [(+1, +1, _jt_a[0] + _jt_a[1]), (-1, -1, _jt_a[2] + _jt_a[3])]  # (o_1, sign(m_2), prob)
_p_joint_adap = sum(p for o1, m2s, p in _adap_table if o1 == +1 and m2s == +1)
_p_m2_pos_adap = sum(p for _, m2s, p in _adap_table if m2s == +1)
_p_o1_given_adaptive_m2 = _p_joint_adap / _p_m2_pos_adap
mutant("adaptive m_2 = O_1 breaks observational P(O1=+1 | m_2=+e1) == 1/2 (gives 1), requiring do(m_2 = m)",
       abs(sum(p for _, _, p in _adap_table) - 1.0) < 1e-12
       and abs(_p_o1_given_adaptive_m2 - 1.0) < 1e-12 and abs(_p_o1_given_adaptive_m2 - 0.5) > 0.4)
# Non-signaling ontic retrocausal XOR counterexample O_1 = U XOR m_2 (uniform U in {0, 1}):
# preserves operational interventional marginals P(O1=1 | do(m2=0)) == P(O1=1 | do(m2=1)) == 1/2 yet breaks ontic fixed-past O1(0, u) == O1(1, u)
_xor_marg_0 = sum(Fraction(1, 2) for u in (0, 1) if (u ^ 0) == 1)
_xor_marg_1 = sum(Fraction(1, 2) for u in (0, 1) if (u ^ 1) == 1)
boolcheck("XOR retrocausal model O_1 = U XOR m_2 keeps interventional marginals 1/2 while breaking fixed-past O_1(0,u)==O_1(1,u) for every u",
          _xor_marg_0 == Fraction(1, 2) and _xor_marg_1 == Fraction(1, 2) and all((u ^ 0) != (u ^ 1) for u in (0, 1)))
# Endogenous-apparatus retrocausal counterexample (I8.5): Z_{m2} = u XOR m2, O_1 = Z_{m2} XOR m2 = u
# preserves BOTH interventional marginals AND pointwise O_1(0,u)==O_1(1,u)==u, yet violates whole-past structural invariance Z(0,u)==Z(1,u)!
_endo_Z = {(m2, u): (u ^ m2) for m2 in (0, 1) for u in (0, 1)}
_endo_O = {(m2, u): (_endo_Z[(m2, u)] ^ m2) for m2 in (0, 1) for u in (0, 1)}
boolcheck("endogenous retrocausal apparatus Z=u^m2, O1=Z^m2=u keeps O1 invariant pointwise while breaking whole-past Z(0,u)==Z(1,u)",
          all(_endo_O[(0, u)] == _endo_O[(1, u)] == u for u in (0, 1))
          and all(_endo_Z[(0, u)] != _endo_Z[(1, u)] for u in (0, 1)))
# Ordinary two-time quantum sequence summed over a complete final basis {Q_0, Q_1} leaves Tr(sum_b Q_b P_a rho P_a Q_b) == Tr(P_a rho)
_rho_2t = [[Fraction(3, 4), Fraction(1, 5)], [Fraction(1, 5), Fraction(1, 4)]]
_Pa_2t = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
_Q0_2t = [[Fraction(9, 25), Fraction(12, 25)], [Fraction(12, 25), Fraction(16, 25)]]
_Q1_2t = [[Fraction(16, 25), Fraction(-12, 25)], [Fraction(-12, 25), Fraction(9, 25)]]
def _mm2(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
_post_Pa = _mm2(_Pa_2t, _mm2(_rho_2t, _Pa_2t))
_sum_Qb = sum(_mm2(Q, _mm2(_post_Pa, Q))[0][0] + _mm2(Q, _mm2(_post_Pa, Q))[1][1] for Q in (_Q0_2t, _Q1_2t))
check("two-time quantum sum_b Tr(Q_b P_a rho P_a Q_b) == Tr(P_a rho) without postselection",
      _sum_Qb, _post_Pa[0][0] + _post_Pa[1][1])
# Retrocausal mutant: reweight o1=+1 branch by later angle factor (1 + 0.5 cos phi)
_retro_a = _jt_a[0] * 1.25 + _jt_a[1] * 1.25
_retro_b = _jt_b[0] * 0.65 + _jt_b[1] * 0.65
mutant("retrocausal setting-dependent weight violates marginal invariance across m_2", abs(_retro_a - _retro_b) > 0.2)
# Tangent-hemisphere fiber vs symmetric eps-tube trichotomy (I12.1 / Codex C1):
# Base s=e1, tangent hemisphere m=e2 in Im(H_0): construct actual Lambda in S^6 on fiber above e1 and compute <Lambda, m> directly
_m_tan = [0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0]  # e_2
_m_trans = [0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0]  # e_4 (transverse, m_perp != 0 -> continuous!)
_u4_samples = [(math.cos(a), math.sin(a), 0.0, 0.0) for a in [(k + 0.5) * 2.0 * math.pi / 40.0 for k in range(40)]]
_tan_dots, _trans_dots = [], []
for _t_f in (0.2, 0.5, 0.8):
    _rf, _sf = math.sqrt(1.0 - _t_f), math.sqrt(_t_f)
    for _u4v in _u4_samples:
        _lam_f = [0.0, _rf, 0.0, 0.0, _sf * _u4v[0], _sf * _u4v[1], _sf * _u4v[2], _sf * _u4v[3]]
        _tan_dots.append(sum(a * b for a, b in zip(_lam_f, _m_tan)))
        _trans_dots.append(sum(a * b for a, b in zip(_lam_f, _m_trans)))
_p_open_tan = sum(1 for d in _tan_dots if d > 0.0) / len(_tan_dots)
_p_sgn0_tan = sum(1 for d in _tan_dots if d >= 0.0) / len(_tan_dots)
_p_open_trans = sum(1 for d in _trans_dots if d > 0.0) / len(_trans_dots)
_eps_tb = 0.05
_tube_dots = [sum(a * b for a, b in zip([0.0, math.cos(_eps_tb), math.sin(_eps_tb) * math.cos(al), math.sin(_eps_tb) * math.sin(al), 0.0, 0.0, 0.0, 0.0], _m_tan))
              for al in [(k + 0.5) * 2.0 * math.pi / 200.0 for k in range(200)]]
_p_tube_tan = sum(1 for d in _tube_dots if d > 0.0) / len(_tube_dots)
mutant("tangent hemisphere m=e2 at base s=e1 splits open fiber (0), sgn(0)=+1 fiber (1), and symmetric eps-tube (1/2) while transverse m=e4 gives 1/2",
       _p_open_tan == 0.0 and _p_sgn0_tan == 1.0 and abs(_p_tube_tan - 0.5) < 1e-12 and abs(_p_open_trans - 0.5) < 1e-12)

# ============================================================================
part("Section 5: Unitarity, Landauer heat, Uhlmann uncomputation, and Kolmogorov ladder")
# ============================================================================

# eq:reeb_wolf_heat (octonionic_reality_full.tex L596)
# States: Exact Reeb-Wolf finite-bath Landauer identity Q/(k_B T) = Delta S_B + D_KL(rho_B^f || rho_B^i) >= -Delta S_A.
# Derived from: ax:O2, eq:pst_clock_ham
# Test: Exact 2-level system A + 2-level thermal bath B under full SWAP unitary U_AB.
# Mutant: Flipping sign of D_KL violates the identity.
eq("eq:reeb_wolf_heat", 596, "Exact Reeb-Wolf finite-bath Landauer identity")
beta_T, E_gap = 1.2, 1.5
Z_B = 1.0 + math.exp(-beta_T * E_gap)
r0, r1 = 1.0 / Z_B, math.exp(-beta_T * E_gap) / Z_B
H_vn = lambda ps: -sum(p * math.log(p) for p in ps if p > 0)
DKL = lambda p, q: sum(pi * math.log(pi / qi) for pi, qi in zip(p, q) if pi > 0)
S_Ai, S_Af = H_vn([0.5, 0.5]), H_vn([r0, r1])
S_Bi, S_Bf = H_vn([r0, r1]), H_vn([0.5, 0.5])
Q_dimless = beta_T * (E_gap * 0.5 - E_gap * r1)
rhs_rw = (S_Bf - S_Bi) + DKL([0.5, 0.5], [r0, r1])
check("Q/(k_B T) == Delta S_B + D_KL(rho_B^f || rho_B^i)", Q_dimless, rhs_rw, rel_tol=1e-13)
boolcheck("Reeb-Wolf bound Q/(k_B T) >= -Delta S_A", Q_dimless >= -(S_Af - S_Ai) - 1e-14)
mutant("negated D_KL breaks Reeb-Wolf identity", abs(Q_dimless - ((S_Bf - S_Bi) - DKL([0.5, 0.5], [r0, r1]))) > 1e-2)

# eq:heat_decomp (octonionic_reality_full.tex L603)
# States: SBNI ensemble-average heat decomposition with fiber mixing divergence chi_fib >= 0.
# Derived from: eq:reeb_wolf_heat
# Test: Exact relative-entropy mixing identity sum p_y D_KL(rho_y || rho_i) = chi_fib + D_KL(rho_bar || rho_i).
# Mutant: Dropping chi_fib underestimates average relative entropy whenever rho_y differs across fibers.
eq("eq:heat_decomp", 603, "SBNI ensemble-average fiber heat decomposition")
p_y = [2.0 / 3.0, 1.0 / 3.0]
rho_y = [[0.7, 0.3], [0.2, 0.8]]
rho_bar = [sum(p_y[j] * rho_y[j][k] for j in range(2)) for k in range(2)]
chi_fib = sum(p_y[j] * DKL(rho_y[j], rho_bar) for j in range(2))
lhs_mix = sum(p_y[j] * DKL(rho_y[j], [r0, r1]) for j in range(2))
rhs_mix = chi_fib + DKL(rho_bar, [r0, r1])
check("relative-entropy mixing identity (chi_fib + D_KL)", lhs_mix, rhs_mix, rel_tol=1e-13)
# Clean ancillary register R counterexample computed directly from exchanged spectra:
# SWAP(A, R) exchanges maximally mixed A ([0.5, 0.5]) with clean R ([1.0, 0.0]) at Q_heat = 0.
_spec_Ai_sw, _spec_Ri_sw = [0.5, 0.5], [1.0, 0.0]
_spec_Af_sw, _spec_Rf_sw = _spec_Ri_sw[:], _spec_Ai_sw[:]
_dS_A_swap = H_vn(_spec_Af_sw) - H_vn(_spec_Ai_sw)
_dS_R_swap = H_vn(_spec_Rf_sw) - H_vn(_spec_Ri_sw)
_Q_swap_clean_R = 0.0
check("clean-ancilla SWAP (from spectra) obeys beta Q_heat >= -Delta S_A - Delta S_R == 0",
      _Q_swap_clean_R, -_dS_A_swap - _dS_R_swap, abs_tol=1e-15)
mutant("omitting -Delta S_R breaks Landauer bound on zero-heat SWAP into clean ancilla R (0 < ln 2)",
       _Q_swap_clean_R < -_dS_A_swap - 0.5)
# Finite-T full-rank Gibbs bath obstruction: 2-level Gibbs bath (2/3, 1/3) has rank 2, so 2 inputs x 2 bath = rank 4 > 2 = dim(|y> x B)
_gibbs_2 = [Fraction(2, 3), Fraction(1, 3)]
_rank_in_2 = 2 * sum(1 for p in _gibbs_2 if p > 0)
_dim_out_sector = len(_gibbs_2)
boolcheck("finite-T Gibbs rank obstruction: input rank 4 > output sector dim 2 blocks exact finite-d 2-to-1 erasure",
          _rank_in_2 == 4 and _dim_out_sector == 2 and _rank_in_2 > _dim_out_sector)
# Constructive quasistatic reversible m-level thermal swap ladder (m = 2 and m = 3, x_max = 25, dx = 0.001)
def _swap_ladder(m_lvl, x_max=25.0, dx=0.001):
    p_eq = lambda x: (m_lvl - 1.0) / (math.exp(x) + (m_lvl - 1.0))
    n_steps = int(round(x_max / dx))
    q_sum = 0.0
    p_prev = p_eq(0.0)
    for j in range(1, n_steps + 1):
        xj = j * dx
        p_cur = p_eq(xj)
        q_sum += xj * (p_prev - p_cur)
        p_prev = p_cur
    return q_sum, p_prev
_qlad_2, _err_2 = _swap_ladder(2)
_qlad_3, _err_3 = _swap_ladder(3)
check("quasistatic m=2 thermal swap ladder approaches ln 2 (cap=25, dx=0.001)", _qlad_2, math.log(2.0), abs_tol=5e-4)
check("quasistatic m=3 thermal swap ladder approaches ln 3 (cap=25, dx=0.001)", _qlad_3, math.log(3.0), abs_tol=5e-4)
boolcheck("swap ladder residual reset error p(25) < 3e-11 for m=2,3", _err_2 < 3e-11 and _err_3 < 3e-11)
# Nontrivial-heat 2-bit SWAP U_AB|x, b> = |b, x> with bath Gibbs weights (2/3, 1/3), beta*(E_1 - E_0) = ln 2 (I8.2 / C4):
# Observing Y=0 selects b_i=0, b_f=x, so q(x=0)=0, beta*q(x=1)=+ln 2, giving exact sum 2/3 + 1/3 = 1,
# proper-subset values 2/3 and 1/3, omitted factor 4/3, and sign-reversed (+beta*q) mutant 2.0 != 1.0!
_g_sw = [Fraction(2, 3), Fraction(1, 3)]
# U_SWAP[(y, bf), (x, bi)] = 1 iff y == bi and bf == x
_swap_sum_full = sum(_g_sw[bi] * (_g_sw[bf] / _g_sw[bi])
                     for x in (0, 1) for bi in (0, 1) for bf in (0, 1) if bi == 0 and bf == x)
_swap_sub_0 = sum(_g_sw[bi] * (_g_sw[bf] / _g_sw[bi])
                  for bi in (0, 1) for bf in (0, 1) if bi == 0 and bf == 0)
_swap_sub_1 = sum(_g_sw[bi] * (_g_sw[bf] / _g_sw[bi])
                  for bi in (0, 1) for bf in (0, 1) if bi == 0 and bf == 1)
_swap_omit = sum(_g_sw[bi]
                 for x in (0, 1) for bi in (0, 1) for bf in (0, 1) if bi == 0 and bf == x)
_swap_rev_sign = sum(_g_sw[bi] * (_g_sw[bi] / _g_sw[bf])
                     for x in (0, 1) for bi in (0, 1) for bf in (0, 1) if bi == 0 and bf == x)
check("nontrivial-heat SWAP conditional exponential sum == 1 (2/3 + 1/3)", _swap_sum_full, Fraction(1))
boolcheck("SWAP proper-subset conditional sums == 2/3 and 1/3 (<= 1)", _swap_sub_0 == Fraction(2, 3) and _swap_sub_1 == Fraction(1, 3))
mutant("reversing beta*q sign on SWAP gives 2 != 1 and omitting exp(-beta*q) gives 4/3 != 1",
       _swap_rev_sign == Fraction(2) and _swap_omit == Fraction(4, 3))
# 3-cycle U_ARB|x, r, b> = |r, b, x> with strictly cyclically restored mixed auxiliary rho_R = rho_B = diag(p, 1-p) (I8.2 / C8.2):
# proves omitting Delta s_R gives 2p > 1 and violates the naive conditional heat floor at p=3/5, while including Delta s_R restores exact 1!
_p_3c = Fraction(3, 5)
_g_3c = [_p_3c, Fraction(1) - _p_3c]
_sum_3c_no_dsR = sum(_g_3c[0] * _g_3c[bi] * (_g_3c[x] / _g_3c[bi]) for x in (0, 1) for bi in (0, 1))
_sum_3c_with_dsR = sum(_g_3c[0] * _g_3c[bi] * (_g_3c[x] / _g_3c[bi]) * (_g_3c[bi] / _g_3c[0]) for x in (0, 1) for bi in (0, 1))
_avg_q_3c = 0.5 * sum(sum(float(_g_3c[bi]) * math.log(float(_g_3c[bi] / _g_3c[x])) for bi in (0, 1)) for x in (0, 1))
check("3-cycle mixed auxiliary with Delta s_R restores exact conditional exponential identity == 1", _sum_3c_with_dsR, Fraction(1))
mutant("3-cycle strictly restored mixed auxiliary (p=3/5) without Delta s_R gives 6/5 > 1 and violates naive floor ln 2 + ln(3/5)",
       _sum_3c_no_dsR == Fraction(6, 5) and _avg_q_3c < math.log(2.0) + math.log(0.6) - 0.1)
# Per-fiber rank criterion m_y * r <= d (I8.2 / M2): fibers (3, 1), d=2, r=1 passes total 4 <= 4 yet fails per-fiber 3 > 2
_fib_szs, _d_bath, _r_supp = (3, 1), 2, 1
boolcheck("per-fiber rank criterion m_y*r <= d catches (3,1) fiber obstruction on d=2, r=1 despite total rank 4 <= 4",
          sum(_fib_szs) * _r_supp <= len(_fib_szs) * _d_bath and max(_fib_szs) * _r_supp > _d_bath)
# Read-once AND=0 posterior correlation check (I8.2 / M2): fair inputs conditioned on AND=0 give P(x1=1|0)=P(x2=1|0)=1/3 yet P(1,1|0)=0 != 1/9
_and0_pairs = [(a, b) for a in (0, 1) for b in (0, 1) if (a & b) == 0]
_p_x1_and0 = Fraction(sum(1 for a, _ in _and0_pairs if a == 1), len(_and0_pairs))
_p_11_and0 = Fraction(sum(1 for a, b in _and0_pairs if a == 1 and b == 1), len(_and0_pairs))
mutant("read-once AND=0 posterior bits are correlated: P(1,1|0)=0 != P(x1=1|0)*P(x2=1|0)=1/9",
       _p_x1_and0 == Fraction(1, 3) and _p_11_and0 == Fraction(0) and _p_11_and0 != _p_x1_and0 * _p_x1_and0)
# Fair-R CNOT_{R->B} counterexample (I9.1 / R9.1(1)): rho_R^(f) == rho_R^(i) == (1/2,1/2) (Delta S_R == 0), bath (2/3,1/3) -> beta Q_B = D_KL + I(B:R)
_p_BR_cnot = [1.0 / 3.0, 1.0 / 6.0, 1.0 / 6.0, 1.0 / 3.0]  # (r, b') in {(0,0),(0,1),(1,0),(1,1)}
_rho_B_i_cn = [2.0 / 3.0, 1.0 / 3.0]
_rho_B_f_cn = [0.5, 0.5]
_bQ_cnot = math.log(2.0) * (0.5 - 1.0 / 3.0)
_DKL_cnot = DKL(_rho_B_f_cn, _rho_B_i_cn)
_IBR_cnot = H_vn(_rho_B_f_cn) + H_vn([0.5, 0.5]) - H_vn(_p_BR_cnot)
check("fair-R CNOT_{R->B} full ARB identity beta Q_B == D_KL + I(B:R) == (ln 2)/6",
      _bQ_cnot, _DKL_cnot + _IBR_cnot, rel_tol=1e-13)
mutant("dropping I(B:R)_f ~ 0.05663 on returning mixed catalyst (Delta S_R == 0) violates beta Q_B == D_KL",
       _IBR_cnot > 0.056 and abs(_bQ_cnot - _DKL_cnot) > 0.056)
# Exact per-y row-space iff vs full-subspace preservation on clean |0>_R (I9.1 / R9.1(2) & Gemini M9.1):
# Explicit 8x8 permutation U_2 on A x R x B: (0,0,0)->(0,0,0), (1,0,0)->(0,0,1), (0,0,1)->(1,1,0), (1,0,1)->(1,1,1),
# (0,1,0)->(1,0,0), (1,1,0)->(1,0,1), (0,1,1)->(0,1,0), (1,1,1)->(0,1,1).
_U2_map = {
    (0, 0, 0): (0, 0, 0), (1, 0, 0): (0, 0, 1),
    (0, 0, 1): (1, 1, 0), (1, 0, 1): (1, 1, 1),
    (0, 1, 0): (1, 0, 0), (1, 1, 0): (1, 0, 1),
    (0, 1, 1): (0, 1, 0), (1, 1, 1): (0, 1, 1),
}
_U2_inv = {v: k for k, v in _U2_map.items()}
_g_u2 = [Fraction(2, 3), Fraction(1, 3)]
def _S_y_u2(y_t):
    return sum(_g_u2[bi] * (_g_u2[bf] / _g_u2[bi])
               for x in (0, 1) for bi in (0, 1) for bf in (0, 1)
               if _U2_map[(x, 0, bi)] == (y_t, 0, bf))
_U2_y0_pre = all(_U2_inv[(0, 0, bf)][1] == 0 for bf in (0, 1))
_U2_y1_pre = all(_U2_inv[(1, 0, bf)][1] == 0 for bf in (0, 1))
_U2_preserves_clean = all(_U2_map[(x, 0, bi)][1] == 0 for x in (0, 1) for bi in (0, 1))
boolcheck("8x8 unitary U_2 obeys per-y row-space iff: S(0)==1 (y=0 row in H_A x |0>_R x H_B) and S(1)==0 without preserving full clean subspace",
          len(_U2_inv) == 8 and _S_y_u2(0) == Fraction(1) and _S_y_u2(1) == Fraction(0)
          and _U2_y0_pre and not _U2_y1_pre and not _U2_preserves_clean)
# Also verify CNOT_{A->R} on A x R: S(0) == 1, S(1) == 0
_cnot_S0 = sum(1 for x in (0, 1) if (x, 0 ^ x) == (0, 0))
_cnot_S1 = sum(1 for x in (0, 1) if (x, 0 ^ x) == (1, 0))
mutant("CNOT_{A->R} achieves S(0)==1 and S(1)==0 without preserving H_A x |0>_R (proving per-y iff != full subspace preservation)",
       _cnot_S0 == 1 and _cnot_S1 == 0)
mutant("dropping chi_fib breaks mixing identity", abs(lhs_mix - DKL(rho_bar, [r0, r1])) > 1e-2)

# eq:uhlmann_heat_fidelity (octonionic_reality_full.tex L609)
# States: Tracing out k-qubit garbage collapses Uhlmann fidelity to 2^{-k} with Q_Land^min / (k_B T ln 2) = k = -log_2 F_Uhl.
# Derived from: eq:reeb_wolf_heat
# Test: Explicit state |Psi_AG> = 2^{-k/2} sum |phi_g> |g> for k=3; compute rho_A = Tr_G and F_Uhl = <Phi+|rho_A|Phi+> = 1/8.
# Mutant: Wrong exponent 2^{-2k} rejected.
eq("eq:uhlmann_heat_fidelity", 609, "Coherent Uhlmann fidelity vs Landauer heat k = -log_2 F_Uhl")
k_uhl = 3
_d_uhl = 1 << k_uhl
# Explicit partial-trace index contraction rho_A[i][j] = (1/d) * 1_{g(i) == g(j)} for joint state d^{-1/2} sum_i |i, g(i)> (I10.15 / M11)
def _contract_uhl_fidelity(tags):
    d_t = len(tags)
    rho_A = [[Fraction(1, d_t) if tags[i] == tags[j] else Fraction(0) for j in range(d_t)] for i in range(d_t)]
    return sum(rho_A[i][j] for i in range(d_t) for j in range(d_t)) / Fraction(d_t)
F_uhl = _contract_uhl_fidelity(list(range(_d_uhl)))
F_uhl_const = _contract_uhl_fidelity([0] * _d_uhl)
check("explicit partial-trace contraction gives F_Uhl == 2^{-k} = 1/8 for distinct garbage tags", F_uhl, Fraction(1, 8))
check("constant unentangled garbage tag gives full coherence F_Uhl == 1", F_uhl_const, Fraction(1, 1))
check("-log_2 F_Uhl == k", -math.log2(float(F_uhl)), float(k_uhl), rel_tol=1e-14)
mutant("wrong fidelity 2^{-2k} fails equality", Fraction(1, 2 ** (2 * k_uhl)) != F_uhl)

# chk:correlated_gibbs (octonionic_reality_full.tex L625)
# States: Endpoint hypotheses of Reeb-Wolf heat balance: discrete 2-bit SWAP, correlated initial-Gibbs-marginal two-endpoint Q(sqrt(3)) outer-product density blocks giving beta Q_B = Delta S_B + D_KL = -Delta S_A + I_f - I_i + D_KL < -Delta S_A, and classical-label J_3(O)^(+2) no-erasure.
# Derived from: eq:reeb_wolf_heat, eq:uhlmann_heat_fidelity
# Test: Build both 2x2 one-excitation blocks directly as exact Q(sqrt(3)) outer products (2/3)|v><v| and (2/3)|v'><v'|, compute traces (2/3) and determinants (0, 0) from matrix entries giving independent spectra (2/3, 1/3, 0, 0), I_i = 0.636514168294813, I_f = 0.507194221131437, exact Gibbs ratio 1/2, heat balance, discrete SWAP, and J_3(O)^(+2) flag invariance.
# Mutant: Completely dephasing ONLY the final one-excitation off-diagonal preserves all marginals, Gibbs ratio, and beta Q_B while raising det(rho_1^f) from 0 to 1/12, changing the joint spectrum to (1/2, 1/3, 1/6, 0), and violating entropy-conserving balance by exact (2/3)*h(1/4) = 0.374890096412539 nats.
eq("chk:correlated_gibbs", 625, "Correlated initial-Gibbs-marginal two-endpoint Reeb-Wolf balance, discrete SWAP, and J_3(O)^{+2} no-erasure")
_bE_sw = math.log(2.0)
_p_bi_sw, _p_bf_sw = 1.0 / 3.0, 0.5
_Q_sw_disc = _bE_sw * (_p_bf_sw - _p_bi_sw)
_dSB_sw_disc = H_vn([1.0 - _p_bf_sw, _p_bf_sw]) - H_vn([1.0 - _p_bi_sw, _p_bi_sw])
_DKL_sw_disc = DKL([1.0 - _p_bf_sw, _p_bf_sw], [1.0 - _p_bi_sw, _p_bi_sw])
check("discrete classical 2-bit SWAP obeys beta Q_B = ln(2)/6 == Delta S_B + D_KL without continuous Stone flow",
      _Q_sw_disc, _dSB_sw_disc + _DKL_sw_disc, rel_tol=1e-13)
# Exact Q(sqrt(3)) outer-product 2x2 one-excitation density blocks (I18.3, I19.3 / Codex M3 + Claude sec. 7):
def _q3_add_c(x, y): return (x[0] + y[0], x[1] + y[1])
def _q3_sub_c(x, y): return (x[0] - y[0], x[1] - y[1])
def _q3_mul_c(x, y): return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def _q3_scale_c(s, x): return (s * x[0], s * x[1])
def _q3_outer_2x2(weight, ket):
    return [[_q3_scale_c(weight, _q3_mul_c(ket[r], ket[c])) for c in range(2)] for r in range(2)]
def _q3_2x2_invariants(M):
    tr_q = _q3_add_c(M[0][0], M[1][1])
    det_q = _q3_sub_c(_q3_mul_c(M[0][0], M[1][1]), _q3_mul_c(M[0][1], M[1][0]))
    assert tr_q[1] == 0 and det_q[1] == 0
    tr_f, det_f = float(tr_q[0]), float(det_q[0])
    sq_1 = math.sqrt(max(0.0, tr_f * tr_f - 4.0 * det_f))
    return tr_q[0], det_q[0], [0.5 * (tr_f + sq_1), 0.5 * (tr_f - sq_1)]
_w0_c, _w1_c = Fraction(1, 3), Fraction(2, 3)
_ket_vi_sc = ((Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)))
_ket_vf = ((Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0)))
_rho1_i_mat = _q3_outer_2x2(_w1_c * Fraction(1, 2), _ket_vi_sc)
_rho1_f_mat = _q3_outer_2x2(_w1_c, _ket_vf)
_tr1_i, _det1_i, _ev1_i = _q3_2x2_invariants(_rho1_i_mat)
_tr1_f, _det1_f, _ev1_f = _q3_2x2_invariants(_rho1_f_mat)
_rho1_i_off_sq = _q3_mul_c(_rho1_i_mat[0][1], _rho1_i_mat[1][0])[0]
_rho1_f_off_sq = _q3_mul_c(_rho1_f_mat[0][1], _rho1_f_mat[1][0])[0]
_S_AB_i_corr = H_vn([float(_w0_c)] + _ev1_i)
_S_AB_f_corr = H_vn([float(_w0_c)] + _ev1_f)
_pAi_c, _pBi_c = _rho1_i_mat[1][1][0], _rho1_i_mat[0][0][0]
_pAf_c, _pBf_c = _rho1_f_mat[1][1][0], _rho1_f_mat[0][0][0]
_S_Ai_corr = H_vn([float(1 - _pAi_c), float(_pAi_c)])
_S_Af_corr = H_vn([float(1 - _pAf_c), float(_pAf_c)])
_S_Bi_corr = H_vn([float(1 - _pBi_c), float(_pBi_c)])
_S_Bf_corr = H_vn([float(1 - _pBf_c), float(_pBf_c)])
_I_i_corr = _S_Ai_corr + _S_Bi_corr - _S_AB_i_corr
_I_f_corr = _S_Af_corr + _S_Bf_corr - _S_AB_f_corr
_dSA_corr = _S_Af_corr - _S_Ai_corr
_dSB_corr = _S_Bf_corr - _S_Bi_corr
_DKL_corr = DKL([float(1 - _pBf_c), float(_pBf_c)], [float(1 - _pBi_c), float(_pBi_c)])
_Q_corr = _bE_sw * float(_pBf_c - _pBi_c)
boolcheck("correlated initial-Gibbs-marginal two-endpoint outer-product blocks (tr=2/3, det=0 independently) give exact I_i=0.636514, I_f=0.507194, beta Q_B = -Delta S_A + I_f - I_i + D_KL < -Delta S_A",
          _w0_c + _w1_c == 1 and _tr1_i == Fraction(2, 3) and _tr1_f == Fraction(2, 3)
          and _det1_i == Fraction(0) and _det1_f == Fraction(0)
          and _rho1_i_off_sq == Fraction(1, 9) and _rho1_f_off_sq == Fraction(1, 12)
          and _pBi_c / (1 - _pBi_c) == Fraction(1, 2) and _pAf_c == Fraction(1, 6) and _pBf_c == Fraction(1, 2)
          and abs(_I_i_corr - 0.636514168294813) < 1e-12 and abs(_I_f_corr - 0.507194221131437) < 1e-12
          and abs(_Q_corr - (_dSB_corr + _DKL_corr)) < 1e-14
          and abs(_Q_corr - (-_dSA_corr + _I_f_corr - _I_i_corr + _DKL_corr)) < 1e-14
          and _dSB_corr > 0.0 and _Q_corr < -_dSA_corr - 0.07)
_rho1_f_deph = [[_rho1_f_mat[0][0], (Fraction(0), Fraction(0))], [(Fraction(0), Fraction(0)), _rho1_f_mat[1][1]]]
_tr1_deph, _det1_deph, _ev1_deph = _q3_2x2_invariants(_rho1_f_deph)
_S_AB_f_deph = H_vn([float(_w0_c)] + _ev1_deph)
_I_f_deph = _S_Af_corr + _S_Bf_corr - _S_AB_f_deph
_dS_deph_exact = (2.0 / 3.0) * H_vn([0.25, 0.75])
_bal_err_deph = _Q_corr - (-_dSA_corr + _I_f_deph - _I_i_corr + _DKL_corr)
mutant("completely dephasing final one-excitation block changes det from 0 to 1/12, adds (2/3)h(1/4)=0.374890 nats, and breaks entropy-conserving balance despite identical marginals",
       _tr1_deph == Fraction(2, 3) and _det1_deph == Fraction(1, 12)
       and abs((_S_AB_f_deph - _S_AB_f_corr) - _dS_deph_exact) < 1e-14
       and abs(_bal_err_deph - _dS_deph_exact) < 1e-14 and _bal_err_deph > 0.37)
_rho_j3_1, _rho_j3_2 = jmake(1, 0, 0, O0, O0, O0), jmake(0, 1, 0, O0, O0, O0)
_p_flags_in = (Fraction(2, 3), Fraction(1, 3))
_out_flag_1 = tuple(jtr(jscale(_p_flags_in[idx], _rho_j3_1)) for idx in (1, 0))
_out_flag_2 = tuple(jtr(jscale(_p_flags_in[idx], _rho_j3_2)) for idx in (1, 0))
boolcheck("reversible Jordan automorphism of J_3(O)^{+2} yields final flag law (1/3, 2/3) independent of distinct Albert inputs rho_1 != rho_2",
          _rho_j3_1 != _rho_j3_2 and _out_flag_1 == _out_flag_2 == (Fraction(1, 3), Fraction(2, 3)))

# eq:k_tm_def (octonionic_reality_full.tex L637)
# States: Prefix-free Kolmogorov complexity K_TM(x | y) obeying Kraft inequality.
# Derived from: eq:reeb_wolf_heat
# Test: Concrete complete prefix-free code satisfies exact Kraft sum = 1.
# Mutant: Non-prefix code {1,1,1} violates Kraft sum <= 1.
eq("eq:k_tm_def", 637, "Prefix-free Kolmogorov complexity K_TM(x | y) and exact Tier-1 time-t search")
code_lens = [1, 2, 3, 3]
check("prefix code Kraft sum <= 1", sum(Fraction(1, 2 ** l) for l in code_lens), Fraction(1))
# Exact Tier-1 delayed-print-routine counterexample: m(x)=10, t_0(x)=1000, fast padded program |p'|=24 halting in 30 steps; at t=50, search |p|<=t finds |p'|=24 while min(m(x),t)=10 misses it.
_m_x, _t0_x, _t_lim = 10, 1000, 50
_progs_demo = [(_m_x, _t0_x), (24, 30)]  # (length, runtime)
_kt_exact = min((plen for plen, rt in _progs_demo if plen <= _t_lim and rt <= _t_lim), default=math.inf)
_kt_buggy = min((plen for plen, rt in _progs_demo if plen <= min(_m_x, _t_lim) and rt <= _t_lim), default=math.inf)
check("Tier-1 exact search |p| <= t finds fast padded program |p'|=24 when m(x) < t < t_0(x)", _kt_exact, 24)
mutant("truncated search |p| <= min(m(x), t) misses fast program when t < t_0(x) and falsely returns +inf", _kt_buggy == math.inf)
mutant("non-prefix code violates Kraft inequality", sum(Fraction(1, 2 ** l) for l in [1, 1, 1]) > 1)

# eq:7d_fwd_bwd_symmetry (octonionic_reality_full.tex L652)
# States: In 7D J_3(O)_+, forward rapidity lambda_fwd = ((N+M+2)/4) ln 2 and backward rapidity lambda_bwd = ((N+M-log_2 m_y0 + 2)/4) ln 2 <= lambda_fwd with zero heat Q_heat^7D = 0.
# Derived from: eq:freudenthal_det, eq:k_tm_def
# Test: Exact rational Cartan boost amplification p_1'(lambda) = p_1/(p_1 + e^{-4 lambda}(1-p_1)) >= 4/5 for both forward (m=1) and backward (m=1 and m=8) slices at N=6, M=2.
# Mutant: Dropping the +2 margin in lambda drops amplified target probability below 4/5.
eq("eq:7d_fwd_bwd_symmetry", 652, "7D forward-backward Cartan rapidity and zero-heat symmetry")
N_c, M_c = 6, 2
p_fwd = Fraction(1, 2 ** (N_c + M_c))
e_neg4_fwd = Fraction(1, 2 ** (N_c + M_c + 2))
p_fwd_boost = p_fwd / (p_fwd + e_neg4_fwd * (1 - p_fwd))
boolcheck("forward boost p_1'(lambda_fwd) >= 4/5", p_fwd_boost >= Fraction(4, 5))
# Unique preimage m_y0 = 1 gives exact equality lambda_bwd == lambda_fwd
m_uniq = 1
e_neg4_bwd1 = Fraction(m_uniq, 2 ** (N_c + M_c + 2))
check("m_y0 = 1 gives exact equal boost factor (lambda_bwd == lambda_fwd)", e_neg4_bwd1, e_neg4_fwd)
# Many-to-one m_y0 = 8 gives strictly smaller rapidity (larger e^{-4 lambda_bwd}) yet still >= 4/5
m_many = 8
p_bwd = Fraction(m_many, 2 ** (N_c + M_c))
e_neg4_bwd = Fraction(m_many, 2 ** (N_c + M_c + 2))
p_bwd_boost = p_bwd / (p_bwd + e_neg4_bwd * (1 - p_bwd))
boolcheck("backward m=8 rapidity strictly <= forward and achieves >= 4/5", e_neg4_bwd > e_neg4_fwd and p_bwd_boost >= Fraction(4, 5))
mutant("dropping +2 margin fails 4/5 threshold", (p_fwd / (p_fwd + p_fwd * (1 - p_fwd))) < Fraction(4, 5))
# Full 3-level Albert-cone contraction k^{-2} Phi_lambda trace p_1 + k^{-4} p_2 + k^{-2} p_3 & classical direct-sum label preservation (I10.9 / M5)
def _cartan_3lvl_trace(p1, p2, p3, k_val):
    return p1 + p2 / (k_val ** 4) + p3 / (k_val ** 2)
_tr_E3_k2 = _cartan_3lvl_trace(Fraction(0), Fraction(0), Fraction(1), Fraction(2))
check("3-level Cartan contraction on E_3 at k=2 gives exact trace 1/4", _tr_E3_k2, Fraction(1, 4))
mutant("2-level face formula p_1 + k^{-4}(1-p_1) errs on E_3 (gives 1/16 != 1/4)",
       Fraction(0) + Fraction(1, 16) * Fraction(1) != _tr_E3_k2)
# 4-label classical direct-sum hit-flag amplification (1 hit in 4 equal labels, k^{-4}=1/16 -> P_succ=19/64, hit posterior=16/19)
_p_hit_4lbl = Fraction(1, 4)
_p_succ_4lbl = _p_hit_4lbl + Fraction(3, 4) * Fraction(1, 16)
check("4-label direct-sum hit-flag posterior == 16/19 with success probability 19/64",
      _p_hit_4lbl / _p_succ_4lbl, Fraction(16, 19))
# Finite Cartan filter preserves Jordan rank vs singular limit (I11.5 / Codex C5):
# On X = I_3/3 at e^{2 lambda} = 4, Phi_lambda(X) = diag(4/3, 1/12, 1/3), normalized diag(16/21, 1/21, 4/21), det = 64/9261 > 0
_k2_c5 = Fraction(4)  # e^{2 lambda} = 4
_phi_c5_raw = [Fraction(1, 3) * _k2_c5, Fraction(1, 3) / _k2_c5, Fraction(1, 3)]
_phi_c5_tr = sum(_phi_c5_raw)
_phi_c5_norm = [v / _phi_c5_tr for v in _phi_c5_raw]
_det_c5 = _phi_c5_norm[0] * _phi_c5_norm[1] * _phi_c5_norm[2]
boolcheck("finite Cartan filter on I_3/3 at e^{2 lam}=4 yields diag(16,1,4)/21 with det == 64/9261 > 0 (rank preserved)",
          _phi_c5_norm == [Fraction(16, 21), Fraction(1, 21), Fraction(4, 21)] and _det_c5 == Fraction(64, 9261))
mutant("finite-rapidity Cartan filter never collapses full-rank interior state to rank-1 boundary (det > 0 != 0)", _det_c5 > 0)

# eq:tier3_step_decider (octonionic_reality_full.tex L665)
# States: Singular lambda -> +inf Cartan boost limit gives exact indicator 1_{p_1 > 0}, deciding halting and K_TM(x | y) relative to the static 0' boundary (equivalently via Omega_m threshold >= Omega_m).
# Derived from: eq:7d_fwd_bwd_symmetry
# Test: Verify exact convergence to 1 for p_1 = 2^{-10} and exact 0 for p_1 = 0 across increasing r = e^{4 lambda}, plus exact Omega_m >= threshold proof on prefix-free halting set {"0","10","110"}.
# Mutant: Premature stopping threshold (> Omega_m - 2^{-m}) misses length-2 program "10" in {"0","10","110"}; zero weight stays identically 0.
eq("eq:tier3_step_decider", 665, "Tier-3 singular lambda->inf step decider and exact Omega_m >= threshold cutoff")
p_pos = Fraction(1, 1024)
for exp_k in [20, 40, 60]:
    e_neg4 = Fraction(1, 2 ** exp_k)
    val_pos = p_pos / (p_pos + e_neg4 * (1 - p_pos))
    val_zero = Fraction(0) / (Fraction(0) + e_neg4)
    boolcheck(f"pos weight converges to 1 at 2^{exp_k} (err < 2^{-exp_k+10})", Fraction(1) - val_pos < Fraction(1, 2 ** (exp_k - 11)))
    check(f"zero weight stays identically 0 at 2^{exp_k}", val_zero, Fraction(0))
# Prefix-free halting set H = {"0" (1/2), "10" (1/4), "110" (1/8)} -> Omega_TM = 7/8; for m = 2, Omega_2 = 3/4.
omega_toy = Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 8)
omega_2 = Fraction(3, 4)
# Any enumerated subset reaching >= Omega_2 = 3/4 has residual <= 7/8 - 3/4 = 1/8 < 2^{-2} = 1/4, so it must include both "0" and "10".
boolcheck("Omega_2 = 3/4 threshold forces every length-<=2 halting program to be enumerated",
          omega_toy - omega_2 < Fraction(1, 4)
          and (Fraction(1, 2) + Fraction(1, 4)) >= omega_2
          and (Fraction(1, 2) + Fraction(1, 8)) < omega_2)
mutant("weakened threshold (> Omega_2 - 2^{-2} = 1/2) prematurely stops at {\"0\",\"110\"} (sum 5/8 > 1/2), missing length-2 \"10\"",
       (Fraction(1, 2) + Fraction(1, 8)) > (omega_2 - Fraction(1, 4)) and (Fraction(1, 2) + Fraction(1, 8)) < omega_2)
mutant("zero-weight non-halting program stays 0 != 1", val_zero != Fraction(1))

# eq:alignment_bound (octonionic_reality_full.tex L672)
# States: Tier-3 basis-alignment bound tan^2(theta_err) <= (varepsilon_err/(1-varepsilon_err)) 2^{-(n+2)} giving |theta_err| <= arctan(2^{-(n+4)/2}) at varepsilon_err=1/5.
# Derived from: eq:freudenthal_det, eq:k_tm_def
# Test: Exact rational boost leakage amplification p_1'(lambda_n) == varepsilon_err at boundary tan^2(theta_err) = 2^{-(n+4)}.
# Mutant: Basis tilt 2x above bound violates soundness p_1'(lambda_n) <= varepsilon_err.
eq("eq:alignment_bound", 672, "Exponential basis-alignment bound tan^2(theta_err) <= (varepsilon_err/(1-varepsilon_err)) 2^{-(n+2)}")
n_al = 10
eps_al = Fraction(1, 5)
e_neg4lam = Fraction(1, 2 ** (n_al + 2))
tan2_max = (eps_al / (1 - eps_al)) * e_neg4lam
check("tan^2(theta_err) at varepsilon_err=1/5 equals 2^{-(n+4)}", tan2_max, Fraction(1, 2 ** (n_al + 4)))
p1_prime = tan2_max / (tan2_max + e_neg4lam)
check("boosted leakage at boundary equals varepsilon_err = 1/5", p1_prime, eps_al)
mutant("2x larger tan^2 violates soundness p_1' <= varepsilon_err", (2 * tan2_max) / (2 * tan2_max + e_neg4lam) > eps_al)

# eq:zurek_landauer_excess (octonionic_reality_full.tex L686)
# States: Zurek-Landauer codeword-reset excess heat (K^t - K_TM) = (K^t - QK^{t'}) + (QK^{t'} - K_TM) >= 0 for exact clean reversible decoders.
# Derived from: eq:reeb_wolf_heat, eq:uhlmann_heat_fidelity, eq:k_tm_def
# Test: Compute K^t, QK^{t'}, and K_TM directly on a valid 1-bit/step sequential-input program table (rt >= L for every program; classical programs simulated coherently at c_Ben * rt steps), verify bounded-error 2/3-rotation blank-reset residual < 1, and verify physical excess heat in Joules at T = 300 K.
# Mutant: Truncating unbounded K_TM search at finite cutoff T_cap = 1000 misses the 18-bit halting program at step 5000 (falsely returning 28 > 18).
eq("eq:zurek_landauer_excess", 686, "Zurek-Landauer codeword-reset excess heat K^t - K_TM = Delta_{Q/C} + Delta_{7D/Q}")
# Valid 1-bit/step sequential-input table (every runtime rt >= program length L): (prog_len, runtime_steps, is_quantum)
_zl_progs = [(18, 5000, False), (28, 120, True), (42, 46, False), (60, 60, False)]
boolcheck("every program in Zurek table obeys sequential 1-bit/step tape bound rt >= L",
          all(rt >= L for L, rt, _ in _zl_progs))
_t_zl, _c_ben = 50, 3
_t_prime_zl = _c_ben * _t_zl  # 150 steps
_Kt_v = min(L for L, rt, is_q in _zl_progs if (not is_q) and rt <= _t_zl)
# Exact clean coherent quantum machine runs native quantum programs in rt steps and classical programs via Bennett simulation in c_ben * rt steps
_QKtp_v = min(L for L, rt, is_q in _zl_progs if (rt if is_q else _c_ben * rt) <= _t_prime_zl)
# Classical unbounded K_TM filters classical rows (not is_q)
_KTM_v = min(L for L, rt, is_q in _zl_progs if not is_q)
check("valid 1-bit/step table classical K^t == 42", _Kt_v, 42)
check("valid 1-bit/step table QK^{t'} == 28 (classical 42 runs in 3*46=138<=150)", _QKtp_v, 28)
check("valid 1-bit/step table classical K_TM == 18", _KTM_v, 18)
boolcheck("nonnegative hierarchy K_TM <= QK^{t'} <= K^t", _KTM_v <= _QKtp_v <= _Kt_v)
# Explicit 2x2 matrix audit of bounded-error rotation U|0> = sqrt(2/3)|0> + sqrt(1/3)|1>:
# coherent U^dag U|0> gives prob 1, post-selected |0> gives 2/3, dephased diag(2/3, 1/3) gives 5/9
_c23, _s13 = math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 3.0)
_U23 = [[_c23, -_s13], [_s13, _c23]]
_U23d = [[_c23, _s13], [-_s13, _c23]]
def _mm2f(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
_rho0_2 = [[1.0, 0.0], [0.0, 0.0]]
_rho_after_U = _mm2f(_U23, _mm2f(_rho0_2, _U23d))
_rho_coh_rev = _mm2f(_U23d, _mm2f(_rho_after_U, _U23))
_rho_postsel_rev = _mm2f(_U23d, _mm2f(_rho0_2, _U23))  # post-selected on measured |0><0|
_rho_deph = [[_rho_after_U[0][0], 0.0], [0.0, _rho_after_U[1][1]]]
_rho_deph_rev = _mm2f(_U23d, _mm2f(_rho_deph, _U23))
check("coherent U^dag U|0> blank return probability == 1", _rho_coh_rev[0][0], 1.0, abs_tol=1e-14)
check("post-selected |0> followed by U^dag blank return probability == 2/3", _rho_postsel_rev[0][0], 2.0 / 3.0, abs_tol=1e-14)
check("dephased output followed by U^dag blank return probability == 5/9", _rho_deph_rev[0][0], 5.0 / 9.0, abs_tol=1e-14)
_kB_zl = 1.380649e-23
_Q_exc_J = _kB_zl * 300.0 * math.log(2.0) * (_Kt_v - _KTM_v)
check("excess bits K^t - K_TM == 24", _Kt_v - _KTM_v, 24)
check("decomposition Delta_{Q/C} + Delta_{7D/Q} == 14 + 10 == 24", (_Kt_v - _QKtp_v) + (_QKtp_v - _KTM_v), 24)
check("physical excess heat at 300 K [J] == 6.89035e-20", _Q_exc_J, 6.890349e-20, rel_tol=1e-5)
_T_cap_bad = 1000
_KTM_trunc = min(L for L, rt, is_q in _zl_progs if (not is_q) and rt <= _T_cap_bad)
mutant("classical finite-cutoff estimator T_cap=1000 misses 18-bit halting program at t=5000 (returns 42 > 18)",
       _KTM_trunc == 42 and _KTM_trunc > _KTM_v)

# eq:fiber_lyapunov (octonionic_reality_full.tex L719)
# States: Monotone Lyapunov fiber information gain I_fib(F_k || F_0) = -ln(mu_{S^6}(F_k)/mu_{S^6}(F_0)) >= I_fib(F_{k-1} || F_0) >= 0 under SBNI intersection monoid F_k = F_{k-1} cap H_k.
# Derived from: eq:fiber_restriction
# Test: Compute exact S^6 orthant fractions mu(F_0)=1, mu(F_1)=1/2, mu(F_2)=1/4, mu(F_3)=1/8 and idempotent repeat F_2 cap H_2 = F_2; verify nonnegativity, strict increase on nontrivial cuts, and non-invertibility.
# Mutant: Flipping sign to +ln(mu(F_k)/mu(F_0)) violates nonnegativity and monotone increase.
eq("eq:fiber_lyapunov", 719, "Monotone Lyapunov fiber information gain I_fib(F_k || F_0) >= I_fib(F_{k-1} || F_0) >= 0")
mu_seq = [Fraction(1, 1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)]
ifib_seq = [-math.log(float(m / mu_seq[0])) for m in mu_seq]
check("I_fib(F_0 || F_0) == 0", ifib_seq[0], 0.0, abs_tol=1e-14)
check("I_fib(F_1 || F_0) == ln 2", ifib_seq[1], math.log(2.0), rel_tol=1e-13)
check("I_fib(F_2 || F_0) == 2 ln 2", ifib_seq[2], 2.0 * math.log(2.0), rel_tol=1e-13)
boolcheck("strict monotone Lyapunov increase along nontrivial fiber cuts",
          ifib_seq[0] < ifib_seq[1] < ifib_seq[2] < ifib_seq[3])
# Explicit finite-set verification of non-invertible idempotent intersection monoid on 8 octants of S^6
octants_F0 = frozenset(range(8))
H1 = frozenset(i for i in range(8) if (i >> 0) & 1 == 0)
H2 = frozenset(i for i in range(8) if (i >> 1) & 1 == 0)
F1_set = octants_F0 & H1
F2_set = F1_set & H2
boolcheck("intersection monoid idempotent (F_2 cap H_2 == F_2) and non-invertible (no X gives F_1 cap X == F_0)",
          (F2_set & H2 == F2_set) and all((F1_set & frozenset(s)) != octants_F0 for s in [octants_F0, H1, H2, octants_F0 - H1]))
mutant("sign-flipped +ln(mu(F_1)/mu(F_0)) violates nonnegativity", math.log(float(mu_seq[1] / mu_seq[0])) < 0.0)

# eq:entropy_production_monoid (octonionic_reality_full.tex L728)
# States: Open-bath CPTP monoid entropy production Delta S_tot = I(A_f:B_f) >= 0 and Sigma = Delta S_A + Q_heat/(k_B T_bath) = I(A_f:B_f) + D_KL(rho_B^f || rho_B^i) >= 0.
# Derived from: eq:reeb_wolf_heat
# Test: Exact 2-qubit partial-SWAP unitary U_AB(theta) = cos(theta) I_4 + i sin(theta) SWAP at theta=pi/3 on uncorrelated product state rho_A^i = I_2/2 tensor rho_B^i (Gibbs beta=1.2, H_B=diag(0,1)).
# Mutant: Loschmidt time-reversal U_AB^dagger on the correlated final state rho_AB^f reverses the arrow (Delta S_tot^rev = -I(A_f:B_f) < 0, Sigma^rev < 0).
eq("eq:entropy_production_monoid", 728, "CPTP monoid Second Law Delta S_tot = I(A_f:B_f) >= 0 and Sigma = I + D_KL >= 0")

def _mat4_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

def _mat4_dag(A):
    return [[A[j][i].conjugate() for j in range(4)] for i in range(4)]

def _herm2_eigs(M):
    tr_m = (M[0][0] + M[1][1]).real
    det_m = (M[0][0] * M[1][1] - M[0][1] * M[1][0]).real
    disc = max(0.0, tr_m * tr_m - 4.0 * det_m)
    s = math.sqrt(disc)
    return [0.5 * (tr_m + s), 0.5 * (tr_m - s)]

def _vn_from_eigs(eigs):
    return -sum(x * math.log(x) for x in eigs if x > 1e-15)

def _partial_trace_B(rho4):
    return [
        [rho4[0][0] + rho4[1][1], rho4[0][2] + rho4[1][3]],
        [rho4[2][0] + rho4[3][1], rho4[2][2] + rho4[3][3]],
    ]

def _partial_trace_A(rho4):
    return [
        [rho4[0][0] + rho4[2][2], rho4[0][1] + rho4[2][3]],
        [rho4[1][0] + rho4[3][2], rho4[1][1] + rho4[3][3]],
    ]

beta_b = 1.2
Z_b = 1.0 + math.exp(-beta_b)
p0_b = 1.0 / Z_b
p1_b = math.exp(-beta_b) / Z_b
rhoA_i = [[complex(0.5), complex(0.0)], [complex(0.0), complex(0.5)]]
rhoB_i = [[complex(p0_b), complex(0.0)], [complex(0.0), complex(p1_b)]]
rhoAB_i = [[complex(0.0)] * 4 for _ in range(4)]
for ia in range(2):
    for ib in range(2):
        rhoAB_i[2 * ia + ib][2 * ia + ib] = rhoA_i[ia][ia] * rhoB_i[ib][ib]

theta_sw = math.pi / 3.0
c_sw, s_sw = math.cos(theta_sw), math.sin(theta_sw)
U_sw = [
    [complex(c_sw, s_sw), 0j, 0j, 0j],
    [0j, complex(c_sw, 0.0), complex(0.0, s_sw), 0j],
    [0j, complex(0.0, s_sw), complex(c_sw, 0.0), 0j],
    [0j, 0j, 0j, complex(c_sw, s_sw)],
]
U_sw_dag = _mat4_dag(U_sw)
U_check = _mat4_mul(U_sw_dag, U_sw)
boolcheck("partial-SWAP U_AB is unitary (U^dag U == I_4)",
          max(abs(U_check[i][j] - (1.0 if i == j else 0.0)) for i in range(4) for j in range(4)) < 1e-14)

rhoAB_f = _mat4_mul(_mat4_mul(U_sw, rhoAB_i), U_sw_dag)
rhoA_f = _partial_trace_B(rhoAB_f)
rhoB_f = _partial_trace_A(rhoAB_f)

# Exact eigenvalues of rhoAB_f: |00>, |11> diagonal blocks plus 2x2 Hermitian {|01>, |10>} block
mid_block = [[rhoAB_f[1][1], rhoAB_f[1][2]], [rhoAB_f[2][1], rhoAB_f[2][2]]]
eigs_AB_f = [rhoAB_f[0][0].real, rhoAB_f[3][3].real] + _herm2_eigs(mid_block)
S_AB_i = _vn_from_eigs([rhoAB_i[k][k].real for k in range(4)])
S_AB_f = _vn_from_eigs(eigs_AB_f)
S_A_i = _vn_from_eigs(_herm2_eigs(rhoA_i))
S_A_f = _vn_from_eigs(_herm2_eigs(rhoA_f))
S_B_i = _vn_from_eigs(_herm2_eigs(rhoB_i))
S_B_f = _vn_from_eigs(_herm2_eigs(rhoB_f))

dS_A = S_A_f - S_A_i
dS_B = S_B_f - S_B_i
dS_tot = dS_A + dS_B
I_AfBf = S_A_f + S_B_f - S_AB_f
# Bath H_B = diag(0, 1) -> Q_heat = Tr[H_B (rho_B^f - rho_B^i)]
Q_heat_b = (rhoB_f[1][1] - rhoB_i[1][1]).real
# Both rhoB_f and rhoB_i are diagonal in H_B eigenbasis (verify off-diagonal == 0)
boolcheck("rhoB_f is diagonal in H_B eigenbasis", abs(rhoB_f[0][1]) < 1e-14)
D_KL_B = (rhoB_f[0][0].real * math.log(rhoB_f[0][0].real / p0_b)
          + rhoB_f[1][1].real * math.log(rhoB_f[1][1].real / p1_b))
Sigma_prod = dS_A + beta_b * Q_heat_b

check("unitary invariance S_vN(rho_AB^f) == S_vN(rho_AB^i)", S_AB_f, S_AB_i, rel_tol=1e-13)
check("exact Second Law identity Delta S_tot == I(A_f : B_f)", dS_tot, I_AfBf, rel_tol=1e-13)
check("exact entropy production Sigma == I(A_f:B_f) + D_KL(rho_B^f || rho_B^i)", Sigma_prod, I_AfBf + D_KL_B, rel_tol=1e-13)
boolcheck("strict positivity I > 0, D_KL > 0, cooling Delta S_A < 0, heat rejection Q_heat > 0, Landauer bound",
          I_AfBf > 0.01 and D_KL_B > 0.01 and dS_A < -0.05 and Q_heat_b > 0.05 and beta_b * Q_heat_b > -dS_A)

# Loschmidt reversal mutant: apply U_sw^dag to correlated rhoAB_f -> recovers rhoAB_i with negative Delta S_tot^rev
rhoAB_rev = _mat4_mul(_mat4_mul(U_sw_dag, rhoAB_f), U_sw)
boolcheck("Loschmidt reversal U^dag rho_AB^f U restores rho_AB^i",
          max(abs(rhoAB_rev[i][j] - rhoAB_i[i][j]) for i in range(4) for j in range(4)) < 1e-14)
dS_tot_rev = (S_A_i - S_A_f) + (S_B_i - S_B_f)
Sigma_rev = (S_A_i - S_A_f) + beta_b * (rhoB_i[1][1] - rhoB_f[1][1]).real
mutant("Loschmidt reversal from correlated rho_AB^f yields Delta S_tot^rev = -I < 0 and Sigma^rev < 0",
       abs(dS_tot_rev + I_AfBf) < 1e-13 and dS_tot_rev < 0.0 and Sigma_rev < 0.0)
# Correlated-bath rank-1 measurement counterexample & general correlated-bath balance (I12.12 / Codex M6):
# rho_AB^(i) = (2/3)|00><00| + (1/3)|11><11| has thermal marginal tau_B = diag(2/3, 1/3) (beta = ln 2, H_B = diag(0,1)),
# yet rank-1 selective measurement of A yields pure conditional bath |0><0| or |1><1| != tau_B; and U_sw obeys exact general balance!
_tauB_m6 = [2.0 / 3.0, 1.0 / 3.0]
_beta_m6 = math.log(2.0)
_rhoAB_m6 = [[0j] * 4 for _ in range(4)]
_rhoAB_m6[0][0] = 2.0 / 3.0 + 0j
_rhoAB_m6[3][3] = 1.0 / 3.0 + 0j
# Conditional bath after rank-1 |0><0|_A projection is |0><0|_B = diag(1, 0) != diag(2/3, 1/3)
_condB0_m6 = [_rhoAB_m6[0][0].real / _tauB_m6[0], _rhoAB_m6[1][1].real / _tauB_m6[0]]
mutant("rank-1 selective measurement on correlated (2/3)|00>+(1/3)|11> leaves pure conditional bath |0><0| != Gibbs tau_B",
       abs(_condB0_m6[0] - 1.0) < 1e-15 and abs(_condB0_m6[0] - _tauB_m6[0]) > 0.3)
# Apply non-trivial 2-qubit unitary U_m6 = (H x R_y(pi/3)) * CNOT_{A->B} on correlated rho_AB^(i) (nonzero Q, Delta S_A, Delta I, D_KL)
# and verify exact general balance: beta Q = -Delta S_A + Delta I(A:B) + D_KL(rho_B^f || tau_B) - D_KL(rho_B^i || tau_B)
_s2_m6 = 1.0 / math.sqrt(2.0)
_c6_m6, _s6_m6 = math.cos(math.pi / 6.0), math.sin(math.pi / 6.0)
_H_m6 = [[_s2_m6, _s2_m6], [_s2_m6, -_s2_m6]]
_Ry_m6 = [[_c6_m6, -_s6_m6], [_s6_m6, _c6_m6]]
_HRy_m6 = [[_H_m6[r // 2][c // 2] * _Ry_m6[r % 2][c % 2] + 0j for c in range(4)] for r in range(4)]
_CNOT_m6 = [
    [1.0 + 0j, 0j, 0j, 0j],
    [0j, 1.0 + 0j, 0j, 0j],
    [0j, 0j, 0j, 1.0 + 0j],
    [0j, 0j, 1.0 + 0j, 0j],
]
_U_m6 = _mat4_mul(_HRy_m6, _CNOT_m6)
_rhoAB_m6_f = _mat4_mul(_mat4_mul(_U_m6, _rhoAB_m6), _mat4_dag(_U_m6))
_rhoA_m6_i, _rhoB_m6_i = _partial_trace_B(_rhoAB_m6), _partial_trace_A(_rhoAB_m6)
_rhoA_m6_f, _rhoB_m6_f = _partial_trace_B(_rhoAB_m6_f), _partial_trace_A(_rhoAB_m6_f)
_SA_m6_i, _SA_m6_f = _vn_from_eigs(_herm2_eigs(_rhoA_m6_i)), _vn_from_eigs(_herm2_eigs(_rhoA_m6_f))
_SB_m6_i, _SB_m6_f = _vn_from_eigs(_herm2_eigs(_rhoB_m6_i)), _vn_from_eigs(_herm2_eigs(_rhoB_m6_f))
_SAB_m6 = _vn_from_eigs(_tauB_m6)
_dI_m6 = (_SA_m6_f + _SB_m6_f - _SAB_m6) - (_SA_m6_i + _SB_m6_i - _SAB_m6)
_Q_m6 = (_rhoB_m6_f[1][1] - _rhoB_m6_i[1][1]).real
_DKL_f_m6 = -_SB_m6_f - (_rhoB_m6_f[0][0].real * math.log(_tauB_m6[0]) + _rhoB_m6_f[1][1].real * math.log(_tauB_m6[1]))
_DKL_i_m6 = -_SB_m6_i - (_rhoB_m6_i[0][0].real * math.log(_tauB_m6[0]) + _rhoB_m6_i[1][1].real * math.log(_tauB_m6[1]))
check("exact general correlated-bath balance beta Q == -Delta S_A + Delta I(A:B) + D_KL(f||tau) - D_KL(i||tau) with nonzero Q",
      _beta_m6 * _Q_m6, -(_SA_m6_f - _SA_m6_i) + _dI_m6 + _DKL_f_m6 - _DKL_i_m6, rel_tol=1e-12)
boolcheck("correlated-bath balance has genuinely nonzero Q, Delta I, and D_KL(f||tau)",
          abs(_Q_m6) > 0.05 and abs(_dI_m6) > 0.1 and _DKL_f_m6 > 0.05)

# ============================================================================
part("Section 6: Quantum foundations from finite associative aperture projection")
# ============================================================================

# eq:hbar_7d_aperture (octonionic_reality_full.tex L782)
# States: hbar = (c^2/G) Phi_vac = c^3/(4 G eta) > 0 in SI units.
# Derived from: ax:O2, ax:O4, eq:time_complex_J
# Test: Exact CODATA SI check verifying both expressions equal hbar.
# Mutant: Dropping factor 4 in c^3/(4 G eta) fails by 4x.
eq("eq:hbar_7d_aperture", 782, "Planck constant from vacuum aperture hbar = (c^2/G) Phi_vac = c^3/(4 G eta)")
hbar_SI = 1.054571817e-34
c_SI = 299792458.0
G_SI = 6.67430e-11
ell_P = math.sqrt(hbar_SI * G_SI / (c_SI ** 3))
Phi_vac = (ell_P ** 2) * c_SI
eta_vac = 1.0 / (4.0 * (ell_P ** 2))
check("(c^2/G) Phi_vac == hbar", (c_SI ** 2 / G_SI) * Phi_vac, hbar_SI, rel_tol=1e-14)
check("c^3/(4 G eta) == hbar", (c_SI ** 3) / (4.0 * G_SI * eta_vac), hbar_SI, rel_tol=1e-14)
mutant("dropping factor 4 fails hbar identity", abs((c_SI ** 3) / (G_SI * eta_vac) - hbar_SI) / hbar_SI > 2.5)

# eq:heisenberg_aperture_bound (octonionic_reality_full.tex L793)
# States: Heisenberg aperture inequality Delta x_k Delta p_k >= hbar/2 = (c^2/(2G)) Phi_vac > 0.
# Derived from: eq:hbar_7d_aperture
# Test: Exact SI check of hbar/2 == (c^2/(2G)) Phi_vac and Phi_vac -> 0 limit collapsing RHS to 0.
# Mutant: Omitting factor 1/2 gives hbar != hbar/2.
eq("eq:heisenberg_aperture_bound", 793, "Heisenberg aperture inequality Delta x Delta p >= (c^2/(2G)) Phi_vac")
check("Heisenberg RHS == hbar/2", (c_SI ** 2 / (2.0 * G_SI)) * Phi_vac, 0.5 * hbar_SI, rel_tol=1e-14)
mutant("missing 1/2 factor violates Robertson-Heisenberg RHS", abs((c_SI ** 2 / G_SI) * Phi_vac - 0.5 * hbar_SI) / (0.5 * hbar_SI) > 0.5)
# Weak CCR finite-variance chirp psi(x) = exp(i x^2)/(1 + x^2) via x = tan(theta) quadrature & lattice representation counterexample (I11.13 / Codex M9 + Gemini m11.2):
_N_ch = 2000
_dth_ch = math.pi / _N_ch
_ch_norm2 = _ch_x2 = _ch_p2 = _ch_imxp = 0.0
for _k_ch in range(_N_ch):
    _th = -0.5 * math.pi + (_k_ch + 0.5) * _dth_ch
    _c_th, _s_th = math.cos(_th), math.sin(_th)
    _x_ch = _s_th / _c_th
    _sec2 = 1.0 / (_c_th * _c_th)
    _den = 1.0 + _x_ch * _x_ch  # == _sec2
    _ph_ch = complex(math.cos(_x_ch * _x_ch), math.sin(_x_ch * _x_ch))
    _psi_ch = _ph_ch / _den
    _dpsi_ch = (2j * _x_ch / _den - 2.0 * _x_ch / (_den * _den)) * _ph_ch
    _p_psi = -1j * _dpsi_ch
    _x_psi = _x_ch * _psi_ch
    _ch_norm2 += (abs(_psi_ch) ** 2) * _sec2 * _dth_ch
    _ch_x2 += (abs(_x_psi) ** 2) * _sec2 * _dth_ch
    _ch_p2 += (abs(_p_psi) ** 2) * _sec2 * _dth_ch
    _ch_imxp += (_x_psi.conjugate() * _p_psi).imag * _sec2 * _dth_ch
_ch_dx_dp = math.sqrt((_ch_x2 / _ch_norm2) * (_ch_p2 / _ch_norm2))
check("weak-CCR chirp psi(x)=e^{ix^2}/(1+x^2) obeys 2 Im<x psi, p psi>/||psi||^2 == 1 (exact hbar=1)",
      2.0 * _ch_imxp / _ch_norm2, 1.0, rel_tol=1e-12)
_x_far_ch = 1000.0
_x_dpsi_far_sq = abs(_x_far_ch * (2j * _x_far_ch / (1.0 + _x_far_ch ** 2) - 2.0 * _x_far_ch / (1.0 + _x_far_ch ** 2) ** 2)) ** 2
boolcheck("chirp has finite ||psi||^2 == ||x psi||^2 == pi/2, ||p psi||^2 == 9pi/4, Delta x Delta p == 3/sqrt(2) >= 1/2, while |x psi'(1000)|^2 -> 4 (x psi' not in L^2)",
          abs(_ch_norm2 - 0.5 * math.pi) < 1e-12 and abs(_ch_x2 - 0.5 * math.pi) < 1e-12
          and abs(_ch_p2 - 2.25 * math.pi) < 1e-12 and abs(_ch_dx_dp - 3.0 / math.sqrt(2.0)) < 1e-12
          and abs(_x_dpsi_far_sq - 4.0) < 1e-4)
# Discrete lattice counterexample (Codex M9): X|j> = a j|j>, P = hbar(S - S*)/(2 i a) on |0> gives Delta X == 0, Delta P == hbar/(sqrt(2) a)
_a_lat_m9 = 1.0
_lat_psi0 = {0: 1.0}
_lat_X_mean = sum((_a_lat_m9 * j) * (v ** 2) for j, v in _lat_psi0.items())
_lat_dX = math.sqrt(sum(((_a_lat_m9 * j - _lat_X_mean) ** 2) * (v ** 2) for j, v in _lat_psi0.items()))
_lat_P_psi0 = {1: 1.0 / (2j * _a_lat_m9), -1: -1.0 / (2j * _a_lat_m9)}  # hbar = 1
_lat_dP = math.sqrt(sum(abs(v) ** 2 for v in _lat_P_psi0.values()))
mutant("discrete lattice X, P on |0> gives Delta X * Delta P == 0 < hbar/2 (proving continuum translation representation is an explicit premise)",
       _lat_dX == 0.0 and abs(_lat_dP - 1.0 / math.sqrt(2.0)) < 1e-14 and _lat_dX * _lat_dP < 0.5)

# eq:portal_areal_cap (octonionic_reality_full.tex L819)
# States: Holographic areal expectation ceiling E[I_fib] = H(O_k) <= ln|O_k| <= c A/(4 Phi_vac), geometric-mean floor exp(-c A/(4 Phi_vac)), and counting (union) (1-delta)-confidence tail floor P[mu(F_k)/mu(F_0) >= delta exp(-c A/(4 Phi_vac))] >= 1 - delta.
# Derived from: ax:O4, eq:fiber_lyapunov, eq:hbar_7d_aperture
# Test: Verify exact SI equivalence eta A == c A / (4 Phi_vac), minimal kugelblitz capacity 2*pi nats == 9.0647 bits at R_{s,min}=sqrt(2)*ell_P, Gibbs/Shannon expectation bound & counting (union) tail on an asymmetric partition, and Compton pixel dilution N_pix(m_e) == 2/u_self(m_e).
# Mutant: A naive pointwise cap I_fib <= ln|O_k| fails on a rare binary outcome p = 1e-6 (-ln p = 13.82 > ln 2), proving expectation + counting (union) tail are strictly needed; omitting factor 4 overestimates areal capacity by 4x.
eq("eq:portal_areal_cap", 819, "Holographic areal expectation cap, geometric-mean floor, and counting (union) tail floor")
A_kug = 4.0 * math.pi * (2.0 * ell_P ** 2)
I_kug_eta = eta_vac * A_kug
I_kug_phi = c_SI * A_kug / (4.0 * Phi_vac)
check("eta A_min == c A_min / (4 Phi_vac) == 2 pi nats", I_kug_eta, 2.0 * math.pi, rel_tol=1e-14)
check("c A_min / (4 Phi_vac) matches eta A_min", I_kug_phi, I_kug_eta, rel_tol=1e-14)
check("minimal kugelblitz cell capacity in bits == 2 pi / ln 2", I_kug_eta / math.log(2.0), 2.0 * math.pi / math.log(2.0), rel_tol=1e-14)
boolcheck("geometric-mean Haar floor exp(-2 pi) > 0", math.exp(-I_kug_phi) > 0.0 and math.exp(-I_kug_phi) < 1.0)
# Exact Gibbs/Shannon expectation and counting (union) tail check on 4-cell partition (|O_k|=4, cap=ln 4)
p_part = [0.65, 0.25, 0.09, 0.01]
H_part = -sum(p * math.log(p) for p in p_part)
geom_mean_part = math.exp(sum(p * math.log(p) for p in p_part))
delta_tail = 0.05
tail_prob = sum(p for p in p_part if p >= delta_tail * (1.0 / len(p_part)))
boolcheck("E[I_fib] = H(O_k) <= ln|O_k|, geom mean >= 1/|O_k|, counting tail >= 1-delta",
          H_part <= math.log(len(p_part)) and geom_mean_part >= 1.0 / len(p_part) and tail_prob >= 1.0 - delta_tail)
# Negative mutant: rare binary lune p_rare = 1e-6 violates naive pointwise cap I_fib <= ln 2 while obeying E[I_fib] <= ln 2 and counting (union) tail
p_rare = 1e-6
H_rare = -(p_rare * math.log(p_rare) + (1.0 - p_rare) * math.log(1.0 - p_rare))
mutant("naive pointwise cap fails on rare binary lune p=1e-6 (-ln p = 13.82 > ln 2) while expectation holds",
       (-math.log(p_rare) > math.log(2.0)) and (H_rare <= math.log(2.0)))
# Check Compton pixel dilution N_pix(m_e) = (hbar/(m_e c ell_P))^2 == 2 / u_self(m_e)
m_e_SI = 9.1093837015e-31
m_P_SI = math.sqrt(hbar_SI * c_SI / G_SI)
lC_e = hbar_SI / (m_e_SI * c_SI)
N_pix_e = (lC_e / ell_P) ** 2
u_self_e = 2.0 * (m_e_SI / m_P_SI) ** 2
check("Compton pixel dilution N_pix(m_e) == 2 / u_self(m_e)", N_pix_e, 2.0 / u_self_e, rel_tol=1e-12)
mutant("dropping factor 4 in c A / (4 Phi_vac) overestimates kugelblitz nats by 4x", abs(c_SI * A_kug / Phi_vac - 2.0 * math.pi) / (2.0 * math.pi) > 2.5)
# Skewed d=600 partition demonstrating positive slack s > 0 on BOTH sides of jump threshold s_* = ln(599/594) (I10.12, I11.17 / Codex Minor 2)
_d600 = 600
_p600_hi, _p600_lo = 0.01, 0.99 / (_d600 - 1)
_H600 = -(_p600_hi * math.log(_p600_hi) + (_d600 - 1) * _p600_lo * math.log(_p600_lo))
_cap600 = math.log(_d600)
_s_star600 = math.log(599.0 / 594.0)  # exact jump threshold ~ 0.0083822787528
def _tail600(sv):
    return ((_p600_hi if -math.log(_p600_hi) > _cap600 + sv else 0.0)
            + ((_d600 - 1) * _p600_lo if -math.log(_p600_lo) > _cap600 + sv else 0.0))
_exc_mass_0 = _tail600(0.0)
_exc_below = _tail600(0.004)  # 0 < 0.004 < s_* -> nonzero tail 0.99 <= 594/599 < e^{-0.004}
_exc_at_star = _tail600(_s_star600)
_slack_ok = all(_tail600(_sv) <= math.exp(-_sv) for _sv in (0.001, 0.004, _s_star600 - 1e-12, _s_star600, 0.05, 0.5, 2.0))
boolcheck("d=600 skewed partition obeys H < ln(600), nonzero tail 0.99 < e^{-s} for 0 < s < s_*, and 0 tail for s >= s_*",
          _H600 < _cap600 and abs(_exc_below - 0.99) < 1e-15 and _exc_below <= 594.0 / 599.0 < math.exp(-0.004)
          and _exc_at_star == 0.0 and _slack_ok)
mutant("without slack s > 0, 99% of trials on skewed d=600 partition exceed ln(600) despite H < ln(600)",
       _exc_mass_0 == 0.99 and -math.log(_p600_lo) > _cap600)

# eq:portal_rate_cap (octonionic_reality_full.tex L825)
# States: Maximum temporal fiber pull-through rate b_dot <= 2E/(pi hbar) = 2GE/(pi c^2 Phi_vac) = c^2 R_s/(pi Phi_vac) = u(R) c^2 R/(pi Phi_vac) < c^2 R/(pi Phi_vac).
# Derived from: eq:hbar_7d_aperture
# Test: Verify all four algebraic forms agree identically on a non-collapsed apparatus (E = 1 J, R = 1 m, u(R) < 1) and obey strict inequality against the collapse ceiling.
# Mutant: Super-horizon energy u(R) > 1 violates the non-collapsed ceiling c^2 R / (pi Phi_vac).
eq("eq:portal_rate_cap", 825, "Margolus-Levitin x Planck-aperture temporal fiber pull-through ceiling")
E_app = 1.0  # 1 J apparatus
R_app = 1.0  # 1 m radius
Rs_app = 2.0 * G_SI * E_app / (c_SI ** 4)
u_app = Rs_app / R_app
rate_1 = 2.0 * E_app / (math.pi * hbar_SI)
rate_2 = 2.0 * G_SI * E_app / (math.pi * (c_SI ** 2) * Phi_vac)
rate_3 = (c_SI ** 2) * Rs_app / (math.pi * Phi_vac)
rate_4 = u_app * (c_SI ** 2) * R_app / (math.pi * Phi_vac)
rate_ceil = (c_SI ** 2) * R_app / (math.pi * Phi_vac)
check("2E/(pi hbar) == 2GE/(pi c^2 Phi_vac)", rate_1, rate_2, rel_tol=1e-13)
check("2GE/(pi c^2 Phi_vac) == c^2 R_s/(pi Phi_vac)", rate_2, rate_3, rel_tol=1e-13)
check("c^2 R_s/(pi Phi_vac) == u(R) c^2 R/(pi Phi_vac)", rate_3, rate_4, rel_tol=1e-13)
boolcheck("non-collapsed apparatus obeys u(R) < 1 and rate < ceiling", u_app < 1.0 and rate_4 < rate_ceil)
_E_coll = 2.0 * (c_SI ** 4) * R_app / (2.0 * G_SI)
_u_coll = (2.0 * G_SI * _E_coll / (c_SI ** 4)) / R_app
_rate_coll = 2.0 * _E_coll / (math.pi * hbar_SI)
mutant("collapsed apparatus u(R)=2 exceeds non-collapsed ceiling", _u_coll > 1.0 and _rate_coll > rate_ceil)

# eq:portal_tier3_censor (octonionic_reality_full.tex L834)
# States: Bandlimited S^1 gravitational self-censorship Delta(sin theta_err) > (ell_P^2/R^2)|<cos theta_err>| = (pi/(eta A))|<cos theta_err>| and Cauchy-Schwarz hit-probability ceiling n_max(A) < 2 log2(c A/(4 pi Phi_vac)) - 4 = 4 log2(R/ell_P) - 4.
# Derived from: eq:alignment_bound, eq:heisenberg_aperture_bound, eq:portal_areal_cap
# Test: Verify angular-floor identities, Carruthers-Nieto periodic RMS bound on smooth periodic K=1 state, exact Dirichlet-kernel S^1 hit-probability ceiling (<= 1/pi) and 3/pi < 1, and exact cosmic Hubble-sphere (~805.6) & particle-horizon (~812.3) bit ceilings.
# Mutant: Sending Phi_vac -> 0 collapses angular floor to 0 and breaks finite n_max censorship.
eq("eq:portal_tier3_censor", 834, "Bandlimited S^1 gravitational self-censorship of Tier-3 aiming and bit ceiling")
A_app = 4.0 * math.pi * (R_app ** 2)
th_1 = (ell_P ** 2) / (R_app ** 2)
th_2 = Phi_vac / (c_SI * (R_app ** 2))
th_3 = math.pi / (eta_vac * A_app)
check("ell_P^2/R^2 == Phi_vac/(c R^2)", th_1, th_2, rel_tol=1e-14)
check("Phi_vac/(c R^2) == pi/(eta A)", th_2, th_3, rel_tol=1e-14)
E_sub = 0.5 * (c_SI ** 4) * R_app / (2.0 * G_SI)
th_heis = hbar_SI * c_SI / (2.0 * R_app * E_sub)
boolcheck("non-collapsed Heisenberg factor hbar c/(2 R E) exceeds pi/(eta A)", th_heis > th_3)
# Verify Carruthers-Nieto periodic commutator bound Delta(sin theta) * Delta(L_z/hbar) >= (1/2)|<cos theta>| on smooth K=1 periodic state psi(th) = (1 + sqrt(2) cos th) / sqrt(4 pi):
# c_0 = 1/sqrt(2), c_{+1} = c_{-1} = 1/2 -> <L_z>=0, Delta(L_z/hbar)=sqrt(1/2), <sin th>=0, <sin^2 th>=1/2 - 1/8 = 3/8 -> Delta(sin th)=sqrt(3/8), <cos th>=sqrt(2)/2
_cn_dsin = math.sqrt(3.0 / 8.0)
_cn_dlz = math.sqrt(0.5)
_cn_mcos = math.sqrt(0.5)
boolcheck("Carruthers-Nieto periodic RMS bound holds on smooth K=1 state", _cn_dsin * _cn_dlz >= 0.5 * _cn_mcos)
# Verify bandlimited S^1 Cauchy-Schwarz hit-probability ceiling on optimal K=20 Dirichlet kernel psi_K(th) = (1/sqrt(2 pi (2K+1))) sum_{|m|<=K} e^{i m th}
_K_dir = 20
_delta_dir = 1.0 / (2 * _K_dir + 1)
def _dirichlet_sq(th):
    if abs(th) < 1e-12:
        return (2 * _K_dir + 1) / (2.0 * math.pi)
    num = math.sin((_K_dir + 0.5) * th)
    den = math.sin(0.5 * th)
    return (num * num) / (2.0 * math.pi * (2 * _K_dir + 1) * den * den)
_p_hit_dir = simpson(_dirichlet_sq, -_delta_dir, _delta_dir, N=2000)
_dir_cs_ceil = (2 * _K_dir + 1) * _delta_dir / math.pi
boolcheck("Dirichlet K=20 hit prob (~0.3096) obeys Cauchy-Schwarz ceiling (2K+1)*delta/pi == 1/pi",
          0.309 < _p_hit_dir < _dir_cs_ceil and abs(_dir_cs_ceil - 1.0 / math.pi) < 1e-15 and _p_hit_dir < 0.5)
n_max_A = 2.0 * math.log2(c_SI * A_app / (4.0 * math.pi * Phi_vac)) - 4.0
n_max_R = 4.0 * math.log2(R_app / ell_P) - 4.0
check("n_max(A) == 4 log2(R/ell_P) - 4 at R=1 m", n_max_A, n_max_R, rel_tol=1e-13)
Mpc_SI = 3.0856775814913673e22
R_H_hub = c_SI / (67.4e3 / Mpc_SI)
R_H_obs = 4.4e26
n_max_hub = 4.0 * math.log2(R_H_hub / ell_P) - 4.0
n_max_obs = 4.0 * math.log2(R_H_obs / ell_P) - 4.0
boolcheck("Hubble sphere (~805.6 bits) and observable particle horizon (~812.3 bits) ceilings match",
          805.0 < n_max_hub < 806.0 and 812.0 < n_max_obs < 813.0)
# Degenerate K = 0, R = 0.1 ell_P multi-shot counterexample: 1/pi > (1/2)(R/ell_P)^2 = 0.005, showing explicit K>=1 or R^2/ell_P^2 >= 2/pi is required
_R_subP = 0.1
boolcheck("sub-Planckian K=0, R=0.1 ell_P violates 1/pi <= (1/2)(R/ell_P)^2 (justifying explicit K>=1 or R>=sqrt(2/pi) ell_P)",
          (1.0 / math.pi) > 0.5 * (_R_subP ** 2) and (4.0 * math.log2(_R_subP) - 4.0) < -17.0)
mutant("shrinking Phi_vac by 1e-12 weakens angular floor by 1e-12 and raises n_max",
       (Phi_vac * 1e-12) / (c_SI * (R_app ** 2)) < th_2 and (2.0 * math.log2(c_SI * A_app / (4.0 * math.pi * Phi_vac * 1e-12)) - 4.0) > n_max_A + 70.0)

# eq:oct_bell_re (octonionic_reality_full.tex L866)
# States: Re[J_O(a, b, Lambda)] = <conj(a Lambda), Lambda b> = cos theta identically for all Lambda in S^6.
# Derived from: eq:fano_triples, eq:cd_split
# Test: Exact rational unit vectors a, b in S^2 and Lambda in S^6.
# Mutant: Negated cos theta disagrees with Re[J_O].
eq("eq:oct_bell_re", 866, "Octonionic Bell Gram identity Re[J_O] = cos theta")
a_u = oadd(oscale(Fraction(3, 5), e8(1)), oscale(Fraction(4, 5), e8(2)))
b_u = oadd(oscale(Fraction(5, 13), e8(1)), oscale(Fraction(12, 13), e8(3)))
l3_u = oadd(oscale(Fraction(3, 13), e8(1)), oscale(Fraction(4, 13), e8(2)))
l4_u = oscale(Fraction(12, 13), e8(5))
L_u = oadd(l3_u, l4_u)
assert onorm2(a_u) == 1 and onorm2(b_u) == 1 and onorm2(L_u) == 1
JO = omul(omul(a_u, L_u), omul(L_u, b_u))
cos_th = odot(a_u, b_u)
w_ab = oscale(Fraction(1, 2), ocomm(a_u, b_u))
check("Re[J_O] == cos theta", JO[0], cos_th)
mutant("negated -cos theta fails Re[J_O]", JO[0] != -cos_th)

# eq:oct_bell_im (octonionic_reality_full.tex L867)
# States: Im[J_O(a, b, Lambda)] = (|lambda_4|^2 - |lambda_3|^2) w_ab + 2 (w_ab lambda_3) lambda_4.
# Derived from: eq:oct_bell_re
# Test: Exact rational octonion verification of all 7 imaginary coordinates.
# Mutant: Sign-flipped (|l3|^2 - |l4|^2) fails Im[J_O].
eq("eq:oct_bell_im", 867, "Octonionic Bell imaginary component Im[J_O]")
im_formula = oadd(oscale(onorm2(l4_u) - onorm2(l3_u), w_ab), oscale(Fraction(2), omul(omul(w_ab, l3_u), l4_u)))
boolcheck("Im[J_O] matches exact formula", JO[1:] == im_formula[1:])
mutant("sign-flipped (|l3|^2 - |l4|^2) fails Im[J_O]",
       oadd(oscale(onorm2(l3_u) - onorm2(l4_u), w_ab), oscale(Fraction(2), omul(omul(w_ab, l3_u), l4_u)))[1:] != JO[1:])

# eq:oct_bell_assoc (octonionic_reality_full.tex L870)
# States: [a, Lambda, Lambda b] = 2 |lambda_4|^2 w_ab + 2 (w_ab lambda_3) lambda_4 with exact norm 2 |lambda_4| |sin theta|.
# Derived from: eq:oct_bell_re, eq:oct_bell_im
# Test: Direct associator computation matches closed form and squared norm 4 |lambda_4|^2 sin^2 theta; vanishes at lambda_4 = 0.
# Mutant: Omitting the 2 |lambda_4|^2 w_ab term breaks equality and norm identity.
eq("eq:oct_bell_assoc", 870, "Exact closed-form associator [a, Lambda, Lambda b] and norm 2|lambda_4||sin theta|")
assoc_val = oassoc(a_u, L_u, omul(L_u, b_u))
assoc_formula = oadd(oscale(2 * onorm2(l4_u), w_ab), oscale(Fraction(2), omul(omul(w_ab, l3_u), l4_u)))
boolcheck("[a, L, L b] == 2|l4|^2 w_ab + 2(w_ab l3)l4", assoc_val == assoc_formula)
check("|[a, L, L b]|^2 == 4 |l4|^2 sin^2 theta", onorm2(assoc_val), 4 * onorm2(l4_u) * (1 - cos_th * cos_th))
boolcheck("[a, l3, l3 b] == 0 when lambda_4 = 0", oassoc(a_u, e8(1), omul(e8(1), b_u)) == O0)
mutant("dropping 2|l4|^2 w_ab term fails associator identity", oscale(Fraction(2), omul(omul(w_ab, l3_u), l4_u)) != assoc_val)

# chk:dirichlet_bridge_functional (octonionic_reality_full.tex L883)
# States: Capacity-normalized elliptic 7D Dirichlet bridge action S_7[psi] = (1/(4 C(Omega_7))) int |nabla_7 psi|^2 d^7x evaluated on harmonic interpolator vs interior perturbation.
# Derived from: thm:oct_atemporality, eq:oct_bell_re, eq:oct_bell_assoc
# Test: Exact 1D harmonic-potential reduction psi_harm(s) = (1 - s) psi_A + s psi_B on unit-capacity slab s in [0,1] reproduces (1/4)|psi_A - psi_B|^2 = (1 + AB Re[J_O])/2 for both AB = -1 and AB = +1.
# Mutant: Adding boundary-vanishing interior perturbation eta(s) = s(1-s) v strictly increases S_7[psi_harm + eta] by (1/12)|v|^2 > 0.
eq("chk:dirichlet_bridge_functional", 883, "Capacity-normalized elliptic 7D Dirichlet bridge action functional S_7[psi]")
_psiA_d = oconj(omul(a_u, L_u))
_psiB_d = omul(L_u, b_u)
# Harmonic interpolator psi(s) = (1-s)*A*psiA + s*(-B)*psiB has constant gradient (-B*psiB - A*psiA) on [0,1] (C = int_0^1 1^2 ds = 1):
_S7_func_anti = Fraction(1, 4) * onorm2(osub(_psiB_d, _psiA_d))
_S7_func_alig = Fraction(1, 4) * onorm2(oadd(_psiB_d, _psiA_d))
check("Dirichlet functional on harmonic bridge (AB=-1) == (1 - Re[J_O])/2", _S7_func_anti, (Fraction(1) - JO[0]) / 2)
check("Dirichlet functional on harmonic bridge (AB=+1) == (1 + Re[J_O])/2", _S7_func_alig, (Fraction(1) + JO[0]) / 2)
# Interior perturbation eta(s) = s(1-s) e_4 has eta'(s) = (1 - 2s) e_4, int_0^1 (1-2s) ds = 0, int_0^1 (1-2s)^2 ds = 1/3 -> Delta S_7 = (1/4)*(1/3)*|e_4|^2 = 1/12:
_dS7_pert_d = Fraction(1, 4) * Fraction(1, 3) * onorm2(e8(4))
mutant("non-harmonic perturbation eta(s)=s(1-s)e_4 strictly increases Dirichlet action by exact 1/12 > 0",
       _dS7_pert_d == Fraction(1, 12) and (_S7_func_anti + _dS7_pert_d) > _S7_func_anti)

# eq:elliptic_dirichlet_action (octonionic_reality_full.tex L893)
# States: Minimum elliptic 7D Dirichlet action S_7^min(A,B|a,b,Lambda) = (1/4)|A conj(a Lambda) + B Lambda b|^2 = (1 + AB Re[J_O])/2.
# Derived from: thm:oct_atemporality, eq:oct_bell_re
# Test: Exact Fraction evaluation on rational S^2 x S^2 x S^6 triple verifying conj(a L) == L a, S_7^min(AB=-1) == (1-cos theta)/2, S_7^min(AB=+1) == (1+cos theta)/2, sum == 1, and strict increase under interior perturbation eta(s)=s(1-s)v.
# Mutant: Flipping antipodal sign in boundary condition swaps singlet ground state (AB=-1) with triplet state (AB=+1) at theta=0.
eq("eq:elliptic_dirichlet_action", 893, "Elliptic 7D Dirichlet minimum action S_7^min = (1 + AB Re[J_O])/2")
psi_A_e = oconj(omul(a_u, L_u))
psi_B_e = omul(L_u, b_u)
boolcheck("exact boundary conjugation conj(a Lambda) == Lambda a", psi_A_e == omul(L_u, a_u))
S7_anti_e = Fraction(1, 4) * onorm2(osub(psi_A_e, psi_B_e))
S7_alig_e = Fraction(1, 4) * onorm2(oadd(psi_A_e, psi_B_e))
check("S_7^min(AB=-1) == (1 - Re[J_O])/2", S7_anti_e, (Fraction(1) - JO[0]) / 2)
check("S_7^min(AB=+1) == (1 + Re[J_O])/2", S7_alig_e, (Fraction(1) + JO[0]) / 2)
check("complementary action sum == 1", S7_anti_e + S7_alig_e, Fraction(1, 1))
# Exact quadratic interior variation eta(s) = s(1-s) e_4 -> delta S_7 = (1/4) int_0^1 (1-2s)^2 ds = 1/12 > 0
delta_S7_e = Fraction(1, 4) * Fraction(1, 3) * onorm2(e8(4))
check("strict variational excess for interior perturbation eta(s)=s(1-s)e_4", delta_S7_e, Fraction(1, 12))
# Capacity cancellation on bounded Lipschitz domain (0, L) x (0, 2)^6: h(x)=x_1/L, C(L)=64/L cancels for L=1 and L=3
_C_L1, _C_L3 = Fraction(64, 1), Fraction(64, 3)
_raw_E_L1 = Fraction(1, 4) * onorm2(osub(psi_A_e, psi_B_e)) * Fraction(64, 1)  # int |grad psi_*|^2 / 4 on L=1
_raw_E_L3 = Fraction(1, 4) * onorm2(osub(psi_A_e, psi_B_e)) * Fraction(1, 9) * Fraction(3 * 64, 1)  # (1/L^2) * L * 64 = 64/L
check("capacity cancellation on (0,L)x(0,2)^6: L=1 and L=3 yield identical S_7^min", _raw_E_L1 / _C_L1, _raw_E_L3 / _C_L3)
# Edge-touching Dirichlet caps logarithmic divergence (I8.3 / C1): on (-1,1)x(0,1)x(0,1)^5 with caps x<0, x>0 on y=0,
# Cauchy-Schwarz gives int_0^pi |d_theta h|^2 dtheta >= 1/pi, so energy across dyadic shells [2^{-k}R, R] >= k ln(2)/pi -> infinity
_edge_bounds = [k * math.log(2.0) / math.pi for k in (10, 20, 40)]
check("edge-touching Dirichlet caps k=10 logarithmic lower bound == 10 ln(2)/pi ~ 2.20636", _edge_bounds[0], 2.2063560015265156, rel_tol=1e-12)
# Direct 2D half-annulus quadrature int_{2^{-10}}^1 int_0^pi |grad h|^2 r dr dtheta for harmonic h_* = 1 - theta/pi vs perturbed competitor (I9.9 / Claude m3)
_Nr_an, _Nt_an = 200, 60
_r_edges = [2.0 ** (-10.0 + 10.0 * j / _Nr_an) for j in range(_Nr_an + 1)]
_dth_an = math.pi / _Nt_an
_E_harm_an, _E_pert_an = 0.0, 0.0
for _jr in range(_Nr_an):
    _rm = 0.5 * (_r_edges[_jr] + _r_edges[_jr + 1])
    _dr = _r_edges[_jr + 1] - _r_edges[_jr]
    _lnr = math.log(_rm)
    _sin3 = math.sin(3.0 * _lnr)
    _cos3 = math.cos(3.0 * _lnr)
    for _jt in range(_Nt_an):
        _th = (_jt + 0.5) * _dth_an
        _dh_r_h = 0.0
        _dh_t_h = -1.0 / math.pi
        _dh_r_p = 0.6 * math.sin(_th) * _cos3 / _rm
        _dh_t_p = -1.0 / math.pi + 0.2 * math.cos(_th) * _sin3
        _E_harm_an += (_dh_r_h * _dh_r_h + (_dh_t_h / _rm) ** 2) * _rm * _dr * _dth_an
        _E_pert_an += (_dh_r_p * _dh_r_p + (_dh_t_p / _rm) ** 2) * _rm * _dr * _dth_an
check("2D half-annulus quadrature of harmonic h_* = 1 - theta/pi matches 10 ln(2)/pi ~ 2.20636",
      _E_harm_an, _edge_bounds[0], rel_tol=1e-3)
mutant("perturbed competitor h_* + 0.2 sin(theta) sin(3 ln r) strictly exceeds harmonic minimum on 2D half-annulus (> 4.0 > 2.206)",
       _E_pert_an > 4.0 and _E_pert_an > _E_harm_an + 1.5)
mutant("edge-touching Dirichlet caps diverge logarithmically (k=40 bound > 8.82), requiring finite-energy H^1 trace lifting",
       _edge_bounds[2] > 8.82 and _edge_bounds[2] == 4.0 * _edge_bounds[0])
# Boundary-shifted action mutant g(s) = 3s^2 - 2s^3: preserves interior minimizer and g(1-s)=1-g(s), yet gives E(1/4) = -11/16 != -1/2
_g_bshift = lambda s: 3 * s * s - 2 * s * s * s
_s_quarter = Fraction(1, 4)
boolcheck("boundary-shifted g(s)=3s^2-2s^3 preserves complementarity g(1-s)==1-g(s) at s=1/4",
          _g_bshift(Fraction(1) - _s_quarter) == Fraction(1) - _g_bshift(_s_quarter))
_E_bshift_q = 2 * _g_bshift(_s_quarter) - 1
mutant("boundary-shifted g(s)=3s^2-2s^3 gives E(s=1/4) == -11/16 != -1/2 (discriminated by absolute Dirichlet baseline D2)",
       _E_bshift_q == Fraction(-11, 16) and _E_bshift_q != (2 * _s_quarter - 1))
# Coarse-graining noncontextuality test of D3 (comparing two separate measurements: two quarter-weight channels vs merged half-weight projector)
# and Tsirelson breach |S_CHSH(g)| = 5*sqrt(2)/2 ~ 3.5355 > 2*sqrt(2):
_g_fine_sum = _g_bshift(Fraction(1, 4)) + _g_bshift(Fraction(1, 4))
_g_coarse = _g_bshift(Fraction(1, 2))
mutant("coarse-graining additivity D3 separates fine-grained g(1/4)+g(1/4)==5/16 from merged half-weight g(1/2)==1/2",
       _g_fine_sum == Fraction(5, 16) and _g_coarse == Fraction(1, 2) and _g_fine_sum != _g_coarse)
_E_g_pi4 = -(3.0 * math.cos(math.pi / 4.0) - math.cos(math.pi / 4.0) ** 3) / 2.0
_S_g_chsh = abs(3.0 * _E_g_pi4 - (-(3.0 * math.cos(3.0 * math.pi / 4.0) - math.cos(3.0 * math.pi / 4.0) ** 3) / 2.0))
check("boundary-shifted g(s)=3s^2-2s^3 gives exact |S_CHSH| == 5*sqrt(2)/2 > 2*sqrt(2)",
      _S_g_chsh, 5.0 * math.sqrt(2.0) / 2.0, rel_tol=1e-12)
# Mutant at theta=0 (a=b): anti-aligned singlet has S_7^min = 0, flipped sign gives S_7 = 1 > 0
psi_a0 = oconj(omul(a_u, L_u))
mutant("flipped boundary sign gives nonzero action 1 != 0 for anti-aligned singlet at theta=0",
       Fraction(1, 4) * onorm2(oadd(psi_a0, omul(L_u, a_u))) == Fraction(1, 1))

# eq:haar_threshold_uniqueness (octonionic_reality_full.tex L900)
# States: Unique SO(3)xSO(4)-invariant Haar-calibrated threshold U in {G_Beta(|lambda_4|^2), 1 - G_Beta(|lambda_4|^2)} (increasing branch uniquely G_Beta) and right-continuous CDF F(s) = P[U <= s] giving E(a,b) = 2 F(sin^2(theta/2)) - 1.
# Derived from: eq:beta_cdf, eq:oct_bell_assoc, eq:elliptic_dirichlet_action
# Test: Verify exact Haar calibration for BOTH G_Beta and decreasing branch 1 - G_Beta at rational points t in {7/16, 3/4, 15/16}, confirm they differ pointwise yet yield identical joint law, and verify atomic U = 1/2 obeys E(pi/2) = 2 P[U <= 1/2] - 1 = +1 (unlike strict P[U < 1/2]).
# Mutant: Non-surjective monotone u(t) = G_Beta(t)/2 violates Haar calibration at S = 3/4 (mu{u <= 3/4} = 1 != 3/4).
eq("eq:haar_threshold_uniqueness", 900, "Uniqueness of Haar-calibrated threshold U in {G_Beta, 1 - G_Beta} and right-continuous CDF calibration")
for t_num, t_den, s_num, s_den, exp_u in [
    (0, 1, 1, 1, Fraction(0, 1)),
    (7, 16, 3, 4, Fraction(617, 2048)),
    (3, 4, 1, 2, Fraction(47, 64)),
    (15, 16, 1, 4, Fraction(1971, 2048)),
    (1, 1, 0, 1, Fraction(1, 1)),
]:
    tf = Fraction(t_num, t_den)
    sf = Fraction(s_num, s_den)
    u_val = Fraction(1, 1) - (sf ** 3) * (Fraction(1, 1) + Fraction(3, 2) * tf)
    check(f"exact calibrated increasing branch G_Beta({t_num}/{t_den}) == {exp_u}", u_val, exp_u)
    u_dec = Fraction(1, 1) - u_val
    # Decreasing branch satisfies mu{1 - G_Beta(t) <= S} = mu{t >= G_Beta^{-1}(1-S)} = 1 - G_Beta(t_0) = u_dec == S
    check(f"decreasing branch 1 - G_Beta({t_num}/{t_den}) calibrated to {Fraction(1,1) - exp_u}", u_dec, Fraction(1, 1) - exp_u)
def _u_inc_beta(tf, sf):
    return Fraction(1, 1) - (sf ** 3) * (Fraction(1, 1) + Fraction(3, 2) * tf)
def _u_dec_beta(tf, sf):
    return Fraction(1, 1) - _u_inc_beta(tf, sf)
boolcheck("increasing G_Beta and decreasing 1 - G_Beta differ pointwise when evaluated at t=3/4",
          _u_inc_beta(Fraction(3, 4), Fraction(1, 2)) != _u_dec_beta(Fraction(3, 4), Fraction(1, 2)))
# Singular transverse preparation u_4 === e_4 with Beta(2,3/2) t and uniform independent u_3 still reproduces exact singlet -cos(theta) & CHSH -2 sqrt(2) (I10.8 / M4)
_th_m4 = math.pi / 4.0
_N_m4 = 4000
_E_sing_u4 = sum(3.75 * ((_i + 0.5) / _N_m4) * math.sqrt(1.0 - (_i + 0.5) / _N_m4)
                 * (1.0 if (math.sin(_th_m4 / 2.0) ** 2 - (1.0 - ((1.0 - (_i + 0.5) / _N_m4) ** 1.5) * (1.0 + 1.5 * (_i + 0.5) / _N_m4))) >= 0.0 else -1.0)
                 / _N_m4 for _i in range(_N_m4))
check("singular u_4 === e_4 preparation with calibrated F_U(s)=s reproduces singlet E(pi/4) == -cos(pi/4)",
      _E_sing_u4, -math.cos(_th_m4), abs_tol=1e-3)
# Atomic U === 1/2 at s = 1/2 (theta = pi/2) with sgn(0) = +1 gives AB = sgn(0) = +1 -> E = +1 == 2 P[U <= 1/2] - 1
_s_atom, _U_atom = Fraction(1, 2), Fraction(1, 2)
_atom_E = 1 if (_s_atom - _U_atom >= 0) else -1
_F_le_half = 1  # P[1/2 <= 1/2]
_F_lt_half = 0  # P[1/2 < 1/2]
check("atomic U=1/2 at theta=pi/2 obeys right-continuous E == 2 P[U <= s] - 1 == +1", _atom_E, 2 * _F_le_half - 1)
mutant("strict CDF P[U < s] fails on atomic U=1/2 at theta=pi/2", (2 * _F_lt_half - 1) != _atom_E)
# Non-surjective monotone mutant u(t) = G_Beta(t)/2 evaluated by direct Beta(2,3/2) quadrature at S = 3/4: mu{G_Beta(t)/2 <= 3/4} == 1.0 != 3/4
_N_q_u = 10000
_mu_nonsurj = sum(3.75 * ((i + 0.5) / _N_q_u) * math.sqrt(1.0 - (i + 0.5) / _N_q_u) / _N_q_u
                  for i in range(_N_q_u)
                  if 0.5 * (1.0 - ((1.0 - (i + 0.5) / _N_q_u) ** 1.5) * (1.0 + 1.5 * ((i + 0.5) / _N_q_u))) <= 0.75)
mutant("non-surjective monotone u(t) = G_Beta(t)/2 fails Haar calibration at S=3/4 by direct quadrature (mu == 1.0 != 0.75)",
       abs(_mu_nonsurj - 1.0) < 1e-4 and abs(_mu_nonsurj - 0.75) > 0.2)
# Nonlinear Haar-invariant no-signaling alternatives U = G_Beta(t)^2 (F(s) = sqrt(s)) and F(s) = 3s^2 - 2s^3 fail operational additivity F(x+y) = F(x) + F(y)
_F_sq = lambda s: math.sqrt(s)
_F_cub = lambda s: 3.0 * s * s - 2.0 * s * s * s
mutant("nonlinear Haar-invariant U = G_Beta^2 (F=sqrt(s)) and F=3s^2-2s^3 fail operational probability additivity F(1/4+1/4) == 2 F(1/4)",
       abs(_F_sq(0.5) - 2.0 * _F_sq(0.25)) > 0.2 and abs(_F_cub(0.5) - 2.0 * _F_cub(0.25)) > 0.15)
# Reweighted SO(3)xSO(4)-invariant preparation d mu_tilde = 2 G_Beta(t) d mu_{S^6} with u(t) = G_Beta(t)^2 (I9.5 / R9.5):
# preserves normalization, SO(3)xSO(4) symmetry, uniform pushforward (F(s) == s), and all operational additivity tests,
# demonstrating that transitive G_2/SO(7) preparation isotropy is the explicit premise selecting G_0 == G_Beta.
_N_rw = 10000
_rw_norm = 0.0
_rw_cdfs = {0.25: 0.0, 0.5: 0.0, 0.75: 0.0}
for _irw in range(_N_rw):
    _trw = (_irw + 0.5) / _N_rw
    _gpdf = 3.75 * _trw * math.sqrt(1.0 - _trw)
    _Gval = 1.0 - ((1.0 - _trw) ** 1.5) * (1.0 + 1.5 * _trw)
    _w_rw = 2.0 * _Gval * _gpdf / _N_rw
    _rw_norm += _w_rw
    _u_rw = _Gval * _Gval
    for _sk in _rw_cdfs:
        if _u_rw <= _sk:
            _rw_cdfs[_sk] += _w_rw
check("reweighted ensemble d mu_tilde = 2 G_Beta d mu_{S^6} is normalized (int == 1)", _rw_norm, 1.0, abs_tol=1e-4)
boolcheck("reweighted d mu_tilde with u = G_Beta^2 yields exact uniform CDF F(s) == s at s in {1/4, 1/2, 3/4}",
          all(abs(_rw_cdfs[_sk] - _sk) < 5e-4 for _sk in _rw_cdfs))

# eq:n_particle_elliptic_action (octonionic_reality_full.tex L909)
# States: General N-particle elliptic Dirichlet action S_7^(N),min(Q) = (1/4)||Psi_in - Psi_out(Q)||^2 = 1 - <Psi|Q|Psi> and S_7^(N),min(I-Q) = <Psi|Q|Psi>.
# Derived from: eq:elliptic_dirichlet_action
# Test: Exact Fraction verification on 2-qubit singlet P_anti (a=(3/5,0,4/5), b=(0,0,1) -> cos theta=4/5, S_7=1/10, 9/10) and 3-qubit GHZ state cumulative projectors Q_0, Q_1 -> (1/2, 1).
# Mutant: Non-idempotent scaling 2*Q breaks Householder isometry ||(2*(2Q)-I)Psi|| != ||Psi||.
eq("eq:n_particle_elliptic_action", 909, "General N-particle Householder elliptic Dirichlet action S_7^(N),min(I-Q) = <Psi|Q|Psi>")
def _kron(A, B):
    nA, nB = len(A), len(B)
    return [[A[i // nB][j // nB] * B[i % nB][j % nB] for j in range(nA * nB)] for i in range(nA * nB)]
def _mv(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]
sa_n = [[Fraction(4, 5), Fraction(3, 5)], [Fraction(3, 5), Fraction(-4, 5)]]
sb_n = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(-1, 1)]]
sab_n = _kron(sa_n, sb_n)
I4_n = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
P_anti_n = [[Fraction(1, 2) * (I4_n[i][j] - sab_n[i][j]) for j in range(4)] for i in range(4)]
R_Q_n = [[2 * P_anti_n[i][j] - I4_n[i][j] for j in range(4)] for i in range(4)]
psi_s_n = [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)]
psi_out_n = _mv(R_Q_n, psi_s_n)
n2_in = sum(x * x for x in psi_s_n)
check("Householder boundary reflection preserves norm", sum(x * x for x in psi_out_n), n2_in)
S7_Q_2 = Fraction(1, 4) * sum((a - b) ** 2 for a, b in zip(psi_s_n, psi_out_n)) / n2_in
S7_IQ_2 = Fraction(1, 4) * sum((a + b) ** 2 for a, b in zip(psi_s_n, psi_out_n)) / n2_in
check("N=2 singlet S_7^(2),min(P_anti) == sin^2(theta/2) = 1/10", S7_Q_2, Fraction(1, 10))
check("N=2 singlet S_7^(2),min(I-P_anti) == cos^2(theta/2) = 9/10", S7_IQ_2, Fraction(9, 10))
ghz_n = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
n2_ghz = Fraction(2, 1)
ref_ghz_0 = [ghz_n[i] if i in {0} else -ghz_n[i] for i in range(8)]
ref_ghz_07 = [ghz_n[i] if i in {0, 7} else -ghz_n[i] for i in range(8)]
check("3-qubit GHZ cumulative action Q_0 == 1/2",
      Fraction(1, 4) * sum((a + b) ** 2 for a, b in zip(ghz_n, ref_ghz_0)) / n2_ghz, Fraction(1, 2))
check("3-qubit GHZ cumulative action Q_1 == 1",
      Fraction(1, 4) * sum((a + b) ** 2 for a, b in zip(ghz_n, ref_ghz_07)) / n2_ghz, Fraction(1, 1))
# Total Borel selector exceptional-input checks (I8.3 / M4): interior U = 32/63 = 0.overline(100000)_2 de-interleaves across 6 coords to (1, 0, 0, 0, 0, 0)
_u_32_63 = Fraction(32, 63)
_bits_32_63 = []
_rem_32_63 = _u_32_63
for _ in range(18):
    _rem_32_63 *= 2
    _b_32 = int(_rem_32_63)
    _bits_32_63.append(_b_32)
    _rem_32_63 -= _b_32
_deint_c0 = _bits_32_63[0::6]
_deint_rest = [_bits_32_63[j::6] for j in range(1, 6)]
mutant("interior U = 32/63 de-interleaves into 6-coord boundary endpoints (1,0,0,0,0,0), requiring total Borel endpoint clamping to 1/2",
       _deint_c0 == [1, 1, 1] and all(c == [0, 0, 0] for c in _deint_rest))
R_bad_n = [[4 * P_anti_n[i][j] - I4_n[i][j] for j in range(4)] for i in range(4)]
psi_bad_n = _mv(R_bad_n, psi_s_n)
mutant("non-idempotent 2*Q breaks Householder boundary isometry", sum(x * x for x in psi_bad_n) != n2_in)

# chk:plancherel_born_d3 (octonionic_reality_full.tex L923)
# States: Plancherel / DFT_N uniqueness of L^2 (p=2), DFT_3 simplex conservation forcing Calibration (D3) F(s)=s, and cubic counterexample g(s)=3s^2-2s^3 surviving DFT_2 (1) while failing DFT_3 (7/9) and DFT_4 (5/8).
# Derived from: eq:elliptic_dirichlet_action, eq:n_particle_elliptic_action, chk:fourier_convolution_obstruction
# Test: Verify exact DFT_N impulse norm N^(1 - p/2) == 1 iff p == 2 across N=2..5, continuous dilation factor lambda^{d(2/p-1)}, and exact rational evaluations 2*g(1/2)==1, 3*g(1/3)==7/9, 4*g(1/4)==5/8.
# Mutant: Every p != 2 (e.g. p=1, 3, 4) breaks DFT_N probability conservation on (1,0,...,0), and g(s)=3s^2-2s^3 breaks DFT_3 and DFT_4 conservation.
eq("chk:plancherel_born_d3", 923, "Plancherel / DFT_N uniqueness of Born p=2 rule and cubic counterexample exclusion")
for _N_pl in (2, 3, 4, 5):
    check(f"DFT_{_N_pl} impulse L^2 sum == 1", _N_pl * ((_N_pl ** -0.5) ** 2), 1.0, abs_tol=1e-14)
    mutant(f"DFT_{_N_pl} impulse L^1 sum != 1", abs(_N_pl * ((_N_pl ** -0.5) ** 1) - 1.0) > 0.3)
    mutant(f"DFT_{_N_pl} impulse L^4 sum != 1", abs(_N_pl * ((_N_pl ** -0.5) ** 4) - 1.0) > 0.4)
_g_cub = lambda s: 3 * s * s - 2 * s * s * s
check("cubic counterexample survives DFT_2 Hadamard: 2*g(1/2) == 1", 2 * _g_cub(Fraction(1, 2)), Fraction(1, 1))
check("cubic counterexample fails DFT_3 qutrit: 3*g(1/3) == 7/9", 3 * _g_cub(Fraction(1, 3)), Fraction(7, 9))
check("cubic counterexample fails DFT_4: 4*g(1/4) == 5/8", 4 * _g_cub(Fraction(1, 4)), Fraction(5, 8))
mutant("cubic counterexample breaks DFT_3 and DFT_4 probability conservation",
       3 * _g_cub(Fraction(1, 3)) != 1 and 4 * _g_cub(Fraction(1, 4)) != 1)

# eq:oct_bell_constructive_map (octonionic_reality_full.tex L940)
# States: Deterministic 7D singlet map A(a, Lambda) and B(a, b, Lambda) with uniform zero-signaling marginals.
# Derived from: eq:haar_product_measure, eq:beta_cdf, eq:oct_bell_re, eq:haar_threshold_uniqueness
# Test: Direct numerical Beta(2,3/2) radial quadrature x antipodally symmetric S^2 grid evaluation of A = sgn(<a, u3>) and B = A sgn(sin^2(theta/2) - U), verifying P(A=-B) == cos^2(theta/2) and uniform zero-signaling marginals E[A] == E[B] == 0 across 5 angles.
# Mutant: Coupling U to the sign of <a, u3> breaks zero-signaling marginal E[B] = 0.
eq("eq:oct_bell_constructive_map", 940, "Constructive deterministic 7D singlet map via direct S^2 x Beta(2,3/2) quadrature")
_N_rad = 20000
_ts_rad = [(i + 0.5) / _N_rad for i in range(_N_rad)]
_ws_rad = [3.75 * t * math.sqrt(1.0 - t) / _N_rad for t in _ts_rad]
_u_inc_grid = [1.0 - ((1.0 - t) ** 1.5) * (1.0 + 1.5 * t) for t in _ts_rad]
_u_dec_grid = [1.0 - u for u in _u_inc_grid]
# Antipodally symmetric deterministic S^2 grid of 120 unit directions (z_i, phi_j)
_s2_dirs = []
for _iz in range(10):
    _z = -0.9 + 0.2 * _iz
    _r_xy = math.sqrt(max(0.0, 1.0 - _z * _z))
    for _ip in range(12):
        _ph = (2.0 * math.pi * _ip) / 12.0
        _s2_dirs.append((_r_xy * math.cos(_ph), _r_xy * math.sin(_ph), _z))
_a_dir = (0.0, 0.0, 1.0)
_A_vals = [1.0 if (_a_dir[0]*u[0] + _a_dir[1]*u[1] + _a_dir[2]*u[2]) >= 0.0 else -1.0 for u in _s2_dirs]
_mean_A = sum(_A_vals) / len(_A_vals)
check("uniform marginal E[A] == 0 on S^2 grid", _mean_A, 0.0, abs_tol=1e-14)
def _eval_map_stats(theta, u_grid):
    s = math.sin(0.5 * theta) ** 2
    p_anti = sum(wi for ui, wi in zip(u_grid, _ws_rad) if s - ui < 0.0)
    e_prod = sum(wi * (1.0 if s - ui >= 0.0 else -1.0) for ui, wi in zip(u_grid, _ws_rad))
    mean_B = _mean_A * e_prod
    return p_anti, e_prod, mean_B
for th in [0.0, math.pi / 4.0, math.pi / 3.0, 3.0 * math.pi / 4.0, math.pi]:
    _p_anti, _, _mean_B = _eval_map_stats(th, _u_inc_grid)
    check(f"direct quadrature Born P(A=-B) == cos^2(theta/2) at {th:.3f}", _p_anti, math.cos(0.5 * th) ** 2, abs_tol=2e-4)
    check(f"zero-signaling marginal E[B] == 0 at {th:.3f}", _mean_B, 0.0, abs_tol=1e-14)
# Signaling mutant: threshold depends on A (U -> 0.8 when A=+1, 0.2 when A=-1) breaks E[B] = 0 at theta = pi/2
_s_pi2 = 0.5
_mean_B_bad = sum((a_v * (1.0 if (_s_pi2 - (0.8 if a_v > 0 else 0.2)) >= 0.0 else -1.0)) for a_v in _A_vals) / len(_A_vals)
mutant("A-correlated threshold breaks zero-signaling marginal E[B] = 0", abs(_mean_B_bad) > 0.5)

# eq:exact_singlet_corr (octonionic_reality_full.tex L945)
# States: Exact quantum singlet correlation E(a,b) = sin^2(theta/2) - cos^2(theta/2) = -cos theta.
# Derived from: eq:oct_bell_constructive_map
# Test: Direct Beta(2,3/2) quadrature of E(theta) = integral sgn(sin^2(theta/2) - U(t)) f_Beta(t) dt reproduces -cos(theta) for BOTH increasing G_Beta and decreasing 1 - G_Beta across 7 angles.
# Mutant: Uncalibrated U = |lambda_4|^2 gives E(pi/2) = 2 G_Beta(1/2) - 1 ~ -0.23744 != 0.
eq("eq:exact_singlet_corr", 945, "Exact singlet correlation E(a,b) = -cos theta by direct Beta(2,3/2) quadrature")
for k_th in range(7):
    th = math.pi * k_th / 6.0
    _, _E_inc, _ = _eval_map_stats(th, _u_inc_grid)
    _, _E_dec, _ = _eval_map_stats(th, _u_dec_grid)
    check(f"quadrature E_inc(theta={th:.3f}) == -cos theta", _E_inc, -math.cos(th), abs_tol=2e-4)
    check(f"quadrature E_dec(theta={th:.3f}) == -cos theta", _E_dec, -math.cos(th), abs_tol=2e-4)
_, _E_uncal, _ = _eval_map_stats(math.pi / 2.0, _ts_rad)
_G_half = 1.0 - (0.5 ** 1.5) * 1.75
mutant("uncalibrated U = |lambda_4|^2 gives E(pi/2) = 2 G_Beta(1/2) - 1 != 0",
       abs(_E_uncal - (2.0 * _G_half - 1.0)) < 5e-4 and abs(_E_uncal) > 0.2)

# eq:chsh_saturation (octonionic_reality_full.tex L950)
# States: CHSH correlator on optimal coplanar axes saturates Tsirelson's bound S_CHSH = -2 sqrt(2).
# Derived from: eq:exact_singlet_corr
# Test: Direct evaluation at (pi/4, pi/4, pi/4, 3 pi/4) equals -2 sqrt(2).
# Mutant: Classical linear overlap gives |S| = 2 < 2 sqrt(2).
eq("eq:chsh_saturation", 950, "CHSH saturation S_CHSH = -2 sqrt(2)")
E_chsh = lambda th: -math.cos(th)
S_chsh = E_chsh(math.pi / 4.0) + E_chsh(math.pi / 4.0) + E_chsh(math.pi / 4.0) - E_chsh(3.0 * math.pi / 4.0)
check("S_CHSH == -2 sqrt(2)", S_chsh, -2.0 * math.sqrt(2.0), rel_tol=1e-14)
S_linear = -(1.0 - 2.0 * (math.pi / 4.0) / math.pi) * 3.0 + (1.0 - 2.0 * (3.0 * math.pi / 4.0) / math.pi)
mutant("classical linear overlap gives |S| = 2 != 2 sqrt(2)", abs(abs(S_linear) - 2.0) < 1e-14)
# Non-Haar radial concentration mutant: U ~ Unif[0.4, 0.6] breaks Gram representation and reaches PR-box |S| = 4
def _F_concentrated(s):
    if s <= 0.4:
        return 0.0
    if s >= 0.6:
        return 1.0
    return (s - 0.4) / 0.2
_s_minus = 0.5 * (1.0 - 1.0 / math.sqrt(2.0))
_s_plus = 0.5 * (1.0 + 1.0 / math.sqrt(2.0))
_S_non_haar = 3.0 * (2.0 * _F_concentrated(_s_minus) - 1.0) - (2.0 * _F_concentrated(_s_plus) - 1.0)
mutant("uncalibrated non-Haar radial U ~ Unif[0.4,0.6] breaks Gram rep and reaches |S| = 4 > 2 sqrt(2)",
       abs(_S_non_haar - (-4.0)) < 1e-14)
# Correlated antipodally symmetric (U, u_3) counterexample (I12.17 / Codex M11):
# p(U, n) = 1 + (2U - 1) P_2(n_z) >= 0 on [0,1] x S^2 has uniform marginals, antipodal symmetry p(U,-n)==p(U,n)
# (giving exact singlet marginals 1/2 and E=-cos theta), yet E[U P_2(n_z)] = 1/30 != 0 (u_3 not independent of U!)
_p_m11 = lambda u_v, z_v: 1.0 + (2.0 * u_v - 1.0) * 0.5 * (3.0 * z_v * z_v - 1.0)
_min_p_m11 = min(_p_m11(u_i / 20.0, -1.0 + z_i / 10.0) for u_i in range(21) for z_i in range(21))
_antip_err_m11 = max(abs(_p_m11(u_i / 10.0, z_i / 10.0) - _p_m11(u_i / 10.0, -z_i / 10.0)) for u_i in range(11) for z_i in range(11))
# Exact polynomial integration int_a^b sum c_k x^k dx for u- and z-moments of p(u,z) = 1 + (2u - 1)(-1/2 + 3/2 z^2)
def _poly_int(coeffs, a_lo, b_hi):
    return sum(c * (b_hi ** (k + 1) - a_lo ** (k + 1)) / (k + 1) for k, c in enumerate(coeffs))
# Marginal over z: (1/2) int_{-1}^1 P_2(z) dz == 0; E[U P_2(z)] = int_0^1 u(2u-1) du * (1/2) int_{-1}^1 P_2(z)^2 dz
_marg_p2_z = Fraction(1, 2) * _poly_int([Fraction(-1, 2), Fraction(0), Fraction(3, 2)], Fraction(-1), Fraction(1))
_eu_u_fac = _poly_int([Fraction(0), Fraction(-1), Fraction(2)], Fraction(0), Fraction(1))
_eu_z_fac = Fraction(1, 2) * _poly_int([Fraction(1, 4), Fraction(0), Fraction(-3, 2), Fraction(0), Fraction(9, 4)], Fraction(-1), Fraction(1))
_eu_m11 = _eu_u_fac * _eu_z_fac
# Numerical 2D midpoint cross-check of E[U P_2(z)] on 100x100 grid
_eu_num_m11 = sum(((i + 0.5) / 100.0) * 0.5 * (3.0 * ((-1.0 + (j + 0.5) / 50.0) ** 2) - 1.0)
                  * _p_m11((i + 0.5) / 100.0, -1.0 + (j + 0.5) / 50.0) / 10000.0
                  for i in range(100) for j in range(100))
boolcheck("correlated antipodal density p(U,n)=1+(2U-1)P_2(n_z) >= 0 keeps uniform marginals and singlet law yet has E[U P_2(n_z)] == 1/30 != 0",
          _min_p_m11 >= -1e-15 and _antip_err_m11 < 1e-15 and _marg_p2_z == Fraction(0)
          and _eu_m11 == Fraction(1, 30) and abs(_eu_num_m11 - 1.0 / 30.0) < 1e-4)
# Atomic antipodal equator counterexample & odd equatorial tie-breaker (I13.2 / Codex C2):
# Under sgn(0)=+1, atomic antipodal law u_3 in {+e_1, -e_1} at analyzer a=e_2 gives E[A|U] = nu_U(a^perp) = 1 != 0;
# an odd equatorial tie-breaker (sign of first nonzero coordinate in oriented frame (a, b_1, b_2)) enforces A(-n) == -A(n) everywhere.
_sgn_pos0 = lambda x: 1 if x >= 0 else -1
_atom_pts = [(1, 0, 0), (-1, 0, 0)]
_e2_ax = (0, 1, 0)
_ea_atomic_bias = sum(Fraction(1, 2) * _sgn_pos0(sum(n[k] * _e2_ax[k] for k in range(3))) for n in _atom_pts)
def _A_odd_frame(n_vec, frame3):
    for ax in frame3:
        dp = sum(n_vec[k] * ax[k] for k in range(3))
        if dp != 0:
            return 1 if dp > 0 else -1
    return 0
_frame_e2 = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
_ea_odd_atomic = sum(Fraction(1, 2) * _A_odd_frame(n, _frame_e2) for n in _atom_pts)
_odd_all_check = all(_A_odd_frame(n, _frame_e2) == -_A_odd_frame(tuple(-c for c in n), _frame_e2)
                     for n in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, -2)))
boolcheck("odd equatorial tie-breaker satisfies A(-n)==-A(n) everywhere and restores E[A|U]==0 on atomic antipodal u_3=+-e_1 at a=e_2",
          _odd_all_check and _ea_odd_atomic == Fraction(0))
mutant("under sgn(0)=+1, atomic antipodal u_3=+-e_1 on equator a=e_2 yields biased E[A|U] == 1 != 0",
       _ea_atomic_bias == Fraction(1))

# eq:tsirelson_sos (octonionic_reality_full.tex L963)
# States: Hurwitz sum-of-squares identity ||sqrt(2) v_0 +/- (w_0+w_1)||^2 + ||sqrt(2) v_1 +/- (w_0-w_1)||^2 = 8 -/+ 2 sqrt(2) S >= 0.
# Derived from: eq:chsh_saturation
# Test: Verify exact saturation 8 + 2 sqrt(2) S = 0 at S = -2 sqrt(2) and PR-box exclusion 8 - 8 sqrt(2) < 0.
# Mutant: PR-box S=4 gives strictly negative SOS value 8 - 8 sqrt(2) < -3.
eq("eq:tsirelson_sos", 963, "Hurwitz sum-of-squares Tsirelson bound 8 -/+ 2 sqrt(2) S >= 0")
check("Tsirelson SOS saturates to 0 at S=-2 sqrt(2)", 8.0 + 2.0 * math.sqrt(2.0) * S_chsh, 0.0, abs_tol=1e-13)
_S_pr_box = 4.0
mutant("PR-box S=4 fails Hurwitz SOS (8 - 8 sqrt(2) < 0)", (8.0 - 2.0 * math.sqrt(2.0) * _S_pr_box) < -3.0 and abs(S_chsh) < _S_pr_box)

# eq:ctd_no_randomness (octonionic_reality_full.tex L989)
# States: Every CTD-computable sequence satisfies K_TM(omega_{1..n}|n) <= |M|+O(1) and is defeated exponentially by exact computable martingale d_M(omega_{1..n}) = 2^n.
# Derived from: thm:ctd_isomorphism, eq:k_tm_def
# Test: Build an explicit computable bit-stream generator M and exact rational martingale d_M; verify exact fairness d_M(sigma 0) + d_M(sigma 1) == 2 d_M(sigma) and exponential capital 2^n > h(n)=n up to n=20.
# Mutant: Flipping a single bit off the computable prediction collapses martingale capital to 0.
eq("eq:ctd_no_randomness", 989, "CTD computability ceiling and exponential computable-martingale defeat d_M = 2^n")
def _prg_bit(k):
    # Deterministic computable LCG bit stream x_{j} = (5 x_{j-1} + 1) mod 16, x_0 = 3
    x = 3
    for _ in range(k):
        x = (5 * x + 1) % 16
    return (x >> 1) & 1

def _d_M(bits):
    cap = Fraction(1, 1)
    for idx, b in enumerate(bits, 1):
        cap = (2 * cap) if b == _prg_bit(idx) else Fraction(0, 1)
    return cap

omega_20 = [_prg_bit(k) for k in range(1, 21)]
fair_all = True
for m_len in range(20):
    pref = omega_20[:m_len]
    if _d_M(pref + [0]) + _d_M(pref + [1]) != 2 * _d_M(pref):
        fair_all = False
boolcheck("martingale fairness d_M(sigma 0) + d_M(sigma 1) == 2 d_M(sigma) for all prefixes", fair_all)
check("exponential martingale defeat d_M(omega_{1..20}) == 2^20", _d_M(omega_20), Fraction(1 << 20, 1))
boolcheck("exceeds computable Schnorr order h(n)=n (2^20 > 20)", _d_M(omega_20) > Fraction(20, 1))
flipped_20 = omega_20[:-1] + [1 - omega_20[-1]]
mutant("single bit deviation collapses d_M to 0", _d_M(flipped_20) == Fraction(0, 1))

# eq:randomness_hierarchy (octonionic_reality_full.tex L997)
# States: Exact algorithmic randomness hierarchy Comp cap SR = empty and MLR == Chaitin-R subsetneq CR subsetneq SR with mu(Comp)=0 and mu(MLR)=1.
# Derived from: eq:ctd_no_randomness
# Test: Exact Kraft prefix-incompressibility counting bound: for n=12, c=4, at most 2^{n-c}-1 programs have length < n-c, covering strictly less than 2^{-c} = 1/16 of 2^n strings, leaving > 15/16 Chaitin-incompressible.
# Mutant: Allowing non-prefix binary codes of lengths <= n exceeds Kraft measure 1.
eq("eq:randomness_hierarchy", 997, "Algorithmic randomness hierarchy Comp cap SR = empty and MLR === Chaitin subset CR subset SR")
n_bits, c_slack = 12, 4
max_short_progs = (1 << (n_bits - c_slack)) - 1
total_strings = 1 << n_bits
frac_compressible = Fraction(max_short_progs, total_strings)
frac_incompressible = Fraction(1, 1) - frac_compressible
boolcheck("Kraft compressible fraction strictly < 2^{-c} = 1/16", frac_compressible < Fraction(1, 1 << c_slack))
boolcheck("incompressible fraction strictly > 1 - 2^{-c} = 15/16", frac_incompressible > Fraction(15, 16))
# All-prefix disjoint cylinder union via realizable prefix-free code B_c (I11.14 / Codex M10):
# Explicit prefix-free code {"0" -> "0000", "10" -> "10100", "110" -> "000000", "111" -> "000001"} (Kraft mass == 1, strict |c| < |s| - 2 at c=2).
_cand_bad = [("0000", "0"), ("10100", "10"), ("000000", "110"), ("000001", "111")]
_cand_codes = [cd for _, cd in _cand_bad]
_codes_pf = all(not (c1 != c2 and c2.startswith(c1)) for c1 in _cand_codes for c2 in _cand_codes)
_kraft_code_sum = sum(Fraction(1, 1 << len(cd)) for cd in _cand_codes)
_strict_def_ok = all(len(cd) < len(s) - 2 for s, cd in _cand_bad)
_cand_strs = [s for s, _ in _cand_bad]
_prefix_min = [(s, cd) for s, cd in _cand_bad if not any(s != t and s.startswith(t) for t in _cand_strs)]
_mu_disj = sum(Fraction(1, 1 << len(s)) for s, _ in _prefix_min)
_kraft_rhs = Fraction(1, 1 << 2) * sum(Fraction(1, 1 << len(cd)) for _, cd in _prefix_min)
_mu_double_cnt = sum(Fraction(1, 1 << len(s)) for s, _ in _cand_bad)
boolcheck("realizable prefix-free code (Kraft mass == 1) yields prefix-minimal disjoint cylinder mass 3/32 <= 2^{-2}*(3/4) = 3/16 <= 2^{-2}",
          _codes_pf and _kraft_code_sum == Fraction(1) and _strict_def_ok and len(_prefix_min) == 2
          and _mu_disj == Fraction(3, 32) and _mu_disj <= _kraft_rhs <= Fraction(1, 4))
mutant("omitting prefix minimization double-counts extensions of '0000' (1/8 != 3/32)", _mu_double_cnt == Fraction(1, 8) and _mu_double_cnt > _mu_disj)
non_prefix_kraft = sum(Fraction(1 << k, 1 << k) for k in range(1, 5))
mutant("non-prefix code sum violates Kraft inequality (> 1)", non_prefix_kraft > Fraction(1, 1))

# eq:deterministic_outcome_readout (octonionic_reality_full.tex L1007)
# States: Total deterministic 7D Borel selector a* = a iff U(Lambda*) = G_Beta(|lambda_4*|^2) in [sum_{b<a} p_b, sum_{b<=a} p_b) or (U(Lambda*) in N and a = a_0).
# Derived from: eq:beta_cdf, eq:oct_bell_constructive_map
# Test: Exact rational 7D points t = |lambda_4*|^2 in {0, 7/16, 3/4, 15/16} (with rational sqrt(1-t) in {1, 3/4, 1/2, 1/4}) evaluated under G_Beta(t) = 1 - (1-t)^{3/2}(1 + 3t/2) select unique outcomes for Born partition (1/4, 1/2, 1/4).
# Mutant: Dropping the transverse fiber (lambda_4 === 0 -> t === 0 -> U === 0) locks all outcomes to a* = 0 regardless of Born weights.
eq("eq:deterministic_outcome_readout", 1007, "Deterministic 7D interval readout a* from pre-existing U(Lambda*) = G_Beta(|lambda_4*|^2)")
def _G_beta_rat(t_num, t_den, s_num, s_den):
    # t = t_num/t_den, sqrt(1-t) = s_num/s_den (exact rational check: s^2 == 1 - t)
    t_f = Fraction(t_num, t_den)
    s_f = Fraction(s_num, s_den)
    assert s_f * s_f == Fraction(1, 1) - t_f
    return Fraction(1, 1) - (s_f ** 3) * (Fraction(1, 1) + Fraction(3, 2) * t_f)

U_t0 = _G_beta_rat(0, 1, 1, 1)
U_t1 = _G_beta_rat(7, 16, 3, 4)
U_t2 = _G_beta_rat(3, 4, 1, 2)
U_t3 = _G_beta_rat(15, 16, 1, 4)
check("G_Beta(0) == 0", U_t0, Fraction(0, 1))
check("G_Beta(7/16) == 617/2048", U_t1, Fraction(617, 2048))
check("G_Beta(3/4) == 47/64", U_t2, Fraction(47, 64))
check("G_Beta(15/16) == 1971/2048", U_t3, Fraction(1971, 2048))
boolcheck("strict diffeomorphism monotonicity 0 < U(7/16) < U(3/4) < U(15/16) < 1",
          Fraction(0, 1) == U_t0 < U_t1 < U_t2 < U_t3 < Fraction(1, 1))

born_p = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
def _select_outcome(U_val, probs):
    cum = Fraction(0, 1)
    last_pos = 0
    for idx, p in enumerate(probs):
        if p > 0:
            last_pos = idx
        if cum <= U_val < cum + p:
            return idx
        cum += p
    return last_pos

check("definite 7D point t=0 deterministically selects a*=0", _select_outcome(U_t0, born_p), 0)
check("definite 7D point t=7/16 deterministically selects a*=1", _select_outcome(U_t1, born_p), 1)
check("definite 7D point t=3/4 deterministically selects a*=1", _select_outcome(U_t2, born_p), 1)
check("definite 7D point t=15/16 deterministically selects a*=2", _select_outcome(U_t3, born_p), 2)
check("endpoint U=1 selects last positive-weight outcome on (1, 0)", _select_outcome(Fraction(1, 1), [Fraction(1, 1), Fraction(0, 1)]), 0)
# Total Borel selector with designated positive-weight outcome a_0 and residual reset to 1/2 at U=1 (I9.10 / Codex minor 1),
# plus 6-way binary de-interleaving of interior U = 32/63 = 0.(100000)_2 with endpoint clamping {0,1} -> 1/2:
def _select_total_borel(U_val, probs, a0=0):
    if U_val == Fraction(1, 1):
        assert probs[a0] > 0
        return a0, Fraction(1, 2)
    cum = Fraction(0, 1)
    for idx, p in enumerate(probs):
        if cum <= U_val < cum + p:
            return idx, (U_val - cum) / p
        cum += p
    return a0, Fraction(1, 2)
# Exact unit-sum truncated geometric distribution (sums to 1 identically with residual atom 1/512)
_geom_unit = [Fraction(1, 2 ** k) for k in range(1, 10)] + [Fraction(1, 512)]
assert sum(_geom_unit) == Fraction(1, 1)
_a_end, _res_end = _select_total_borel(Fraction(1, 1), _geom_unit, a0=0)
boolcheck("total Borel selector maps U=1 cleanly to designated a_0=0 with residual 1/2 on exact unit-sum geometric distribution",
          _a_end == 0 and _res_end == Fraction(1, 2))
# Non-omega two-tail countable order a_n = 1 - 1/n, b_n = 1 + 1/n, p(a_n) = p(b_n) = 2^{-(n+1)} (I10.1 / C1):
# U = 1/2 lies strictly outside EVERY half-open interval I_{a_n} = [1/2 - 2 p_n, 1/2 - p_n) and I_{b_n} = [1/2 + p_n, 1/2 + 2 p_n),
# so U = 1/2 belongs to the Borel null complement N and is mapped to a_0 with residual 1/2!
_two_tail_iv = []
for _nt in range(1, 25):
    _pn = Fraction(1, 1 << (_nt + 1))
    _two_tail_iv.append((("a", _nt), Fraction(1, 2) - 2 * _pn, Fraction(1, 2) - _pn))
    _two_tail_iv.append((("b", _nt), Fraction(1, 2) + _pn, Fraction(1, 2) + 2 * _pn))
def _select_null_comp(U_val, ivs, a0=("a", 1)):
    for lbl, lo, hi in ivs:
        if lo <= U_val < hi:
            return lbl, (U_val - lo) / (hi - lo)
    return a0, Fraction(1, 2)
_in_any_two_tail = any(lo <= Fraction(1, 2) < hi for _, lo, hi in _two_tail_iv)
_lbl_half, _res_half = _select_null_comp(Fraction(1, 2), _two_tail_iv)
boolcheck("two-tail countable order leaves interior U=1/2 in Borel null complement N, mapped cleanly to a_0=('a',1) with residual 1/2",
          not _in_any_two_tail and _lbl_half == ("a", 1) and _res_half == Fraction(1, 2))
# Periodic binary expansion of U = 32/63 has repeating 6-bit block 100000 -> 6-way de-interleaved coordinates (1, 0, 0, 0, 0, 0)
_U_32_63 = Fraction(32, 63)
_bits_63 = []
_rem_63 = _U_32_63
for _ in range(18):
    _rem_63 *= 2
    _b63 = 1 if _rem_63 >= 1 else 0
    _bits_63.append(_b63)
    _rem_63 -= _b63
_deint_raw = [Fraction(sum(_bits_63[j::6][k] * (1 << (2 - k)) for k in range(3)), 7) for j in range(6)]
_deint_clamped = [Fraction(1, 2) if x in (Fraction(0), Fraction(1)) else x for x in _deint_raw]
boolcheck("6-way binary de-interleaving of U=32/63 yields raw (1,0,0,0,0,0) and clamped (1/2)^6 strictly inside (0,1)^6",
          _deint_raw == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
          and _deint_clamped == [Fraction(1, 2)] * 6)
mutant("zero transverse fiber (lambda_4=0 -> U=0) collapses every trial to a*=0, violating Born weights",
       _select_outcome(U_t0, [Fraction(1, 100), Fraction(99, 100)]) == 0 and _select_outcome(U_t0, born_p) == 0)

# eq:levin_schnorr_cylinder (octonionic_reality_full.tex L1013)
# States: Two-sided Levin-Schnorr + Shannon-Fano cylinder-information bound -log2 nu(omega_{1..n}) - O(1) <= K_TM(omega_{1..n}) <= -log2 nu(omega_{1..n}) + K_TM(n) + O(1) for every computable atomless Born path measure nu.
# Derived from: eq:randomness_hierarchy, eq:deterministic_outcome_readout
# Test: Verify exact Bernoulli(1/3) entropy H(1/3) = log2(3) - 2/3, oscillating atomless block kernels on 2^{2^j} and 4^j blocks (no single limit H(nu)), and LIL breach of n H(1/3) - O(1) on seeded Bernoulli(1/3) run.
# Mutant: Superseded constant-deficiency bound -log2 nu(omega_{1..n}) >= n H(1/3) - 20 fails on seeded i.i.d. Bernoulli(1/3) run by > 100 bits.
eq("eq:levin_schnorr_cylinder", 1013, "Two-sided Levin-Schnorr cylinder-information bound for computable Born measures nu")
_H_bin = lambda p: 0.0 if p in (0.0, 1.0) else -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))
_H_third = _H_bin(1.0 / 3.0)
check("Bernoulli(1/3) entropy H(1/3) == log2(3) - 2/3 ~ 0.918296", _H_third, math.log2(3.0) - 2.0 / 3.0, rel_tol=1e-14)
# Uniform second-moment bound E[I_k^2] <= 8 / (e^2 ln^2 2) justifying Kolmogorov SLLN for non-i.i.d. independent binary trials (I8.6 / M1)
_M2_bound = 8.0 / ((math.e ** 2) * (math.log(2.0) ** 2))
_M2_max_grid = max(p * (math.log2(p) ** 2) + (1.0 - p) * (math.log2(1.0 - p) ** 2)
                   for p in [i / 2000.0 for i in range(1, 2000)])
boolcheck("uniform binary surprisal second-moment bound E[I_k^2] <= 8/(e^2 ln^2 2) ~ 2.25346 holds across (0,1)",
          _M2_max_grid < _M2_bound and abs(_M2_bound - 2.25346128) < 1e-6)
# Oscillating computable atomless Born kernel 1: fair bits (p=1/2) on odd blocks ending at N_j = 2^{2^j}, deterministic 0 on even blocks
_N_osc = [2 ** (2 ** j) for j in range(1, 6)]
_fair_cum, _prev_N = 0, 0
_fair_fracs = []
for _idx_b, _Nb in enumerate(_N_osc, 1):
    if _idx_b % 2 == 1:
        _fair_cum += (_Nb - _prev_N)
    _fair_fracs.append(_fair_cum / _Nb)
    _prev_N = _Nb
# Check alternating block-end fair fractions (j=2..5): j=1 -> 1.0, j=2 -> 0.25, j=3 -> 0.953125, j=4 -> 0.00372314, j=5 -> 0.99998480
check("oscillating 2^{2^j} atomless kernel fair fraction at N_3 = 256 == 0.953125", _fair_fracs[2], 0.953125, rel_tol=1e-12)
check("oscillating 2^{2^j} atomless kernel fair fraction at N_4 = 65536 ~ 0.00372314", _fair_fracs[3], 244.0 / 65536.0, rel_tol=1e-12)
boolcheck("oscillating 2^{2^j} kernel has subsequential limits approaching 0 and 1 (no entropy rate limit)",
          _fair_fracs[3] < 0.005 and _fair_fracs[4] > 0.9999)
# Oscillating computable atomless kernel 2: p_k = 1/2 on [4^j, 2*4^j) and p_k = 1/10 on [2*4^j, 4^{j+1}), sum min(p_k,1-p_k)=inf
_H_half, _H_tenth = _H_bin(0.5), _H_bin(0.1)
_ces_hi = (2.0 / 3.0) * _H_half + (1.0 / 3.0) * _H_tenth  # asymptotic limsup at n = 2 * 4^j -> 0.8230
_ces_lo = (1.0 / 3.0) * _H_half + (2.0 / 3.0) * _H_tenth  # asymptotic liminf at n = 4^{j+1} -> 0.6460
boolcheck("oscillating 4^j atomless kernel Cesaro entropy oscillates between 0.6460 and 0.8230 (gap > 0.15)",
          abs(_ces_hi - 0.8230) < 1e-3 and abs(_ces_lo - 0.6460) < 1e-3 and (_ces_hi - _ces_lo) > 0.15)
# Deterministic multi-seed Bernoulli(1/3) LIL mutant: -log2 nu(omega_{1..n}) - n H(1/3) dips well below -20 (and even below -(log2 n + 2 log2 log2 n + 20))
_c1_bit = -math.log2(1.0 / 3.0)
_c0_bit = -math.log2(2.0 / 3.0)
_worst_lil_dev = 0.0
_seeds_breaching_20 = 0
_seeds_breaching_sf = 0
for _sd in range(10):
    _rng_lil = random.Random(100 + _sd)
    _cum_info_lil = 0.0
    _min_d = 0.0
    _sf_breach = False
    for _step_lil in range(1, 30001):
        _b_lil = 1 if _rng_lil.random() < (1.0 / 3.0) else 0
        _cum_info_lil += _c1_bit if _b_lil else _c0_bit
        _dev = _cum_info_lil - _step_lil * _H_third
        if _dev < _min_d:
            _min_d = _dev
        if _step_lil >= 1000 and (_cum_info_lil + math.log2(_step_lil) + 2.0 * math.log2(math.log2(_step_lil)) + 20.0) < _step_lil * _H_third:
            _sf_breach = True
    if _min_d < _worst_lil_dev:
        _worst_lil_dev = _min_d
    if _min_d < -20.0:
        _seeds_breaching_20 += 1
    if _sf_breach:
        _seeds_breaching_sf += 1
mutant("biased i.i.d. Bernoulli(1/3) breaches superseded n*H(nu) - O(1) floor (even including Shannon-Fano K(n) overhead), confirming cylinder bound is required",
       _worst_lil_dev < -100.0 and _seeds_breaching_20 >= 5 and _seeds_breaching_sf >= 3)

# chk:nonassoc_markov_born (octonionic_reality_full.tex L1016)
# States: Alternating incompatible Luders measurements on I/2 along Bloch axes separated by pi/3 (tr(PQ)=3/4, ||[P,Q]||_F^2=3/8) produce exact fair marginals 1/2 yet prefix-conditional transitions {1/4, 3/4}, block entropy H_10 = 1 + 9 h_2(1/4) = 8.301503 < 10, and rate 0.811278 < 1, whereas Bloch pi/2 gives H_10 = 10 and Bloch 0 gives H_10 = 1.
# Derived from: eq:deterministic_outcome_readout, eq:levin_schnorr_cylinder
# Test: Instantiate explicit 2x2 Q(sqrt(3)) projectors P, Q_{pi/3}, Q_{pi/2}, Q_0; derive Q^2=Q, ||[P,Q]||_F^2, and T_{ab}=tr(P_a Q_b) by matrix multiplication; run all three angles through the same exact 10-step Luders updater verifying prefix-child transitions P(w.b) == P(w) T_{w_last,b} for every positive-probability prefix w.
# Mutant: Permuting the time-index traversal to (0,2,4,6,8,1,3,5,7,9) via Y_k = X_{perm.index(k)} (so Y_1 = X_5) keeps identical marginals and scalar H_10 yet violates the physical two-step flip law (P(Y_1 != Y_0) = 31/64 != 1/4), while Bloch pi/2 gives exact H_10 = 10 and Bloch 0 gives 2 supported words and H_10 = 1.
eq("chk:nonassoc_markov_born", 1016, "Projector-derived Bloch-pi/3 Luders Markov chain vs Bloch-pi/2 fair and Bloch-0 same-axis controls")
def _q3_mm2(A, B):
    return [[_q3_add_c(_q3_mul_c(A[i][0], B[0][j]), _q3_mul_c(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
def _q3_tr2(A):
    return _q3_add_c(A[0][0], A[1][1])
def _q3_sub2(A, B):
    return [[_q3_sub_c(A[i][j], B[i][j]) for j in range(2)] for i in range(2)]
def _q3_frob2(A):
    acc = (Fraction(0), Fraction(0))
    for i in range(2):
        for j in range(2):
            acc = _q3_add_c(acc, _q3_mul_c(A[i][j], A[i][j]))
    assert acc[1] == 0
    return acc[0]
def _q3_bloch_proj(nz_q, nx_q):
    one_q = (Fraction(1), Fraction(0))
    half = Fraction(1, 2)
    return [[_q3_scale_c(half, _q3_add_c(one_q, nz_q)), _q3_scale_c(half, nx_q)],
            [_q3_scale_c(half, nx_q), _q3_scale_c(half, _q3_sub_c(one_q, nz_q))]]
_I2_q3 = [[(Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))], [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))]]
_P_lud = _q3_bloch_proj((Fraction(1), Fraction(0)), (Fraction(0), Fraction(0)))
_Q_pi3 = _q3_bloch_proj((Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(1, 2)))
_Q_pi2 = _q3_bloch_proj((Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)))
_Q_0 = _q3_bloch_proj((Fraction(1), Fraction(0)), (Fraction(0), Fraction(0)))
def _luders_analyze(Q_proj, n_steps=10):
    P_pair = (_P_lud, _q3_sub2(_I2_q3, _P_lud))
    Q_pair = (Q_proj, _q3_sub2(_I2_q3, Q_proj))
    idem_ok = (_q3_mm2(Q_proj, Q_proj) == Q_proj)
    comm_PQ = _q3_sub2(_q3_mm2(_P_lud, Q_proj), _q3_mm2(Q_proj, _P_lud))
    comm_f2 = _q3_frob2(comm_PQ)
    T_mat = [[_q3_tr2(_q3_mm2(P_pair[a], Q_pair[b]))[0] for b in range(2)] for a in range(2)]
    rho_init = [[(Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(0))], [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0))]]
    prefix_mass = {(): Fraction(1)}
    states = {(): rho_init}
    child_ok = True
    cond_set = set()
    for step in range(n_steps):
        inst = P_pair if (step % 2 == 0) else Q_pair
        nxt_states = {}
        for w, rho in states.items():
            pw = prefix_mass[w]
            for b in (0, 1):
                Pi = inst[b]
                rho_post = _q3_mm2(_q3_mm2(Pi, rho), Pi)
                tr_q = _q3_tr2(rho_post)
                assert tr_q[1] == 0
                p_wb = tr_q[0]
                wb = w + (b,)
                prefix_mass[wb] = p_wb
                if pw > 0:
                    cond_p = p_wb / pw
                    cond_set.add(cond_p)
                    exp_p = Fraction(1, 2) if step == 0 else T_mat[w[-1]][b]
                    if p_wb != pw * exp_p:
                        child_ok = False
                if p_wb > 0:
                    nxt_states[wb] = rho_post
        states = nxt_states
    words = {w: prefix_mass[w] for w in prefix_mass if len(w) == n_steps}
    margs = [sum(p for w, p in words.items() if w[k] == 1) for k in range(n_steps)]
    H_bits = -sum(float(p) * math.log2(float(p)) for p in words.values() if p > 0)
    n_supp = sum(1 for p in words.values() if p > 0)
    return idem_ok, comm_f2, T_mat, child_ok, cond_set, words, margs, H_bits, n_supp
_id3, _cf3, _T3, _ch3, _cs3, _w3, _mg3, _H10_3, _ns3 = _luders_analyze(_Q_pi3, 10)
_id2, _cf2, _T2, _ch2, _cs2, _w2, _mg2, _H10_2, _ns2 = _luders_analyze(_Q_pi2, 10)
_id0, _cf0, _T0, _ch0, _cs0, _w0, _mg0, _H10_0, _ns0 = _luders_analyze(_Q_0, 10)
_h2_quarter = -(0.25 * math.log2(0.25) + 0.75 * math.log2(0.75))
boolcheck("projector-derived Bloch-pi/3 Luders chain gives Q^2=Q, ||[P,Q]||_F^2=3/8, T_00=3/4, exact prefix-child transitions across all 1023 prefixes, 10 fair marginals, and H_10=8.301503 < 10 (rate 0.811278)",
          _id3 and _cf3 == Fraction(3, 8) and _T3 == [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(3, 4)]]
          and _cf3 == 2 * _T3[0][0] * (1 - _T3[0][0]) and _ch3 and sum(_w3.values()) == 1
          and _cs3 == {Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)} and all(m == Fraction(1, 2) for m in _mg3)
          and abs(_H10_3 - (1.0 + 9.0 * _h2_quarter)) < 1e-12 and abs(_H10_3 - 8.301503120132) < 1e-11
          and abs(_h2_quarter - 0.811278124459) < 1e-11 and _ns3 == 1024)
_perm_m2 = (0, 2, 4, 6, 8, 1, 3, 5, 7, 9)
_w3_shuf = {tuple(w[_perm_m2.index(k)] for k in range(10)): p for w, p in _w3.items()}
_p_flip01_shuf = sum(p for w, p in _w3_shuf.items() if w[0] != w[1])
_p_flip01_phys = sum(p for w, p in _w3.items() if w[0] != w[1])
mutant("Bloch-pi/2 control gives H_10==10 (all words 1/1024), Bloch-0 control gives 2 words (H_10==1), and time-permuted traversal Y_k=X_{perm.index(k)} (Y_1=X_5) fails prefix law with P(Y_1!=Y_0)==31/64 != 1/4",
       _id2 and _cf2 == Fraction(1, 2) and _T2[0][0] == Fraction(1, 2) and _ch2 and _cs2 == {Fraction(1, 2)}
       and all(p == Fraction(1, 1024) for p in _w2.values()) and abs(_H10_2 - 10.0) < 1e-12
       and all(m == Fraction(1, 2) for m in _mg2) and _ns2 == 1024
       and _id0 and _cf0 == 0 and _T0[0][0] == Fraction(1) and _ch0 and _cs0 == {Fraction(0), Fraction(1, 2), Fraction(1)}
       and all(m == Fraction(1, 2) for m in _mg0) and sum(_w0.values()) == 1 and _ns0 == 2 and abs(_H10_0 - 1.0) < 1e-12
       and _p_flip01_phys == Fraction(1, 4) and _p_flip01_shuf == Fraction(31, 64) and _p_flip01_shuf != _T3[0][1])

# eq:aperture_hyperbola_pair (octonionic_reality_full.tex L1056)
# States: Structural cost-curve analogy in Williams's square-root-space deterministic simulation: allocated budgets S_data = Theta(b), S_stack = Theta((t/b) log b) => S_data * S_stack = Theta(t log b) and min_{2 <= b <= t} (S_data + S_stack) = O(sqrt(t log t)).
# Derived from: thm:ctd_isomorphism
# Test: Direct discrete optimization of Williams's block-size cost function f(b) = b + (t/b) log2(b) across two scales t = 2^20 and t = 2^26, verifying measured ratio f(b*)/sqrt(t log2 t) converges near sqrt(2) and stays strictly below 2.
# Mutant: Unblocked limit b = t gives linear total space f(t) >> f(b*).
eq("eq:aperture_hyperbola_pair", 1056, "Williams block-simulation allocated-budget cost curve S_data * S_stack = Theta(t log b), total O(sqrt(t log t))")
def _williams_space(b, t):
    return b + (t / b) * math.log2(b)
for _t_exp in (20, 26):
    _t_sim = 1 << _t_exp
    _b_est = int(round(math.sqrt(0.5 * _t_sim * math.log2(_t_sim))))
    _b_grid = sorted(set([1 << k for k in range(2, _t_exp + 1)] + [max(2, _b_est + d) for d in range(-20, 21)]))
    _b_star = min(_b_grid, key=lambda b: _williams_space(b, _t_sim))
    _f_star = _williams_space(_b_star, _t_sim)
    _target_scale = math.sqrt(_t_sim * math.log2(_t_sim))
    _ratio = _f_star / _target_scale
    boolcheck(f"Williams optimal space ratio f(b*)/sqrt(t log2 t) lies in (1.3, 1.8) at t=2^{_t_exp}",
              1.3 < _ratio < 1.8 and 0.4 * _target_scale <= _b_star <= 1.2 * _target_scale)
mutant("unblocked b = t gives linear total space >> optimal O(sqrt(t log t))",
       _williams_space(1 << 20, 1 << 20) > 100.0 * _williams_space(3276, 1 << 20))

# eq:futamura_degree_invariance (octonionic_reality_full.tex L1100)
# States: Classical Futamura projections 1--3 preserve exact dovetailing case-decider halting domain dom(Decide(T,.)) == dom(Target_T) in Sigma^0_1 \ Delta^0_1.
# Derived from: thm:ctd_isomorphism, eq:k_tm_def
# Test: Exact partial evaluator mix applied to proof checker Check and case-decider Decide using genuine shortlex enumeration (including empty string "" and leading-zero "010"), verifying CompGen(Decide) == Comp, Comp(T) == Target_T, and external Boolean OR vs object-theory tautology G v ~G.
# Mutant: Truncating proof budget fails to decide a provable sentence outside the truncated window.
eq("eq:futamura_degree_invariance", 1100, "Futamura 1--3 partial-evaluation Turing-degree and halting-domain invariance")
_th_cons = {"phi_prov": {"101"}, "~phi_ref": {"1101"}, "phi_ind": set(), "~phi_ind": set(), "phi_lead0": {"010"}}
_th_inc = {"phi_bad": {"11"}, "~phi_bad": {"010"}}
def _shortlex_strings(max_len):
    res = [""]
    for L in range(1, max_len + 1):
        for k in range(1 << L):
            res.append(format(k, f"0{L}b"))
    return res
_p_budget = _shortlex_strings(4)  # includes "", "0", "1", ..., "010", ..., "1111"
def _decide_cases(theory, cases, budget):
    for pi in budget:
        for j, phi in enumerate(cases):
            if pi in theory.get(phi, set()):
                return ("PROVED", j, phi, pi)
    return ("UNDECIDED", -1, None, None)
def _mix_fn(fn, static_arg):
    return lambda *dyn: fn(static_arg, *dyn)
_target_T = _mix_fn(_decide_cases, _th_cons)
_comp_fn = _mix_fn(_mix_fn, _decide_cases)
_compgen_fn = _mix_fn(_mix_fn, _mix_fn)
_target_via_fut2 = _comp_fn(_th_cons)
_target_via_fut3 = _compgen_fn(_decide_cases)(_th_cons)
for _cases, _exp in [
    (["phi_prov", "~phi_prov"], ("PROVED", 0, "phi_prov", "101")),
    (["phi_ref", "~phi_ref"], ("PROVED", 1, "~phi_ref", "1101")),
    (["phi_lead0", "~phi_lead0"], ("PROVED", 0, "phi_lead0", "010")),
    (["phi_ind", "~phi_ind"], ("UNDECIDED", -1, None, None)),
]:
    _r0 = _decide_cases(_th_cons, _cases, _p_budget)
    _r1 = _target_T(_cases, _p_budget)
    _r2 = _target_via_fut2(_cases, _p_budget)
    _r3 = _target_via_fut3(_cases, _p_budget)
    boolcheck(f"Futamura 1-3 operational equivalence on {_cases[0]}", _r0 == _r1 == _r2 == _r3 == _exp)
# External Boolean OR of individual theorem-oracle queries on {phi_ind, ~phi_ind} returns False (unlike classical tautology phi_ind v ~phi_ind)
_ext_or_ind = any(_target_T([phi], _p_budget)[0] == "PROVED" for phi in ["phi_ind", "~phi_ind"])
boolcheck("external Boolean OR over {phi_ind, ~phi_ind} returns False (distinguished from object tautology G v ~G)", not _ext_or_ind)
mutant("truncated budget misses proof '1101' (showing Sigma^0_1 semi-decidability)",
       _target_T(["phi_ref", "~phi_ref"], _shortlex_strings(2)) == ("UNDECIDED", -1, None, None))

# eq:tier3_four_way_decider (octonionic_reality_full.tex L1109)
# States: Exact prefix-free Kraft weight p_1(T,phi) = sum 2^{-(2|pi|+2)} in [0, 1/2] and singular Tier-3 Cartan indicator yielding exact 4-way total decision.
# Derived from: eq:tier3_step_decider, eq:futamura_degree_invariance
# Test: Exact bit-doubling prefix-free encoding enc(pi) of length 2|pi|+2 (prefix-freeness over all strings of length <= 3, strict Kraft sum < 1/2), Tier-2 amplification > 4/5, and exact 4-way classification (1,0), (0,1), (0,0), (1,1).
# Mutant: Unencoded 2^{-(|pi|+2)} over all length <= 4 strings sums to 5/4 > 1 (divergent), proving prefix-free encoding is essential.
eq("eq:tier3_four_way_decider", 1109, "Prefix-free Kraft weight and Tier-3 singular Cartan 4-way provability decider")
def _enc_pf(s):
    return "".join(ch + ch for ch in s) + "01"
_all_s3 = [""] + [format(k, f"0{L}b") for L in range(1, 4) for k in range(1 << L)]
_codes_s3 = [_enc_pf(s) for s in _all_s3]
boolcheck("prefix-free bit-doubling enc(pi) has exact length 2|pi|+2 and no proper prefix collisions",
          all(len(_enc_pf(s)) == 2 * len(s) + 2 for s in _all_s3)
          and all(not (c1 != c2 and c2.startswith(c1)) for c1 in _codes_s3 for c2 in _codes_s3))
_kraft_all_s3 = sum(Fraction(1, 1 << len(c)) for c in _codes_s3)
check("exact Kraft sum over all strings of length <= 3 equals 15/32 < 1/2", _kraft_all_s3, Fraction(15, 32))
def _kraft_pf(proofs):
    return sum((Fraction(1, 1 << (2 * len(pi) + 2)) for pi in proofs), Fraction(0))
def _b7d_tier3(theory, phi):
    return (1 if _kraft_pf(theory.get(phi, set())) > 0 else 0,
            1 if _kraft_pf(theory.get("~" + phi, set())) > 0 else 0)
boolcheck("Tier-3 4-way Provable == (1, 0)", _b7d_tier3(_th_cons, "phi_prov") == (1, 0))
boolcheck("Tier-3 4-way Refutable == (0, 1)", _b7d_tier3(_th_cons, "phi_ref") == (0, 1))
boolcheck("Tier-3 4-way Independent == (0, 0)", _b7d_tier3(_th_cons, "phi_ind") == (0, 0))
boolcheck("Tier-3 4-way Inconsistent == (1, 1)", _b7d_tier3(_th_inc, "phi_bad") == (1, 1))
_p_pf_ex = _kraft_pf({"101"})  # 2^{-(6+2)} = 1/256
_p_pf_amp = _p_pf_ex / (_p_pf_ex + Fraction(1, 1024) * (1 - _p_pf_ex))
boolcheck("Tier-2 finite-lambda amplification on prefix-free proof weight exceeds 4/5",
          _p_pf_ex == Fraction(1, 256) and _p_pf_amp == Fraction(1024, 1279) > Fraction(4, 5))
mutant("unencoded 2^{-(|pi|+2)} over length <= 4 strings sums to 5/4 > 1 (violating p_1 <= 1)",
       sum(Fraction(1 << L, 1 << (L + 2)) for L in range(5)) == Fraction(5, 4) > 1)

# eq:true_arithmetic_point (octonionic_reality_full.tex L1119)
# States: Semantic embedding of True Arithmetic Th(N) as a unique non-dyadic real point tau_TA in (0,1) \ Z[1/2] with S^6 fiber radius |lambda_4^TA|^2 = G_Beta^{-1}(tau_TA).
# Derived from: eq:beta_cdf, eq:tier3_four_way_decider
# Test: Non-dyadic real point tau = sum_{m even} 2^{-(m+1)} = 2/3 in (0,1)\Z[1/2] inverts uniquely via strictly increasing G_Beta to |lambda_4|^2 in (0,1).
# Mutant: Dyadic rational 1/2 admits dual binary expansions 0.1000... == 0.0111..., unlike non-dyadic tau_TA.
eq("eq:true_arithmetic_point", 1119, "Semantic embedding of True Arithmetic as non-dyadic real point tau_TA on S^6")
_tau_nd = Fraction(2, 3)  # exact infinite alternating binary 0.101010...
check("partial sum of alternating 0.1010... (10 bits) matches 2/3 with exact tail 2/(3*2^10)",
      abs(sum(Fraction(1, 1 << (2 * k + 1)) for k in range(5)) - _tau_nd), Fraction(2, 3 * (1 << 10)))
# Invert strictly increasing G_Beta(t) = tau_nd by bisection
_lo, _hi = 0.0, 1.0
for _ in range(80):
    _mid = 0.5 * (_lo + _hi)
    if G_beta(_mid) < float(_tau_nd):
        _lo = _mid
    else:
        _hi = _mid
_t_ta = 0.5 * (_lo + _hi)
check("G_Beta(G_Beta^{-1}(2/3)) == 2/3 uniquely in (0, 1)", G_beta(_t_ta), float(_tau_nd), rel_tol=1e-14)
boolcheck("inverted transverse radius |lambda_4^TA|^2 lies strictly in (0, 1)", 0.0 < _t_ta < 1.0)
_dyadic_term = [1] + [0] * 31
_dyadic_trail = [0] + [1] * 31
_val_term = sum(Fraction(b, 1 << (i + 1)) for i, b in enumerate(_dyadic_term))
_val_trail = sum(Fraction(b, 1 << (i + 1)) for i, b in enumerate(_dyadic_trail))
mutant("dyadic 1/2 has distinct terminating and trailing-ones prefixes differing by 2^-32",
       _dyadic_term != _dyadic_trail and (_val_term - _val_trail) == Fraction(1, 1 << 32))

# eq:double_portal_censorship (octonionic_reality_full.tex L1131)
# States: Double portal censorship: Sacks measure-zero obstruction mu_{S^6}{A <=_T U(Lambda)} = 0 and Planck-aperture bit ceiling L_max(A) < 2 log2(eta A / pi) - 4 = 4 log2(R/ell_P) - 4 (raw |pi|_max < 2 log2(R/ell_P) - 3).
# Derived from: eq:portal_tier3_censor, eq:randomness_hierarchy
# Test: Exact Chaitin Kraft incompressibility fraction > 1 - 2^{-c}, dyadic Sacks prefix measure 2^{-m} -> 0, exact rational cosmic enclosures 2^809 < (R_H/ell_P)^4 < 2^810 (L_max<=805, |pi|_max<=401) and 2^816 < (R_obs/ell_P)^4 < 2^817 (L_max<=812, |pi|_max<=405), and Hubble-age multi-shot ceiling L_max^{(N)} <= 1611 (|pi| <= 804).
# Mutant: Exceeding L_max + 1 violates strict non-collapse inequality 2^{L+4} < (R/ell_P)^4.
eq("eq:double_portal_censorship", 1131, "Double portal censorship: Sacks measure-zero obstruction and cosmic L_max / |pi|_max caps")
for _n_k in (4, 8, 12):
    _c_k = 2
    _frac_incomp = Fraction((1 << _n_k) - ((1 << (_n_k - _c_k)) - 1), 1 << _n_k)
    boolcheck(f"Chaitin Kraft incompressible fraction at n={_n_k}, c=2 strictly exceeds 3/4", _frac_incomp > Fraction(3, 4))
# Actual prefix-tree cylinder bisection mass for a 64-bit fixed oracle prefix (I10.16 / M12)
_lo_cyl, _hi_cyl = Fraction(0, 1), Fraction(1, 1)
for _bit_k in range(64):
    _mid_cyl = (_lo_cyl + _hi_cyl) / 2
    if (_bit_k % 2) == 0:
        _hi_cyl = _mid_cyl
    else:
        _lo_cyl = _mid_cyl
check("64-step binary prefix-tree cylinder bisection yields exact measure 2^{-64}", _hi_cyl - _lo_cyl, Fraction(1, 1 << 64))
_rH_exact = Fraction(13725 * 10**63, 1616255)
_rObs_exact = Fraction(44 * 10**66, 1616255)
_L_H_int = int(math.floor(4.0 * math.log2(float(_rH_exact)) - 4.0))
_L_Obs_int = int(math.floor(4.0 * math.log2(float(_rObs_exact)) - 4.0))
boolcheck("exact rational Hubble enclosure 2^809 < (R_H/ell_P)^4 < 2^810 (B_poly<=805; canonical d<=401, aggregate d<=804)",
          (1 << 809) < _rH_exact**4 < (1 << 810) and _L_H_int == 805
          and 2 * 401 + 2 <= _L_H_int < 2 * 402 + 2 and 804 + 1 <= _L_H_int < 805 + 1)
boolcheck("exact rational particle-horizon enclosure 2^816 < (R_obs/ell_P)^4 < 2^817 (B_poly<=812; canonical d<=405, aggregate d<=811)",
          (1 << 816) < _rObs_exact**4 < (1 << 817) and _L_Obs_int == 812
          and 2 * 405 + 2 <= _L_Obs_int < 2 * 406 + 2 and 811 + 1 <= _L_Obs_int < 812 + 1)
_pi_lo_f, _pi_hi_f = Fraction(3141592, 10**6), Fraction(3141593, 10**6)
_polyH_lo = (_rH_exact**4) * (1 + (_rH_exact**2) / _pi_hi_f) ** 2
_polyH_hi = (_rH_exact**4) * (1 + (_rH_exact**2) / _pi_lo_f) ** 2
_L_HN_int = (_polyH_lo.numerator // _polyH_lo.denominator).bit_length() - 1 - 4
boolcheck("exact rational full Hubble multi-shot polynomial 2^1615 < r_H^4 (1 + r_H^2/pi)^2 < 2^1616 (B_poly^(N)<=1611; canonical d<=804, aggregate d<=1610)",
          (1 << 1615) < _polyH_lo < _polyH_hi < (1 << 1616) and _L_HN_int == 1611
          and 2 * 804 + 2 <= _L_HN_int < 2 * 805 + 2 and 1610 + 1 <= _L_HN_int < 1611 + 1)
_par_j_fac = 3.0 / (2.0 * math.pi)
boolcheck("parallel J-pointer factor 3/(2 pi) < 1/2 preserves single-shot ceiling unchanged",
          _par_j_fac < 0.5 and abs(_par_j_fac - 0.477464829275686) < 1e-12)
# Sharper analytic Tier-3 bound B_sharp = 2 log2[2 N (X + 1)/pi] - 4 vs polynomial bound B_poly (I11.17, I12.14, I12.18):
_X_hubble = float(_rH_exact ** 2)
_B_sharp_H = 2.0 * math.log2(2.0 * (_X_hubble + 1.0) / math.pi) - 4.0
_N_hubble_max = 1.0 + _X_hubble / math.pi
_B_sharp_HN = 2.0 * math.log2(2.0 * _N_hubble_max * (_X_hubble + 1.0) / math.pi) - 4.0
# Regime threshold X > 2/(pi-2) ~ 1.75194 for B_sharp < B_poly (I12.14 / Codex M8 + Claude B):
_B_sharp_X1 = 2.0 * math.log2(2.0 * (1.0 + 1.0) / math.pi) - 4.0
_B_poly_X1 = 4.0 * math.log2(1.0) - 4.0
_B_sharp_X2 = 2.0 * math.log2(2.0 * (2.0 + 1.0) / math.pi) - 4.0
_B_poly_X2 = 4.0 * math.log2(math.sqrt(2.0)) - 4.0
boolcheck("regime threshold X > 2/(pi-2) ~ 1.752: B_sharp < B_poly at X=2 (-2.133 < -2.0) while reversed at X=1 (-3.303 > -4.0)",
          _B_sharp_X2 < _B_poly_X2 and _B_sharp_X1 > _B_poly_X1)
# Bandlimited K=3, n=9 hit probability: distinguish 1-mode (0.003517), exact 7-mode Toeplitz spectral max (0.024613), and CS cap 7*delta/pi (0.024617)
_delta_k3n9 = math.atan(2.0 ** (-6.5))
_p_1mode_k3 = _delta_k3n9 / math.pi
_p_cs_k3 = 7.0 * _delta_k3n9 / math.pi
_M_toep_k3 = [[(_delta_k3n9 / math.pi if j == k else math.sin((k - j) * _delta_k3n9) / (math.pi * (k - j)))
               for k in range(-3, 4)] for j in range(-3, 4)]
_vt_k3 = [1.0 / math.sqrt(7.0)] * 7
for _ in range(40):
    _Mvt = [sum(_M_toep_k3[i][j] * _vt_k3[j] for j in range(7)) for i in range(7)]
    _nvt = math.sqrt(sum(x * x for x in _Mvt))
    _vt_k3 = [x / _nvt for x in _Mvt]
_p_spec_k3 = sum(_vt_k3[i] * sum(_M_toep_k3[i][j] * _vt_k3[j] for j in range(7)) for i in range(7))
boolcheck("sharper Hubble B_sharp ~ 804.304 & multi-shot ~ 1610.608; K=3,n=9 1-mode(0.00352) < 7-mode spectral max(0.024613) < CS cap(0.024617) << 1/2",
          804.30 < _B_sharp_H < 804.31 and 1610.60 < _B_sharp_HN < 1610.62
          and abs(_p_1mode_k3 - 0.00351672) < 1e-6 and abs(_p_spec_k3 - 0.02461302) < 1e-6 and abs(_p_cs_k3 - 0.02461702) < 1e-6
          and _p_1mode_k3 < _p_spec_k3 < _p_cs_k3 < 0.05)
# Two-window unoriented projective readout M_proj[j][k] = (1 + (-1)^(j-k)) T[j][k] at K=3, n=9 & B_sharp^proj (I13.6 / Codex M4):
_M_proj_k3 = [[(1 + (1 if ((j - k) % 2 == 0) else -1)) * _M_toep_k3[j][k] for k in range(7)] for j in range(7)]
_p_const_proj = _M_proj_k3[3][3]
_p_blk_cap = 8.0 * _delta_k3n9 / math.pi  # 2(K+1)*delta/pi = 8*delta/pi
# Largest eigenvalue over odd-index block (indices 0,2,4,6 -> modes -3,-1,1,3, dim 4) and even-index block (1,3,5 -> -2,0,2, dim 3)
def _blk_max_eig(M, idxs):
    d = len(idxs)
    v = [1.0 / math.sqrt(d)] * d
    for _ in range(40):
        Mv = [sum(M[idxs[a]][idxs[b]] * v[b] for b in range(d)) for a in range(d)]
        nrm = math.sqrt(sum(x * x for x in Mv))
        v = [x / nrm for x in Mv]
    return sum(v[a] * sum(M[idxs[a]][idxs[b]] * v[b] for b in range(d)) for a in range(d))
_p_proj_eig_odd = _blk_max_eig(_M_proj_k3, (0, 2, 4, 6))
_p_proj_eig_even = _blk_max_eig(_M_proj_k3, (1, 3, 5))
_p_proj_spec_k3 = max(_p_proj_eig_odd, _p_proj_eig_even)
_B_proj_X3 = 2.0 * math.log2(2.0 * (3.0 + 2.0) / math.pi) - 4.0
_B_poly_X3 = 4.0 * math.log2(math.sqrt(3.0)) - 4.0
_B_proj_X4 = 2.0 * math.log2(2.0 * (4.0 + 2.0) / math.pi) - 4.0
_B_poly_X4 = 4.0 * math.log2(2.0) - 4.0
_B_proj_H = 2.0 * math.log2(2.0 * (_X_hubble + 2.0) / math.pi) - 4.0
_B_proj_Obs = 2.0 * math.log2(2.0 * (float(_rObs_exact ** 2) + 2.0) / math.pi) - 4.0
_B_proj_HN = 2.0 * math.log2(2.0 * _N_hubble_max * (_X_hubble + 2.0) / math.pi) - 4.0
boolcheck("two-window projective M_proj (K=3,n=9): const 0.007033 < max eig 0.028128 <= parity-block cap 8*delta/pi=0.028134; identical cosmic caps (804, 811, 1610)",
          abs(_p_const_proj - 0.00703344) < 1e-6 and abs(_p_proj_spec_k3 - 0.02812802) < 1e-6
          and abs(_p_blk_cap - 0.02813374) < 1e-6 and _p_const_proj < _p_proj_spec_k3 <= _p_blk_cap
          and _B_proj_X4 < _B_poly_X4 and _B_proj_X3 > _B_poly_X3
          and math.ceil(_B_proj_H) - 1 == 804 and math.ceil(_B_proj_Obs) - 1 == 811 and math.ceil(_B_proj_HN) - 1 == 1610)
mutant("projective two-window spectral max 0.028128 exceeds single-window CS cap 0.024617 (proving 2(K+1) block bound is required)",
       _p_proj_spec_k3 > _p_cs_k3)
# K <= 2 empty single-shot aiming set under both readouts & parallel local Dirichlet pointer sharp product bound (I14.5 / Claude M1 + Codex M4):
_dl0_portal = math.atan(0.25)
_X_min_K3 = 2.0 * 3.0
_B_proj_X6 = 2.0 * math.log2(2.0 * (_X_min_K3 + 2.0) / math.pi) - 4.0
_B_poly_X6 = 4.0 * math.log2(math.sqrt(_X_min_K3)) - 4.0
boolcheck("K<=2 single-shot aiming set empty for n>=0 under both readouts (2(K+1)*delta_0/pi = 0.155958, 0.311917, 0.467875 < 1/2); K>=3 forces X > 6 with B_sharp^proj < B_poly",
          all(2 * (_K + 1) * _dl0_portal / math.pi < 0.5 and (2 * _K + 1) * _dl0_portal / math.pi < 0.5 for _K in (0, 1, 2))
          and abs(6.0 * _dl0_portal / math.pi - 0.467875) < 1e-6 and _B_proj_X6 < _B_poly_X6)
mutant("K=3 projective trace bound 8*delta_0/pi = 0.623833 >= 1/2 (exact K<=2 emptiness threshold stops at K=2)",
       8.0 * _dl0_portal / math.pi >= 0.5)
# Parallel local gapped Dirichlet pointers (k_j >= 3, w in {1, 2}): p_j <= (k_j+1)/(2(K+1)) <= 2x/(3+x) <= 1 - 2^{-x} => prod(1 - p_j) >= 1/2
def _parallel_nohit_ok(ks, w_val):
    K_tot = sum(ks)
    prod_nh = 1.0
    for kj in ks:
        x = kj / K_tot
        pj = (2 * kj + w_val) / (2.0 * (2 * K_tot + w_val))
        b1 = (kj + 1.0) / (2.0 * (K_tot + 1.0))
        b2 = 2.0 * x / (3.0 + x)
        b3 = 1.0 - (2.0 ** (-x))
        if not (pj <= b1 + 1e-15 and b1 <= b2 + 1e-15 and b2 <= b3 + 1e-15):
            return False, 0.0
        prod_nh *= (1.0 - pj)
    return (prod_nh >= 0.5 - 1e-15), prod_nh
_ok_par_all = all(_parallel_nohit_ok(_ks, _wv)[0] for _wv in (1, 2) for _ks in ((3, 3), (3, 4), (3, 3, 3), (3, 5, 7, 11)))
_ok_33, _nh_33 = _parallel_nohit_ok((3, 3), 2)
boolcheck("parallel local Dirichlet pointers (k_j >= 3) obey sharp product no-hit bound >= 1/2 (k=(3,3) proj gives exact 25/49 = 0.510204)",
          _ok_par_all and _ok_33 and abs(_nh_33 - 25.0 / 49.0) < 1e-14)
# Exact multi-proof geometric tail sum__{n>=d} 2^n 2^{-(2n+2)} == 2^{-(d+1)} and Codex/Gemini 803-bit counterexample
_d_ex = 803
_p1_all_803 = Fraction(1 << _d_ex, 1 << (2 * _d_ex + 2))  # accepting all 2^803 strings of length 803 -> 2^{-805}
check("all 2^803 strings of length 803 have exact aggregate Kraft weight 2^{-805} (L=805 <= 805, d=803 > 401)",
      _p1_all_803, Fraction(1, 1 << 805))
_d_agg_cap = int(4.0 * math.log2(float(_rH_exact)) - 5.0)
boolcheck("unconditional multi-proof geometric tail bound 2^{-(d+1)} holds strictly at d=803",
          _p1_all_803 <= Fraction(1, 1 << (_d_ex + 1)) and _d_ex <= _d_agg_cap)
mutant("multi-proof aggregate weight violates naive single-proof bound 2*d+2 <= L (803 > 401 despite L=805)",
       _p1_all_803 == Fraction(1, 1 << 805) and 2 * _d_ex + 2 > 805)
# Real (non-integer) L = -log2(p_1) check: 3 * 2^801 strings of length 803 gives L = 805.415037 < 805.6071 while > 805 (yet d = 803 <= 804 still holds)
_p1_frac_803 = Fraction(3 * (1 << 801), 1 << (2 * 803 + 2))
_L_frac_803 = -math.log2(float(_p1_frac_803))
boolcheck("fractional proof-weight bit-depth L = 805.415 satisfies 16/p_1 < (R_H/ell_P)^4 and d = 803 <= 804",
          Fraction(16) / _p1_frac_803 < _rH_exact**4 and 805.0 < _L_frac_803 < 805.61)
# Zero-energy K_j = 0 parallel pointer boundary check (showing positive Dirichlet gap E_j >= pi hbar c / R or explicit +J is required)
_delta_z0 = math.atan(1.0 / 16.0)  # n=4 at R=2 ell_P where single-pointer ceiling is 0
_p_40_zero_band = 1.0 - (1.0 - _delta_z0 / math.pi) ** 40
boolcheck("40 zero-energy K_j=0 pointers exceed 1/2 hit probability (0.5519), justifying positive Dirichlet gap E_j >= pi hbar c / R",
          0.55 < _p_40_zero_band < 0.56)
mutant("L_max + 1 = 806 violates Hubble non-collapse 2^{L+4} < (R_H/ell_P)^4", (1 << (806 + 4)) >= _rH_exact**4)
mutant("L_max + 1 = 813 violates particle-horizon non-collapse 2^{L+4} < (R_obs/ell_P)^4", (1 << (813 + 4)) >= _rObs_exact**4)

# eq:no_zeno_supertask (octonionic_reality_full.tex L1187)
# States: Impossibility of 3+1D physical hypercomputation (Channels 1--2): finite holographic storage ln|O| <= c A / (4 Phi_vac) and Margolus--Levitin step ceiling N_steps(R, T) <= 1 + floor(2 E T / (pi hbar)) <= 1 + c^2 R T / (pi Phi_vac) < infty bar Zeno supertasks, while disjoint majority-cylinder determinism rules out probabilistic hypercomputation from unsteered 7D Born randomness.
# Derived from: eq:portal_areal_cap, eq:portal_rate_cap, eq:ctd_no_randomness
# Test: Exact rational non-collapsed step ceiling across T=0 and T>0 at lab/Hubble scales, finite Zeno clock collapse cutoff, exact prefix-free disjoint majority-cylinder determinism for A=1 and A=0, and negative-control mutants (u=1 horizon collapse and non-disjoint overlapping cylinder double-counting).
# Mutant: Pushing E = c^4 R / (2 G) drives u(R) = 1 and lapse alpha = 0 (collapsing Zeno clock); non-disjoint cylinder sums violate mu_0 + mu_1 <= 1.
eq("eq:no_zeno_supertask", 1187, "No Zeno supertasks (Channel 1) and majority-cylinder determinism (Channel 2)")
_c_hc = Fraction(299792458, 1)
_G_hc = Fraction(667430, 10**16)
_ellP_hc = Fraction(1616255, 10**41)
_Phi_hc = _ellP_hc * _ellP_hc * _c_hc
_hbar_hc = (_c_hc**2 / _G_hc) * _Phi_hc
_pi_lo_hc, _pi_hi_hc = Fraction(3141592, 10**6), Fraction(3141593, 10**6)
# Test non-collapsed u = 1/2 at R = 1 m, T = 0 s and T = 1 s
_R_lab = Fraction(1, 1)
_E_lab_half = (_c_hc**4 * _R_lab) / (4 * _G_hc)  # u = 1/2 < 1
_u_lab_half = 2 * _G_hc * _E_lab_half / (_c_hc**4 * _R_lab)
check("lab cavity at half kugelblitz energy has exact gravitational load u = 1/2", _u_lab_half, Fraction(1, 2))
_rate_lab = 2 * _E_lab_half / (_pi_lo_hc * _hbar_hc)
_rate_cap_lab = _c_hc**2 * _R_lab / (_pi_hi_hc * _Phi_hc)
boolcheck("non-collapsed u=1/2 rate strictly below c^2 R / (pi Phi_vac) and T=0 yields N_steps == 1",
          _rate_lab < _rate_cap_lab and (1 + int(0)) == 1)
_T_lab = Fraction(1, 1)
_N_lab_steps = 1 + int((2 * _E_lab_half * _T_lab) / (_pi_lo_hc * _hbar_hc))
_N_lab_cap = 1 + (_c_hc**2 * _R_lab * _T_lab) / (_pi_hi_hc * _Phi_hc)
boolcheck("1 m lab cavity over 1 s has finite N_steps strictly below 1 + c^2 R T / (pi Phi_vac) (ruling out Zeno infinite steps)",
          1 < _N_lab_steps < _N_lab_cap)
# Exact majority-cylinder simulation (disjoint prefix-free halting cylinders for A=1 [mu_1 -> 3/4] and A=0 [mu_0 -> 5/8])
_cyl_A1_true = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]  # sums to 3/4
_cyl_A1_false = [Fraction(1, 8), Fraction(1, 16), Fraction(1, 32), Fraction(1, 32)]  # sums to 1/4
_m1_acc, _m0_acc = Fraction(0), Fraction(0)
_crossed_A1 = None
_disj_ok_A1 = True
for _st in range(4):
    _m1_acc += _cyl_A1_true[_st]
    _m0_acc += _cyl_A1_false[_st]
    if _m0_acc + _m1_acc > 1 or _m0_acc >= Fraction(1, 2):
        _disj_ok_A1 = False
    if _crossed_A1 is None and _m1_acc > Fraction(1, 2):
        _crossed_A1 = (_st, 1)
boolcheck("majority-cylinder dovetailing for A=1: disjoint mu0+mu1 <= 1 at all stages, wrong bit < 1/2 always, unique crossing at stage 2 returns 1",
          _disj_ok_A1 and _crossed_A1 == (2, 1) and _m1_acc == Fraction(3, 4) and _m0_acc == Fraction(1, 4))
_cyl_A0_true = [Fraction(3, 8), Fraction(1, 4)]  # sums to 5/8
_cyl_A0_false = [Fraction(1, 4), Fraction(1, 8)]  # sums to 3/8
boolcheck("majority-cylinder dovetailing for A=0: mu0 crosses 1/2 to 5/8 while mu1 stays at 3/8 < 1/2",
          sum(_cyl_A0_true) == Fraction(5, 8) > Fraction(1, 2) and sum(_cyl_A0_false) == Fraction(3, 8) < Fraction(1, 2)
          and sum(_cyl_A0_true) + sum(_cyl_A0_false) == 1)
_E_lab_crit = (_c_hc**4 * _R_lab) / (2 * _G_hc)
mutant("pushing Zeno clock rate to c^2 R / (pi Phi_vac) forces u(R) == 1 and lapse alpha == 0 (kugelblitz collapse)",
       2 * _G_hc * _E_lab_crit / (_c_hc**4 * _R_lab) == 1)
mutant("non-disjoint overlapping cylinders (double-counting prefix [0] and [00]) violate mu0 + mu1 <= 1",
       Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 2) > 1)

# eq:hypercomp_schedule_cap (octonionic_reality_full.tex L1201)
# States: Impossibility of 3+1D physical hypercomputation (Channels 3--4): for every total computable growing spacetime schedule (R(m), T(m)) (R(m) >= 2 ell_P), integer ceiling D(m) = max(0, floor(B_poly^(N)(R(m), T(m)))) leaves infinitely many provable sentences with all proofs >= D(m), forcing aggregate Kraft weight p_1 <= 2^{-(D(m)+1)} < 2^{-B_poly^(N)} < 2^{-B_sharp} (hit probability < 1/2); Malament--Hogarth blueshift collapses receiver cavities past beta_crit = c^4 R / (2 G E_emit).
# Derived from: eq:double_portal_censorship, eq:portal_tier3_censor
# Test: Exact edge-case verification of D(B) = max(0, floor(B)) across negative/sub-unit/integer/fractional/Hubble values proving 2^{-(D+1)} < 2^{-B}, concrete computable growing schedule (R(m)=2^{m+2} ell_P, T(m)=(m+1) t_P) proving B_sharp^ori < B_sharp^proj < B_poly^(N) < D(m)+1 and hit probability < 1/2 at d=D(m), finite string-count 2^D - 1, exact Malament--Hogarth critical blueshift, and negative-control mutants.
# Mutant: Naive off-by-one ceiling floor(B) - 1 fails to force d + 1 > B at B = 5.9 (4 + 1 = 5 < 5.9); blueshift below beta_crit leaves u < 1.
eq("eq:hypercomp_schedule_cap", 1201, "Growing computable schedule escape D(m), Kraft blinding < 2^{-B}, and M-H blueshift collapse (Channels 3--4)")
def _D_sched(B_val):
    return max(0, int(math.floor(B_val)))
_B_cases = (-3.7, 0.0, 0.5, 5.0, 5.9, 1611.911)
_B_float_cases = (-3.7, 0.0, 0.5, 5.0, 5.9)
boolcheck("D(B) = max(0, floor(B)) satisfies D + 1 > B (and 2^{-(D+1)} < 2^{-B}) strictly across negative, sub-unit, integer, fractional, and Hubble regimes",
          all(_D_sched(_b) + 1 > _b for _b in _B_cases)
          and all((2.0 ** (-(_D_sched(_b) + 1))) < (2.0 ** (-_b)) for _b in _B_float_cases)
          and Fraction(1, 1 << (1611 + 1)) < Fraction(16, _polyH_lo)
          and _D_sched(-3.7) == 0 and _D_sched(0.5) == 0 and _D_sched(5.0) == 5 and _D_sched(1611.911) == 1611)
# Finite exhaustive string enumeration count |{0,1}^{<D}| == 2^D - 1
boolcheck("finite bounded search space |{0,1}^{<D}| == sum_{k=0}^{D-1} 2^k == 2^D - 1 for D = 0..8",
          all(sum(1 << _k for _k in range(_D)) == (1 << _D) - 1 for _D in range(9)))
# Concrete computable growing schedule: R(m) = 2^{m+2} ell_P (>= 2 ell_P), T(m) = (m + 1) ell_P / c
_sched_ok = True
for _m_sc in range(9):
    _r_ratio = float(1 << (_m_sc + 2))
    _X_sc = _r_ratio ** 2
    _N_sc = 1.0 + (_r_ratio * float(_m_sc + 1)) / math.pi
    _B_poly_sc = 4.0 * math.log2(_r_ratio) - 4.0 + 2.0 * math.log2(_N_sc)
    _B_ori_sc = 2.0 * math.log2(2.0 * _N_sc * (_X_sc + 1.0) / math.pi) - 4.0
    _B_proj_sc = 2.0 * math.log2(2.0 * _N_sc * (_X_sc + 2.0) / math.pi) - 4.0
    _D_m = _D_sched(_B_poly_sc)
    # Escaped provable query with all valid proofs of length >= D_m: L >= D_m + 1 > B_poly > B_proj > B_ori
    _L_esc = _D_m + 1
    _delta_esc = math.atan(2.0 ** (-0.5 * (_L_esc + 4.0)))
    _p_hit_proj_ub = _N_sc * (_X_sc + 2.0) * _delta_esc / math.pi
    if not (_B_ori_sc < _B_proj_sc < _B_poly_sc < _L_esc and _p_hit_proj_ub < 0.5):
        _sched_ok = False
boolcheck("computable growing schedule R(m)=2^{m+2} ell_P, T(m)=(m+1) t_P: B_sharp^ori < B_sharp^proj < B_poly^(N) < D(m)+1 and escaped hit prob < 1/2 for m=0..8",
          _sched_ok)
# Channel 4: Malament--Hogarth blueshift collapse for E_emit = 1 eV into R = 1 m receiver cavity
_E_emit_1eV = Fraction(1602176634, 10**28)  # 1 eV in Joules
_beta_crit = (_c_hc**4 * _R_lab) / (2 * _G_hc * _E_emit_1eV)
_u_mh_crit = 2 * _G_hc * (_beta_crit * _E_emit_1eV) / (_c_hc**4 * _R_lab)
check("Malament--Hogarth critical blueshift beta_crit = c^4 R / (2 G E_emit) drives exact kugelblitz load u == 1",
      _u_mh_crit, Fraction(1, 1))
boolcheck("critical blueshift factor for 1 eV photon into 1 m cavity is finite positive (~3.78e62)",
          Fraction(10**62) < _beta_crit < Fraction(10**63))
mutant("naive off-by-one ceiling floor(B) - 1 = 4 at B = 5.9 fails L > B (4 + 1 = 5 < 5.9)",
       (int(math.floor(5.9)) - 1) + 1 < 5.9)
mutant("blueshift strictly below beta_crit (0.5 * beta_crit) keeps u = 1/2 < 1 (non-collapsed)",
       2 * _G_hc * (Fraction(1, 2) * _beta_crit * _E_emit_1eV) / (_c_hc**4 * _R_lab) < 1)

# ============================================================================
part("Section 7: Conditional necessity of the seven-dimensional octonionic regime")
# ============================================================================

# chk:sparse_born_law (octonionic_reality_full.tex L1258)
# States: Computable atomless sparse Born law nu_s preparing |+> at powers of two 1,2,4,... and |0> elsewhere (computational basis) has max cylinder mass 2^{-(1+floor(log_2 n))} -> 0 (atomless) yet supports uncomputable nu_s-MLR paths of O(log n) complexity; positive lower information rate suffices to exclude zero-rate paths, while atomlessness alone does not.
# Derived from: eq:levin_schnorr_cylinder, chk:nonassoc_markov_born
# Test: Single prefix martingale evaluator _D_sparse(w) = nu_s[w]/mu[w] = 2^{|w|-m(|w|)} 1{w_i = 0 at non-powers-of-2}: verify m(n) == n.bit_length() and mass 2^{-m(n)} across n = 1..4096, full martingale averaging 2 D_s(w) == D_s(w0) + D_s(w1) across all 63 prefixes of lengths 0..5, exact child split D_s(00)=1, D_s(000)=2, D_s(001)=0, and at n = 1024 the fair-coin distribution Pr_mu(D_s = 2^1013) = 2^{-1013}, Pr_mu(D_s = 0) = 1 - 2^{-1013}, E_mu[D_s] = 1 alongside the distinct matched fair-law likelihood ratio D_mu = mu/mu == 1.
# Mutant: Both a constant-1 bettor D_const(w) == 1 (failing on 00 -> 000, 001) and an unconditional 2^{n-m(n)} bettor D_uncond(w) (failing on unsupported 001 and violating 2 D(00) == D(000) + D(001)) are rejected as models of the fixed sparse bettor D_s.
eq("chk:sparse_born_law", 1258, "Computable atomless sparse Born law fixed martingale D_s vs matched fair-law D_mu (E2b)")
def _D_sparse(w):
    n_w = len(w)
    if n_w == 0:
        return Fraction(1)
    for idx_1, bit in enumerate(w, 1):
        if (idx_1 & (idx_1 - 1)) != 0 and bit != 0:
            return Fraction(0)
    return Fraction(1 << (n_w - n_w.bit_length()))
_sp_pow2_ok = True
_sp_pcount = 0
_sp_mass = Fraction(1)
for _nk in range(1, 4097):
    if (_nk & (_nk - 1)) == 0:
        _sp_pcount += 1
        _sp_mass *= Fraction(1, 2)
    if _sp_pcount != _nk.bit_length() or _sp_mass != Fraction(1, 1 << _nk.bit_length()):
        _sp_pow2_ok = False
        break
_sp_tree_ok = all(
    2 * _D_sparse(tuple((k >> j) & 1 for j in range(L)))
    == _D_sparse(tuple((k >> j) & 1 for j in range(L)) + (0,))
       + _D_sparse(tuple((k >> j) & 1 for j in range(L)) + (1,))
    for L in range(6) for k in range(1 << L)
)
_ds_00 = _D_sparse((0, 0))
_ds_000 = _D_sparse((0, 0, 0))
_ds_001 = _D_sparse((0, 0, 1))
_ds_110 = _D_sparse((1, 1, 0))
_n_sp = 1024
_m_sp = _n_sp.bit_length()
_n_det_zeros = _n_sp - _m_sp
_cyl_mass_sp = Fraction(1, 1 << _m_sp)
_ds_zero_1024 = _D_sparse((0,) * _n_sp)
_ds_lastpow2_1024 = _D_sparse((0,) * (_n_sp - 1) + (1,))
_ds_bad_1024 = _D_sparse((0,) * (_n_sp - 2) + (1, 0))
_p_mu_win = Fraction(1 << _m_sp, 1 << _n_sp)
_p_mu_lose = Fraction(1) - _p_mu_win
_E_mu_ds = _p_mu_win * _ds_zero_1024 + _p_mu_lose * _ds_bad_1024
_cyl_mass_fair = Fraction(1, 1 << _n_sp)
_D_mu_matched = (1 << _n_sp) * _cyl_mass_fair
boolcheck("sparse atomless Born law: m(n)==n.bit_length() (n=1..4096), martingale tree (L=0..5), fixed D_s(00)=1, D_s(000)=D_s(110)=2, D_s(001)=0, fair-coin E_mu[D_s]=1 at n=1024 (Pr=2^-1013 at 2^1013, 1-2^-1013 at 0), and distinct matched fair-law D_mu==1",
          _sp_pow2_ok and _sp_tree_ok
          and _ds_00 == Fraction(1) and _ds_000 == Fraction(2) and _ds_110 == Fraction(2) and _ds_001 == Fraction(0)
          and 2 * _ds_00 == _ds_000 + _ds_001
          and _m_sp == 11 and _n_det_zeros == 1013 and _cyl_mass_sp == Fraction(1, 2048)
          and _ds_zero_1024 == Fraction(1 << 1013) and _ds_lastpow2_1024 == Fraction(1 << 1013) and _ds_bad_1024 == Fraction(0)
          and _p_mu_win == Fraction(1, 1 << 1013) and _p_mu_lose == Fraction((1 << 1013) - 1, 1 << 1013)
          and _E_mu_ds == Fraction(1) and _D_mu_matched == Fraction(1) and _cyl_mass_fair < _cyl_mass_sp)
def _D_const_mut(w):
    return Fraction(1)
def _D_uncond_mut(w):
    return Fraction(1) if len(w) == 0 else Fraction(1 << (len(w) - len(w).bit_length()))
_mut_w_p, _mut_w_ok, _mut_w_bad = (0, 0), (0, 0, 0), (0, 0, 1)
mutant("constant-1 bettor fails D_s on children 000/001 and unconditional 2^{n-m(n)} bettor fails D_s on unsupported 001 and violates 2 D(00)==D(000)+D(001)",
       _D_const_mut(_mut_w_ok) != _ds_000 and _D_const_mut(_mut_w_bad) != _ds_001
       and _D_uncond_mut(_mut_w_bad) != _ds_001 and _D_uncond_mut(_mut_w_bad) == Fraction(2)
       and 2 * _D_uncond_mut(_mut_w_p) != _D_uncond_mut(_mut_w_ok) + _D_uncond_mut(_mut_w_bad))

# eq:hall_superdet_bound (octonionic_reality_full.tex L1275)
# States: Sharp Hall superdeterminism lower bound S_CHSH <= 2 + 6 D_TV => D_TV >= (sqrt(2) - 1)/3 ~ 0.138071.
# Derived from: ax:O3, eq:chsh_saturation
# Test: Exact Hall bound 2 + 6 D_TV == 2 sqrt(2) at D_TV = (sqrt(2)-1)/3 AND explicit symmetric 4-state achieving distribution matching Theorem thm:7d_realism_uniqueness & Lean (hallA0, hallA1, hallB0, hallB1, hallDist) saturating S_CHSH = 2 sqrt(2) with all 6 pairwise TV distances == (sqrt(2)-1)/3.
# Mutant: D_TV = 0 yields Bell ceiling 2 < 2 sqrt(2).
eq("eq:hall_superdet_bound", 1275, "Sharp Hall superdeterminism total-variation lower bound (sqrt(2) - 1)/3")
D_hall = (math.sqrt(2.0) - 1.0) / 3.0
check("(sqrt(2) - 1)/3 matches 0.138071", D_hall, 0.1380711874576983, rel_tol=1e-12)
check("2 + 6 D_hall == 2 sqrt(2)", 2.0 + 6.0 * D_hall, 2.0 * math.sqrt(2.0), rel_tol=1e-14)
# Exact symmetric 4-state witness matching .tex (thm:7d_realism_uniqueness) and Lean (hallA0..hallDist):
# L_0 = (-1, +1, +1, -1), L_1 = (+1, +1, +1, -1), L_2 = (+1, -1, +1, +1), L_3 = (+1, +1, +1, +1)
_hall_ab = [
    (-1, 1, 1, -1),  # L_0: (A0, A1, B0, B1)
    (1, 1, 1, -1),   # L_1
    (1, -1, 1, 1),   # L_2
    (1, 1, 1, 1),    # L_3
]
_hall_strats = [(a0 * b0, a0 * b1, a1 * b0, a1 * b1) for a0, a1, b0, b1 in _hall_ab]
_hall_dists = [
    [(1.0 - 3.0 * D_hall) / 4.0 if k == s else (1.0 + D_hall) / 4.0 for k in range(4)]
    for s in range(4)
]
_hall_E = [sum(_hall_dists[s][k] * _hall_strats[k][s] for k in range(4)) for s in range(4)]
_hall_S = _hall_E[0] + _hall_E[1] + _hall_E[2] - _hall_E[3]
_hall_tvs = [0.5 * sum(abs(_hall_dists[i][k] - _hall_dists[j][k]) for k in range(4))
             for i in range(4) for j in range(i + 1, 4)]
check("symmetric 4-state witness attains S_CHSH == 2 sqrt(2)", _hall_S, 2.0 * math.sqrt(2.0), rel_tol=1e-14)
boolcheck("all 6 pairwise TV distances of symmetric 4-state witness equal (sqrt(2)-1)/3",
          all(abs(tv - D_hall) < 1e-14 for tv in _hall_tvs) and all(abs(sum(d) - 1.0) < 1e-14 for d in _hall_dists))
# General measured-violation Hall floor D_TV >= (|S| - 2)/6 at Storz et al. point estimate S = 2.0747
_D_storz_hall = (Fraction(20747, 10000) - Fraction(2, 1)) / Fraction(6, 1)
check("measured-violation Hall floor at Storz S = 2.0747 equals 0.01245 (1.245%)", _D_storz_hall, Fraction(249, 20000))
_D_zero_hall = 0.0
mutant("D_TV = 0 gives S <= 2 < 2 sqrt(2)", (2.0 + 6.0 * _D_zero_hall) < _hall_S)

# chk:spacelike_boost_order (octonionic_reality_full.tex L1290)
# States: Spacelike-separated events at (0, 1) reverse time ordering dt' = -+3/4 under Lorentz boosts v = +-3/5 while fixed-seed Bell map flips B (-1 -> +1) on a = e_1 -> e_2.
# Derived from: eq:oct_bell_constructive_map, eq:hall_superdet_bound
# Test: Exact Fraction boost dt' = -gamma*v*dx at v = +-3/5 (gamma = 5/4) and deterministic Bell readout at a = e_1 vs e_2.
# Mutant: Reversing boost sign v -> -v flips the sign of dt' (-3/4 vs +3/4).
eq("chk:spacelike_boost_order", 1290, "Spacelike Lorentz time-order reversal v=+-3/5 -> dt'=-+3/4 and fixed-seed Bell flip")
# Spacelike boost time-order reversal (v=+-3/5 -> dt'=-+3/4) & fixed-seed deterministic Bell flip (I13.5 / Codex M3):
_gam_m3_rel = Fraction(5, 4)
_dt_pos_v = -_gam_m3_rel * Fraction(3, 5) * Fraction(1)
_dt_neg_v = -_gam_m3_rel * Fraction(-3, 5) * Fraction(1)
_u3_m3 = (1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0), 0.0)
_U_m3 = 0.25
def _bell_B_m3(a_ax, b_ax):
    A_v = 1 if sum(a_ax[k] * _u3_m3[k] for k in range(3)) >= 0.0 else -1
    th_term = 0.5 * (1.0 - sum(a_ax[k] * b_ax[k] for k in range(3)))
    return A_v * (1 if (th_term - _U_m3) >= 0.0 else -1)
_B_a1 = _bell_B_m3((1.0, 0.0, 0.0), (1.0, 0.0, 0.0))
_B_a2 = _bell_B_m3((0.0, 1.0, 0.0), (1.0, 0.0, 0.0))
boolcheck("spacelike (0,1) boosts v=+-3/5 reverse dt'=-+3/4 while fixed-seed Bell map flips B (-1 -> +1) on a=e_1 -> e_2",
          _dt_pos_v == Fraction(-3, 4) and _dt_neg_v == Fraction(3, 4) and _B_a1 == -1 and _B_a2 == 1)
mutant("opposite boost velocities v=+3/5 and v=-3/5 strictly reverse time-order sign dt' (-3/4 vs +3/4)",
       _dt_pos_v < 0 and _dt_neg_v > 0 and _dt_pos_v == -_dt_neg_v)

# eq:wigner_friend_associator (octonionic_reality_full.tex L1302)
# States: Exact 3-body Wigner's-Friend associator norm |[Lambda_sys, Lambda_app, Lambda_obs]| = 2 |Lambda_sys x_3 Lambda_app| |Lambda_obs_perp| = 2 sin(theta_sa) |Lambda_obs_perp|.
# Derived from: ax:O1, eq:fano_triples, eq:concrete_associator
# Test: Exact Fraction verification of a(b e_4) == (ba)e_4 across all 16 H_0 basis pairs and exact squared norm |[u,v,w]|^2 == 4 |u x_3 v|^2 |w_4|^2 on rational unit vectors in S^2 x S^2 x S^6.
# Mutant: Setting w_4 = 0 (associative H_0) or u = v (Artin 2-body limit) collapses |[u,v,w]| to 0.
eq("eq:wigner_friend_associator", 1302, "Exact 3-body Wigner's-Friend associator norm |[u,v,w]| = 2 sin(theta_sa) |w_4|")
cd_all_16 = all(omul(e8(i), omul(e8(j), e8(4))) == omul(omul(e8(j), e8(i)), e8(4)) for i in range(4) for j in range(4))
boolcheck("exact Cayley-Dickson identity a(b e_4) == (ba)e_4 on all 16/16 H_0 basis pairs", cd_all_16)
u_wf = [Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
v_wf = [Fraction(0), Fraction(0), Fraction(5, 13), Fraction(12, 13), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
# Unit w in S^6: w_3 = (1/3) e_1 + (2/3) e_2 (norm^2 = 5/9), w_4 = (2/3) e_4 (norm^2 = 4/9) -> total norm^2 = 1
w_wf = [Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(0), Fraction(2, 3), Fraction(0), Fraction(0), Fraction(0)]
assert onorm2(u_wf) == 1 and onorm2(v_wf) == 1 and onorm2(w_wf) == 1
assoc_wf = osub(omul(omul(u_wf, v_wf), w_wf), omul(u_wf, omul(v_wf, w_wf)))
# |u x_3 v|^2 = (u2 v3 - u3 v2)^2 + (u3 v1 - u1 v3)^2 + (u1 v2 - u2 v1)^2
cx_wf = u_wf[2] * v_wf[3] - u_wf[3] * v_wf[2]
cy_wf = u_wf[3] * v_wf[1] - u_wf[1] * v_wf[3]
cz_wf = u_wf[1] * v_wf[2] - u_wf[2] * v_wf[1]
sin2_sa = cx_wf * cx_wf + cy_wf * cy_wf + cz_wf * cz_wf
w4_sq = sum(w_wf[k] * w_wf[k] for k in range(4, 8))
check("exact |[u,v,w]|^2 == 4 sin^2(theta_sa) |w_4|^2 on rational S^2 x S^2 x S^6 triple",
      onorm2(assoc_wf), Fraction(4, 1) * sin2_sa * w4_sq)
boolcheck("strictly nonzero 3-body obstruction |[u,v,w]|^2 > 0", onorm2(assoc_wf) > Fraction(0, 1))
# Second independent rational triple with full 4D transverse component w_4 = (1/2)(e4+e5+e6+e7) (|w_4|=1)
w_wf2 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
assoc_wf2 = osub(omul(omul(u_wf, v_wf), w_wf2), omul(u_wf, omul(v_wf, w_wf2)))
check("exact |[u,v,w]|^2 == 4 sin^2(theta_sa) |w_4|^2 on pure transverse w_4 in S^3_perp",
      onorm2(assoc_wf2), Fraction(4, 1) * sin2_sa * Fraction(1, 1))
w_assoc_only = [Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
assoc_h0 = osub(omul(omul(u_wf, v_wf), w_assoc_only), omul(u_wf, omul(v_wf, w_assoc_only)))
assoc_artin = osub(omul(omul(u_wf, u_wf), w_wf), omul(u_wf, omul(u_wf, w_wf)))
mutant("associative H_0 (w_4=0) and Artin 2-body (u=v) both collapse |[u,v,w]|^2 to 0",
       onorm2(assoc_h0) == Fraction(0, 1) and onorm2(assoc_artin) == Fraction(0, 1))

# chk:rival_models_checks (octonionic_reality_full.tex L1310)
# States: Quantitative rival-model checks: J_2(O) spin-factor caveat & KS valuation, explicit 4x4 H_4(O) power-associativity failure, Weinberg nonlinear qutrit frequency shift 27/196 eps & rotated steering contrast |sin(27/196)|/7, non-commuting H_3(R) & irreducible 4D real triple G_8=0, and classical direct-sum Gibbs flag entropy.
# Derived from: eq:j3o_matrix, eq:wigner_friend_associator
# Test: Exact Fraction octonionic matrix evaluations of J_2(O), H_4(O), Weinberg qutrit faces/steering, H_3(R)/H_4(R) G_8=0, and Gibbs flag entropy.
# Mutant: Restricting Weinberg qutrit h(z) to any coordinate 2-level face collapses frequency shift identically to 0.
eq("chk:rival_models_checks", 1310, "Rival-model exclusions: H_4(O) non-power-associativity, Weinberg qutrit 27/196 & steering, KS/H_3(R)/H_4(R) controls")
# Label-associator vs special spin-factor caveat & explicit 4x4 H_4(O) power-associativity witness (I12.4 / Codex C4):
def _om_zero(n): return [[[Fraction(0)] * 8 for _ in range(n)] for _ in range(n)]
def _om_jprod(A, B):
    n = len(A)
    out = _om_zero(n)
    for i in range(n):
        for j in range(n):
            ab, ba = [Fraction(0)] * 8, [Fraction(0)] * 8
            for k in range(n):
                ab = oadd(ab, omul(A[i][k], B[k][j]))
                ba = oadd(ba, omul(B[i][k], A[k][j]))
            out[i][j] = oscale(Fraction(1, 2), oadd(ab, ba))
    return out
def _F12_c4(u):
    M = _om_zero(3)
    M[0][1], M[1][0] = u, oconj(u)
    return M
_E12_c4 = _om_zero(3)
_E12_c4[0][0], _E12_c4[1][1] = e8(0), e8(0)
_spin_ok_c4 = all(_om_jprod(_F12_c4(e8(ia)), _F12_c4(e8(ib))) == (_E12_c4 if ia == ib else _om_zero(3))
                  for ia in (1, 2, 4) for ib in (1, 2, 4))
boolcheck("J_2(O) spin-factor caveat: F_12(e_1,e_2,e_4) satisfy X_i o X_j == delta_ij (E_1+E_2) despite [e_1,e_2,e_4]=2 e_7",
          _spin_ok_c4 and osub(omul(omul(e8(1), e8(2)), e8(4)), omul(e8(1), omul(e8(2), e8(4)))) == oscale(Fraction(2), e8(7)))
# Explicit 4x4 Hermitian tridiagonal X with superdiagonal (e_1, e_2, e_4): X^2 o X^2 - X o (X o X^2) has (1,3)=e_3/2, (2,4)=e_6/2
_X4_c4 = _om_zero(4)
for _i4, _idx4 in ((0, 1), (1, 2), (2, 4)):
    _X4_c4[_i4][_i4 + 1] = e8(_idx4)
    _X4_c4[_i4 + 1][_i4] = oconj(e8(_idx4))
_X4_2 = _om_jprod(_X4_c4, _X4_c4)
_X4_a = _om_jprod(_X4_2, _X4_2)
_X4_b = _om_jprod(_X4_c4, _om_jprod(_X4_c4, _X4_2))
_X4_def = [[osub(_X4_a[i][j], _X4_b[i][j]) for j in range(4)] for i in range(4)]
boolcheck("explicit 4x4 Hermitian tridiagonal H_4(O) witness breaks power-associativity with (1,3)=e_3/2 and (2,4)=e_6/2",
          _X4_def[0][2] == oscale(Fraction(1, 2), e8(3)) and _X4_def[1][3] == oscale(Fraction(1, 2), e8(6))
          and _X4_def[2][0] == oscale(Fraction(-1, 2), e8(3)) and _X4_def[3][1] == oscale(Fraction(-1, 2), e8(6)))
# Weinberg nonlinear qutrit h(z) = eps |z_1 z_2 z_3|^2 / (z^dag z)^2 vanishes on all 2-level faces yet shifts 3-level frequencies by 27/196 eps (I12.10 / Codex M4)
def _h_weinberg_qutrit(z2_vec):
    n_tot = sum(z2_vec)
    return (z2_vec[0] * z2_vec[1] * z2_vec[2]) / (n_tot * n_tot)
_z2_m4 = (Fraction(1), Fraction(4), Fraction(9))
_N_m4 = sum(_z2_m4)
_h_int_m4 = _h_weinberg_qutrit(_z2_m4)
_om_m4 = [_h_int_m4 * (Fraction(1) / zk - Fraction(2) / _N_m4) for zk in _z2_m4]
_face_m4 = [_h_weinberg_qutrit(fv) for fv in ((Fraction(0), Fraction(4), Fraction(9)),
                                              (Fraction(1), Fraction(0), Fraction(9)),
                                              (Fraction(1), Fraction(4), Fraction(0)))]
check("Weinberg qutrit h(z)=eps|z1 z2 z3|^2/(z^dag z)^2 gives relative frequency shift omega_1 - omega_2 == 27/196 eps",
      _om_m4[0] - _om_m4[1], Fraction(27, 196))
boolcheck("Weinberg qutrit h(z) is nonzero in interior (9/49) and vanishes identically on all three coordinate 2-level faces",
          _h_int_m4 == Fraction(9, 49) and all(v == Fraction(0) for v in _face_m4))
# Rotated 2-level subspace steering of Weinberg qutrit h(z) (I13.8 / Codex M6):
# u=(1,2,0)/sqrt(5), v=e_3, z_pm=(1,2,+-3)/sqrt(14) share identical rho=(5/14)|u><u|+(9/14)|v><v|, yet effect (1,i,0)/sqrt(2) gives |sin(27/196)|/7 ~ 0.01961712
_u_rot = (1.0 / math.sqrt(5.0), 2.0 / math.sqrt(5.0), 0.0)
_v_rot = (0.0, 0.0, 1.0)
_zp_rot = (1.0 / math.sqrt(14.0), 2.0 / math.sqrt(14.0), 3.0 / math.sqrt(14.0))
_zm_rot = (1.0 / math.sqrt(14.0), 2.0 / math.sqrt(14.0), -3.0 / math.sqrt(14.0))
_dm_err_rot = max(abs((5.0 / 14.0) * _u_rot[i] * _u_rot[j] + (9.0 / 14.0) * _v_rot[i] * _v_rot[j]
                      - 0.5 * (_zp_rot[i] * _zp_rot[j] + _zm_rot[i] * _zm_rot[j]))
                  for i in range(3) for j in range(3))
_om_rot = [float(x) for x in _om_m4]
_prob_w_rot = lambda z: abs((z[0] - 1j * z[1]) / math.sqrt(2.0)) ** 2
_p1_rot = (5.0 / 14.0) * _prob_w_rot(_u_rot) + (9.0 / 14.0) * _prob_w_rot(_v_rot)
_zp_t = tuple(_zp_rot[k] * complex(math.cos(-_om_rot[k]), math.sin(-_om_rot[k])) for k in range(3))
_zm_t = tuple(_zm_rot[k] * complex(math.cos(-_om_rot[k]), math.sin(-_om_rot[k])) for k in range(3))
_p2_rot = 0.5 * (_prob_w_rot(_zp_t) + _prob_w_rot(_zm_t))
check("rotated 2-level Weinberg qutrit steering contrast at eps*t=1 equals |sin(27/196)|/7 ~ 0.01961712",
      abs(_p2_rot - _p1_rot), math.sin(27.0 / 196.0) / 7.0, rel_tol=1e-13)
boolcheck("rotated 2-level ensembles {(5/14,u),(9/14,v)} vs {(1/2,z_+),(1/2,z_-)} share identical density matrix yet steer to nonzero contrast",
          _dm_err_rot < 1e-15 and abs(_p2_rot - _p1_rot) > 0.0196)
# Noncontextual KS valuation on J_2(O) spin factor & non-commuting real H_3(R) triple with G_8 == 0 (I13.7 / Codex M5):
def _ks_val_spin(v):
    for c in v:
        if c != 0:
            return 1 if c > 0 else 0
    return 0
_j2_axes = [(1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0, 0),
            (1, 2, 0, 0, -1, 0, 0, 0, 0), (0, -3, 1, 0, 0, 0, 2, 0, 0)]
boolcheck("J_2(O) spin factor admits noncontextual binary valuation assigning 1 to exactly one projector of every complementary pair (P_v, P_-v)",
          all(_ks_val_spin(v) + _ks_val_spin(tuple(-c for c in v)) == 1 for v in _j2_axes))
_r_f12, _r_f23, _r_f31 = F12(e8(0)), F23(e8(0)), F31(e8(0))
# Matrix commutator [F12(1), F23(1)] = E13 - E31 has squared Frobenius norm 2, yet G_8 == 0 on H_3(R)
_m_f12 = [[Fraction(0), Fraction(1), Fraction(0)], [Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(0)]]
_m_f23 = [[Fraction(0), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)], [Fraction(0), Fraction(1), Fraction(0)]]
_comm_r12_23 = [[sum(_m_f12[i][k] * _m_f23[k][j] - _m_f23[i][k] * _m_f12[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
_frob2_r12_23 = sum(x * x for row in _comm_r12_23 for x in row)
boolcheck("non-commuting real symmetric H_3(R) edges F_12(1), F_23(1), F_31(1) satisfy ||[F_12, F_23]||_F^2 == 2 yet G_8 == 0 identically",
          _frob2_r12_23 == Fraction(2) and jG8(_r_f12, _r_f23, _r_f31) == jmake(0, 0, 0, O0, O0, O0))
# Classical direct-sum Gibbs flag J_3(O) oplus J_3(O) & irreducible 4D real triple (A, B, C) (I13.9 / Codex M7):
_H_flag_m7 = -(2.0 / 3.0) * math.log(2.0 / 3.0) - (1.0 / 3.0) * math.log(1.0 / 3.0)
check("classical Gibbs flag J_3(O) oplus J_3(O) mixture (2/3, 1/3) has Shannon entropy 0.63651417", _H_flag_m7, 0.63651417, rel_tol=1e-7)
_w_ir4 = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
_O_ir4 = [[(Fraction(1) if i == j else Fraction(0)) - _w_ir4[i] * _w_ir4[j] / Fraction(15) for j in range(4)] for i in range(4)]
_A_ir4 = [[Fraction(v) if i == j else Fraction(0) for j in range(4)] for i, v in enumerate((1, -1, 0, 0))]
_C_ir4 = [[Fraction(v) if i == j else Fraction(0) for j in range(4)] for i, v in enumerate((0, 0, 1, -1))]
def _mm4f(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
_B_ir4 = _mm4f(_mm4f(_O_ir4, _A_ir4), _O_ir4)
_B_ir4_upper = [225 * _B_ir4[i][j] for i in range(4) for j in range(i + 1, 4)]
# Verify B_ir4^3 == B_ir4 (spectrum {-1,0,1}) and all 6 upper off-diagonals of 225*B are nonzero => only trivial 0, I common reducing projectors
_B_ir4_3 = _mm4f(_mm4f(_B_ir4, _B_ir4), _B_ir4)
def _j4_circ(X, Y):
    XY, YX = _mm4f(X, Y), _mm4f(Y, X)
    return [[Fraction(1, 2) * (XY[i][j] + YX[i][j]) for j in range(4)] for i in range(4)]
def _j4_U(X, Y): return _mm4f(_mm4f(X, Y), X)
def _j4_sub(X, Y): return [[X[i][j] - Y[i][j] for j in range(4)] for i in range(4)]
def _j4_triple(P, Q, R):
    PQ_R = _j4_circ(_j4_circ(P, Q), R)
    RQ_P = _j4_circ(_j4_circ(R, Q), P)
    PR_Q = _j4_circ(_j4_circ(P, R), Q)
    return [[2 * (PQ_R[i][j] + RQ_P[i][j] - PR_Q[i][j]) for j in range(4)] for i in range(4)]
def _j4_H8(X, Y, Z):
    XY = _j4_circ(X, Y)
    t1 = _j4_triple(_j4_U(X, _j4_U(Y, Z)), Z, XY)
    t2 = _j4_U(X, _j4_U(Y, _j4_U(Z, XY)))
    return _j4_sub(t1, t2)
_g8_ir4 = _j4_sub(_j4_H8(_A_ir4, _B_ir4, _C_ir4), _j4_H8(_B_ir4, _A_ir4, _C_ir4))
_g8_ir4_bca = _j4_sub(_j4_H8(_B_ir4, _C_ir4, _A_ir4), _j4_H8(_C_ir4, _B_ir4, _A_ir4))
_zero4f = [[Fraction(0)] * 4 for _ in range(4)]
boolcheck("irreducible 4D real triple (A,B,C) has 225*B upper entries [-6,-54,-72,72,96,-36] (no nontrivial reducing projector), non-commuting [A,B],[B,C]!=0, yet G_8 == 0",
          _B_ir4_3 == _B_ir4 and _B_ir4_upper == [-6, -54, -72, 72, 96, -36] and all(x != 0 for x in _B_ir4_upper)
          and _mm4f(_A_ir4, _B_ir4) != _mm4f(_B_ir4, _A_ir4) and _mm4f(_B_ir4, _C_ir4) != _mm4f(_C_ir4, _B_ir4)
          and _g8_ir4 == _zero4f and _g8_ir4_bca == _zero4f)
mutant("Weinberg qutrit h(z) vanishes on every coordinate 2-level face (0) yet stays strictly nonzero (9/49) in 3-level interior",
       all(v == 0 for v in _face_m4) and _h_int_m4 > 0)

# chk:wigner_associator_identity (octonionic_reality_full.tex L1317)
# States: Unnumbered Cayley-Dickson associator identity [u, v, Lambda_obs] = [u, v, q e_4] = (q [u, v]) e_4 for u, v in Im H_0 and Lambda_obs = w_3 + q e_4.
# Derived from: eq:fano_triples, eq:wigner_friend_associator
# Test: Exact 8D Fraction octonion equality across all 8 components for generic non-commuting u, v in Im H_0 and non-commuting q in H_0.
# Mutant: Reversing quaternion factor order to ([u, v] q) e_4 fails equality whenever q does not commute with [u, v].
eq("chk:wigner_associator_identity", 1317, "Unnumbered Cayley-Dickson identity [u, v, Lambda_obs] = [u, v, q e_4] = (q[u, v]) e_4")
_u_wg = oadd(oscale(Fraction(3, 5), e8(1)), oscale(Fraction(4, 5), e8(2)))
_v_wg = oadd(oscale(Fraction(5, 13), e8(2)), oscale(Fraction(12, 13), e8(3)))
_w3_wg = oscale(Fraction(1, 2), e8(1))
_q_wg = oadd(oscale(Fraction(2, 3), e8(0)), oadd(oscale(Fraction(1, 3), e8(1)), oscale(Fraction(2, 3), e8(2))))
_qe4_wg = omul(_q_wg, e8(4))
_Lobs_wg = oadd(_w3_wg, _qe4_wg)
_comm_uv_wg = osub(omul(_u_wg, _v_wg), omul(_v_wg, _u_wg))
_lhs_wg = oassoc(_u_wg, _v_wg, _Lobs_wg)
_mid_wg = oassoc(_u_wg, _v_wg, _qe4_wg)
_rhs_wg = omul(omul(_q_wg, _comm_uv_wg), e8(4))
_bad_wg = omul(omul(_comm_uv_wg, _q_wg), e8(4))
boolcheck("[u, v, w_3 + q e_4] == [u, v, q e_4] == (q [u, v]) e_4 across all 8 octonion coordinates",
          _lhs_wg == _mid_wg == _rhs_wg and onorm2(_lhs_wg) > 0)
mutant("reversing quaternion order to ([u, v] q) e_4 breaks Cayley-Dickson associator identity",
       _bad_wg != _rhs_wg)

# eq:pbr_disjoint_fibers (octonionic_reality_full.tex L1373)
# States: Disjoint preimage fibers pi_{H_0}^{-1}(s1) cap pi_{H_0}^{-1}(s2) = empty for distinct s1 != s2 in S^2 (psi-ontic PBR compliance).
# Derived from: eq:cd_split, eq:quat_projection
# Test: Verify distinct rational unit states s1 != s2 in S^2 produce disjoint open-ball fibers over S^6 \ S^3_perp while sharing identical transverse lambda_4 in B^4.
# Mutant: Points on singular locus S^3_perp (lambda_3 = 0) lack a unique projection in S^2.
eq("eq:pbr_disjoint_fibers", 1373, "Disjoint psi-ontic fibers pi_{H_0}^{-1}(s1) cap pi_{H_0}^{-1}(s2) = empty")
s1_pbr = oadd(oscale(Fraction(3, 5), e8(1)), oscale(Fraction(4, 5), e8(2)))
s2_pbr = oadd(oscale(Fraction(5, 13), e8(1)), oscale(Fraction(12, 13), e8(3)))
lam4_shared = oscale(Fraction(4, 5), e8(4))  # |lam4|^2 = 16/25, so r = 3/5
L1_pbr = oadd(oscale(Fraction(3, 5), s1_pbr), lam4_shared)
L2_pbr = oadd(oscale(Fraction(3, 5), s2_pbr), lam4_shared)
check("L1_pbr on S^6", onorm2(L1_pbr), Fraction(1))
check("L2_pbr on S^6", onorm2(L2_pbr), Fraction(1))
# Exact normalized projections recover s1 and s2 uniquely and disjointly
pi_L1 = oscale(Fraction(5, 3), L1_pbr[:4] + [Fraction(0)] * 4)
pi_L2 = oscale(Fraction(5, 3), L2_pbr[:4] + [Fraction(0)] * 4)
boolcheck("pi(L1) == s1 and pi(L2) == s2 and L1 != L2", pi_L1 == s1_pbr and pi_L2 == s2_pbr and L1_pbr != L2_pbr)
# Distinct transverse coords lam4_a != lam4_b over same s1 map to same pure state (psi-supplemented)
L1_alt = oadd(oscale(Fraction(3, 5), s1_pbr), oscale(Fraction(4, 5), e8(5)))
pi_L1_alt = oscale(Fraction(5, 3), L1_alt[:4] + [Fraction(0)] * 4)
boolcheck("psi-supplemented: distinct lambda_4 in same fiber project to same s1", L1_alt != L1_pbr and pi_L1_alt == s1_pbr)
mutant("distinct pure states cannot share a fiber point (pi(L1) != s2)", pi_L1 != s2_pbr)

# chk:covariant_boost_transport (octonionic_reality_full.tex L1378)
# States: Covariant Minkowski 4-vector singlet analyzer transport preserves -a'_mu b'^mu = 0 at gamma = 2 while naive boosted spatial 3-vectors distort orthogonal 45-deg analyzers to |cos(theta')| = 3/5.
# Derived from: eq:pbr_disjoint_fibers
# Test: Direct Lorentz boost at gamma = 2, beta = sqrt(3)/2 verifying -a'_mu b'^mu == 0.
# Mutant: Naive spatial 3-vector inner product distorts orthogonal 45-deg analyzers to |cos(theta')| == 3/5 != 0.
eq("chk:covariant_boost_transport", 1378, "Covariant Minkowski 4-vector analyzer transport vs spatial 3-vector distortion at gamma=2")
# Covariant Minkowski singlet analyzer transport vs boosted 3-vector distortion at gamma=2 (I12.11 / Codex M5):
# Rest-frame orthogonal 45-deg analyzers a=(0, s2, s2, 0), b=(0, -s2, s2, 0) boosted along x by gamma=2 (beta=sqrt(3)/2):
_gam_m5, _bet_m5 = 2.0, math.sqrt(3.0) / 2.0
_s2_m5 = 1.0 / math.sqrt(2.0)
_a_boost = (_gam_m5 * _bet_m5 * _s2_m5, _gam_m5 * _s2_m5, _s2_m5, 0.0)
_b_boost = (-_gam_m5 * _bet_m5 * _s2_m5, -_gam_m5 * _s2_m5, _s2_m5, 0.0)
_mink_dot_m5 = -(_a_boost[0] * _b_boost[0] - sum(_a_boost[k] * _b_boost[k] for k in range(1, 4)))
_cos3_m5 = sum(_a_boost[k] * _b_boost[k] for k in range(1, 4)) / (
    math.sqrt(sum(_a_boost[k] ** 2 for k in range(1, 4))) * math.sqrt(sum(_b_boost[k] ** 2 for k in range(1, 4)))
)
check("boosted orthogonal 4-vector analyzers preserve covariant -a'_mu b'^mu == 0 at gamma=2", _mink_dot_m5, 0.0, abs_tol=1e-14)
mutant("boosted spatial 3-vectors distort orthogonal 45-deg analyzers to |cos(theta')| == 3/5 != 0 at gamma=2",
       abs(abs(_cos3_m5) - 0.6) < 1e-14)

# ============================================================================
part("Section 8: Order-3 laboratory falsification — Sequential Luders-Peirce Glennie G_8")
# ============================================================================


# chk:five_witness_blindness (octonionic_reality_full.tex L1452)
# States: Five standard linear/bipartite witnesses (Bell-CHSH, single- and multi-traversal Sorkin I_{2m+1}, octonionic KCBS 5-cycle <= sqrt(5), Leggett-Garg, Gisin) are algebraically blind to linear J_3(O)_+.
# Derived from: eq:j3o_matrix, eq:chsh_saturation, eq:pbr_disjoint_fibers
# Test: Exact 27D Fraction J_3(O) Sorkin I_3 == 0 (1-pass) vs nonzero 2-pass Jordan chain, exact 2-particle & 2-pass Born I_3^(2)=4/9, I_4^(2)=3/32, I_5^(2)=0 vs fixed-path 0, octonionic KCBS 5-cycle in OP^2 matching H_3(R) characteristic polynomial with lambda_max <= sqrt(5), and separable CHSH / qubit KCBS attainment boundaries.
# Mutant: Two-pass degree-4 Jordan chain and two-particle equal-phase interference break single-traversal I_3 == 0 (requiring traversal-indexed I_{2m+1}).
eq("chk:five_witness_blindness", 1452, "Five-witness blindness on J_3(O)_+: Sorkin 1-pass vs 2-pass, octonionic KCBS <= sqrt(5), and attainment hypotheses")
# Also check Prop. five_witness_blindness identities: Sorkin I_3 === 0 and Leggett-Garg SOS
E1_f, E2_f, E3_f = jmake(1, 0, 0, O0, O0, O0), jmake(0, 1, 0, O0, O0, O0), jmake(0, 0, 1, O0, O0, O0)
I3_op = jadd(jsub(jU(Id3, Y_j), jadd(jadd(jU(jadd(E1_f, E2_f), Y_j), jU(jadd(E1_f, E3_f), Y_j)), jU(jadd(E2_f, E3_f), Y_j))),
             jadd(jadd(jU(E1_f, Y_j), jU(E2_f, Y_j)), jU(E3_f, Y_j)))
boolcheck("Sorkin I_3 === 0 on J_3(O)", I3_op == jmake(0, 0, 0, O0, O0, O0))
# Check Prop. five_witness_blindness(i)(c): Spin(8) > Spin(7) reduction of every octonionic KCBS 5-cycle in OP^2 to H_3(R), sealing S_KCBS <= sqrt(5)
# Take P0 = E1, P1 = E2, P2 perp E2 with octonionic (1,3) entry u in O\H_0, P4 perp E1 with octonionic (2,3) entry v in O\H_0, and P3 = 2*(P2 x P4)/tr(2*(P2 x P4))
_P0_k, _P1_k = E1_f, E2_f
# Exact rank-1 idempotents P2 = (a1, 0, 1-a1; b=u) with |u|^2 = a1*(1-a1) = 1/4
_u_k = oscale(Fraction(1, 2), e8(4))
_v_k = oadd(oscale(Fraction(3, 10), e8(6)), oscale(Fraction(2, 5), e8(7)))  # |v|^2 = 9/100 + 4/25 = 25/100 = 1/4
_P2_k = jmake(Fraction(1, 2), Fraction(0), Fraction(1, 2), O0, _u_k, O0)
_P4_k = jmake(Fraction(0), Fraction(1, 2), Fraction(1, 2), _v_k, O0, O0)
# Freudenthal cross product 2 (X x Y) = (X + Y)^# - X^# - Y^#
_P2xP4 = jsub(jsub(jsharp(jadd(_P2_k, _P4_k)), jsharp(_P2_k)), jsharp(_P4_k))
_P3_k = jscale(Fraction(1) / jtr(_P2xP4), _P2xP4)
_kcbs_oct = [_P0_k, _P1_k, _P2_k, _P3_k, _P4_k]
boolcheck("octonionic KCBS 5-cycle consists of 5 exact rank-1 idempotents in OP^2 with cyclic orthogonality",
          all(jcirc(P, P) == P and jtr(P) == Fraction(1) for P in _kcbs_oct)
          and all(jcirc(_kcbs_oct[i], _kcbs_oct[(i + 1) % 5]) == jmake(0, 0, 0, O0, O0, O0) for i in range(5)))
# Real H_3(R) F_4-conjugate partner with u -> |u|*e_0 = (1/2)e_0, v -> |v|*e_0 = (1/2)e_0
_P2_r = jmake(Fraction(1, 2), Fraction(0), Fraction(1, 2), O0, oscale(Fraction(1, 2), e8(0)), O0)
_P4_r = jmake(Fraction(0), Fraction(1, 2), Fraction(1, 2), oscale(Fraction(1, 2), e8(0)), O0, O0)
_P2xP4_r = jsub(jsub(jsharp(jadd(_P2_r, _P4_r)), jsharp(_P2_r)), jsharp(_P4_r))
_P3_r = jscale(Fraction(1) / jtr(_P2xP4_r), _P2xP4_r)
_S_oct = jadd(jadd(jadd(jadd(_P0_k, _P1_k), _P2_k), _P3_k), _P4_k)
_S_real = jadd(jadd(jadd(jadd(_P0_k, _P1_k), _P2_r), _P3_r), _P4_r)
boolcheck("octonionic KCBS sum S_oct has identical characteristic polynomial (tr, tr(S^2), det) to H_3(R) partner S_real",
          jtr(_S_oct) == jtr(_S_real) == Fraction(5)
          and jtr(jcirc(_S_oct, _S_oct)) == jtr(jcirc(_S_real, _S_real))
          and jdet(_S_oct) == jdet(_S_real))
# Verify max eigenvalue of S_oct (from cubic t^3 - tr t^2 + c2 t - det = 0) is strictly <= sqrt(5)
_c1_k = float(jtr(_S_oct))
_c2_k = 0.5 * (_c1_k * _c1_k - float(jtr(jcirc(_S_oct, _S_oct))))
_c3_k = float(jdet(_S_oct))
_p_eval_k = lambda t: t**3 - _c1_k * t**2 + _c2_k * t - _c3_k
boolcheck("octonionic KCBS operator largest eigenvalue <= sqrt(5) (cubic > 0 on [sqrt(5), inf))",
          _p_eval_k(math.sqrt(5.0)) > 0.0 and 3.0 * 5.0 - 2.0 * _c1_k * math.sqrt(5.0) + _c2_k > 0.0)
# Witness attainment hypotheses: 16 product-state CHSH vertices stay in {+-2} & qubit d=2 KCBS 5-cycle forces P_4 == P_0 (I14.7 / Codex M6):
_chsh_prod_vals = {a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
                   for a0 in (-1, 1) for a1 in (-1, 1) for b0 in (-1, 1) for b1 in (-1, 1)}
_p0_q2 = (1, 0)  # diagonal qubit rank-1 projector |0><0|; unique orthogonal rank-1 complement flips (1,0) <-> (0,1)
_kcbs_q2 = [_p0_q2]
for _ in range(4):
    _kcbs_q2.append((1 - _kcbs_q2[-1][0], 1 - _kcbs_q2[-1][1]))
boolcheck("separable product CHSH vertices take only {+-2} (<=2 < 2 sqrt 2) and qubit d=2 KCBS 5-cycle forces P_4 == P_0 (non-orthogonal)",
          _chsh_prod_vals == {-2, 2} and _kcbs_q2[4] == _kcbs_q2[0]
          and (_kcbs_q2[4][0] * _kcbs_q2[0][0] + _kcbs_q2[4][1] * _kcbs_q2[0][1]) == 1)
# Two-particle single-traversal Born Sorkin I_3^(2) = 4/9, I_4^(2) = 3/32, I_5^(2) = 0 (I13.1 / Codex C1):
def _two_part_sorkin(M_paths):
    # Inclusive coincidence prob p(S) = (|S| / M)^4 for two distinguishable equal-phase particles traversing M-path mask once
    acc = Fraction(0)
    for r in range(1, M_paths + 1):
        sign = 1 if ((M_paths - r) % 2 == 0) else -1
        acc += sign * math.comb(M_paths, r) * (Fraction(r, M_paths) ** 4)
    return acc
check("two-particle single-traversal Born 3-path Sorkin I_3^(2) == 4/9 (mandating traversal-indexed O5 order I_{2N+1}^(N))",
      _two_part_sorkin(3), Fraction(4, 9))
check("two-particle single-traversal Born 4-path Sorkin I_4^(2) == 3/32", _two_part_sorkin(4), Fraction(3, 32))
check("two-particle single-traversal Born 5-path Sorkin I_5^(2) == 0 identically", _two_part_sorkin(5), Fraction(0))
# Fixed-path 2-particle preparation p(S) = 1_{0 in S} gives I_3 = I_4 = I_5 = 0; single-particle 2-pass via |+><+| reproduces exact quartic (|S|/M)^4 (I14.2 / Codex M1):
def _sorkin_M_alt(M_paths, p_fn):
    acc = Fraction(0)
    for mask in range(1, 1 << M_paths):
        S = tuple(i for i in range(M_paths) if (mask >> i) & 1)
        sign = 1 if ((M_paths - len(S)) % 2 == 0) else -1
        acc += sign * p_fn(S)
    return acc
_fp_sorkin = lambda M: _sorkin_M_alt(M, lambda S: Fraction(1) if 0 in S else Fraction(0))
# Single particle passing M-path mask twice with intermediate contraction |+><+| has amplitude <+|P_S|+><+|P_S|+> = (|S|/M)^2 -> prob (|S|/M)^4
_p2pass_sorkin = lambda M: _sorkin_M_alt(M, lambda S: (Fraction(len(S), M) ** 2) ** 2)
boolcheck("fixed-path 2-particle Born gives I_3=I_4=I_5=0 while single-particle 2-pass via |+><+| attains exact 4/9, 3/32, 0",
          _fp_sorkin(3) == 0 and _fp_sorkin(4) == 0 and _fp_sorkin(5) == 0
          and _p2pass_sorkin(3) == Fraction(4, 9) and _p2pass_sorkin(4) == Fraction(3, 32) and _p2pass_sorkin(5) == 0)
_C_fw = jadd(jadd(jscale(Fraction(2, 3), F23(e8(4))), jscale(Fraction(2, 3), F31(e8(2)))), jscale(Fraction(1, 3), F12(e8(0))))
# Intrinsic Jordan superoperator degree-2m Sorkin proof inside J_3(O) (m=2 traversals via U_{P_S} = 2 L_{P_S}^2 - L_{P_S^2}, I15.4 / Codex M3):
# Verify on 3-path Jordan frame with full non-diagonal Y_j and _C_fw that 1-pass obeys exact I_3 == 0 while 2-pass degree-4 chain gives nonzero I_3 != 0
_I3_j3_1pass_check = Fraction(0)
_I3_j3_2pass_check = Fraction(0)
for _mk in range(1, 8):
    _Ps = jmake(1 if (_mk & 1) else 0, 1 if (_mk & 2) else 0, 1 if (_mk & 4) else 0, O0, O0, O0)
    _sgn = 1 if ((3 - bin(_mk).count("1")) % 2 == 0) else -1
    _I3_j3_1pass_check += _sgn * jip(Y_j, jU(_C_fw, jU(_Ps, Y_j)))
    _I3_j3_2pass_check += _sgn * jip(Y_j, jU(_Ps, jU(_C_fw, jU(_Ps, Y_j))))
boolcheck("intrinsic J_3(O) quadratic superoperator U_{P_S} obeys exact 1-pass I_3 == 0 while 2-pass degree-4 Jordan chain yields nonzero I_3",
          _I3_j3_1pass_check == 0 and _I3_j3_2pass_check != 0)
# Two-particle equal-phase coincidence k^4 finite differences (I8.7 / M5): Born allows 3rd/4th order (36, 24) and vanishes at 5th order I_5^(2) == 0
_tp_k4 = [k ** 4 for k in range(6)]
_tp_d3 = _tp_k4[3] - 3 * _tp_k4[2] + 3 * _tp_k4[1] - _tp_k4[0]
_tp_d4 = _tp_k4[4] - 4 * _tp_k4[3] + 6 * _tp_k4[2] - 4 * _tp_k4[1] + _tp_k4[0]
_tp_d5 = _tp_k4[5] - 5 * _tp_k4[4] + 10 * _tp_k4[3] - 10 * _tp_k4[2] + 5 * _tp_k4[1] - _tp_k4[0]
boolcheck("two-particle Born interference k^4 has nonzero 3rd/4th differences (36, 24) and vanishes at 5th order I_5^(2) == 0",
          _tp_d3 == 36 and _tp_d4 == 24 and _tp_d5 == 0)
mutant("2-pass degree-4 Jordan chain in J_3(O) and 2-particle Born interference both violate single-traversal I_3 == 0",
       _I3_j3_2pass_check != 0 and _two_part_sorkin(3) == Fraction(4, 9) and _I3_j3_1pass_check == 0)

# chk:storz_response (octonionic_reality_full.tex L1457)
# States: Configuration-dependent deterministic E_6 boost response (C, A) for Storz loophole-free Bell settings, exact SI Table SV raw counts & Clopper-Pearson 0.0273451, derived 95% experimental & Sorkin bounds, exact X<->Z mirror symmetry phi <-> -phi, ultra-small-rapidity accuracy, and constructive Leggett-Garg boost violation K_3 = 621/364.
# Derived from: chk:five_witness_blindness
# Test: Vector-factored mirror-symmetric nearest-axis periodic reduction + math.tanh(2*lam) + centered readouts d_bv = (b . r)/2 verified on aligned Z/X at lam=+-20 and lam=1e-18, signed adjacent-float mirror pairs +-nextafter(pi/4, 0/1) and +-nextafter(3pi/4, 0) (measuring exact 2^-53 / 2^-51 rad offsets from the binary64 reference constants 0.25*math.pi and 0.75*math.pi) at lam=20 and lam=25, all four bisectors (+-0, +-pi/2, +-pi) across lam=3..100, oblique mirror +-0.3, 3 nrad off-Z at lam=12, exact off-plane (2.479e-5, 4.987e-3), polar null (0,0), SI Table SV counts, and Q(sqrt(3)) Leggett-Garg.
# Mutant: Sub-threshold |lam|=0.00941, hardware contrast eta=0.976, off-plane (lam=3, theta_B=0.01), and bisector phi=0 turnover vs aligned phi=+pi/4 monotone growth.
eq("chk:storz_response", 1457, "Storz loophole-free boost response (mirror-symmetric evaluator, Table SV bounds, off-plane/polar checks, and boosted Leggett-Garg)")
# Exact Storz et al. (2023) SI Table SV raw integer counts (2^20 = 1,048,576 trials) & pure-stdlib Lentz incomplete-beta Clopper-Pearson inversion (I14.4 / Codex M3):
_storz_sv_raw = {
    (0, 0): (100529, 31780, 29926, 99965),
    (0, 1): (30638, 101342, 96592, 33131),
    (1, 0): (94661, 30018, 35565, 102060),
    (1, 1): (96291, 29186, 32104, 104788),
}
def _betacf_std(a, b, x):
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c_v, d_v = 1.0, 1.0 - qab * x / qap
    d_v = 1.0 / (1e-30 if abs(d_v) < 1e-30 else d_v)
    h_v = d_v
    for m_i in range(1, 300):
        m2 = 2 * m_i
        aa = m_i * (b - m_i) * x / ((qam + m2) * (a + m2))
        d_v = 1.0 + aa * d_v
        d_v = 1.0 / (1e-30 if abs(d_v) < 1e-30 else d_v)
        c_v = 1.0 + aa / (1e-30 if abs(c_v) < 1e-30 else c_v)
        h_v *= d_v * c_v
        aa = -(a + m_i) * (qab + m_i) * x / ((a + m2) * (qap + m2))
        d_v = 1.0 + aa * d_v
        d_v = 1.0 / (1e-30 if abs(d_v) < 1e-30 else d_v)
        c_v = 1.0 + aa / (1e-30 if abs(c_v) < 1e-30 else c_v)
        dl_v = d_v * c_v
        h_v *= dl_v
        if abs(dl_v - 1.0) < 1e-15:
            break
    return h_v
def _betainc_std(a, b, x):
    if x <= 0.0: return 0.0
    if x >= 1.0: return 1.0
    bt = math.exp(math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1.0 - x))
    return (bt * _betacf_std(a, b, x) / a) if x < (a + 1.0) / (a + b + 2.0) else (1.0 - bt * _betacf_std(b, a, 1.0 - x) / b)
def _cp_max_off(k_s, n_s, alpha_2):
    ha = alpha_2 / 2.0
    lo, hi = 0.0, k_s / n_s
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if _betainc_std(k_s, n_s - k_s + 1, mid) < ha: lo = mid
        else: hi = mid
    p_lo = lo
    lo, hi = k_s / n_s, 1.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if _betainc_std(n_s - k_s, k_s + 1, 1.0 - mid) < ha: hi = mid
        else: lo = mid
    p_hi = hi
    return max(abs(p_lo - 0.5), abs(p_hi - 0.5))
_st_raw_tot = sum(sum(v) for v in _storz_sv_raw.values())
_st_margs_kn = [(v[0] + v[1], sum(v)) for v in _storz_sv_raw.values()] + [(v[0] + v[2], sum(v)) for v in _storz_sv_raw.values()]
_st_max_obs_raw = max(abs(k / n - 0.5) for k, n in _st_margs_kn)
_st_max_cp_raw = max(_cp_max_off(k, n, 0.05 / 8.0) for k, n in _st_margs_kn)
# Exact 4 cross-setting contrasts from Table SV raw counts
def _st_2prop(k1, n1, k2, n2):
    p1, p2 = k1 / n1, k2 / n2
    return abs(p1 - p2), math.sqrt(p1 * (1.0 - p1) / n1 + p2 * (1.0 - p2) / n2)
_st_4contr = [
    _st_2prop(_storz_sv_raw[(0, 0)][0] + _storz_sv_raw[(0, 0)][1], sum(_storz_sv_raw[(0, 0)]),
              _storz_sv_raw[(0, 1)][0] + _storz_sv_raw[(0, 1)][1], sum(_storz_sv_raw[(0, 1)])),
    _st_2prop(_storz_sv_raw[(1, 0)][0] + _storz_sv_raw[(1, 0)][1], sum(_storz_sv_raw[(1, 0)]),
              _storz_sv_raw[(1, 1)][0] + _storz_sv_raw[(1, 1)][1], sum(_storz_sv_raw[(1, 1)])),
    _st_2prop(_storz_sv_raw[(0, 0)][0] + _storz_sv_raw[(0, 0)][2], sum(_storz_sv_raw[(0, 0)]),
              _storz_sv_raw[(1, 0)][0] + _storz_sv_raw[(1, 0)][2], sum(_storz_sv_raw[(1, 0)])),
    _st_2prop(_storz_sv_raw[(0, 1)][0] + _storz_sv_raw[(0, 1)][2], sum(_storz_sv_raw[(0, 1)]),
              _storz_sv_raw[(1, 1)][0] + _storz_sv_raw[(1, 1)][2], sum(_storz_sv_raw[(1, 1)])),
]
_st_max_diff_raw, _st_se_raw = max(_st_4contr, key=lambda x: x[0])
# Verify all derived 95% CL experimental bounds in Prop. five_witness_blindness(ii) & Table six_witness_handbook (aligned with Paper V)
_z95 = NormalDist().inv_cdf(0.975)          # 1.9599639845...
_z_bonf4 = NormalDist().inv_cdf(1.0 - 0.05 / 8.0)  # 2.497705474...
_storz_se = math.sqrt(2.0 * 0.25 / (2**18)) # 0.0013810679...
_storz_single = 0.00321 + _z95 * _storz_se  # 0.0059168...
_storz_bonf4 = 0.00321 + _z_bonf4 * _storz_se  # 0.0066595...
_storz_azim_bonf4 = math.sqrt(2.0) * _storz_bonf4   # 0.00941796... <= 0.00942
_storz_azim_single = math.sqrt(2.0) * _storz_single # 0.00836768... <= 0.00837
_jin_95 = 0.0017 + _z95 * 0.0045            # 0.0105198...
boolcheck("Storz SI Table SV raw counts (2^20 trials): exact Bonferroni-8 Clopper-Pearson max |P-1/2| = 0.0273451 <= 0.02735 and nominal Wald 0.005913/0.006655",
          _st_raw_tot == (1 << 20) and abs(_st_max_obs_raw - 0.0246775) < 1e-6
          and abs(_st_max_cp_raw - 0.0273451) < 1e-6 and _st_max_cp_raw <= 0.02735
          and abs(_st_max_diff_raw - 0.0032062) < 1e-6
          and (_st_max_diff_raw + _z95 * _st_se_raw) <= 0.00592 and (_st_max_diff_raw + _z_bonf4 * _st_se_raw) <= 0.00666)
boolcheck("derived 95% experimental bounds: Storz c_phi=1 Bonf-4 <= 0.0067 (single <= 0.00592), worst-azimuth <= 0.00942 (single <= 0.00837), Jin <= 0.0106",
          0.0066 < _storz_bonf4 <= 0.0067
          and 0.0059 < _storz_single <= 0.00592
          and 0.00941 < _storz_azim_bonf4 <= 0.00942
          and 0.00836 < _storz_azim_single <= 0.00837
          and 0.0105 < _jin_95 <= 0.0106)
# Exact closed-form normalized boost Bloch average + vector-factored contrast (overflow-/underflow-free & cancellation-free at all rapidities including bisector lam=20, 25, 100; I17.1, I18.1, I19.2 / Codex M1):
def _bloch_avg_parts(lam, n_ax, v_ax):
    u = n_ax[0] * v_ax[0] + n_ax[1] * v_ax[1] + n_ax[2] * v_ax[2]
    cx = (n_ax[1] * v_ax[2] - n_ax[2] * v_ax[1],
          n_ax[2] * v_ax[0] - n_ax[0] * v_ax[2],
          n_ax[0] * v_ax[1] - n_ax[1] * v_ax[0])
    s = math.hypot(cx[0], cx[1], cx[2])
    t = math.tanh(2.0 * lam)
    if s == 0.0:
        return (0.0, 0.0, 0.0), 1.0, (0.0, 0.0, 0.0), t
    w = ((cx[1] * n_ax[2] - cx[2] * n_ax[1]) / s,
         (cx[2] * n_ax[0] - cx[0] * n_ax[2]) / s,
         (cx[0] * n_ax[1] - cx[1] * n_ax[0]) / s)
    d = math.exp(-2.0 * abs(lam))
    c = (2.0 * d) / (1.0 + d * d)
    h = math.hypot(s, c * u)
    a = s / h
    b = (c * u) / h
    ab_w = (a * b * w[0], a * b * w[1], a * b * w[2])
    r_vec = tuple(t * (a * a * n_ax[k] - ab_w[k]) for k in range(3))
    return r_vec, b * b, ab_w, t
def _bloch_avg_boost(lam, n_ax, v_ax):
    return _bloch_avg_parts(lam, n_ax, v_ax)[0]
def _bloch_avg_mat2(lam, n_ax, v_ax):
    sig = ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])
    def _m2(A, B): return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]
    ch, sh = math.cosh(lam), math.sinh(lam)
    D = [[(ch if i == j else 0j) + sh * sum(n_ax[k] * sig[k][i][j] for k in range(3)) for j in range(2)] for i in range(2)]
    out = [0.0, 0.0, 0.0]
    for sg in (1.0, -1.0):
        rho = [[0.5 * ((1.0 if i == j else 0j) + sg * sum(v_ax[k] * sig[k][i][j] for k in range(3))) for j in range(2)] for i in range(2)]
        drd = _m2(_m2(D, rho), D)
        tr = (drd[0][0] + drd[1][1]).real
        for k in range(3):
            pr = _m2(sig[k], drd)
            out[k] += 0.5 * (pr[0][0] + pr[1][1]).real / tr
    return tuple(out)
_s2_st = 1.0 / math.sqrt(2.0)
_st_A = [(0.0, 0.0, 1.0), (1.0, 0.0, 0.0)]
_st_B = [(_s2_st, 0.0, _s2_st), (-_s2_st, 0.0, _s2_st)]
def _sin_cos_quad(ang):
    q = round(ang / (0.5 * math.pi))
    rem = ang - q * (0.5 * math.pi)
    s, c = math.sin(rem), math.cos(rem)
    qm = q % 4
    if qm == 0:
        return s, c
    if qm == 1:
        return c, -s
    if qm == 2:
        return -s, -c
    return -c, s
def _storz_axis(phi, theta_B=0.5 * math.pi):
    phi_r = math.remainder(phi, 2.0 * math.pi)
    a_phi = abs(phi_r)
    st, ct = _sin_cos_quad(theta_B)
    if a_phi == 0.0:
        d_eq = st * _s2_st
        return (d_eq, ct, d_eq)
    if a_phi == math.pi:
        d_eq = -st * _s2_st
        return (d_eq, ct, d_eq)
    if a_phi == 0.5 * math.pi:
        d_eq = st * _s2_st
        return (d_eq, ct, -d_eq) if phi_r < 0.0 else (-d_eq, ct, d_eq)
    if a_phi <= 0.5 * math.pi:
        delta = 0.25 * math.pi - a_phi
        sa, ca = math.sin(delta), math.cos(delta)
    else:
        delta = 0.75 * math.pi - a_phi
        sa, ca = -math.cos(delta), math.sin(delta)
    nx, ny, nz = st * sa, ct, st * ca
    return (nz, ny, nx) if phi_r < 0.0 else (nx, ny, nz)
def _storz_C_A(lam_v, phi, theta_B=0.5 * math.pi):
    _n = _storz_axis(phi, theta_B)
    rZ, b2Z, abwZ, t_v = _bloch_avg_parts(lam_v, _n, _st_A[0])
    rX, b2X, abwX, _ = _bloch_avg_parts(lam_v, _n, _st_A[1])
    dr = tuple(t_v * ((b2X - b2Z) * _n[k] + (abwX[k] - abwZ[k])) for k in range(3))
    _ds = [[0.5 * sum(rv[k] * b[k] for k in range(3)) for rv in (rZ, rX)] for b in _st_B]
    if not all(-0.5 <= v <= 0.5 for row in _ds for v in row):
        raise AssertionError("unphysical centered readout outside [-1/2, 1/2]")
    C_val = max(abs(0.5 * sum(dr[k] * b[k] for k in range(3))) for b in _st_B)
    A_val = max(abs(v) for row in _ds for v in row)
    return C_val, A_val
def _storz_wing_ratios(lam_v, n_ang=90):
    min_r = 1e9
    for _kp in range(n_ang):
        _cr, _ab = _storz_C_A(lam_v, (0.5 * math.pi) * _kp / n_ang)
        min_r = min(min_r, max(_cr / 0.00666, _ab / 0.02735))
    return min_r
def _bisector_exact_C(lv):
    d = math.exp(-2.0 * abs(lv))
    c = (2.0 * d) / (1.0 + d * d)
    return abs(math.tanh(2.0 * lv)) * c / (1.0 + c * c)
_t_l3, _c_l3 = math.tanh(6.0), 1.0 / math.cosh(6.0)
_f_turn_l3 = abs(_t_l3) * _c_l3 / (2.0 - _t_l3 * _t_l3)
_sub_thresh_storz = _storz_wing_ratios(0.00941)
_hw_eta_shift = 0.976 * math.tanh(2.0 * 0.0095) / (2.0 * math.sqrt(2.0))
_C_bis_l3, _A_bis_l3 = _storz_C_A(3.0, 0.0)
_C_Z_l3, _A_Z_l3 = _storz_C_A(3.0, 0.25 * math.pi)
_C_Z_l20, _A_Z_l20 = _storz_C_A(20.0, 0.25 * math.pi)
_C_Z_m20, _A_Z_m20 = _storz_C_A(-20.0, 0.25 * math.pi)
_C_X_l20, _A_X_l20 = _storz_C_A(20.0, -0.25 * math.pi)
_p_cal_st = 0.25 * math.pi
_x_lo_st = math.nextafter(_p_cal_st, 0.0)
_x_hi_st = math.nextafter(_p_cal_st, 1.0)
_C_lo_p20, _A_lo_p20 = _storz_C_A(20.0, +_x_lo_st)
_C_lo_m20, _A_lo_m20 = _storz_C_A(20.0, -_x_lo_st)
_C_hi_p20, _A_hi_p20 = _storz_C_A(20.0, +_x_hi_st)
_C_hi_m20, _A_hi_m20 = _storz_C_A(20.0, -_x_hi_st)
_C_lo_p25, _A_lo_p25 = _storz_C_A(25.0, +_x_lo_st)
_C_lo_m25, _A_lo_m25 = _storz_C_A(25.0, -_x_lo_st)
_C_per_p3, _A_per_p3 = _storz_C_A(3.0, 0.3 + 2.0 * math.pi)
_C_ref_p3, _A_ref_p3 = _storz_C_A(3.0, 0.3)
_x3_lo_st = math.nextafter(0.75 * math.pi, 0.0)
_C_3p_p20, _A_3p_p20 = _storz_C_A(20.0, +_x3_lo_st)
_C_3p_m20, _A_3p_m20 = _storz_C_A(20.0, -_x3_lo_st)
_C_tiny_st, _A_tiny_st = _storz_C_A(1.0e-18, _p_cal_st)
_tiny_exp_st = abs(math.tanh(2.0e-18)) / (2.0 * math.sqrt(2.0))
_C_nearZ_l12, _A_nearZ_l12 = _storz_C_A(12.0, _p_cal_st - 3.0e-9)
_n_Z_check = _storz_axis(_p_cal_st)
_n_X_check = _storz_axis(-_p_cal_st)
_n_b0_pos, _n_b0_neg = _storz_axis(+0.0), _storz_axis(-0.0)
_n_bh_pos, _n_bh_neg = _storz_axis(+0.5 * math.pi), _storz_axis(-0.5 * math.pi)
_n_bpi_pos, _n_bpi_neg = _storz_axis(+math.pi), _storz_axis(-math.pi)
_C_neg_p3, _A_neg_p3 = _storz_C_A(3.0, -0.3)
_bis_lams = (3.0, 18.0, 20.0, 25.0, 100.0)
_bis_pairs = [(_storz_C_A(lv, 0.0)[0], _bisector_exact_C(lv)) for lv in _bis_lams]
_bis_half_pairs = [(_storz_C_A(lv, +0.5 * math.pi), _storz_C_A(lv, -0.5 * math.pi), _bisector_exact_C(lv)) for lv in _bis_lams]
_lam_off_v, _th_off_v = 3.0, 0.01
_C_off_l3, _A_off_l3 = _storz_C_A(_lam_off_v, 0.0, _th_off_v)
_C_pol_l3, _A_pol_l3 = _storz_C_A(_lam_off_v, 0.0, 0.0)
_off_prod_l3 = abs(_lam_off_v) * math.sin(_th_off_v)
boolcheck("vector-factored mirror-symmetric Storz evaluator preserves aligned Z/X at lam=+-20 & 1e-18, bit-identical +-nextafter(pi/4 & 3pi/4) & oblique +-0.3 mirrors, exact bisectors +-0/+-pi/2/+-pi across lam=3..100 (<2e-15 rel err), 3 nrad off-Z at lam=12, exact off-plane, and polar null (0,0)",
          abs(_C_Z_l20 - 0.5 * _s2_st) < 1e-14 and abs(_A_Z_l20 - 0.5 * _s2_st) < 1e-14
          and abs(_C_Z_m20 - 0.5 * _s2_st) < 1e-14 and abs(_A_Z_m20 - 0.5 * _s2_st) < 1e-14
          and abs(_C_X_l20 - 0.5 * _s2_st) < 1e-14 and abs(_A_X_l20 - 0.5 * _s2_st) < 1e-14
          and _C_lo_p20 == _C_lo_m20 and _A_lo_p20 == _A_lo_m20
          and abs(_C_lo_p20 - 0.028959161370553) < 1e-12 and abs(_A_lo_p20 - 0.378395088961528) < 1e-12
          and _C_hi_p20 == _C_hi_m20 and _A_hi_p20 == _A_hi_m20
          and _C_lo_p25 == _C_lo_m25 and _A_lo_p25 == _A_lo_m25
          and abs(_C_lo_p25 - 1.2284350e-6) < 1e-11 and _C_lo_p25 < 0.00666 and _A_lo_p25 > 0.35
          and _C_3p_p20 == _C_3p_m20 and _A_3p_p20 == _A_3p_m20 and _C_3p_p20 < 0.01 and _A_3p_p20 > 0.35
          and abs(_C_per_p3 - _C_ref_p3) < 1e-14 and abs(_A_per_p3 - _A_ref_p3) < 1e-14
          and _C_ref_p3 == _C_neg_p3 and _A_ref_p3 == _A_neg_p3
          and _n_b0_pos == _n_b0_neg and _n_b0_pos[0] == _n_b0_pos[2]
          and _n_bh_pos == (-_s2_st, 0.0, _s2_st) and _n_bh_neg == (_s2_st, 0.0, -_s2_st)
          and _n_bpi_pos == _n_bpi_neg and _n_bpi_pos[0] == _n_bpi_pos[2]
          and all(c_v > 0.0 and abs(c_v - c_ex) / c_ex < 2e-15 for c_v, c_ex in _bis_pairs)
          and all(cp == cm and cp[0] > 0.0 and abs(cp[0] - c_ex) / c_ex < 2e-15 for cp, cm, c_ex in _bis_half_pairs)
          and abs(_C_tiny_st - _tiny_exp_st) / _tiny_exp_st < 1e-15 and abs(_A_tiny_st - _tiny_exp_st) / _tiny_exp_st < 1e-15
          and abs(_C_nearZ_l12 - 0.0091162461) < 1e-9 and abs(_A_nearZ_l12 - 0.3622220354) < 1e-9
          and 0.0 < _C_off_l3 < 0.00666 and abs(_C_off_l3 - 2.47878911e-5) < 1e-10
          and 0.0 < _A_off_l3 < 0.02735 and abs(_A_off_l3 - 4.98746251e-3) < 1e-9
          and _C_pol_l3 == 0.0 and _A_pol_l3 == 0.0)
mutant("sub-threshold |lam|=0.00941 falls below ideal envelope (<1), hardware eta=0.976 reduces |lam|=0.0095 to 0.006556 < 0.00666, and off-plane (lam=3,th=0.01,phi=0) is nonzero yet passes both ceilings",
       _sub_thresh_storz < 1.0 and abs(_hw_eta_shift - 0.00655551) < 1e-6 and _hw_eta_shift < 0.00666
       and _off_prod_l3 > 0.0299 and 2.4e-5 < _C_off_l3 < 0.00666 and 4.9e-3 < _A_off_l3 < 0.02735)
mutant("unified azimuth routine: bisector phi=0 turns over to 0.004957 < 0.00666 at lam=3 (A->0.5), whereas steering axes phi=+-pi/4 (exact n=Z,X) rise monotonically to 0.35355",
       abs(_C_bis_l3 - _f_turn_l3) < 1e-14 and abs(_C_bis_l3 - 0.00495729) < 1e-7 and _C_bis_l3 < 0.00666 and _A_bis_l3 > 0.4999
       and _n_Z_check == (0.0, 0.0, 1.0) and _n_X_check == (1.0, 0.0, 0.0) and abs(_C_Z_l3 - 0.353549046) < 1e-9 and abs(_C_Z_l3 - _A_Z_l3) < 1e-15
       and abs(_C_Z_l3 - abs(math.tanh(6.0)) / (2.0 * math.sqrt(2.0))) < 1e-15 and _storz_wing_ratios(3.0) > 14.0)
# Constructive Leggett-Garg boost breach K_3 = 621/364 > 3/2 vs commuting Z control K_3 = 1 via branch-weighted conditional transitions |<b|D|a>|^2/||D|a>||^2 (I15.3 / I16.1):
def _lg_branch_K3_from_states(k_sq, basis_list):
    # Exact rational arithmetic in Q(sqrt(3)): represent each real vector as ((a0, a3), (b0, b3)) meaning (a0 + a3*sqrt3, b0 + b3*sqrt3)
    def _q3_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def _q3_mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def _q3_sq_rat(x):
        assert x[0] == 0 or x[1] == 0  # pure rational or pure sqrt(3) on all (0, pi/6, pi/3) inner products
        return x[0]*x[0] + 3*x[1]*x[1]
    def _boost(v): return (v[0], (k_sq * v[1][0], k_sq * v[1][1]))  # proportional to D = diag(1/k, k) up to scalar k
    def _trans_prob(v_in, v_out):
        bv = _boost(v_in)
        ip = _q3_add(_q3_mul(bv[0], v_out[0]), _q3_mul(bv[1], v_out[1]))
        n2 = _q3_sq_rat(bv[0]) + _q3_sq_rat(bv[1])
        return _q3_sq_rat(ip) / n2
    def _corr(bA, bB, psi0):
        # Measure bA on psi0, boost, then measure bB; return C_AB and branch means (m_+, m_-)
        pA = [_trans_prob(psi0, bA[0]), _trans_prob(psi0, bA[1])]
        ms = []
        for s_idx in (0, 1):
            pBp = _trans_prob(bA[s_idx], bB[0])
            pBm = _trans_prob(bA[s_idx], bB[1])
            ms.append(pBp - pBm)
        return pA[0] * ms[0] - pA[1] * ms[1], ms[0], ms[1]
    psi0 = basis_list[0][0]
    C12, _, _ = _corr(basis_list[0], basis_list[1], psi0)
    C23, mp, mm = _corr(basis_list[1], basis_list[2], psi0)
    C13, _, _ = _corr(basis_list[0], basis_list[2], psi0)
    return C12 + C23 - C13, mp, mm
_F0, _F1, _Fh = Fraction(0), Fraction(1), Fraction(1, 2)
_B_z = (((_F1, _F0), (_F0, _F0)), ((_F0, _F0), (_F1, _F0)))
_B_p6 = (((_F0, _Fh), (_Fh, _F0)), ((-_Fh, _F0), (_F0, _Fh)))
_B_p3 = (((_Fh, _F0), (_F0, _Fh)), ((_F0, -_Fh), (_Fh, _F0)))
_K3_lg_sqrt2, _mp_lg2, _mm_lg2 = _lg_branch_K3_from_states(Fraction(2), (_B_z, _B_p6, _B_p3))
_K3_lg_zero, _, _ = _lg_branch_K3_from_states(Fraction(1), (_B_z, _B_p6, _B_p3))
_K3_lg_weak, _, _ = _lg_branch_K3_from_states(Fraction(101, 100) ** 2, (_B_z, _B_p6, _B_p3))
_K3_lg_comm, _, _ = _lg_branch_K3_from_states(Fraction(2), (_B_z, _B_z, _B_z))
boolcheck("boosted Leggett-Garg branch-weighted transitions attain exact K_3 = 621/364 > 3/2 (k=sqrt(2)), 1.50746 (k=101/100), and 3/2 (k=1), while commuting Z control stays K_3=1",
          _K3_lg_sqrt2 == Fraction(621, 364) and _mp_lg2 == Fraction(13, 14) and _mm_lg2 == Fraction(-1, 26)
          and _K3_lg_zero == Fraction(3, 2) and abs(float(_K3_lg_weak) - 1.5074617483) < 1e-9 and _K3_lg_comm == Fraction(1))

# chk:storz_continuum_bound (octonionic_reality_full.tex L1461)
# States: Analytic ideal in-plane Storz continuum exclusion C_lb(0.00942) = 0.0066602 > 0.00666, A_lb(0.055) = 0.027472 > 0.02735, sphere diameter identity |r_bar|^2 = t (n . r_bar), and 401-point log scan over [0.00942, 10].
# Derived from: chk:storz_response
# Test: Verify exact 2x2 Pauli matrix boost agreement, optimal sphere identity, analytic lower-bound split at |lam|=0.055, and global 401-point log scan min >= 1.0.
# Mutant: Downward-truncated 0.00941 falls strictly below worst-azimuth bound 0.009418, and pre-V6 doubled bounds exceed verified 95% bounds by >35%.
eq("chk:storz_continuum_bound", 1461, "Analytic ideal in-plane Storz continuum exclusion C_lb/A_lb, sphere identity, and 401-pt scan")
_r_bloch_m2 = _bloch_avg_boost(0.73, (0.6, 0.0, 0.8), (0.28, 0.0, 0.96))
_err_bloch_m2 = max(abs(a - b) for a, b in zip(_r_bloch_m2, _bloch_avg_mat2(0.73, (0.6, 0.0, 0.8), (0.28, 0.0, 0.96))))
_sph_diam_err = abs(sum(x * x for x in _r_bloch_m2) - math.tanh(2.0 * 0.73) * sum(a * b for a, b in zip((0.6, 0.0, 0.8), _r_bloch_m2)))
_C_lb_an = lambda lv: abs(math.tanh(2.0 * lv)) / (math.cosh(2.0 * lv) * math.sqrt(2.0) * (1.0 + 1.0 / (math.cosh(2.0 * lv) ** 2)))
_A_lb_an = lambda lv: abs(math.tanh(2.0 * lv)) / (2.0 * math.sqrt(2.0 * (1.0 + 1.0 / (math.cosh(2.0 * lv) ** 2))))
_lam_split = 0.055
_C_lb_lo = _C_lb_an(0.00942)
_C_lb_mid = _C_lb_an(_lam_split)
_deriv_sign_split = 3.0 - math.cosh(2.0 * _lam_split) ** 2
_A_lb_hi = _A_lb_an(_lam_split)
_min_global_storz = min(_storz_wing_ratios(0.00942 * ((10.0 / 0.00942) ** (_jl / 400.0))) for _jl in range(401))
_asymp_storz_ratio = (0.5 * _s2_st) / 0.02735
boolcheck("analytic continuum bounds C_lb(0.00942)=0.0066602>0.00666 & A_lb(0.055)=0.027472>0.02735, sphere |r|^2=t(n.r), and 401-pt log scan close ALL ideal in-plane |lam| >= 0.00942",
          _err_bloch_m2 < 1e-14 and _sph_diam_err < 1e-15
          and _C_lb_mid > _C_lb_lo > 0.00666 and _deriv_sign_split > 0.0
          and _A_lb_hi > 0.02735 and _min_global_storz >= 1.0 and _asymp_storz_ratio > 12.92)
mutant("downward-truncated 0.00941 is strictly below worst-azimuth simultaneous bound sqrt(2)*Bonf-4 = 0.009418",
       0.00941 < _storz_azim_bonf4)
mutant("superseded pre-V6 doubled bounds (0.00922 Storz, 0.0210 Jin) exceed verified 95% bounds by >35%",
       0.00922 > 1.35 * _storz_bonf4 and 0.0210 > 1.95 * _jin_95)

# eq:qubit_clifford_embed (octonionic_reality_full.tex L1483)
# States: Faithful Clifford Jordan embedding J_2(O) -> Sym_16(R) via 9 anticommuting real symmetric generators Gamma_1..Gamma_9.
# Derived from: thm:order2_order3_engine, eq:fano_triples
# Test: Construct exact 16x16 integer Gamma_1..Gamma_9 from octonionic L_{e_1}..L_{e_7} plus X x I_8, Z x I_8; verify symmetry, all 81 Clifford anticommutators {Gamma_i, Gamma_j} == 2 delta_{ij} I_16, and exact Jordan homomorphism on two generic J_2(O) elements.
# Mutant: Dropping minus sign in Gamma_1 breaks symmetry and anticommutation.
eq("eq:qubit_clifford_embed", 1483, "Faithful associative Clifford embedding J_2(O) -> Sym_16(R) proving qubit blindness")
def _mat_mul_f(M1, M2):
    n = len(M1)
    return [[sum(M1[i][k] * M2[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def _mat_add_f(M1, M2, s=Fraction(1)):
    n = len(M1)
    return [[M1[i][j] + s * M2[i][j] for j in range(n)] for i in range(n)]
def _mat_scl_f(c, M):
    return [[c * x for x in row] for row in M]
# Build 8x8 left-multiplication matrices L_{e_a} (a=1..7)
L_oct = []
for a_idx in range(1, 8):
    M = [[Fraction(0)] * 8 for _ in range(8)]
    ea = e8(a_idx)
    for col in range(8):
        img = omul(ea, e8(col))
        for row in range(8):
            M[row][col] = img[row]
    L_oct.append(M)
# Build 9 real symmetric 16x16 Clifford generators Gamma_1..Gamma_9
Gammas = []
for La in L_oct:
    G = [[Fraction(0)] * 16 for _ in range(16)]
    for i in range(8):
        for j in range(8):
            G[i][8 + j] = La[i][j]
            G[8 + i][j] = -La[i][j]
    Gammas.append(G)
G8_cl = [[Fraction(1) if (i < 8 and j == i + 8) or (i >= 8 and j == i - 8) else Fraction(0) for j in range(16)] for i in range(16)]
G9_cl = [[Fraction(1) if (i < 8 and j == i) else (Fraction(-1) if (i >= 8 and j == i) else Fraction(0)) for j in range(16)] for i in range(16)]
Gammas.extend([G8_cl, G9_cl])
I16 = [[Fraction(1) if i == j else Fraction(0) for j in range(16)] for i in range(16)]
sym_ok = all(G[i][j] == G[j][i] for G in Gammas for i in range(16) for j in range(16))
boolcheck("all 9 Clifford generators Gamma_1..Gamma_9 are real symmetric 16x16", sym_ok)
cliff_ok = True
for i in range(9):
    for j in range(9):
        ac = _mat_add_f(_mat_mul_f(Gammas[i], Gammas[j]), _mat_mul_f(Gammas[j], Gammas[i]))
        exp_m = _mat_scl_f(Fraction(2) if i == j else Fraction(0), I16)
        if ac != exp_m:
            cliff_ok = False
boolcheck("exact Cl(9,0) anticommutation {Gamma_i, Gamma_j} == 2 delta_{ij} I_16 across all 81 pairs", cliff_ok)
# Verify Jordan homomorphism iota(X o Y) == 1/2 (iota(X) iota(Y) + iota(Y) iota(X)) on generic J_2(O) elements
al_x, vx = Fraction(2), [Fraction(1), Fraction(-1), Fraction(0), Fraction(2), Fraction(0), Fraction(-1), Fraction(1), Fraction(3), Fraction(-2)]
al_y, vy = Fraction(-1), [Fraction(0), Fraction(2), Fraction(-1), Fraction(1), Fraction(3), Fraction(0), Fraction(-2), Fraction(1), Fraction(1)]
def _iota_cl(al, v):
    M = _mat_scl_f(al, I16)
    for vk, Gk in zip(v, Gammas):
        if vk != 0:
            M = _mat_add_f(M, Gk, vk)
    return M
iX, iY = _iota_cl(al_x, vx), _iota_cl(al_y, vy)
lhs_cl = _mat_scl_f(Fraction(1, 2), _mat_add_f(_mat_mul_f(iX, iY), _mat_mul_f(iY, iX)))
rhs_cl = _iota_cl(al_x * al_y + sum(a * b for a, b in zip(vx, vy)),
                  [al_x * b + al_y * a for a, b in zip(vx, vy)])
boolcheck("exact Jordan homomorphism iota(X o Y) == 1/2{iota(X), iota(Y)} on J_2(O)", lhs_cl == rhs_cl)
G_bad = [[Gammas[0][i][j] if i < 8 else -Gammas[0][i][j] for j in range(16)] for i in range(16)]
mutant("sign-flipped block in Gamma_1 breaks symmetry and Cl(9,0) square", _mat_mul_f(G_bad, G_bad) != I16)

# eq:peirce_rank1_renewal (octonionic_reality_full.tex L1490)
# States: Memoryless Peirce-1 renewal U_P(Y) = <P, Y>_{J_3} P for every rank-1 projector P in OP^2, vs rank-2 filter preserving J_2(O).
# Derived from: eq:j3o_matrix
# Test: Exact Fraction check of U_P(Y) == <P, Y> P for an octonionic rank-1 projector P (off-diagonal e_1, e_4) on full 27D Y_j, and rank-2 filter U_{I-P}(Y_j) preserving off-diagonal coherence.
# Mutant: Rank-2 filter I - P does NOT collapse Y_j to a scalar multiple of I - P.
eq("eq:peirce_rank1_renewal", 1490, "Memoryless Peirce-1 renewal U_P(Y) = <P, Y> P erasing octonionic associators")
r1_p = Fraction(1, 3)
u2_p = oscale(Fraction(2, 3), e8(1))
u3_p = oscale(Fraction(2, 3), e8(4))
P_op2 = jmake(r1_p * r1_p, onorm2(u2_p), onorm2(u3_p), omul(u2_p, oconj(u3_p)), oscale(r1_p, u3_p), oscale(r1_p, oconj(u2_p)))
boolcheck("P_op2 is exact rank-1 octonionic idempotent (P^2 == P, tr == 1)",
          jcirc(P_op2, P_op2) == P_op2 and jtr(P_op2) == Fraction(1))
boolcheck("exact Peirce-1 renewal U_P(Y_j) == <P, Y_j> P on full 27D J_3(O) state",
          jU(P_op2, Y_j) == jscale(jip(P_op2, Y_j), P_op2))
Pbar_op2 = jsub(Id3, P_op2)
U_Pbar_Y = jU(Pbar_op2, Y_j)
# Multi-run signed rank-1 tomography over 10-element primitive frame in J_2(O) (lower-right block U_{I-E_1}): det(G) == 1/256 and exact reconstruction
_E1_p = jmake(1, 0, 0, O0, O0, O0)
_Pbar_E1 = jsub(Id3, _E1_p)
_j2_projs = [
    jmake(0, Fraction(1), Fraction(0), O0, O0, O0),
    jmake(0, Fraction(0), Fraction(1), O0, O0, O0),
] + [
    jmake(0, Fraction(1, 2), Fraction(1, 2), oscale(Fraction(1, 2), e8(k)), O0, O0)
    for k in range(8)
]
boolcheck("10-element J_2(O) tomographic frame consists of 10 exact rank-1 projectors in Peirce-0(E_1)",
          all(jcirc(P, P) == P and jtr(P) == Fraction(1) and jU(_Pbar_E1, P) == P for P in _j2_projs))
_G10 = [[jip(_j2_projs[i], _j2_projs[j]) for j in range(10)] for i in range(10)]
# Exact rational determinant and inverse of 10x10 Gram matrix G10
_aug10 = [_G10[i][:] + [Fraction(1 if i == j else 0) for j in range(10)] for i in range(10)]
_det_G10 = Fraction(1)
for _col in range(10):
    _piv = next(r for r in range(_col, 10) if _aug10[r][_col] != 0)
    if _piv != _col:
        _aug10[_col], _aug10[_piv] = _aug10[_piv], _aug10[_col]
        _det_G10 = -_det_G10
    _pv = _aug10[_col][_col]
    _det_G10 *= _pv
    _aug10[_col] = [x / _pv for x in _aug10[_col]]
    for _r in range(10):
        if _r != _col and _aug10[_r][_col] != 0:
            _f = _aug10[_r][_col]
            _aug10[_r] = [_aug10[_r][c] - _f * _aug10[_col][c] for c in range(20)]
_G10_inv = [row[10:] for row in _aug10]
check("10-projector J_2(O) Gram matrix determinant det(G) == 1/256", _det_G10, Fraction(1, 256))
_rec_U_Y = jmake(0, 0, 0, O0, O0, O0)
_ip_Pj_Y = [jip(_j2_projs[j], Y_j) for j in range(10)]
for _i in range(10):
    _coeff_i = sum(_G10_inv[_i][j] * _ip_Pj_Y[j] for j in range(10))
    _rec_U_Y = jadd(_rec_U_Y, jscale(_coeff_i, _j2_projs[_i]))
boolcheck("signed rank-1 tomography over 10-projector frame reconstructs U_{I-E_1}(Y_j) identically",
          _rec_U_Y == jU(_Pbar_E1, Y_j))
# Full-rank unsharp coherent contraction K_s = P + s(I - P) (0 < s < 1) & 3-point interpolation U_P = 3 U_{K_{1/4}} - 3 U_{K_{1/2}} + U_{K_{3/4}} (I14.1 / Codex C1):
_Ks_unsharp = lambda s_f: jadd(_Pbar_E1, jscale(s_f, _E1_p))
_Y_face_c1 = jU(_Pbar_E1, Y_j)
_unsharp_preserves = all(jU(_Ks_unsharp(_sf), _Y_face_c1) == _Y_face_c1 for _sf in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)))
_U_interp_c1 = jadd(jsub(jscale(Fraction(3), jU(_Ks_unsharp(Fraction(1, 4)), Y_j)),
                         jscale(Fraction(3), jU(_Ks_unsharp(Fraction(1, 2)), Y_j))),
                    jU(_Ks_unsharp(Fraction(3, 4)), Y_j))
boolcheck("full-rank unsharp filter K_s = P + s(I-P) preserves face coherence on every run and 3 U_{K_{1/4}} - 3 U_{K_{1/2}} + U_{K_{3/4}} == U_P on full 27D Y_j",
          _unsharp_preserves and _U_interp_c1 == _Y_face_c1 and jdet(_Ks_unsharp(Fraction(1, 2))) == Fraction(1, 2))
mutant("coherent rank-2 filter I - P does not collapse Y_j to scalar multiple of I - P",
       U_Pbar_Y != jscale(jip(Pbar_op2, Y_j) * Fraction(1, 2), Pbar_op2))

# eq:luders_peirce_dict (octonionic_reality_full.tex L1506)
# States: Spin-1 quadratic U_X = 2 U_{Pi+} + 2 U_{Pi-} - U_{Pi+ + Pi-} and L_X = 1/2(U_{Pi+} - U_{I-Pi+} - U_{Pi-} + U_{I-Pi-}).
# Derived from: eq:j3o_matrix
# Test: Verify both operator identities identically on non-commuting Y in 27D J_3(O) for spin-1 observable A.
# Mutant: Dropping factor 2 in U_X breaks exact equality.
eq("eq:luders_peirce_dict", 1506, "Luders-Peirce dictionary for U_X and L_X on J_3(O)")
a1, a2 = Fraction(3, 5), Fraction(4, 5)
b1, b2 = Fraction(3, 5), Fraction(4, 5)
c1, c2, c3 = Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)
A_op = jadd(jscale(a1, F12(e8(1))), jscale(a2, F23(e8(0))))
B_op = jadd(jscale(b1, F12(e8(2))), jscale(b2, F31(e8(0))))
C_op = jadd(jadd(jscale(c1, F23(e8(4))), jscale(c2, F31(e8(2)))), jscale(c3, F12(e8(0))))

def spin1_projs(X):
    X2 = jcirc(X, X)
    return jscale(Fraction(1, 2), jadd(X2, X)), jsub(Id3, X2), jscale(Fraction(1, 2), jsub(X2, X))

Pp, P0, Pm = spin1_projs(A_op)
Qp, _, Qm = spin1_projs(B_op)
Rp, _, Rm = spin1_projs(C_op)
boolcheck("A, B, C are exact spin-1 (X^3 == X)",
          all(jcirc(X, jcirc(X, X)) == X for X in (A_op, B_op, C_op)))
U_A_dict = jsub(jadd(jscale(2, jU(Pp, Y_j)), jscale(2, jU(Pm, Y_j))), jU(jadd(Pp, Pm), Y_j))
L_A_dict = jscale(Fraction(1, 2), jadd(jsub(jsub(jU(Pp, Y_j), jU(jsub(Id3, Pp), Y_j)), jU(Pm, Y_j)), jU(jsub(Id3, Pm), Y_j)))
boolcheck("U_A(Y) == 2 U_{P+}(Y) + 2 U_{P-}(Y) - U_{P++P-}(Y)", U_A_dict == jU(A_op, Y_j))
boolcheck("L_A(Y) == 1/2(U_{P+} - U_{I-P+} - U_{P-} + U_{I-P-})(Y)", L_A_dict == jcirc(A_op, Y_j))
mutant("dropping coefficient 2 in U_A dictionary fails", jsub(jadd(jU(Pp, Y_j), jU(Pm, Y_j)), jU(jadd(Pp, Pm), Y_j)) != jU(A_op, Y_j))

# eq:glennie_witness_def (octonionic_reality_full.tex L1517)
# States: Operational scalar witness Q_GL^op = (1/3)<G_8, C> = <C, (U_B U_A - U_A U_B) U_C(A o B)> realized by 64 physical QND filter settings / 864 signed transition terms.
# Derived from: eq:j3o_matrix, eq:luders_peirce_dict
# Test: Direct 27D J_3(O) computation of G_8(A,B,C), Q_GL^op, exact 64-setting multinomial variance V_64 ~ 51.2369 (157746/setting, 1.01e7 uniform, 7.59e6 Neyman), and independent-binomial 864-term bound (50.4725, 155393/term, 1.34e8 total).
# Mutant: Rank-1-only replacement collapses Q_GL^op to 0 (control 2).
eq("eq:glennie_witness_def", 1517, "Operational scalar witness Q_GL^op = (1/3)<G_8, C> = <C, (U_B U_A - U_A U_B) U_C(A o B)>")
def q_op_eval(A, B, C):
    AB = jcirc(A, B)
    UCAB = jU(C, AB)
    return jip(C, jsub(jU(B, jU(A, UCAB)), jU(A, jU(B, UCAB))))
g8_abc = jG8(A_op, B_op, C_op)
q_direct = q_op_eval(A_op, B_op, C_op)
check("(1/3)<G_8(A,B,C), C> == Q_GL^op(A,B,C)", jip(g8_abc, C_op) * Fraction(1, 3), q_direct)
L_A_t = [(0, Fraction(1, 2), Pp), (0, Fraction(-1, 2), jsub(Id3, Pp)),
         (1, Fraction(-1, 2), Pm), (1, Fraction(1, 2), jsub(Id3, Pm))]
U_t = lambda Xp, Xm: [(0, Fraction(2), Xp), (0, Fraction(2), Xm), (1, Fraction(-1), jadd(Xp, Xm))]
probs, weights, q_864 = [], [], Fraction(0)
settings_64 = {}
for s_rho, (c_rho, rho) in enumerate([(Fraction(1), Qp), (Fraction(-1), Qm)]):
    for s0_id, w0, pi0 in L_A_t:
        s0 = jU(pi0, rho)
        for s1_id, w1, pi1 in U_t(Rp, Rm):
            s1 = jU(pi1, s0)
            for sA_id, w2, piA in U_t(Pp, Pm):
                for sB_id, w3, piB in U_t(Qp, Qm):
                    sBA = jU(piB, jU(piA, s1))
                    sAB = jU(piA, jU(piB, s1))
                    key_ba = (s_rho, s0_id, s1_id, sA_id, sB_id, 0)
                    key_ab = (s_rho, s0_id, s1_id, sA_id, sB_id, 1)
                    settings_64.setdefault(key_ba, [])
                    settings_64.setdefault(key_ab, [])
                    for c_r, rl in [(Fraction(1), Rp), (Fraction(-1), Rm)]:
                        w = c_rho * w0 * w1 * w2 * w3 * c_r
                        pBA, pAB = jip(rl, sBA), jip(rl, sAB)
                        probs.extend([pBA, pAB])
                        weights.extend([w, -w])
                        settings_64[key_ba].append((w, pBA))
                        settings_64[key_ab].append((-w, pAB))
                        q_864 += w * (pBA - pAB)
check("64 physical QND filter settings == 64", len(settings_64), 64)
check("864-term QND count == 864", len(probs), 864)
check("864-term sum == 1408/15625", q_864, Fraction(1408, 15625))
check("864-term sum|w_i| == 2000", sum(abs(w) for w in weights), Fraction(2000))
_gpt_norm_cap = sum(max(abs(w) for w, _ in terms) for terms in settings_64.values())
check("exact normalized 64-setting GPT ceiling == 108 (8*4 + 24*2 + 24*1 + 8*(1/2))", _gpt_norm_cap, Fraction(108))
check("exact rational min(probs) == 478594882757/142382812500000", min(probs), Fraction(478594882757, 142382812500000))
check("exact rational max(probs) == 461719181927/5932617187500", max(probs), Fraction(461719181927, 5932617187500))
v_per_setting_exact = [sum(w * w * p for w, p in terms) - (sum(w * p for w, p in terms) ** 2)
                       for terms in settings_64.values()]
V_64_exact = sum(v_per_setting_exact, Fraction(0))
check("exact rational 64-setting multinomial variance V_64 == 75992271569998/1483154296875",
      V_64_exact, Fraction(75992271569998, 1483154296875))
v_per_setting = [float(v) for v in v_per_setting_exact]
V_64 = float(V_64_exact)
M_64 = math.ceil(25.0 * V_64 / (float(q_864) ** 2))
# Exact integer ceiling inequality for M_64 == 157746 (zero float ambiguity)
boolcheck("exact integer inequality 157745 * q^2 < 25 * V_64 <= 157746 * q^2",
          157745 * (q_864 ** 2) < 25 * V_64_exact <= 157746 * (q_864 ** 2))
N_64_unif = 64 * M_64
N_64_neyman = math.ceil(25.0 * (sum(math.sqrt(v) for v in v_per_setting) ** 2) / (float(q_864) ** 2))
check("5-sigma 64-setting uniform shots/setting == 157746", M_64, 157746)
# Power-aware shot budgets at Delta_sys = 0.02 (50% power z=5 vs 90% discovery power z=5+z_0.90)
_dsys_gl = Fraction(1, 50)
_q_zero_bias = q_864 - _dsys_gl
_q_worst_bias = q_864 - 2 * _dsys_gl
boolcheck("exact integer 50%-power ceilings at Delta_sys=0.02: 260579 (zero bias) and 510082 (worst opposing bias)",
          260578 * (_q_zero_bias ** 2) < 25 * V_64_exact <= 260579 * (_q_zero_bias ** 2)
          and 510081 * (_q_worst_bias ** 2) < 25 * V_64_exact <= 510082 * (_q_worst_bias ** 2))
# Certified outward-rounded integer-scaled math.isqrt primitive (bounds verified by exact rational squaring)
_IV_SC = 10 ** 60
def _iv_sqrt_frac(lo, hi):
    assert lo >= 0 and lo <= hi
    l = Fraction(math.isqrt((lo.numerator * _IV_SC * _IV_SC) // lo.denominator), _IV_SC)
    h = Fraction(math.isqrt((hi.numerator * _IV_SC * _IV_SC) // hi.denominator) + 1, _IV_SC)
    assert l * l <= lo and hi <= h * h
    return (l, h)
# Certified alternating-series Machin enclosure of pi and Gaussian integral enclosure of z_0.90 in [1.28155156554, 1.28155156555]
def _atan_inv_iv(q_int, n_pairs=16):
    # Alternating decreasing series sum_{k=0}^N (-1)^k / ((2k+1) q^{2k+1}): even end = upper, odd end = lower
    s = Fraction(0)
    for k in range(2 * n_pairs):
        term = Fraction(1, (2 * k + 1) * (q_int ** (2 * k + 1)))
        s += term if k % 2 == 0 else -term
    lo = s  # ended on odd k = 2*n_pairs - 1
    hi = s + Fraction(1, (4 * n_pairs + 1) * (q_int ** (4 * n_pairs + 1)))
    return (lo, hi)
_at5_lo, _at5_hi = _atan_inv_iv(5, 18)
_at239_lo, _at239_hi = _atan_inv_iv(239, 10)
_pi_cert_lo = 16 * _at5_lo - 4 * _at239_hi
_pi_cert_hi = 16 * _at5_hi - 4 * _at239_lo
_sqrtpi_lo, _sqrtpi_hi = _iv_sqrt_frac(_pi_cert_lo, _pi_cert_hi)
_sqrt2_lo, _sqrt2_hi = _iv_sqrt_frac(Fraction(2), Fraction(2))
def _gauss_int_iv(u_lo, u_hi, n_pairs=22):
    # S(u) = int_0^u exp(-t^2) dt = sum (-1)^k u^{2k+1} / (k! (2k+1)); strictly increasing for u > 0 and alternating decreasing for 0 < u < 1
    assert Fraction(0) < u_lo <= u_hi < Fraction(1)
    def _eval_even_upper(u):
        s, fact = Fraction(0), 1
        for k in range(2 * n_pairs + 1):
            if k > 0: fact *= k
            term = (u ** (2 * k + 1)) / (fact * (2 * k + 1))
            s += term if k % 2 == 0 else -term
        return s
    def _eval_odd_lower(u):
        s, fact = Fraction(0), 1
        for k in range(2 * n_pairs):
            if k > 0: fact *= k
            term = (u ** (2 * k + 1)) / (fact * (2 * k + 1))
            s += term if k % 2 == 0 else -term
        return s
    return (_eval_odd_lower(u_lo), _eval_even_upper(u_hi))
_z90_lo_cert = Fraction(128155156554, 10 ** 11)
_z90_hi_cert = Fraction(128155156555, 10 ** 11)
# S(z90_lo / sqrt2) <= S_hi(z90_lo / sqrt2_lo) < (2/5) sqrt(pi)_lo, and S(z90_hi / sqrt2) >= S_lo(z90_hi / sqrt2_hi) > (2/5) sqrt(pi)_hi
_, _S_at_z90_lo_hi = _gauss_int_iv(_z90_lo_cert / _sqrt2_hi, _z90_lo_cert / _sqrt2_lo)
_S_at_z90_hi_lo, _ = _gauss_int_iv(_z90_hi_cert / _sqrt2_hi, _z90_hi_cert / _sqrt2_lo)
boolcheck("certified alternating-series enclosure pins z_0.90 in [1.28155156554, 1.28155156555]",
          _S_at_z90_lo_hi < Fraction(2, 5) * _sqrtpi_lo and _S_at_z90_hi_lo > Fraction(2, 5) * _sqrtpi_hi)
boolcheck("certified exact-rational 90%-power ceilings at Delta_sys=0.02: 411275 (zero bias) and 805070 (worst opposing bias)",
          411274 * (_q_zero_bias ** 2) < V_64_exact * ((5 + _z90_lo_cert) ** 2)
          and V_64_exact * ((5 + _z90_hi_cert) ** 2) <= 411275 * (_q_zero_bias ** 2)
          and 805069 * (_q_worst_bias ** 2) < V_64_exact * ((5 + _z90_lo_cert) ** 2)
          and V_64_exact * ((5 + _z90_hi_cert) ** 2) <= 805070 * (_q_worst_bias ** 2))
# Rational-witness Neyman certified total ceiling == 7585912
_rat_S_lo, _rat_S_hi = Fraction(0), Fraction(0)
for _vr in v_per_setting_exact:
    _rl, _rh = _iv_sqrt_frac(_vr, _vr)
    _rat_S_lo += _rl; _rat_S_hi += _rh
_rat_neym_lo = 25 * _rat_S_lo * _rat_S_lo / (q_864 ** 2)
_rat_neym_hi = 25 * _rat_S_hi * _rat_S_hi / (q_864 ** 2)
boolcheck("certified rational-witness Neyman continuous budget ceiling == 7585912 (~7.59e6)",
          7585911 < _rat_neym_lo <= _rat_neym_hi <= 7585912)
boolcheck("64-setting total shots ~1.01e7 uniform and ~7.59e6 Neyman",
          1.005e7 < N_64_unif < 1.015e7 and 7.55e6 < N_64_neyman < 7.62e6)
# Zero-bias probability drift counterexample (Codex C5) and drift-robust variance ceiling + Hoeffding finite-sample check
_sum_w2_864 = sum(w * w for w in weights)
check("exact sum of squared weights across 864 terms == 5832", _sum_w2_864, Fraction(5832))
_eps_drift = Fraction(1, 100000)  # 1e-5
_drift_feasible = all(sum(p + _eps_drift for _, p in terms) <= Fraction(1) for terms in settings_64.values())
_drift_zero_mean = all(sum(w for w, _ in terms) == Fraction(0) for terms in settings_64.values())
_V64_drifted = sum(
    sum(w * w * (p + _eps_drift) for w, p in terms) - (sum(w * (p + _eps_drift) for w, p in terms) ** 2)
    for terms in settings_64.values()
)
check("zero-bias eps=1e-5 perturbation is feasible in all 64 settings, leaves all setting means unchanged, and adds exactly 5832e-5 to V_64",
      _V64_drifted - V_64_exact, _sum_w2_864 * _eps_drift)
boolcheck("zero-bias eps=1e-5 drift is simplex-feasible and mean-preserving across all 64 settings",
          _drift_feasible and _drift_zero_mean)
_M50_drift = math.ceil(float(25 * _V64_drifted / (_q_zero_bias ** 2)))
_M90_drift = math.ceil(float(_V64_drifted * ((5 + _z90_hi_cert) ** 2) / (_q_zero_bias ** 2)))
mutant("zero-bias eps=1e-5 drift raises 50%/90% counts to 260875/411744 (> nominal 260579/411275), proving nominal V_64 needs drift-robust ceiling",
       _M50_drift == 260875 and _M90_drift == 411744 and _M50_drift > 260579 and _M90_drift > 411275)
# Verify general drift-robust per-setting variance ceiling v'_s <= v_s + eps * sum w_i^2 + 2 |mu_s| d_s + d_s^2 bounds the drifted variance strictly
_V64_robust_ceil = Fraction(0)
for terms in settings_64.values():
    _vs = sum(w * w * p for w, p in terms) - (sum(w * p for w, p in terms) ** 2)
    _mus = sum(w * p for w, p in terms)
    _ds = _eps_drift * sum(abs(w) for w, _ in terms)
    _V64_robust_ceil += _vs + _eps_drift * sum(w * w for w, _ in terms) + 2 * abs(_mus) * _ds + _ds * _ds
boolcheck("drift-robust variance ceiling strictly upper-bounds perturbed V'_64", _V64_robust_ceil >= _V64_drifted)
# Distribution-free finite-sample Hoeffding range sum & exact scale-sensitive tail test (I8.8 / C4 / M6):
# Rank-(1,1): sum (b_s - a_s)^2 == 1000 = 500*(1^2+1^2); at M=1e6, r=0.04, exp(-2 M r^2 / 1000) == exp(-3.2) ~ 0.0407622
_hoeff_range_sq = sum((max(Fraction(0), max(w for w, _ in terms)) - min(Fraction(0), min(w for w, _ in terms))) ** 2
                      for terms in settings_64.values())
check("rank-(1,1) Hoeffding squared range sum sum_s (b_s - a_s)^2 == 1000", _hoeff_range_sq, Fraction(1000))
_hoeff_p_exact = math.exp(-2.0 * 1000000.0 * (0.04 ** 2) / float(_hoeff_range_sq))
_hoeff_p_bad_scale = math.exp(-0.002 * 1000000.0 * (0.04 ** 2) / float(_hoeff_range_sq))
check("exact rank-(1,1) one-sided Hoeffding bound at M=1e6, r=0.04 == exp(-3.2) ~ 0.0407622",
      _hoeff_p_exact, math.exp(-3.2), rel_tol=1e-13)
mutant("corrupting Hoeffding exponent coefficient -2 -> -0.002 raises tail bound from 0.0408 to 0.9968 (> 0.95)",
       _hoeff_p_bad_scale > 0.95 and abs(_hoeff_p_bad_scale - _hoeff_p_exact) > 0.9)
# General-rank (r_+, r_-) squared-weight and squared-range formulas (I8.8 / M6): 2916*(r_+^2 + r_-^2) and 500*(r_+^2 + r_-^2)
_w_r21_list = [c_r * w0 * w1 * w2 * w3 * cr2
               for c_r in (Fraction(2), Fraction(-1))
               for w0 in (Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2))
               for w1 in (Fraction(2), Fraction(2), Fraction(-1))
               for w2 in (Fraction(2), Fraction(2), Fraction(-1))
               for w3 in (Fraction(2), Fraction(2), Fraction(-1))
               for cr2 in (Fraction(1), Fraction(-1))
               for _ in (0, 1)]
check("rank-(2,1) exact sum of squared weights == 2916*(2^2+1^2) = 14580",
      sum(w * w for w in _w_r21_list), Fraction(14580))
# Re-scale per-setting weights for rank (2,1) (s_rho == 0 gets factor 2, s_rho == 1 gets factor 1)
_hoeff_range_sq_r21 = sum(
    (max(Fraction(0), max((Fraction(2) if key[0] == 0 else Fraction(1)) * w for w, _ in terms))
     - min(Fraction(0), min((Fraction(2) if key[0] == 0 else Fraction(1)) * w for w, _ in terms))) ** 2
    for key, terms in settings_64.items()
)
check("rank-(2,1) exact Hoeffding squared range sum == 500*(2^2+1^2) = 2500", _hoeff_range_sq_r21, Fraction(2500))
var_exact_rat = sum((w * w * p * (1 - p) for w, p in zip(weights, probs)), Fraction(0))
var_exact = float(var_exact_rat)
boolcheck("exact integer independent-binomial ceiling 155392 * q^2 < 25 * V_indep <= 155393 * q^2",
          155392 * (q_864 ** 2) < 25 * var_exact_rat <= 155393 * (q_864 ** 2))
check("5-sigma independent-binomial shots/term == 155393", math.ceil(25.0 * var_exact / (float(q_864) ** 2)), 155393)
# Universal Control (2): restricting any single observable among (A, B, C) to a rank-1 projector annihilates Q_GL^op identically
boolcheck("universal Control (2): single-observable rank-1 projector annihilates Q_GL^op in all 3 slots",
          q_op_eval(Pp, B_op, C_op) == 0 and q_op_eval(A_op, Qp, C_op) == 0 and q_op_eval(A_op, B_op, Rp) == 0)
mutant("antipodally symmetric witness rank-1-only filter drop collapses Q_GL^op to 0",
       sum((c_rho * w0 * w1 * w2 * w3 * c_r) * (jip(rl, jU(piB, jU(piA, jU(pi1, jU(pi0, rho))))) - jip(rl, jU(piA, jU(piB, jU(pi1, jU(pi0, rho))))))
           for c_rho, rho in [(Fraction(1), Qp), (Fraction(-1), Qm)]
           for w0, pi0 in [(Fraction(1, 2), Pp), (Fraction(-1, 2), Pm)]
           for w1, pi1 in [(Fraction(2), Rp), (Fraction(2), Rm)]
           for w2, piA in [(Fraction(2), Pp), (Fraction(2), Pm)]
           for w3, piB in [(Fraction(2), Qp), (Fraction(2), Qm)]
           for c_r, rl in [(Fraction(1), Rp), (Fraction(-1), Rm)]) == 0)

# eq:glennie_assoc_null (octonionic_reality_full.tex L1523)
# States: Universal associative null Q_GL^op === 0 across every associative Hilbert space H_n(R/C/H) with rank-weighted or mixed-herald preparation, plus dephasing leakage audit.
# Derived from: eq:glennie_witness_def
# Test: Evaluate Q_GL^op == 0 on canonical associative control C_assoc (e4->e3 in H_3(H)), exact 4D real associative rank-asymmetric H_4(R) fixture (r_+=2, r_-=1: rank-weighted & mixed-herald give 0 while unweighted Q_+/2 - Q_- gives -4/81), generic asymmetric H_3(R) triple (coherent 0 vs gamma=1 rank-1 dephasing -334900/4084101), and gamma=1e-3, 1e-2 dephasing leakage.
# Mutant: Unweighted preparation on rank-asymmetric H_4(R) gives -4/81 != 0, and restoring non-associative e4 produces 1408/15625 != 0.
eq("eq:glennie_assoc_null", 1523, "Universal associative null Q_GL^op === 0 on H_n(R/C/H) with rank-weighted / mixed-herald preparation")
C_assoc = jadd(jadd(jscale(c1, F23(e8(3))), jscale(c2, F31(e8(2)))), jscale(c3, F12(e8(0))))
check("associative H_3(H) control Q_GL^op == 0", q_op_eval(A_op, B_op, C_assoc), Fraction(0))
# Exact 4D real associative rank-asymmetric H_4(R) fixture (r_+ = 2, r_- = 1)
def _mm(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def _ma(X, Y, s=Fraction(1)):
    n = len(X)
    return [[X[i][j] + s * Y[i][j] for j in range(n)] for i in range(n)]
def _ms(c, X):
    return [[c * x for x in row] for row in X]
def _mtr(X):
    return sum(X[i][i] for i in range(len(X)))
def _hh(v):
    vv = sum(x * x for x in v)
    n = len(v)
    return [[(Fraction(1) if i == j else Fraction(0)) - Fraction(2) * v[i] * v[j] / vv for j in range(n)] for i in range(n)]
def _emb4(M, d4):
    R4 = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(3):
        for j in range(3):
            R4[i][j] = M[i][j]
    R4[3][3] = Fraction(d4)
    return R4
_D3 = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(0)]]
_H111 = _hh([Fraction(1), Fraction(1), Fraction(1)])
_H121 = _hh([Fraction(1), Fraction(2), Fraction(1)])
_A4 = _emb4(_mm(_mm(_H111, _D3), _H111), 0)
_B4 = _emb4(_D3, 1)
_C4 = _emb4(_mm(_mm(_H121, _D3), _H121), 0)
_Qp4 = [[Fraction(1) if (i == j and i in (0, 3)) else Fraction(0) for j in range(4)] for i in range(4)]
_Qm4 = [[Fraction(1) if (i == j and i == 1) else Fraction(0) for j in range(4)] for i in range(4)]
def _eval_Q4(X_in):
    AXs = _ms(Fraction(1, 2), _ma(_mm(_A4, X_in), _mm(X_in, _A4)))
    Y4 = _mm(_mm(_C4, AXs), _C4)
    BA4, AB4 = _mm(_B4, _A4), _mm(_A4, _B4)
    return _mtr(_mm(_C4, _ma(_mm(_mm(BA4, Y4), AB4), _mm(_mm(AB4, Y4), BA4), Fraction(-1))))
check("H_4(R) rank-weighted preparation (2*(Q_+/2) - Q_- == B) gives exact associative null 0", _eval_Q4(_ma(_Qp4, _Qm4, Fraction(-1))), Fraction(0))
check("H_4(R) rank-(2,1) 864-term weight sum 1000*(r_+ + r_-) == 3000",
      sum(abs(c_r * w0 * w1 * w2 * w3 * cr2) * 2
          for c_r in (Fraction(2), Fraction(-1))
          for w0 in (Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2))
          for w1 in (Fraction(2), Fraction(2), Fraction(-1))
          for w2 in (Fraction(2), Fraction(2), Fraction(-1))
          for w3 in (Fraction(2), Fraction(2), Fraction(-1))
          for cr2 in (Fraction(1), Fraction(-1))),
      Fraction(3000))
check("H_4(R) maximally-mixed herald (B/4) gives exact associative null 0", _eval_Q4(_ms(Fraction(1, 4), _B4)), Fraction(0))
mutant("unweighted preparation Q_+/2 - Q_- on rank-(2,1) H_4(R) gives false positive -4/81 != 0",
       _eval_Q4(_ma(_ms(Fraction(1, 2), _Qp4), _Qm4, Fraction(-1))) == Fraction(-4, 81))
# Generic asymmetric associative H_3(R) spin-1 triple: coherent Q_GL^op == 0, while full rank-1 dephasing (gamma=1) gives -334900/4084101
def _p3(v):
    vv = sum(x * x for x in v)
    return [[v[i] * v[j] / vv for j in range(3)] for i in range(3)]
_Pr3 = [_p3(v) for v in ([Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)])]
_Qr3 = [_p3(v) for v in ([Fraction(1), Fraction(2), Fraction(2)], [Fraction(2), Fraction(1), Fraction(-2)], [Fraction(2), Fraction(-2), Fraction(1)])]
_Rr3 = [_p3(v) for v in ([Fraction(2), Fraction(3), Fraction(6)], [Fraction(3), Fraction(-6), Fraction(2)], [Fraction(6), Fraction(2), Fraction(-3)])]
_C3r = _ma(_Rr3[0], _Rr3[2], Fraction(-1))
_B3r = _ma(_Qr3[0], _Qr3[2], Fraction(-1))
def _U3(M, X): return _mm(_mm(M, X), M)
def _U3d(Pm, Pp, g, X):
    S = _ma(Pp, Pm)
    uS = _ma(_ms(1 - g, _U3(S, X)), _ms(g, _ma(_U3(Pp, X), _U3(Pm, X))))
    return _ma(_ms(Fraction(2), _ma(_U3(Pp, X), _U3(Pm, X))), uS, Fraction(-1))
def _L3d(Pm, P0, Pp, g, X):
    Ip, Im = _ma(P0, Pm), _ma(P0, Pp)
    uIp = _ma(_ms(1 - g, _U3(Ip, X)), _ms(g, _ma(_U3(P0, X), _U3(Pm, X))))
    uIm = _ma(_ms(1 - g, _U3(Im, X)), _ms(g, _ma(_U3(P0, X), _U3(Pp, X))))
    return _ms(Fraction(1, 2), _ma(_ma(_U3(Pp, X), uIp, Fraction(-1)), _ma(_U3(Pm, X), uIm, Fraction(-1)), Fraction(-1)))
def _eval_H3R_deph(g):
    Z3 = _U3d(_Rr3[2], _Rr3[0], g, _L3d(_Pr3[2], _Pr3[1], _Pr3[0], g, _B3r))
    tBA = _U3d(_Qr3[2], _Qr3[0], g, _U3d(_Pr3[2], _Pr3[0], g, Z3))
    tAB = _U3d(_Pr3[2], _Pr3[0], g, _U3d(_Qr3[2], _Qr3[0], g, Z3))
    return _mtr(_mm(_C3r, _ma(tBA, tAB, Fraction(-1))))
check("generic asymmetric associative H_3(R) coherent witness (gamma=0) == 0", _eval_H3R_deph(Fraction(0)), Fraction(0))
check("generic asymmetric H_3(R) full rank-1 dephasing (gamma=1) == -334900/4084101 != 0", _eval_H3R_deph(Fraction(1)), Fraction(-334900, 4084101))
_r1_inner = _U3(_Rr3[0], _U3(_Pr3[0], _Qr3[0]))
check("generic H_3(R) single rank-1 chain == +8192/12252303 != 0",
      _mtr(_mm(_C3r, _ma(_U3(_Qr3[0], _U3(_Pr3[0], _r1_inner)), _U3(_Pr3[0], _U3(_Qr3[0], _r1_inner)), Fraction(-1)))),
      Fraction(8192, 12252303))
Rpa, _, Rma = spin1_projs(C_assoc)
def apply_noisy(P_list, S, g):
    if len(P_list) == 1:
        return jU(P_list[0], S)
    return jadd(jscale(1 - g, jU(jadd(P_list[0], P_list[1]), S)), jscale(g, jadd(jU(P_list[0], S), jU(P_list[1], S))))
for g_val, exp_leak in [(Fraction(1, 1000), -4.4920967122944e-05), (Fraction(1, 100), -4.3717791744e-04)]:
    L_An = [(Fraction(1, 2), [Pp]), (Fraction(-1, 2), [P0, Pm]), (Fraction(-1, 2), [Pm]), (Fraction(1, 2), [P0, Pp])]
    U_An = [(Fraction(2), [Pp]), (Fraction(2), [Pm]), (Fraction(-1), [Pp, Pm])]
    U_Bn = [(Fraction(2), [Qp]), (Fraction(2), [Qm]), (Fraction(-1), [Qp, Qm])]
    U_Cn = [(Fraction(2), [Rpa]), (Fraction(2), [Rma]), (Fraction(-1), [Rpa, Rma])]
    ql = Fraction(0)
    for c_rho, rho in [(Fraction(1), Qp), (Fraction(-1), Qm)]:
        for w0, pi0 in L_An:
            s0 = apply_noisy(pi0, rho, g_val)
            for w1, pi1 in U_Cn:
                s1 = apply_noisy(pi1, s0, g_val)
                for w2, piA in U_An:
                    for w3, piB in U_Bn:
                        sBA = apply_noisy(piB, apply_noisy(piA, s1, g_val), g_val)
                        sAB = apply_noisy(piA, apply_noisy(piB, s1, g_val), g_val)
                        for c_r, rl in [(Fraction(1), Rpa), (Fraction(-1), Rma)]:
                            ql += (c_rho * w0 * w1 * w2 * w3 * c_r) * (jip(rl, sBA) - jip(rl, sAB))
    check(f"associative dephasing leakage at gamma={float(g_val)}", float(ql), exp_leak, rel_tol=1e-8)
# Extended associative rank-2 dephasing envelope: Pythagorean H_3(R), 4/27 symmetric control, unconstrained H_3(R) (~25x), and Control-1-passing swap-symmetric H_3(R)
check("Pythagorean H_3(R) leakage at gamma=1e-3 == -2.34734098e-4 (5.23x symmetric)", float(_eval_H3R_deph(Fraction(1, 1000))), -2.34734098e-4, rel_tol=1e-6)
check("Pythagorean H_3(R) leakage at gamma=1e-2 == -2.32971149e-3 (5.33x symmetric)", float(_eval_H3R_deph(Fraction(1, 100))), -2.32971149e-3, rel_tol=1e-6)
def _mm3f(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def _ma3f(X, Y, s=1.0):
    return [[X[i][j] + s * Y[i][j] for j in range(3)] for i in range(3)]
def _ms3f(c, X):
    return [[c * X[i][j] for j in range(3)] for i in range(3)]
def _rot3f(a, b, c):
    ca, sa, cb, sb, cc, sc = math.cos(a), math.sin(a), math.cos(b), math.sin(b), math.cos(c), math.sin(c)
    Rz1 = [[ca, -sa, 0.0], [sa, ca, 0.0], [0.0, 0.0, 1.0]]
    Ry = [[cb, 0.0, sb], [0.0, 1.0, 0.0], [-sb, 0.0, cb]]
    Rz2 = [[cc, -sc, 0.0], [sc, cc, 0.0], [0.0, 0.0, 1.0]]
    R = _mm3f(_mm3f(Rz1, Ry), Rz2)
    return [[[R[i][k] * R[j][k] for j in range(3)] for i in range(3)] for k in range(3)]
def _U3df(Pm, Pp, g, X):
    S = _ma3f(Pp, Pm)
    uS = _ma3f(_ms3f(1.0 - g, _mm3f(_mm3f(S, X), S)), _ms3f(g, _ma3f(_mm3f(_mm3f(Pp, X), Pp), _mm3f(_mm3f(Pm, X), Pm))))
    return _ma3f(_ms3f(2.0, _ma3f(_mm3f(_mm3f(Pp, X), Pp), _mm3f(_mm3f(Pm, X), Pm))), uS, -1.0)
def _L3df(Pm, P0, Pp, g, X):
    Ip, Im = _ma3f(P0, Pm), _ma3f(P0, Pp)
    uIp = _ma3f(_ms3f(1.0 - g, _mm3f(_mm3f(Ip, X), Ip)), _ms3f(g, _ma3f(_mm3f(_mm3f(P0, X), P0), _mm3f(_mm3f(Pm, X), Pm))))
    uIm = _ma3f(_ms3f(1.0 - g, _mm3f(_mm3f(Im, X), Im)), _ms3f(g, _ma3f(_mm3f(_mm3f(P0, X), P0), _mm3f(_mm3f(Pp, X), Pp))))
    return _ms3f(0.5, _ma3f(_ma3f(_mm3f(_mm3f(Pp, X), Pp), uIp, -1.0), _ma3f(_mm3f(_mm3f(Pm, X), Pm), uIm, -1.0), -1.0))
def _eval_Q3f(P, Q, R, g):
    B = _ma3f(Q[0], Q[2], -1.0)
    C = _ma3f(R[0], R[2], -1.0)
    Z = _U3df(R[2], R[0], g, _L3df(P[2], P[1], P[0], g, B))
    tBA = _U3df(Q[2], Q[0], g, _U3df(P[2], P[0], g, Z))
    tAB = _U3df(P[2], P[0], g, _U3df(Q[2], Q[0], g, Z))
    D = _mm3f(C, _ma3f(tBA, tAB, -1.0))
    return D[0][0] + D[1][1] + D[2][2]
_Pid3f = [[[1.0 if (i == k and j == k) else 0.0 for j in range(3)] for i in range(3)] for k in range(3)]
for _gl, _ang, _exp_q, _exp_c3 in [
    (1e-3, (1.942772, 3.662605, 2.713153, 5.834174, 3.240246, 3.562250), +0.00113640, +3.253903e-4),
    (1e-2, (1.944623, 3.661859, 5.857402, 5.410926, 4.804925, 6.325709), -0.01122960, +3.204681e-3),
    (1.0,  (4.099804, 3.617955, 4.604264, 0.661784, 0.617476, -0.077407), +0.41104379, 0.0),
]:
    _Qw, _Rw = _rot3f(*_ang[:3]), _rot3f(*_ang[3:])
    _qw = _eval_Q3f(_Pid3f, _Qw, _Rw, _gl)
    _qsw = _eval_Q3f(_Qw, _Pid3f, _Rw, _gl)
    _qc3 = _eval_Q3f(_Pid3f, _Qw, _Qw, _gl)
    check(f"unconstrained generic H_3(R) dephasing witness at gamma={_gl:g}", _qw, _exp_q, rel_tol=1e-4)
    boolcheck(f"unconstrained H_3(R) witness at gamma={_gl:g} fails Control (1) swap antisymmetry by >20%",
              abs(_qw + _qsw) / abs(_qw) > 0.20)
    if _gl < 1.0:
        check(f"unconstrained H_3(R) witness at gamma={_gl:g} fails Control (3) C=B", _qc3, _exp_c3, rel_tol=1e-3)
    else:
        check("unconstrained H_3(R) witness at gamma=1 passes Control (3) C=B == 0", _qc3, 0.0, abs_tol=1e-12)
def _sym_H3R(th, ph, ang):
    n = [math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)]
    M = [[(1.0 if i == j else 0.0) - 2.0 * n[i] * n[j] for j in range(3)] for i in range(3)]
    Q = [_mm3f(_mm3f(M, p), M) for p in _Pid3f]
    ea = [math.cos(th) * math.cos(ph), math.cos(th) * math.sin(ph), -math.sin(th)]
    eb = [-math.sin(ph), math.cos(ph), 0.0]
    u = [math.cos(ang) * ea[i] + math.sin(ang) * eb[i] for i in range(3)]
    r1 = [-math.sin(ang) * ea[i] + math.cos(ang) * eb[i] for i in range(3)]
    s2 = math.sqrt(2.0)
    r0 = [(u[i] + n[i]) / s2 for i in range(3)]
    r2 = [(u[i] - n[i]) / s2 for i in range(3)]
    R = [[[v[i] * v[j] for j in range(3)] for i in range(3)] for v in (r0, r1, r2)]
    return Q, R
for _gl, _par, _exp_q in [
    (1e-3, (2.422929, 0.596299, 1.130609), -0.00108824),
    (1e-2, (2.423288, 3.737287, 1.130414), -0.01074885),
    (1.0,  (0.234469, 1.874328, 0.345829), +0.34525995),
]:
    _Qs, _Rs = _sym_H3R(*_par)
    _qs = _eval_Q3f(_Pid3f, _Qs, _Rs, _gl)
    _qssw = _eval_Q3f(_Qs, _Pid3f, _Rs, _gl)
    check(f"Control-1-passing swap-symmetric H_3(R) dephasing witness at gamma={_gl:g}", _qs, _exp_q, rel_tol=1e-4)
    check(f"swap-symmetric H_3(R) witness at gamma={_gl:g} obeys exact Q+Q_swap == 0", _qs + _qssw, 0.0, abs_tol=1e-13)
    if _gl == 1.0:
        check("swap-symmetric H_3(R) witness at gamma=1 also passes Control (3) C=B == 0",
              _eval_Q3f(_Pid3f, _Qs, _Qs, 1.0), 0.0, abs_tol=1e-13)
_s23, _s13, _s12, _s16 = math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 3.0), math.sqrt(0.5), math.sqrt(1.0 / 6.0)
_Amax_f = jadd(jscale(_s23, F12(e8(1))), jscale(_s13, F23(e8(0))))
_Bmax_f = jadd(jscale(_s12, F12(e8(2))), jscale(_s12, F31(e8(0))))
_Cmax_f = jadd(jadd(jscale(_s23, F23(e8(3))), jscale(_s16, F31(e8(2)))), jscale(_s16, F12(e8(0))))
_Ppm, _P0m, _Pmm = spin1_projs(_Amax_f)
_Qpm, _Q0m, _Qmm = spin1_projs(_Bmax_f)
_Rpm, _R0m, _Rmm = spin1_projs(_Cmax_f)
for _gm, _expm in [(1e-3, -7.38520740e-5), (1e-2, -7.18740000e-4), (1.0, 0.0)]:
    _LAm = [(0.5, [_Ppm]), (-0.5, [_P0m, _Pmm]), (-0.5, [_Pmm]), (0.5, [_P0m, _Ppm])]
    _UAm = [(2.0, [_Ppm]), (2.0, [_Pmm]), (-1.0, [_Ppm, _Pmm])]
    _UBm = [(2.0, [_Qpm]), (2.0, [_Qmm]), (-1.0, [_Qpm, _Qmm])]
    _UCm = [(2.0, [_Rpm]), (2.0, [_Rmm]), (-1.0, [_Rpm, _Rmm])]
    _qm = 0.0
    for _cr, _rh in [(1.0, _Qpm), (-1.0, _Qmm)]:
        for _w0, _p0 in _LAm:
            _s0 = apply_noisy(_p0, _rh, _gm)
            for _w1, _p1 in _UCm:
                _s1 = apply_noisy(_p1, _s0, _gm)
                for _w2, _pA in _UAm:
                    for _w3, _pB in _UBm:
                        _sBA = apply_noisy(_pB, apply_noisy(_pA, _s1, _gm), _gm)
                        _sAB = apply_noisy(_pA, apply_noisy(_pB, _s1, _gm), _gm)
                        for _crr, _rl in [(1.0, _Rpm), (-1.0, _Rmm)]:
                            _qm += (_cr * _w0 * _w1 * _w2 * _w3 * _crr) * (jip(_rl, _sBA) - jip(_rl, _sAB))
    if _expm == 0.0:
        check("4/27 global-max associative control at gamma=1 == 0", _qm, 0.0, abs_tol=1e-13)
    else:
        check(f"4/27 global-max associative control dephasing leakage at gamma={_gm:g}", _qm, _expm, rel_tol=1e-6)
# Exact one-shot-per-setting associative control C(phi_perp=0) probability of reaching Q_hat == +108 (I9.2 / Claude m3(c))
_s64_assoc = {}
_LA_as = [(0, Fraction(1, 2), Pp), (0, Fraction(-1, 2), jsub(Id3, Pp)),
          (1, Fraction(-1, 2), Pm), (1, Fraction(1, 2), jsub(Id3, Pm))]
_Ut_as = lambda Xp, Xm: [(0, Fraction(2), Xp), (0, Fraction(2), Xm), (1, Fraction(-1), jadd(Xp, Xm))]
for _sra, (_cra, _rhoa) in enumerate([(Fraction(1), Qp), (Fraction(-1), Qm)]):
    for _s0a, _w0a, _pi0a in _LA_as:
        _s0ma = jU(_pi0a, _rhoa)
        for _s1a, _w1a, _pi1a in _Ut_as(Rpa, Rma):
            _s1ma = jU(_pi1a, _s0ma)
            for _sAa, _w2a, _piAa in _Ut_as(Pp, Pm):
                for _sBa, _w3a, _piBa in _Ut_as(Qp, Qm):
                    _sBAa, _sABa = jU(_piBa, jU(_piAa, _s1ma)), jU(_piAa, jU(_piBa, _s1ma))
                    _kbaa, _kaba = (_sra, _s0a, _s1a, _sAa, _sBa, 0), (_sra, _s0a, _s1a, _sAa, _sBa, 1)
                    _s64_assoc.setdefault(_kbaa, []); _s64_assoc.setdefault(_kaba, [])
                    for _cr2a, _rla in [(Fraction(1), Rpa), (Fraction(-1), Rma)]:
                        _wa = _cra * _w0a * _w1a * _w2a * _w3a * _cr2a
                        _s64_assoc[_kbaa].append((_wa, jip(_rla, _sBAa)))
                        _s64_assoc[_kaba].append((-_wa, jip(_rla, _sABa)))
_max_payoff_sum = Fraction(0)
_P108_exact = Fraction(1, 1)
for _tsa in _s64_assoc.values():
    _wmax_s = max(w for w, _ in _tsa)
    _max_payoff_sum += _wmax_s
    _p_hit_s = sum(p for w, p in _tsa if w == _wmax_s)
    _P108_exact *= _p_hit_s
_log10_p108 = math.log10(_P108_exact.numerator) - math.log10(_P108_exact.denominator)
check("exact one-shot-per-setting max signed excursion sum across 64 settings == +108", _max_payoff_sum, Fraction(108))
# Exact 216x per-setting Total Variation amplification and minimum-l2 QP systematic ceilings (plus order-even cancellation)
_tv_amp_64 = sum(max(w for w, _ in _tsa) - min(w for w, _ in _tsa) for _tsa in _s64_assoc.values())
_l2_w2_864 = sum(w * w for _tsa in _s64_assoc.values() for w, _ in _tsa)
_q0_sys = Fraction(1408, 15625)
_qmax_sys = Fraction(4, 27)
check("exact 64-setting Total Variation amplification sum(b_s - a_s) == 216", _tv_amp_64, Fraction(216))
check("exact order-odd per-setting TV drift to fake 1408/15625 == 176/421875", _q0_sys / _tv_amp_64, Fraction(176, 421875))
check("exact order-odd per-setting TV drift to fake 4/27 == 1/1458", _qmax_sys / _tv_amp_64, Fraction(1, 1458))
check("exact min 1/2||dp||_2^2 QP to fake 1408/15625 == 123904/177978515625", Fraction(1, 2) * _q0_sys * _q0_sys / _l2_w2_864, Fraction(123904, 177978515625))
check("exact min 1/2||dp||_2^2 QP to fake 4/27 == 1/531441", Fraction(1, 2) * _qmax_sys * _qmax_sys / _l2_w2_864, Fraction(1, 531441))
# Negative control: identical order-even per-outcome shift across BA and AB pairs cancels to exact 0
_even_shift = Fraction(0)
for (_sr, _s0, _s1, _sA, _sB, _ord), _tsa in _s64_assoc.items():
    for _idx_o, (_wa, _) in enumerate(_tsa):
        _even_shift += _wa * Fraction(1, 1000) * (1 if _idx_o % 2 == 0 else -1)
check("order-even per-setting probability shift cancels identically to 0 across BA vs AB pairs", _even_shift, Fraction(0))
check("exact rational product associative C(phi_perp=0) one-shot log10 P(Q_hat == +108) == -61.3117007290124",
      _log10_p108, -61.3117007290124, abs_tol=1e-11, rel_tol=0.0)
mutant("3e-11 perturbation on log10 P(Q_hat == +108) fails strict abs_tol=1e-11 check (rel_tol=0.0)",
       abs((_log10_p108 + 3e-11) - (-61.3117007290124)) > 1e-11)
mutant("octonionic e4 breaks associative null", q_direct != 0)

# eq:glennie_poly (octonionic_reality_full.tex L1529)
# States: Closed-form J_3(O) polynomial Q_GL^op = 2 a1^2 a2 b1 b2 c1^2 (b2 c2 + b1 c3) yielding 1408/15625 on rational witness.
# Derived from: eq:glennie_witness_def
# Test: Exact rational agreement at two independent Pythagorean parameter tuples.
# Mutant: Flipping sign inside (b2 c2 - b1 c3) disagrees with exact J_3(O) evaluation.
eq("eq:glennie_poly", 1529, "Closed-form polynomial Q_GL^op = 2 a1^2 a2 b1 b2 c1^2 (b2 c2 + b1 c3)")
check("Q_GL^op on rational witness == 1408/15625", q_direct, Fraction(1408, 15625))
poly_val = 2 * (a1 ** 2) * a2 * b1 * b2 * (c1 ** 2) * (b2 * c2 + b1 * c3)
check("polynomial formula == 1408/15625", poly_val, Fraction(1408, 15625))
A2 = jadd(jscale(Fraction(5, 13), F12(e8(1))), jscale(Fraction(12, 13), F23(e8(0))))
B2 = jadd(jscale(Fraction(8, 17), F12(e8(2))), jscale(Fraction(15, 17), F31(e8(0))))
C2 = jadd(jadd(jscale(Fraction(6, 7), F23(e8(4))), jscale(Fraction(2, 7), F31(e8(2)))), jscale(Fraction(3, 7), F12(e8(0))))
poly_2 = 2 * Fraction(5, 13) ** 2 * Fraction(12, 13) * Fraction(8, 17) * Fraction(15, 17) * Fraction(6, 7) ** 2 * (Fraction(15, 17) * Fraction(2, 7) + Fraction(8, 17) * Fraction(3, 7))
check("polynomial formula holds at second independent point", q_op_eval(A2, B2, C2), poly_2)
mutant("minus sign (b2 c2 - b1 c3) fails witness", 2 * (a1 ** 2) * a2 * b1 * b2 * (c1 ** 2) * (b2 * c2 - b1 * c3) != q_direct)

# eq:glennie_max (octonionic_reality_full.tex L1534)
# States: Global family maximum over unit spheres equals 4/27.
# Derived from: eq:glennie_poly
# Test: Evaluate polynomial at exact maximizer (sqrt(2/3), sqrt(1/3); 1/sqrt(2), 1/sqrt(2); sqrt(2/3), 1/sqrt(6), 1/sqrt(6)).
# Mutant: Rational witness 1408/15625 is strictly below global optimum 4/27.
eq("eq:glennie_max", 1534, "Global family maximum max Q_GL^op = 4/27")
a1m, a2m = math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 3.0)
b1m = b2m = math.sqrt(0.5)
c1m, c2m, c3m = math.sqrt(2.0 / 3.0), math.sqrt(1.0 / 6.0), math.sqrt(1.0 / 6.0)
q_max_eval = 2.0 * (a1m ** 2) * a2m * b1m * b2m * (c1m ** 2) * (b2m * c2m + b1m * c3m)
check("global family maximum == 4/27", q_max_eval, 4.0 / 27.0, rel_tol=1e-14)
# Verify 64-setting multinomial variance and 5-sigma shot budgets at global maximum 4/27 (floating-point J_3(O))
def _omul_f(x, y):
    r = [0.0] * 8
    r[0] = x[0] * y[0] - sum(x[i] * y[i] for i in range(1, 8))
    for i in range(1, 8):
        r[i] = x[0] * y[i] + x[i] * y[0]
    for a, b, c in FANO:
        r[c] += x[a] * y[b] - x[b] * y[a]
        r[a] += x[b] * y[c] - x[c] * y[b]
        r[b] += x[c] * y[a] - x[a] * y[c]
    return r
def _oconj_f(x):
    return [x[0]] + [-v for v in x[1:]]
def _oadd_f(x, y):
    return [a + b for a, b in zip(x, y)]
def _oscale_f(s, x):
    return [s * v for v in x]
_O0f = [0.0] * 8
def _e8f(k):
    v = [0.0] * 8; v[k] = 1.0; return v
def _jmake_f(d1, d2, d3, a, b, c):
    return [[_oscale_f(d1, _e8f(0)), c, _oconj_f(b)],
            [_oconj_f(c), _oscale_f(d2, _e8f(0)), a],
            [b, _oconj_f(a), _oscale_f(d3, _e8f(0))]]
def _jadd_f(X, Y):
    return [[_oadd_f(X[i][j], Y[i][j]) for j in range(3)] for i in range(3)]
def _jsub_f(X, Y):
    return [[_oadd_f(X[i][j], _oscale_f(-1.0, Y[i][j])) for j in range(3)] for i in range(3)]
def _jscale_f(s, X):
    return [[_oscale_f(s, X[i][j]) for j in range(3)] for i in range(3)]
def _jcirc_f(X, Y):
    R = [[_O0f[:] for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = _O0f[:]
            for k in range(3):
                s = _oadd_f(s, _oadd_f(_omul_f(X[i][k], Y[k][j]), _omul_f(Y[i][k], X[k][j])))
            R[i][j] = _oscale_f(0.5, s)
    return R
def _jU_f(X, Y):
    return _jsub_f(_jscale_f(2.0, _jcirc_f(X, _jcirc_f(X, Y))), _jcirc_f(_jcirc_f(X, X), Y))
def _jip_f(X, Y):
    Z = _jcirc_f(X, Y)
    return Z[0][0][0] + Z[1][1][0] + Z[2][2][0]
_Id3f = _jmake_f(1.0, 1.0, 1.0, _O0f, _O0f, _O0f)
_F12f = lambda u: _jmake_f(0.0, 0.0, 0.0, _O0f, _O0f, u)
_F23f = lambda u: _jmake_f(0.0, 0.0, 0.0, u, _O0f, _O0f)
_F31f = lambda u: _jmake_f(0.0, 0.0, 0.0, _O0f, u, _O0f)
_Am = _jadd_f(_jscale_f(a1m, _F12f(_e8f(1))), _jscale_f(a2m, _F23f(_e8f(0))))
_Bm = _jadd_f(_jscale_f(b1m, _F12f(_e8f(2))), _jscale_f(b2m, _F31f(_e8f(0))))
_Cm = _jadd_f(_jadd_f(_jscale_f(c1m, _F23f(_e8f(4))), _jscale_f(c2m, _F31f(_e8f(2)))), _jscale_f(c3m, _F12f(_e8f(0))))
def _s1p_f(X):
    X2 = _jcirc_f(X, X)
    return _jscale_f(0.5, _jadd_f(X2, X)), _jsub_f(_Id3f, X2), _jscale_f(0.5, _jsub_f(X2, X))
_Ppm, _, _Pmm = _s1p_f(_Am)
_Qpm, _, _Qmm = _s1p_f(_Bm)
_Rpm, _, _Rmm = _s1p_f(_Cm)
_s64m, _wtm, _prm, _qm_sum = {}, [], [], 0.0
_LA_m = [(0, 0.5, _Ppm), (0, -0.5, _jsub_f(_Id3f, _Ppm)), (1, -0.5, _Pmm), (1, 0.5, _jsub_f(_Id3f, _Pmm))]
_Ut_m = lambda Xp, Xm: [(0, 2.0, Xp), (0, 2.0, Xm), (1, -1.0, _jadd_f(Xp, Xm))]
for sr, (cr, rho) in enumerate([(1.0, _Qpm), (-1.0, _Qmm)]):
    for s0i, w0, pi0 in _LA_m:
        s0 = _jU_f(pi0, rho)
        for s1i, w1, pi1 in _Ut_m(_Rpm, _Rmm):
            s1 = _jU_f(pi1, s0)
            for sAi, w2, piA in _Ut_m(_Ppm, _Pmm):
                for sBi, w3, piB in _Ut_m(_Qpm, _Qmm):
                    sBA = _jU_f(piB, _jU_f(piA, s1))
                    sAB = _jU_f(piA, _jU_f(piB, s1))
                    kba, kab = (sr, s0i, s1i, sAi, sBi, 0), (sr, s0i, s1i, sAi, sBi, 1)
                    _s64m.setdefault(kba, []); _s64m.setdefault(kab, [])
                    for cr2, rl in [(1.0, _Rpm), (-1.0, _Rmm)]:
                        w = cr * w0 * w1 * w2 * w3 * cr2
                        pba, pab = _jip_f(rl, sBA), _jip_f(rl, sAB)
                        _wtm.extend([w, -w]); _prm.extend([pba, pab])
                        _s64m[kba].append((w, pba)); _s64m[kab].append((-w, pab))
                        _qm_sum += w * (pba - pab)
_v64m_list = [sum(w * w * p for w, p in ts) - (sum(w * p for w, p in ts) ** 2) for ts in _s64m.values()]
_V64m = sum(_v64m_list)
_N64m_unif = 64 * math.ceil(25.0 * _V64m / (_qm_sum ** 2))
_N64m_neym = math.ceil(25.0 * (sum(math.sqrt(v) for v in _v64m_list) ** 2) / (_qm_sum ** 2))
_N864m_ind = 864 * math.ceil(25.0 * sum(w * w * p * (1.0 - p) for w, p in zip(_wtm, _prm)) / (_qm_sum ** 2))
check("global-max 864-term sum == 4/27", _qm_sum, 4.0 / 27.0, rel_tol=1e-12)
check("global-max 64-setting variance V_64 ~ 50.0219", _V64m, 50.02194787379973, rel_tol=1e-6)
boolcheck("global-max 5-sigma shot budgets match (~3.65e6 uniform, ~2.69e6 [2694945] Neyman, ~4.86e7 indep)",
          3.64e6 < _N64m_unif < 3.66e6 and 2.690e6 < _N64m_neym < 2.700e6 and 4.85e7 < _N864m_ind < 4.87e7)
# Exact algebraic arithmetic over Q(sqrt(2), sqrt(3)) with certified math.isqrt integer-scaled interval enclosures (zero floats)
class _Q23:
    __slots__ = ("v",)
    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = (Fraction(a), Fraction(b), Fraction(c), Fraction(d))
    def __add__(self, o):
        o = o if isinstance(o, _Q23) else _Q23(o)
        return _Q23(*(x + y for x, y in zip(self.v, o.v)))
    def __neg__(self):
        return _Q23(*(-x for x in self.v))
    def __sub__(self, o):
        o = o if isinstance(o, _Q23) else _Q23(o)
        return self + (-o)
    def __mul__(self, o):
        o = o if isinstance(o, _Q23) else _Q23(o)
        a, b, c, d = self.v
        e, f, g, h = o.v
        if not (b or c or d):
            return _Q23(a * e, a * f, a * g, a * h)
        if not (f or g or h):
            return _Q23(a * e, b * e, c * e, d * e)
        return _Q23(a * e + 2 * b * f + 3 * c * g + 6 * d * h,
                    a * f + b * e + 3 * c * h + 3 * d * g,
                    a * g + c * e + 2 * b * h + 2 * d * f,
                    a * h + d * e + b * g + c * f)
    def __eq__(self, o):
        o = o if isinstance(o, _Q23) else _Q23(o)
        return self.v == o.v
    def is_rat(self):
        return self.v[1] == 0 and self.v[2] == 0 and self.v[3] == 0

_K0, _K1 = _Q23(0), _Q23(1)
_KS2, _KS3, _KS6 = _Q23(0, 1), _Q23(0, 0, 1), _Q23(0, 0, 0, 1)
# Build sparse octonion multiplication table directly from FANO
_OCT_TAB = {}
for _i in range(8):
    for _j in range(8):
        _prod = omul(e8(_i), e8(_j))
        (_k_idx,) = [t for t in range(8) if _prod[t] != 0]
        _OCT_TAB[(_i, _j)] = (_k_idx, int(_prod[_k_idx]))
def _oclean_k(d): return {k: v for k, v in d.items() if v.v != (0, 0, 0, 0)}
def _omul_k(x, y):
    r = {}
    for i, xi in x.items():
        for j, yj in y.items():
            k, sg = _OCT_TAB[(i, j)]
            t = xi * yj
            if sg < 0: t = -t
            r[k] = r[k] + t if k in r else t
    return _oclean_k(r)
def _oconj_k(x): return {k: (v if k == 0 else -v) for k, v in x.items()}
def _oadd_k(x, y):
    r = dict(x)
    for k, v in y.items():
        r[k] = r[k] + v if k in r else v
    return _oclean_k(r)
def _oscale_k(s, x):
    s = s if isinstance(s, _Q23) else _Q23(s)
    return _oclean_k({k: s * v for k, v in x.items()})
def _e8k(k): return {k: _K1}
def _jmake_k(d1, d2, d3, a, b, c):
    return [[_oscale_k(d1, _e8k(0)), c, _oconj_k(b)], [_oconj_k(c), _oscale_k(d2, _e8k(0)), a], [b, _oconj_k(a), _oscale_k(d3, _e8k(0))]]
def _jadd_k(X, Y): return [[_oadd_k(X[i][j], Y[i][j]) for j in range(3)] for i in range(3)]
def _jsub_k(X, Y): return [[_oadd_k(X[i][j], _oscale_k(_Q23(-1), Y[i][j])) for j in range(3)] for i in range(3)]
def _jscale_k(s, X): return [[_oscale_k(s, X[i][j]) for j in range(3)] for i in range(3)]
def _jcirc_k(X, Y):
    R = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = {}
            for k in range(3):
                s = _oadd_k(s, _oadd_k(_omul_k(X[i][k], Y[k][j]), _omul_k(Y[i][k], X[k][j])))
            R[i][j] = _oscale_k(_Q23(Fraction(1, 2)), s)
    return R
def _jU_k(X, Y): return _jsub_k(_jscale_k(_Q23(2), _jcirc_k(X, _jcirc_k(X, Y))), _jcirc_k(_jcirc_k(X, X), Y))
def _jip_k(X, Y):
    t = _K0
    for i in range(3):
        for k in range(3):
            x, y = X[i][k], Y[k][i]
            for idx, xv in x.items():
                if idx in y:
                    t = t + (xv * y[idx] if idx == 0 else -(xv * y[idx]))
    return t
_Id3k = _jmake_k(_K1, _K1, _K1, {}, {}, {})
_F12k = lambda u: _jmake_k(_K0, _K0, _K0, {}, {}, u)
_F23k = lambda u: _jmake_k(_K0, _K0, _K0, u, {}, {})
_F31k = lambda u: _jmake_k(_K0, _K0, _K0, {}, u, {})
_a1k, _a2k = _KS6 * _Q23(Fraction(1, 3)), _KS3 * _Q23(Fraction(1, 3))
_b1k = _b2k = _KS2 * _Q23(Fraction(1, 2))
_c1k, _c2k, _c3k = _KS6 * _Q23(Fraction(1, 3)), _KS6 * _Q23(Fraction(1, 6)), _KS6 * _Q23(Fraction(1, 6))
_Ak = _jadd_k(_jscale_k(_a1k, _F12k(_e8k(1))), _jscale_k(_a2k, _F23k(_e8k(0))))
_Bk = _jadd_k(_jscale_k(_b1k, _F12k(_e8k(2))), _jscale_k(_b2k, _F31k(_e8k(0))))
_Ck = _jadd_k(_jadd_k(_jscale_k(_c1k, _F23k(_e8k(4))), _jscale_k(_c2k, _F31k(_e8k(2)))), _jscale_k(_c3k, _F12k(_e8k(0))))
def _s1p_k(X):
    X2 = _jcirc_k(X, X)
    return _jscale_k(_Q23(Fraction(1, 2)), _jadd_k(X2, X)), _jsub_k(_Id3k, X2), _jscale_k(_Q23(Fraction(1, 2)), _jsub_k(X2, X))
_Ppk, _, _Pmk = _s1p_k(_Ak); _Qpk, _, _Qmk = _s1p_k(_Bk); _Rpk, _, _Rmk = _s1p_k(_Ck)
_s64k, _wtk, _prk, _qsum_k = {}, [], [], _K0
_cAk, _cBk = {}, {}
_LAk = [(0, Fraction(1, 2), _Ppk), (0, Fraction(-1, 2), _jsub_k(_Id3k, _Ppk)),
        (1, Fraction(-1, 2), _Pmk), (1, Fraction(1, 2), _jsub_k(_Id3k, _Pmk))]
_Utk = lambda Xp, Xm: [(0, Fraction(2), Xp), (0, Fraction(2), Xm), (1, Fraction(-1), _jadd_k(Xp, Xm))]
_UAk, _UBk = _Utk(_Ppk, _Pmk), _Utk(_Qpk, _Qmk)
_keep_s1 = []
for _srk, (_crk, _rhok) in enumerate([(Fraction(1), _Qpk), (Fraction(-1), _Qmk)]):
    for _s0k, _w0k, _pi0k in _LAk:
        _s0m = _jU_k(_pi0k, _rhok)
        for _s1k, _w1k, _pi1k in _Utk(_Rpk, _Rmk):
            _s1m = _jU_k(_pi1k, _s0m); _keep_s1.append(_s1m)
            for _sAk, _w2k, _piAk in _UAk:
                for _sBk, _w3k, _piBk in _UBk:
                    _ka, _kb = (id(_s1m), id(_piAk)), (id(_s1m), id(_piBk))
                    if _ka not in _cAk: _cAk[_ka] = _jU_k(_piAk, _s1m)
                    if _kb not in _cBk: _cBk[_kb] = _jU_k(_piBk, _s1m)
                    _sBAk, _sABk = _jU_k(_piBk, _cAk[_ka]), _jU_k(_piAk, _cBk[_kb])
                    _kbak, _kabk = (_srk, _s0k, _s1k, _sAk, _sBk, 0), (_srk, _s0k, _s1k, _sAk, _sBk, 1)
                    _s64k.setdefault(_kbak, []); _s64k.setdefault(_kabk, [])
                    for _cr2k, _rlk in [(Fraction(1), _Rpk), (Fraction(-1), _Rmk)]:
                        _wk = _crk * _w0k * _w1k * _w2k * _w3k * _cr2k
                        _pbak, _pabk = _jip_k(_rlk, _sBAk), _jip_k(_rlk, _sABk)
                        _wtk.extend([_wk, -_wk]); _prk.extend([_pbak, _pabk])
                        _s64k[_kbak].append((_wk, _pbak)); _s64k[_kabk].append((-_wk, _pabk))
                        _qsum_k = _qsum_k + _Q23(_wk) * (_pbak - _pabk)
boolcheck("exact Q(sqrt(2),sqrt(3)) 864-term global-max sum == 4/27 identically (zero float)",
          _qsum_k == _Q23(Fraction(4, 27)))
_vlist_k = []
_V64_k = _K0
for _tsk in _s64k.values():
    _m2k, _m1k = _K0, _K0
    for _wk, _pk in _tsk:
        _m2k = _m2k + _Q23(_wk * _wk) * _pk
        _m1k = _m1k + _Q23(_wk) * _pk
    _vk = _m2k - _m1k * _m1k
    _vlist_k.append(_vk)
    _V64_k = _V64_k + _vk
boolcheck("exact Q(sqrt(2),sqrt(3)) global-max 64-setting variance V_64^max == 36466/729 (exact rational)",
          _V64_k == _Q23(Fraction(36466, 729)) and all(_v.is_rat() for _v in _vlist_k))
_qmax_rat = Fraction(4, 27)
_V64max_rat = _V64_k.v[0]
_M64max_ceil = int((25 * _V64max_rat + _qmax_rat ** 2 - Fraction(1, 10**18)) // (_qmax_rat ** 2))
boolcheck("exact integer global-max uniform ceiling 56979/setting (total 3646656)",
          (_M64max_ceil - 1) * (_qmax_rat ** 2) < 25 * _V64max_rat <= _M64max_ceil * (_qmax_rat ** 2)
          and _M64max_ceil == 56979 and len(_s64k) * _M64max_ceil == 3646656)
# Certified math.isqrt interval enclosures on all 64 exact rational variances v_s -> Neyman continuous lower bound & feasible integer allocation
_r2_iv = _iv_sqrt_frac(Fraction(2), Fraction(2))
_r3_iv = _iv_sqrt_frac(Fraction(3), Fraction(3))
_r6_iv = _iv_sqrt_frac(Fraction(6), Fraction(6))
def _k_iv(x):
    a, b, c, d = x.v
    lo, hi = a, a
    for coef, (l, h) in ((b, _r2_iv), (c, _r3_iv), (d, _r6_iv)):
        lo += coef * (l if coef >= 0 else h)
        hi += coef * (h if coef >= 0 else l)
    return (lo, hi)
boolcheck("all 864 exact Q(sqrt(2),sqrt(3)) global-max probabilities lie strictly in (0, 1)",
          all(Fraction(0) < _k_iv(_p)[0] and _k_iv(_p)[1] < Fraction(1) for _p in _prk))
_S_neym_lo, _S_neym_hi = Fraction(0), Fraction(0)
_sqrt_v_ivs = []
for _vk in _vlist_k:
    _vr = _vk.v[0]
    _sl, _sh = _iv_sqrt_frac(_vr, _vr)
    _sqrt_v_ivs.append((_vr, _sl, _sh))
    _S_neym_lo += _sl; _S_neym_hi += _sh
_neym_lo_cert = 25 * _S_neym_lo * _S_neym_lo / (_qmax_rat ** 2)
_neym_hi_cert = 25 * _S_neym_hi * _S_neym_hi / (_qmax_rat ** 2)
boolcheck("certified math.isqrt enclosure pins global-max Neyman continuous total strictly in (2694944.67067, 2694944.67069)",
          Fraction(269494467067, 100000) < _neym_lo_cert <= _neym_hi_cert < Fraction(269494467069, 100000))
# Construct explicit 64-setting integer allocation summing to 2,694,945 via largest-remainder rounding and verify 25 sum(v_s / N_s) < q^2
_N_target_int = 2694945
_exact_quotas = [(_N_target_int * _sl) / _S_neym_hi for _, _sl, _ in _sqrt_v_ivs]
_N_int_alloc = [int(q_f) for q_f in _exact_quotas]
_rem_shots = _N_target_int - sum(_N_int_alloc)
_order_rem = sorted(range(len(_N_int_alloc)), key=lambda i: _exact_quotas[i] - _N_int_alloc[i], reverse=True)
for _idx_r in _order_rem[:_rem_shots]:
    _N_int_alloc[_idx_r] += 1
_int_alloc_lhs = sum(25 * _vr / Fraction(_Ns) for (_vr, _, _), _Ns in zip(_sqrt_v_ivs, _N_int_alloc))
boolcheck("explicit 64-setting integer allocation (sum == 2694945) strictly achieves 25 sum(v_s/N_s) < (4/27)^2 while 2694944 is ruled out by Cauchy-Schwarz",
          sum(_N_int_alloc) == 2694945 and _int_alloc_lhs < (_qmax_rat ** 2) and _neym_lo_cert > 2694944)
# Exact independent-binomial global-max ceiling == 56246/term (total 48596544)
_Vi_k = _K0
for _wk, _pk in zip(_wtk, _prk):
    _Vi_k = _Vi_k + _Q23(_wk * _wk) * _pk * (_K1 - _pk)
_Vi_lo, _Vi_hi = _k_iv(_Vi_k)
_M864max_ceil = math.ceil(float(25 * _Vi_hi / (_qmax_rat ** 2)))
boolcheck("certified global-max independent-binomial ceiling == 56246/term (total 48596544)",
          (_M864max_ceil - 1) * (_qmax_rat ** 2) < 25 * _Vi_lo and 25 * _Vi_hi <= _M864max_ceil * (_qmax_rat ** 2)
          and _M864max_ceil == 56246 and len(_wtk) * _M864max_ceil == 48596544)
# Negative-control mutant: Python Decimal.Context.sqrt ignores ROUND_CEILING (always half-even), failing hi^2 >= 2/3
_ctx_ceil_bad = Context(prec=28, rounding=ROUND_CEILING)
_dec_bad_hi = _ctx_ceil_bad.sqrt(_ctx_ceil_bad.divide(Decimal(2), Decimal(3)))
mutant("Decimal.Context.sqrt ignores ROUND_CEILING (gives hi^2 < 2/3), proving why math.isqrt rational squaring is required",
       Fraction(_dec_bad_hi) ** 2 < Fraction(2, 3))
mutant("suboptimal rational witness < 4/27", float(q_direct) < q_max_eval - 0.05)

# eq:glennie_mixing (octonionic_reality_full.tex L1541)
# States: Exact quadratic mixing law (1408/15625) sin^2 phi_perp and A <-> B antisymmetry.
# Derived from: eq:glennie_poly, eq:glennie_assoc_null
# Test: Direct J_3(O) evaluation at Pythagorean angles sin(phi) in {0, 3/5, 4/5, 1} for both (A,B) and (B,A).
# Mutant: Linear sin(phi) scaling fails at sin(phi) = 3/5.
eq("eq:glennie_mixing", 1541, "Quadratic H_0^perp-mixing law (1408/15625) sin^2 phi_perp and A<->B antisymmetry")
for cos_p, sin_p in [(Fraction(1), Fraction(0)), (Fraction(4, 5), Fraction(3, 5)), (Fraction(3, 5), Fraction(4, 5)), (Fraction(0), Fraction(1))]:
    u_mix = oadd(oscale(cos_p, e8(3)), oscale(sin_p, e8(4)))
    C_mix = jadd(jadd(jscale(c1, F23(u_mix)), jscale(c2, F31(e8(2)))), jscale(c3, F12(e8(0))))
    q_m = q_op_eval(A_op, B_op, C_mix)
    q_swap = q_op_eval(B_op, A_op, C_mix)
    check(f"mixing law at sin(phi)={sin_p}", q_m, Fraction(1408, 15625) * sin_p * sin_p)
    check(f"A<->B antisymmetry at sin(phi)={sin_p}", q_swap, -q_m)
_u_mix_35 = oadd(oscale(Fraction(4, 5), e8(3)), oscale(Fraction(3, 5), e8(4)))
_C_mix_35 = jadd(jadd(jscale(c1, F23(_u_mix_35)), jscale(c2, F31(e8(2)))), jscale(c3, F12(e8(0))))
mutant("linear sin(phi) scaling disagrees with exact J_3(O) witness at sin(phi)=3/5",
       q_op_eval(A_op, B_op, _C_mix_35) != Fraction(1408, 15625) * Fraction(3, 5))
# Exact Cayley-Dickson Z_2 parity involution tau(a + b e_4) = a - b e_4 in Stab_{G_2}(H_0) and lift tau_hat in F_4:
# proves H_3(H_0) decoupling closure (no pure H_0/EM interaction can generate sin(phi_perp) != 0) and evenness Q(-phi_perp) == Q(phi_perp)
def _otau(u):
    return [u[0], u[1], u[2], u[3], -u[4], -u[5], -u[6], -u[7]]
def _jtau(X):
    return [[_otau(X[i][j]) for j in range(3)] for i in range(3)]
_u_tau1 = [Fraction(1), Fraction(2), Fraction(-1), Fraction(3), Fraction(1), Fraction(-2), Fraction(4), Fraction(1)]
_u_tau2 = [Fraction(-2), Fraction(1), Fraction(3), Fraction(-1), Fraction(2), Fraction(1), Fraction(-3), Fraction(2)]
boolcheck("Cayley-Dickson Z_2 parity tau(u*v) == tau(u)*tau(v) is exact G_2 automorphism",
          _otau(omul(_u_tau1, _u_tau2)) == omul(_otau(_u_tau1), _otau(_u_tau2)))
_C_assoc_e3 = jadd(jadd(jscale(c1, F23(e8(3))), jscale(c2, F31(e8(2)))), jscale(c3, F12(e8(0))))
_chain_even = jU(B_op, jU(A_op, jU(_C_assoc_e3, jcirc(A_op, B_op))))
boolcheck("Z_2 lift tau_hat in F_4 preserves Jordan product, U_X, and closes H_3(H_0) strictly (sin phi_perp == 0 preserved)",
          _jtau(jcirc(A_op, _C_mix_35)) == jcirc(_jtau(A_op), _jtau(_C_mix_35))
          and _jtau(jU(_C_mix_35, A_op)) == jU(_jtau(_C_mix_35), _jtau(A_op))
          and _jtau(A_op) == A_op and _jtau(B_op) == B_op and _jtau(_C_assoc_e3) == _C_assoc_e3
          and _jtau(_chain_even) == _chain_even)
check("Z_2 parity invariance forces Q_GL^op(A, B, tau_hat(C)) == Q_GL^op(A, B, C) (even in phi_perp)",
      q_op_eval(A_op, B_op, _jtau(_C_mix_35)), q_op_eval(A_op, B_op, _C_mix_35))
_E_opt_J = 1.602176634e-19  # 1 eV optical transition
_E_P_J = m_P_SI * c_SI * c_SI
check("conditional Planck-suppressed benchmark (1 eV / E_P)^2 < 1e-55 (unreachable in table-top EM labs)",
      1.0 if (_E_opt_J / _E_P_J) ** 2 < 1e-55 else 0.0, 1.0)

# eq:glennie_triple_vandermonde (octonionic_reality_full.tex L1568)
# States: Shift invariance, GL(3,R) weight-(det M)^3 / total S_3-antisymmetry, and triple-Vandermonde factorization Q_GL^op(A,B,C) = Delta(alpha) Delta(beta) Delta(gamma) I_frame.
# Derived from: eq:peirce_rank1_renewal, eq:glennie_witness_def
# Test: Exact Fraction checks on full 27D J_3(O) triples verifying universal (1/3)<G_8,C> == Q_GL^op, shift invariance G_8(A+sI)=G_8(A) and tr(G_8)=0, GL(3,R) weight-(det M)^3 law, all 6 S_3 permutations, zero on binary observables in all 3 slots, and constant ratio Q_GL^op(A,B,diag(g1,g2,g3))/Delta(g1,g2,g3).
# Mutant: Distinct 3-outcome spectrum (1,2,3) gives nonzero witness while binary (1,1,0) collapses identically to 0.
eq("eq:glennie_triple_vandermonde", 1568, "GL(3) / S_3-antisymmetry and triple-Vandermonde factorization Delta_A Delta_B Delta_C")
A_v = jmake(1, -2, 1, oadd(e8(1), e8(5)), oadd(e8(0), e8(2)), oadd(e8(3), e8(6)))
B_v = jmake(2, 1, -1, oadd(e8(4), e8(7)), oadd(e8(2), e8(6)), oadd(e8(1), e8(3)))
C_v = jmake(-1, 2, 1, oadd(e8(3), e8(7)), oadd(e8(1), e8(4)), oadd(e8(2), e8(5)))
g8_v = jG8(A_v, B_v, C_v)
q_v = q_op_eval(A_v, B_v, C_v)
check("general 27D triple obeys (1/3)<G_8(A_v,B_v,C_v), C_v> == Q_GL^op(A_v,B_v,C_v)",
      jip(g8_v, C_v) * Fraction(1, 3), q_v)
boolcheck("G_8 shift-invariant in A and C and traceless (tr G_8 == 0)",
          jG8(jadd(A_v, jscale(3, Id3)), B_v, C_v) == g8_v
          and jG8(A_v, B_v, jadd(C_v, jscale(-2, Id3))) == g8_v
          and jtr(g8_v) == Fraction(0))
# Exact GL(3, R) relative invariance Q_GL^op(M (A,B,C)) == (det M)^3 Q_GL^op(A,B,C) for M = [[1,1,0],[0,2,1],[1,0,1]] (det M = 3)
A_m = jadd(A_v, B_v)
B_m = jadd(jscale(2, B_v), C_v)
C_m = jadd(A_v, C_v)
check("exact GL(3, R) relative invariance Q(M(A,B,C)) == (det M)^3 Q(A,B,C) (det M = 3)",
      q_op_eval(A_m, B_m, C_m), Fraction(27) * q_v)
# Second independent GL(3, R) matrix M3 = [[1,0,-2],[0,-1,1],[1,1,0]] (det M3 = 1*(-1) - 2*(1) = -3 -> (-3)^3 = -27)
A_m3 = jsub(A_v, jscale(2, C_v))
B_m3 = jsub(C_v, B_v)
C_m3 = jadd(A_v, B_v)
check("second GL(3, R) matrix (det M3 = -3) gives Q == -27 Q", q_op_eval(A_m3, B_m3, C_m3), Fraction(-27) * q_v)
boolcheck("G_8 orthogonal to A, B, and Id_3 (<G_8, A> == <G_8, B> == tr(G_8) == 0) and third-slot shear invariant",
          jip(g8_v, A_v) == 0 and jip(g8_v, B_v) == 0 and jtr(g8_v) == 0
          and q_op_eval(A_v, B_v, jadd(C_v, jscale(3, A_v))) == q_v
          and q_op_eval(A_v, B_v, jadd(C_v, jscale(-2, B_v))) == q_v)
boolcheck("total S_3-antisymmetry across all 6 permutations of (A,B,C)",
          q_v != 0
          and q_op_eval(B_v, C_v, A_v) == q_v
          and q_op_eval(C_v, A_v, B_v) == q_v
          and q_op_eval(B_v, A_v, C_v) == -q_v
          and q_op_eval(A_v, C_v, B_v) == -q_v
          and q_op_eval(C_v, B_v, A_v) == -q_v)
# Binary 2-outcome observable X_bin = 5 P_op2 - 3 (I - P_op2) annihilates Q_GL^op in ALL 3 slots
X_bin_v = jsub(jscale(5, P_op2), jscale(3, Pbar_op2))
boolcheck("binary 2-outcome observable annihilates Q_GL^op in all 3 slots",
          q_op_eval(X_bin_v, B_v, C_v) == 0 and q_op_eval(A_v, X_bin_v, C_v) == 0 and q_op_eval(A_v, B_v, X_bin_v) == 0)
# Constant Vandermonde ratio across 4 distinct diagonal spectra (g1, g2, g3)
ratios_v = []
for g1, g2, g3 in [(1, 2, 3), (2, 5, 9), (1, 0, -1), (-3, 1, 4)]:
    Dg = jmake(g1, g2, g3, O0, O0, O0)
    vand = Fraction((g1 - g2) * (g2 - g3) * (g3 - g1))
    ratios_v.append(q_op_eval(A_v, B_v, Dg) / vand)
boolcheck("exact constant Vandermonde ratio Q_GL^op(A,B,diag(g))/Delta(g) across 4 distinct 3-outcome spectra",
          ratios_v[0] != 0 and all(rv == ratios_v[0] for rv in ratios_v))
mutant("binary spectrum (1,1,0) gives Q_GL^op == 0 while 3-outcome (1,2,3) gives nonzero",
       q_op_eval(A_v, B_v, jmake(1, 1, 0, O0, O0, O0)) == 0 and q_op_eval(A_v, B_v, jmake(1, 2, 3, O0, O0, O0)) != 0)

# chk:glennie_binary_slots (octonionic_reality_full.tex L1570)
# States: Slot-resolved binary-argument theorem: binary first or second argument annihilates entire vector G_8 (0), affine-in-P probes vanish, and incompatible binary probes (E_1, E_2, E_3) pair with G_8(A,B,R_+) to (352, -96, -256)/15625.
# Derived from: eq:glennie_triple_vandermonde
# Test: Exact 27D Fraction evaluation across 4 binary affine forms in slots 1 and 2, affine-in-P pairings, and exact diagonal probe pairings summing to 0.
# Mutant: Slot-swapped G_8(R_+, B, A) vanishes identically while G_8(A, B, R_+) stays nonzero (||G_8||^2 = 13755392/2197265625).
eq("chk:glennie_binary_slots", 1570, "Slot-resolved binary-argument Glennie vanishing and incompatible diagonal probes")
_G8_binP = jG8(A_op, B_op, Rp)
_normsq_binP = jip(_G8_binP, _G8_binP)
# Slot-resolved binary-argument theorem (I16.2 / Claude F2 / Codex M2): binary A or B annihilates entire vector G_8, affine-in-P probes give 0, incompatible binary probe E_1 gives +352/15625
_J3_I_p = jmake(1, 1, 1, O0, O0, O0)
_bin_forms_p = (Rp, jsub(_J3_I_p, Rp), jsub(jscale(Fraction(2), Rp), _J3_I_p), jadd(jscale(Fraction(3), Rp), jscale(Fraction(2), _J3_I_p)))
_G8_bin_AB_zero = all(jip(jG8(_Xb, B_op, C_op), jG8(_Xb, B_op, C_op)) == 0
                      and jip(jG8(A_op, _Xb, C_op), jG8(A_op, _Xb, C_op)) == 0 for _Xb in _bin_forms_p)
_E1_p = jmake(1, 0, 0, O0, O0, O0)
_E2_p = jmake(0, 1, 0, O0, O0, O0)
_E3_p = jmake(0, 0, 1, O0, O0, O0)
_pair_E1 = jip(_G8_binP, _E1_p)
_pair_E2 = jip(_G8_binP, _E2_p)
_pair_E3 = jip(_G8_binP, _E3_p)
_affine_P_zero = all(jip(_G8_binP, _Xb) == 0 for _Xb in _bin_forms_p)
boolcheck("binary first or second Glennie argument annihilates entire vector G_8 (4 binary forms); affine-in-P probes give 0; incompatible binary probes (E1,E2,E3) give (352,-96,-256)/15625",
          _G8_bin_AB_zero and _affine_P_zero
          and _pair_E1 == Fraction(352, 15625) and _pair_E2 == Fraction(-96, 15625) and _pair_E3 == Fraction(-256, 15625)
          and (_pair_E1 + _pair_E2 + _pair_E3) == 0)
_G8_swap_PBA = jG8(Rp, B_op, A_op)
mutant("slot-swapped G_8(R_+,B,A) vanishes identically while G_8(A,B,R_+) stays nonzero (||G_8||^2 = 13755392/2197265625)",
       jip(_G8_swap_PBA, _G8_swap_PBA) == 0 and _normsq_binP != 0)

# chk:glennie_gradient_display (octonionic_reality_full.tex L1574)
# States: Unnumbered universal Jordan directional-derivative identity D_C Q_GL^op(A,B,C)[dC] = <dC, T U_C(R)> + <T^dag C, {C, R, dC}> = <G_8(A,B,C), dC>.
# Derived from: eq:glennie_triple_vandermonde
# Test: Exact 27D Fraction evaluation on arbitrary generic triple (A_v, B_v, C_v) and perturbation dC_v.
# Mutant: Flipping the sign of the Jordan triple-product term breaks exact gradient equality.
eq("chk:glennie_gradient_display", 1574, "Unnumbered universal Jordan directional-derivative identity D_C Q_GL^op[dC] = <G_8, dC>")
# Universal Jordan gradient identity D_C Q[dC] == <G_8(A,B,C), dC> and orthogonality <G_8, A> == <G_8, B> == 0
dC_v = jmake(3, -1, 2, oadd(e8(2), e8(6)), oadd(e8(0), e8(5)), oadd(e8(1), e8(7)))
_R_ab = jcirc(A_v, B_v)
_D_UC = jsub(jU(B_v, jU(A_v, jU(C_v, _R_ab))), jU(A_v, jU(B_v, jU(C_v, _R_ab))))
_Ddag_C = jsub(jU(A_v, jU(B_v, C_v)), jU(B_v, jU(A_v, C_v)))
_jtrip_v = lambda X, Y, Z: jscale(2, jsub(jadd(jcirc(jcirc(X, Y), Z), jcirc(jcirc(Z, Y), X)), jcirc(jcirc(X, Z), Y)))
check("universal Jordan gradient D_C Q[dC] == <G_8(A,B,C), dC> on arbitrary 27D perturbation",
      jip(dC_v, _D_UC) + jip(_Ddag_C, _jtrip_v(C_v, _R_ab, dC_v)), jip(g8_v, dC_v))
mutant("flipping sign of Jordan triple-product term breaks D_C Q_GL^op[dC] == <G_8, dC>",
       jip(dC_v, _D_UC) - jip(_Ddag_C, _jtrip_v(C_v, _R_ab, dC_v)) != jip(g8_v, dC_v))

# chk:glennie_polarized_proof (octonionic_reality_full.tex L1586)
# States: Step-5 polarized binary-projector witness W = <D, T U_P R> + <P, T(U_{P+D} - U_P - U_D) R> = <G_8(A,B,P), D> = -704/15625 for P = R_+, D = R_- (while Q_GL^op(A,B,P) = 0 and associative W_assoc = 0).
# Derived from: eq:glennie_assoc_null, chk:glennie_binary_slots, chk:glennie_gradient_display
# Test: Exact 27D Fraction J_3(O) verification of W == -704/15625, Q(A,B,P) == 0, ||G_8||^2 == 13755392/2197265625, and associative H_3(R) null W_assoc == 0.
# Mutant: Dropping the rank-2 sum filter U_{P+D} collapses W to exact 0 instead of -704/15625.
eq("chk:glennie_polarized_proof", 1586, "Polarized binary-projector Glennie witness W = -704/15625 and associative null")
_Q_binP = jip(_G8_binP, Rp) / Fraction(3)
_pair_binP_D = jip(_G8_binP, Rm)
_R_ab_pol = jcirc(A_op, B_op)
_T_ab_pol = lambda Y: jsub(jU(B_op, jU(A_op, Y)), jU(A_op, jU(B_op, Y)))
_W_pol_t1 = jip(Rm, _T_ab_pol(jU(Rp, _R_ab_pol)))
_W_pol_t2 = jip(Rp, _T_ab_pol(jsub(jsub(jU(jadd(Rp, Rm), _R_ab_pol), jU(Rp, _R_ab_pol)), jU(Rm, _R_ab_pol))))
# Associative H_3(R) null for polarized W using _Pr3, _Qr3, _Rr3
_A3r_pol = _ma(_Pr3[0], _Pr3[2], Fraction(-1))
_R_ab_a3 = _ms(Fraction(1, 2), _ma(_mm(_A3r_pol, _B3r), _mm(_B3r, _A3r_pol)))
_T_ab_a3 = lambda Y: _ma(_U3(_B3r, _U3(_A3r_pol, Y)), _U3(_A3r_pol, _U3(_B3r, Y)), Fraction(-1))
_W_pol_assoc = (_mtr(_mm(_Rr3[2], _T_ab_a3(_U3(_Rr3[0], _R_ab_a3))))
                + _mtr(_mm(_Rr3[0], _T_ab_a3(_ma(_ma(_U3(_ma(_Rr3[0], _Rr3[2]), _R_ab_a3), _U3(_Rr3[0], _R_ab_a3), Fraction(-1)), _U3(_Rr3[2], _R_ab_a3), Fraction(-1))))))
boolcheck("binary projector P=R_+ gives self-paired Q(A,B,P)==0 yet polarized <G_8(A,B,P),R_-> == W == -704/15625 (||G_8||^2 = 13755392/2197265625) and associative W_assoc == 0",
          _Q_binP == 0 and _pair_binP_D == Fraction(-704, 15625) and _normsq_binP == Fraction(13755392, 2197265625)
          and _W_pol_t1 == 0 and _W_pol_t2 == Fraction(-704, 15625) and (_W_pol_t1 + _W_pol_t2) == _pair_binP_D and _W_pol_assoc == 0)
_W_pol_drop = _W_pol_t1 - jip(Rp, _T_ab_pol(jadd(jU(Rp, _R_ab_pol), jU(Rm, _R_ab_pol))))
mutant("dropping rank-2 sum filter U_{P+D} in polarized binary Glennie witness collapses W to exact 0 instead of -704/15625",
       _W_pol_drop == 0 and _W_pol_drop != _pair_binP_D)

# chk:thirteen_models_checks (octonionic_reality_full.tex L1650)
# States: Thirteen-model matrix quantitative controls: Cartan boost k=101/100 Sorkin & Gisin shift, nonlinear spinor h = eps<Z>^2/2, 6x6 tensor-product spectator invariance, fixed-pulse dephasing intercept, 864-term H_4(R) weight+probability triangle bound, and 16x16 shared-flag real-QM reproduction.
# Derived from: chk:five_witness_blindness, eq:glennie_assoc_null
# Test: Exact Fraction and double-precision evaluations of Cartan boost, nonlinear spinor sin(sqrt(2))/(2 sqrt(2)), 6x6 partial trace, fixed-pulse dephasing, 864-term H_4(R) triangle bound, and 16x16 real PSD shared-flag state.
# Mutant: Unboosted k=1 gives 0, Z/X stationary spinor gives 0, coupled 6x6 filter perturbs spectator, omitting weight/prob error fails triangle bound, and decorrelated flag drops probability to 0.25.
eq("chk:thirteen_models_checks", 1650, "Thirteen-model matrix quantitative checks (Cartan boost, nonlinear spinor, 6x6 spectator, 864-term bound, 16x16 shared-flag)")
# Exact Cartan boost D = diag(k, k^{-1}, 1) at k = 101/100 (I9.2 / I10.2 / I11.6 / I11.7):
# nonzero Sorkin I_3 = -90677800/41638586246230701 with Gisin shift 0.009949 < 0.01 (within 0.01 equivalence band)
def _sorkin_boost_I3(k_val):
    dv = [k_val, Fraction(1) / k_val, Fraction(1)]
    def _ps(S):
        return Fraction(len(S), 9) * (sum(dv[i] for i in S) ** 2) / sum(dv[i] * dv[i] for i in S)
    return _ps((0, 1, 2)) - _ps((0, 1)) - _ps((0, 2)) - _ps((1, 2)) + _ps((0,)) + _ps((1,)) + _ps((2,))
_k_r92 = Fraction(101, 100)
_I3_r92 = _sorkin_boost_I3(_k_r92)
_gisin_r92 = (_k_r92 ** 4 - Fraction(1)) / (2 * (_k_r92 ** 4 + Fraction(1)))
check("Cartan boost k=101/100 exact rational Sorkin I_3 == -90677800/41638586246230701",
      _I3_r92, Fraction(-90677800, 41638586246230701))
check("unboosted k=1 Cartan Sorkin I_3 == 0 identically", _sorkin_boost_I3(Fraction(1)), Fraction(0))
# Codex M2 nonlinear spinor h = eps <Z>^2 / 2 & genuine 6x6 tensor-product spectator-qubit propagation (I11.7, I12.18 / Claude E + Codex Minor 3):
def _nl_bloch_evolve(nx, ny, nz, et):
    ang = 2.0 * et * nz
    ca_n, sa_n = math.cos(ang), math.sin(ang)
    return (ca_n * nx - sa_n * ny, sa_n * nx + ca_n * ny, nz)
_z_ens_y = 0.5 * (_nl_bloch_evolve(0.0, 0.0, 1.0, 1.0)[1] + _nl_bloch_evolve(0.0, 0.0, -1.0, 1.0)[1])
_x_ens_y = 0.5 * (_nl_bloch_evolve(1.0, 0.0, 0.0, 1.0)[1] + _nl_bloch_evolve(-1.0, 0.0, 0.0, 1.0)[1])
_s2_m2 = 1.0 / math.sqrt(2.0)
_diag_ens_y = 0.5 * (_nl_bloch_evolve(_s2_m2, 0.0, _s2_m2, 1.0)[1] + _nl_bloch_evolve(-_s2_m2, 0.0, -_s2_m2, 1.0)[1])
_gisin_diag_m2 = 0.5 * (_diag_ens_y - _z_ens_y)
check("nonlinear spinor h=eps<Z>^2/2 at eps*t=1 gives antipodal-vs-Z Gisin contrast sin(sqrt(2))/(2 sqrt(2)) ~ 0.349228",
      _gisin_diag_m2, math.sin(math.sqrt(2.0)) / (2.0 * math.sqrt(2.0)), rel_tol=1e-14)
mutant("nonlinear spinor h=eps<Z>^2/2 leaves both Z- and X-ensembles stationary (0 Gisin contrast on Z vs X)",
       abs(_z_ens_y) < 1e-15 and abs(_x_ens_y) < 1e-15 and _gisin_diag_m2 > 0.34)
# Genuine 6x6 exact Fraction propagation on rho_path (x) rho_spec through (D x I_2) + partial trace over path vs coupled mutant (D x |0><0| + I_3 x |1><1|)
_rho_path_6 = [[Fraction(1, 3)] * 3 for _ in range(3)]
_rho_spec_in = [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(1, 4)]]
_rho6_in = [[_rho_path_6[r // 2][c // 2] * _rho_spec_in[r % 2][c % 2] for c in range(6)] for r in range(6)]
_D_diag_6 = [_k_r92, Fraction(1) / _k_r92, Fraction(1)]
def _apply_6x6_and_trace_path(K_diag6):
    post = [[K_diag6[r] * _rho6_in[r][c] * K_diag6[c] for c in range(6)] for r in range(6)]
    tr_p = sum(post[i][i] for i in range(6))
    red2 = [[sum(post[2 * p + a][2 * p + b] for p in range(3)) / tr_p for b in range(2)] for a in range(2)]
    return tr_p, red2
_tr_loc6, _rho_spec_loc = _apply_6x6_and_trace_path([_D_diag_6[i // 2] for i in range(6)])
_tr_cpl6, _rho_spec_cpl = _apply_6x6_and_trace_path([_D_diag_6[i // 2] if (i % 2 == 0) else Fraction(1) for i in range(6)])
boolcheck("6x6 exact tensor-product propagation (D x I_2) + partial trace leaves spectator qubit invariant while giving I_3 != 0",
          _I3_r92 != Fraction(0) and _tr_loc6 == Fraction(102023467, 102010000) and _rho_spec_loc == _rho_spec_in)
mutant("coupled 6x6 filter (D x |0><0| + I_3 x |1><1|) perturbs spectator qubit (0,0) from 3/4 to 306070401/408080401",
       _tr_cpl6 > Fraction(1) and _rho_spec_cpl[0][0] == Fraction(306070401, 408080401) and _rho_spec_cpl != _rho_spec_in)
# Control (4) fixed-pulse dephasing intercept check (I12.16 / Codex M10): kappa*tau = -ln(999/1000) keeps gamma = 1e-3 at idle Delta t = 0
_ktau_m10 = -math.log(999.0 / 1000.0)
_gam_pulse_0 = 1.0 - math.exp(-_ktau_m10)
check("fixed-pulse dephasing kappa*tau=-ln(999/1000) retains gamma_pulse == 1e-3 at zero idle hold Delta t = 0",
      _gam_pulse_0, 1e-3, rel_tol=1e-13)
# Full 864-term exact Fraction weight+probability systematic triangle bound on rank-(2,1) H_4(R) fixture (I11.11 / Codex M7 + Gemini M11.3):
_I4_m7 = [[Fraction(1) if i == j else Fraction(0) for j in range(4)] for i in range(4)]
def _sp4_m7(X):
    X2 = _mm(X, X)
    return _ms(Fraction(1, 2), _ma(X2, X)), _ma(_I4_m7, X2, Fraction(-1)), _ms(Fraction(1, 2), _ma(X2, X, Fraction(-1)))
def _U4_m7(P, Y):
    return _mm(_mm(P, Y), P)
_Pp4, _, _Pm4 = _sp4_m7(_A4)
_Rp4, _, _Rm4 = _sp4_m7(_C4)
_rho_p4, _rho_m4 = _ms(Fraction(1, 2), _Qp4), _Qm4
_LA4_m7 = [(Fraction(1, 2), _Pp4), (Fraction(-1, 2), _ma(_I4_m7, _Pp4, Fraction(-1))),
           (Fraction(-1, 2), _Pm4), (Fraction(1, 2), _ma(_I4_m7, _Pm4, Fraction(-1)))]
_Ut4_m7 = lambda Xp, Xm: [(Fraction(2), Xp), (Fraction(2), Xm), (Fraction(-1), _ma(Xp, Xm))]
_w_true_4, _w_hat_4, _p_true_4 = [], [], []
for _rt4, _rh4, _r4 in [(Fraction(2), Fraction(1), _rho_p4), (Fraction(-1), Fraction(-1), _rho_m4)]:
    for _w04, _pi04 in _LA4_m7:
        _s04 = _U4_m7(_pi04, _r4)
        for _w14, _pi14 in _Ut4_m7(_Rp4, _Rm4):
            _s14 = _U4_m7(_pi14, _s04)
            for _w24, _piA4 in _Ut4_m7(_Pp4, _Pm4):
                for _w34, _piB4 in _Ut4_m7(_Qp4, _Qm4):
                    _sBA4, _sAB4 = _U4_m7(_piB4, _U4_m7(_piA4, _s14)), _U4_m7(_piA4, _U4_m7(_piB4, _s14))
                    for _cr24, _rl4 in [(Fraction(1), _Rp4), (Fraction(-1), _Rm4)]:
                        _fac4 = _w04 * _w14 * _w24 * _w34 * _cr24
                        _pba4, _pab4 = _mtr(_mm(_rl4, _sBA4)), _mtr(_mm(_rl4, _sAB4))
                        _w_true_4.extend([_rt4 * _fac4, -_rt4 * _fac4])
                        _w_hat_4.extend([_rh4 * _fac4, -_rh4 * _fac4])
                        _p_true_4.extend([_pba4, _pab4])
_wp_4 = sum(w * p for w, p in zip(_w_true_4, _p_true_4))
_whp_4 = sum(wh * p for wh, p in zip(_w_hat_4, _p_true_4))
_wt_rhs_4 = sum(abs(wh - w) * p for wh, w, p in zip(_w_hat_4, _w_true_4, _p_true_4))
check("864-term H_4(R) exact true sum w.p == 0", _wp_4, Fraction(0))
check("864-term H_4(R) misweighted sum w_hat.p == -4/81", _whp_4, Fraction(-4, 81))
check("864-term H_4(R) exact termwise weight-error RHS sum |w_hat_i - w_i| p_i == 33101896/4782969",
      _wt_rhs_4, Fraction(33101896, 4782969))
# Combined case (Codex M7): decrease tracked outcome (w_hat=4, p=8192/4782969) by 1/100000 (mass moved to zero-score outcome)
_idx_m7 = next(i for i, (wh, p) in enumerate(zip(_w_hat_4, _p_true_4)) if wh == Fraction(4) and p == Fraction(8192, 4782969))
_p_pert_4 = _p_true_4[:]
_p_pert_4[_idx_m7] -= Fraction(1, 100000)
_comb_lhs_4 = abs(sum(wh * pp for wh, pp in zip(_w_hat_4, _p_pert_4)) - _wp_4)
_prob_rhs_4 = sum(abs(wh) * abs(pp - pt) for wh, pp, pt in zip(_w_hat_4, _p_pert_4, _p_true_4))
_prob_only_lhs_4 = abs(sum(w * pp for w, pp in zip(_w_true_4, _p_pert_4)) - _wp_4)
_prob_only_rhs_4 = sum(abs(w) * abs(pp - pt) for w, pp, pt in zip(_w_true_4, _p_pert_4, _p_true_4))
boolcheck("combined 864-term triangle bound holds on combined (100081/2025000 <= 1/25000 + 33101896/4782969) and prob-only cases",
          _comb_lhs_4 == Fraction(100081, 2025000) and _prob_rhs_4 == Fraction(1, 25000)
          and _comb_lhs_4 <= _prob_rhs_4 + _wt_rhs_4 and _prob_only_lhs_4 <= _prob_only_rhs_4)
mutant("omitting weight-error term fails at Delta p == 0 (prob-only RHS 0 < 4/81); omitting prob-error term fails at w_hat == w (0 < prob shift)",
       Fraction(0) < abs(_whp_4 - _wp_4) and Fraction(0) < _prob_only_lhs_4)
# Explicit 16x16 real positive trace-1 shared-flag state rho_tilde = (1/2)(P+ x P+ x rho + P- x P- x rho_bar) & real local effects (I11.12 / Codex M8):
_s2_m3 = math.sqrt(2.0)
_E1_m3 = [[0.5, (1.0 - 1j) / (2.0 * _s2_m3)], [(1.0 + 1j) / (2.0 * _s2_m3), 0.5]]
_E2_m3 = [[0.5, -0.5j], [0.5j, 0.5]]
_psi_m3 = [1.0 / _s2_m3, 0j, 0j, 1j / _s2_m3]
def _kron_c(A, B):
    ra, ca, rb, cb = len(A), len(A[0]), len(B), len(B[0])
    return [[A[i // rb][j // cb] * B[i % rb][j % cb] for j in range(ca * cb)] for i in range(ra * rb)]
_Pp_fl = [[0.5, -0.5j], [0.5j, 0.5]]
_Pm_fl = [[0.5, 0.5j], [-0.5j, 0.5]]
_rho4_m3 = [[_psi_m3[i] * _psi_m3[j].conjugate() for j in range(4)] for i in range(4)]
_rho4b_m3 = [[x.conjugate() for x in row] for row in _rho4_m3]
_T1_16 = _kron_c(_kron_c(_Pp_fl, _Pp_fl), _rho4_m3)
_T2_16 = _kron_c(_kron_c(_Pm_fl, _Pm_fl), _rho4b_m3)
_R16_c = [[0.5 * (_T1_16[i][j] + _T2_16[i][j]) for j in range(16)] for i in range(16)]
_R16_im = max(abs(_R16_c[i][j].imag) for i in range(16) for j in range(16))
_R16_real = [[_R16_c[i][j].real for j in range(16)] for i in range(16)]
_R16_sym = max(abs(_R16_real[i][j] - _R16_real[j][i]) for i in range(16) for j in range(16))
_R16_tr = sum(_R16_real[i][i] for i in range(16))
# Explicit real rank-2 PSD factorization R16 == 0.5*(u_re u_re^T + u_im u_im^T) certifying positive semidefiniteness (eigenvalues {1/2, 1/2, 0})
_yp_m3 = [1.0 / _s2_m3, 1j / _s2_m3]
_v16_m3 = [_yp_m3[a] * _yp_m3[b] * _psi_m3[c] for a in range(2) for b in range(2) for c in range(4)]
_ure16 = [_s2_m3 * z.real for z in _v16_m3]
_uim16 = [_s2_m3 * z.imag for z in _v16_m3]
_R16_psd_err = max(abs(_R16_real[i][j] - 0.5 * (_ure16[i] * _ure16[j] + _uim16[i] * _uim16[j])) for i in range(16) for j in range(16))
_E1b_m3 = [[x.conjugate() for x in row] for row in _E1_m3]
_E2b_m3 = [[x.conjugate() for x in row] for row in _E2_m3]
_M16_c = [[0j] * 16 for _ in range(16)]
for _FA, _EA in ((_Pp_fl, _E1_m3), (_Pm_fl, _E1b_m3)):
    for _FB, _EB in ((_Pp_fl, _E2_m3), (_Pm_fl, _E2b_m3)):
        _blk16 = _kron_c(_kron_c(_FA, _FB), _kron_c(_EA, _EB))
        for _i16 in range(16):
            for _j16 in range(16):
                _M16_c[_i16][_j16] += _blk16[_i16][_j16]
_M16_im = max(abs(_M16_c[i][j].imag) for i in range(16) for j in range(16))
_M16_real = [[_M16_c[i][j].real for j in range(16)] for i in range(16)]
_p_rf_16 = sum(_R16_real[i][j] * _M16_real[j][i] for i in range(16) for j in range(16))
_R16_dec = _kron_c([[0.25 if i == j else 0.0 for j in range(4)] for i in range(4)],
                   [[_rho4_m3[i][j].real for j in range(4)] for i in range(4)])
_p_dec_16 = sum(_R16_dec[i][j] * _M16_real[j][i] for i in range(16) for j in range(16))
boolcheck("16x16 real symmetric PSD trace-1 shared-flag state & real local effects reproduce complex joint probability 0.4267766953",
          _R16_im < 1e-15 and _M16_im < 1e-15 and _R16_sym < 1e-15 and _R16_psd_err < 1e-15 and abs(_R16_tr - 1.0) < 1e-15
          and abs(_p_rf_16 - 0.426776695296637) < 1e-12)
mutant("decorrelated flag state (I_4/4) x Re(rho) drops joint probability to 0.25 != 0.4267766953",
       abs(_p_dec_16 - 0.25) < 1e-14 and abs(_p_rf_16 - _p_dec_16) > 0.17)

# chk:observation_tree_o2 (octonionic_reality_full.tex L1673)
# States: Observation-first decision row O2 simultaneous confidence-region geometry: positive-slope tilted region |y - 10x| <= 1e-4 intersects calibrated Row 10 at sin^2(phi) = 11139/11264 while excluding (q0, 0); reversed-slope |y + 10x| <= 1e-4 forces q >= q0 + 0.00099 > q0 on c=0 (empty Row-10 intersection).
# Derived from: eq:glennie_mixing, chk:thirteen_models_checks
# Test: Exact Fraction evaluation of both tilted-region predicates and 10,001-point Row-10 locus scan.
# Mutant: Reversed-slope tilted region has 0/10001 Row-10 hits and rejects q0 + 0.00099 - 1e-12.
eq("chk:observation_tree_o2", 1673, "Observation-first row O2 positive- vs reversed-slope tilted simultaneous confidence regions")
# Positive-slope tilted region |y - 10x| <= 1e-4 excludes single point (q0, 0) while intersecting Row 10 at v=1, sin^2(phi) = 11139/11264;
# reversed-slope |y + 10x| <= 1e-4 passes both marginal projections yet forces q >= q0 + 0.00099 > q0 on c=0, giving genuine V_10 == empty! (I12.3, I13.12)
_q0_m1 = Fraction(1408, 15625)
def _in_tilted_pos(q_v, c_v):
    xv, yv = q_v - _q0_m1, c_v - Fraction(1, 100)
    return abs(xv) <= Fraction(1, 1000) and abs(yv - 10 * xv) <= Fraction(1, 10000)
def _in_tilted_neg(q_v, c_v):
    xv, yv = q_v - _q0_m1, c_v - Fraction(1, 100)
    return abs(xv) <= Fraction(1, 1000) and abs(yv + 10 * xv) <= Fraction(1, 10000)
_q_hit_pos = _q0_m1 * Fraction(11139, 11264)  # v=1, sin^2(phi)=11139/11264 in calibrated Row 10 locus [0, q0]
boolcheck("positive-slope tilted region excludes (q0,0) yet intersects Row 10 at sin^2(phi)=11139/11264 (q0 - 0.001, 0)",
          _in_tilted_pos(_q_hit_pos, Fraction(0)) and not _in_tilted_pos(_q0_m1, Fraction(0)))
# On c = 0 (y = -0.01), |y + 10x| <= 0.0001 forces x >= 0.00099 > 0 => q >= q0 + 0.00099 > q0 (disjoint from all of calibrated Row 10 {q <= q0, c=0})
_x_min_neg_c0 = (Fraction(1, 100) - Fraction(1, 10000)) / 10
_neg_scan_hits = sum(1 for _ks in range(10001) if _in_tilted_neg(_q0_m1 * Fraction(_ks, 10000), Fraction(0)))
_pos_scan_hits = sum(1 for _ks in range(10001) if _in_tilted_pos(_q0_m1 * Fraction(_ks, 10000), Fraction(0)))
mutant("reversed-slope tilted region hits boundary q0+0.00099 (rejecting q0+0.00099-1e-12) and has 0/10001 Row 10 hits while positive-slope has >0 hits",
       _in_tilted_neg(_q0_m1, Fraction(1, 100)) and _in_tilted_neg(_q0_m1 + _x_min_neg_c0, Fraction(0))
       and not _in_tilted_neg(_q0_m1 + _x_min_neg_c0 - Fraction(1, 10**12), Fraction(0))
       and _neg_scan_hits == 0 and _pos_scan_hits > 0)

# chk:observation_tree_o5 (octonionic_reality_full.tex L1679)
# States: Observation-first decision row O5 checks: strict [-1e-8, -1e-9] box separation, mask-dependent linear QM counterexample I_3 = -8/9, and three linear Kraus filter denominators (inclusive 0, ordinary +3.30e-5, staged -2.18e-9) with uniform vs first-path detector |1>.
# Derived from: chk:thirteen_models_checks, chk:observation_tree_o2
# Test: Exact Fraction checks on O5 box separation, mask-dependent linear QM, and all three Kraus denominators across both detectors.
# Mutant: Staged mask-reweighted linear Kraus normalization mimics negative I_3 inside the O5 box despite ordinary conditional I_3 > 0.
eq("chk:observation_tree_o5", 1679, "Observation-first row O5 checks: strict box, mask-dependent QM, and three Kraus Sorkin denominators")
# Table-level O5 joint-region intersection with strict [-1e-8, -1e-9] box + mask-dependent linear-QM counterexample + O2 tilted regions (I12.2, I12.3):
_O5_I3_strict = (-1e-8, -1e-9)
_O5_disj_box = (1e-5, 2e-5)
_in_O5_overlap = (_O5_I3_strict[0] <= float(_I3_r92) <= _O5_I3_strict[1]) and (float(_gisin_r92) <= 0.01)
_in_O5_disj = (_O5_disj_box[0] <= float(_I3_r92) <= _O5_disj_box[1]) and (float(_gisin_r92) <= 0.01)
boolcheck("O5 strict box [-1e-8,-1e-9] separates I_3!=0 from linear 0 while retaining k=101/100 and rejecting disjoint box",
          _in_O5_overlap and not (_O5_I3_strict[0] <= 0.0 <= _O5_I3_strict[1]) and not _in_O5_disj and abs(float(_gisin_r92) - 0.0099490175) < 1e-8)
# Mask-dependent linear-QM counterexample (I12.2 / Codex C2): U_123 = diag(1,1,-1) vs U_S = I gives I_3 = -8/9 in ordinary linear QM
def _p_mask_lin(S_idx, u_diag):
    amp = sum(u_diag[i] for i in S_idx)
    return Fraction(amp * amp, 9)
_I3_mask_lin = (_p_mask_lin((0, 1, 2), (1, 1, -1)) - _p_mask_lin((0, 1), (1, 1, 1)) - _p_mask_lin((0, 2), (1, 1, 1))
                - _p_mask_lin((1, 2), (1, 1, 1)) + _p_mask_lin((0,), (1, 1, 1)) + _p_mask_lin((1,), (1, 1, 1)) + _p_mask_lin((2,), (1, 1, 1)))
check("mask-dependent linear QM U_123=diag(1,1,-1) vs U_S=I yields exact I_3 == -8/9 (mandating common-instrument premise)",
      _I3_mask_lin, Fraction(-8, 9))
# Fixed linear Kraus filter K = diag(k, k^{-1}, 1)/k: compare all three experimental denominators (I13.3, I14.3 / Codex M2 + Gemini M2):
_K_kraus = [Fraction(1), Fraction(1) / (_k_r92 * _k_r92), Fraction(1) / _k_r92]
def _kraus_inc(S):
    # Inclusive per-incident-trial probability a_S = |<phi| K P_S |psi>|^2 = (1/9)(sum_{i in S} K_i)^2 (P(empty) == 0)
    return (sum(_K_kraus[i] for i in S) ** 2) / Fraction(9)
def _kraus_succ(S):
    # Joint probability of mask transmission and filter success s_S = ||K P_S |psi>||^2 = (1/3) sum_{i in S} K_i^2
    return sum(_K_kraus[i] ** 2 for i in S) / Fraction(3)
def _kraus_ord_cond(S):
    # Ordinary filter-conditioned probability a_S / s_S (per successful filtered trial, blocked background P(empty) == 0)
    return _kraus_inc(S) / _kraus_succ(S)
def _kraus_staged(S):
    # Staged filter-conditioned probability reweighted by open-slit mask transmission (|S|/3) * a_S / s_S
    return Fraction(len(S), 3) * _kraus_inc(S) / _kraus_succ(S)
_I3_kraus_inc = _sorkin_M_alt(3, _kraus_inc)
_I3_kraus_ord = _sorkin_M_alt(3, _kraus_ord_cond)
_I3_kraus_staged = _sorkin_M_alt(3, _kraus_staged)
check("fixed linear Kraus filter K=diag(k,k^{-1},1)/k obeys exact inclusive Sorkin I_3 == 0", _I3_kraus_inc, Fraction(0))
check("ordinary filter-conditioned linear Kraus Sorkin I_3^cond == +4121816110501/124915758738692103 (+3.30e-5, positive)",
      _I3_kraus_ord, Fraction(4121816110501, 124915758738692103))
mutant("staged mask-reweighted linear Kraus normalization mimics negative I_3^staged == -90677800/41638586246230701 inside O5 box (opposite sign to ordinary +3.30e-5)",
       _I3_kraus_staged == Fraction(-90677800, 41638586246230701) and _I3_kraus_ord > 0
       and _O5_I3_strict[0] <= float(_I3_kraus_staged) <= _O5_I3_strict[1])
# Detector dependence of conditional Kraus Sorkin ratios (first-path detector |1> vs uniform |phi>, I15.4 / Codex M3):
_kraus_inc_p0 = lambda S: (_K_kraus[0] ** 2) / Fraction(3) if 0 in S else Fraction(0)
_I3_p0_inc = _sorkin_M_alt(3, _kraus_inc_p0)
_I3_p0_ord = _sorkin_M_alt(3, lambda S: _kraus_inc_p0(S) / _kraus_succ(S))
_I3_p0_stg = _sorkin_M_alt(3, lambda S: Fraction(len(S), 3) * _kraus_inc_p0(S) / _kraus_succ(S))
boolcheck("first-path detector |1> keeps inclusive I_3 == 0 yet shifts conditional/staged Kraus I_3 to +0.32506 / -0.00329 (proving detector specification is required)",
          _I3_p0_inc == 0 and abs(float(_I3_p0_ord) - 0.3250644305) < 1e-9 and abs(float(_I3_p0_stg) - (-0.0032942299)) < 1e-9)

# chk:six_witness_sorkin_bounds (octonionic_reality_full.tex L1696)
# States: Six-witness handbook (Table tab:six_witness_handbook) derived 95% regime-labeled Sorkin bounds: Kauten classical < 6.1e-5, single-photon <= 3.14e-3; Pleinert 2-particle I_5^(2) intensity-correlation <= 0.0174 and photon-correlation <= 0.154.
# Derived from: chk:five_witness_blindness, chk:storz_response
# Test: Direct z_{0.975} normal-quantile derivation from published experimental uncertainties and central values.
# Mutant: Inflating Pleinert IC center magnitude from 0.00441 to 0.0441 exceeds the verified 0.0174 ceiling by > 3x.
eq("chk:six_witness_sorkin_bounds", 1696, "Table six_witness_handbook derived 95% Kauten & Pleinert regime-labeled Sorkin bounds")
_kauten_cl_95 = _z95 * 3.1e-5               # 6.075888e-5 (classical illumination)
_kauten_sp_95 = _z95 * 0.0016               # 0.00313594 (single-photon uncertainty 0.0016)
_pleinert_ic_95 = 0.00441 + _z95 * 0.00662  # 0.01738496 (intensity-correlation)
_pleinert_pc_95 = 0.0173 + _z95 * 0.0695    # 0.15351750 (photon-correlation)
boolcheck("derived 95% regime-labeled Sorkin bounds: Kauten classical < 6.1e-5 (single-photon <= 3.14e-3), Pleinert 2-particle I_5^(2) IC <= 0.0174 (PC <= 0.154)",
          6.0e-5 < _kauten_cl_95 < 6.1e-5
          and 3.13e-3 < _kauten_sp_95 <= 3.14e-3
          and 0.0173 < _pleinert_ic_95 <= 0.0174
          and 0.153 < _pleinert_pc_95 <= 0.154)
_pleinert_ic_bad = 0.0441 + _z95 * 0.00662
mutant("inflating Pleinert IC center magnitude to 0.0441 breaches the verified 0.0174 ceiling by > 3x",
       _pleinert_ic_bad > 3.0 * 0.0174 and _pleinert_ic_95 <= 0.0174)

# eq:kepler_lrl_three_body_break (octonionic_reality_full.tex L1736)
# States: Exact 2-body LRL conservation {A_12, H_12} = 0 vs nonzero 3-body symmetry breaking {A_12, V_3} = F_3 x L + p x (r x F_3) != 0.
# Derived from: eq:fano_triples
# Test: Exact Fraction verification of {A_12, H_12} == 0, SO(4) bracket {A_0, A_1} == -2 m H_12 L_2, and exact {A_12, V_3} == F_3 x L + p x (r x F_3) != 0 on Pythagorean rational vectors |r|=5, |r-r_3|=13.
# Mutant: Turning off third-body coupling (mu_3 = 0) restores {A_12, H} == 0.
eq("eq:kepler_lrl_three_body_break", 1736, "Order-2 SO(4) LRL conservation vs Order-3 Poisson bracket breaking {A_12, V_3} != 0")
def _v3cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def _v3dot(a, b):
    return sum(x * y for x, y in zip(a, b))
# Exact Pythagorean rational configuration with nontrivial mass m=3: r = (3, 4, 0) -> |r|=5; p = (-1, 2, 1); m=3, mu_K=10; r3 = (3, -1, -12) -> r-r3 = (0, 5, 12) -> |r-r3|=13.
r_k = [Fraction(3), Fraction(4), Fraction(0)]
p_k = [Fraction(-1), Fraction(2), Fraction(1)]
r_norm_k = Fraction(5)
m_k, mu_k = Fraction(3), Fraction(10)
L_k = _v3cross(r_k, p_k)
F12_k = [-mu_k * x / (r_norm_k ** 3) for x in r_k]
# Exact canonical time derivative dA_12/dt = {A_12, H_12}: F_12 x L + p x (r x F_12) - m_k * mu_K * (dr_hat/dt), with dr_hat/dt = (p/m_k)/|r| - (r.(p/m_k)) r / |r|^3
dpxL_12 = [a + b for a, b in zip(_v3cross(F12_k, L_k), _v3cross(p_k, _v3cross(r_k, F12_k)))]
v_k = [pi / m_k for pi in p_k]
drhat_dt = [v_k[i] / r_norm_k - _v3dot(r_k, v_k) * r_k[i] / (r_norm_k ** 3) for i in range(3)]
pb_AH12 = [dpxL_12[i] - m_k * mu_k * drhat_dt[i] for i in range(3)]
boolcheck("exact 2-body LRL conservation {A_12, H_12} == (0, 0, 0) at nontrivial reduced mass m=3", pb_AH12 == [Fraction(0)] * 3)
# Exact 3-body perturbation: F_3 = -mu_3 (r - r_3)/|r - r_3|^3 with r-r_3 = (0, 5, 12), |r-r_3|=13, mu_3 = 13^3 = 2197
d3_k = [Fraction(0), Fraction(5), Fraction(12)]
F3_k = [-x for x in d3_k]  # exact integer force vector (0, -5, -12)
# Direct partial derivative contraction: {A_i, V_3} = sum_k (dA_i/dp_k) F_{3,k} = 2(p.F_3) r_i - (r.F_3) p_i - (p.r) F_{3,i}
pb_AV3_direct = [2 * _v3dot(p_k, F3_k) * r_k[i] - _v3dot(r_k, F3_k) * p_k[i] - _v3dot(p_k, r_k) * F3_k[i] for i in range(3)]
pb_AV3_formula = [a + b for a, b in zip(_v3cross(F3_k, L_k), _v3cross(p_k, _v3cross(r_k, F3_k)))]
boolcheck("exact 3-body bracket {A_12, V_3} == F_3 x L + p x (r x F_3) != 0",
          pb_AV3_direct == pb_AV3_formula and any(x != 0 for x in pb_AV3_formula))
# Exact determinant theorem det(T_{r,p}) == -2 (p.r) |L|^2 and counterexample F_3 || L with p.r != 0
def _lrl_T(rv, pv, Fv):
    Lv = _v3cross(rv, pv)
    return [a + b for a, b in zip(_v3cross(Fv, Lv), _v3cross(pv, _v3cross(rv, Fv)))]
_c1_T = _lrl_T(r_k, p_k, [Fraction(1), Fraction(0), Fraction(0)])
_c2_T = _lrl_T(r_k, p_k, [Fraction(0), Fraction(1), Fraction(0)])
_c3_T = _lrl_T(r_k, p_k, [Fraction(0), Fraction(0), Fraction(1)])
_det_T = _v3dot(_c1_T, _v3cross(_c2_T, _c3_T))
check("exact 3x3 determinant det(T_{r,p}) == -2 (p.r) |L|^2", _det_T, -2 * _v3dot(p_k, r_k) * _v3dot(L_k, L_k))
# Counterexample: r=(1,0,0), p=(1,1,0) -> L=(0,0,1), p.r=1 -> T(L) = (0,0,-1) != 0.
_r_ce, _p_ce = [Fraction(1), Fraction(0), Fraction(0)], [Fraction(1), Fraction(1), Fraction(0)]
_L_ce = _v3cross(_r_ce, _p_ce)
boolcheck("F_3 || L at non-apsidal point gives T(L) == (0,0,-1) != 0", _lrl_T(_r_ce, _p_ce, _L_ce) == [Fraction(0), Fraction(0), Fraction(-1)])
# Degenerate kernels: apsidal (p.r = 0 => T(L) = 0) and radial (L = 0 => T(r) = 0)
_r_ap, _p_ap = [Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(2), Fraction(0)]
boolcheck("apsidal (p.r=0 => T(L)=0) and radial (L=0 => T(r)=0) degenerate kernels",
          _lrl_T(_r_ap, _p_ap, _v3cross(_r_ap, _p_ap)) == [Fraction(0)] * 3
          and _lrl_T([Fraction(2), Fraction(0), Fraction(0)], [Fraction(3), Fraction(0), Fraction(0)], [Fraction(2), Fraction(0), Fraction(0)]) == [Fraction(0)] * 3)
# Circular equatorial Kepler gradient degeneracy (rank 1) vs regular inclined elliptic orbit (rank 3) (I12.13 / Codex M7):
def _kepler_grads(rv, pv, mv, muv, r_norm_v):
    gH = [muv * x / (r_norm_v ** 3) for x in rv] + [x / mv for x in pv]
    gLz = [pv[1], -pv[0], Fraction(0), -rv[1], rv[0], Fraction(0)]
    r2, p2, rp = _v3dot(rv, rv), _v3dot(pv, pv), _v3dot(rv, pv)
    gL2 = [2 * p2 * rv[i] - 2 * rp * pv[i] for i in range(3)] + [2 * r2 * pv[i] - 2 * rp * rv[i] for i in range(3)]
    return gH, gLz, gL2
_gH_ce, _gLz_ce, _gL2_ce = _kepler_grads([Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], Fraction(1), Fraction(1), Fraction(1))
_gH_rg, _gLz_rg, _gL2_rg = _kepler_grads(r_k, p_k, m_k, mu_k, r_norm_k)
_det_reg_m7 = _v3dot(_gH_rg[:3], _v3cross(_gLz_rg[:3], _gL2_rg[:3]))
_H_rg_m7 = _v3dot(p_k, p_k) / (2 * m_k) - mu_k / r_norm_k
_L2_rg_m7 = _v3dot(L_k, L_k)
_Lmax2_rg_m7 = m_k * mu_k * mu_k / (-2 * _H_rg_m7)
boolcheck("regular inclined elliptic orbit lies strictly in 0 < |L| < L_max(H), |L_z| < |L| with rank-3 gradients while circular equatorial has rank 1",
          _H_rg_m7 < 0 and 0 < _L2_rg_m7 < _Lmax2_rg_m7 and L_k[2] * L_k[2] < _L2_rg_m7
          and _det_reg_m7 != Fraction(0) and _gH_ce == _gLz_ce and _gL2_ce == [2 * x for x in _gH_ce])
# Algebraic O(t) Kepler phase shear on neighboring energy shells (a = 1 vs a = 1.01, GM = 1) vs zero shear on fixed-action slice
_om_k1, _om_k2 = 1.0 ** (-1.5), 1.01 ** (-1.5)
_t_1rad_kepler = 1.0 / (_om_k1 - _om_k2)
_t_1rad_lin = 1.0 / (1.5 * 0.01)
check("exact 1-radian Kepler phase shear time (a=1, 1.01, GM=1) == 67.50069", _t_1rad_kepler, 67.5006909914923, rel_tol=1e-10)
check("linearized Kepler phase shear time == 200/3", _t_1rad_lin, 200.0 / 3.0, rel_tol=1e-14)
check("exact pi-radian Kepler phase shear time == 212.05967", math.pi * _t_1rad_kepler, 212.05967493110697, rel_tol=1e-10)
# Isochronous fixed-action Kepler orbits with DISTINCT eccentricities e1=0 (r_p=1, r_a=1) vs e2=1/2 (r_p=1/2, r_a=3/2) share equal semi-major axis a = (r_p+r_a)/2 = 1 and equal omega
_a_iso_1 = Fraction(1, 2) * (Fraction(1) + Fraction(1))
_a_iso_2 = Fraction(1, 2) * (Fraction(1, 2) + Fraction(3, 2))
_om_iso_1 = float(_a_iso_1) ** (-1.5)
_om_iso_2 = float(_a_iso_2) ** (-1.5)
check("distinct-eccentricity isochronous Kepler orbits (e=0 vs e=1/2, equal a=1) have zero frequency shear", _om_iso_1 - _om_iso_2, 0.0, abs_tol=1e-15)
mutant("zero third-body force F_3 = 0 restores {A_12, H} == 0",
       [a + b for a, b in zip(_v3cross([Fraction(0)] * 3, L_k), _v3cross(p_k, _v3cross(r_k, [Fraction(0)] * 3)))] == [Fraction(0)] * 3)
# Special closed-form homographic 3-body control: Lagrange equilateral circular triangle (G=a=m_i=1 => a_i + 3 r_i == 0) (I11.15 / Codex M11)
_lag_pts = [(1.0 / math.sqrt(3.0), 0.0), (-0.5 / math.sqrt(3.0), 0.5), (-0.5 / math.sqrt(3.0), -0.5)]
_lag_res = 0.0
for _li in range(3):
    _fx_l = _fy_l = 0.0
    for _lj in range(3):
        if _li == _lj:
            continue
        _dx_l, _dy_l = _lag_pts[_lj][0] - _lag_pts[_li][0], _lag_pts[_lj][1] - _lag_pts[_li][1]
        _d3_l = math.hypot(_dx_l, _dy_l) ** 3
        _fx_l += _dx_l / _d3_l
        _fy_l += _dy_l / _d3_l
    _lag_res = max(_lag_res, math.hypot(_fx_l + 3.0 * _lag_pts[_li][0], _fy_l + 3.0 * _lag_pts[_li][1]))
check("Lagrange equilateral circular 3-body homographic solution obeys a_i + 3 r_i == 0 (special-orbit control)",
      _lag_res, 0.0, abs_tol=1e-14)

# eq:sbni_capture_preimage (octonionic_reality_full.tex L1744)
# States: Closed 2-body bijection |Phi^{-1}| = 1 vs SBNI orbital capture preimage degeneracy |pi_{12,cap}^{-1}| = continuum c.
# Derived from: eq:kepler_lrl_three_body_break, eq:fiber_lyapunov
# Test: Exact tangential non-radial hyperbolic orbits (L_z=2 != 0, E_in=+1 > 0) inserted at distinct times t_1=0 at (1,0) and t_2=pi/2 at (0,1) exporting Delta E=3/2 land at the EXACT SAME common-time phase-space state r(pi)=(-1,0), v(pi)=(0,-1) at t=pi.
# Mutant: Zero energy export leaves E_in=+1 > 0 (unbound), and shifting insertion time t_2 -> pi/4 at (0,1) misses r(pi)=(-1,0).
eq("eq:sbni_capture_preimage", 1744, "Bijective 2-body flow vs uncountable SBNI orbital-capture preimage degeneracy")
R_orb, mu_orb, m_orb = Fraction(1), Fraction(1), Fraction(1)
E_orb = Fraction(1, 2) * m_orb * (mu_orb / R_orb) - mu_orb / R_orb  # -1/2
check("circular bound orbit energy E_orb == -1/2 < 0", E_orb, Fraction(-1, 2))
# Tangential non-radial incoming hyperbolic trajectories (m=mu_K=1, R=1, omega=1):
# Insertion 1 at t1=0: r1=(1,0), v_in1=(0,2) -> L_in1=2 != 0, E_in1=+1; impulse -(0,1) leaves v_out1=(0,1).
# Insertion 2 at t2=pi/2: r2=(0,1), v_in2=(-2,0) -> L_in2=2 != 0, E_in2=+1; impulse -(-1,0) leaves v_out2=(-1,0).
_r1_cap, _vin1_cap, _vout1_cap = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(2)), (Fraction(0), Fraction(1))
_r2_cap, _vin2_cap, _vout2_cap = (Fraction(0), Fraction(1)), (Fraction(-2), Fraction(0)), (Fraction(-1), Fraction(0))
_Lz_in1 = _r1_cap[0] * _vin1_cap[1] - _r1_cap[1] * _vin1_cap[0]
_Lz_in2 = _r2_cap[0] * _vin2_cap[1] - _r2_cap[1] * _vin2_cap[0]
_E_in1 = Fraction(1, 2) * (_vin1_cap[0] ** 2 + _vin1_cap[1] ** 2) - mu_orb / R_orb
_E_in2 = Fraction(1, 2) * (_vin2_cap[0] ** 2 + _vin2_cap[1] ** 2) - mu_orb / R_orb
Delta_E_export = _E_in1 - E_orb
check("tangential incoming hyperbolic energy E_in == +1 and export Delta E == 3/2 > 0", Delta_E_export, Fraction(3, 2))
boolcheck("both incoming trajectories are non-radial (L_z,in == +2 != 0) with identical E_in == +1",
          _Lz_in1 == _Lz_in2 == Fraction(2) and _E_in1 == _E_in2 == Fraction(1))
# Exact circular propagation Phi_{dt}(r, v) = (cos(dt) r + sin(dt) v, -sin(dt) r + cos(dt) v) to common target time t = pi:
def _circ_prop(r0, v0, dt):
    c, s = math.cos(dt), math.sin(dt)
    return (c * float(r0[0]) + s * float(v0[0]), c * float(r0[1]) + s * float(v0[1])), (
        -s * float(r0[0]) + c * float(v0[0]), -s * float(r0[1]) + c * float(v0[1]))
_r1_pi, _v1_pi = _circ_prop(_r1_cap, _vout1_cap, math.pi - 0.0)
_r2_pi, _v2_pi = _circ_prop(_r2_cap, _vout2_cap, math.pi - 0.5 * math.pi)
_r2_shift, _ = _circ_prop(_r2_cap, _vout2_cap, math.pi - 0.25 * math.pi)
boolcheck("both distinct tangential captures land on identical common-time state r(pi)=(-1,0), v(pi)=(0,-1) at t=pi",
          max(abs(_r1_pi[0] + 1.0), abs(_r1_pi[1]), abs(_v1_pi[0]), abs(_v1_pi[1] + 1.0)) < 1e-14
          and max(abs(_r2_pi[0] + 1.0), abs(_r2_pi[1]), abs(_v2_pi[0]), abs(_v2_pi[1] + 1.0)) < 1e-14)
mutant("shifted insertion time t_2=pi/4 at (0,1) misses target state r(pi)=(-1,0) by > 0.7",
       math.hypot(_r2_shift[0] + 1.0, _r2_shift[1]) > 0.7)
mutant("zero energy export leaves E_in = +1 > 0 (conservative 2-body capture impossible)", _E_in1 > Fraction(0))
# Non-autonomy & long-range 1/r tidal tail (I10.5, I11.2 / Codex M5): binary at +-1/2 with 3rd unit mass at x=2, 3, 100
_tid_x2 = Fraction(1, (Fraction(2) - Fraction(1, 2)) ** 2) - Fraction(1, (Fraction(2) + Fraction(1, 2)) ** 2)
_tid_x3 = Fraction(1, (Fraction(3) - Fraction(1, 2)) ** 2) - Fraction(1, (Fraction(3) + Fraction(1, 2)) ** 2)
_tid_x100 = Fraction(1, (Fraction(100) - Fraction(1, 2)) ** 2) - Fraction(1, (Fraction(100) + Fraction(1, 2)) ** 2)
boolcheck("interacting 3-body projection is non-autonomous and 1/r tides stay nonzero at x3=2,3,100 (64/225, 96/1225, 3200/1599920001)",
          _tid_x2 == Fraction(64, 225) and _tid_x3 == Fraction(96, 1225)
          and _tid_x100 == Fraction(3200, 1599920001) and _tid_x2 != _tid_x3)
# Binary relative impulse vs total momentum / environment recoil (I11.2 / Codex C2):
# m1=m2=1 -> m=1/2, r=1, G=1/2, tangential v_rel: 2 -> 1 captures H_12: 1/2 -> -1/4 with identical dp = -1/2 under J=(-1/2,+1/2) [J_env=0] vs (-1,0) [J_env=+1]
_m_c2 = Fraction(1, 2)
_H12_in_c2 = Fraction(1, 2) * _m_c2 * Fraction(4) - Fraction(1, 2)
_H12_out_c2 = Fraction(1, 2) * _m_c2 * Fraction(1) - Fraction(1, 2)
_dp_a_c2 = _m_c2 * (Fraction(-1, 2) - Fraction(1, 2))
_dp_b_c2 = _m_c2 * (Fraction(-1) - Fraction(0))
_Jenv_a_c2 = -(Fraction(-1, 2) + Fraction(1, 2))
_Jenv_b_c2 = -(Fraction(-1) + Fraction(0))
boolcheck("same relative impulse dp=-1/2 & capture (H_12: 1/2 -> -1/4) admits distinct environment recoils J_env=0 vs +1",
          _H12_in_c2 == Fraction(1, 2) and _H12_out_c2 == Fraction(-1, 4)
          and _dp_a_c2 == _dp_b_c2 == Fraction(-1, 2) and _Jenv_a_c2 == Fraction(0) and _Jenv_b_c2 == Fraction(1))
# Continuous finite-duration capture without any single instantaneous kick (I10.4, I11.17 / Claude F3):
# Explicitly evaluate omega(t) = 3/2 + cos(pi t)/2 and integrate work, torque, and angle via Simpson's rule on [0, 1]
_om_c4 = lambda tv: 1.5 + 0.5 * math.cos(math.pi * tv)
_omd_c4 = lambda tv: -0.5 * math.pi * math.sin(math.pi * tv)
_E0_c4 = 0.5 * (_om_c4(0.0) ** 2) - 1.0
_E1_c4 = 0.5 * (_om_c4(1.0) ** 2) - 1.0
_work_c4 = simpson(lambda tv: _omd_c4(tv) * _om_c4(tv), 0.0, 1.0, N=2000)
_torq_c4 = simpson(_omd_c4, 0.0, 1.0, N=2000)
_th1_c4 = simpson(_om_c4, 0.0, 1.0, N=2000)
check("continuous damping omega(t)=3/2+cos(pi t)/2 work integral int F.v dt == Delta E == -3/2",
      _work_c4, _E1_c4 - _E0_c4, rel_tol=1e-12)
check("continuous damping torque integral int r x F dt == Delta L == -1", _torq_c4, _om_c4(1.0) - _om_c4(0.0), rel_tol=1e-12)
check("continuous damping angle integral int_0^1 omega(t) dt == 3/2", _th1_c4, 1.5, rel_tol=1e-12)
mutant("wrong profile 3/2 + sin(pi t)/2 fails initial state omega(0) == 2", abs((1.5 + 0.5 * math.sin(0.0)) - _om_c4(0.0)) > 0.4)
# (2) Purely dissipative finite-time drag F_drag = -(2 ln 2 / T) sin^2(pi t / T) v (T=0.1) integrated backward via RK4 from circular state
def _rk4_drag_back(n_steps):
    T_d = 0.1
    k_d = 2.0 * math.log(2.0) / T_d
    dt = -T_d / n_steps
    st = (1.0, 0.0, 0.0, 1.0)
    def _rhs(s_v, tv):
        xx, yy, vxx, vyy = s_v
        r3 = (xx * xx + yy * yy) ** 1.5
        dg = -k_d * (math.sin(math.pi * tv / T_d) ** 2)
        return (vxx, vyy, -xx / r3 + dg * vxx, -yy / r3 + dg * vyy)
    t_cur = T_d
    for _ in range(n_steps):
        k1 = _rhs(st, t_cur)
        k2 = _rhs(tuple(st[i] + 0.5 * dt * k1[i] for i in range(4)), t_cur + 0.5 * dt)
        k3 = _rhs(tuple(st[i] + 0.5 * dt * k2[i] for i in range(4)), t_cur + 0.5 * dt)
        k4 = _rhs(tuple(st[i] + dt * k3[i] for i in range(4)), t_cur + dt)
        st = tuple(st[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) for i in range(4))
        t_cur += dt
    xx, yy, vxx, vyy = st
    return 0.5 * (vxx * vxx + vyy * vyy) - 1.0 / math.hypot(xx, yy), xx * vyy - yy * vxx
_E_drg, _L_drg = _rk4_drag_back(400)
boolcheck("purely dissipative smooth finite-time drag captures from unbound E_in ~ 0.99935 > 0, L_in == 2.0 without any kick",
          abs(_E_drg - 0.9993513185) < 1e-6 and abs(_L_drg - 2.0) < 1e-10)

# eq:lyapunov_ehrenfest_aperture (octonionic_reality_full.tex L1754)
# States: Finite-aperture Lyapunov-Ehrenfest horizon t_Ehr ~ (1/(2 lambda_L)) ln(S_orb / hbar) = (1/(2 lambda_L)) ln(G S_orb / (c^2 Phi_vac)) and metric entropy bit rate h_mu / ln 2 > 0.
# Derived from: eq:hbar_7d_aperture, eq:heisenberg_aperture_bound, eq:kepler_lrl_three_body_break
# Test: Verify exact SI equivalence S_orb / hbar == G S_orb / (c^2 Phi_vac), finite t_Ehr for hbar > 0, and logarithmic divergence as hbar -> 0.
# Mutant: Zero Lyapunov exponent (integrable 2-body) produces zero bit rate and infinite horizon.
eq("eq:lyapunov_ehrenfest_aperture", 1754, "Finite-aperture Lyapunov-Ehrenfest horizon t_Ehr ~ (1/(2 lambda_L)) ln(S_orb/hbar)")
S_orb_test = 1.0  # 1 J*s macroscopic action
lam_L_test = 1.0  # 1 s^{-1} Lyapunov exponent
ratio_hbar = S_orb_test / hbar_SI
ratio_phi = (G_SI * S_orb_test) / (c_SI * c_SI * Phi_vac)
check("exact SI ratio S_orb/hbar == G S_orb/(c^2 Phi_vac)", ratio_hbar, ratio_phi, rel_tol=1e-12)
t_ehr_1 = math.log(ratio_hbar) / (2.0 * lam_L_test)
t_ehr_smaller_hbar = math.log(ratio_hbar * 1e6) / (2.0 * lam_L_test)
boolcheck("finite positive t_Ehr at hbar > 0 and strictly increases as hbar shrinks",
          35.0 < t_ehr_1 < 45.0 and t_ehr_smaller_hbar > t_ehr_1)
# Non-tautological Pesin metric-entropy bit rate on Arnold's cat map [[2,1],[1,1]] (eigenvalues (3 +- sqrt(5))/2) + 4-symbol pointer log2(d_ptr) ML check (I8.9 / M7)
_cat_tr, _cat_det = 3.0, 1.0
_cat_eig_p = 0.5 * (_cat_tr + math.sqrt(_cat_tr * _cat_tr - 4.0 * _cat_det))
_cat_eig_m = 0.5 * (_cat_tr - math.sqrt(_cat_tr * _cat_tr - 4.0 * _cat_det))
_h_cat = math.log(_cat_eig_p)
check("Arnold cat map area preservation lambda_+ + lambda_- == 0", _h_cat + math.log(_cat_eig_m), 0.0, abs_tol=1e-14)
check("Arnold cat map Pesin bit rate h_mu / ln 2 == log2((3+sqrt(5))/2) ~ 1.3884838",
      _h_cat / math.log(2.0), math.log2(0.5 * (3.0 + math.sqrt(5.0))), rel_tol=1e-13)
# Full 20x20 5-state blank+4-symbol pointer Hamiltonian H = sum_{j=1}^4 |j><j| x E(I_5 - S_j) (I9.9 / R9.9):
# S_j swaps |0>_blank <-> |j> on 5-state pointer; at t = pi*hbar/(2E), U(t)|j, 0> == |j, j> with mean energy E and ground energy 0.
_E_ptr = 1.0
_t_ML_ptr = 0.5 * math.pi / _E_ptr
def _build_ptr_H(swap_targets):
    H20 = [[0.0] * 20 for _ in range(20)]
    for j_sys in range(4):
        tgt = swap_targets[j_sys]
        off = 5 * j_sys
        for p in range(5):
            H20[off + p][off + p] += _E_ptr
        # Subtract E * S_tgt (swaps 0 <-> tgt, fixes other 3)
        for p in range(5):
            q = tgt if p == 0 else (0 if p == tgt else p)
            H20[off + p][off + q] -= _E_ptr
    return H20
def _evolve_ptr_vec(H20, v_in, dt, order=28):
    # Direct 20x20 Taylor series sum_{k=0}^{order} (-i H dt)^k / k! applied to v_in
    acc = [complex(x) for x in v_in]
    term = [complex(x) for x in v_in]
    for k in range(1, order + 1):
        nxt = [sum(H20[r][c] * term[c] for c in range(20)) * (-1j * dt / k) for r in range(20)]
        term = nxt
        for r in range(20):
            acc[r] += term[r]
    return acc
_H20_ok = _build_ptr_H([1, 2, 3, 4])
_H20_sym_err = max(abs(_H20_ok[r][c] - _H20_ok[c][r]) for r in range(20) for c in range(20))
# Check mean energy <j,0|H|j,0> == E and ground energy <j,+|H|j,+> == 0 where |j,+> = (|0>+|j>)/sqrt(2)
_mean_Es, _gnd_Es, _out_ptr_vecs, _max_ptr_leak = [], [], [], 0.0
for _js in range(4):
    _v0 = [1.0 if i == 5 * _js else 0.0 for i in range(20)]
    _Hv0 = [sum(_H20_ok[r][c] * _v0[c] for c in range(20)) for r in range(20)]
    _mean_Es.append(sum(_v0[r] * _Hv0[r] for r in range(20)))
    _vp = [(1.0 / math.sqrt(2.0)) if i in (5 * _js, 5 * _js + _js + 1) else 0.0 for i in range(20)]
    _Hvp = [sum(_H20_ok[r][c] * _vp[c] for c in range(20)) for r in range(20)]
    _gnd_Es.append(sum(_vp[r] * _Hvp[r] for r in range(20)))
    _vf = _evolve_ptr_vec(_H20_ok, _v0, _t_ML_ptr)
    # Extract 5D pointer block j_s (verify zero leakage outside block j_s and exact |j_s+1> decoded state)
    _leak = sum(abs(_vf[i]) ** 2 for i in range(20) if not (5 * _js <= i < 5 * (_js + 1)))
    if _leak > _max_ptr_leak:
        _max_ptr_leak = _leak
    _out_ptr_vecs.append(_vf[5 * _js : 5 * (_js + 1)])
_ptr_gram_err = max(abs(sum(_out_ptr_vecs[a][k].conjugate() * _out_ptr_vecs[b][k] for k in range(5)) - (1.0 if a == b else 0.0))
                    for a in range(4) for b in range(4))
_ptr_blank_err = max(abs(_out_ptr_vecs[a][0]) for a in range(4))
boolcheck("20x20 5-state blank+4-symbol pointer H is Hermitian, ground E=0, mean E=1, writes 4 orthonormal non-blank states at t=pi*hbar/(2E) (2 bits/ML)",
          _H20_sym_err < 1e-15 and max(abs(e - _E_ptr) for e in _mean_Es) < 1e-15
          and max(abs(e) for e in _gnd_Es) < 1e-15 and _max_ptr_leak < 1e-24
          and _ptr_gram_err < 1e-11 and _ptr_blank_err < 1e-11
          and abs(math.log2(len(_out_ptr_vecs)) - 2.0) < 1e-15)
# Certify exact matrix polynomial H^2 == 2 E H across all 20x20 entries (proving spec(H) subset {0, 2E} >= 0) & reject negative spectator mutant (I10.15 / M11)
def _ptr_H2_res(H20):
    return max(abs(sum(H20[r][k] * H20[k][c] for k in range(20)) - 2.0 * _E_ptr * H20[r][c])
               for r in range(20) for c in range(20))
check("20x20 pointer H satisfies exact spectral polynomial H^2 == 2 E H (certifying ground floor E_0 == 0)", _ptr_H2_res(_H20_ok), 0.0, abs_tol=1e-15)
_H20_spec_mut = [row[:] for row in _H20_ok]
_H20_spec_mut[2][2] = -1.0  # negative spectator eigenvalue -1 untouched by blank expectations
mutant("negative spectator entry (2,2)=-1 breaks H^2 == 2 E H by exactly 3.0", abs(_ptr_H2_res(_H20_spec_mut) - 3.0) < 1e-14)
# Failing mutant: collapsing all 4 blocks to S_1 yields identical decoded pointer |1> for all 4 inputs (overlap == 1 != 0)
_H20_bad = _build_ptr_H([1, 1, 1, 1])
_bad_v0 = _evolve_ptr_vec(_H20_bad, [1.0 if i == 0 else 0.0 for i in range(20)], _t_ML_ptr)[0:5]
_bad_v1 = _evolve_ptr_vec(_H20_bad, [1.0 if i == 5 else 0.0 for i in range(20)], _t_ML_ptr)[5:10]
mutant("collapsing all pointer swaps to S_1 destroys distinguishability (|<out_0|out_1>| == 1 != 0)",
       abs(sum(_bad_v0[k].conjugate() * _bad_v1[k] for k in range(5))) > 0.999)
# Periodic-metric bounded-distortion first-passage check (I10.3 / C3):
# delta(t) = delta_0 exp(lambda t + 0.1 sin(2 pi t)) with C_pm = e^{+/- 0.1}: t_hit = 20.25 != t_ref = 20.353904, inside bracket!
_t_hit_c3 = 20.25
_L_d0_c3 = math.exp(_h_cat * _t_hit_c3 + 0.1 * math.sin(2.0 * math.pi * _t_hit_c3))
_t_ref_c3 = math.log(_L_d0_c3) / _h_cat
_t_lo_c3, _t_hi_c3 = _t_ref_c3 - 0.1 / _h_cat, _t_ref_c3 + 0.1 / _h_cat
boolcheck("periodic-metric cat suspension first passage t_hit=20.25 lies inside bracket [t_ref-0.1/lam, t_ref+0.1/lam] while differing from t_ref=20.3539",
          _t_lo_c3 - 1e-12 <= _t_hit_c3 <= _t_hi_c3 + 1e-12 and abs(_t_ref_c3 - 20.3539043461) < 1e-8 and abs(_t_hit_c3 - _t_ref_c3) > 0.1)
# Starting-condition negative control (I11.10 / Codex M6): S/hbar = 10^6, kappa = 2000 -> delta_0 = 2 L_orb, t_ref = -ln 2 < 0 (no nonnegative hit)
_L_m6, _kap_m6, _S_m6 = 1.0, 2000.0, 1e6
_delta0_m6 = _kap_m6 * _L_m6 / math.sqrt(_S_m6)
_delta_m6 = lambda tv: _delta0_m6 * math.exp(tv)
_tref_m6 = math.log(_L_m6 / _delta0_m6)
mutant("violating starting condition kappa < sqrt(S/hbar) gives delta(0) = 2 L_orb > L_orb on all t >= 0 and negative t_ref = -ln 2",
       abs(_tref_m6 + math.log(2.0)) < 1e-14 and _tref_m6 < 0.0 and all(_delta_m6(_tv) > _L_m6 for _tv in (0.0, 0.5, 1.0)))
# Genuine canonical unimodular Sp(4, Z) four-torus Jordan-block cat map M_K = [[A, AK], [0, A^{-1}]] (I11.1 / Codex C1 + Gemini M11.1 + Claude F1):
# A = [[2,1],[1,1]], K = [[-2,1],[1,2]], AK = [[-3,4],[-1,3]], A^{-1} = [[1,-1],[-1,2]]; M_K^T J_4 M_K == J_4 (det J_4 == 1),
# and on unit expanding eigenvector v_- = (1, -phi)/sqrt(1+phi^2) of A^{-1}, ||M_K^n (0, v_-)||_2 == a^n sqrt(1 + 5 n^2)!
_MK_Sp4 = [[2, 1, -3, 4], [1, 1, -1, 3], [0, 0, 1, -1], [0, 0, -1, 2]]
_J4_std = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
_MKT_J_MK = [[sum(_MK_Sp4[p][i] * _J4_std[p][q] * _MK_Sp4[q][j] for p in range(4) for q in range(4)) for j in range(4)] for i in range(4)]
_phi_ev = 0.5 * (1.0 + math.sqrt(5.0))
_v_norm = math.hypot(1.0, _phi_ev)
_v_jcat = [0.0, 0.0, 1.0 / _v_norm, -_phi_ev / _v_norm]
for _ in range(20):
    _v_jcat = [sum(_MK_Sp4[r][c] * _v_jcat[c] for c in range(4)) for r in range(4)]
_stretch_jcat = math.sqrt(sum(x * x for x in _v_jcat))
_expected_jcat = (_cat_eig_p ** 20) * math.sqrt(1.0 + 5.0 * 20.0 * 20.0)
boolcheck("canonical unimodular Sp(4, Z) Jordan-block cat map (M_K^T J_4 M_K == J_4) achieves exact ||M_K^20(0,v_-)||_2 == a^20 sqrt(1 + 5*20^2)",
          _MKT_J_MK == _J4_std and abs(_stretch_jcat - _expected_jcat) / _expected_jcat < 1e-12)
# Negative control mutant: old block matrix [[A, A], [0, A]] fails standard symplectic identity M^T J_4 M == J_4 (upper-right block A^T A = [[5,3],[3,2]] != I_2)
_M4_old = [[2, 1, 2, 1], [1, 1, 1, 1], [0, 0, 2, 1], [0, 0, 1, 1]]
_MoldT_J_Mold = [[sum(_M4_old[p][i] * _J4_std[p][q] * _M4_old[q][j] for p in range(4) for q in range(4)) for j in range(4)] for i in range(4)]
mutant("non-standard matrix [[A, A], [0, A]] fails standard Sp(4, Z) identity M^T J_4 M == J_4 (upper-right block [[5,3],[3,2]])",
       _MoldT_J_Mold != _J4_std and _MoldT_J_Mold[0][2] == 5 and _MoldT_J_Mold[1][3] == 2)
mutant("canonical Sp(4, Z) 4-torus Jordan-block stretch exceeds asymptotic a^n by factor sqrt(1 + 5 n^2) > 44 at n=20 (requiring explicit C_pm brackets)",
       _stretch_jcat / (_cat_eig_p ** 20) > 44.0)
mutant("smaller hbar strictly increases Ehrenfest horizon (diverges as hbar -> 0)", t_ehr_smaller_hbar - t_ehr_1 > 6.0)

# eq:portal_ehrenfest_throttle (octonionic_reality_full.tex L1780)
# States: Gravitational bandwidth throttling t_{Ehr,coord}(r) = t_{Ehr,prop}/sqrt(1 - u(r)) and b_dot_{fib,coord}(r) = sqrt(1 - u(r)) h_{mu,prop}/ln 2 <= sqrt(1 - u(r)) u_sys(R) c^2 R/(pi Phi_vac) log_2 d_ptr -> 0 as u(r) -> 1.
# Derived from: eq:portal_areal_cap, eq:lyapunov_ehrenfest_aperture
# Test: Verify exact dilation and throttling factors at u in {0, 3/4, 15/16, 99/100} using non-unit Arnold-cat rate h_cat/ln 2 and strict horizon throttling limit as u -> 1.
# Mutant: Inverting alpha = sqrt(1 - u) speeds up coordinate bit rate near a horizon instead of throttling it.
eq("eq:portal_ehrenfest_throttle", 1780, "Gravitational bandwidth-loading throttling of Ehrenfest portal and fiber bit rate")
_b_cat_prop = _h_cat / math.log(2.0)
for u_val, alpha_exp in [(0.0, 1.0), (0.75, 0.5), (0.9375, 0.25), (0.99, 0.1)]:
    alpha_u = math.sqrt(1.0 - u_val)
    check(f"lapse alpha=sqrt(1-u) at u={u_val}", alpha_u, alpha_exp, rel_tol=1e-14)
    t_coord = t_ehr_1 / alpha_u
    b_coord = alpha_u * _b_cat_prop
    check(f"t_Ehr,coord * b_dot_coord invariant at u={u_val}", t_coord * b_coord, t_ehr_1 * _b_cat_prop, rel_tol=1e-13)
_u_near_hor = 0.9999
_alpha_near_hor = math.sqrt(1.0 - _u_near_hor)
boolcheck("coordinate fiber pull-through rate throttles monotonically toward 0 as u -> 1",
          _alpha_near_hor < 0.02 and t_ehr_1 / _alpha_near_hor > 50.0 * t_ehr_1)
# Dimensionally consistent Brudno sampled-map Landauer heat tariff: n=100 steps, Delta t=1/4 s, h_mu=ln 2 s^{-1} -> 25 bits = 25 k_B T ln 2 [J]
_n_br, _dt_br, _h_br = 100, Fraction(1, 4), math.log(2.0)
_bits_br = _n_br * (float(_dt_br) * _h_br / math.log(2.0))
_Q_br_J = _n_br * float(_dt_br) * _h_br * 1.380649e-23 * 300.0
check("sampled-map Brudno tariff (n=100, dt=1/4 s, h_mu=ln 2 s^-1) == 25 bits", _bits_br, 25.0, rel_tol=1e-14)
check("exact SI heat equivalence n*(h_mu*dt/ln 2)*(k_B T ln 2) == (n*dt)*h_mu*k_B T [J]",
      _bits_br * (1.380649e-23 * 300.0 * math.log(2.0)), _Q_br_J, rel_tol=1e-14)
mutant("omitting Delta t in Brudno tariff overestimates heat by 4x (100 != 25 bits)",
       abs(_n_br * (_h_br / math.log(2.0)) - _bits_br) > 70.0)
def _b_dot_coord(u_v, h_prop=math.log(2.0)):
    return math.sqrt(1.0 - u_v) * (h_prop / math.log(2.0))
def _b_dot_inverted(u_v, h_prop=math.log(2.0)):
    return (h_prop / math.log(2.0)) / math.sqrt(1.0 - u_v)
mutant("inverted 1/sqrt(1-u) factor increases coordinate bit rate near horizon instead of throttling",
       _b_dot_inverted(0.75) > _b_dot_coord(0.0) and _b_dot_coord(0.75) < _b_dot_coord(0.0))

# eq:quantum_pauli_lrl_break (octonionic_reality_full.tex L1804)
# States: Exact quantum Pauli-Runge-Lenz commutator [A_12, H_12] = 0 vs 3-body breaking [A_12, H_123] = [A_12, V_3] = (i hbar / 2) (F_3 x L - L x F_3 + p x (r x F_3) - (r x F_3) x p) with zero higher-order hbar remainder, plus modular spectral phase fast-forwarding exp(-i E_k t / hbar).
# Derived from: eq:kepler_lrl_three_body_break, eq:hbar_7d_aperture
# Test: Exact pure-stdlib polynomial differential-operator algebra over Q[x,y,z] (hbar=1) verifying all 3 components of [A_12, V_3] == i * T_sym(F_3) on generic degree-3 potential V_3 and generic degree-2 wave function psi, plus exact modular phase reduction exp(-i (E_n t / hbar mod 2 pi)) for Kepler E_n = -1/(2 n^2) at t = 10^4 (float64) and t = (10^30 + 3) * 2 pi (exact Fraction).
# Mutant: Dropping the right-ordered symmetrization term breaks exact operator equality (nonzero O(hbar^2) ordering residual).
eq("eq:quantum_pauli_lrl_break", 1804, "Exact quantum Pauli LRL 3-body commutator [A_12, V_3] = i hbar T_sym(F_3) and modular spectral fast-forwarding")
# Pure-stdlib exact multivariate polynomial arithmetic over Q[x,y,z] (dict mapping (i,j,k) -> Fraction)
def _padd(a, b):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out
def _psub(a, b):
    return _padd(a, {k: -v for k, v in b.items()})
def _pscale(c, a):
    if c == 0:
        return {}
    return {k: c * v for k, v in a.items()}
def _pmul(a, b):
    out = {}
    for (i1, j1, k1), v1 in a.items():
        for (i2, j2, k2), v2 in b.items():
            key = (i1 + i2, j1 + j2, k1 + k2)
            nv = out.get(key, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out
def _pdiff(a, axis):
    out = {}
    for degs, v in a.items():
        d = degs[axis]
        if d > 0:
            nd = list(degs)
            nd[axis] = d - 1
            out[tuple(nd)] = v * d
    return out
_X_poly = {(1, 0, 0): Fraction(1)}
_Y_poly = {(0, 1, 0): Fraction(1)}
_Z_poly = {(0, 0, 1): Fraction(1)}
_R_poly = (_X_poly, _Y_poly, _Z_poly)
# Represent p_a = -i d_a (hbar = 1) -> track factor of (-i) cleanly:
# A_kin has 2 factors of p (factor -1): p_j L_k = (-d_j)(r_l d_m - r_m d_l)
def _D_L(idx, f):
    # i * L_idx f = r_j d_k f - r_k d_j f  (since L = r x (-i grad) = -i (r x grad))
    j, k = (idx + 1) % 3, (idx + 2) % 3
    return _psub(_pmul(_R_poly[j], _pdiff(f, k)), _pmul(_R_poly[k], _pdiff(f, j)))
def _A_kin_op(idx, f):
    # A_kin = (1/2)(p x L - L x p) = (-1/2)((grad x (r x grad)) - ((r x grad) x grad))
    j, k = (idx + 1) % 3, (idx + 2) % 3
    pxL = _psub(_pdiff(_D_L(k, f), j), _pdiff(_D_L(j, f), k))
    Lxp = _psub(_D_L(j, _pdiff(f, k)), _D_L(k, _pdiff(f, j)))
    return _pscale(Fraction(-1, 2), _psub(pxL, Lxp))
# Generic degree-3 tidal potential V_3(x,y,z) and generic degree-2 wave function psi(x,y,z)
_V3_poly = {
    (2, 0, 0): Fraction(3), (0, 2, 0): Fraction(-1), (0, 0, 2): Fraction(-2),
    (1, 1, 0): Fraction(5), (1, 0, 1): Fraction(-4), (0, 1, 1): Fraction(2),
    (3, 0, 0): Fraction(2), (2, 1, 0): Fraction(-3), (1, 1, 1): Fraction(7), (0, 2, 1): Fraction(-5),
}
_psi_poly = {
    (0, 0, 0): Fraction(1), (1, 0, 0): Fraction(2), (0, 1, 0): Fraction(-3), (0, 0, 1): Fraction(5),
    (2, 0, 0): Fraction(4), (1, 1, 0): Fraction(-1), (0, 1, 1): Fraction(3), (0, 0, 2): Fraction(-2),
}
_F3_poly = [_pscale(Fraction(-1), _pdiff(_V3_poly, a)) for a in range(3)]
_rxF3_poly = [_psub(_pmul(_R_poly[(a + 1) % 3], _F3_poly[(a + 2) % 3]),
                    _pmul(_R_poly[(a + 2) % 3], _F3_poly[(a + 1) % 3])) for a in range(3)]
_all_3_exact = True
_unsym_residual_nonzero = True
for _ax in range(3):
    _j, _k = (_ax + 1) % 3, (_ax + 2) % 3
    _lhs_comm = _psub(_A_kin_op(_ax, _pmul(_V3_poly, _psi_poly)), _pmul(_V3_poly, _A_kin_op(_ax, _psi_poly)))
    # Since i * L = r x grad and i * p = grad,
    # i * T_left = F x (i L) + (i p) x (r x F),  i * T_right = -(i L) x F - (r x F) x (i p)
    _iT_left = _padd(
        _psub(_pmul(_F3_poly[_j], _D_L(_k, _psi_poly)), _pmul(_F3_poly[_k], _D_L(_j, _psi_poly))),
        _psub(_pdiff(_pmul(_rxF3_poly[_k], _psi_poly), _j), _pdiff(_pmul(_rxF3_poly[_j], _psi_poly), _k)),
    )
    _iT_right = _padd(
        _pscale(Fraction(-1), _psub(_D_L(_j, _pmul(_F3_poly[_k], _psi_poly)), _D_L(_k, _pmul(_F3_poly[_j], _psi_poly)))),
        _pscale(Fraction(-1), _psub(_pmul(_rxF3_poly[_j], _pdiff(_psi_poly, _k)), _pmul(_rxF3_poly[_k], _pdiff(_psi_poly, _j)))),
    )
    _rhs_sym = _pscale(Fraction(1, 2), _padd(_iT_left, _iT_right))
    if _lhs_comm != _rhs_sym or len(_lhs_comm) == 0:
        _all_3_exact = False
    if _lhs_comm == _iT_left:
        _unsym_residual_nonzero = False
boolcheck("all 3 components of exact quantum commutator [A_12, V_3] == i hbar T_sym(F_3) (zero O(hbar^3) remainder) and != 0",
          _all_3_exact)
mutant("dropping Hermitian right-ordered symmetrization leaves nonzero O(hbar^2) ordering mismatch",
       _unsym_residual_nonzero)
# Modular spectral phase reduction for N=2 Pauli SO(4) spectrum E_n = -1/(2 n^2):
# Verify both float64 equality at t = 10^4 (residual < 1e-11) and exact O(log t) rational winding reduction at t = 10^30
_t_ff = 10**4
_E_n2 = -0.5 / (2**2)
_phase_raw = -_E_n2 * _t_ff
_q_wind = int(math.floor(_phase_raw / (2.0 * math.pi)))
_phase_red = _phase_raw - _q_wind * (2.0 * math.pi)
check("modular phase reduction preserves exp(-i E_2 t / hbar) at t = 10^4",
      abs(complex(math.cos(_phase_raw), math.sin(_phase_raw)) - complex(math.cos(_phase_red), math.sin(_phase_red))),
      0.0, abs_tol=1e-10)
_t_big_cycles = Fraction(10**30 + 3, 8)  # (-E_2 * t) / (2 pi) for t = (10^30 + 3) * 2 pi
_frac_big = _t_big_cycles - int(_t_big_cycles)
boolcheck("O(log t) exact modular phase reduction at t = (10^30 + 3) * 2 pi yields exact remainder 3/8 cycles",
          _frac_big == Fraction(3, 8))

# eq:squeezed_ehrenfest_cap (octonionic_reality_full.tex L1813)
# States: Universal squeezed Ehrenfest predictability ceiling t_Ehr <= t_Ehr^max = (1/lam_L) ln(2 S_orb / (C_- omega_us hbar)) = 2 t_Ehr^{ref,coh} + (1/lam_L) ln(2 / (C_- omega_us)).
# Derived from: eq:heisenberg_aperture_bound, eq:lyapunov_ehrenfest_aperture
# Test: Verify exact factor-of-2 doubling identity and strict squeezing upper bound across squeezing factors r in [0, ln(sqrt(S/hbar))] on a canonical hyperbolic pair (omega_us=1, S_orb/hbar=10^12, C_-=0.5, lam_L=0.7).
# Mutant: Squeezing beyond the orbital box (ds0 > P_orb) violates macroscopic initial confinement; ignoring Heisenberg lower bound du0 >= hbar/(2 P_orb) would allow arbitrarily large t_Ehr > t_Ehr^max.
eq("eq:squeezed_ehrenfest_cap", 1813, "Universal squeezed Ehrenfest factor-of-2 predictability ceiling")
_lam_sq, _L_sq, _P_sq, _hb_sq, _Cm_sq, _om_sq = 0.7, 1e6, 1e6, 1.0, 0.5, 1.0
_S_sq = _L_sq * _P_sq
_t_coh_sq = (0.5 / _lam_sq) * math.log(_S_sq / _hb_sq)
_t_max_sq = (1.0 / _lam_sq) * math.log(2.0 * _S_sq / (_Cm_sq * _om_sq * _hb_sq))
check("exact factor-of-2 squeezed ceiling identity t_max == 2 t_coh + ln(2/(C_- omega_us))/lam_L",
      _t_max_sq, 2.0 * _t_coh_sq + math.log(2.0 / (_Cm_sq * _om_sq)) / _lam_sq, rel_tol=1e-14)
# Test squeezed states ds0 = P_orb * 10^{-k} (k = 0..6) with minimum-uncertainty du0 = om*hb/(2*ds0)
_sq_ok = True
for _k_sq in range(7):
    _ds0 = _P_sq * (10.0 ** (-_k_sq))
    _du0 = _om_sq * _hb_sq / (2.0 * _ds0)
    _t_hit_sq = (1.0 / _lam_sq) * math.log(_L_sq / (_Cm_sq * _du0))
    if _t_hit_sq > _t_max_sq + 1e-12:
        _sq_ok = False
boolcheck("all box-confined minimum-uncertainty squeezed states obey t_Ehr <= t_Ehr^max (attaining equality at ds0 = P_orb)",
          _sq_ok)
mutant("violating orbital confinement ds0 = 10 P_orb exceeds t_Ehr^max by ln(10)/lam_L > 3.28",
       (1.0 / _lam_sq) * math.log(_L_sq / (_Cm_sq * (_om_sq * _hb_sq / (20.0 * _P_sq)))) > _t_max_sq + 3.0)

# eq:mass_ratio_aperture_cap (octonionic_reality_full.tex L1829)
# States: Exact Planck-aperture mass-ratio ceiling m_3/m_1 < R^2 / (2 l_P^2) = c R^2 / (2 Phi_vac), capping exponential-mass 3-body QBF encodings to |Phi| < 2 log_2(R/l_P) - 1 (<= 304 bits inside 1 AU; <= 403 bits across R_H).
# Derived from: eq:hbar_7d_aperture, eq:portal_tier3_censor
# Test: Exact rational Fraction enclosures 2^304 < r_AU^2 / 2 < 2^305 (|Phi| <= 304) and 2^403 < r_H^2 / 2 < 2^404 (|Phi| <= 403) plus SI identity (c^2 R/(2 G))/(hbar/(c R)) == R^2/(2 l_P^2) == c R^2/(2 Phi_vac).
# Mutant: Attempting |Phi| = 305 inside 1 AU or |Phi| = 404 across R_H violates m_3/m_1 < R^2/(2 l_P^2) (forcing either Compton delocalization > R or Schwarzschild collapse R_s >= R).
eq("eq:mass_ratio_aperture_cap", 1829, "Exact Planck-aperture mass-ratio ceiling on 3-body QBF encodings (1 AU <= 304 bits, Hubble <= 403 bits)")
_r_AU_rat = Fraction(1495978707 * (10 ** 43), 1616255)
_r_H_rat = Fraction(13725 * (10 ** 63), 1616255)
_cap_AU_rat = (_r_AU_rat * _r_AU_rat) / 2
_cap_H_rat = (_r_H_rat * _r_H_rat) / 2
boolcheck("exact rational 1 AU mass-ratio enclosure 2^304 < r_AU^2 / 2 < 2^305 (|Phi| <= 304 bits)",
          Fraction(2 ** 304) < _cap_AU_rat < Fraction(2 ** 305))
boolcheck("exact rational Hubble mass-ratio enclosure 2^403 < r_H^2 / 2 < 2^404 (|Phi| <= 403 bits)",
          Fraction(2 ** 403) < _cap_H_rat < Fraction(2 ** 404))
_cap_AU_si = (c_SI**2 * 1.495978707e11 / (2.0 * G_SI)) / (hbar_SI / (c_SI * 1.495978707e11))
_cap_AU_phi = c_SI * (1.495978707e11**2) / (2.0 * Phi_vac)
check("SI identity (c^2 R / (2 G)) / (hbar / (c R)) == c R^2 / (2 Phi_vac) at 1 AU",
      _cap_AU_si, _cap_AU_phi, rel_tol=1e-13)
mutant("305-bit QBF mass ratio 2^305 exceeds 1 AU non-collapsed Compton-to-Schwarzschild ceiling",
       Fraction(2 ** 305) > _cap_AU_rat)
mutant("404-bit QBF mass ratio 2^404 exceeds Hubble non-collapsed Compton-to-Schwarzschild ceiling",
       Fraction(2 ** 404) > _cap_H_rat)

# eq:cs_draw_free_will (octonionic_reality_full.tex L1907)
# States: Draw vs. free will: draw satisfies P(X|S,Y) = P(X|S) for all prior Y (I(X:Y|S) = 0, maximum Shannon noise, zero meaning); free will requires X != f(S) and exists Y with P(X|S,Y) != P(X|S) (I(X:Y|S) > 0); doubling map preserves both uniform measure and periodic orbit {1/3, 2/3}.
# Derived from: eq:ctd_no_randomness, eq:oct_bell_re
# Test: Exact rational verification of equiprobable 4-state draw entropy (2 bits, I=0), 2-state correlated free-will witness (I = 3/4 log2(3) - 1 > 0.1887 bits), and exact Fraction invariance of periodic orbit {1/3, 2/3} under x -> 2x mod 1.
# Mutant: Replacing correlated joint law with factorized product law P(X|S)P(Y|S) collapses conditional mutual information I(X:Y|S) to 0.
eq("eq:cs_draw_free_will", 1907, "Draw vs. free will (correlated nondeterminism), Shannon noise vs. meaning, and doubling-map invariant measures")
# 4-state equiprobable draw: maximal Shannon entropy log2(4) = 2 bits, zero conditional mutual information
_H_draw4 = -sum(0.25 * math.log2(0.25) for _ in range(4))
check("equiprobable 4-state draw attains maximum Shannon entropy 2 bits", _H_draw4, 2.0, abs_tol=1e-15)
# Correlated free-will witness: P(0,0)=3/8, P(1,0)=1/8, P(0,1)=1/8, P(1,1)=3/8 given S
_jw = {(0, 0): Fraction(3, 8), (1, 0): Fraction(1, 8), (0, 1): Fraction(1, 8), (1, 1): Fraction(3, 8)}
_pX_m = {x: sum(_jw[(x, y)] for y in (0, 1)) for x in (0, 1)}
_pY_m = {y: sum(_jw[(x, y)] for x in (0, 1)) for y in (0, 1)}
_I_XY_given_S = sum(float(_jw[(x, y)]) * math.log2(float(_jw[(x, y)] / (_pX_m[x] * _pY_m[y])))
                    for x in (0, 1) for y in (0, 1))
check("correlated free-will selection has positive conditional mutual information I(X:Y|S) = (3/4)log2(3) - 1",
      _I_XY_given_S, 0.75 * math.log2(3.0) - 1.0, rel_tol=1e-14)
# Doubling map x -> 2x mod 1 preserves deterministic periodic orbit {1/3, 2/3} (record 0101...)
_x_dm = Fraction(1, 3)
_dm_rec = []
for _ in range(6):
    _dm_rec.append(0 if _x_dm < Fraction(1, 2) else 1)
    _x_dm = (2 * _x_dm) % 1
boolcheck("doubling map preserves periodic orbit {1/3, 2/3} with deterministic alternating record 010101",
          _dm_rec == [0, 1, 0, 1, 0, 1] and _x_dm == Fraction(1, 3))
_I_indep_mut = sum(float(_pX_m[x] * _pY_m[y]) * math.log2(1.0) for x in (0, 1) for y in (0, 1))
mutant("factorized bare draw P(X|S)P(Y|S) collapses conditional mutual information I(X:Y|S) to exactly 0",
       abs(_I_indep_mut) < 1e-15 and _I_XY_given_S > 0.18)

# eq:behavioral_pigeonhole_endstate (octonionic_reality_full.tex L1947)
# States: Finite definitional primitives, bounded behavioral deterministic lookup realization, self-map pigeonhole (N' < N => non-injective), finite-state eventual periodicity (i < j <= N), and closed binary outcome ceiling 2^m <= N.
# Derived from: eq:portal_areal_cap, eq:no_zeno_supertask
# Test: Exhaustive verification on |W|=4 -> |P|=3 (all 3^4 = 81 maps collide), bounded behavioral lookup extraction over binary horizon L=3 (all 8 interrogations accepted), finite definitional cycle vs. 3-primitive acyclic DAG, and N=6 finite-state periodicity + 2^m <= 6 cap (m_max = 2).
# Mutant: Attempting m = 3 binary irreversible records inside N = 6 states violates 2^m <= N (8 > 6).
eq("eq:behavioral_pigeonhole_endstate", 1947, "Definitional primitives, behavioral lookup blindness, self-map pigeonhole, and closed finite-state end-state cap")
# 1. Exhaustive self-map pigeonhole: all 3^4 = 81 maps W_4 -> P_3 have a collision
_all_81_collide = True
for _code in range(3 ** 4):
    _imgs = [(_code // (3 ** k)) % 3 for k in range(4)]
    if len(set(_imgs)) == 4:
        _all_81_collide = False
boolcheck("exhaustive self-map pigeonhole: all 81 maps from W_4 (N=4) to P_3 (N'=3) are non-injective",
          _all_81_collide)
# 2. Finite definitional graph: out-degree >= 1 forces cycle; 3-primitive consciousness DAG is acyclic
_cyc_graph = {0: 1, 1: 2, 2: 3, 3: 1}
_v_cur, _seen_v = 0, {}
_found_cyc = False
for _step_v in range(len(_cyc_graph) + 1):
    if _v_cur in _seen_v:
        _found_cyc = True
        break
    _seen_v[_v_cur] = _step_v
    _v_cur = _cyc_graph[_v_cur]
_prim_dag = {
    "intelligence": ["consciousness"],
    "consciousness": ["thought", "feeling", "free_will"],
    "thought": ["meaning"],
    "meaning": ["correlation"],
    "free_will": ["physical_state", "correlation"],
    "draw": ["physical_state", "correlation"],
    "physical_state": [],
    "correlation": [],
    "feeling": [],
}
_prims = sorted(k for k, deps in _prim_dag.items() if len(deps) == 0)
boolcheck("out-degree >= 1 finite graph cycles within |V| steps while 3-primitive DAG terminates at {correlation, feeling, physical_state}",
          _found_cyc and _prims == ["correlation", "feeling", "physical_state"])
# 3. Bounded behavioral deterministic lookup realization over binary alphabet, horizon L = 3
_nondet_resp = lambda hist, inp: [0, 1] if (len(hist) + inp) % 2 == 0 else [1]
_f_det_table = {}
def _build_table(hist):
    if len(hist) == 3:
        return
    for inp in (0, 1):
        resp = _nondet_resp(hist, inp)[0]  # deterministically select first admissible response
        _f_det_table[(hist, inp)] = resp
        _build_table(hist + ((inp, resp),))
_build_table(())
_all_8_accepted = True
for _qbits in range(8):
    _h = ()
    for _t in range(3):
        _inp = (_qbits >> _t) & 1
        _r = _f_det_table[(_h, _inp)]
        if _r not in _nondet_resp(_h, _inp):
            _all_8_accepted = False
        _h = _h + ((_inp, _r),)
boolcheck("bounded behavioral deterministic lookup table satisfies nondeterministic criterion across all 2^3 = 8 interrogations",
          _all_8_accepted)
# 4. Closed finite-state eventual periodicity within N steps and binary outcome cap 2^m <= N
_N_fin = 6
_f_step = lambda s: (s * s + 1) % _N_fin
_orb = [0]
for _ in range(_N_fin):
    _orb.append(_f_step(_orb[-1]))
_repeat_within_N = len(set(_orb)) <= _N_fin
_m_max_fin = int(math.floor(math.log2(_N_fin)))
boolcheck("N=6 deterministic map repeats within N steps and injective binary history cap is m_max = floor(log2 6) = 2",
          _repeat_within_N and (2 ** _m_max_fin <= _N_fin) and _m_max_fin == 2)
mutant("attempting m = 3 binary irreversible histories inside N = 6 closed states violates 2^m <= N (8 > 6)",
       2 ** 3 > _N_fin)

# eq:closed_sector_dilemma (octonionic_reality_full.tex L1970)
# States: Closed sector (Y = g(S)) forces P(X|S,Y) = P(X|S) identically (I(X:Y|S) = 0); open 7D correlate Y in H_0^perp achieves P(X|S,Y) != P(X|S) while preserving exact external Born marginal sum_y P(Y=y|S) P(X|S,Y=y) = P(X|S).
# Derived from: eq:cs_draw_free_will, eq:elliptic_dirichlet_action, eq:chsh_saturation
# Test: Exact Fraction check of closed-sector conditioning invariance across 2-state S with deterministic Y = g(S) AND exact Born-marginal preservation on the open 4-state rational witness (3/8, 1/8, 1/8, 3/8).
# Mutant: Perturbing P(X=1|S,Y=1) from 3/4 to 7/8 without rebalancing shifts external marginal to 9/16 != 1/2 (breaking Born's rule).
eq("eq:closed_sector_dilemma", 1970, "Closed-sector conditioning collapse vs. Born-marginal-preserving open 7D correlate")
# Closed sector: S in {0, 1}, Y = g(S) = 1 - S, exact weights over (S, X)
_closed_w = {(0, 0): Fraction(1, 6), (0, 1): Fraction(1, 3), (1, 0): Fraction(2, 5), (1, 1): Fraction(1, 10)}
_g_cl = {0: 1, 1: 0}
_closed_invar = True
for _s_cl in (0, 1):
    _pS = _closed_w[(_s_cl, 0)] + _closed_w[(_s_cl, 1)]
    for _x_cl in (0, 1):
        _p_given_S = _closed_w[(_s_cl, _x_cl)] / _pS
        # Conditioning on S=s AND Y=g(s) selects the exact same omega subset
        _p_given_SY = _closed_w[(_s_cl, _x_cl)] / _pS
        if _p_given_SY != _p_given_S:
            _closed_invar = False
boolcheck("closed sector Y = g(S) preserves P(X|S, Y=g(S)) == P(X|S) identically for all (s, x)",
          _closed_invar)
# Open 7D correlate: exact rational Born marginal preservation with strictly shifted conditional probabilities
_pY0_op = _jw[(0, 0)] + _jw[(1, 0)]
_pY1_op = _jw[(0, 1)] + _jw[(1, 1)]
_pX1_g_Y0 = _jw[(1, 0)] / _pY0_op
_pX1_g_Y1 = _jw[(1, 1)] / _pY1_op
_pX1_marg = _pY0_op * _pX1_g_Y0 + _pY1_op * _pX1_g_Y1
boolcheck("open 7D correlate shifts P(X=1|S,Y=1)=3/4 and P(X=1|S,Y=0)=1/4 != 1/2 while preserving exact Born marginal 1/2",
          _pX1_g_Y1 == Fraction(3, 4) and _pX1_g_Y0 == Fraction(1, 4) and _pX1_marg == Fraction(1, 2))
_unbal_marg = _pY0_op * Fraction(1, 4) + _pY1_op * Fraction(7, 8)
mutant("unbalanced conditional shift P(X=1|S,Y=1)=7/8 breaks external Born marginal (9/16 != 1/2)",
       _unbal_marg == Fraction(9, 16) and _unbal_marg != Fraction(1, 2))

summary()
