"""Builds certificates.json. Nothing here is trusted: both checkers verify the result."""
import copy, importlib.util, json, sys
from fractions import Fraction as F
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent / "deliverable"
spec = importlib.util.spec_from_file_location("cc", ROOT / "rigidity_collapse_cert_checker.py")
cc = importlib.util.module_from_spec(spec); spec.loader.exec_module(cc)

# ---------- linear algebra ----------
def rref(A):
    A = [r[:] for r in A]; piv = []; r = 0
    for c in range(len(A[0]) if A else 0):
        k = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]
        q = A[r][c]; A[r] = [x / q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A): break
    return A, piv
def null(A, w):
    if not A: return [[F(int(i == j)) for i in range(w)] for j in range(w)]
    R, piv = rref(A); out = []
    for f in range(w):
        if f in piv: continue
        v = [F(0)] * w; v[f] = F(1)
        for i, c in enumerate(piv): v[c] = -R[i][f]
        out.append(tidy(v))
    return out
def tidy(v):
    from math import lcm, gcd
    l = lcm(*[x.denominator for x in v]); w = [int(x * l) for x in v]; g = gcd(*w) or 1
    s = next(x for x in w if x)
    return [F(x, g) * (1 if s > 0 else -1) for x in w]
def inv(A):
    n = len(A)
    R, piv = rref([list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)])
    if piv[:n] != list(range(n)): raise SystemExit("singular")
    return [r[n:] for r in R]
def mul(A, B): return [[sum((x * y for x, y in zip(r, c)), F(0)) for c in zip(*B)] for r in A]
def T(A): return [list(c) for c in zip(*A)]
def indep(rows):
    """indices of a maximal independent set of rows"""
    return rref(T(rows))[1] if rows else []
def solve(A, b):
    R, piv = rref([list(r) + [y] for r, y in zip(A, b)]); n = len(A[0])
    if n in piv: raise SystemExit("no solution")
    x = [F(0)] * n
    for i, c in enumerate(piv): x[c] = R[i][n]
    return x
def ldl(H):
    n = len(H); L = [[F(int(i == j)) for j in range(n)] for i in range(n)]; D = [F(0)] * n
    for j in range(n):
        D[j] = H[j][j] - sum(L[j][k] ** 2 * D[k] for k in range(j))
        for i in range(j + 1, n):
            x = H[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            if D[j] == 0:
                if x != 0: raise SystemExit("no LDL")
                L[i][j] = F(0)
            else: L[i][j] = x / D[j]
    return L, D

# ---------- output ----------
def s(x): return str(F(x))
def out(x):
    if isinstance(x, bool) or x is None or isinstance(x, (str,)): return x
    if isinstance(x, F): return s(x)
    if isinstance(x, (list, tuple)): return [out(y) for y in x]
    if isinstance(x, dict): return {k: out(v) for k, v in x.items()}
    if isinstance(x, int): return x
    raise SystemExit(type(x))
def Q(x): return [Q(y) for y in x] if isinstance(x, (list, tuple)) else F(x)
def cfg(v, d): return [v[i:i + d] for i in range(0, len(v), d)]

SUITE = []
def add(name, pillar, kind, size, data, note, expect=()):
    SUITE.append(dict(name=name, pillar=pillar, note=note, expect=list(expect), kind=kind, size=size, data=out(data)))
    return data

# ---------- rigidity ----------
def rigidity(pos, ends, hide_flex=False, hide_stress=False):
    pos = Q(pos); n = len(pos); d = len(pos[0]); e = len(ends); N = n * d
    R = cc.rigidity_matrix(ends, pos, d); triv = cc.trivial_motions(pos, d)
    pins = indep(T(triv))                                  # coordinates that stop every trivial motion
    assert len(pins) == len(triv)
    unit = lambda i: [F(int(i == j)) for j in range(N)]
    flex = null(R + [unit(i) for i in pins], N)
    stress = null(T(R), e)
    B = triv + flex
    I = indep(T(B)); C = [x for x in range(N) if x not in I]
    BI = inv([[b[i] for b in B] for i in I])               # B[I]^-1, rows = basis index
    dual = [[F(0)] * N for _ in B]
    for k in range(len(B)):
        for t, i in enumerate(I): dual[k][i] = BI[k][t]
    K = indep(R); J = [k for k in range(e) if k not in K]
    zd = [[F(0)] * e for _ in stress]
    if stress:
        ZJ = inv([[z[j] for z in stress] for j in J])
        for k in range(len(stress)):
            for t, j in enumerate(J): zd[k][j] = ZJ[k][t]
    X = [[F(0)] * e for _ in range(N)]
    if K:
        W = inv([[R[k][c] for c in C] for k in K])
        for a, c in enumerate(C):
            for b, k in enumerate(K): X[c][k] = W[a][b]
    t = len(triv)
    if hide_flex: flex, dual = [], dual[:t]
    if hide_stress: stress, zd = [], []
    dt = [[None] * d for _ in range(d)]; q = 0
    for a in range(d):
        for b in range(a, d): dt[a][b] = cfg(dual[q], d); q += 1
    data = dict(ends=[list(x) for x in ends], pos=pos, flex=[cfg(f, d) for f in flex], stress=stress, dualTriv=dt,
                dualFlex=[cfg(f, d) for f in dual[t:]], dualStress=zd, inverse=cfg(X, d),
                flexes=len(flex), stresses=len(stress), index=d * n - e - d * (d + 1) // 2)
    return dict(d=d, n=n, e=e, m=len(flex), s=len(stress)), data

def prestress(pos, ends, kind, weight, stable):
    size, frame = rigidity(pos, ends); w = Q(weight)
    sg = 1 if stable else -1
    H = [[sg * cc.mutual_energy(frame["ends"], w, u, v) for v in frame["flex"]] for u in frame["flex"]]
    L, D = ldl(H)
    return size, dict(frame=frame, kind=kind, prestress=w, stable=stable, low=L, pivots=D)

def globally(pos, ends, kind, weight):
    pos = Q(pos); w = Q(weight); n = len(pos); d = len(pos[0]); e = len(ends)
    O = cc.stress_matrix(ends, w, n); L, D = ldl(O)
    keep = [k for k in range(n) if D[k] != 0]
    S = [[L[i][k] for i in range(n)] for k in keep]; g = [D[k] for k in keep]
    P = [[F(1)] + p for p in pos]
    lift = mul(T(S), inv(mul(S, T(S))))
    A = mul(inv(mul(T(P), P)), T(P))
    gaps = cc.spans(ends, pos)
    conic = []
    for a in range(d):
        row = []
        for b in range(d):
            M = [[2 * gaps[k][x] * gaps[k][y] if w[k] else F(0) for k in range(e)] for x in range(d) for y in range(d)]
            rhs = [F(int(a == x) * int(b == y) + int(b == x) * int(a == y)) for x in range(d) for y in range(d)]
            row.append(solve(M, rhs))
        conic.append(row)
    return dict(d=d, n=n, e=e, r=len(keep)), dict(ends=[list(x) for x in ends], pos=pos, kind=kind, prestress=w,
        weights=g, squares=S, lift=lift, affine0=A[0], affine=A[1:], conic=conic)

def tamper(data, *edits):
    """edits: (path, value)"""
    data = copy.deepcopy(data)
    for path, value in edits:
        x = data
        for p in path[:-1]: x = x[p]
        x[path[-1]] = Q(value) if isinstance(value, F) else value
    return data

# ===== Pillar 1 =====
K33 = [(i, j) for i in range(3) for j in range(3, 6)]
sz, tri = rigidity([[0, 0], [1, 0], [0, 1]], [(0, 1), (1, 2), (0, 2)])
add("triangle", 1, "rigidity", sz, tri, "A triangle: no flex, no self-stress.")
size_sq, sq = rigidity([[0, 0], [1, 0], [1, 1], [0, 1]], [(0, 1), (1, 2), (2, 3), (0, 3)])
add("openSquare", 1, "rigidity", size_sq, sq, "Four bars in a square: one flex, no self-stress.")
size_br, br = rigidity([[0, 0], [1, 0], [1, 1], [0, 1]], [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)])
add("bracedSquare", 1, "rigidity", size_br, br, "The square with both diagonals: no flex, one self-stress.")
size_col, col = rigidity([[0, 0], [1, 0], [2, 0]], [(0, 1), (1, 2), (0, 2)])
add("flatTriangle", 1, "rigidity", size_col, col, "A triangle pressed flat onto a line: the count says 0, and there is one flex and one self-stress.")
general = [[0, 0], [2, 0], [1, 2], [3, 1], [-1, 1], [1, -1]]
size_gen, k33g = rigidity(general, K33)
add("k33General", 1, "rigidity", size_gen, k33g, "K(3,3) off every conic: no flex, no self-stress.")
circle = [[1, 0], [0, 1], [-1, 0], ["3/5", "4/5"], ["-3/5", "4/5"], ["0", "-1"]]
size_con, k33c = rigidity(circle, K33)
add("k33Circle", 1, "rigidity", size_con, k33c, "The same graph on the unit circle: one flex and one self-stress.")
tet_ends = [(i, j) for i in range(4) for j in range(i + 1, 4)]
sz, tet = rigidity([[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]], tet_ends)
add("tetrahedron", 1, "rigidity", sz, tet, "A tetrahedron in space: no flex, no self-stress.")
bip = [(i, j) for i in range(5) for j in range(i + 1, 5) if (i, j) != (0, 1)]
ban = bip + [(a if a < 2 else a + 3, b if b < 2 else b + 3) for a, b in bip]
bpos = [[0, 0, 0], [0, 0, 3], [1, 0, 1], [0, 1, 1], [-1, -1, 2], [3, 1, 1], [2, 2, 1], [1, 3, 2]]
size_ban, banana = rigidity(bpos, ban)
add("doubleBanana", 1, "rigidity", size_ban, banana, "Two pointed bodies hinged at two joints in space: the count says 0, and there is one flex and one self-stress.")

sz, x = rigidity([[0, 0], [0, 0], [1, 0]], [(0, 1), (1, 2), (0, 2)])
add("zeroMember", 1, "rigidity", sz, x, "Two joints of one member coincide.", ["zeroLength"])
sz, x = rigidity([[0, 0], [1, 0], [1, 1], [0, 1]], [(0, 1), (1, 2), (2, 3), (0, 3)], hide_flex=True)
add("squareHidesFlex", 1, "rigidity", sz, x, "The open square claimed rigid.", ["motionsIncomplete"])
sz, x = rigidity([[0, 0], [1, 0], [1, 1], [0, 1]], [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)], hide_stress=True)
add("bracedHidesStress", 1, "rigidity", sz, x, "The braced square claimed free of self-stress.", ["stressesIncomplete"])
sz, x = rigidity(circle, K33, hide_flex=True, hide_stress=True)
add("k33CircleByCount", 1, "rigidity", sz, x, "K(3,3) on the circle claimed rigid because the count is 0.", ["motionsIncomplete", "stressesIncomplete"])
add("flatWrongFlex", 1, "rigidity", size_col, tamper(col, (("flex", 0, 1), [F(1), F(1)])), "The middle joint also moves along the line.",
    ["flexNotMotion", "motionsDependent", "motionsIncomplete"])
add("flatWrongStress", 1, "rigidity", size_col, tamper(col, (("stress", 0, 0), F(3))), "One force of the self-stress is wrong.",
    ["stressUnbalanced", "stressesIncomplete"])
add("flatWrongDual", 1, "rigidity", size_col, tamper(col, (("dualFlex", 0, 1, 1), F(2))), "A dual vector of the wrong size.",
    ["motionsDependent", "motionsIncomplete"])
add("flatWrongStressDual", 1, "rigidity", size_col, tamper(col, (("dualStress", 0), [F(0), F(0), F(5)])), "A dual self-stress of the wrong size.",
    ["stressesDependent", "stressesIncomplete"])
add("triangleWrongIndex", 1, "rigidity", dict(d=2, n=3, e=3, m=0, s=0), tamper(tri, (("index",), 1)), "The count is off by one.", ["countMismatch"])

# ===== Pillar 2 =====
chain = [[0, 0], [1, 0], [2, 0]]; ce = [(0, 1), (1, 2), (0, 2)]
size_t, taut = prestress(chain, ce, ["cable", "cable", "strut"], [2, 2, -1], True)
add("tautChain", 2, "prestress", size_t, taut, "Two cables in line, held taut by a strut: the tension stiffens the flex.")
size_p, push = prestress(chain, ce, ["strut", "strut", "cable"], [-2, -2, 1], False)
add("pushedChain", 2, "prestress", size_p, push, "The same line with every force reversed: the flex releases energy.")
long_chain = [[0, 0], [1, 0], [2, 0], [3, 0]]; le = [(0, 1), (1, 2), (2, 3), (0, 3)]
size_l, taut3 = prestress(long_chain, le, ["cable"] * 3 + ["strut"], [3, 3, 3, -1], True)
add("tautChainThree", 2, "prestress", size_l, taut3, "Three cables in line under tension: two flexes, both stiffened.")
size_l, push3 = prestress(long_chain, le, ["strut"] * 3 + ["cable"], [-3, -3, -3, 1], False)
add("pushedChainThree", 2, "prestress", size_l, push3, "Three links in line under compression: both flexes release energy.")
web = [[1, 1, 0], [-1, 1, 0], [-1, -1, 0], [1, -1, 0]]; we = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
size_w, webc = prestress(web, we, ["cable"] * 4 + ["strut"] * 2, [1, 1, 1, 1, -1, -1], True)
add("crossInSpace", 2, "prestress", size_w, webc, "A flat square of cables with two crossing struts, in space: the prestress stiffens the fold out of the plane.")
size_w, webr = prestress(web, we, ["strut"] * 4 + ["cable"] * 2, [-1, -1, -1, -1, 1, 1], False)
add("crossInSpaceReversed", 2, "prestress", size_w, webr, "Struts and cables exchanged: the same fold releases energy.")
w = k33c["stress"][0]
en = cc.mutual_energy(K33, w, k33c["flex"][0], k33c["flex"][0])
w = [x if en > 0 else -x for x in w]
size_k, k33p = prestress(circle, K33, ["bar"] * 9, w, True)
add("k33CirclePrestressed", 2, "prestress", size_k, k33p, "K(3,3) on the circle: its self-stress stiffens its flex.")

square = [[1, 1], [-1, 1], [-1, -1], [1, -1]]
size_g, cross = globally(square, we, ["cable"] * 4 + ["strut"] * 2, [1, 1, 1, 1, -1, -1])
add("crossGlobal", 2, "global", size_g, cross, "Square of cables with crossing struts: every admissible placement in any dimension is congruent to it.")
size_lg, line = globally([[0], [1], [3]], ce, ["cable", "cable", "strut"], [6, 3, -2])
add("lineGlobal", 2, "global", size_lg, line, "Two cables and a strut on a line.")
pent = [[0, 0], [4, 0], [5, 3], [2, 5], [-1, 3]]
pe = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 2), (1, 3), (1, 4)]
R = cc.rigidity_matrix(pe, Q(pent), 2); z = null(T(R), 8); assert len(z) == 1
w = z[0] if z[0][0] > 0 else [-x for x in z[0]]
size_pt, pentc = globally(pent, pe, ["cable" if x > 0 else "strut" for x in w], w)
add("pentagonGlobal", 2, "global", size_pt, pentc, "A convex pentagon with cables on the outline and three struts inside.")
octa = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]
oe = [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2] + [(0, 1), (2, 3), (4, 5)]
size_o, octc = globally(octa, oe, ["cable"] * 12 + ["strut"] * 3, [1] * 12 + [-2] * 3)
add("octahedronGlobal", 2, "global", size_o, octc, "Three struts crossing in space inside an octahedron of twelve cables.")

sz, x = prestress(chain, ce, ["strut", "strut", "cable"], [-2, -2, 1], True)
add("pushedClaimedStable", 2, "prestress", sz, x, "The compressed line claimed stable.", ["pivotNotPositive"])
sz, x = prestress(chain, ce, ["cable", "cable", "strut"], [2, 2, -1], False)
add("tautClaimedUnstable", 2, "prestress", sz, x, "The taut line claimed unstable.", ["pivotNotPositive"])
sz, x = prestress(chain, ce, ["cable", "cable", "strut"], [-2, -2, 1], False)
add("pushedCables", 2, "prestress", sz, x, "Cables asked to push.", ["memberSign"])
sz, x = prestress(chain, ce, ["cable", "cable", "strut"], [3, 2, -1], True)
add("tautUnbalanced", 2, "prestress", sz, x, "One cable pulls harder than the other.",
    ["prestressUnbalanced"])
add("chainNotTriangular", 2, "prestress", size_l, tamper(taut3, (("low", 0, 1), F(1))), "The factor has an entry above the diagonal.",
    ["notTriangular", "factorMismatch"])
add("chainWrongPivot", 2, "prestress", size_l, tamper(taut3, (("pivots", 1), F(7))), "A pivot is wrong.", ["factorMismatch"])
sz, x = prestress([[0, 0], [1, 0], [1, 1], [0, 1]], [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)], ["cable"] * 4 + ["strut"] * 2, [1, 1, 1, 1, -1, -1], True)
add("crossWithoutFlex", 2, "prestress", sz, x, "A frame with no flex to stiffen.", ["noFlex"])
size_g, x = globally(square, we, ["strut"] * 4 + ["cable"] * 2, [-1, -1, -1, -1, 1, 1])
add("crossGlobalReversed", 2, "global", size_g, x, "Struts and cables exchanged: the energy is no longer bounded below.", ["weightNotPositive"])
add("crossGlobalWrongForce", 2, "global", size_g, tamper(cross, (("prestress", 0), F(2))), "One cable force is wrong.", ["prestressUnbalanced", "squareMismatch"])
add("crossGlobalWrongKind", 2, "global", size_g, tamper(cross, (("kind", 4), "cable")), "A pushing member declared a cable.", ["memberSign"])
add("crossGlobalWrongLift", 2, "global", size_g, tamper(cross, (("lift", 0, 0), F(1))), "The rank condition is not met.", ["affineKernelOpen"])
add("crossGlobalWrongConic", 2, "global", size_g, tamper(cross, (("conic", 0, 1, 4), F(1))), "The direction condition is not met.", ["conicOpen"])

# ===== Pillar 3 =====
def column(k, L, P, n, case, shape=None):
    k, L, P = F(k), F(L), F(P); H = cc.column_matrix(k, L, P, n)
    ev = dict(case=case)
    if case != "buckled": ev["low"], ev["pivots"] = ldl(H)
    if case != "stable": ev["shape"] = Q(shape)
    return dict(n=n), dict(spring=k, link=L, load=P, evidence=ev)
def col_add(name, note, expect=(), *, edit=(), **kw):
    sz, x = column(**kw); add(name, 3, "column", sz, tamper(x, *edit), note, expect)
col_add("twoLinksBelow", "Two links, k = 3, L = 2, critical load 3: stable at load 5/2.", k=3, L=2, P="5/2", n=1, case="stable")
col_add("twoLinksCritical", "Two links: the critical load is exactly 2 k / L = 3.", k=3, L=2, P=3, n=1, case="critical", shape=[1])
col_add("twoLinksAbove", "Two links buckle at load 7/2.", k=3, L=2, P="7/2", n=1, case="buckled", shape=[1])
col_add("threeLinksBelow", "Three links, k = 3, L = 2: stable at load 1.", k=3, L=2, P=1, n=2, case="stable")
col_add("threeLinksCritical", "Three links: the critical load is exactly k / L = 3/2.", k=3, L=2, P="3/2", n=2, case="critical", shape=[1, 1])
col_add("threeLinksAbove", "Three links buckle at load 2.", k=3, L=2, P=2, n=2, case="buckled", shape=[1, 1])
col_add("fourLinksBelow", "Four links, k = L = 1: stable at load 585/1000. The critical load 2 - sqrt 2 is irrational.", k=1, L=1, P="117/200", n=3, case="stable")
col_add("fourLinksAbove", "Four links buckle at load 586/1000.", k=1, L=1, P="293/500", n=3, case="buckled", shape=[12, 17, 12])
col_add("sixLinksBelow", "Six links, k = L = 1: stable at load 267/1000. The critical load is 2 - sqrt 3.", k=1, L=1, P="267/1000", n=5, case="stable")
col_add("sixLinksAbove", "Six links buckle at load 268/1000.", k=1, L=1, P="67/250", n=5, case="buckled", shape=[15, 26, 30, 26, 15])
col_add("noSpring", "A joint without a spring.", ["parameterNotPositive", "shapeEnergy"], k=0, L=2, P=0, n=1, case="buckled", shape=[1])
col_add("overloadClaimedStable", "Three links at load 2 claimed stable.", ["pivotNotPositive"], k=3, L=2, P=2, n=2, case="stable")
col_add("criticalTooHigh", "The second critical load 9/2 claimed to be the first.", ["pivotNotPositive"], k=3, L=2, P="9/2", n=2, case="critical", shape=[1, -1])
col_add("criticalTooLow", "A stable load claimed critical.", ["shapeEnergy"], k=3, L=2, P=1, n=2, case="critical", shape=[1, 1])
col_add("buckledNowhere", "A buckled shape that is straight.", ["shapeZero", "shapeEnergy"], k=3, L=2, P=2, n=2, case="buckled", shape=[0, 0])
def cusp(name, a, b, case, note, expect=(), **ev):
    add(name, 3, "cusp", {}, dict(a=F(a), b=F(b), evidence=dict(case=case, **{k: F(v) for k, v in ev.items()})), note, expect)
V = lambda a, b, x: cc.cusp_v(F(a), F(b), F(x))
cusp("oneWellOutside", 3, 4, "single", "Outside the wall: one equilibrium, between 2 and 5/2.", lo=2, hi="5/2")
cusp("oneWellStiff", -1, 2, "single", "Negative a: one equilibrium.", lo=0, hi=2)
cusp("foldAtTwo", 3, 2, "fold", "On the wall: jump 3, released energy 27/4.", r=1, jump=3, release="27/4")
cusp("foldAtQuarter", "3/4", "1/4", "fold", "On the wall: jump 3/2, released energy 27/64.", r="1/2", jump="3/2", release="27/64")
cusp("twoWells", 7, 6, "wells", "Inside the wall: wells at -2 and 3, barrier at -1.", x=-2, y=-1, z=3, left=V(7, 6, -1) - V(7, 6, -2), right=V(7, 6, -1) - V(7, 6, 3))
cusp("twoWellsIrrational", 3, 1, "signs", "Inside the wall with three irrational equilibria.", t0=-2, t1=-1, t2=0, t3=2)
cusp("justInside", 3, "199/100", "signs", "Just inside the wall at b = 2: three equilibria.", t0="-3/2", t1=-1, t2=0, t3="5/2")
cusp("justOutside", 3, "201/100", "single", "Just outside the wall: only the far equilibrium is left.", lo=2, hi="201/100")
cusp("insideClaimedSingle", 3, 1, "single", "Inside the wall, claimed to have one equilibrium.", ["regionMismatch"], lo=0, hi=2)
cusp("outsideClaimedWells", 3, 4, "signs", "Outside the wall, claimed to have three equilibria.", ["regionMismatch", "signMismatch"], t0=-2, t1=-1, t2=0, t3="5/2")
cusp("foldWrongJump", 3, 2, "fold", "The jump is claimed to be 2.", ["rootWrong"], r=1, jump=2, release="27/4")
cusp("foldWrongEnergy", 3, 2, "fold", "The released energy is claimed to be 6.", ["energyMismatch"], r=1, jump=3, release=6)
cusp("wellsWrongRoot", 7, 6, "wells", "The barrier is put at 0.", ["rootWrong", "energyMismatch"], x=-2, y=0, z=3, left=V(7, 6, -1) - V(7, 6, -2), right=V(7, 6, -1) - V(7, 6, 3))
cusp("wellsWrongOrder", 7, 6, "wells", "Barrier and well exchanged.", ["rootOrder"], x=-1, y=-2, z=3, left=V(7, 6, -2) - V(7, 6, -1), right=V(7, 6, -2) - V(7, 6, 3))
cusp("bracketEmpty", 3, 4, "single", "The bracket misses the equilibrium.", ["signMismatch"], lo=0, hi=2)

# ===== Pillar 4 =====
def held(ends, mass, g, pos, reaction, accel=F(0)):
    """member tensions that let the frame move down rigidly with acceleration `accel`"""
    n = len(pos); RT = T(cc.rigidity_matrix(ends, pos, 2))
    rhs = []
    for i in range(n): rhs += [reaction[i][0], reaction[i][1] - mass[i] * g + mass[i] * accel]
    return solve(RT, rhs)
def trajectory(ends, mass, g, pos, plan, vel=None):
    """plan: (dt, members on, supports on, tension or ('rigid', accel), reaction)"""
    mass, pos, g = Q(mass), Q(pos), F(g); n = len(pos); e = len(ends)
    vel = Q(vel) if vel else [[F(0), F(0)] for _ in range(n)]
    c = dict(ends=[list(x) for x in ends], mass=mass, gravity=g, pos=pos, vel=vel, steps=[])
    for dt, on, sup, ten, rea in plan:
        rea = Q(rea); w = held(ends, mass, g, pos, rea, F(ten[1])) if isinstance(ten, tuple) else Q(ten)
        pos, vel = cc.advance(ends, mass, g, F(dt), w, rea, pos, vel)
        c["steps"].append(dict(dt=F(dt), members=on, supports=sup, tension=w, reaction=rea, pos=pos, vel=vel))
    return dict(n=n, e=e), c
Y, N = True, False
truss = [[-2, 0], [0, 0], [2, 0], [-1, 1], [1, 1]]
te = [(0, 1), (1, 2), (3, 4), (0, 3), (3, 1), (1, 4), (4, 2)]
none = [[0, 0]] * 5
plan = [("1/10", [Y] * 7, [Y, Y, Y, N, N], ("rigid", 0), [[0, 10], [0, 30], [0, 10], [0, 0], [0, 0]]),
        ("1/10", [Y] * 7, [Y, N, Y, N, N], ("rigid", 0), [[0, 25], [0, 0], [0, 25], [0, 0], [0, 0]]),
        ("1/10", [Y] * 7, [Y, N, Y, N, N], ("rigid", 6), [[0, 10], [0, 0], [0, 10], [0, 0], [0, 0]]),
        ("1/10", [N, N] + [Y] * 5, [N] * 5, [0] * 7, none), ("1/10", [N] * 7, [N] * 5, [0] * 7, none)]
size_tr, drop = trajectory(te, [1] * 5, 10, truss, plan)
add("trussInwardFirst", 4, "trajectory", size_tr, drop, "Two-bay truss: the middle support goes first, the outer pair yields together and is then cut. It falls straight down.")
def lopsided(second):
    mass = [1, 2, 3]; pos = [[0, 0], [4, 0], [1, 2]]; e3 = [(0, 1), (1, 2), (0, 2)]
    # centre of mass at 11/6, weight 60
    a = F(60) * (4 - F(11, 6)) / 4; b = 60 - a
    p = [("1/5", [Y] * 3, [Y, Y, N], ("rigid", 0), [[0, a], [0, b], [0, 0]])]
    return trajectory(e3, mass, 10, pos, p + second)
size_lo, lop = lopsided([("1/5", [Y] * 3, [N] * 3, [0] * 3, [[0, 0]] * 3)] * 2)
add("lopsidedBothAtOnce", 4, "trajectory", size_lo, lop, "A frame without symmetry on two supports, both cut in the same step: no drift.")
size_ar, arch = trajectory([(0, 2), (1, 2)], [1, 1, 2], 10, [[-1, 0], [1, 0], [0, 1]],
    [("1/2", [Y, Y], [Y, Y, N], ("rigid", 0), [[10, 20], [-10, 20], [0, 0]]), ("1/2", [Y, Y], [N] * 3, [0, 0], [[0, 0]] * 3)])
add("archThrust", 4, "trajectory", size_ar, arch, "An arch whose feet push outward on level supports: the two thrusts cancel.")
swapV, swapE = [2, 1, 0, 4, 3], [1, 0, 2, 6, 5, 4, 3]
size_mi, mir = dict(n=5, e=7), dict(ends=[list(x) for x in te], mass=Q([1] * 5), pos=Q(truss), vel=Q([[0, 0]] * 5), swapMass=swapV, swapMember=swapE,
    schedule=[[[Y] * 7, [Y, Y, Y, N, N]], [[Y] * 7, [Y, N, Y, N, N]], [[N, N] + [Y] * 5, [Y, N, Y, N, N]], [[N, N, Y, Y, N, N, Y], [N] * 5]])
add("trussMirrorCuts", 4, "mirror", size_mi, mir, "Two-bay truss with every cut made in mirror pairs.")
tower = [[-1, 0], [1, 0], [-1, 1], [1, 1], [-1, 2], [1, 2]]
twe = [(0, 2), (1, 3), (2, 4), (3, 5), (2, 3), (4, 5), (0, 3), (1, 2), (2, 5), (3, 4)]
size_tw, tow = dict(n=6, e=10), dict(ends=[list(x) for x in twe], mass=Q([5, 5, 4, 4, 2, 2]), pos=Q(tower), vel=Q([[0, 0]] * 6), swapMass=[1, 0, 3, 2, 5, 4], swapMember=[1, 0, 3, 2, 4, 5, 7, 6, 9, 8],
    schedule=[[[Y] * 10, [Y, Y, N, N, N, N]], [[Y] * 6 + [N, N, Y, Y], [Y, Y, N, N, N, N]], [[N, N] + [Y] * 4 + [N] * 2 + [Y] * 2, [N] * 6]])
add("towerMirrorCuts", 4, "mirror", size_tw, tow, "Two-storey braced frame: lower braces, then lower columns, in mirror pairs.")
def onesided(name, note, expect=(), **kw):
    x = dict(mass=F(10), gravity=F(10), sink=F(0), arm=F(1), offset=Q([1, 3]), reaction=Q([60, 40]), moment=F(180)); x.update({k: Q(v) for k, v in kw.items()})
    add(name, 4, "oneSided", dict(n=2), x, note, expect)
onesided("oneSideHeld", "Both remaining supports stand right of the centre and carry the full weight: moment 180, at least M g d = 100.")
onesided("oneSideSinking", "The frame sinks with acceleration 4: moment 80, at least M (g - a) d = 60.", sink=4, reaction=[50, 10], moment=80)
def release(name, note, expect=(), **kw):
    x = dict(mass=F(12), inertia=F(4), gravity=F(10), arm=F(1), spinUp=F(15, 2), reaction=F(30), held=None)
    for k, v in kw.items(): x[k] = Q(v)
    add(name, 4, "release", {}, x, note, expect)
release("beamRelease", "Uniform beam released at one end: the other support drops at once to a quarter of the weight, 30 of 120.")
release("beamReleaseHeld", "The support also holds sideways, 1 below the centre: it pushes back with -360/7.", spinUp="30/7", reaction="480/7", held=[1, "-360/7"])
def counter(name, note, expect=(), **kw):
    x = dict(offset=[-1, 1, 3], force=[10, 10, 10], cut=[0, 0, 10], price="1/3", limitPrice=[0, 0, 0], total=10); x.update(kw)
    add(name, 4, "counterCut", dict(n=len(x["offset"])), {k: Q(v) for k, v in x.items()}, note, expect)
counter("mirrorColumnLeast", "The column at -3 is gone. The least counter-cut is the whole column at 3.")
counter("counterCutShared", "The outermost column is too weak, so the least counter-cut takes two columns.", offset=[-1, 1, 2, 3], force=[10, 10, 10, 5], cut=[0, 0, 10, 5], price="1/2", limitPrice=[0, 0, 0, "1/2"], total=15)
def delay(name, note, expect=(), **kw):
    x = dict(inertia=F(400), dt=F(1, 10), moment=F(300), counter=F(300), wait=2, hold=2, tilt=F(3, 100)); x.update(kw)
    if x["tilt"] is None:
        p, q = x["wait"], x["hold"]
        x["tilt"] = x["dt"] ** 2 * (p * (p + 1 + 2 * q) * x["moment"] - q * (q + 1) * x["counter"]) / (2 * x["inertia"])
    add(name, 4, "delay", {}, x, note, expect)
delay("lateCounterCut", "The counter-cut comes two steps late: two steps stop the rotation and a tilt of 3/100 stays.")
delay("lateWeakCounterCut", "A weaker counter-moment needs five steps.", moment=F(300), counter=F(140), hold=5, tilt=None)
def latest(name, note, expect=(), **kw):
    x = dict(inertia=F(400), dt=F(1, 100), moment=F(300), fall=100, limit=F(1, 100), delay=1); x.update(kw)
    add(name, 4, "latest", {}, x, note, expect)
latest("latestMirrorCut", "Time step 1/100, 100 steps of fall: the mirror cut may come at most 1 step late if the tilt must stay within 1/100.")
latest("latestMirrorCutLoose", "With a tilt limit of 1/10 it may come 12 steps late.", limit=F(1, 10), delay=12)

E1 = [Y] * 7
def tr(name, note, expect, *edits, base=drop, size=size_tr): add(name, 4, "trajectory", size, tamper(base, *edits), note, expect)
size_lo2, x = lopsided([("1/5", [Y] * 3, [N, Y, N], [0] * 3, [[0, 0], [0, 20], [0, 0]])] * 2)
add("lopsidedOneFirst", 4, "trajectory", size_lo2, x, "The same frame with one support cut first: the other one overturns it.", ["baseMomentOpen"])
tr("trussHeavyless", "A joint without mass.", ["massNotPositive", "baseMomentOpen", "stateMismatch"], (("mass", 0), F(0)))
tr("trussBackward", "A time step of negative length.", ["stepNotPositive", "stateMismatch"], (("steps", 4, "dt"), F(-1, 10)))
tr("trussGhostMember", "A removed member still pulls.", ["removedMemberLoaded", "stateMismatch"], (("steps", 3, "tension", 0), F(1)))
tr("trussGhostSupport", "Removed supports still push.", ["removedSupportLoaded", "stateMismatch"], (("steps", 3, "reaction", 0, 1), F(1)), (("steps", 3, "reaction", 2, 1), F(1)))
tr("trussRestored", "A removed member comes back.", ["restored"], (("steps", 4, "members", 0), True))
tr("trussMoved", "The recorded end position is shifted sideways.", ["stateMismatch"], (("steps", 4, "pos", 0, 0), F(-3)))
sz, x = trajectory(te, [1] * 5, 10, truss, [("1/10", E1, [Y, Y, Y, N, N], [0] * 7, [[0, -5], [0, 60], [0, -5], [0, 0], [0, 0]])])
add("trussAnchored", 4, "trajectory", sz, x, "Two supports pull the frame down.", ["supportPulls"])
sz, x = trajectory(te, [1] * 5, 10, truss, [("1/10", E1, [N] * 5, [0] * 7, none)], vel=[[1, 0]] * 5)
add("trussDrifting", 4, "trajectory", sz, x, "The frame already moves sideways at the start.", ["startMoving"])
sz, x = trajectory([(0, 2), (1, 2)], [1, 1, 2], 10, [[-1, 0], [1, 0], [0, 1]], [("1/2", [Y, Y], [Y, Y, N], [-10, -10], [[10, 20], [-4, 20], [0, 0]])])
add("archPushedSideways", 4, "trajectory", sz, x, "The two thrusts do not cancel.", ["horizontalImpulse"])
sz, x = trajectory([(0, 2), (1, 2)], [1, 1, 2], 10, [[-1, 0], [1, 1], [0, 2]], [("1/2", [Y, Y], [Y, Y, N], [0, 0], [[10, 20], [-10, 20], [0, 0]])])
add("archOnSlope", 4, "trajectory", sz, x, "The thrusts cancel but act at different heights, which turns the frame.", ["baseNotLevel"])
def mi(name, note, expect, *edits): add(name, 4, "mirror", size_mi, tamper(mir, *edits), note, expect)
mi("trussOneSideCut", "One outer support is cut without its partner.", ["cutsNotMirrored"], (("schedule", 1, 1, 0), False))
mi("trussOneMemberCut", "One diagonal is cut without its partner.", ["cutsNotMirrored"], (("schedule", 3, 0, 6), False))
mi("trussWrongPartner", "The partner table is not its own inverse.", ["notInvolution", "frameNotMirrored", "stateNotMirrored", "cutsNotMirrored"], (("swapMass", 0), 1))
mi("trussHeavySide", "One side is heavier.", ["frameNotMirrored"], (("mass", 0), F(2)))
mi("trussLeaning", "One joint starts off its mirror position.", ["stateNotMirrored"], (("pos", 3, 0), F(-1, 2)))
mi("trussMassless", "A joint without mass.", ["massNotPositive"], (("mass", 1), F(0)))
onesided("oneSideNoArm", "The arm is zero.", ["parameterNotPositive"], arm=0)
onesided("oneSideInside", "A support stands closer than the claimed arm.", ["supportInside"], arm=2)
onesided("oneSidePulling", "A support that pulls hides the moment.", ["supportPulls"], reaction=[150, -50], moment=0)
onesided("oneSideWrongBalance", "Weight and reactions do not match the acceleration.", ["balanceMismatch"], sink=1)
onesided("oneSideNoMoment", "The moment is claimed to be zero.", ["momentMismatch"], moment=0)
release("beamKeepsLoad", "The support is claimed to keep carrying the full weight after release.", ["releaseMismatch"], reaction=120, spinUp=30)
release("beamHeldAbove", "The height below the centre is not positive.", ["parameterNotPositive"], spinUp="15/2", reaction=30, held=[0, 0])
counter("counterCutOverLimit", "More is cut from a column than it carries.", ["limitExceeded"], offset=[-1, 1, 3], force=[10, 25, 5], cut=[0, 0, 10], price="1/3", total=10)
counter("counterCutLeavesMoment", "A moment is left over.", ["momentOpen"], cut=[0, 0, 9], total=9)
counter("counterCutWrongTotal", "The total is claimed smaller than the cut.", ["totalMismatch"], total=9)
counter("counterCutBadPrice", "The prices break their own limits.", ["priceInfeasible"], price="1/2")
counter("counterCutWasteful", "The inner column is cut as well, which is not least.", ["notLeast"], force=[10, 30, 10], cut=[0, 30, "20/3"], total="110/3", price="1/3")
delay("delayNoCounter", "There is no counter-moment.", ["parameterNotPositive", "notStopped"], counter=F(0), hold=2, tilt=None)
delay("delayTooShort", "One counter-step is claimed to be enough.", ["notStopped"], hold=1, tilt=None)
delay("delayTooLong", "Three counter-steps are claimed to be the fewest.", ["notShortest"], hold=3, tilt=None)
delay("delayNoTilt", "The late counter-cut is claimed to leave no tilt.", ["tiltMismatch"], tilt=F(0))
latest("latestTooLate", "Two steps are claimed to be within the limit.", ["tiltExceeded"], delay=2)
latest("latestTooEarly", "Zero steps are claimed to be the longest delay.", ["notLatest"], delay=0)

# ===== refused =====
one = lambda **kw: json.dumps({"kind": "delay", "size": {}, "data": {**out(next(c for c in SUITE if c["name"] == "lateCounterCut"))["data"], **kw}})
base = json.loads(one())
def without(k): x = copy.deepcopy(base); del x["data"][k]; return json.dumps(x)
BAD = [
    ("empty", "", "notJson"), ("cutOff", one()[:40], "notJson"), ("notAnObject", "[1, 2]", "wrongType"),
    ("noKind", json.dumps({"size": {}, "data": {}}), "missingField"),
    ("unknownKind", json.dumps({"kind": "bridge", "size": {}, "data": {}}), "unknownKind"),
    ("missingField", without("tilt"), "missingField"), ("extraField", one(comment="x"), "unknownField"),
    ("duplicateKey", one()[:-2] + ', "tilt": "0"}}', "duplicateKey"),
    ("floatFraction", one(tilt=0.03), "floatNumber"), ("notANumber", one().replace('"3/100"', "NaN"), "floatNumber"),
    ("fractionAsInteger", one(tilt=0), "wrongType"), ("fractionNotReduced", one(tilt="6/200"), "badFraction"),
    ("zeroDenominator", one(tilt="1/0"), "badFraction"), ("decimalFraction", one(tilt="0.03"), "badFraction"),
    ("negativeCount", one(wait=-1), "outOfRange"), ("countIsTrue", one(wait=True), "wrongType"),
    ("fractionTooLong", one(tilt="1" * 401), "tooLarge"),
    ("jointOutOfRange", None, "outOfRange"), ("vectorTooShort", None, "wrongLength"), ("unknownMember", None, "unknownMember"),
    ("unknownCase", json.dumps({"kind": "cusp", "size": {}, "data": {"a": "1", "b": "0", "evidence": {"case": "saddle"}}}), "unknownCase"),
    ("sizeTooLarge", json.dumps({"kind": "oneSided", "size": {"n": 65}, "data": {}}), "outOfRange"),
]
get = lambda name: {k: v for k, v in copy.deepcopy(next(c for c in SUITE if c["name"] == name)).items() if k in ("kind", "size", "data")}
x = get("triangle"); x["data"]["ends"][0][1] = 3; j1 = json.dumps(x)
x = get("oneSideHeld"); x["data"]["offset"].pop(); j2 = json.dumps(x)
x = get("lineGlobal"); x["data"]["kind"][0] = "rope"; j3 = json.dumps(x)
fill = dict(jointOutOfRange=j1, vectorTooShort=j2, unknownMember=j3)
BAD = [dict(name=n, text=fill.get(n, t), expect=r) for n, t, r in BAD]

# ===== check my own expectations =====
bad = 0; seen = set()
names = [c["name"] for c in SUITE]; assert len(set(names)) == len(names)
for c in SUITE:
    v = cc.check(json.loads(json.dumps(c)))
    if v.get("faults") != c["expect"]: bad += 1; print("MISMATCH", c["name"], v, "expected", c["expect"])
    seen |= set(c["expect"])
for b in BAD:
    v = cc.check_text(b["text"])
    if v.get("reason") != b["expect"]: bad += 1; print("MISMATCH", b["name"], v, b["expect"])
import re
tags = re.search(r"inductive Tag where(.*?)deriving", (ROOT / "lean/RigidityCollapse/Checker.lean").read_text(), re.S).group(1).replace("|", " ").split()
print("tags", len(tags), "missing", [t for t in tags if t not in seen], "unknown", seen - set(tags))
print("genuine", sum(not c["expect"] for c in SUITE), "tampered", sum(bool(c["expect"]) for c in SUITE), "refused", len(BAD), "bad", bad)

def compact(x, ind=0):
    """one line per small value"""
    line = json.dumps(x)
    if len(line) + ind <= 116 or not isinstance(x, (list, dict)) or not x: return line
    pad = " " * (ind + 1)
    if isinstance(x, dict): return "{\n" + ",\n".join(pad + json.dumps(k) + ": " + compact(v, ind + 1) for k, v in x.items()) + "\n" + " " * ind + "}"
    return "[\n" + ",\n".join(pad + compact(v, ind + 1) for v in x) + "\n" + " " * ind + "]"
if not bad:
    doc = dict(format=cc.FORMAT, certificates=SUITE, malformed=BAD)
    (ROOT / "certificates.json").write_text(compact(doc) + "\n")
    print("bytes", (ROOT / "certificates.json").stat().st_size)
sys.exit(bool(bad))
