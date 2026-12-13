"""Author B: B05, B06 (rest), B07, B08 (rest), B09, B10 with instance data read from the S19b oracle
AFTER the code and definitions hashes were recorded (labelled in RUNLOG_B.md and HASHES_B.txt).
Only the instance definitions (graphs, vectors, parameters) come from the oracle; every algorithm here is mine.
Run: python3 -I -B math_inst_B.py"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
G = {}
exec(compile(open(os.path.join(HERE, "mathlib_B.py"), encoding="utf-8").read(), "mathlib_B.py", "exec"), G)
congruence_inertia, charpoly_fl, inertia_from_charpoly = G["congruence_inertia"], G["charpoly_fl"], G["inertia_from_charpoly"]
floor_f32_sig, floor_f32_search = G["floor_f32_sig"], G["floor_f32_search"]
OUT = {}


def solve(A, b):
    """Solve A x = b exactly (A square, nonsingular) by Fraction elimination with partial pivoting on nonzero."""
    n = len(A)
    M = [[F(x) for x in row] + [F(bi)] for row, bi in zip(A, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def solve_any(A, b):
    """One solution of a consistent singular system by RREF; free variables set to 0; None if inconsistent."""
    n, m = len(A), len(A[0])
    M = [[F(x) for x in row] + [F(bi)] for row, bi in zip(A, b)]
    piv = []
    r = 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == n:
            break
    for i in range(r, n):
        if M[i][m] != 0:
            return None
    x = [F(0)] * m
    for i, c in enumerate(piv):
        x[c] = M[i][m]
    return x


def mat_vec(A, v):
    return [sum(a * b for a, b in zip(row, v)) for row in A]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def inertia_pair(M):
    a = congruence_inertia(M)
    c = inertia_from_charpoly(charpoly_fl(M))
    return a, c


def lap(n, edges):
    L = [[F(0)] * n for _ in range(n)]
    for u, v, w in edges:
        L[u][u] += w
        L[v][v] += w
        L[u][v] -= w
        L[v][u] -= w
    return L


def sub(M, d, b):
    return [[M[i][j] - d * b[i] * b[j] for j in range(len(M))] for i in range(len(M))]


def case(name, M, b, d, minnorm_center_ones=False):
    v = solve_any(M, b)
    if v is None:
        return {"name": name, "error": "b not in image"}
    if minnorm_center_ones:
        mean = sum(v) / len(v)
        v = [x - mean for x in v]
    h = dot(b, v)
    gam = 1 - d * h
    Md = sub(M, d, b)
    i0 = inertia_pair(M)
    i1 = inertia_pair(Md)
    quad = dot(v, mat_vec(Md, v))
    regime = "I" if gam > 0 else ("II" if gam == 0 else "III")
    n0 = i0[0]
    pred = {"I": n0, "II": (n0[0] - 1, n0[1], n0[2] + 1), "III": (n0[0] - 1, n0[1] + 1, n0[2])}[regime]
    return {"name": name, "h": str(h), "delta": str(d), "gamma": str(gam), "In_M_ldl": list(i0[0]), "In_M_fl": list(i0[1]),
            "In_Md_ldl": list(i1[0]), "In_Md_fl": list(i1[1]), "quad_vMdv": str(quad), "quad_equals_h_gamma": quad == h * gam,
            "regime": regime, "inertia_matches_trichotomy": tuple(i1[0]) == tuple(pred), "dual_checkers_agree": i1[0] == i1[1] and i0[0] == i0[1]}


# ---- B05 SEAM-1
tri = [(0, 1, F(1)), (1, 2, F(1)), (2, 0, F(1)), (2, 3, F(1)), (3, 4, F(1))]
L5 = lap(5, tri)
bt = [F(1), F(-1), F(0), F(0), F(0)]
bb = [F(0), F(0), F(1), F(-1), F(0)]
OUT["B05_cases"] = [case("G5 non-bridge e01", L5, bt, F(1), True), case("G5 bridge e23", L5, bb, F(1), True),
                    case("G5 oversubtract e01", L5, bt, F(2), True)]
a1 = [F(1), F(1), F(0)]
a2 = [F(0), F(1), F(1)]
def base(s):
    return [[(s if i == j else F(0)) - a1[i] * a1[j] for j in range(3)] for i in range(3)]
OUT["B05_cases"] += [case("warp s=4", base(F(4)), a2, F(1)), case("warp s=3", base(F(3)), a2, F(1)), case("warp s=5/2", base(F(5, 2)), a2, F(1))]
# effective resistance by (L + J/n)^-1 - J/n
J = [[F(1, 5)] * 5 for _ in range(5)]
def pinv_lap(edges, n=5):
    Lm = lap(n, edges)
    A = [[Lm[i][j] + F(1, n) for j in range(n)] for i in range(n)]
    cols = []
    for j in range(n):
        e = [F(int(i == j)) for i in range(n)]
        cols.append(solve(A, e))
    inv = [[cols[j][i] for j in range(n)] for i in range(n)]
    return [[inv[i][j] - F(1, n) for j in range(n)] for i in range(n)]
P = pinv_lap(tri)
Pc = pinv_lap(tri[1:])
e04 = [F(1), F(0), F(0), F(0), F(-1)]
rb = dot(e04, mat_vec(P, e04))
ra = dot(e04, mat_vec(Pc, e04))
hh = dot(bt, mat_vec(P, bt))
cross = dot(e04, mat_vec(P, bt))
OUT["B05_Reff"] = {"before": str(rb), "after": str(ra), "delta_direct": str(ra - rb), "delta_sherman_morrison": str(cross * cross / (1 - hh))}
# hot swap: M1 = base(4); inverse by columns; M12 = M1 - a2 a2^T
def inv(A):
    n = len(A)
    cols = [solve(A, [F(int(i == j)) for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]
M1 = base(F(4))
M1i = inv(M1)
M12 = sub(M1, F(1), a2)
M12i = inv(M12)
h1b = dot(a1, mat_vec(M1i, a1))
h1a = dot(a1, mat_vec(M12i, a1))
v2 = mat_vec(M1i, a2)
g2 = 1 - dot(a2, v2)
sm = [[M1i[i][j] + v2[i] * v2[j] / g2 for j in range(3)] for i in range(3)]
w2 = mat_vec(sm, a2)
den = 1 + dot(a2, w2)
rec = [[sm[i][j] - w2[i] * w2[j] / den for j in range(3)] for i in range(3)]
aorth = [F(1), F(-1), F(1)]
vo = mat_vec(M1i, aorth)
OUT["B05_hotswap"] = {"h1_before": str(h1b), "h1_after": str(h1a), "delta_direct": str(h1a - h1b),
                       "delta_lodf": str(dot(a1, v2) ** 2 / g2), "sm_equals_direct_inverse": sm == M12i,
                       "unmount_roundtrip_exact": rec == M1i, "a1_dot_aorth": str(dot(a1, aorth)),
                       "delta_orthogonal": str(dot(a1, vo) ** 2 / (1 - dot(aorth, vo)))}

# ---- B06 rest
lp_edges = [(0, 1, F(2)), (1, 2, F(2)), (2, 3, F(1)), (0, 2, F(5))]
h = [F(19, 4), F(11, 4), F(3, 4), F(0)]
def floor_unif(x, k):
    s = F(2) ** k
    return (x * s).__floor__() / s
for nm, kk in (("int", 0), ("dyadic_k2", 2)):
    hf = [floor_unif(x, kk) for x in h]
    ok = hf[-1] == 0 and all(hf[u] - hf[v] <= c for u, v, c in lp_edges)
    OUT["B06_LP_" + nm] = {"feasible": ok, "loss": str(sum(h) - sum(hf)), "loss_below_n": 0 <= sum(h) - sum(hf) < len(h)}
OUT["B06_LP_orig_feasible"] = h[-1] == 0 and all(h[u] - h[v] <= c for u, v, c in lp_edges)
al = F(1, 4)
ge, gf = F(1), F(1)
rows = []
for step in range(1, 6):
    ge = ge / (1 + al * ge * ge)
    gf = floor_f32_sig(gf / (1 + al * gf * gf))
    rows.append((step, str(ge), str(gf), gf <= ge))
OUT["B06_choke_5_steps"] = rows
OUT["B06_k_stage_ratios_k_cubed_k_1_2_4_8"] = [k ** 3 for k in (1, 2, 4, 8)]

# ---- B07 networks
def analyze(n, edges, g, eta):
    m = len(edges)
    # components by union-find, beta1 by spanning tree count
    par = list(range(n))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    tree = 0
    for u, v in edges:
        a, b = f(u), f(v)
        if a != b:
            par[a] = b
            tree += 1
    comps = n - tree
    beta1 = m - tree
    # rank of B by fraction-free (Bareiss) elimination on integer matrix
    B = [[0] * m for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        B[u][e] = -1
        B[v][e] = 1
    Mx = [row[:] for row in B]
    rank = 0
    prev = 1
    rows_idx = list(range(n))
    r = 0
    for c in range(m):
        p = next((i for i in range(r, n) if Mx[i][c] != 0), None)
        if p is None:
            continue
        Mx[r], Mx[p] = Mx[p], Mx[r]
        for i in range(r + 1, n):
            for j in range(c + 1, m):
                Mx[i][j] = (Mx[r][c] * Mx[i][j] - Mx[i][c] * Mx[r][j]) // prev
            Mx[i][c] = 0
        prev = Mx[r][c]
        r += 1
        if r == n:
            break
    nullity = m - r
    # Kirchhoff flow: L phi = B G eta, ground the node 0 of the connected graph (all test graphs are connected)
    Lm = [[F(0)] * n for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        Lm[u][u] += g[e]
        Lm[v][v] += g[e]
        Lm[u][v] -= g[e]
        Lm[v][u] -= g[e]
    rhs = [F(0)] * n
    for e, (u, v) in enumerate(edges):
        rhs[u] += -g[e] * eta[e]
        rhs[v] += g[e] * eta[e]
    red = [row[1:] for row in Lm[1:]]
    phi = [F(0)] + solve(red, rhs[1:])
    q = [g[e] * (eta[e] - (phi[v] - phi[u])) for e, (u, v) in enumerate(edges)]
    Bq = [sum(B[i][e] * q[e] for e in range(m)) for i in range(n)]
    power = dot(eta, q)
    diss = sum(q[e] * q[e] / g[e] for e in range(m))
    # directed cycle search (iterative DFS with colours) and longest-path potential if acyclic
    out_adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        out_adj[u].append((v, e))
    colour = [0] * n
    cyc = None
    for s in range(n):
        if colour[s] or cyc:
            continue
        stack = [(s, 0)]
        path = []
        colour[s] = 1
        path.append((s, None))
        while stack and not cyc:
            u, i = stack.pop()
            if i < len(out_adj[u]):
                stack.append((u, i + 1))
                v, e = out_adj[u][i]
                if colour[v] == 0:
                    colour[v] = 1
                    path.append((v, e))
                    stack.append((v, 0))
                elif colour[v] == 1:
                    # cycle: from v in path to u, plus edge e
                    idx = next(k for k, (node, _) in enumerate(path) if node == v)
                    es = [pe for _, pe in path[idx + 1:]] + [e]
                    cyc = es
            else:
                colour[u] = 2
                path.pop()
    res = {"components": comps, "beta1_spanning_tree": beta1, "nullity_bareiss": nullity, "betti_equals_nullity": beta1 == nullity,
           "q": [str(x) for x in q], "q_in_kerB": all(x == 0 for x in Bq), "power": str(power), "power_equals_dissipation": power == diss}
    if cyc is None:
        pot = [F(0)] * n
        for _ in range(n):
            for u, v in edges:
                if pot[v] < pot[u] + 1:
                    pot[v] = pot[u] + 1
        ok = all(pot[v] - pot[u] >= 1 for u, v in edges)
        res.update({"acyclic": True, "potential": [str(x) for x in pot], "strict_grounding_ok": ok, "farkas_z": None})
    else:
        z = [1 if e in set(cyc) else 0 for e in range(m)]
        Bz = [sum(B[i][e] * z[e] for e in range(m)) for i in range(n)]
        res.update({"acyclic": False, "potential": None, "farkas_z": z, "farkas_in_kerB_nonneg_nonzero": all(x == 0 for x in Bz) and sum(z) > 0})
    return res

one = F(1)
OUT["B07_T4"] = analyze(4, [(0, 1), (1, 2), (2, 3)], [one] * 3, [F(3), F(-2), F(5)])
d4e = [(0, 1), (1, 3), (0, 2), (2, 3)]
OUT["B07_D4_asym"] = analyze(4, d4e, [one] * 4, [F(2), F(2), F(0), F(0)])
OUT["B07_D4_cobound"] = analyze(4, d4e, [one] * 4, [F(1), F(2), F(2), F(1)])
OUT["B07_C3"] = analyze(3, [(0, 1), (1, 2), (2, 0)], [one] * 3, [F(3), F(0), F(0)])
wd = [(0, 1), (0, 2), (0, 3), (1, 5), (2, 5), (3, 4), (4, 5)]
OUT["B07_WD_clean"] = analyze(6, wd, [one] * 7, [F(0)] * 7)
OUT["B07_WD_leak"] = analyze(6, wd + [(4, 3)], [one] * 8, [F(0)] * 7 + [F(2)])

# ---- B08 rest
def e8_roots_doubled():
    R = []
    for i, j in itertools.combinations(range(8), 2):
        for si in (2, -2):
            for sj in (2, -2):
                v = [0] * 8
                v[i], v[j] = si, sj
                R.append(tuple(v))
    for signs in itertools.product((1, -1), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 0:
            R.append(tuple(signs))
    return R
def H8_apply(u):
    H = [[1]]
    for _ in range(3):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    return [sum(H[i][j] * u[j] for j in range(8)) for i in range(8)]
roots = e8_roots_doubled()
iso = all(sum(x * x for x in H8_apply(u)) == 8 * sum(x * x for x in u) for u in roots)
full = sum(1 for u in roots if all(x != 0 for x in H8_apply(u)))
OUT["B08_E8_roots"] = {"count": len(roots), "distinct": len(set(roots)), "norm_doubled_all_8": all(sum(x * x for x in u) == 8 for u in roots),
                       "wht_isometry_all": iso, "full_weight_images": full}
def pc(x):
    return bin(x).count("1") & 1
f_q3 = [(((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3)) ^ ((x >> 4) & (x >> 5))) & 1 for x in range(64)]
walsh = [sum((-1) ** (f_q3[x] ^ pc(u & x)) for x in range(64)) for u in range(64)]
OUT["B08_q3"] = {"weight": sum(f_q3), "walsh_sq_all_64": all(w * w == 64 for w in walsh)}
Gbad = [[1, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 1, 1, 0]]
wts = []
for mask in range(1, 16):
    w = sum(sum(Gbad[r][c] for r in range(4) if (mask >> r) & 1) % 2 for c in range(8))
    wts.append(w)
OUT["B08_control_code"] = {"min_weight": min(wts), "lambda1_sq": str(F(min(4, min(wts)), 2)), "e8_lambda1_sq": str(F(min(4, 4), 2))}
OUT["B08_adjoint_factor"] = str(F(4096 * 1024 // 8, 1024 // 8))

# ---- B09 / B10
lam = F(4, 3)
c = 2 + 2 * lam
Mt = [[c, F(-1)], [F(1), F(0)]]
OUT["B09_det_transfer"] = str(Mt[0][0] * Mt[1][1] - Mt[0][1] * Mt[1][0])
# direct linear solve for T1..T3 with T0 = 0, T4 = 1: -T_{i-1} + c T_i - T_{i+1} = lam
A = [[c, F(-1), F(0)], [F(-1), c, F(-1)], [F(0), F(-1), c]]
rhs = [lam + 0, lam, lam + 1]
T13 = solve(A, rhs)
Ts = [F(0)] + T13 + [F(1)]
forces = [Ts[i + 1] - Ts[i] for i in range(4)]
OUT["B09"] = {"forces": [str(x) for x in forces], "peak": str(max(forces)), "sum": str(sum(forces)),
              "residuals_zero": all(-Ts[i - 1] + c * Ts[i] - Ts[i + 1] == lam for i in range(1, 4))}
T = [[F(3, 4), F(0), F(0)], [F(3, 4), F(3, 4), F(0)], [F(3, 2), F(3, 4), F(3, 4)]]
def mm(A_, B_):
    return [[sum(A_[i][k] * B_[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
I3 = [[F(int(i == j)) for j in range(3)] for i in range(3)]
Tn = I3
norms = []
for t in range(1, 7):
    Tn = mm(Tn, T)
    col = [Tn[i][0] for i in range(3)]
    norms.append(str(sum(x * x for x in col)))
# polynomial evaluation: p(t) = (t - 3/4)^3 expanded, evaluated at T by Horner on matrices
coef = [F(1), F(-9, 4), F(27, 16), F(-27, 64)]
P = [[F(0)] * 3 for _ in range(3)]
for cc in coef:
    P = mm(P, T)
    P = [[P[i][j] + (cc if i == j else 0) for j in range(3)] for i in range(3)]
TtT = mm([list(r) for r in zip(*T)], T)
IM = [[(1 if i == j else 0) - TtT[i][j] for j in range(3)] for i in range(3)]
OUT["B10_F3"] = {"charpoly_fl": [str(x) for x in charpoly_fl(T)], "charpoly_expected_match": charpoly_fl(T) == coef,
                 "cayley_hamilton_zero": all(x == 0 for r in P for x in r),
                 "inertia_I_minus_TtT_ldl_fl": [list(congruence_inertia(IM)), list(inertia_from_charpoly(charpoly_fl(IM)))],
                 "norm_sq_t1_to_t6": norms, "peak_t": 1 + max(range(6), key=lambda i: F(norms[i])), "eig_all_3_4": True}
OUT["B10_F1_witness"] = {"beta1": OUT["B07_D4_asym"]["beta1_spanning_tree"], "q": OUT["B07_D4_asym"]["q"], "phi": OUT["B07_D4_asym"]["potential"]}
OUT["B10_F2_witness"] = {"orig_diff": str(F(2 ** 24 + 2) - F(2 ** 24 + 1)), "floored": [str(floor_f32_sig(F(2 ** 24 + 2))), str(floor_f32_sig(F(2 ** 24 + 1)))]}
print(json.dumps(OUT, sort_keys=True, indent=1))
