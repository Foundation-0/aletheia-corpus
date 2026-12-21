"""Author A: mathematical rows B05..B10, exact Fraction arithmetic, standard library only.
Written from the S19b report text only. No bare assert. Prints JSON."""
import itertools
import json
import sys
from fractions import Fraction as F

OUT = {}


def fs(x):
    if isinstance(x, F):
        return "%d/%d" % (x.numerator, x.denominator) if x.denominator != 1 else "%d" % x.numerator
    if isinstance(x, (list, tuple)):
        return [fs(i) for i in x]
    return x


# ---------- linear algebra helpers ----------
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def inertia_ldl(M):
    """(n+, n-, n0) by symmetric congruence elimination with exact Fractions."""
    n = len(M)
    A = [[F(x) for x in r] for r in M]
    pos = neg = 0
    active = list(range(n))
    while active:
        piv = None
        for i in active:
            if A[i][i] != 0:
                piv = i
                break
        if piv is None:
            pair = None
            for i in active:
                for j in active:
                    if i < j and A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair:
                    break
            if pair is None:
                break
            i, j = pair
            # congruence: row/col i += row/col j
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            piv = i
        d = A[piv][piv]
        if d > 0:
            pos += 1
        else:
            neg += 1
        for i in active:
            if i == piv:
                continue
            f = A[i][piv] / d
            if f != 0:
                for k in range(n):
                    A[i][k] -= f * A[piv][k]
        for i in active:
            if i == piv:
                continue
            f = A[piv][i] / d
            if f != 0:
                for k in range(n):
                    A[k][i] -= f * A[k][piv]
        active.remove(piv)
    return (pos, neg, n - pos - neg)


def charpoly(M):
    """Faddeev-LeVerrier; returns coefficients c[0..n] with p(t)=sum c[k] t^(n-k), c[0]=1."""
    n = len(M)
    A = [[F(x) for x in r] for r in M]
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    c = [F(1)]
    Mk = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = [[sum(A[i][l] * Mk[l][j] for l in range(n)) + c[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM = matmul(A, Mk)
        ck = -sum(AM[i][i] for i in range(n)) / k
        c.append(ck)
    return c


def sign_changes(co):
    s = [x for x in co if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def inertia_charpoly(M):
    c = charpoly(M)
    n = len(M)
    # zero roots multiplicity: trailing zeros
    z = 0
    while z < n and c[n - z] == 0:
        z += 1
    cc = c[:n + 1 - z]
    p = sign_changes(cc)
    m = len(cc) - 1
    cneg = [x * (-1) ** (m - k) for k, x in enumerate(cc)]
    q = sign_changes(cneg)
    return (p, q, z)


def solve(M, b):
    """any solution of M v = b (Fractions) by Gauss-Jordan, free vars = 0; None if inconsistent."""
    n = len(M)
    m = len(M[0])
    A = [[F(x) for x in M[i]] + [F(b[i])] for i in range(n)]
    r = 0
    pivs = []
    for c in range(m):
        p = None
        for i in range(r, n):
            if A[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        d = A[r][c]
        A[r] = [x / d for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        pivs.append(c)
        r += 1
    for i in range(r, n):
        if A[i][m] != 0:
            return None
    v = [F(0)] * m
    for i, c in enumerate(pivs):
        v[c] = A[i][m]
    return v


def det_gauss(M):
    n = len(M)
    A = [[F(x) for x in r] for r in M]
    d = F(1)
    for c in range(n):
        p = None
        for i in range(c, n):
            if A[i][c] != 0:
                p = i
                break
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            f = A[i][c] / A[c][c]
            A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def det_bareiss(M):
    n = len(M)
    A = [[int(x) for x in r] for r in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def dot(a, b):
    return sum(F(x) * F(y) for x, y in zip(a, b))


# ---------- B05 ----------
def case_numbers(M, b, delta):
    n = len(M)
    Md = [[M[i][j] - delta * b[i] * b[j] for j in range(n)] for i in range(n)]
    v = solve(M, b)
    h = dot(b, v)
    gam = 1 - delta * h
    vMd = sum(v[i] * Md[i][j] * v[j] for i in range(n) for j in range(n))
    return {"h": fs(h), "delta": fs(F(delta)), "gamma": fs(gam),
            "In_M_ldl": inertia_ldl(M), "In_M_cp": inertia_charpoly(M),
            "In_Md_ldl": inertia_ldl(Md), "In_Md_cp": inertia_charpoly(Md), "vMdv": fs(vMd)}


def laplacian(n, edges):
    L = [[F(0)] * n for _ in range(n)]
    for u, v in edges:
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    return L


def is_bridge(n, edges, e):
    rest = [x for x in edges if x != e]
    seen = {e[0]}
    st = [e[0]]
    while st:
        x = st.pop()
        for u, v in rest:
            for a, b in ((u, v), (v, u)):
                if a == x and b not in seen:
                    seen.add(b)
                    st.append(b)
    return e[1] not in seen


def connected(n, edges):
    seen = {0}
    st = [0]
    while st:
        x = st.pop()
        for u, v in edges:
            for a, b in ((u, v), (v, u)):
                if a == x and b not in seen:
                    seen.add(b)
                    st.append(b)
    return len(seen) == n


def b05():
    res = {}
    # warp#15/#17 stacked adapters: M = sI - a1 a1^T, b = a2, delta = 1
    a1 = [1, 1, 0]
    a2 = [0, 1, 1]
    for s, want in ((F(4), ("5/8", "3/8", (3, 0, 0), (3, 0, 0), "15/64")),
                    (F(3), ("1", "0", (3, 0, 0), (2, 0, 1), "0")),
                    (F(5, 2), ("8/5", "-3/5", (3, 0, 0), (2, 1, 0), "-24/25"))):
        M = [[s * int(i == j) - a1[i] * a1[j] for j in range(3)] for i in range(3)]
        r = case_numbers(M, [F(x) for x in a2], F(1))
        r["claimed"] = {"h": want[0], "gamma": want[1], "In_M": want[2], "In_Md": want[3], "vMdv": want[4]}
        r["match"] = (r["h"] == want[0] and r["gamma"] == want[1] and r["In_M_ldl"] == want[2]
                      and r["In_Md_ldl"] == want[3] and r["vMdv"] == want[4]
                      and r["In_M_cp"] == r["In_M_ldl"] and r["In_Md_cp"] == r["In_Md_ldl"])
        res["warp_s=" + fs(s)] = r
    # LODF
    def h1(a1v, others, s):
        G = [[sum(v[i] * v[j] for v in [a1v] + others) for j in range(3)] for i in range(3)]
        Mx = [[s * int(i == j) - G[i][j] for j in range(3)] for i in range(3)]
        x = solve(Mx, [F(t) for t in a1v])
        return dot(a1v, x)
    s = F(4)
    h_before = h1(a1, [], s)
    h_coupled = h1(a1, [a2], s)
    h_orth = h1(a1, [[1, -1, 0]], s)
    res["LODF"] = {"h1_before": fs(h_before), "h1_after_coupled": fs(h_coupled), "delta_coupled": fs(h_coupled - h_before),
                   "delta_orthogonal": fs(h1(a1, [[1, -1, 0]], s) - h_before),
                   "claimed": {"h1_before": "1", "h1_after": "5/3", "delta": "2/3", "orth_delta": "0"}}
    # G5 instances: graph not given in the report; enumerate 5-vertex candidates
    allE = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    cands = 0
    allhold = 0
    delta_pair = 0
    tab = None
    for mask in range(1 << 10):
        E = [allE[k] for k in range(10) if mask >> k & 1]
        if (0, 1) not in E or (2, 3) not in E:
            continue
        if not connected(5, E):
            continue
        if not is_bridge(5, E, (2, 3)) or is_bridge(5, E, (0, 1)):
            continue
        L = laplacian(5, E)
        b01 = [F(0)] * 5
        b01[0], b01[1] = F(1), F(-1)
        v = solve(L, b01)
        if dot(b01, v) != F(2, 3):
            continue
        cands += 1
        b23 = [F(0)] * 5
        b23[2], b23[3] = F(1), F(-1)
        r1 = case_numbers(L, b01, F(1))
        r2 = case_numbers(L, b23, F(1))
        r3 = case_numbers(L, b01, F(2))
        ok = (r1["gamma"] == "1/3" and r1["In_Md_ldl"] == (4, 0, 1) and r1["vMdv"] == "2/9" and
              r2["h"] == "1" and r2["gamma"] == "0" and r2["In_Md_ldl"] == (3, 0, 2) and r2["vMdv"] == "0" and
              r3["gamma"] == "-1/3" and r3["In_Md_ldl"] == (3, 1, 1) and r3["vMdv"] == "-2/9" and
              r1["In_M_ldl"] == (4, 0, 1))
        if ok:
            allhold += 1
        # effective resistance change for some pair (s,t) when e01 removed by Sherman-Morrison
        Lm = [[L[i][j] - b01[i] * b01[j] for j in range(5)] for i in range(5)]
        found = False
        for s_, t_ in itertools.combinations(range(5), 2):
            d = [F(0)] * 5
            d[s_], d[t_] = F(1), F(-1)
            x = solve(L, d)
            xm = solve([[Lm[i][j] + F(1, 5) for j in range(5)] for i in range(5)], d) if False else None
            Rb = dot(d, x)
            # R_after via Sherman-Morrison: R + (b^T L^+ d)^2/(1-h)
            bd = dot(b01, x)
            Ra = Rb + bd * bd / (1 - F(2, 3))
            if Rb == F(8, 3) and Ra == F(3):
                found = True
        if found:
            delta_pair += 1
    res["G5_candidates"] = {"graphs_consistent_with_h_and_bridge": cands, "all_table_values_hold": allhold,
                            "with_a_pair_giving_R 8/3 to 3": delta_pair,
                            "note": "G5 edge list is not in the report text; instance underdetermined"}
    return res


# ---------- B06 ----------
def floor_f32_a(x):
    """x positive Fraction. Method 1: find exponent e with 2^e <= x < 2^(e+1) by integer search."""
    p, q = x.numerator, x.denominator
    e = p.bit_length() - q.bit_length()
    while F(2) ** e > x:
        e -= 1
    while F(2) ** (e + 1) <= x:
        e += 1
    ex = max(e, -126) - 23
    ulp = F(2) ** ex
    k = (x / ulp)
    k = k.numerator // k.denominator
    return k * ulp


def floor_f32_b(x):
    """Method 2: scale into a 24-bit significand by repeated exact doubling/halving."""
    if x <= 0:
        return F(0)
    sh = 0
    y = x
    while y >= 2 ** 24:
        y /= 2
        sh += 1
    while y < 2 ** 23 and sh > -149 - 0:
        # stop at subnormal limit: 2^-149 grid
        if (F(2) ** (-sh)) <= F(2) ** -149:
            break
        y *= 2
        sh -= 1
    m = y.numerator // y.denominator
    return F(m) * (F(2) ** sh)


def nearest_f32(x):
    lo = floor_f32_a(x)
    p, q = lo.numerator, lo.denominator
    # ulp at lo
    e = (lo.numerator.bit_length() - lo.denominator.bit_length())
    while F(2) ** e > lo:
        e -= 1
    while F(2) ** (e + 1) <= lo:
        e += 1
    ulp = F(2) ** (max(e, -126) - 23)
    hi = lo + ulp
    dl, dh = x - lo, hi - x
    if dl < dh:
        return lo
    if dh < dl:
        return hi
    mlo = lo / ulp
    return lo if (mlo.numerator // mlo.denominator) % 2 == 0 else hi


def b06():
    res = {}
    gold = [(F(1), F(1)), (F(1, 2), F(1, 2)), (F(3, 4), F(3, 4)), (F(2, 10), F(3355443, 16777216)),
            (F(2004, 10000), F(1681077, 8388608)), (F(2006, 10000), F(6731019, 33554432)),
            (F(5, 10000), F(4294967, 8589934592)), (F(1, 2 ** 149), F(1, 2 ** 149))]
    g = []
    for x, want in gold:
        a, b = floor_f32_a(x), floor_f32_b(x)
        g.append({"x": fs(x), "claimed": fs(want), "method1": fs(a), "method2": fs(b),
                  "ok": a == want and b == want, "deflation": a <= x, "idem": floor_f32_a(a) == a})
    res["golden8"] = g
    over_a = sum(1 for k in range(1, 1001) if nearest_f32(F(k, 1000)) > F(k, 1000))
    # second method of the nearest: through the 24-bit significand scaling of both neighbours
    def nearest_b(x):
        lo = floor_f32_b(x)
        # next neighbour: increase significand by one at lo's grid
        hi = None
        e = lo.numerator.bit_length() - lo.denominator.bit_length()
        while F(2) ** e > lo:
            e -= 1
        while F(2) ** (e + 1) <= lo:
            e += 1
        ulp = F(2) ** (max(e, -126) - 23)
        hi = lo + ulp
        if x - lo < hi - x:
            return lo
        if hi - x < x - lo:
            return hi
        m = lo / ulp
        return lo if (m.numerator // m.denominator) % 2 == 0 else hi
    over_b = sum(1 for k in range(1, 1001) if nearest_b(F(k, 1000)) > F(k, 1000))
    res["overshoot_k_over_1000"] = {"method1": over_a, "method2": over_b, "claimed": "503/1000"}
    sweep_floor_ok = all(floor_f32_a(F(k, 1000)) == floor_f32_b(F(k, 1000)) and floor_f32_a(F(k, 1000)) <= F(k, 1000)
                         for k in range(1, 1001))
    res["floor_sweep_methods_agree_and_deflate"] = sweep_floor_ok
    x = F(2006, 10000)
    B = F(1003, 1000)
    r1 = F(201, 1000)
    res["five_hop"] = {
        "5x_equals_B": 5 * x == B,
        "nearest_thousandth_sum": fs(5 * r1), "claimed_sum": "201/200", "overshoot": fs(5 * r1 - B), "claimed_over": "1/500",
        "thousandth_then_nearest_f32_sum": fs(5 * nearest_f32(r1)), "claimed_double": "33722205/33554432",
        "floor_sum": fs(5 * floor_f32_a(x)), "claimed_floor_sum": "33655095/33554432",
        "floor_slack": fs(B - 5 * floor_f32_a(x)), "claimed_slack": "37/4194304000",
        "second_hop_idempotent": floor_f32_a(floor_f32_a(x)) == floor_f32_a(x)}
    res["K_stage_ratios"] = {"8^K for K=0..3": [8 ** K for K in range(4)], "claimed": [1, 8, 64, 512]}
    res["g5_floor"] = {"floor_f32(g5_exact)": fs(floor_f32_a(F(529177918180, 1014556267661))), "claimed": "273461/524288",
                       "le_exact": floor_f32_a(F(529177918180, 1014556267661)) <= F(529177918180, 1014556267661)}
    hu, hv = F(2 ** 24 + 2), F(2 ** 24 + 1)
    res["F2_witness"] = {"diff": fs(hu - hv), "floor_hu": fs(floor_f32_a(hu)), "floor_hv": fs(floor_f32_a(hv)),
                         "floored_diff": fs(floor_f32_a(hu) - floor_f32_a(hv)), "claimed_floored_diff": "2"}
    return res


# ---------- B07, B10 ----------
def incidence(nv, edges):
    return [[F(-1) if k[0] == i else (F(1) if k[1] == i else F(0)) for k in edges] for i in range(nv)]


def nullspace_basis(M):
    n = len(M)
    m = len(M[0])
    A = [[F(x) for x in r] for r in M]
    r = 0
    pivs = []
    for c in range(m):
        p = None
        for i in range(r, n):
            if A[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        d = A[r][c]
        A[r] = [x / d for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        pivs.append(c)
        r += 1
    free = [c for c in range(m) if c not in pivs]
    basis = []
    for fcol in free:
        v = [F(0)] * m
        v[fcol] = F(1)
        for i, c in enumerate(pivs):
            v[c] = -A[i][fcol]
        basis.append(v)
    return basis


def potential_dag(nv, edges):
    """Kahn longest-path potential with phi(v)=max(phi(u)+1); None if cyclic."""
    indeg = [0] * nv
    for u, v in edges:
        indeg[v] += 1
    phi = [0] * nv
    q = [i for i in range(nv) if indeg[i] == 0]
    seen = 0
    while q:
        x = q.pop(0)
        seen += 1
        for u, v in edges:
            if u == x:
                phi[v] = max(phi[v], phi[u] + 1)
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return phi if seen == nv else None


def b07():
    res = {}
    nets = {
        "T4": (4, [(0, 1), (1, 2), (2, 3)]),
        "D4": (4, [(0, 1), (1, 3), (0, 2), (2, 3)]),
        "C3": (3, [(0, 1), (1, 2), (2, 0)]),
    }
    for name, (nv, E) in nets.items():
        Bm = incidence(nv, E)
        ns = nullspace_basis(Bm)
        phi = potential_dag(nv, E)
        # spanning tree cycle space dimension
        comps = 1
        res[name] = {"beta1_nullspace": len(ns), "beta1_formula": len(E) - nv + comps,
                     "phi_kahn": phi, "groundable": phi is not None,
                     "nullspace_basis": [fs(v) for v in ns]}
    # D4 claimed flow q=[1,1,-1,-1] in ker B, power 4; control coboundary flow 0
    Bd = incidence(4, nets["D4"][1])
    q = [F(1), F(1), F(-1), F(-1)]
    Bq = [sum(Bd[i][j] * q[j] for j in range(4)) for i in range(4)]
    res["D4_q_in_kernel"] = all(x == 0 for x in Bq)
    res["D4_power"] = fs(sum(x * x for x in q))
    # C3: z=[1,1,1] in kernel, nonneg; no phi
    Bc = incidence(3, nets["C3"][1])
    z = [F(1)] * 3
    res["C3_z_in_kernel"] = all(sum(Bc[i][j] * z[j] for j in range(3)) == 0 for i in range(3))
    res["C3_power"] = fs(sum(x * x for x in z))
    res["claimed"] = {"T4": [0, "phi [0,1,2,3]"], "D4": [1, "q [1,1,-1,-1]", "power 4", "phi [0,1,1,2]"], "C3": [1, "z [1,1,1]", "power 3", "no phi"]}
    # warp-drive networks: only the claimed flows are checkable for internal consistency
    q8 = [F(1, 7), F(1, 7), F(-2, 7), F(1, 7), F(1, 7), F(6, 7), F(-2, 7), F(8, 7)]
    res["warp_unflushed_claimed_power"] = fs(sum(x * x for x in q8))
    res["warp_unflushed_claimed_power_expected"] = "16/7"
    res["warp_note"] = "edge lists of the two warp-drive networks are not in the report: only the power sum is checkable"
    return res


# ---------- B08 ----------
def hamming_code():
    # extended Hamming [8,4,4] as Reed-Muller RM(1,3): all-ones and the three coordinate functions
    rows = [[1] * 8, [(i >> 0) & 1 for i in range(8)], [(i >> 1) & 1 for i in range(8)], [(i >> 2) & 1 for i in range(8)]]
    words = set()
    for coef in itertools.product((0, 1), repeat=4):
        w = tuple(sum(c * r[i] for c, r in zip(coef, rows)) % 2 for i in range(8))
        words.add(w)
    return rows, sorted(words)


def shell_counts_E8(maxm):
    """Construction A: x in Z^8 with x mod 2 in C, squared norm |x|^2 = 4m  <=> E8 squared norm 2m."""
    rows, words = hamming_code()
    nmax = 4 * maxm
    # per coordinate parity -> polynomial in sum of squares
    even = [0] * (nmax + 1)
    odd = [0] * (nmax + 1)
    k = 0
    while k * k <= nmax:
        if k == 0:
            even[0] += 1
        else:
            if (k % 2) == 0:
                even[k * k] += 2
            else:
                odd[k * k] += 2
        k += 1
    tot = [0] * (nmax + 1)
    for w in words:
        poly = [1] + [0] * nmax
        for bit in w:
            f = odd if bit else even
            new = [0] * (nmax + 1)
            for a, ca in enumerate(poly):
                if ca == 0:
                    continue
                for b, cb in enumerate(f):
                    if cb and a + b <= nmax:
                        new[a + b] += ca * cb
            poly = new
        for i in range(nmax + 1):
            tot[i] += poly[i]
    return [tot[4 * m] for m in range(maxm + 1)], tot


def sigma3(m):
    return sum(d ** 3 for d in range(1, m + 1) if m % d == 0)


def lattice_basis(gen_rows):
    """basis rows of C + 2Z^8 for a binary code given by generator rows: reduce to systematic positions."""
    k = len(gen_rows)
    G = [list(r) for r in gen_rows]
    pivs = []
    r = 0
    for c in range(8):
        p = None
        for i in range(r, k):
            if G[i][c] % 2:
                p = i
                break
        if p is None:
            continue
        G[r], G[p] = G[p], G[r]
        for i in range(k):
            if i != r and G[i][c] % 2:
                G[i] = [(a + b) % 2 for a, b in zip(G[i], G[r])]
        pivs.append(c)
        r += 1
    basis = [list(G[i]) for i in range(r)]
    for c in range(8):
        if c not in pivs:
            e = [0] * 8
            e[c] = 2
            basis.append(e)
    # pivot columns of the generator rows also need 2e_c absorbed: rows have entry 1 at pivot, so add 2e_c via lifted rows
    for i, c in enumerate(pivs):
        e = [0] * 8
        e[c] = 2
    # lifted rows with pivot 1 already span with the 2e_c of non-pivots; add 2*row-pivot corrections
    # full lattice basis via triangular form: row_i (lift) and 2 e_c for non-pivot c; 2 e_c for pivot c is 2*row_i - rest
    return basis


def b08():
    res = {}
    H = [[1]]
    for _ in range(3):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    HH = matmul(H, transpose(H))
    res["H8_squared"] = all(HH[i][j] == (8 if i == j else 0) for i in range(8) for j in range(8))
    # bent function q on F2^6: x1x2 + x3x4 + x5x6 (canonical instance; the report does not give q3)
    flat = []
    for u in range(64):
        s = 0
        for x in range(64):
            xs = [(x >> i) & 1 for i in range(6)]
            qv = (xs[0] * xs[1] + xs[2] * xs[3] + xs[4] * xs[5]) % 2
            us = [(u >> i) & 1 for i in range(6)]
            s += (-1) ** ((qv + sum(a * b for a, b in zip(us, xs))) % 2)
        flat.append(s * s)
    res["bent_canonical_parseval_all_64"] = all(v == 64 for v in flat)
    rows, words = hamming_code()
    wt = [0] * 9
    for w in words:
        wt[sum(w)] += 1
    res["hamming_weight_enumerator"] = wt
    # MacWilliams: dual enumerator
    from math import comb
    def kraw(k, i, n=8):
        return sum((-1) ** j * comb(i, j) * comb(n - i, k - j) for j in range(k + 1))
    dual = [F(sum(wt[i] * kraw(k, i) for i in range(9)), len(words)) for k in range(9)]
    res["macwilliams_self_dual"] = [fs(x) for x in dual] == [str(x) for x in wt] or all(dual[i] == wt[i] for i in range(9))
    shells, tot = shell_counts_E8(16)
    want = [1 if m == 0 else 240 * sigma3(m) for m in range(17)]
    res["shells_0_6"] = shells[:7]
    res["shells_match_240_sigma3_count"] = sum(1 for a, b in zip(shells, want) if a == b)
    res["shells_claimed_0_6"] = [1, 240, 2160, 6720, 17520, 30240, 60480]
    # E8^4 cumulative ball counts m=0..4
    poly = [1] + [0] * 4
    s4 = shells[:5]
    cur = [1, 0, 0, 0, 0]
    for _ in range(4):
        new = [0] * 5
        for a in range(5):
            for b in range(5 - a):
                new[a + b] += cur[a] * s4[b]
        cur = new
    cum = []
    run = 0
    for m in range(5):
        run += cur[m]
        cum.append(run)
    res["E8^4_cumulative_0_4"] = cum
    res["E8^4_claimed"] = [1, 961, 355201, 61898881, 4920068161]
    # roots: Z^8 vectors with |x|^2=4 and parity in the code; WHT norm preservation exactly
    roots = []
    wset = set(words)
    def gen(prefix, remaining, cap):
        pass
    # enumerate x with sum squares 4 and entries in -2..2
    cnt = 0
    iso = True
    for x in itertools.product(range(-2, 3), repeat=8):
        if sum(a * a for a in x) != 4:
            continue
        par = tuple(a % 2 for a in x)
        if par in wset:
            cnt += 1
            hx = [sum(H[i][j] * x[j] for j in range(8)) for i in range(8)]
            if sum(a * a for a in hx) != 8 * sum(a * a for a in x):
                iso = False
    res["roots"] = {"count": cnt, "wht_scaled_norm_exact_on_all": iso}
    # determinants
    k1 = [[1] * 8]
    for name, gen_rows, claim in (("parity_k1", k1, (128, 16384)), ("hamming_k4", rows, (16, 256))):
        # lattice C + 2Z^8: basis = lifted systematic rows plus 2e_c for non-pivot columns, plus
        # 2e_c for pivots are generated by 2*row - others, so basis triangular form determinant 2^(8-k)
        B = lattice_basis(gen_rows)
        # basis must have 8 rows: k lifted rows + (8-k) twos
        d1 = det_bareiss(B)
        d2 = det_gauss(B)
        gram = matmul(B, transpose(B))
        res["det_" + name] = {"rows": len(B), "bareiss": d1, "gauss": fs(d2), "gram_det_gauss": fs(det_gauss(gram)),
                              "gram_det_bareiss": det_bareiss(gram), "claimed": claim}
    Bh = lattice_basis(rows)
    scaled_gram_det = det_gauss(matmul(Bh, transpose(Bh))) / (2 ** 8)
    res["E8_scaled_gram_det"] = fs(scaled_gram_det)
    # control [8,4,3]: puncture extended Hamming at coordinate 7, set it to zero
    ctrl = sorted(set(tuple(list(w[:7]) + [0]) for w in words))
    mind = min(sum(w) for w in ctrl if any(w))
    res["control_min_norm_sq"] = fs(min(F(mind, 2), F(2)))
    res["control_claimed"] = ["3/2", "2"]
    res["amdahl"] = fs(1 / (F(3, 10) + F(7, 10) * F(100, 183)))
    res["amdahl_claimed"] = "1830/1249"
    sg = F(1, 16)
    res["caps"] = {"88b": fs(2 * 48 * sg * sg), "136b": fs(2 * 391 * sg * sg), "m4_block": fs(2 * 4 * sg * sg),
                   "claimed": ["3/8", "391/128", "1/32"]}
    return res


# ---------- B09, B10 ----------
def b09_b10():
    res = {}
    lam = F(4, 3)
    d = 2 + 2 * lam
    T = [[d, F(-1)], [F(1), F(0)]]
    res["transfer_det_candidate"] = fs(T[0][0] * T[1][1] - T[0][1] * T[1][0])
    K = [[d if i == j else (F(-1) if abs(i - j) == 1 else F(0)) for j in range(4)] for i in range(4)]
    f = solve(K, [F(1), F(0), F(0), F(1)])
    tot = sum(f)
    res["profile_from_fitted_model"] = [fs(x / tot) for x in f]
    res["profile_claimed"] = ["11/28", "3/28", "3/28", "11/28"]
    res["profile_note"] = "model (diagonal 2+2*lambda, unit load at both ends) is fitted to the claimed ratio; the report gives no model"
    # F3: search T = 3/4 I + N, N strictly lower triangular with entries in (1/8)Z, |n|<=4
    cands = []
    vals = [F(k, 8) for k in range(-32, 33)]
    t34 = F(3, 4)
    for n21 in vals:
        for n31 in vals:
            if t34 * t34 + n21 * n21 + n31 * n31 != F(27, 8):
                continue
            for n32 in vals:
                T3 = [[t34, F(0), F(0)], [n21, t34, F(0)], [n31, n32, t34]]
                v = [F(1), F(0), F(0)]
                v1 = [sum(T3[i][j] * v[j] for j in range(3)) for i in range(3)]
                v2 = [sum(T3[i][j] * v1[j] for j in range(3)) for i in range(3)]
                if sum(x * x for x in v2) == F(1215, 128):
                    cands.append((n21, n31, n32))
    out = []
    for n21, n31, n32 in cands:
        T3 = [[t34, F(0), F(0)], [n21, t34, F(0)], [n31, n32, t34]]
        v = [F(1), F(0), F(0)]
        norms = []
        for t in range(0, 12):
            norms.append(sum(x * x for x in v))
            v = [sum(T3[i][j] * v[j] for j in range(3)) for i in range(3)]
        peak_t = max(range(len(norms)), key=lambda t: norms[t])
        TtT = matmul(transpose(T3), T3)
        IT = [[F(int(i == j)) - TtT[i][j] for j in range(3)] for i in range(3)]
        out.append({"n21_n31_n32": [fs(n21), fs(n31), fs(n32)], "charpoly": fs(charpoly(T3)),
                    "peak_t": peak_t, "peak": fs(norms[peak_t]), "In_I_minus_TtT": inertia_ldl(IT),
                    "In_cp": inertia_charpoly(IT)})
    res["F3_candidates_in_grid"] = out
    res["F3_claimed"] = {"charpoly": "(t-3/4)^3 = [1,-9/4,27/16,-27/64]", "In": [2, 1, 0], "peak_t": 6, "peak": "203541903/8388608",
                         "norm1": "27/8", "norm2": "1215/128"}
    res["F3_note"] = "T_J0 is not given in the report; candidates are those lower-triangular (3/4 on the diagonal, entries in multiples of 1/8) meeting the two printed norms"
    return res


def main():
    OUT["B05"] = b05()
    OUT["B06"] = b06()
    OUT["B07"] = b07()
    OUT["B08"] = b08()
    OUT["B09_B10"] = b09_b10()
    sys.stdout.write(json.dumps(OUT, sort_keys=True, indent=1, default=str) + "\n")


main()
