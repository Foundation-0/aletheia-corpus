"""Turn floating LP duals into exact rational Farkas certificates.

For a model with rows r = 0..m-1 (row 0 = normalisation) and mu-coefficients
c_r, a certificate is a rational vector y_1..y_{m-1}.  Exactly computed:
   Phi* = max over ALL valid configurations w of  sum_{r>=1} y_r f_r(w)
   y0   = -Phi*,   S = -sum_r y_r c_r  (must be > 0)
Then every code satisfies mu >= y0/S, i.e. |C| >= ceil(|H| y0 / S).
(Proof: average the pointwise inequality y0 + sum y_r f_r(w(x)) <= 0 over
all x in H and use E[f_r] = mu c_r.)
"""
import sys, os, json, math
from fractions import Fraction as Fr
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)


def frac_vec(y, D):
    return [Fr(v).limit_denominator(D) for v in y]


def common_den(fr):
    d = 1
    for v in fr:
        d = d * v.denominator // math.gcd(d, v.denominator)
    return d


# ---------------------------------------------------------------- R1LINE
def r1line_rows(t, b):
    return ["one", "a", "u", "w", "c20", "c11", "c02", "quad", "line1", "line2"]


def r1line_mu(t, b):
    return [0, 1, 2 * t, b, 4 * comb(t, 2), 2 * t * b, comb(b, 2), 0, 0, 0]


def r1line_max(t, b, Y):
    """exact max_w sum_{r>=1} Y_r f_r(w), Y integer list of length 10 (Y[0] unused)"""
    V = 1 + 2 * t + b
    N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
    best = None
    arg = None
    for a in (0, 1):
        for n1 in range(t + 1):
            for n2 in range(t + 1 - n1):
                n0 = t - n1 - n2
                u = n1 + 2 * n2
                for w in range(b + 1):
                    F = a + u + w
                    if F < 1:
                        continue
                    base = (Y[1] * a + Y[2] * u + Y[3] * w
                            + Y[7] * (F * F - a * (V + 3 * u + 2 * w))
                            + Y[8] * ((1 - a) * n1 - 2 * a * n0)
                            + Y[9] * (a * n1 - 2 * (1 - a) * n2))
                    k20 = Y[4] - 2 * a * Y[7]
                    k11 = Y[5] - 2 * a * Y[7]
                    k02 = Y[6] - 2 * a * Y[7]
                    for c11 in range(N11 + 1):
                        if a == 0:
                            lo20 = max(0, -(-(2 * n0 - c11) // 2))
                            lo02 = max(0, -(-(b - w - c11) // 2))
                        else:
                            lo20 = lo02 = 0
                        if lo20 > N20 or lo02 > N02:
                            continue
                        c20 = N20 if k20 > 0 else lo20
                        c02 = N02 if k02 > 0 else lo02
                        v = base + k20 * c20 + k11 * c11 + k02 * c02
                        if best is None or v > best:
                            best = v
                            arg = (a, n0, n1, n2, w, c20, c11, c02)
    return best, arg


# ---------------------------------------------------------------- RGEN
def rgen_model(t, b, R):
    def prof(r):
        return [(i, r - i) for i in range(r + 1) if i <= t and r - i <= b]
    le = [d for r in range(R + 1) for d in prof(r)]
    r1 = prof(R + 1)
    return le, r1


def rgen_rows(t, b, R):
    le, r1 = rgen_model(t, b, R)
    return ["one"] + ["A%d_%d" % d for d in le + r1] + ["excess_id", "nA_id"]


def rgen_mu(t, b, R):
    le, r1 = rgen_model(t, b, R)
    return [0] + [comb(t, d[0]) * 2 ** d[0] * comb(b, d[1]) for d in le + r1] + [0, 0]


def rgen_max(t, b, R, Y, Fver=8):
    """exact max over all valid configurations of sum_{r>=1} Y_r f_r."""
    le, r1 = rgen_model(t, b, R)
    V1 = 1 + 2 * t + b
    Nd = {d: comb(t, d[0]) * 2 ** d[0] * comb(b, d[1]) for d in le + r1}
    idx = {d: 1 + k for k, d in enumerate(le + r1)}
    Yid, YnA = Y[-2], Y[-1]

    def g(d):
        s = d[0] + d[1]
        return V1 if s <= R - 1 else (R + 1 + d[0] if s == R else (R + 1 if s == R + 1 else 0))

    def g3(d):
        i = d[0]; s = d[0] + d[1]
        return i * (s - 1 <= R) + i * (s <= R) + 2 * (t - i) * (s + 1 <= R)

    def g2(d):
        j = d[1]; s = d[0] + d[1]
        return j * (s - 1 <= R) + (b - j) * (s + 1 <= R)

    # r1 DP: for inA in {0,1}: best[n3][n2] = max sum k_d s_d s.t. coverage >= (n3,n2)
    NEG = None
    dp = {}
    for inA in (0, 1):
        k = {d: Y[idx[d]] + Yid * inA * (R + 1) for d in r1}
        pos = [d for d in r1 if k[d] > 0]
        gain = sum(k[d] * Nd[d] for d in pos)
        c3 = sum(g3(d) * Nd[d] for d in pos)
        c2 = sum(g2(d) * Nd[d] for d in pos)
        rest = [d for d in r1 if k[d] <= 0]
        # min-cost (cost=-k>=0) bounded covering DP over (n3 in 0..2t, n2 in 0..b)
        INF = None
        T3, T2 = 2 * t, b
        cost = [[INF] * (T2 + 1) for _ in range(T3 + 1)]
        cost[0][0] = 0
        # cost[a][c]: min cost to achieve coverage >= (a,c) (capped)
        for d in rest:
            new = [row[:] for row in cost]
            cap = Nd[d]
            gd3, gd2, cd = g3(d), g2(d), -k[d]
            for a3 in range(T3 + 1):
                for a2 in range(T2 + 1):
                    if cost[a3][a2] is None:
                        continue
                    base = cost[a3][a2]
                    for m in range(1, cap + 1):
                        n3_ = min(T3, a3 + gd3 * m); n2_ = min(T2, a2 + gd2 * m)
                        v = base + cd * m
                        if new[n3_][n2_] is None or v < new[n3_][n2_]:
                            new[n3_][n2_] = v
                        if (n3_ == T3 or gd3 == 0) and (n2_ == T2 or gd2 == 0):
                            break
            cost = new
        # monotone closure: achieving (a,c) also achieves anything smaller
        for a3 in range(T3, -1, -1):
            for a2 in range(T2, -1, -1):
                for (x3, x2) in ((a3 + 1, a2), (a3, a2 + 1)):
                    if x3 <= T3 and x2 <= T2 and cost[x3][x2] is not None:
                        if cost[a3][a2] is None or cost[x3][x2] < cost[a3][a2]:
                            cost[a3][a2] = cost[x3][x2]
        dp[inA] = (gain, c3, c2, cost)

    def r1best(inA, need3, need2):
        gain, c3, c2, cost = dp[inA]
        n3 = max(0, need3 - c3); n2 = max(0, need2 - c2)
        if n3 > 2 * t or n2 > b:
            return None
        cst = cost[n3][n2]
        if cst is None:
            return None
        return gain - cst

    def nA_ub(A, F, dmin):
        if dmin <= R - 2:
            return 0
        ub = V1
        if dmin == R - 1:
            ub = min(ub, min(V1 - (1 + 2 * d[0] + d[1]) for d in A if d[0] + d[1] == R - 1))
        if dmin == R and F == 1:
            ub = min(ub, V1 - R)
        if F >= 2:
            ub = min(ub, V1 - R - 1)
        return max(ub, 0)

    best = None; arg = None
    P = le

    def rec(k, rem, A):
        nonlocal best, arg
        if k == len(P):
            F = sum(A.values())
            if F < 1:
                return
            dmin = min(d[0] + d[1] for d in A)
            inA = 1 if dmin == R else 0
            need3 = 2 * t - sum(g3(d) * v for d, v in A.items())
            need2 = b - sum(g2(d) * v for d, v in A.items())
            rb = r1best(inA, need3, need2)
            if rb is None:
                return
            ub = nA_ub(A, F, dmin)
            cn = YnA - Yid * (F - 1)
            nAterm = cn * ub if cn > 0 else 0
            val = (sum(Y[idx[d]] * v for d, v in A.items()) + rb
                   + Yid * inA * (sum(g(d) * v for d, v in A.items()) - V1)
                   + nAterm - YnA * V1 * inA)
            if best is None or val > best:
                best = val; arg = (dict(A), F)
            return
        d = P[k]
        hi = min(rem, Nd[d], 1 if d == (0, 0) else rem)
        for v in range(hi + 1):
            if v:
                A[d] = v
            rec(k + 1, rem - v, A)
            if v:
                del A[d]
    rec(0, Fver, {})
    # ---- tail bound for F >= Fver+1 (convex piecewise linear in F) ----
    # value <= sum_le Y_d A_d + Yid*inA*sum_{|d|=R} g(d)A_d - (Yid+YnA)V1 inA + r1part + nAterm
    # r1part <= max(0, max over (inA) of dp gain with zero need) ; nAterm <= V1*max(0,YnA-Yid(F-1))
    r1cap = max(max(0, dp[0][0]), max(0, dp[1][0]))
    c_in0 = {d: Y[idx[d]] for d in le}
    c_in1 = {d: Y[idx[d]] + Yid * g(d) for d in le if d[0] + d[1] == R}
    def lin_bound(cdict):
        # max of sum c_d A_d with A00<=1, sum A = F : <= max(0, c00 - cmax') + F*cmax'
        others = [v for d, v in cdict.items() if d != (0, 0)]
        cm = max(others) if others else None
        c00 = cdict.get((0, 0))
        return cm, (max(0, c00 - cm) if (c00 is not None and cm is not None) else 0)
    cm0, k0 = lin_bound(c_in0)
    cm1, k1 = lin_bound(c_in1)
    tail_ok = True
    tail_val = None
    for (cm, kk, const) in ((cm0, k0, 0), (cm1, k1, -(Yid + YnA) * V1)):
        if cm is None:
            continue
        F0 = Fver + 1
        def T(F):
            return kk + F * cm + const + r1cap + V1 * max(0, YnA - Yid * (F - 1))
        slope_inf = cm + V1 * max(0, -Yid)
        if slope_inf > 0:
            tail_ok = False
        v = T(F0)
        tail_val = v if tail_val is None else max(tail_val, v)
    return best, arg, tail_ok, tail_val


# ---------------------------------------------------------------- driver
def certify(model, t, b, R, y_float, Ds=(10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10), Fver=8, target=None):
    X = 3 ** t * 2 ** b
    if model == "R1LINE":
        mu = r1line_mu(t, b)
    else:
        mu = rgen_mu(t, b, R)
    out = None
    for D in Ds:
        yf = frac_vec(y_float, D)
        yf[0] = Fr(0)
        den = common_den(yf)
        Y = [int(v * den) for v in yf]
        S = Fr(-sum(Y[r] * mu[r] for r in range(len(mu))), den)
        if S <= 0:
            continue
        if model == "R1LINE":
            mx, arg = r1line_max(t, b, Y)
            tail_ok, tail_val = True, None
        else:
            mx, arg, tail_ok, tail_val = rgen_max(t, b, R, Y, Fver=Fver)
            if not tail_ok:
                continue
            if tail_val is not None and tail_val > mx:
                mx = tail_val  # conservative: tail may dominate
        y0 = Fr(-mx, den)
        bound = X * y0 / S
        Mlow = math.ceil(bound)
        out = dict(model=model, t=t, b=b, R=R, X=X, den=den,
                   Y=[str(v) for v in Y], y0_num=-mx, S=str(S),
                   bound=str(bound), M_lower=Mlow, Fver=Fver if model == "RGEN" else None,
                   argmax=str(arg))
        if target is None or Mlow >= target:
            return out
    return out


if __name__ == "__main__":
    import lp_r1, lp_gen
    t, b, R = map(int, sys.argv[1:4])
    if R == 1 and (len(sys.argv) < 5 or sys.argv[4] != "gen"):
        mu, y, cols = lp_r1.solve(t, b)
        X = 3 ** t * 2 ** b
        target = math.ceil(mu * X - 1e-9)
        c = certify("R1LINE", t, b, 1, y, target=target)
    else:
        obj, y, cols, m = lp_gen.solve(t, b, R, Fcap=5)
        X = 3 ** t * 2 ** b
        target = math.ceil(obj * X - 1e-9)
        c = certify("RGEN", t, b, R, y, target=target)
    print(json.dumps({k: c[k] for k in ("model", "t", "b", "R", "bound", "M_lower")}), "target", target)


# ---------------------------------------------------------------- RGX (tail-safe)
def u_k(k, F):
    if F <= 0 or k == 0:
        return 0
    u = k
    while comb(u, k) < F:
        u += 1
    return u


def rgx_rows(t, b, R):
    le, r1 = rgen_model(t, b, R)
    return ["one"] + ["A%d_%d" % d for d in le + r1] + ["excess_ineq"]


def rgx_mu(t, b, R):
    le, r1 = rgen_model(t, b, R)
    V1 = 1 + 2 * t + b
    Nd = [comb(t, d[0]) * 2 ** d[0] * comb(b, d[1]) for d in le + r1]
    VR = sum(comb(t, d[0]) * 2 ** d[0] * comb(b, d[1]) for d in le)
    return [0] + Nd + [(V1 - R - 1) * VR]


def rgx_max(t, b, R, Y, Fver=6, Fmax_extend=12):
    """exact max over all valid configurations of sum_{r>=1} Y_r f_r (RGX).
    Returns (max, argmax, Fused, ok)."""
    le, r1 = rgen_model(t, b, R)
    V1 = 1 + 2 * t + b
    Nd = {d: comb(t, d[0]) * 2 ** d[0] * comb(b, d[1]) for d in le + r1}
    idx = {d: 1 + k for k, d in enumerate(le + r1)}
    YX = Y[-1]
    if YX > 0:
        return None, "YX>0", None, False

    def g(d):
        s = d[0] + d[1]
        return V1 if s <= R - 1 else (R + 1 + d[0] if s == R else (R + 1 if s == R + 1 else 0))

    def g3(d):
        i = d[0]; s = d[0] + d[1]
        return i * (s - 1 <= R) + i * (s <= R) + 2 * (t - i) * (s + 1 <= R)

    def g2(d):
        j = d[1]; s = d[0] + d[1]
        return j * (s - 1 <= R) + (b - j) * (s + 1 <= R)

    dp = {}
    for inA in (0, 1):
        k = {d: Y[idx[d]] + YX * inA * (R + 1) for d in r1}
        pos = [d for d in r1 if k[d] > 0]
        gain = sum(k[d] * Nd[d] for d in pos)
        c3 = sum(g3(d) * Nd[d] for d in pos)
        c2 = sum(g2(d) * Nd[d] for d in pos)
        rest = [d for d in r1 if k[d] <= 0]
        T3, T2 = 2 * t, b
        cost = [[None] * (T2 + 1) for _ in range(T3 + 1)]
        cost[0][0] = 0
        for d in rest:
            new = [row[:] for row in cost]
            gd3, gd2, cd = g3(d), g2(d), -k[d]
            for a3 in range(T3 + 1):
                for a2 in range(T2 + 1):
                    if cost[a3][a2] is None:
                        continue
                    base = cost[a3][a2]
                    for mm in range(1, Nd[d] + 1):
                        n3_ = min(T3, a3 + gd3 * mm); n2_ = min(T2, a2 + gd2 * mm)
                        v = base + cd * mm
                        if new[n3_][n2_] is None or v < new[n3_][n2_]:
                            new[n3_][n2_] = v
                        if (n3_ == T3 or gd3 == 0) and (n2_ == T2 or gd2 == 0):
                            break
            cost = new
        for a3 in range(T3, -1, -1):
            for a2 in range(T2, -1, -1):
                for (x3, x2) in ((a3 + 1, a2), (a3, a2 + 1)):
                    if x3 <= T3 and x2 <= T2 and cost[x3][x2] is not None:
                        if cost[a3][a2] is None or cost[x3][x2] < cost[a3][a2]:
                            cost[a3][a2] = cost[x3][x2]
        dp[inA] = (gain, c3, c2, cost)

    def r1best(inA, need3, need2):
        gain, c3, c2, cost = dp[inA]
        n3 = max(0, need3 - c3); n2 = max(0, need2 - c2)
        if n3 > 2 * t or n2 > b:
            return None
        cst = cost[n3][n2]
        return None if cst is None else gain - cst

    def ub(A, F, dmin):
        if dmin <= R - 2:
            return 0
        FR = sum(v for d, v in A.items() if d[0] + d[1] == R)
        if dmin == R - 1:
            FR1 = sum(v for d, v in A.items() if d[0] + d[1] == R - 1)
            imax = max(d[0] for d in A if d[0] + d[1] == R - 1)
            return max(0, V1 - 1 - max(R - 1 + imax, u_k(R - 1, FR1), u_k(R, FR)))
        return max(0, V1 - u_k(R, F))

    # ---- tail parameters
    # inA = 0 class: removal argument needs Y_d <= 0 for all d in le (then the
    #   maximum over that class is attained at F = 1, inside the enumeration).
    # inA = 1 class: crude linear bound T1(F) = F*l1max + rho1 + YX*(V1-R-1) - YX*V1
    condA = all(Y[idx[d]] <= 0 for d in le)
    rho1 = max(0, dp[1][0])
    l1 = [Y[idx[d]] + YX * g(d) for d in le if d[0] + d[1] == R]
    l1max = max(l1)

    def tail(F):
        return [(l1max, F * l1max + rho1 + YX * (V1 - R - 1) - YX * V1)]

    best = None; arg = None

    def run_enum(Fcap):
        nonlocal best, arg
        P = le

        def rec(kq, rem, A):
            nonlocal best, arg
            if kq == len(P):
                F = sum(A.values())
                if F < 1:
                    return
                dmin = min(d[0] + d[1] for d in A)
                inA = 1 if dmin == R else 0
                need3 = 2 * t - sum(g3(d) * v for d, v in A.items())
                need2 = b - sum(g2(d) * v for d, v in A.items())
                rb = r1best(inA, need3, need2)
                if rb is None:
                    return
                ex = inA * (sum(g(d) * v for d, v in A.items()) - V1)
                ex += (F - 1) * (V1 - R - 1 - ub(A, F, dmin)) + (V1 - R - 1)
                val = sum(Y[idx[d]] * v for d, v in A.items()) + rb + YX * ex
                if best is None or val > best:
                    best = val; arg = (dict(A), F)
                return
            d = P[kq]
            hi = min(rem, Nd[d], 1 if d == (0, 0) else rem)
            for v in range(hi + 1):
                if v:
                    A[d] = v
                rec(kq + 1, rem - v, A)
                if v:
                    del A[d]
        rec(0, Fcap, {})

    if not condA:
        return None, "condA", None, False
    run_enum(Fver)
    F_used = Fver
    while True:
        tv = tail(F_used + 1)
        if all(lm < 0 for lm, _ in tv) and all(v <= best for _, v in tv):
            return best, arg, F_used, True
        if any(lm >= 0 for lm, _ in tv) or F_used >= Fmax_extend:
            return best, arg, F_used, False
        F_used += 1
        best = None
        run_enum(F_used)


def certify_rgx(t, b, R, y_float, Ds=(10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10, 10 ** 12), Fver=6, target=None):
    X = 3 ** t * 2 ** b
    mu = rgx_mu(t, b, R)
    out = None
    for D in Ds:
        yf = frac_vec(y_float, D)
        yf[0] = Fr(0)
        if yf[-1] > 0:
            yf[-1] = Fr(0)
        den = common_den(yf)
        Y = [int(v * den) for v in yf]
        S = Fr(-sum(Y[r] * mu[r] for r in range(len(mu))), den)
        if S <= 0:
            continue
        mx, arg, Fused, ok = rgx_max(t, b, R, Y, Fver=Fver)
        if not ok:
            continue
        y0 = Fr(-mx, den)
        bound = X * y0 / S
        Mlow = math.ceil(bound)
        out = dict(model="RGX", t=t, b=b, R=R, X=X, den=den, Y=[str(v) for v in Y],
                   y0_num=-mx, S=str(S), bound=str(bound), M_lower=Mlow, Fver=Fused,
                   argmax=str(arg))
        if target is None or Mlow >= target:
            return out
    return out


# ---------------------------------------------------------------- R1DEL (R1LINE + Delsarte, fixed M)
def kraw(n, q, k, x):
    if x < 0 or x > n:
        return 0
    return sum((-1) ** s * (q - 1) ** (k - s) * comb(x, s) * comb(n - x, k - s) for s in range(k + 1))


R1NEAR = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def r1del_max(t, b, Y10, kappa):
    """max over R1LINE configs of sum_{r=1..9} Y_r f_r + a*(kappa . near counts),
    near counts = (u, w, c20, c11, c02); all integers."""
    Y = list(Y10)
    # fold codeword-only near coefficients: only active when a = 1
    V = 1 + 2 * t + b
    N20, N11, N02 = 4 * comb(t, 2), 2 * t * b, comb(b, 2)
    best = None; arg = None
    for a in (0, 1):
        for n1 in range(t + 1):
            for n2 in range(t + 1 - n1):
                n0 = t - n1 - n2
                u = n1 + 2 * n2
                for w in range(b + 1):
                    F = a + u + w
                    if F < 1:
                        continue
                    base = (Y[1] * a + Y[2] * u + Y[3] * w
                            + Y[7] * (F * F - a * (V + 3 * u + 2 * w))
                            + Y[8] * ((1 - a) * n1 - 2 * a * n0)
                            + Y[9] * (a * n1 - 2 * (1 - a) * n2)
                            + a * (kappa[0] * u + kappa[1] * w))
                    k20 = Y[4] - 2 * a * Y[7] + a * kappa[2]
                    k11 = Y[5] - 2 * a * Y[7] + a * kappa[3]
                    k02 = Y[6] - 2 * a * Y[7] + a * kappa[4]
                    for c11 in range(N11 + 1):
                        if a == 0:
                            lo20 = max(0, -(-(2 * n0 - c11) // 2))
                            lo02 = max(0, -(-(b - w - c11) // 2))
                        else:
                            lo20 = lo02 = 0
                        if lo20 > N20 or lo02 > N02:
                            continue
                        c20 = N20 if k20 > 0 else lo20
                        c02 = N02 if k02 > 0 else lo02
                        v = base + k20 * c20 + k11 * c11 + k02 * c02
                        if best is None or v > best:
                            best = v; arg = (a, n0, n1, n2, w, c20, c11, c02)
    return best, arg


def certify_r1del(t, b, y_float, Ms, Ds=(10 ** 6, 10 ** 8, 10 ** 10, 10 ** 12)):
    """y_float: [10 eq rows] + [Delsarte rows (k,l)!=(0,0)] + [normalisation].
    Returns certificate dict if q(M/X) > 0 for every M in Ms."""
    X = 3 ** t * 2 ** b
    kl = [(k, l) for k in range(t + 1) for l in range(b + 1) if (k, l) != (0, 0)]
    far = [(i, j) for i in range(t + 1) for j in range(b + 1) if i + j >= 3]
    mu_c = r1line_mu(t, b)
    nE, nD = 10, len(kl)
    for D in Ds:
        yf = frac_vec(y_float, D)
        yE = yf[:nE]; yD = [max(Fr(0), v) for v in yf[nE:nE + nD]]; yN = yf[-1]
        KD = {(i, j): [kraw(t, 3, k, i) * kraw(b, 2, l, j) for (k, l) in kl]
              for (i, j) in far + R1NEAR + [(0, 0)]}
        # far columns: sum_D yD K_D(d) + yN <= 0  -> lower yN if needed
        mf = max(sum(yD[r] * KD[d][r] for r in range(nD)) for d in far)
        if mf + yN > 0:
            yN = -mf
        allv = yE[1:] + yD + [yN]
        den = common_den(allv + [Fr(1)])
        YE = [0] + [int(v * den) for v in yE[1:]]
        YD = [int(v * den) for v in yD]
        YN = int(yN * den)
        kappa = [sum(YD[r] * KD[d][r] for r in range(nD)) + YN for d in R1NEAR]
        mx, arg = r1del_max(t, b, YE, kappa)
        Y0 = -mx                       # y0 * den
        # q(mu)*den = Y0 + mu*sum YE c - mu*sum YD K(0) + YN (mu^2 X - mu)
        A1 = sum(YE[r] * mu_c[r] for r in range(1, nE)) - sum(YD[r] * KD[(0, 0)][r] for r in range(nD)) - YN
        ok = True
        qs = {}
        for M in Ms:
            mu = Fr(M, X)
            q = Y0 + mu * A1 + YN * mu * mu * X
            qs[M] = q
            if q <= 0:
                ok = False
        if ok:
            return dict(model="R1DEL", t=t, b=b, R=1, X=X, den=den, YE=[str(v) for v in YE],
                        YD=[str(v) for v in YD], YN=str(YN), Y0=str(Y0), kl=kl,
                        excluded=list(Ms), q={str(k): str(v) for k, v in qs.items()},
                        argmax=str(arg))
    return None
