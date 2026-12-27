"""Closed-form Lyapunov certificate of Theorem 2, assembled once and evaluated either in floats (search) or in
exact Gaussian rationals (proof).  `check(cert)` uses integers and fractions only: no float enters a decision."""
import math
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from fractions import Fraction as F

import grid

W0 = F(377)
COS, SIN = F(11, 61), F(60, 61)
RV, MP, ALPHA, GAM, N0 = F(1, 5), F(3, 1000), F(10), F(5), F(1, 10)


class Q:
    """Gaussian rational."""
    __slots__ = ('real', 'imag')

    def __init__(s, a, b=0):
        s.real, s.imag = F(a), F(b)

    def __add__(s, o):
        return Q(s.real + o.real, s.imag + o.imag)
    __radd__ = __add__

    def __sub__(s, o):
        return Q(s.real - o.real, s.imag - o.imag)

    def __rsub__(s, o):
        return Q(o.real - s.real, o.imag - s.imag)

    def __neg__(s):
        return Q(-s.real, -s.imag)

    def __mul__(s, o):
        if isinstance(o, (int, F)):
            return Q(s.real * o, s.imag * o)
        return Q(s.real * o.real - s.imag * o.imag, s.real * o.imag + s.imag * o.real)
    __rmul__ = __mul__

    def __truediv__(s, o):
        if isinstance(o, (int, F)):
            return Q(s.real / o, s.imag / o)
        m = o.real * o.real + o.imag * o.imag
        return Q((s.real * o.real + s.imag * o.imag) / m, (s.imag * o.real - s.real * o.imag) / m)

    def conjugate(s):
        return Q(s.real, -s.imag)


def ab2(z):
    return z.real * z.real + z.imag * z.imag


def up(x):
    """rational upper bound of sqrt(x) (float: plain sqrt)"""
    if isinstance(x, float):
        return math.sqrt(x)
    s = 1 << 60
    return F(math.isqrt(x.numerator * s * s // x.denominator) + 1, s)


def solve(A, B):
    n = len(A)
    M = [list(A[i]) + list(B[i]) for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if ab2(M[r][c]))
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        rc = M[c] = [z / d if ab2(z) else z for z in M[c]]
        nz = [j for j in range(c + 1, len(rc)) if ab2(rc[j])]
        for r in range(n):
            f = M[r][c]
            if r != c and ab2(f):
                row = M[r]
                for j in nz:
                    row[j] = row[j] - f * rc[j]
                row[c] = f * 0
    return [r[n:] for r in M]


def dec(x, k=9):
    return F(round(x * 10 ** k), 10 ** k)


def raw_network(name, load):
    """Exact rational bus-level data (strings), sufficient to rebuild the plant with no access to this package."""
    c, g = grid.CASES[name], grid.Grid(name, load)
    return dict(name=name, load=str(F(str(load))), nbus=c['nbus'], gen=g.gb, Imax=[str(dec(x, 6)) for x in g.Imax],
                branch=[[a, b, str(max(F(str(r)), F(str(x)) / 50)), str(F(str(x))), str(F(str(t)))]
                        for (a, b, _, _, _, _), (_, _, r, x, bc, t) in zip(g.br, c['branch'])],
                shunt=[[str(z.real) if z else '0', str(dec(g.Cb[k]) + (z.imag if z else 0))] for k, z in
                       enumerate(exact_loads(name, load))])


def exact_loads(name, load):
    out = [None] * grid.CASES[name]['nbus']
    for k, (p, q) in grid.CASES[name]['load'].items():
        s = Q(F(str(p)) / 100 * F(str(load)), F(str(q)) / 100 * F(str(load)))
        if s.imag < s.real / 50:            # leading load: its capacitance is already in Cb
            s = Q(s.real, s.real / 50)
        out[k - 1] = s.conjugate()
    return out


_Z = {}
B = 200                                      # fixed-point bits of the network solve


def ybus(net, trip):
    n = net['nbus']
    Y = [[Q(0) for _ in range(n)] for _ in range(n)]
    for k, (a, b, r, x, t) in enumerate(net['branch']):
        if k in trip:
            continue
        y, t = Q(1) / Q(F(r), F(x)), F(t)
        Y[a][a] += y / (t * t)
        Y[b][b] += y
        Y[a][b] -= y / t
        Y[b][a] -= y / t
    for k, (gs, bs) in enumerate(net['shunt']):
        Y[k][k] += Q(F(gs), F(bs))
    return Y


def zmatrix(net, trip):
    """(Z on a 2^-64 grid, exact max KCL residual).  Fixed-point integer elimination, then an exact a-posteriori test:
    the bus voltages X returned for unit injections satisfy Ybus X = unit injections up to the residual."""
    key = (json.dumps(net, sort_keys=True), tuple(trip))
    if key in _Z:
        return _Z[key]
    Y, n, G, s = ybus(net, trip), net['nbus'], net['gen'], 1 << B
    fx = lambda q: q.numerator * s // q.denominator
    M = [[(fx(z.real), fx(z.imag)) for z in Y[i]] + [(s * (i == g), 0) for g in G] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c][0]) + abs(M[r][c][1]))
        M[c], M[p] = M[p], M[c]
        x, y = M[c][c]
        m = x * x + y * y
        rc = M[c] = [((u * x + v * y) * s // m, (v * x - u * y) * s // m) if u or v else (0, 0) for u, v in M[c]]
        nz = [(j, *rc[j]) for j in range(c, n + len(G)) if rc[j] != (0, 0)]
        for r in range(n):
            f, h = M[r][c]
            if r != c and (f or h):
                row = M[r]
                for j, u, v in nz:
                    row[j] = (row[j][0] - (f * u - h * v >> B), row[j][1] - (f * v + h * u >> B))
    X = [[Q(F(u, s), F(v, s)) for u, v in r[n:]] for r in M]
    res = max(ab2(sum((Y[i][j] * X[j][k] for j in range(n) if ab2(Y[i][j])), Q(-int(i == g)))) for i in range(n) for k, g in enumerate(G))
    if res >= F(1, 10**80):
        raise ValueError("unrounded KCL residual")
    X = [[grid64(z) for z in row] for row in X]
    res = max(ab2(sum((Y[i][j] * X[j][k] for j in range(n) if ab2(Y[i][j])), Q(-int(i == g)))) for i in range(n) for k, g in enumerate(G))
    _Z[key] = [X[g] for g in G], res
    return _Z[key]


def grid64(z):
    return Q(F(round(z.real * 2 ** 64), 2 ** 64), F(round(z.imag * 2 ** 64), 2 ** 64))


def plant(net, trip, iota, Om, pre=None):
    """Exact plant + equilibrium.  iota: rational rotated currents; E* := D iota* so the equilibrium is exact."""
    n = len(iota)
    I = [F(x) for x in net['Imax']]
    S = [x / F(6, 5) for x in I]
    R = [RV / s for s in S]
    tau = [r / W0 for r in R]
    eta = [MP * W0 / s for s in S]
    Z, res = zmatrix(net, trip)
    rot = Q(COS, -SIN)
    D = [[rot * Z[a][b] + (Q(R[a], Om * tau[a]) if a == b else Q(0)) for b in range(n)] for a in range(n)]
    E = [sum((D[a][b] * iota[b] for b in range(n)), Q(0)) for a in range(n)]
    Y = [[grid64(z) for z in r] for r in solve(D, [[Q(int(i == j)) for j in range(n)] for i in range(n)])]
    Dl = [[sum((Y[i][l] * D[l][j] for l in range(n)), Q(-int(i == j))) for j in range(n)] for i in range(n)]      # Y D - 1
    r2 = [ab2(e) for e in E]
    rs2 = pre['r2'] if pre else r2                         # amplitude set-point squared
    a = [ALPHA * s * x / y for s, x, y in zip(S, r2, rs2)]
    sig = [i / e for i, e in zip(iota, E)]
    cset = [sig[k] + Q(0, Om / eta[k]) - Q(ALPHA * S[k] * (1 - r2[k] / rs2[k])) for k in range(n)]
    return dict(n=n, Z=Z, I=I, S=S, R=R, tau=tau, eta=eta, D=D, Y=Y, Dl=Dl, kcl=res, E=E, io=list(iota), r2=r2, a=a, sig=sig, cset=cset)


def to_float(p):
    f = lambda z: complex(z.real, z.imag) if isinstance(z, Q) else float(z)
    return {k: v if k == 'n' else [[f(z) for z in r] for r in v] if k in ('D', 'Y', 'Dl', 'Z') else float(v) if k == 'kcl' else [f(z) for z in v] for k, v in p.items()}


def assemble(p, kap, c, eps, th, lam, zeta, m):
    """Returns (list of scalars that must be > 0, list of Hermitian/symmetric matrices that must be > 0, rho)."""
    n, S, I, eta, tau, a, Y = p['n'], p['S'], p['I'], p['eta'], p['tau'], p['a'], p['Y']
    E, io, sig, q = p['E'], p['io'], p['sig'], [z.imag for z in p['cset']]
    N = range(n)
    r = [up(x) for x in p['r2']]
    ia = [up(ab2(z)) for z in io]
    aY = [[up(ab2(z)) for z in row] for row in Y]
    k1 = 1 - kap
    # (P) coercivity:  zeta/eta - kap^2/(1-kap) Y T Y^H > 0   =>  |e_k|^2 <= 2 c eta_k/(1-zeta)
    YTY = [[sum((Y[i][l] * Y[j][l].conjugate() * tau[l] for l in N), Y[0][0] * 0) for j in N] for i in N]
    PH = [[(zeta / eta[i] if i == j else 0) - YTY[i][j] * (kap * kap / k1) for j in N] for i in N]
    ce = [2 * c * x / (1 - zeta) for x in eta]
    rho = [up(ce[k] / p['r2'][k]) for k in N]
    u = [up(sum(aY[j][k] ** 2 * ce[j] for j in N)) for k in N]
    yt = [sum(aY[k][j] * tau[j] * (I[j] + ia[j]) for j in N) for k in N]
    # (S) saturation slack: coefficient of -|nu_k|
    slack = [k1 * (I[k] - ia[k]) - kap * u[k] - m * abs(q[k]) * r[k] * (r[k] * rho[k] + kap * eta[k] * (1 + rho[k]) * yt[k])
             for k in N]
    # (Q) quadratic form in (Re w, Im w, Re d, Im d), e_k = E*_k w_k
    beta = 9 / (8 * eps) - 1
    cf = [kap * eta[k] * a[k] * r[k] * rho[k] * (3 + rho[k]) / 2 for k in N]
    z0 = tau[0] * 0
    M = [[z0] * (4 * n) for _ in range(4 * n)]
    Wm = [[z0] * (4 * n) for _ in range(4 * n)]

    def herm(M, o1, o2, i, j, h):
        """add Re(conj(x_i) h y_j), x at block offset o1, y at o2 (symmetrised)"""
        for ri, rj, v in ((i, j, h.real), (i, j + n, -h.imag), (i + n, j, h.imag), (i + n, j + n, h.real)):
            M[o1 + ri][o2 + rj] += v / 2
            M[o2 + rj][o1 + ri] += v / 2
    for i in N:
        g = -sig[i].real * p['r2'][i] - a[i] * p['r2'][i] * beta * rho[i] ** 2 - cf[i] * th * S[i]
        for t in (i, i + n):
            M[t][t] += g
            Wm[t][t] += p['r2'][i] / eta[i] / 2
            Wm[2 * n + t][2 * n + t] += k1 * tau[i] / 2
        M[i][i] += 2 * (1 - eps) * a[i] * p['r2'][i]
        for j in N:
            EY = E[i].conjugate() * Y[i][j]
            herm(M, 0, 0, i, j, EY * E[j] * kap)
            herm(M, 2 * n, 2 * n, i, j, p['D'][i][j] * k1 - Y[i][j] * (kap * eta[i] * tau[j]))
            sY = sum((Y[l][i].conjugate() * Y[l][j] * (cf[l] / (th * S[l])) for l in N), Y[0][0] * 0) * (tau[i] * tau[j])
            herm(M, 2 * n, 2 * n, i, j, -sY)
            herm(M, 0, 2 * n, i, j, sig[i].conjugate() * EY * (kap * eta[i] * tau[j]))
            v = EY * (-2 * a[i] * eta[i] * kap * tau[j])          # -2 a x E*: only Re w_i enters
            for t, x in ((j, v.real), (j + n, -v.imag)):
                M[i][2 * n + t] += x / 2
                M[2 * n + t][i] += x / 2
            herm(M, 0, 2 * n, i, j, E[i].conjugate() * p['Dl'][i][j] * (-kap))        # defect of the approximate inverse
            herm(Wm, 0, 2 * n, i, j, EY * (-kap * tau[j]))
    # gauge: at the minimising phase the state is W-orthogonal to the rotation generator
    gen = [0] * n + [1] * n + [-z.imag for z in io] + [z.real for z in io]
    ell = [sum(x * y for x, y in zip(row, gen)) for row in Wm]
    sc = [1 / (S[k % n] * p['r2'][k % n]) for k in range(2 * n)] + [1 / p['R'][k % n] for k in range(2 * n)]
    sc = [F(math.sqrt(x)).limit_denominator(1000) if not isinstance(x, float) else math.sqrt(x) for x in sc]
    ls = [x * y for x, y in zip(ell, sc)]
    K = 1000 / sum(x*x for x in ls)
    if not isinstance(K, float):
        K = F(round(K))
    G = [[(M[i][j] - lam * Wm[i][j]) * sc[i] * sc[j] + K * ls[i] * ls[j] for j in range(4 * n)] for i in range(4 * n)]
    return slack, PH, G, dict(rho=rho, r=r, ia=ia, yt=yt, q=q)


def posdef(M, bits=64):
    """Exact proof that a symmetric rational matrix is positive definite: round to a 2^-bits grid, subtract a
    diagonal that dominates the rounding error (Gershgorin), then all fraction-free pivots must be positive."""
    n, s = len(M), 1 << bits
    if any(M[i][j] != M[j][i] for i in range(n) for j in range(i)):
        return False
    A = [[(M[i][j] * s).__round__() for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            A[i][j] = A[j][i]
        A[i][i] -= n
    prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                A[i][j] = (A[i][j] * A[k][k] - A[k][i] * A[k][j]) // prev
        prev = A[k][k]
    return True


def realify(H):
    n = len(H)
    g = lambda z: (z.real, z.imag)
    top = [[g(H[i][j])[0] for j in range(n)] + [-g(H[i][j])[1] for j in range(n)] for i in range(n)]
    return top + [[g(H[i][j])[1] for j in range(n)] + [g(H[i][j])[0] for j in range(n)] for i in range(n)]


def m_bound(gam, n0):
    """sup_{n>0} chi(n)/n with chi = 1 - 1/(1+gam (n-n0)+) equals gam/(1+sqrt(gam n0))^2 (rational upper bound)."""
    if not gam:
        return F(0)
    s = up(gam * n0) - F(1, 1 << 59)       # lower bound of the root
    return gam / (1 + s) ** 2


def clearing(p, x, kap, c, dist, t, delta=None):
    """Theorem 2(c): W after ANY disturbance of the network lasting t seconds is below c?"""
    e = []
    for k in range(p['n']):
        rate = p['eta'][k] * (max(p['sig'][k].real, 0) * x['rho'][k] * x['r'][k] + p['I'][k] + x['ia'][k]
                              + (abs(x['q'][k]) + (delta[k] if delta else 0)) * x['r'][k] * (1 + x['rho'][k]) + p['a'][k] * x['r'][k] * x['rho'][k] ** 3 / 8)
        e.append(dist[k] + t * rate)
        if e[k]**2 >= x['rho'][k]**2 * p['r2'][k]:
            return False
    W = sum(e[k] ** 2 / p['eta'][k] / 2 + (1 - kap) * p['tau'][k] * (p['I'][k] + x['ia'][k]) ** 2 / 2 + kap * e[k] * x['yt'][k]
            for k in range(p['n']))
    return W <= c


def rebuild(cert):
    net = cert['net']
    q = lambda L: [Q(F(a), F(b)) for a, b in L]
    pre = plant(net, (), q(cert['iota_pre']), F(0))
    if not cert['trip']:
        if F(cert['Omega']) or 'iota' in cert:
            raise ValueError("unexpected no-trip equilibrium")
        return pre, pre
    return pre, plant(net, tuple(cert['trip']), q(cert['iota']), F(cert['Omega']), pre)


def pair(z):
    return [str(z.real), str(z.imag)]


def claims(pre, p):
    # Bind the implemented controller and terminal matrices to the proposed witness.
    def terminal(P):
        return [[[int(z.real*2**64), int(z.imag*2**64)] for z in row] for row in P['Z']]
    return dict(Z_pre=terminal(pre), Z_post=terminal(p), setpoints=[pair(z) for z in p['cset']],
                controller=dict(law="spro", wf="0", mp=str(MP), alpha=str(ALPHA), R=str(RV),
                                kc=str(W0), n0=str(N0), rotation=[str(COS), str(SIN)]))


def check(cert):
    pre, p = rebuild(cert)
    kap, c, eps, th, lam, zeta = (F(cert[k]) for k in ('kappa', 'c', 'eps', 'theta', 'lam', 'zeta'))
    if not (0 < kap < 1 and c > 0 and 0 < eps < 1 and th > 0 and lam > 0 and 0 < zeta < 1
            and F(cert['gamma']) >= 0 and F(cert['t_clear']) >= 0 and min(p['I']) > 0):
        raise ValueError("invalid scalar domain")
    if any(cert[k] != v for k,v in claims(pre,p).items()):
        raise ValueError("model or setpoint mismatch")
    slack, PH, G, x = assemble(p, kap, c, eps, th, lam, zeta, m_bound(F(cert['gamma']), N0))
    dist = [up(ab2(a - b)) for a, b in zip(pre['E'], p['E'])]
    delta = [up(ab2(a - b)) for a, b in zip(pre['cset'], p['cset'])]
    mis = max(delta)
    # whole current ball inside the certified set at the nominal internal voltage?
    ball = sum((1 - kap) * p['tau'][k] * (p['I'][k] + x['ia'][k]) ** 2 / 2 for k in range(p['n']))
    t = F(cert['t_clear'])
    ride = t > 0 and ball < c and clearing(p, x, kap, c, dist, t, delta)
    # With pre-event coefficients held fixed, bound the residual supply on the sublevel.
    supply = sum(up(ab2(a-b))*x['r'][k]*(1+x['rho'][k])*(x['r'][k]*x['rho'][k]+kap*p['eta'][k]*x['yt'][k])
                 for k,(a,b) in enumerate(zip(pre['cset'],p['cset'])) if ab2(a-b))
    res = dict(rounded_kcl_below_1e_15=max(pre['kcl'], p['kcl']) < F(1, 10 ** 30),
               pre_interior=all(ab2(z) < I**2 for z,I in zip(pre['io'],pre['I'])),
               fixed_gain_tube=supply < lam*c, interior_equilibrium=min(I - a for I, a in zip(p['I'], x['ia'])) > 0, slack_positive=min(slack) > 0,
               coercive=posdef(realify(PH)), decrease_matrix=posdef(G),
               setpoint_mismatch_below_1e_8=mis < F(1, 10 ** 8), clearing_claim=ride or t == 0)
    return res, dict(tube_fraction=float(supply/(lam*c)), t_clear=float(t), whole_ball=ball < c, rho_min=float(min(x['rho'])), rho_max=float(max(x['rho'])), sat=float(max(a / I for a, I in zip(x['ia'], p['I']))))


def main():
    from multiprocessing import Pool
    with open(sys.argv[1]) as fh:
        certs = json.load(fh)['certificates']
    with Pool(10) as pool:
        ans = pool.map(check,certs,chunksize=1)
    failed = [(i,d) for i,(d,_) in enumerate(ans) if not all(d.values())]
    if not ans or failed:
        raise ValueError(f"certificate failure {failed}")
    print(json.dumps(dict(verified=len(ans),max_tube=max(m['tube_fraction'] for _,m in ans),
                          max_rho=max(m['rho_max'] for _,m in ans),
                          max_utilisation=max(m['sat'] for _,m in ans))))


if __name__=='__main__':
    main()
