p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
# ---- operators
a=s.index("class Ops:"); b=s.index("# ----------------------------------------------------------------- residual-stress skin")
new='''def rule(edges, sing=(), levels=34):
    """Quadrature on [0,1] split at the panel edges and graded toward nearby singular points."""
    x, w = _panel()
    X, W = _panel(24)
    xs, ws = [], []
    for lo, hi in zip(edges[:-1], edges[1:]):
        h = hi - lo
        near = [q for q in sing if lo - h < q < hi + h]
        if near:
            y, v = graded([(q - lo)/h for q in near], levels)
        else:
            y, v = X, W
        xs.append(lo + h*y)
        ws.append(h*v)
    return np.concatenate(xs), np.concatenate(ws)


class Panels:
    """Gauss-Legendre nodes on each panel, with the piecewise nodal (cardinal) basis."""

    def __init__(self, edges, n):
        self.edges, self.n = np.asarray(edges, float), n
        y, w = gl01(n)
        self.inv = np.linalg.inv(leg_vander(y, n))
        h = np.diff(self.edges)
        self.x = (self.edges[:-1, None] + h[:, None]*y).ravel()
        self.w = (h[:, None]*w).ravel()
        self.size = len(self.x)

    def card(self, y):
        y = np.atleast_1d(y)
        k = np.clip(np.searchsorted(self.edges, y, side='right') - 1, 0, len(self.edges) - 2)
        z = (y - self.edges[k])/(self.edges[k + 1] - self.edges[k])
        out = np.zeros((len(y), self.size))
        col = k[:, None]*self.n + np.arange(self.n)
        np.put_along_axis(out, col, leg_vander(z, self.n) @ self.inv, 1)
        return out


class Elastic:
    """Edge crack under face traction on one global Legendre grid in tau (unit length, unit modulus)."""

    def __init__(self, N):
        t, _ = gl01(N)
        self.N, self.tau, self.s = N, t, 1 - t*t
        y, w = graded([], 40)
        V, ty = leg_vander(y, N), 1 - y*y
        A = np.empty((N, N))
        for i, x in enumerate(self.s):
            cauchy = (legq(N, 2*t[i] - 1) - legq(N, -2*t[i] - 1))/t[i]
            k = -1/(ty + x) + 6*x/(ty + x)**2 - 4*x*x/(ty + x)**3
            A[i] = (cauchy + (V*(w*k)[:, None]).sum(0))/(2*math.pi)
        self.D = np.linalg.inv(A)                  # traction at nodes -> Legendre coefficients of du/dtau
        self.kvec = math.sqrt(2*math.pi)/4*((-1.0)**np.arange(N) @ self.D)     # K = sqrt(a) kvec.p

    def tip(self, tt):
        """int_0^tt P_m(2y-1) dy for each m, so that u(tt) = (a/E') tip(tt) D p."""
        z = 2*np.asarray(tt) - 1
        P = npleg.legvander(z, self.N)
        out = np.empty((len(z), self.N))
        out[:, 0] = 0.5*(z + 1)
        for m in range(1, self.N):
            out[:, m] = 0.5*(P[:, m + 1] - P[:, m - 1])/(2*m + 1)
        return out


@lru_cache(None)
def fine_elastic(N=160):
    return Elastic(N)


TIP = (0.0, 0.15, 0.5, 0.8)


def wall_edges(depth):
    """Panel edges in tau: graded toward the mouth (tau = 1) down to 0.2*8^-depth."""
    return TIP + tuple(1 - 0.2*8.0**-k for k in range(1, depth + 1)) + (1.0,)


class Ops:
    """Dimensionless operators for a unit crack.  They depend on the grid only."""

    def __init__(self, n, depth, M, ell=4.0):
        g = Panels(wall_edges(depth), n)
        fl = Panels((0.0, 0.02, 0.15, 0.5, 1.0), max(M//4, 4))
        self.N, self.M, self.grid = g.size, fl.size, g
        t, v = g.x, fl.x
        self.tau, self.s = t, 1 - t*t
        self.sf = ell*v/(1 - v)
        jac = ell/(1 - v)**2
        self.wq, self.wf = g.w*2*t, fl.w*jac
        el = fine_elastic()
        to_fine = g.card(el.tau)
        self.kvec = el.kvec @ to_fine
        self.U = el.tip(t) @ el.D @ to_fine
        # flow: source -> flux, gradient -> pressure
        N, M = self.N, self.M
        I, P = np.empty((N, N)), np.empty((N, N))
        y, w = rule(g.edges, [0.0])
        full = (w*2*y**(1 + 2/NCR)) @ g.card(y)
        for i in range(N):
            e = np.r_[g.edges[g.edges < t[i]], t[i]]
            y, w = rule(e, [0.0])
            Cy = g.card(y)
            I[i] = (w*2*y) @ Cy
            P[i] = full - (w*2*y**(1 + 2/NCR)) @ Cy
        # gradient unknown is G = g/(1-s)^(1/n), so the tip power is carried by the weight
        self.P = P
        self.tpow = t**(2/NCR)
        self.dq = np.linalg.inv(I/(t*t)[:, None])   # q/(1-s) at nodes -> source at nodes
        # logarithmic potentials
        self.WW, self.FW = np.empty((N, N)), np.empty((M, N))
        self.WF, self.FF = np.empty((N, M)), np.empty((M, M))
        for i in range(N):
            y, w = rule(g.edges, [t[i], 0.0, 1.0])
            self.WW[i] = (w*2*y*np.log(np.abs(y - t[i])*(y + t[i])*(2 - y*y - t[i]**2))) @ g.card(y)
        y, w = rule(g.edges, [1.0])
        Cy, sy = g.card(y), 1 - y*y
        for k in range(M):
            self.FW[k] = (w*2*y*np.log(sy**2 + self.sf[k]**2)) @ Cy
        y, w = rule(fl.edges, [0.0, 1.0])
        Cy, r = fl.card(y), ell*y/(1 - y)
        for i in range(N):
            self.WF[i] = (w*np.log((r*r + self.s[i]**2)/(r*r + 1))) @ Cy
        self.far = ((w*np.log(r*r + 1)) @ Cy)*jac
        for k in range(M):
            y, w = rule(fl.edges, [v[k], 0.0, 1.0])
            r = ell*y/(1 - y)
            self.FF[k] = (w*np.log(np.abs(r - self.sf[k])*(r + self.sf[k])/(r*r + 1))) @ fl.card(y)
        self.WF *= jac
        self.FF *= jac


GRID = (8, 4, 24)           # nodes per panel, mouth levels, flat-electrode nodes


@lru_cache(None)
def ops(grid=GRID):
    return Ops(*grid)


'''
s=s[:a]+new+s[b:]
# ---- skin loads
a=s.index("def skin_loads("); b=s.index("# ----------------------------------------------------------------- coupled Newton solve")
s=s[:a]+'''def skin_loads(c, op):
    """Closure and stress intensity of the skin alone, on the fine elastic grid (profiles may have kinks)."""
    if c['skin'] is None:
        return np.zeros(op.N), 0.0
    el = fine_elastic()
    prof = c['skin'](c['a']*el.s)
    return c['a']/c['Ep']*(el.tip(op.tau) @ (el.D @ prof)), math.sqrt(c['a'])*float(el.kvec @ prof)


'''+s[b:]
s=s.replace('''    """Unknowns: L = ln(dp/dx), E = flat-electrode excess current, W = half-width, potential constant.
    The flux follows from L, so a blocked flaw (flux near zero) stays well conditioned."""''','''    """Unknowns: L = ln(G) with dp/dx = G (1-x/a)^(1/n), E = flat-electrode excess current,
    W = half-width, and the far-field potential constant.  The flux follows from L, so a blocked
    flaw (flux near zero) stays well conditioned."""''')
# fallback continuation in creep constant
a=s.index("def solve(j, c, N=32"); b=s.index("def pack(z, aux, nr")
s=s[:a]+'''def solve(j, c, grid=GRID, z0=None, old=None):
    """Steady state (or one implicit time step when old = (w_old, dt)).  Returns fields and K_I."""
    op = ops(grid)
    sk = skin_loads(c, op)
    if z0 is not None:
        try:
            return pack(*newton(z0.copy(), j, c, op, sk, old), j, c, op, sk)
        except CheckError:
            if old is not None:
                raise
    try:
        return pack(*newton(start(j, c, op), j, c, op, sk), j, c, op, sk)
    except CheckError:
        pass
    # continuation in the creep constant, from freely flowing lithium down to the real value
    base, z, prev = dict(c), None, None
    todo = [c['A']*1e4, c['A']]
    for _ in range(120):
        base['A'] = todo[0]
        guess = start(j, base, op) if z is None else z
        try:
            z, aux, nr = newton(guess.copy(), j, base, op, sk)
            prev = todo.pop(0)
            if not todo:
                return pack(z, aux, nr, j, c, op, sk)
        except CheckError:
            todo.insert(0, 1e3*todo[0] if prev is None else math.sqrt(prev*todo[0]))
    raise CheckError('continuation failed')


'''+s[b:]
s=s.replace("def ccd(c, N=32, M=28, KR=None, jmax=JMAX, rtol=1e-7):","def ccd(c, grid=GRID, KR=None, jmax=JMAX, rtol=1e-7):").replace("r = solve(j, c, N, M, z)","r = solve(j, c, grid, z)")
s=s.replace('''    k = fine_elastic(160)['kvec']
    prof = 0.0 if c['skin'] is None else c['skin'](c['a']*fine_elastic(160)['s'])
    return math.sqrt(c['a'])*float(k @ (c['sigma'] - prof + np.zeros(160)))''','''    el = fine_elastic()
    prof = 0.0 if c['skin'] is None else c['skin'](c['a']*el.s)
    return math.sqrt(c['a'])*float(el.kvec @ (c['sigma'] - prof + np.zeros(el.N)))''')
s=s.replace('''    f = fine_elastic(160)
    return float(f['kvec'].sum()), float(f['kvec'] @ f['s'])''','''    el = fine_elastic()
    return float(el.kvec.sum()), float(el.kvec @ el.s)''')
s=s.replace("w, grad = W*ws, np.exp(L)","w, grad = W*ws, np.exp(L)     # grad is G")
open(p,'w').write(s)
t=open('work/t2.py').read()
t=t.replace("for N,M in ((16,16),(24,20),(32,28),(48,40),(64,56)):","for N in ((6,4,16),(8,4,24),(12,4,32),(16,4,48),(8,6,24),(12,6,32)):").replace("S.ccd(c,N,M)","S.ccd(c,N)")
t=t.replace("[[0,8,16,24,31]]","[::12]").replace("for h in (1,30):","for h in (1,10):")
open('work/t2.py','w').write(t)
