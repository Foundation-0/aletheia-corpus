p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:70]}')
    s=s.replace(a,b)
rep("def rule(edges, sing=(), levels=34):","def rule(edges, sing=(), levels=20):")
rep("def fine_elastic(N=160):","def fine_elastic(N=128):")
rep("GRID = (8, 4, 24)","GRID = (6, 4, 16)")
# separate current scale js from the applied current j (needed for pulses that pass through zero)
rep("def residual(z, j, c, op, sk, old=None):\n","def residual(z, j, c, op, sk, old=None, js=None):\n")
rep('''    """Unknowns: L = ln(G/G_free) with dp/dx = G (1-x/a)^(1/n), J = wall current / j, E = excess
    current on the flat electrode / j, W = half-width, and the far-field potential constant."""
''','''    """Unknowns: L = ln(G/G_free) with dp/dx = G (1-x/a)^(1/n), J = wall current / js, E = excess
    current on the flat electrode / js, W = half-width, and the far-field potential constant.
    js is the current scale (the applied j itself when steady, the mean current for pulses)."""
    js = j if js is None else js
''')
a=s.index("    js = j if js is None else js"); b=s.index("def newton(z, j, c, op, sk")
blk=s[a:b]
blk=blk.replace("free_gradient(j, c)*np.exp(L)","free_gradient(js, c)*np.exp(L)").replace("c['D']*F/(RT*j*a)","c['D']*F/(RT*js*a)")
blk=blk.replace("stor = F/(VLI*j*old[1])","stor = F/(VLI*js*old[1])").replace("g = j*a/(math.pi*c['kappa'])/fs","g = js*a/(math.pi*c['kappa'])/fs")
blk=blk.replace("c['R_wall']*j*J/fs","c['R_wall']*js*J/fs").replace("c['R_surf']*j*(1 + E)/fs","c['R_surf']*(j + js*E)/fs")
blk=blk.replace("k0 = 2*c['i0']/j","k0 = 2*c['i0']/js").replace("1 + E - k0*np.sinh(df)","j/js + E - k0*np.sinh(df)")
blk=blk.replace("c['R_wall']*j/fs*eye","c['R_wall']*js/fs*eye").replace("c['R_surf']*j/fs*np.eye(M)","c['R_surf']*js/fs*np.eye(M)")
s=s[:a]+blk+s[b:]
rep("def newton(z, j, c, op, sk, old=None, itmax=40):","def newton(z, j, c, op, sk, old=None, js=None, itmax=40):")
rep("        R, A, aux = residual(z, j, c, op, sk, old)\n        nr = np.abs(R).max()\n        if not","        R, A, aux = residual(z, j, c, op, sk, old, js)\n        nr = np.abs(R).max()\n        if not")
rep("            return z + dz, residual(z + dz, j, c, op, sk, old)[2], np.abs(residual(z + dz, j, c, op, sk, old)[0]).max()","            R, _, aux = residual(z + dz, j, c, op, sk, old, js)\n            return z + dz, aux, np.abs(R).max()")
rep("def solve(j, c, grid=GRID, z0=None, old=None):\n    \"\"\"Steady state (or one implicit time step when old = (w_old, dt)).  Returns fields and K_I.\"\"\"","def solve(j, c, grid=GRID, z0=None):\n    \"\"\"Steady state.  Returns fields and K_I.\"\"\"")
rep('''            return pack(*newton(rescale(z0, j, c), j, c, op, sk, old), j, c, op, sk)
        except CheckError:
            if old is not None:
                raise
''','''            return pack(*newton(rescale(z0, j, c), j, c, op, sk), j, c, op, sk)
        except CheckError:
            pass
''')
# ---- everything after the stripping section
a=s.index("if __name__ == '__main__':")
s=s[:a]+'''# ----------------------------------------------------------------- pulsed plating
def pulse(c, jmean, period, duty, off=0.0, grid=(6, 2, 12), cycles=60, nstep=20, tol=1e-4):
    """Square wave marched to its periodic state with implicit Euler.  The wall stores volume elastically."""
    op, sk = ops(grid), skin_loads(c, op_ := ops(grid))
    on = (jmean - (1 - duty)*off)/duty
    dc = solve(jmean, c, grid)
    z, w = dc['z'][0].copy(), dc['w'].copy()
    n1 = max(4, round(nstep*duty)) if duty < 0.9 else nstep
    plan = [(on, duty*period/n1)]*n1 + [(off, (1 - duty)*period/nstep)]*nstep
    kv = math.sqrt(c['a'])*op_.kvec
    last = None
    for cyc in range(cycles):
        Ks, dep = [], 0.0
        for j, dt in plan:
            z, aux, _ = newton(z, j, c, op, sk, (w, dt), jmean)
            w = aux['w']
            Ks.append(float(kv @ (aux['p'] + aux['tc'])) - sk[1])
            dep += jmean*float(op.wq @ aux['J'])*dt
        now = (max(Ks), float(np.dot(Ks, [d for _, d in plan]))/period)
        if last is not None and abs(now[0]/last[0] - 1) < tol and abs(now[1]/last[1] - 1) < tol:
            break
        last = now
    return dict(period=period, duty=duty, off=off/10, jmean=jmean/10, jpeak=on/10, K_dc=dc['K'],
                K_peak=now[0], K_mean=now[1], cycles=cyc + 1)


# ----------------------------------------------------------------- minimum-tension residual stress
def hbar(tau):
    """2 tau h(s) for the unit edge crack, smooth in tau = sqrt(1-s):  K = sqrt(a) int_0^1 hbar sigma dtau."""
    el = fine_elastic(48)
    _, w = gl01(48)
    return leg_vander(np.atleast_1d(tau), 48) @ (np.linalg.inv(leg_vander(el.tau, 48)) @ (el.kvec/w))


def demand(c, j, a, KR):
    """Shielding needed so that the pressure ceiling at current j cannot reach KR in a flaw of depth a."""
    m0, m1 = moments()
    head = c['sigma'] + F/VLI*(eta_bv(j, c) + c['R_surf']*j)
    return np.sqrt(a)*(m0*head + m1*F/VLI*j*a/c['kappa']) - KR


def load_line_skin(c, j, d, KR=None, m=80):
    """Least-impulse compression that keeps every flaw up to depth d below KR at current j.
    Solves  int_0^a h(x,a) s(x) dx = demand(a)  for a* <= a <= d with s = 0 above a*.
    Also returns the dual measure whose positivity certifies optimality."""
    KR = c['KIc'] if KR is None else KR
    if demand(c, j, d, KR) <= 0:
        return dict(x=np.array([0.0, d]), s=np.zeros(2), impulse=0.0, onset=d, dual_min=0.0, dual_gap=0.0, d=d)
    lo, hi = 0.0, d
    for _ in range(100):
        mid = 0.5*(lo + hi)
        lo, hi = (mid, hi) if demand(c, j, mid, KR) < 0 else (lo, mid)
    x = lo + (d - lo)*(np.arange(m + 1)/m)**1.5
    A = shield_matrix(x)
    s = np.zeros(m + 1)
    b = demand(c, j, x[1:], KR)
    s[1:] = np.linalg.solve(A[:, 1:], b)
    W = np.zeros(m + 1)                            # trapezoid = exact impulse of the piecewise-linear skin
    W[1:] += 0.5*np.diff(x)
    W[:-1] += 0.5*np.diff(x)
    mu = np.linalg.solve(A[:, 1:].T, W[1:])
    S = float(W @ s)
    return dict(x=x, s=s, impulse=S, onset=lo, dual_min=float(mu.min()/mu.max()), dual_gap=float(mu @ b/S - 1), d=d)


def shield_matrix(x):
    """K at crack depths x[1:] from hat functions on the knots x."""
    m = len(x) - 1
    q, w = gl01(8)
    A = np.zeros((m, m + 1))
    for i in range(1, m + 1):
        a = x[i]
        t = np.sqrt(np.maximum(1 - x[:i + 1]/a, 0))          # decreasing
        lo, hi = t[1:], t[:-1]
        tt = lo[:, None] + (hi - lo)[:, None]*q
        ww = (hi - lo)[:, None]*w*hbar(tt.ravel()).reshape(tt.shape)*math.sqrt(a)
        lam = (a*(1 - tt*tt) - x[:i, None])/np.diff(x[:i + 1])[:, None]
        A[i - 1, :i] += (ww*(1 - lam)).sum(1)
        A[i - 1, 1:i + 1] += (ww*lam).sum(1)
    return A


def skin_fn(k):
    return lambda x: np.interp(x, k['x'], k['s'], left=0.0, right=0.0)


def step_fn(level, d):
    return lambda x: np.where(np.asarray(x) <= d*(1 + 1e-12), level, 0.0)


def balance(impulse, d, H):
    """Interior tension that balances two identical skins in a plate of thickness H."""
    return 2*impulse/(H - 2*d)


'''+s[a:]
s=s.replace("    op, sk = ops(grid), skin_loads(c, op_ := ops(grid))\n","    op = ops(grid)\n    sk = skin_loads(c, op)\n").replace("op_.kvec","op.kvec")
open(p,'w').write(s)
