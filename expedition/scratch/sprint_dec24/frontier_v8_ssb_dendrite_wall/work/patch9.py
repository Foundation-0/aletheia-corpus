p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
a=s.index("def residual(z, j, c, op, sk"); b=s.index("def newton(z, j, c, op, sk")
s=s[:a]+'''def residual(z, j, c, op, sk, old=None):
    """Unknowns: L = ln(G/G_free) with dp/dx = G (1-x/a)^(1/n), J = wall current / j, E = excess
    current on the flat electrode / j, W = half-width, and the far-field potential constant."""
    N, M = op.N, op.M
    L, J, E, W, cc = z[:N], z[N:2*N], z[2*N:2*N + M], z[2*N + M:3*N + M], z[-1]
    a = c['a']
    RT, ws, fs = RG*c['T'], 1e-8, RG*c['T']/F
    w, grad = W*ws, free_gradient(j, c)*np.exp(L)     # grad is G
    sp, dsp = softplus((w - WMIN)/DELTA)
    we = WMIN + DELTA*sp
    # volume flux over (V/F) j a (1-s): creep plus self-diffusion
    e1 = np.exp(NCR*L + (NCR + 2)*np.log(we/c['w0']))
    e2 = c['D']*F/(RT*j*a)*grad*we*op.tlin
    p = c['sigma'] + a*(op.P @ grad)
    src, stor = J, 0.0
    if old is not None:
        stor = F/(VLI*j*old[1])
        src = J - stor*(w - old[0])
    g = j*a/(math.pi*c['kappa'])/fs
    phiw = cc + j*a*op.s/c['kappa']/fs + g*(op.WW @ J + op.WF @ E)
    phif = cc + g*(op.FW @ J + op.FF @ E)
    dw = 0.5*(phiw - VLI*p/RT - c['R_wall']*j*J/fs)
    df = 0.5*(phif - VLI*c['sigma']/RT - c['R_surf']*j*(1 + E)/fs)
    k0 = 2*c['i0']/j
    kc = 40*c['Ep']/a
    tp, dtp = softplus((WMIN - w)/DELTA)
    tc = kc*DELTA*tp
    R = np.concatenate([op.Ihat @ src - e1 - e2, J - k0*np.sinh(dw), 1 + E - k0*np.sinh(df),
                        W - c['w0']/ws - (a/c['Ep']/ws)*(op.U @ (p + tc)) + sk[0]/ws,
                        [op.wq @ J + op.wf @ E]])
    aux = dict(phiw=phiw*fs, phif=phif*fs, we=we, qh=e1 + e2, tc=tc, p=p, w=w, J=J, E=E, cc=cc*fs)
    n = 3*N + M + 1
    A = np.zeros((n, n))
    iL, iJ, iE, iW = slice(0, N), slice(N, 2*N), slice(2*N, 2*N + M), slice(2*N + M, 3*N + M)
    eye = np.eye(N)
    A[iL, iJ] = op.Ihat
    A[iL, iL] = -np.diag(NCR*e1 + e2)
    A[iL, iW] = -np.diag(((NCR + 2)*e1 + e2)/we*dsp*ws) - stor*ws*op.Ihat
    hw, hf = 0.5*k0*np.cosh(dw), 0.5*k0*np.cosh(df)
    pL = a*op.P*grad
    A[iJ, iJ] = eye - hw[:, None]*(g*op.WW - c['R_wall']*j/fs*eye)
    A[iJ, iE] = -hw[:, None]*(g*op.WF)
    A[iJ, iL] = hw[:, None]*(VLI/RT*pL)
    A[iJ, -1] = -hw
    A[iE, iJ] = -hf[:, None]*(g*op.FW)
    A[iE, iE] = np.eye(M) - hf[:, None]*(g*op.FF - c['R_surf']*j/fs*np.eye(M))
    A[iE, -1] = -hf
    A[iW, iL] = -(a/c['Ep']/ws)*op.U @ pL
    A[iW, iW] = eye + (a/c['Ep'])*op.U*(kc*dtp)
    A[-1, iJ], A[-1, iE] = op.wq, op.wf
    return R, A, aux


'''+s[b:]
a=s.index("def newton(z, j, c, op, sk"); b=s.index("def solve(j, c, grid=GRID")
s=s[:a]+'''def newton(z, j, c, op, sk, old=None, itmax=40):
    """Newton with capped steps.  Blocked flaws need a non-monotone path, so the residual may rise."""
    N, M = op.N, op.M
    for it in range(itmax):
        R, A, aux = residual(z, j, c, op, sk, old)
        nr = np.abs(R).max()
        if not np.isfinite(nr):
            break
        dz = np.linalg.solve(A, -R)
        size = max(np.abs(dz[:2*N]).max(), np.abs(dz[2*N + M:]).max())
        if nr < 1e-8 and size < 1e-8:
            return z + dz, residual(z + dz, j, c, op, sk, old)[2], np.abs(residual(z + dz, j, c, op, sk, old)[0]).max()
        z = z + dz*min(1.0, 1.5/max(np.abs(dz[:N]).max(), 1e-30), 6.0/max(np.abs(dz[2*N + M:3*N + M]).max(), 1e-30))
    raise CheckError(f'Newton did not converge, residual {nr:.2e}')


def start(j, c, op):
    """Gradient guess: the smaller of the value that carries half the flux and the electrochemical ceiling."""
    N, M = op.N, op.M
    fg = free_gradient(j, c)
    lin = c['D']*F/(RG*c['T']*j*c['a'])*fg*c['w0']*op.tlin
    lo, hi = np.full(N, -80.0), np.zeros(N)
    for _ in range(60):
        mid = 0.5*(lo + hi)
        up = np.exp(NCR*mid) + lin*np.exp(mid) < 0.5
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa'])/fg)
    L = np.minimum(lo, cap)
    J = np.minimum(0.5, np.exp(NCR*L) + lin*np.exp(L))
    far = VLI*c['sigma']/F + eta_bv(j, c) + c['R_surf']*j
    return np.concatenate([L, J, np.full(M, -float(op.wq @ J)/op.wf.sum()), np.full(N, c['w0']/1e-8),
                           [far*F/(RG*c['T'])]])


def rescale(z0, j, c):
    """Carry the physical gradient of a previous solution (z, scale, N) over to the new scale."""
    z = z0[0].copy()
    z[:z0[2]] += math.log(z0[1]/free_gradient(j, c))
    return z


'''+s[b:]
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep("        self.dq = np.linalg.inv(I/(t*t)[:, None])   # q/(1-s) at nodes -> source at nodes\n","        self.Ihat = I/(t*t)[:, None]                # source at nodes -> flux/(1-s) at nodes\n")
open(p,'w').write(s)
