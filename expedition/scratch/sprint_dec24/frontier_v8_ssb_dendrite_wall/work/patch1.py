import re
p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
a=s.index("def residual(z, j, c, op, sk"); b=s.index("def pack(z, aux, nr")
new='''def residual(z, j, c, op, sk, old=None, jac=True):
    """Unknowns: L = ln(dp/dx), E = flat-electrode excess current, W = half-width, potential constant.
    The flux follows from L, so a blocked flaw (flux near zero) stays well conditioned."""
    N, M = op.N, op.M
    L, E, W, cc = z[:N], z[N:N + M], z[N + M:2*N + M], z[-1]
    a, B = c['a'], 3**((NCR + 1)/2)*c['A']
    RT, ws, fs = RG*c['T'], 1e-8, RG*c['T']/F
    w, grad = W*ws, np.exp(L)
    sp, dsp = softplus((w - WMIN)/DELTA)
    we = WMIN + DELTA*sp
    qh = np.exp(NCR*L + (NCR + 2)*np.log(we) - math.log((NCR + 2)*(VLI/F)*j*a/B))
    J = op.dq @ qh
    stor = 0.0 if old is None else F/(VLI*j*old[1])
    if old is not None:
        J = J + stor*(w - old[0])
    p = c['sigma'] + a*(op.P @ grad)
    g = j*a/(math.pi*c['kappa'])/fs
    phiw = cc + j*a*op.s/c['kappa']/fs + g*(op.WW @ J + op.WF @ E)
    phif = cc + g*(op.FW @ J + op.FF @ E)
    r1 = phiw - VLI*p/RT - 2*np.arcsinh(j*J/(2*c['i0'])) - c['R_wall']*j*J/fs
    r2 = phif - VLI*c['sigma']/RT - 2*np.arcsinh(j*(1 + E)/(2*c['i0'])) - c['R_surf']*j*(1 + E)/fs
    r3 = op.wq @ J + op.wf @ E
    kc = 40*c['Ep']/a
    tp, dtp = softplus((WMIN - w)/DELTA)
    tc = kc*DELTA*tp
    r4 = W - c['w0']/ws - (a/c['Ep']/ws)*(op.U @ (p + tc)) + sk[0]/ws
    R = np.concatenate([r1, r2, [r3], r4])
    aux = dict(phiw=phiw*fs, phif=phif*fs, we=we, qh=qh, tc=tc, p=p, w=w, J=J, E=E, cc=cc*fs)
    if not jac:
        return R, None, aux
    n = 2*N + M + 1
    A = np.zeros((n, n))
    iL, iE, iW = slice(0, N), slice(N, N + M), slice(N + M, 2*N + M)
    q1, q2, q4 = slice(0, N), slice(N, N + M), slice(N + M + 1, n)
    bw = j/c['i0']/np.sqrt(1 + (j*J/(2*c['i0']))**2) + c['R_wall']*j/fs
    bf = j/c['i0']/np.sqrt(1 + (j*(1 + E)/(2*c['i0']))**2) + c['R_surf']*j/fs
    JL = op.dq*(NCR*qh)
    JW = op.dq*((NCR + 2)*qh/we*dsp*ws) + stor*ws*np.eye(N)
    pL = a*op.P*grad
    H = g*op.WW - np.diag(bw)
    A[q1, iL], A[q1, iW], A[q1, iE], A[q1, -1] = H @ JL - VLI/RT*pL, H @ JW, g*op.WF, 1
    A[q2, iL], A[q2, iW], A[q2, iE], A[q2, -1] = g*op.FW @ JL, g*op.FW @ JW, g*op.FF - np.diag(bf), 1
    A[N + M, iL], A[N + M, iW], A[N + M, iE] = op.wq @ JL, op.wq @ JW, op.wf
    A[q4, iL] = -(a/c['Ep']/ws)*op.U @ pL
    A[q4, iW] = np.eye(N) + (a/c['Ep'])*op.U*(kc*dtp)
    return R, A, aux


def newton(z, j, c, op, sk, old=None, tol=1e-10, itmax=120):
    N, M = op.N, op.M
    R, A, aux = residual(z, j, c, op, sk, old)
    nr = np.abs(R).max()
    for it in range(itmax):
        if nr < tol:
            return z, aux, nr
        dz = np.linalg.solve(A, -R)
        lam = min(1.0, 1.0/max(np.abs(dz[:N]).max(), 1e-30), 4.0/max(np.abs(dz[N + M:2*N + M]).max(), 1e-30))
        best = None
        for _ in range(12):
            zt = z + lam*dz
            with np.errstate(over='ignore', invalid='ignore'):
                Rt, At, at = residual(zt, j, c, op, sk, old)
            nt = np.abs(Rt).max()
            if np.isfinite(nt) and nt < (1 - 0.1*lam)*nr:
                best = (zt, Rt, At, at, nt)
                break
            lam *= 0.5
        if best is None:
            if nr < 1e-8:
                return z, aux, nr
            raise CheckError(f'Newton stalled at residual {nr:.2e}')
        z, R, A, aux, nr = best
    raise CheckError(f'Newton did not converge, residual {nr:.2e}')


def start(j, c, op):
    """Gradient guess: the smaller of the free-flow value and the electrochemical ceiling."""
    N, M = op.N, op.M
    B = 3**((NCR + 1)/2)*c['A']
    z = np.zeros(2*N + M + 1)
    free = (math.log((NCR + 2)*(VLI/F)*j*c['a']/B*0.5) - (NCR + 2)*math.log(max(c['w0'], WMIN)))/NCR
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa']))
    z[:N] = min(free, cap)
    z[N:N + M] = -0.5*op.wq.sum()/op.wf.sum()*(free < cap)
    z[N + M:2*N + M] = c['w0']/1e-8
    z[-1] = (VLI*c['sigma']/F + eta_bv(j, c) + c['R_surf']*j)*F/(RG*c['T'])
    return z


def solve(j, c, N=32, M=28, z0=None, old=None):
    """Steady state (or one implicit time step when old = (w_old, dt)).  Returns fields and K_I."""
    op = ops(N, M)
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
    # continuation in flaw width, from wide open down to the real flaw
    base, z, prev = dict(c), None, None
    todo = [max(4*c['w0'], 0.05*c['a']) + max(0.0, float(sk[0].max())), c['w0']]
    for _ in range(80):
        base['w0'] = todo[0]
        guess = start(j, base, op) if z is None else z.copy()
        if z is not None:
            guess[N + M:2*N + M] = np.maximum(guess[N + M:2*N + M] + (todo[0] - prev)/1e-8, 0.05)
        try:
            z, aux, nr = newton(guess, j, base, op, sk)
            prev = todo.pop(0)
            if not todo:
                return pack(z, aux, nr, j, c, op, sk)
        except CheckError:
            todo.insert(0, 2*todo[0] if prev is None else math.sqrt(prev*todo[0]))
    raise CheckError('continuation failed')


'''
s=s[:a]+new+s[b:]
s=s.replace("        self.Ihat = self.I/(t*t)[:, None]\n","        self.dq = np.linalg.inv(self.I/(t*t)[:, None])   # q/(1-s) at nodes -> source at nodes\n")
open(p,'w').write(s)
