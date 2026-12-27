p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep('''    free = math.log(0.5)/NCR
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa'])/free_gradient(j, c))
    z[:N] = min(free, cap)
    z[N:N + M] = -0.5*op.wq.sum()/op.wf.sum()*(free < cap)
''','''    fg = free_gradient(j, c)
    lin = c['D']*F/(RG*c['T']*j*c['a'])*fg*c['w0']*op.tlin
    lo, hi = np.full(N, -80.0), np.zeros(N)
    for _ in range(60):                            # gradient that carries half of the applied flux
        mid = 0.5*(lo + hi)
        up = np.exp(NCR*mid) + lin*np.exp(mid) < 0.5
        lo, hi = np.where(up, mid, lo), np.where(up, hi, mid)
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa'])/fg)
    z[:N] = np.minimum(lo, cap)
''')
open(p,'w').write(s)
