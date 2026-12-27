p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep("w, grad = W*ws, np.exp(L)     # grad is G","w, grad = W*ws, free_gradient(j, c)*np.exp(L)     # grad is G")
rep("    a, B = c['a'], 3**((NCR + 1)/2)*c['A']\n    RT,","    a = c['a']\n    RT,")
rep("qh = np.exp(NCR*L + (NCR + 2)*np.log(we) - math.log((NCR + 2)*(VLI/F)*j*a/B))","qh = np.exp(NCR*L + (NCR + 2)*np.log(we/c['w0']))")
rep('''    """Unknowns: L = ln(G) with dp/dx = G (1-x/a)^(1/n),''','''    """Unknowns: L = ln(G/G_free) with dp/dx = G (1-x/a)^(1/n),''')
rep("def residual(z, j, c, op, sk",'''def free_gradient(j, c):
    """Gradient scale for a rigid flaw that takes the full current density j on both walls."""
    B = 3**((NCR + 1)/2)*c['A']
    return math.exp((math.log((NCR + 2)*(VLI/F)*j*c['a']/B) - (NCR + 2)*math.log(c['w0']))/NCR)


def residual(z, j, c, op, sk''')
rep('''    B = 3**((NCR + 1)/2)*c['A']
    z = np.zeros(2*N + M + 1)
    free = (math.log((NCR + 2)*(VLI/F)*j*c['a']/B*0.5) - (NCR + 2)*math.log(max(c['w0'], WMIN)))/NCR
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa']))
''','''    z = np.zeros(2*N + M + 1)
    free = math.log(0.5)/NCR
    cap = math.log(F/VLI*(eta_bv(j, c)/c['a'] + j/c['kappa'])/free_gradient(j, c))
''')
rep('''        dz = np.linalg.solve(A, -R)
        lam''','''        dz = np.linalg.solve(A, -R)
        if nr < 1e-6 and max(np.abs(dz[:N]).max(), np.abs(dz[N + M:]).max()) < 1e-10:
            return z, aux, nr                      # step at rounding level
        lam''')
# warm starts and continuation must carry the physical gradient, not the scaled one
rep('''            return pack(*newton(z0.copy(), j, c, op, sk, old), j, c, op, sk)''','''            return pack(*newton(rescale(z0, j, c), j, c, op, sk, old), j, c, op, sk)''')
rep('''        guess = start(j, base, op) if z is None else z
        try:
            z, aux, nr = newton(guess.copy(), j, base, op, sk)''','''        guess = start(j, base, op) if z is None else rescale((z, free_gradient(j, dict(c, A=prev))), j, base)
        try:
            z, aux, nr = newton(guess, j, base, op, sk)''')
rep('''def solve(j, c, grid=GRID''','''def rescale(z0, j, c):
    z, g = z0[0].copy(), z0[1]
    z[:(len(z) - 1 - 0)] = z[:len(z) - 1]
    return z, g


def solve(j, c, grid=GRID''')
s=s.replace('''def rescale(z0, j, c):
    z, g = z0[0].copy(), z0[1]
    z[:(len(z) - 1 - 0)] = z[:len(z) - 1]
    return z, g
''','''def rescale(z0, j, c):
    """Carry the physical gradient of a previous solution (z, scale, N) over to the new scale."""
    z = z0[0].copy()
    z[:z0[2]] += math.log(z0[1]/free_gradient(j, c))
    return z
''')
rep("rescale((z, free_gradient(j, dict(c, A=prev))), j, base)","rescale((z, free_gradient(j, dict(c, A=prev)), op.N), j, base)")
rep("return dict(z=z, j=j,","return dict(z=(z, free_gradient(j, c), op.N), j=j,")
open(p,'w').write(s)
