import re
p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit(f'pattern count {s.count(a)}: {a[:60]}')
    s=s.replace(a,b)
rep('''class CheckError(RuntimeError):
    pass
''','''class CheckError(RuntimeError):
    last = None          # last Newton iterate, when there is one
''')
rep('''    raise CheckError(f'Newton did not converge, residual {nr:.2e}')
''','''    err = CheckError(f'Newton did not converge, residual {nr:.2e}')
    err.last = z
    raise err
''')
rep('''def rescale(z0, j, c):''','''def newton_any(z, j, c, op, sk):
    """Newton in ln(gradient), then in the signed gradient.  Where a flaw is blocked the wall current is
    zero to within discretisation error, and the tiny flow there may come out with either sign."""
    N = op.N
    try:
        return newton(z, j, c, op, sk)
    except CheckError as err:
        if err.last is None or not np.isfinite(err.last).all():
            raise
        z = err.last.copy()
    z[:N] = np.exp(np.clip(z[:N], -80, 3))
    z, aux, nr = newton(z, j, c, op, sk, signed=True)
    z[:N] = np.log(np.maximum(z[:N], 1e-30))       # kept only as a starting guess for the next current
    return z, aux, nr


def rescale(z0, j, c):''')
rep('''            return pack(*newton(rescale(z0, j, c), j, c, op, sk), j, c, op, sk)''','''            return pack(*newton_any(rescale(z0, j, c), j, c, op, sk), j, c, op, sk)''')
rep('''        return pack(*newton(start(j, c, op), j, c, op, sk), j, c, op, sk)''','''        return pack(*newton_any(start(j, c, op), j, c, op, sk), j, c, op, sk)''')
rep('''            z, aux, nr = newton(guess, j, base, op, sk)
            prev''','''            z, aux, nr = newton_any(guess, j, base, op, sk)
            prev''')
open(p,'w').write(s)
