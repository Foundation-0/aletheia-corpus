p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit(f'pattern count {s.count(a)}: {a[:70]}')
    s=s.replace(a,b)
rep('''    """Piecewise-linear compression (positive = compressive) on knots x, zero outside them."""

    def __init__(self, x, s):
        self.x, self.s = np.asarray(x, float), np.asarray(s, float)
''','''    """Piecewise-linear compression (positive = compressive) on knots x.  Below the last knot the stress
    is -tension, the interior pull that balances two such skins in a plate of thickness H."""

    def __init__(self, x, s, H=None):
        self.x, self.s = np.asarray(x, float), np.asarray(s, float)
''')
rep('''        self._K = {}

    def __call__(self, y):
        return np.interp(y, self.x, self.s, left=0.0, right=0.0)
''','''        self.tension = 0.0 if H is None else balance(self.impulse, self.x[-1], H)
        self._K = {}

    def __call__(self, y):
        return np.where(np.asarray(y) > self.x[-1], -self.tension, np.interp(y, self.x, self.s))
''')
rep('''    return Skin([0.0, d, d*(1 + 1e-9)], [level, level, 0.0])
''','''    return Skin([0.0, d], [level, level], HPLATE)
''')
rep('''    return dict(skin=Skin(x, s), x=x,''','''    return dict(skin=Skin(x, s, HPLATE), x=x,''')
rep('''def step_skin(level, d):''','''HPLATE = 500e-6             # plate thickness used for the balancing tension


def step_skin(level, d):''')
rep('''HPLATE = 500e-6
TREF''','''TREF''')
rep('''    return dict(ccd=fin(j/10), charge=abs(r['charge']), farfield=abs(r['farfield']), residual=float(r['residual']),
                ceiling=float((r['p']/line).max()))''','''    w = r['w'][np.argsort(r['x'])]                  # widening: largest rise of the width with depth, relative
    return dict(ccd=fin(j/10), charge=abs(r['charge']), farfield=float(abs(r['farfield'])), residual=float(r['residual']),
                ceiling=float((r['p']/line).max()), widening=float((w - np.minimum.accumulate(w)).max()/w.max()))''')
rep('''        rows.append(dict(se=se, uniform=k == 2, a=a*1e6, w0=c['w0']*1e9, harden=c['harden'],''','''        rows.append(dict(se=se, uniform=k == 2, a=a*1e6, w0=c['w0']*1e9, harden=c['harden'], T=c['T'], sigma=c['sigma']/1e6,''')
rep('''    for r in res['flaw'] + [dict(x['coupled_x10'], floor=0) for x in res['joint']]:''','''    for r in res['flaw'] + [dict(x[k], floor=x['joint']) for x in res['joint'] for k in ('coupled_x10', 'coupled_x1')]:''')
rep('''                            tension_500um=balance(k['impulse'], DEPTH, 500e-6)/1e6,''','''                            tension_500um=k['skin'].tension/1e6,''')
open(p,'w').write(s)
