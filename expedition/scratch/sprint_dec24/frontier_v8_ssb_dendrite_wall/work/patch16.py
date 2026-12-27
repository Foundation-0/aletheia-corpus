p='deliverable/independent_verifier.py'; s=open(p).read()
def rep(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit(f'pattern count {s.count(a)}: {a[:70]}')
    s=s.replace(a,b)
rep('''  elasticity   Gauss-Chebyshev quadrature of the edge-crack integral equation (the solver uses Legendre products)
''','''  elasticity   Gauss-Chebyshev quadrature of the edge-crack integral equation, and Rice's weight function from
               the opening under uniform load (the solver inverts a Legendre product rule)
''')
rep('''        self.m0, self.m1 = float(self.k.sum()), float(self.k @ x)
''','''        self.m0, self.m1 = float(self.k.sum()), float(self.k @ x)
        t = 0.5*(1 + np.cos((np.arange(40) + 0.5)*math.pi/40))
        self.h = np.polynomial.Chebyshev.fit(t, self._rice(t), 39, domain=[0, 1])
''')
rep('''    def K(self, a, load):
        return math.sqrt(a)*float(self.k @ load(a*self.x))
''','''    def _rice(self, t):
        """2 t h at s = 1-t^2 with h = (E'/K) du/da for uniform load, so that K = sqrt(a) int_0^1 (2 t h) load dt."""
        c, s = self.coef.sum(1), 1 - t*t
        th = np.arccos(2*s - 1)
        m = np.arange(1, self.n)
        u = 0.25*(c[0]*th + np.sin(np.outer(th, m)) @ (c[1:]/m))
        return 2/self.m0*(t*u - np.sqrt(s)*np.cos(np.outer(th, np.arange(self.n))) @ c/4)

    def K(self, a, load):
        return math.sqrt(a)*float(self.k @ load(a*self.x))

    def hat_row(self, a, knots):
        """K at depth a from a unit hat function on each knot (loads that are linear between knots)."""
        z, wz = np.polynomial.legendre.leggauss(8)
        cut = np.r_[knots[knots < a], a]
        t = np.sqrt(np.maximum(1 - cut/a, 0))
        mid, half = 0.5*(t[1:] + t[:-1])[:, None], 0.5*(t[:-1] - t[1:])[:, None]
        tt = mid + half*z
        y, w = a*(1 - tt*tt), half*wz*self.h(tt)*math.sqrt(a)
        out, i = np.zeros(len(knots)), np.arange(len(cut) - 1)
        full = np.r_[knots, 2*knots[-1]]
        lam = (y - full[i][:, None])/(full[i + 1] - full[i])[:, None]
        inside = i + 1 < len(knots)
        np.add.at(out, i, (w*np.where(inside[:, None], 1 - lam, 0)).sum(1))
        np.add.at(out, i[inside] + 1, (w*lam).sum(1)[inside])
        return out
''')
rep('''CRACK = EdgeCrack()
''','''CRACK, KINKED = EdgeCrack(), EdgeCrack(900)       # the finer one is only for openings under kinked skins
''')
rep('''    def skin(self, x):
        s = self.d['skin']
        return np.zeros_like(x) if s is None else np.interp(x, s[0], s[1])
''','''    def skin(self, x):
        s = self.d['skin']
        return np.zeros_like(x) if s is None else np.interp(x, s[0], s[1])

    def skin_K(self):
        s = self.d['skin']
        return 0.0 if s is None else Skin(*s).K(self.a)
''')
rep('''    net = lambda x: P.p_t(np.sqrt(1 - x/a)) - P.skin(x)
    K = CRACK.K(a, net)
''','''    K = CRACK.K(a, lambda x: P.p_t(np.sqrt(1 - x/a))) - P.skin_K()
''')
rep('''    u = CRACK.half_opening(a, net, c['Ep'], P.x)
''','''    net = lambda x: P.p_t(np.sqrt(1 - x/a)) - P.skin(x)
    u = (CRACK if d['skin'] is None else KINKED).half_opening(a, net, c['Ep'], P.x)
''')
rep('''    def K(self, a):
        return CRACK.K(a, self)
''','''    def K(self, a):
        return float(CRACK.hat_row(a, self.x) @ self.s)
''')
rep('''    hats = np.eye(len(x))
    G = np.array([[CRACK.K(a, lambda y, h=h: np.interp(y, x, h)) for h in hats] for a in aa])
''','''    G = np.array([CRACK.hat_row(a, x) for a in aa])
''')
rep('''    out['edge_crack_factors'] = dict(uniform=Y[0], linear=Y[1])
''','''    t, w = np.polynomial.legendre.leggauss(30)
    t, w = 0.5*(1 + t), 0.5*w
    rice = float(w @ CRACK.h(t))/CRACK.m0 - 1, float(w @ (CRACK.h(t)*(1 - t*t)))/CRACK.m1 - 1
    demand_that(max(map(abs, rice)) < 1e-4, 'elasticity', rice)
    out['edge_crack_factors'] = dict(uniform=Y[0], linear=Y[1], weight_function_error=rice)
''')
open(p,'w').write(s)
