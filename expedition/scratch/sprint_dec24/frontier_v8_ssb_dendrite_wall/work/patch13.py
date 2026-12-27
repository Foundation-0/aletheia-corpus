p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:70]}')
    s=s.replace(a,b)
rep("        self.impulse = float(np.sum(0.5*(self.s[1:] + self.s[:-1])*np.diff(self.x)))\n","        self.impulse = float(np.sum(0.5*(self.s[1:] + self.s[:-1])*np.diff(self.x)))\n        self._K = {}\n")
rep('''        """Stress intensity of the skin on a crack of depth a (closing, so positive means shielding)."""
''','''        """Stress intensity of the skin on a crack of depth a (closing, so positive means shielding)."""
        if a not in self._K:
            self._K[a] = self._stress_intensity(a)
        return self._K[a]

    def _stress_intensity(self, a):
''')
rep('''    def g(j):
        return static_K(c) + sq*''','''    base = static_K(c) - KR

    def g(j):
        return base + sq*''')
rep("m1*j*c['a']/c['kappa']) - KR\n    lo, hi = 0.0, 1.0\n    while g(hi) < 0:\n        hi *= 2\n    for _ in range(200):","m1*j*c['a']/c['kappa'])\n    lo, hi = 0.0, 1.0\n    while g(hi) < 0:\n        hi *= 2\n    for _ in range(60):")
open(p,'w').write(s)
