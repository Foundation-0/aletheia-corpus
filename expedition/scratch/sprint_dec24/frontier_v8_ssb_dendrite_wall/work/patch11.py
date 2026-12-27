p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:70]}')
    s=s.replace(a,b)
# signed gradient option
rep("def residual(z, j, c, op, sk, old=None, js=None):","def residual(z, j, c, op, sk, old=None, js=None, signed=False):")
rep("    js is the current scale (the applied j itself when steady, the mean current for pulses).\"\"\"","    js is the current scale (the applied j itself when steady, the mean current for pulses).\n    With signed=True the first block holds G/G_free itself, so lithium may flow either way.\"\"\"")
rep("w, grad = W*ws, free_gradient(js, c)*np.exp(L)     # grad is G","w = W*ws\n    X = L if signed else np.exp(L)\n    grad = free_gradient(js, c)*X                 # grad is G")
rep("    e1 = np.exp(NCR*L + (NCR + 2)*np.log(we/c['w0']))\n","    e1 = np.sign(X)*np.abs(X)**NCR*(we/c['w0'])**(NCR + 2)\n")
rep("    A[iL, iL] = -np.diag(NCR*e1 + e2)\n","    chain = free_gradient(js, c)*np.ones(N) if signed else grad\n    A[iL, iL] = -np.diag((NCR*np.abs(X)**(NCR - 1)*(we/c['w0'])**(NCR + 2)\n                          + c['D']*F/(RT*js*a)*free_gradient(js, c)*we*op.tlin)*(1.0 if signed else X))\n")
rep("    pL = a*op.P*grad\n","    pL = a*op.P*chain\n")
rep("js=None, itmax=40):","js=None, signed=False, itmax=40):")
rep("residual(z, j, c, op, sk, old, js)","residual(z, j, c, op, sk, old, js, signed)")
rep("residual(z + dz, j, c, op, sk, old, js)","residual(z + dz, j, c, op, sk, old, js, signed)")
rep("    z, w = dc['z'][0].copy(), dc['w'].copy()\n","    z, w = dc['z'][0].copy(), dc['w'].copy()\n    z[:op.N] = np.exp(z[:op.N])\n")
rep("newton(z, j, c, op, sk, (w, dt), jmean)","newton(z, j, c, op, sk, (w, dt), jmean, signed=True)")
# skins are piecewise-linear objects with exact knot-by-knot integration
a=s.index("def skin_fn(k):"); b=s.index("def balance(impulse, d, H):")
s=s[:a]+'''class Skin:
    """Piecewise-linear compression (positive = compressive) on knots x, zero outside them."""

    def __init__(self, x, s):
        self.x, self.s = np.asarray(x, float), np.asarray(s, float)
        self.impulse = float(np.sum(0.5*(self.s[1:] + self.s[:-1])*np.diff(self.x)))

    def __call__(self, y):
        return np.interp(y, self.x, self.s, left=0.0, right=0.0)

    def K(self, a):
        """Stress intensity of the skin on a crack of depth a (closing, so positive means shielding)."""
        cut = np.r_[self.x[self.x < a], a]
        t = np.sqrt(np.maximum(1 - cut/a, 0))
        q, w = gl01(8)
        lo, h = t[1:], t[:-1] - t[1:]
        tt = lo[:, None] + h[:, None]*q
        return math.sqrt(a)*float(np.sum(h[:, None]*w*hbar(tt.ravel()).reshape(tt.shape)*self(a*(1 - tt*tt))))


def step_skin(level, d):
    return Skin([0.0, d, d*(1 + 1e-9)], [level, level, 0.0])


'''+s[b:]
rep("    return c['a']/c['Ep']*(el.tip(op.tau) @ (el.D @ prof)), math.sqrt(c['a'])*float(el.kvec @ prof)","    return c['a']/c['Ep']*(el.tip(op.tau) @ (el.D @ prof)), c['skin'].K(c['a'])")
a=s.index("    el = fine_elastic()\n    prof = 0.0 if c['skin'] is None else"); b=s.index("# ----------------------------------------------------------------- creep-independent floor")
s=s[:a]+"    return moments()[0]*math.sqrt(c['a'])*c['sigma'] - (0.0 if c['skin'] is None else c['skin'].K(c['a']))\n\n\n"+s[b:]
rep('''def moments():
''','''@lru_cache(None)
def moments():
''')
rep("def hbar(tau):","@lru_cache(None)\ndef _hbar_coef():\n    el = fine_elastic(48)\n    return np.linalg.inv(leg_vander(el.tau, 48)) @ (el.kvec/gl01(48)[1])\n\n\ndef hbar(tau):")
rep('''    el = fine_elastic(48)
    _, w = gl01(48)
    return leg_vander(np.atleast_1d(tau), 48) @ (np.linalg.inv(leg_vander(el.tau, 48)) @ (el.kvec/w))''','''    return leg_vander(np.atleast_1d(tau), 48) @ _hbar_coef()''')
rep('''    return dict(x=x, s=s, impulse=S,''','''    return dict(skin=Skin(x, s), x=x, s=s, impulse=S,''')
rep('''        return dict(x=np.array([0.0, d]), s=np.zeros(2), impulse=0.0,''','''        return dict(skin=None, x=np.array([0.0, d]), s=np.zeros(2), impulse=0.0,''')
open(p,'w').write(s)
t=open('work/t9.py').read()
t=t.replace("skin=S.skin_fn(k)","skin=k['skin']").replace("for T in (.1,3,100):","for T in ((.1,3) if h==1 else (3,100)):")
t=t.replace("for se,jt,asr in (('LLZO',50,None),('LLZO',100,None),('LLZO',50,1e-4),('LLZO',100,1e-4),('LPSCl',50,None),('LPSCl',50,1e-4),('LPSCl',100,1e-4)):","for se,jt,asr in (('LLZO',50,None),('LLZO',100,1e-4),('LPSCl',50,1e-4)):")
open('work/t9.py','w').write(t)
