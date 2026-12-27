p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep('''  flow      q = B |dp/dx|^n w^(n+2)/(n+2),  B = 3^((n+1)/2) A       (power-law creep, no slip)
''','''  flow      q = B |dp/dx|^n w^(n+2)/(n+2) + w (D V/RT) dp/dx,  B = 3^((n+1)/2) A
            (no-slip power-law creep, plus pressure-driven vacancy self-diffusion)
''')
rep("    qh = np.exp(NCR*L + (NCR + 2)*np.log(we/c['w0']))\n",'''    e1 = np.exp(NCR*L + (NCR + 2)*np.log(we/c['w0']))
    e2 = c['D']*F/(RT*j*a)*free_gradient(j, c)*np.exp(L)*we*op.tlin
    qh = e1 + e2
''')
rep("    JL = op.dq*(NCR*qh)\n    JW = op.dq*((NCR + 2)*qh/we*dsp*ws) + stor*ws*np.eye(N)","    JL = op.dq*(NCR*e1 + e2)\n    JW = op.dq*(((NCR + 2)*e1 + e2)/we*dsp*ws) + stor*ws*np.eye(N)")
rep("        self.tpow = t**(2/NCR)\n","        self.tlin = t**(2/NCR - 2)\n")
rep("    c['i0'] = RG*T/(F*c['asr'])\n","    c['i0'] = RG*T/(F*c['asr'])\n    c['D'] = self_diffusion(T)\n")
rep("def make_case(",'''def self_diffusion(T):
    """Lithium self-diffusion, Messer and Noack 1975: 0.038 cm2/s, 12.0 kcal/mol."""
    return 3.8e-6*math.exp(-12.0*4184/(RG*T))


def make_case(''')
rep("STRIP = dict(D0=3.8e-6, ED=12.0*4.184, b=","STRIP = dict(b=")
rep("    D = s['D0']*math.exp(-s['ED']*1e3/(RG*T))\n","    D = self_diffusion(T)\n")
open(p,'w').write(s)
