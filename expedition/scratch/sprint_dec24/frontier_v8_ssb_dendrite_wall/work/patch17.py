p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit(f'pattern count {s.count(a)}: {a[:70]}')
    s=s.replace(a,b)
i=s.index("@lru_cache(None)\ndef _hbar_coef():"); j=s.index("def demand(c, j, a, KR):")
s=s[:i]+'''@lru_cache(None)
def _hbar_poly():
    """Rice's weight function h = (E'/K) du/da from the opening u under uniform pressure, on tau in [0,1]."""
    el = fine_elastic()
    t, _ = gl01(40)
    c = el.D @ np.ones(el.N)
    U, slope = el.tip(t) @ c, leg_vander(t, el.N) @ c
    return np.linalg.solve(leg_vander(t, 40), (2*t*U + (1 - t*t)*slope)/moments()[0])


def hbar(tau):
    """2 tau h(s) for the unit edge crack, smooth in tau = sqrt(1-s):  K = sqrt(a) int_0^1 hbar sigma dtau."""
    return leg_vander(np.atleast_1d(tau), 40) @ _hbar_poly()


'''+s[j:]
rep("impulse=k['impulse'], dual_gap=k['dual_gap'],","impulse=k['impulse'], dual_gap=k['dual_gap'], dual_min=k['dual_min'],\n                            lowest=k['s'].min()/1e6,")
rep('''    for r in res['pulse']:
        need(''','''    t = gl01(30)
    need(abs(float(t[1] @ hbar(t[0]))/res['constants']['m0'] - 1) < 1e-6 and
         abs(float(hbar(0.0)[0])/(2*math.sqrt(2/math.pi)) - 1) < 1e-5, 'weight function')
    for k in res['skins']:
        need(k['dual_min'] >= 0 and k['lowest'] >= 0 and abs(k['dual_gap']) < 1e-9, f"skin not optimal {k['se']} {k['design']}")
    for r in res['pulse']:
        need(''')
open(p,'w').write(s)
p='deliverable/independent_verifier.py'; s=open(p).read()
rep('''    demand_that(short < 2e-3, 'shielding', short)
''','''    demand_that(short < 2e-3, 'shielding', short)
    direct = abs(KINKED.K(d, s)/s.K(d) - 1)          # same number without the weight function
    demand_that(direct < 1e-3, 'shielding', f'two routes differ by {direct}')
''')
open(p,'w').write(s)
