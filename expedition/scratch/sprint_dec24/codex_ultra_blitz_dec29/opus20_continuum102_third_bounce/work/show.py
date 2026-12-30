import sys,json
for f in sys.argv[1:]:
    R=[json.loads(l) for l in open(f)]; b=[r for r in R if 'ric' in r]; e=R[-1]
    af=[r for r in b if r['d']>0]
    print(f, 'END',e if 'end' in e else 'running', 'last d',b[-1]['d'])
    z=[r for r in b if r['d']==0]
    if z: z=z[0]; print('   phase2: s2 %.4g ric %.6g rho %.4g area/4pi %.6g ham %.1e dQ %.1e T %.4g Nmax %.3g'%(z['s2'],z['ric'],z['rho'],z['area']/12.566370614359172,z['ham'],z['dQ'],z['T_eq'],z['Nmax']))
    if af:
        m=max(af,key=lambda r:r['top_ric']); print('   T5 ric max %.6g at phase 2+%.4g theta %.3g (after 2.1: %.4g) | s2/Ec.. %.6g rho %.5g area_min %.5g'%(m['top_ric'],m['top_ric_at'],m['top_ric_th'],max([r['top_ric'] for r in af if r['d']>.1] or [0]),max(r['top_s2'] for r in af),max(r['top_rho'] for r in af),min(r['area_min'] for r in af)))
    for r in b:
        if 'k1' in r: print('   T2',r['k1'],r['k2'],r['k3'],'T4 %.3g'%r['share'],'own %.3g mom %.2g ham %.2g'%(r['own'],r['mom'],r['ham']))
        if 'g1' in r: print('   T3',r['g1'],r['g2'],r['g3'],'T7',r['t7_worst'],r['t7_ok'])
