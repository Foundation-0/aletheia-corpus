import sys,time,json,traceback; sys.path.insert(0,'deliverable')
import independent_verifier as V
res=json.load(open('work/out/results.json')); prof=json.load(open('work/out/profiles.json'))
print('Y',V.CRACK.m0/3.141592653589793**.5,V.CRACK.m1/3.141592653589793**.5,res['constants'])
def run(n,f,*a):
    t=time.time()
    try: r=f(*a); print(n,'ok %.1fs'%(time.time()-t),str(r)[:700],flush=True)
    except Exception as e: print(n,'FAIL %.1fs'%(time.time()-t),type(e).__name__,str(e)[:300],flush=True); 
g=sys.argv[1]
if g=='p':
    for p in prof: run(p['tag'],V.check_profile,p)
if g=='t': run('tables',V.check_tables,res); run('bounds',V.check_bounds,[r for b in res['bounds'] for r in b['rows']]); run('grid',V.check_grid,res['grid']); run('pulse',V.check_pulse,res['pulse']); run('strip',V.check_strip,res['stripping'])
if g=='s':
    for k in res['skins']: run(k['se']+k['design'],V.check_skin,k)
if g=='a': run('alg',V.check_algebra); run('pm',V.check_power_mean)
if g=='h':
    import numpy as np
    t,w=np.polynomial.legendre.leggauss(30); t=.5*(1+t); w=.5*w
    print('rice',w@V.CRACK.h(t)/V.CRACK.m0-1,w@(V.CRACK.h(t)*(1-t*t))/V.CRACK.m1-1)
    for a in (5e-6,2e-5): print(V.Skin([0,2e-5],[1.,1.]).K(a)/V.CRACK.m0/a**.5-1)
