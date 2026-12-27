import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, faulthandler
faulthandler.dump_traceback_later(55,exit=True)
S.ops()
for seed in map(int,sys.argv[1].split(',')):
    t=time.time()
    try:
        r=S.go(('task_bounds',seed))
        for q in r['rows']: 
            up=q['upper'] or math.inf
            print(seed,q['se'],'unif' if q['uniform'] else '    ','floor %.4g creep %.3g ccd %.5g upper %.4g'%(q['floor'],q['creep'],q['ccd'] or math.inf,up),'OK' if max(q['floor'],q['creep'])<=(q['ccd'] or math.inf)<=up else 'VIOLATION',flush=True)
    except S.CheckError as e: print(seed,'FAIL',e,flush=True)
    print('   %.1fs'%(time.time()-t),flush=True)
