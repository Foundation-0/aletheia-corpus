import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, faulthandler
faulthandler.dump_traceback_later(38,exit=True)
t=time.time(); S.ops(); print('ops %.1f'%(time.time()-t),flush=True)
groups={'a':[('task_joint',('bare','LLZO',20)),('task_joint',('cap_load_line_5','LPSCl',60)),('task_flaw',('bare','LLZO',.5,10.)),('task_flaw',('step_skin','LPSCl',.5,10.))],
'b':[('task_pulse',(1.0,.1,.5,0.0)),('task_pulse',(1.0,100.,.2,0.0)),('task_pulse',(10.0,100.,.5,-.25))],
'c':[('task_bounds',0),('task_bounds',1),('task_profile',('llzo_skin','LLZO',20.0,10.0,'load_line_skin')),('task_profile',('lpscl_bulk','LPSCl',5.0,1.0,'bare'))],
'd':[('task_grid',('LLZO',1.,20.,False,(12,4,32))),('task_grid',('LLZO',10.,20.,True,(12,4,32))),('task_grid',('LPSCl',1.,20.,False,(6,4,16)))]}
for q in groups[sys.argv[1]]:
    t=time.time()
    try: r=S.go(q); m=str({k:v for k,v in r.items() if k not in('case','x','p','w','jn','phiw','sf','je','phif','skin')})[:420]
    except S.CheckError as e: m='FAIL '+str(e)
    print(q,'%.2fs'%(time.time()-t),m,flush=True)
