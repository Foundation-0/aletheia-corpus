import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, faulthandler
faulthandler.dump_traceback_later(38,exit=True)
if sys.argv[1]=='j':
    for q in (('cap_load_line_5','LPSCl',60),('step_skin','LLZO',20),('load_line_skin','LPSCl',20)):
        t=time.time(); r=S.go(('task_joint',q)); print(q,'%.2f'%(time.time()-t),{k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k not in('kind',)},flush=True)
else:
  for seed in eval(sys.argv[1]):
    rng=np.random.default_rng(seed)
    for k in range(3):
        se=('LLZO','LPSCl')[int(rng.integers(2))]; a=10**rng.uniform(0.3,1.4)*1e-6
        c=S.make_case(se,float(rng.uniform(20,60)),a,a*10**rng.uniform(-2.6,-1.7),float(rng.uniform(1,10))*1e6,harden=10**float(rng.uniform(0,1.3)))
        if k==2: c['kappa']=1e4
        t=time.time(); log=[]; o=S.solve
        def sv(j,*a_,**k_):
            log.append(j); return o(j,*a_,**k_)
        S.solve=sv
        try: j,_=S.ccd(c,jmax=1e5); m='ccd %.4g'%(j/10)
        except S.CheckError as e: m='FAIL %s at j=%.4g mA/cm2 after %d'%(e,log[-1]/10,len(log))
        S.solve=o
        print(seed,k,se,'a %.1f w %.0f h %.1f'%(a*1e6,c['w0']*1e9,c['harden']),m,'floor %.4g creep %.4g up %.4g'%(S.floor_ccd(c)/10,S.creep_floor(c)/10,S.kinetic_ceiling(c)/10),'%.2fs'%(time.time()-t),flush=True)
