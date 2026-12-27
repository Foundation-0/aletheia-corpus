import sys,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
op=S.ops(); o=np.argsort(op.s); s=op.s[o]
for nm,load in (('uniform',np.ones(op.N)),('linear',op.s),('quad',op.s**2)):
    u=(op.U@load)[o]; print(nm,'mouth %.4f max %.4f at s=%.3f  monotone %s'%(u[0],u.max(),s[u.argmax()],bool((np.diff(u)<=1e-9).all())))
print('design se a h | narrowing, max w rise with depth (rel), max p/line')
for d in ('bare','cap','step_skin','load_line_skin','cap_load_line_10','lined_flaw','widened_flaw'):
  for se in ('LLZO','LPSCl'):
    out=[]
    for h in (10.,1.):
      for a in (2.,20.):
        c=S.design(d,se,25,a*1e-6,5e6); c['harden'],c['A']=h,S.creep_A(c['T'],h)
        j,r=S.ccd(c); w=r['w'][o]; line=c['sigma']+S.F/S.VLI*(S.eta_bv(r['j'],c)+c['R_surf']*r['j']+r['j']*r['x']/c['kappa'])
        rise=(w-np.minimum.accumulate(w)).max()/w.max()
        out.append('%.1e/%.4f'%(rise,(r['p']/line).max()))
    print('%-17s %-5s'%(d,se),' '.join(out))
