import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
job=sys.argv[1]; t0=time.time()
if job.startswith('g'):
    g=eval(job[1:]); S.ops(g); t1=time.time(); o=[]
    for se,h,a,sk in (('LLZO',1,20e-6,None),('LLZO',10,20e-6,None),('LPSCl',1,20e-6,None),('LPSCl',10,2e-6,None),('LLZO',1,20e-6,2e8)):
        c=S.make_case(se,25,a,a/100,5e6,harden=h,skin=None if sk is None else (lambda x:sk+0*x)); j,r=S.ccd(c,g); o.append('%.8g'%(j/10))
    print(g,o,'setup %.1f solve %.1f'%(t1-t0,time.time()-t1))
if job=='skin':
  for sc in (50e6,200e6,400e6):
    for h in (1,10):
        c=S.make_case('LLZO',25,20e-6,2e-7,5e6,skin=lambda x,sc=sc:sc+0*x,harden=h)
        j,r=S.ccd(c); fl=S.floor_ccd(c)
        line=c['sigma']+S.F/S.VLI*(S.eta_bv(j,c)+j*r['x']/c['kappa'])
        print('step',sc/1e6,h,'ccd %.4g floor %.4g'%(j/10,fl/10),'max p/line %.4f'%((r['p']/line).max()),'w nm',(r['w']*1e9).round(1)[::14],'contact %.0f'%(r['contact'].max()/1e6),'jn %.2g'%r['jn'].min(),flush=True)
if job=='strip':
  for T in (20,25,40,60):
    print(T,'all',[round(S.strip_limit(T,s*1e6)/10,3) for s in (.5,1,2,3,5,7,10,15,20)],'no closure',[round(S.strip_limit(T,s*1e6,f_void=0)/10,3) for s in (.5,1,2,3,5,7,10,15,20)])
  for s in (.1,1,3,7,15):
    j=S.strip_limit(25,s*1e6); print(s, ['%.1e'%(S.strip_bvp(25,s*1e6,j,n)['S0']/S.strip_params(25,s*1e6)['Sc']-1) for n in (24,48,96)])
print(job,'t',round(time.time()-t0,1))
