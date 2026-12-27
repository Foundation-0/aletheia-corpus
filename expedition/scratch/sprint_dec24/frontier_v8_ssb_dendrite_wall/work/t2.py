import sys,time,math; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S
t0=time.time(); job=sys.argv[1]
if job in ('LLZO','LPSCl'):
  for h in (1,10,100):
    row=[]
    for a in (.5,1,2,5,10,20):
        o=[]
        for sg in (1e6,5e6,15e6):
            c=S.make_case(job,25,a*1e-6,a*1e-8,sg,harden=h); j,r=S.ccd(c); fl=S.floor_ccd(c)
            o.append(f'{j/10:.3g}/{fl/10:.3g}'+('' if j>=fl*(1-1e-6) else ' VIOLATION'))
        row.append(f'{a}: '+' '.join(o))
    print(job,'harden',h,'|',' | '.join(row))
if job=='conv':
  for N in ((6,4,16),(8,4,24),(12,4,32),(16,4,48),(8,6,24),(12,6,32)):
    o=[]
    for h in (1,10):
        c=S.make_case('LLZO',25,20e-6,2e-7,5e6,harden=h); j,r=S.ccd(c,N); o.append((j/10,r['charge'],r['farfield'],r['residual']))
    print(N,o)
  for ar in (20,50,100,200,500):
    c=S.make_case('LLZO',25,20e-6,20e-6/ar,5e6); j,r=S.ccd(c); print('aspect',ar,j/10,S.floor_ccd(c)/10, r['w'].min(), r['jn'].min())
  for T in (20,25,40,60):
    print(T,[round(S.strip_limit(T,s*1e6)/10,3) for s in (.5,1,2,3,5,7,10,15,20)],[round(S.strip_limit(T,s*1e6,f_void=0)/10,3) for s in (.5,1,2,3,5,7,10,15,20)])
  for s in (.1,1,3,7,15):
    j=S.strip_limit(25,s*1e6); print(s, [S.strip_bvp(25,s*1e6,j,n)['S0']/S.strip_params(25,s*1e6)['Sc']-1 for n in (24,48,96)])
if job=='skin':
  for sc in (50e6,100e6,200e6,400e6):
    for h in (1,10,100):
        c=S.make_case('LLZO',25,20e-6,2e-7,5e6,skin=lambda x,sc=sc:sc+0*x,harden=h)
        j,r=S.ccd(c); fl=S.floor_ccd(c)
        print('step',sc/1e6,h,j/10,fl/10,'' if j>=fl*(1-1e-6) else 'VIOLATION','w nm',(r['w']*1e9).round(1)[::12],r['contact'].max()/1e6,'jn',r['jn'].min())
print(job,'time',round(time.time()-t0,1))
