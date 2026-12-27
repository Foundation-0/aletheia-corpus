import sys,time,os; sys.path.insert(0,'../deliverable')
from bloch import *; from geom import *
nm,k,m,w=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]); mode,nt,rho,ne,emax=sys.argv[5],int(sys.argv[6]),float(sys.argv[7]),int(sys.argv[8]),float(sys.argv[9])
rule=weight_rule(k,m,w); P,A,S=cell(rule,m); L=1/0.0296*(0.1/rho); T=thickness_for(P,A,S,rho)*L
g=specimen(rule,L,8,8,T)
if nt: g=crack(g,g['W']/2-1.3*L,g['W']/2+1.3*L,g['H']/2+.11*L)
mat={'tension':(1.0,.004,.02,.05,.02,1),'compression':(1.0,.002,.01,.2,.02,1)}[mode]
t0=time.time()
try: h,f=run(solver_input(g,mode,mat,(emax,5e-4,4e-3,1e-4,.04,1e-8,1500),ne),'./solver_new',55); d=summary(h,g,rho,mat[1]); print(nm,mode,nt,'E/HS %.3f'%(d['E']/hs_young(rho)),{k:round(v,4) for k,v in d.items()},'fail',f,'t %.1f'%(time.time()-t0),flush=True)
except Exception as e: print(nm,mode,nt,type(e).__name__,str(e)[-80:],flush=True)
