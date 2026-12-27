from par import *
# usage: mode rho parent names(;)  -- names: tri kag hex reent K2:w T2:w K3:w T3:w
mode,rho,pr,spec=sys.argv[1],float(sys.argv[2]),sys.argv[3],sys.argv[4]; nx,ny=(int(v) for v in (sys.argv[5] if len(sys.argv)>5 else '5,6').split(',')); notches=sys.argv[6] if len(sys.argv)>6 else '0'
mat={'duct':(1.0,0.002,0.01,0.2,0.02,1),'low':(1.0,0.004,0.02,0.05,0.02,1),'vduct':(1.0,0.002,0.01,0.5,0.02,1)}[pr]
D,W,H,lt=suite(rho,nx,ny,False); ne=lambda L,t:max(2,int(round(L/(lt/4)))); jobs=[]
ctl=(0.4,5e-4,5e-3,1e-4,0.03,1e-8,1500)
def mk(s):
    if s in D: return D[s]
    k,w=s.split(':'); m=int(k[1]); o=(0,0,1) if k[0]=='K' else (0,0,0); return lineweighted(lt/2,W,H,lambda f,i:1.0 if (i-o[f])%m==0 else float(w))
for s in spec.split(';'):
    base=mk(s); full=density(base)
    for nt in notches:
        g=crack(base,W/2-1.05*lt,W/2+1.05*lt,H/2+0.11*lt) if nt=='1' else base
        g=dict(g,struts=[(p,q,t*rho/full) for p,q,t in g['struts']]); jobs.append((f"{pr} {s} n{nt}",g,mode,mat,ctl,ne,50))
go(jobs,2)
