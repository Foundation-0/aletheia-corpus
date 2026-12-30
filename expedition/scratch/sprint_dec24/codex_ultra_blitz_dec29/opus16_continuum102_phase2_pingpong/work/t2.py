from evo import *
Q,a,Ec=map(float,sys.argv[1:4]); n=int(sys.argv[4]); tol=float(sys.argv[5]); kmax=float(sys.argv[6]); amp=float(sys.argv[7]) if len(sys.argv)>7 else 1.
I=Interior(n,a,Q,Ec); R=Run(I,tol,amp=amp); t0=time.time(); amin=[1e9]
def cb(R,t,d):
    if R.steps%5==0:
        ds=np.exp(R.Y[2])*R.I.Ts; amin[0]=min(amin[0],np.sum(ds*np.exp(R.Y[0]/2)*R.I.sn)*math.pi/2/R.I.n)
def show(p,d):
    x=diag(R.I,d,R.Y); tail=max(abs((I.B.I[PAR[k]]@R.Y[j])[-n//8:]).max()/scales(I,R.Y)[j,0] for j,k in enumerate(FIELDS))
    print(p,'st',R.steps,'maps',getattr(R,'nmap',0),'%.0fs'%(time.time()-t0),' '.join('%s=%.4g'%(k,x[k]) for k in ('ham','mom','hamb','momb','s2','ric','light','tw','E','area')),'th0=%.2g Neq/pole %.3g tail=%.1g'%(I.Th[0],I.N[-1]/I.N[0],tail),flush=True)
last=0.
# phase measured from the integer 0 , then from 1, then to 2
for p in (.25,.5,.75,.9,.99): R.go('p',last,p,cb=cb); last=p; show(p,p)
print('Amin',amin[0])
last=-.01
for p in (-1e-3,1e-3,.01,.1,.25,.4,.45,.5,.55,.6,.75,.9): R.go('p',last,p,cb=cb,wall=300); last=p; show(1+p,p)
for k in (1,1.5,2,2.5,3,4,5,6,8,10,12,15,20,25):
    if k>kmax: break
    R.go('l',-math.log(.1) if k==1 else last2,k*math.log(10),cb=cb,wall=400) if k>1 else None; last2=k*math.log(10); show('2-1e-%g'%k,-10**-k)
