from evo import *
Q,a,Ec=map(float,sys.argv[1:4]); n=int(sys.argv[4]); tol=float(sys.argv[5]); amp=float(sys.argv[6]); 
I=Interior(n,a,Q,Ec); R=Run(I,tol,amp=amp); t0=time.time(); last=0.
out=[]
def show(lab,d):
    x=diag(I,d,R.Y); out.append('%s st%d %.0fs ham=%.1e mom=%.1e s2=%.4g ric=%.4g tw=%.4g area=%.5g'%(lab,R.steps,time.time()-t0,x['ham'],x['mom'],x['s2'],x['ric'],x['tw'],x['area']))
for p in (.5,.9,.99): R.go('p',last,p,wall=20); last=p
show('.99',.99)
last=-.01
for p in (-.001,0,.001,.01,.1,.5,.9): R.go('p',last,p,wall=20); last=p; show('%.4g'%(1+p),p)
print(sys.argv[1:],'\n '+'\n '.join(out),flush=True)
np.savez('snap_%s.npz'%'_'.join(sys.argv[1:]),Y=R.Y,Th=I.Th)
