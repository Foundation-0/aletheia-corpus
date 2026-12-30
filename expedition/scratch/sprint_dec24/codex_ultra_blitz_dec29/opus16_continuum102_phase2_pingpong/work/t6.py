from evo import *
def arg(k,d):
    for x in sys.argv: 
        if x.startswith(k+'='): return float(x[len(k)+1:])
    return d
Q,a,Ec=map(float,sys.argv[1:4]); n=int(sys.argv[4]); tol=float(sys.argv[5]); W=arg('wall',40)
I=Interior(n,a,Q,Ec); R=Run(I,tol,amp=arg('amp',.03),bmp=arg('bmp',4.),smo=arg('smo',.12)); R.cfl=arg('cfl',1.8); R.mapk=arg('mapk',.2); t0=time.time(); last=0.
print(sys.argv[1:],flush=True); peak=[0,0]
def cb(R,t,d):
    if R.steps%4==0:
        h,hs,mo,ms,_=I.constraints(d,R.Y); peak[0]=max(peak[0],(abs(h)/hs).max()); peak[1]=max(peak[1],(abs(mo)/hs).max())
def show(lab,d):
    x=diag(I,d,R.Y); print('%s st%d %.0fs ham=%.1e mom=%.1e peak %.1e %.1e s2=%.5g ric=%.5g light=%.3g tw=%.4g area=%.6g minTs=%.1e maps %d bad %d'%(lab,R.steps,time.time()-t0,x['ham'],x['mom'],peak[0],peak[1],x['s2'],x['ric'],x['light'],x['tw'],x['area'],I.Ts.min(),getattr(R,'nmap',0),getattr(R,'bad',0)),flush=True)
    if x['ham']>.5 or not np.isfinite(x['ham']) or time.time()-t0>W: sys.exit()
rem=lambda: W+1-(time.time()-t0)
for p in (.5,.9,.99): R.go('p',last,p,cb=cb,wall=rem()); last=p
last=-.01
for p in (0,.01,.5,.9): R.go('p',last,p,cb=cb,wall=rem()); last=p; show('%.4g'%(1+p),p)
last=math.log(10)
for k in (1.25,1.5,1.75,2,2.5,3,3.5,4,5,6,8,10,12,15,18):
    R.go('l',last,k*math.log(10),cb=cb,wall=rem()); last=k*math.log(10); show('d=%.3g'%math.exp(-R.t),-math.exp(-R.t))
