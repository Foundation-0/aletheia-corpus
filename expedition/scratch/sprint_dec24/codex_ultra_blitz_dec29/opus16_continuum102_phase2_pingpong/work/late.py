from evo import *
# late.py save Q a Ec n   |  late.py go file n tol k=v...
def arg(k,d):
    for x in sys.argv:
        if x.startswith(k+'='): return float(x[len(k)+1:])
    return d
if sys.argv[1]=='save':
    Q,a,Ec=map(float,sys.argv[2:5]); n=int(sys.argv[5]); I=Interior(n,a,Q,Ec); R=Run(I,float(sys.argv[6]),amp=arg('amp',.1),bmp=arg('bmp',.1)); R.mapk=arg('mapk',.1); R.smo=arg('smo',.06); t0=time.time(); pk=[[0,0,0],[0,0,0]]
    def cb(R,t,d):
        h,hs,mo,ms,_=I.constraints(d,R.Y)
        for i,v in enumerate(((abs(h)/hs).max(),(abs(mo)/hs).max())):
            if v>pk[i][0]: pk[i]=[v,t+cb.off,R.steps]
    cb.off=0; R.go('p',0.,.99,cb=cb); cb.off=1; R.go('p',-.01,.9,cb=cb)
    x=diag(I,-.1,R.Y); print(sys.argv[2:],R.steps,'%.0fs'%(time.time()-t0),'J-J0 %.1e Q-Q0 %.1e pd %.0e'%(abs(x['J'])/max(a,1e-9)-1,abs(x['Q'])-Q,x['pdef']),'peaks',['%.1e@%.4f'%(q[0],q[1]) for q in pk],'ham%.1e mom%.1e s2=%.6g ric=%.6g'%(x['ham'],x['mom'],x['s2'],x['ric']))
    np.savez('s19_%g_%g_%g_%d_%s.npz'%(Q,a,Ec,n,sys.argv[6]),Y=R.Y,Th=I.Th,p=(Q,a,Ec))
else:
    z=np.load(sys.argv[2]); Q,a,Ec=z['p']; n0=z['Y'].shape[1]; n=int(sys.argv[3]); B0=Basis(n0); B=Basis(n)
    I=Interior(n0,a,Q,Ec); j=I.j; I=Interior(24,a,Q,Ec); I.n=n; I.B=B; I.pre=None; I.j=j
    I.setmap(B.s+B0.at('OO',B.s)@(z['Th']-B0.s)); Y=np.array([B0.at(PAR[k],B.s)@z['Y'][i] for i,k in enumerate(FIELDS)])
    R=Run(I,float(sys.argv[4]),amp=arg('amp',.1),bmp=arg('bmp',.1),smo=arg('smo',.06)); R.mapk=arg('mapk',.1); R.cfl=arg('cfl',1.8); R.every=int(arg('every',3)); R.Y=Y; t0=time.time(); W=arg('wall',30)
    I.lam=arg('lam',0.); last=math.log(10)
    if 'd' in z: last=-math.log(-float(z['d']))
    d0=-math.exp(-last); I.rhs(d0,Y); R.d=d0
    for _ in range(int(arg('pre',6))): R.adapt(); I.rhs(d0,R.Y)
    pk=[0,0]
    def cb(R,t,d):
        if R.steps%5==0: h,hs,mo,ms,_=I.constraints(d,R.Y); pk[0]=max(pk[0],(abs(h)/hs).max()); pk[1]=max(pk[1],(abs(mo)/hs).max())
    print(sys.argv[2:])
    for k in [k for k in (1.5,2,2.5,3,3.5,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18) if k*math.log(10)>last+.01]:
        R.go('l',last,k*math.log(10),cb=cb,wall=W+1-(time.time()-t0)); last=k*math.log(10); d=-math.exp(-R.t); x=diag(I,d,R.Y)
        print('d=%.3g st%d %.0fs ham=%.1e mom=%.1e pk %.1e %.1e s2=%.5g ric=%.5g light=%.4g tw=%.4g area=%.6g J%.1e Q%.1e pd%.0e minTs=%.1e bad%d maps%d'%(-d,R.steps,time.time()-t0,x['ham'],x['mom'],pk[0],pk[1],x['s2'],x['ric'],x['light'],x['tw'],x['area'],abs(x['J'])/max(a,1e-9)-1,abs(x['Q'])-Q,x['pdef'],I.Ts.min(),getattr(R,'bad',0),getattr(R,'nmap',0)),flush=True)
        if arg('dump',0): np.savez('dump_%g_%g_%g_%d_%g_%g.npz'%(Q,a,Ec,n,arg('bmp',.1),k),Y=R.Y,Th=I.Th,d=d,p=(Q,a,Ec),j=I.j)
        if not x['ham']<.5 or time.time()-t0>W: break
