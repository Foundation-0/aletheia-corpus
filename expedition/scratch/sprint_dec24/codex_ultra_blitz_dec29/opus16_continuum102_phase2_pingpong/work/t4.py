from evo import *
f=sys.argv[1]; Q,a,Ec=map(float,sys.argv[1:4]); n=int(sys.argv[4]); tol=float(sys.argv[5]); amp=float(sys.argv[6]); ks=[float(x) for x in sys.argv[7].split(',')]
z=np.load('snap_%s.npz'%'_'.join(sys.argv[1:7])); I=Interior(n,a,Q,Ec); I.setmap(z['Th']); R=Run(I,tol,amp=amp); R.Y=z['Y']; t0=time.time(); last=math.log(10)
print(sys.argv[1:7])
for k in ks:
    R.go('l',last,k*math.log(10),wall=50-(time.time()-t0)); last=k*math.log(10); d=-math.exp(-R.t); x=diag(I,d,R.Y)
    r=lambda f:'%.1e..%.1e'%(f[0],f[-1])
    tail=max(abs((I.B.I[PAR[k_]]@R.Y[j])[-n//8:]).max()/scales(I,R.Y)[j,0] for j,k_ in enumerate(FIELDS))
    print('d=%.3g st%d %.0fs ham=%.1e mom=%.1e s2=%.4g ric=%.4g light=%.3g tw=%.4g area=%.5g th0=%.1e thEq=%.1e N %s M %s tail %.0e'%(-d,R.steps,time.time()-t0,x['ham'],x['mom'],x['s2'],x['ric'],x['light'],x['tw'],x['area'],I.Th[0],math.pi/2-I.Th[-1],r(I.N),r(np.exp(R.Y[2])),tail),flush=True)
    if not np.isfinite(x['ham']) or time.time()-t0>48 or x['ham']>.9: break
    np.savez('late_%s_%g.npz'%('_'.join(sys.argv[1:7]),k),Y=R.Y,Th=I.Th,d=d,N=I.N)
