from ref import *
src,N,T,out=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]
F=np.load(src);n0=len(F);c=np.r_[0,np.cumsum(F)]/n0
F=fix(np.clip(np.diff(np.interp(np.linspace(0,1,N+1),np.linspace(0,1,n0+1),c))*N,0,1));t0=time.time()
for b,it in((1e5,500),(1e6,1500)):F=fix(opt(F,[b],it))
v0=Mall(F).max();t1=time.time()-t0
F,b,w,dl=slp(F,False,T-t1,1e-3,margin=3e-5);np.save(out,F)
print(src,N,"smooth",v0,"slp",b,"delta",dl,round(time.time()-t0),flush=True)
