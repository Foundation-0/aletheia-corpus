from base import *
p=int(sys.argv[1]);t=time.time()
cs=[(kh,eta) for kh in (1.,1e1,1e2,1e3) for eta in (.3,.5)]
for kh,eta in cs[p::4]:
    o=setN([1e3,1e2,1e3,1e3,kh],1.3,.6,.6,.1)
    for sd in ((0,),(2,)):
        s,xs,d,xd=run(o,'TOF',0,20,2,par=eta,pop=150,it=260,seeds=sd)
        print(kh,eta,sd,'STAT %.3g FE %.3f eta %.3f |'%tuple(v[0] for v in s[:3]),'DYN %.3g FE %.3f eta %.3f cap %.2g|'%tuple(v[0] for v in d[:4]),'x%.3g'%(d[0][0]/s[0][0]),np.round(xs,3),np.round(xd,3),'f=%.3g'%np.exp(-xd[-1]),'t%.0f'%(time.time()-t),flush=True)
