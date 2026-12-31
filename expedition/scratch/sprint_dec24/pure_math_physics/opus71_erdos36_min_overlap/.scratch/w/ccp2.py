from ccp import *
nf=int(sys.argv[1]);T=float(sys.argv[2]);seed=int(sys.argv[3])
rng=np.random.default_rng(seed)
fr0=list(range(1,29))+[m+.5 for m in range(1,16)]
F=np.load("h0_12.npy")
for a in sys.argv[4:]:
    S=[float(z) if '.' in z else int(z) for z in a.split(",")];fr=sorted(set(fr0+S))
    t=time.time();res=[]
    st=mom(F,S)
    if st[0][2]<0:st=mom(1-F,S)
    r=solve(fr,(0,0),(.3905,.3905),(0.,0.),nf,3*nf,nobox=True)
    st2=({m:r["al"][m] for m in S},{m:r["be"][m] for m in S},0.)
    k=0
    while time.time()-t<T:
        s=[st,st2][k] if k<2 else ({m:st2[0][m]+rng.normal()*.012 for m in S},{m:rng.normal()*.012 for m in S},rng.normal()*.003)
        k+=1
        h,al,be,E,r=ccp(S,False,nf,fr,s,T/3,2e-7)
        if not h:continue
        res.append((round(h[-1],6),len(h),round(float(E),4),{m:(round(float(al[m]),4),round(float(be[m]),4)) for m in S}))
    res.sort(key=lambda z:z[0]);print(S,"min",res[0],"others",[x[0] for x in res[1:]],flush=True)
