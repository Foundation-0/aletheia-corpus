from ccp import *
nf=int(sys.argv[1]);sym=int(sys.argv[2]);rng=np.random.default_rng(5)
fr=list(range(1,41))+[m+.5 for m in range(1,30)]
r=solve(fr,(0,0),{2:(.3905,.3905)},{2:(0.,0.)},nf,3*nf,nobox=True,concave=(2,),sym=bool(sym));b=r["val"]
for a in sys.argv[3:]:
    S=[int(z) for z in a.split(",")];out=[]
    for k in range(4):
        g=.03 if k else 0
        s=({m:r["al"][m]+rng.normal()*(g if m!=2 else .1*g) for m in S},{m:(r["be"].get(m,0)+rng.normal()*(g if m>2 else 0))*(not sym) for m in S},0.)
        h,al,be,E,_=ccp(S,bool(sym),nf,fr,s,5,2e-7)
        if h:out.append(round(min(h[1:] or h),6))
    print("sym" if sym else "gen",S,"base",round(b,6),"->",sorted(out),flush=True)
