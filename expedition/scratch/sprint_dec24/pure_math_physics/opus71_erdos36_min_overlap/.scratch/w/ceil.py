from pol import *
np.seterr(all="ignore")
kind=sys.argv[1];K=int(sys.argv[2]);S=[int(z) for z in sys.argv[3].split(",")];Om=.3806;nf,nM=int(sys.argv[4]),int(sys.argv[5])
fr=list(range(1,K+1))
if kind=="h":fr+=[m+.5 for m in range(1,K)]
if kind=="t":fr=[m*4/4.2 for m in range(1,K+1)]+[2]
if kind=="q":fr+=[m/4 for m in range(5,4*K) if m%4]
fr=sorted(set(fr+S));P=Prob(fr,S,nf,nM,Om);pl=Pol(P);out=[]
for a in map(float,sys.argv[6].split(",")):
    d=np.full(P.nd,1e-4);c=np.zeros(P.nd);c[1]=a
    R=P.solve(c-d,c+d);C=P.clean(R[0]);v0=Om+C["V"]
    for k in range(5):
        D,vv,n=pl.run(C,d,1200)
        if D["V"]>C["V"]:C=D
        else:break
    out.append((a,round(R[1],6),round(v0,6),round(Om+C["V"],7)))
print(kind,K,S,(nf,nM),out,flush=True)
