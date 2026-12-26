import json
from fractions import Fraction as Q
src=open("rnd.py").read().split("for fn,k,d,w in")[0];exec(src)
out={}
for name,fn,k,d,w,scales in (("w3_n9","v9.log",1,3,3,(55,1000)),("w3_n9_nonobtuse","np9.log",0,3,3,(1000,)),("w3_n10","w3n10.log",0,3,3,(8,1000)),("w4_n13","sx_3_4_13.log",0,3,4,(0,1000)),("w4_n14","w4_14_d3.log",0,3,4,(5,1000)),("w5_n16","sx_3_5_16.log",0,3,5,(0,1000)),("w6_n22","sx_3_6_22.log",0,3,6,(0,1000))):
    adj,x=list(rows(fn))[k];n=len(adj);M=max(map(abs,x));t=1-Q(1,w)
    X_=lambda s:[[round(s*x[i*d+c]/M) for c in range(d)] for i in range(n)]
    for tag,s in zip(("small","sharp") if len(scales)==2 else ("sharp",),scales):
        if s==0: s=next(s for s in range(3,900) if ratio(adj,X_(s))>t)
        X=X_(s);r=ratio(adj,X);assert r>t
        mg=min(sum(a*b for a,b in zip(u,v)) for u in X for v in X)
        out[name+"_"+tag]=dict(omega=w,n=n,adj=adj,X=X,num=r.numerator,den=r.denominator)
        print(name,tag,s,r,float(r),"minGram",mg)
json.dump(out,open("witnesses.json","w"))
open("witnesses.py.txt","w").write("WITNESSES = {\n"+"".join("    %r: %r,\n"%(k,v) for k,v in out.items())+"}\n")
