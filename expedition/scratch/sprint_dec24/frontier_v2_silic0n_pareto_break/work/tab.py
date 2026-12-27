import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from energy import *
st=dense_stream(); m=measure('../work/sim')
print({k:(float(v) if isinstance(v,F) else {a:[float(x) for x in b] for a,b in v.items()} if isinstance(v,dict) else [float(x) for x in v]) for k,v in m.items()})
t,cd,cf,cg=clocked_poly(st); pd,ps=prover_poly(st,m)
print('leaf',float(t.leaf))
for r in (0,15,25,35,50):
    k=F(r,100)*t.leaf
    C=cd+cf+cg*2+(cf+cg)*k; P=pd+ps*(1+k)
    print(r,'bare',[round(float(P(F(q,100))/C(F(q,100))),4) for q in (0,25,50,75,90,95,99)])
    for n in (512,1024,2048,4096,8192):
        od,os_=overhead(m,n,n,4); X=P+od+os_*(1+k)
        print('   ',n,[round(float(X(F(q,100))/C(F(q,100))),4) for q in (0,25,50,75,90,95,99)],[(round(float(a),3),round(float(b),3)) for a,b in region(X-C)])
