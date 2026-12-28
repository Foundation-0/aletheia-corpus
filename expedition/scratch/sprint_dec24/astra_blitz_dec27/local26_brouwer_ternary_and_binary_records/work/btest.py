from fast import *
for (q,n,d),(a,b) in sorted(qa.items()):
 if q!=2 or a==b:continue
 rr=[r[:1]+r[1::2] for r in qlp(n,d,2)]
 v,u=solve(rr)
 cc=[(i,r[:1]+r[1::2]) for i,r in qcuts(n,d,q,b)]
 print(n,d,b,float(v),float(solve(rr+[r for i,r in cc])[0]))
