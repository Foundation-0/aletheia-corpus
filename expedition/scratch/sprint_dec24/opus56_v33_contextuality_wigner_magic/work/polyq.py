from math import comb
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b,s=1):
    n=max(len(a),len(b));a=a+[0]*(n-len(a));b=b+[0]*(n-len(b));return [x+s*y for x,y in zip(a,b)]
def ppow(a,n):
    r=[1]
    for _ in range(n): r=pmul(r,a)
    return r
t=[1,-2]
err=padd(padd(padd([1],ppow(t,7),-15),ppow(t,8),15),ppow(t,15),-1); assert all(x%32==0 for x in err); err=[x//32 for x in err]
suc=padd([1],[15*x for x in ppow(t,8)]); assert all(x%16==0 for x in suc); suc=[x//16 for x in suc]
R=padd(err,pmul([0,0,0,35],suc),-1); print("err",err);print("suc",suc);print("Q15",R[:4],R[4:])
q=[1,-1]
e5=padd([0,0,0,0,0,1],pmul([0,0,5],ppow(q,3)))
d5=padd(padd(e5,pmul([0,0,0,5],ppow(q,2))),ppow(q,5))
R=padd(e5,pmul([0,0,5],d5),-1);print("e5",e5,"d5",d5,"Q5",R[:3],R[3:])
