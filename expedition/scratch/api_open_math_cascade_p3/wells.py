"""Rational search, scaled integer divisions. Certification is separate."""
from math import isqrt
from itertools import product
import json
from fractions import Fraction as F
S=10**15
def step(P,x,y,a):
    X=Y=A=B=C=0
    for u,v,q in P:
        i=x-u;j=y-v;r=i*i+j*j
        if not r:return
        t=q*S**(a+4)//(r**((a+4)//2)*(isqrt(r) if a%2 else 1))
        X+=i*r*t;Y+=j*r*t
        A+=((a+2)*i*i-r)*t; B+=(a+2)*i*j*t; C+=((a+2)*j*j-r)*t
    d=A*C-B*B
    if d:
        return (C*X-B*Y)//d,(A*Y-B*X)//d,d>0 and A>0
def seek(P,a,seeds):
    P=[tuple(int(v*S) for v in row) for row in P]
    out=[]
    for x,y in seeds:
        x=int(x*S);y=int(y*S)
        for it in range(25):
            v=step(P,x,y,a)
            if not v: break
            h,k,pos=v
            if abs(h)+abs(k)>20*S:break
            x+=h;y+=k
            if abs(h)+abs(k)<10000:
                if pos and all(abs(u-x)+abs(w-y)>10**8 for u,w in out):out.append((x,y))
                break
    return out
def strip(n,a):
    for h,j,k,b,c in product(range(30,116,5),[1,3,6,10,16,22],[1,5,12,20],[95,110,125,140,160],[45,55,65,75,85]):
        if n==6:
            if k!=1:continue
            T=[(-b,h),(-c,h+j),(c,h)]
            pts=T+[(-x,-y) for x,y in T]
        else:
            pts=[(-b,h),(-c,h+j),(c,h+j),(b,h),(80,-h),(0,-h-k),(-80,-h)]
        P=[(F(x,100),F(y,100),1) for x,y in pts]
        roots=seek(P,a,[(F(x,100),F(y,100)) for x in [15,40,70,95] for y in [0,h//2,-h//2]])
        good=[(x,y) for x,y in roots if x>10**8]
        if len(good)>=2:
            print(n,a,pts,good,flush=True)
            return True
if __name__=='__main__':
    for a in [2,1]:
        for n in [6,7]:print('strip',n,a,strip(n,a),flush=True)
