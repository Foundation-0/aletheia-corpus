from fractions import Fraction as F
import random
def D(S): return {tuple(a-b if a>b else 0 for a,b in zip(x,y)) for x in S for y in S}
for w in range(1,6):
    L=2*w*w; S=[(a,b) for a in range(L+1) for b in range(L+1) if abs(a+b-L)<=w]
    d=len(D(S)); print(w,len(S),4*w**3+w*w+w+1,d,6*w*w-w+1, d**3/len(S)**2)
bad=0
for _ in range(20000):
    k=random.randint(1,7); S=random.sample([(a,b) for a in range(k) for b in range(k)],random.randint(1,min(k*k,14)))
    n=len(S);a=len({x for x,_ in S});b=len({y for _,y in S})
    P=max(len({(max(x[0]-y[0],0),max(x[1]-y[1],0)) for x in S}) for y in S)
    if n*n+a*n>2*a*b*P: bad+=1
print("bad",bad)
e={1:F(1)};arg={}
for d in range(2,33):
    s,a=min((e[a]+e[d-a],a) for a in range(1,d//2+1)); e[d]=s/(1+s);arg[d]=(a,d-a)
    print(d,arg[d],e[d],float(e[d]),float(F(d,2*d-1)))
