import random,math
random.seed(1)
def D(pts,t):
    a=[0]*4;b=[0]*4;c=[0]*4
    for p,f in pts:
        x=math.cos(f-t);y=math.sin(f-t)
        k=(0 if y>=0 else 3) if x>=0 else (1 if y>=0 else 2)
        a[k]+=p*x*x;b[k]+=p*y*y;c[k]+=p*abs(x*y)
    return (a[0]+a[3])*(a[1]+a[2])+(b[0]+b[1])*(b[2]+b[3])+(c[0]+c[2]-c[1]-c[3])**2-sum(z*z for z in c)
def best(pts):
    T=[f+e for p,f in pts for e in(1e-9,-1e-9)]+[i*math.pi/2/60 for i in range(60)]
    return max(D(pts,t) for t in T)/sum(p for p,f in pts)**2
w=9;arg=None
for tr in range(1200):
    n=random.randint(2,7);P=[(random.random()**2,random.random()*2*math.pi) for _ in range(n)]
    v=best(P);s=.5
    for it in range(60):
        Q=[(abs(p+s*random.gauss(0,.3)),f+s*random.gauss(0,1)) for p,f in P]
        u=best(Q)
        if u<v:P,v=Q,u
        else:s*=.93
    if v<w:w=v;arg=P;print(tr,w,flush=True)
print("min over configs of max over frames",w,arg)
