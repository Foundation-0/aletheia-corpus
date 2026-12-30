# untrusted float exploration
import math, random
def run(P,Q,init,N=20000):
    g=[init[0],3*init[1],9*init[2]]
    for n in range(N):
        g.append(3*g[n+2]+9*P(n)*g[n+1]+27*Q(n)*g[n])
        m=max(abs(x) for x in g[-3:])
        if m>1e100:
            g=[x/m for x in g]  # renormalise (signs preserved)
            g=[0.0]*(len(g)-3)+g[-3:] if False else g
    return g
def signchanges(P,Q,init,N=6000):
    a,b,c=init[0],3*init[1],9*init[2]; sc=[];last=None
    for n in range(N):
        d=3*c+9*P(n)*b+27*Q(n)*a
        a,b,c=b,c,d
        m=max(abs(a),abs(b),abs(c))
        if m>1e100: a,b,c=a/m,b/m,c/m
        s= a>0
        if last is not None and s!=last: sc.append(n+1)
        last=s
    return sc
P1=lambda x:-1/3+1/(x+1)
Qfail=lambda x:1/27-2/(2*x+1)      # q1=-1 < -p1/3
Qok=lambda x:1/27-2/(18*x+1)       # q1=-1/9 > -1/3
random.seed(1)
for name,Q in [("fail",Qfail),("ok",Qok)]:
    for t in range(4):
        init=[random.uniform(0.5,1.5) for _ in range(3)]
        sc=signchanges(P1,Q,init)
        print(name,len(sc),sc[-5:])
