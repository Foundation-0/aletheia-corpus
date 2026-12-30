"""Fixed-seed exact falsification searches. No submission inputs."""
from exact import (F,zero,scale,plus,diff,vec,dot,d2,power,footcheck,pairs,check,counts,
                   comb,isqrt,threshold,radical,linear,joint,ar,lift,prod,combinations,quad,phi)
from witness import active,negative
from random import Random

seed=590023
stream=Random(seed)
def rand(a,b): return stream.randrange(a,b+1)
def pt(d,n=5): return tuple(F(rand(-n,n),rand(1,3)) for i in range(d))
def root(x):
    x=F(x)
    m=10**36
    j=isqrt((x.numerator*m*m)//x.denominator)
    return F(j,m),F(j+1,m)
def fd_bounds(terms):
    k=len(terms)-1
    lo=hi=0
    for j,(x,y) in enumerate(terms):
        c=(-1)**(k-j)*comb(k,j)
        lo+=min(c*x,c*y)
        hi+=max(c*x,c*y)
    return lo,hi
def kernels():
    # Pushforward atoms for A, positive steps of h for B, and boxes strictly inside for A3.
    for k in range(2,10):
        for trial in range(50):
            t=F(rand(-50,15),7)
            h=F(rand(1,20),11)
            for r in [k,k-1]:
                b=rand(2*r-2,2*r+5)
                def kernel(s):
                    if s<=0: return 0,0
                    z=s**(b//2)
                    return (z,z) if b%2==0 else scale(z,root(s))
                v=fd_bounds([kernel(t+j*h) for j in range(r+1)])
                check(v[1]>=0,'fd no negative')
                if v[0]<0: counts['fd indeterminate']+=1
                else: counts['fd certified']+=1
            # If Q lies strictly inside, all arguments are positive. Sample arbitrary squared slacks.
            w=F(rand(1,60),rand(1,12))
            v=fd_bounds([scale((w+j*h)**(k-2),root(w+j*h)) for j in range(k+1)])
            check(v[1]<0,'A3 finite difference',v)
    # Sharp radial example. Canceled factors are positive and common across all levels.
    for k in range(3,9):
        n=2*k+2
        h=F(1,10**(k+2))
        eps=h*h
        terms=[]
        for j in range(k+1):
            x=max(F(0),j*h-n*eps**2)
            y=j*h
            low=x**(k-2)*root(x)[0]
            high=(1+k*h)**n*y**(k-2)*root(y)[1]
            terms.append((low,high))
        lo,hi=fd_bounds(terms)
        check(hi<0,'B below threshold',k,lo,hi)
        print('b=2k-5 cone k',k,'negative, normalized upper <',-((-hi*10**(k*k+3*k))//1),'* 10^-',k*k+3*k)
def union3(x,r):
    # Exact volume / pi, upper envelope of circular slices on the axis.
    cuts={a+s*b for a,b in zip(x,r) for s in [-1,1]}
    for i,j in pairs(x):
        cuts.add(F(x[j]**2-x[i]**2+r[i]**2-r[j]**2,2*(x[j]-x[i])))
    cuts=sorted(cuts)
    ans=0
    for a,b in zip(cuts,cuts[1:]):
        mid=F(a+b,2)
        t,c=max((u*u-(mid-p)**2,j) for j,(p,u) in enumerate(zip(x,r)))
        if t>0:
            ans+=r[c]**2*(b-a)-F((b-x[c])**3-(a-x[c])**3,3)
    return ans
def line():
    for i in range(450):
        n=rand(2,11)
        r=[F(rand(1,18),rand(1,4)) for j in range(n)]
        x=[F(0)]
        y=[F(0)]
        for j in range(1,n):
            gap=rand(1,20)*F(1,3) if i%3 else r[j-1]+r[j]
            x.append(x[-1]+gap)
            y.append(y[-1]+gap+F(rand(0,6),5))
        if i%5==0: y=[(-1)**j*(100*j) for j in range(n)]
        check(all(abs(x[j]-x[k])<=abs(y[j]-y[k]) for j,k in pairs(x)),'line expansion')
        a=union3(x,r)
        b=union3(y,r)
        check(a<=b<=sum(F(4,3)*z**3 for z in r),'A volume',x,y,r,a,b)
        counts['strict volume' if a<b else 'equal volume']+=1
def triangles():
    for i in range(1000):
        d=rand(2,6)
        a,b,c=pt(d),pt(d),pt(d)
        if a==b: b=plus(a,vec(d,0))
        if i%3==0: c=plus(a,scale(F(rand(-7,9),3),diff(b,a)))
        R=[F(rand(1,300),rand(1,6)) for j in range(3)]
        if i%7==0: R=[R[0]]*3
        footcheck([a,b,c],R)
        if c!=a and c!=b:
            vals=[phi(d2(x,y),d2(x,z),d2(y,z),s,t,u)
                  for x,y,z,s,t,u in [(a,b,c,*R),(c,a,b,R[2],R[0],R[1]),(b,c,a,R[1],R[2],R[0])]]
            check(min(vals)<=0 and sum(vals)<=0,'triangle obstruction')
def varied():
    for trial in range(125):
        d=rand(2,5)
        n=rand(3,8)
        p=[]
        while len(p)<n:
            v=pt(d)
            if trial%4==0: v=v[:1]+zero(d-1)
            if trial%4==1: v=v[:2]+zero(d-2)
            if v not in p: p.append(v)
        q=[plus(scale(2,v),scale(F(1,1000),pt(d))) for v in p]
        R=[F(rand(1,120),rand(1,4)) for v in p]
        if trial%5==0: R=[dot(x,x)+1 for x in p]
        check(all(d2(p[i],p[j])<d2(q[i],q[j]) for i,j in pairs(p)),'random expansion')
        linear(p,q)
        v=lift(p,q,F(rand(1,5),rand(1,4)))
        for T in combinations(range(n),3):
            u,w,y=(threshold(P,R,T) for P in (p,v,q))
            check(u<=w<=y,'triple threshold',p,q,R,T,u,w,y)
            if u<=0<w: counts['lost triple']+=1
            if y<=0: counts['persistent triple']+=1
        for i,j in pairs(p):
            f=radical(v,R,[i,j])
            # Hold a common shift strictly below the minimax threshold for any excluded third ball.
            for l in range(n):
                if l in (i,j): continue
                if power(f,v[l],R[l])<power(f,v[i],R[i])<=0:
                    check(threshold(p,R,[i,j,l])<=0,'no omitted cutter')
        S=sorted(stream.sample(range(n),rand(2,n)))
        check(joint(p,q,S)==ar([v[i] for i in S]),'subset rank')
        linear(p,[pt(d) for i in range(n)])
def families():
    for i in range(36):
        a=rand(4,12)
        negative(a,a+rand(1,2),F(1,rand(12,100)),10000,False)
    for i in range(10):
        active(rand(3,4),rand(80,130),F(1,rand(9,14)),10**7,False)
    # Try both signs of slope, flip projection lengths through the ownership transition.
    for i in range(160):
        h=F(rand(1,30),20)
        z=rand(1,100)
        p=[(2,h),(1,h),(0,0)]
        q=[(2,h),(1,-h),(0,0)]
        R=[dot(x,x)+1000 for x in p]
        R[0]+=z
        ans=quad(p,q,R,0,1,2)
        m=F(rand(1,99),rand(1,99))
        v=lift(p,q,m)
        f=radical(v,R,[0,1])
        observed=2*d2(v[0],v[1])*(power(f,v[0],R[0])-power(f,v[2],R[2]))
        check(observed>=ans,'ownership min')
        counts['strict owner' if ans>0 else 'ownership rejected']+=1
if __name__=='__main__':
    print('seed',seed,flush=True)
    kernels()
    line()
    triangles()
    varied()
    families()
    print('PASS',sum(counts.values()),dict(sorted(counts.items())))
