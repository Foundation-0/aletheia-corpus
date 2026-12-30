"""Extra tests and complete examples, independent of the submitted sources."""
from exact import (F,plus,scale,zero,diff,vec,d2,dot,pairs,power,ar,joint,check,
                   linear,rank,lift,classify,radical,vsum,solve,prod,counts,phi,cm)

def active(m=4,H=100,h=F(1,10),K=10**6,verbose=True):
    d=m+2
    E=[vec(d,i) for i in range(d)]
    U=E[:2]+[scale(-1,u) for u in E[:m-2]]
    p=[zero(d)]+[scale(F(1,2),v) for v in E[:2]]
    q=p.copy()
    for u,w in zip(U,E[2:]):
        a=plus(scale(2,u),scale(h,w))
        p.extend([a,plus(u,scale(h,w))])
        q.extend([a,diff(u,scale(h,w))])
    R=[dot(x,x)+K+(H if i>=3 and i%2==1 else 0) for i,x in enumerate(p)]
    check(all(dot(x,x)<r for x,r in zip(p+q,R+R)),'B common')
    C={(3+2*i,4+2*i) for i in range(m)}
    check(all(d2(q[i],q[j])-d2(p[i],p[j])==(4*h*h if (i,j) in C else 0)
              for i,j in pairs(p)),'B expansion')
    hard=classify(p,q,R)
    check(set(hard)==C and all(d+2<r==d+m<=d+4 and z>0 for r,z in hard.values()),'B separates A')
    v=lift(p,q,1)
    for i,j in C:
        w=E[2+(i-3)//2]
        x=w+scale(1+F(H,2*h),w)
        values=[power(x,y,r) for y,r in zip(v,R)]
        check(values[i]==values[j]<min(0,*(t for a,t in enumerate(values) if a not in (i,j))),'B open wall')
        check(power(radical(v,R,[i,j]),v[i],R[i])<0,'B real disk')
    if verbose:
        print('Active B dimension',d,'joint',joint(p,q),'changed pairs (rank, min Phi)',hard,
              'wall point power',values[i])
    return p,q,R

def small():
    e,f,g=[vec(3,i) for i in range(3)]
    x=scale(F(3,2),e)
    p=[zero(3),e,x]+[plus(x,scale(F(j,4),w)) for w in [f,g] for j in (1,-1)]
    q=[scale(2,w) for w in p]
    for i,v in zip([2,3,5],[e,f,g]):
        q[i]=plus(q[i],scale(F(1,100),v))
    R=[25,1]+[F(1,100)]*5
    check(all(d2(q[i],q[j])>d2(p[i],p[j]) for i,j in pairs(p)),'small strict')
    hard=classify(p,q,R)
    check(set(hard)=={(0,1)} and hard[0,1][0]==6 and hard[0,1][1]>0,'small separates')
    print('Contained B dimension 3, hard pairs (rank, min Phi)',hard)

def negative(a=4,c=5,eps=F(1,10),K=100,verbose=True):
    e,f,g=[vec(3,i) for i in range(3)]
    p=[e,scale(-1,e)]
    q=[scale(c,y) for y in p]
    for u,w in zip([e,f,g],[f,g,scale(-1,plus(f,g))]):
        for sign in (1,-1):
            p.append(scale(2*sign,u))
            q.append(plus(scale(a,p[-1]),w))
    check(all(d2(q[i],q[j])>d2(p[i],p[j]) for i,j in pairs(p)),'A3 expansion')
    v=lift(p,q,1)
    R=[K+dot(x,x)-(eps if j>=2 else 0) for j,x in enumerate(v)]
    check(all(dot(x,x)<r for x,r in zip(p+v,R+R)) and joint(p,q)==6,'A3 influence')
    check(vsum(v[2:])==zero(6) and v[0]==scale(-1,v[1]),'A3 balance')
    V=[]
    for j in range(2,8):
        A=[v[0]]+[scale(2,v[i]) for i in range(2,8) if i!=j]
        x=solve(A,[0]+[eps]*5)
        check(x is not None and dot(x,x)<K,'A3 inside')
        gaps=[power(x,y,r)-power(x,v[0],R[0]) for y,r in zip(v,R)]
        check(gaps==[6*eps if i==j else 0 for i in range(8)],'A3 vertex')
        V.append(x)
    M=max(dot(x,x) for x in V)
    check(ar(V)==5 and K-M>1 and prod(F(1,2)-i for i in range(2))<0,'A3 open negative')
    # sqrt(t+1)+sqrt(t-1)<2sqrt(t) iff t^2-1<t^2 for t>1.
    check(all((K-dot(x,x))**2-1 < (K-dot(x,x))**2 for x in V) and M<K-1,'A3 strict concavity')
    if verbose: print('Negative wall d=3, K',K,'squared vertex norms',*(dot(x,x) for x in V),'max',M,'radii squared',*R)
    return p,q,R

def flaws():
    E=[vec(3,i) for i in range(3)]
    p=[scale(i,E[0]) for i in range(5)]
    q=[zero(3)]+[scale(10,u) for u in E+[scale(-1,E[0])]]
    check(all(d2(q[i],q[j])>d2(p[i],p[j]) for i,j in pairs(p)),'C1 expansion')
    a,b,r,I=linear(p,q)
    check((a,b,r,r-a)==(1,3,4,3),'C1 equivalence false')
    print('C1 counterexample',a,b,r,I)
    # Collinear fixed squared offsets make three walls identical at separation parameter 1.
    p=[(-1,0),(0,0),(1,0)]
    R=[2,1,2]
    for i,j in pairs(p):
        check(radical(p,R,[i,j])==(0,0) and power((0,1),p[i],R[i])==0,'triple facet')
    speeds=[abs(p[i][0]-p[j][0]) for i,j in pairs(p)]
    check(sum(speeds)==4 and speeds[1]==2,'double counted facet')
    # With a'=0 the pushforward is the atom of mass one at zero.
    P=[(-1,0),(1,0)]
    check(ar(P)==1 and power(radical(P,[2,2],[0,1]),P[0],2)==-1,'atomic wall')
    # Degenerate triangle, no radical centre, nonzero Phi.
    check(cm(1,4,1)==0 and phi(1,4,1,1,1,1)==-4,'degenerate coordinate')
    print('Triple facet sum',sum(speeds),'physical',speeds[1],'collinear Phi',phi(1,4,1,1,1,1))
if __name__=='__main__':
    flaws()
    small()
    active(3)
    active(4)
    negative()
    print('PASS',sum(counts.values()),dict(sorted(counts.items())))
