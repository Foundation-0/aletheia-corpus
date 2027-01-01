"""Exact relative BGG rank checks for E8. Execute in four separate processes."""
from blocks8 import *
from verify import pairs,rank
import time,resource
def systems(a,b,t):
    G=defaultdict(lambda:defaultdict(lambda:defaultdict(list)))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            for z,k,v,m in pairs(x,y,t):G[z][k][v].append((i,j,m))
    return G
def toomega(v):
    return twist(tuple(-a for a in v),dot(v,d))
def real(x,y):
    u=sub(y,x);m=-dot(u,d)
    if m<=0:return False
    if any(k%m for k in u):return False
    return tuple(k//m for k in u) in ch(D)
def rootdiff(x,y):
    u=sub(x,y);r=dot(u,d)
    v=rtcoords(sub(u,tuple(r*c for c in roots[p])))
    t=tuple(z//2 for z in v)+(r,)
    assert tuple(sum(k*r[q] for k,r in zip(t,roots)) for q in V)==u
    return t
@cache
def bgg(x,y):
    t=rootdiff(x,y)
    assert min(t)>=0
    mu=twist(x,t[p]-x[p])
    lower={};raiseM={O:[{}]};basis={O:[{():1}]}
    for v in itertools.product(*(range(k+1) for k in t)):
        if v==O:continue
        W=tuple(mu[j]-sum(k*r[j] for k,r in zip(v,roots)) for j in V)
        P={};J={};A=[];C=[]
        for i,r in enumerate(v):
            if r==0:continue
            u=sub(v,w(i+1));B=[]
            for a,col in enumerate(raiseM[u]):
                z={(i,a):W[i]+2}
                for (j,b),c in col.items():
                    for k,s in lower[i,sub(u,w(j+1))][b].items():z[j,k]=z.get((j,k),0)+c*s
                z={k:g for k,g in z.items() if g}
                row,a0=echelon(z,P)
                coeff={J[k]:u for k,u in a0.items()}
                if row:
                    k=min(row);h=Fraction(1,row[k]);P[k]=scale(row,h);J[k]=len(A)
                    M={(i,)+m:z for m,z in basis[u][a].items()}
                    for j,s in coeff.items():plus(M,C[j],-s)
                    C.append(scale(M,h));coeff[len(A)]=row[k];A.append(P[k])
                B.append(coeff)
            lower[i,u]=B
        raiseM[v]=A;basis[v]=C
    R=defaultdict(dict)
    for a,g in enumerate(raiseM[t]):
        for (j,b),z in g.items():
            if j!=p:R[j,b][a]=z
    v,=kernel(R.values(),range(len(basis[t])))
    op={}
    for i,c in v.items():plus(op,basis[t][i],c)
    return op
@cache
def splitop(x,y):
    W=defaultdict(Fraction)
    for a,c in bgg(x,y).items():
        for k in range(1<<len(a)):
            R=tuple(i for j,i in enumerate(a) if (k>>j)&1)
            if R and R[0]!=p:continue
            L=tuple(i for j,i in enumerate(a) if not (k>>j)&1)[::-1]
            W[R,L]+=c*(-1)**len(R)
    return tuple((R,L,m) for (R,L),m in W.items() if m)
class Module:
 def __init__(self,card):
    T,A=card;self.T=tuple(T);self.X=tuple(map(cut,T))
    self.U=defaultdict(list);self.V=defaultdict(list)
    for (i,j),v in A.items():self.U[i].append((j,v));self.V[j].append((i,v))
 @cache
 def chains(self,u,r,back):
    if not r:return [(u,(self.X[u],),1)]
    Z=[]
    for j,c in (self.V if back else self.U)[u]:
        for k,V,a in self.chains(j,r-1,back):
            Z.append((k,V+(self.X[u],) if back else (self.X[u],)+V,c*a))
    return Z
def lower(v,u,x,word,chain):
    for i in word:
        if not u:break
        if i==p:
            y=chain[0];chain=chain[1:]
            v,u=N(x,y).apply(v,u);x=y
        else:
            u=mult(model(x).down[i,v],u);v=cut(sub(v,roots[i]))
    return v,u
@cache
def right(X,R):return lower(neg(X[0]),{0:1},X[0],R,X[1:])
@cache
def one(x,y,X,Y,g):
    H=highs(X[-1],Y[0],cut(x))[g]
    T={}
    for R,L,c in splitop(x,y):
        if R.count(p)!=len(X)-1:continue
        v,u=right(X,R)
        if not u:continue
        v,u=H.apply(v,u)
        if not u:continue
        v,u=lower(v,u,Y[0],L,Y[1:])
        if u:
            assert v==sub(cut(y),X[0])
            plus(T,u,c)
    return T
def block(U,V1,x,y,i,j,g,target):
    z={};r=dot(sub(x,y),d)
    for a in range(r+1):
        for s,X,c in U.chains(i,a,True):
            for t,Y,b in V1.chains(j,r-a,False):
                if (s,t) not in target:continue
                for k,u in one(x,y,X,Y,g).items():
                    e=y,s,t,k
                    v=z.get(e,0)+u*c*b
                    if v:z[e]=v
                    elif e in z:del z[e]
    return z
def calc(U,V1,S,T):
    edges=[(x,y) for x in S for y in T if real(x,y)]
    for x in S:
        for y in T:assert x[:7]!=y[:7]
    classes={x:{x} for x in [*S,*T]}
    for x,y in edges:
        assert y not in classes[x]
        K=classes[x]|classes[y]
        for k in K:classes[k]=K
    cols=[]
    for x,Z in S.items():
        for i,j,m in Z:
            for g in range(m):
                C={}
                for v,y in edges:
                    if x!=v:continue
                    assert len(highs(U.X[i],V1.X[j],cut(x)))==m
                    D=block(U,V1,x,y,i,j,g,{(s,t) for s,t,_ in T[y]})
                    plus(C,D)
                cols.append(C)
    return rank(cols)
def verify(U,V1,i,j,t):
    G=systems(U.T,V1.T,t);J=0
    expect=(0 if t==0 and i==j else {5:10,9:18,14:28}.get(t) if i==j==8 else None)
    if expect is not None:assert O in G
    for z,R in G.items():
        rs=[];ds=[];prev=0
        for k in range(max(R)+1):
            src=R.get(k,{});tar=R.get(k+1,{})
            d=sum(m for S in src.values() for _,_,m in S)
            r=calc(U,V1,src,tar) if src and tar else 0
            rs.append(r);ds.append(d);J+=d
            if d-prev-r!=int(z==O and k==expect):
                raise AssertionError("FAIL",i,j,t,label(z),k,ds,rs,expect)
            prev=r
    return J,len(G)
def timer():return time.strftime('%H:%M:%S'),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
@cache
def strength(x,y):
    v=sub(x,y)
    W=[]
    while any(v[i]<0 for i in L):
        i=next(i for i in L if v[i]<0)
        assert v[i]==-1
        v=cut(sr(v,i));W.append(i)
    assert v==P
    h=val(x,[N(x,y)]+list(reversed(W)))
    assert set(h)=={0}
    return h[0],(-1)**len(W)
def reverse(card):
    a,A=card
    B={}
    for (i,j),v in A.items():
        x,y=cut(a[i]),cut(a[j])
        s,l=strength(x,y);t,_=strength(y,x)
        B[j,i]=v*Fraction(l*s,t)
    return list(map(dual,a)),B
def cost(A,B,x):return sum(rtcoords(add(B,sub(cut(x),A))))//2
def graph(U,V1,S,T):
    assert all(x[:7]!=y[:7] for x in S for y in T)
    edges=[(x,y) for x in S for y in T if real(x,y)]
    G=defaultdict(set)
    for x,Z in S.items():
        for i,j,m in Z:
            assert m==1
            for v,y in edges:
                if x!=v:continue
                F={(s,t) for s,t,_ in T[y]}
                r=dot(sub(x,y),d)
                for a in range(r+1):
                    for s,X,c in U.chains(i,a,True):
                        for t,Y,b in V1.chains(j,r-a,False):
                            if (s,t) in F:G[x,i,j].add((y,s,t))
    return G
def mc(u,v,a,b):
    x,i,j=a;y,s,t=b
    A,B=u.X[i],v.X[j]
    C,D=u.X[s],v.X[t]
    def adjust(A,B,x):return cost(A,B,x) if B[f]>=4 else 0
    c=max(adjust(A,B,x),adjust(C,D,y))
    h=max(adjust(B,A,x),adjust(D,C,y))
    return c,h
def matched(U,V1,DV,DU,G):
    G={a:set(b) for a,b in G.items() if b}
    rank=0
    while G:
        H=defaultdict(set)
        for a,K in G.items():
            for b in K:H[b].add(a)
        A=[(x,next(iter(B))) for x,B in G.items() if len(B)==1]+[(next(iter(B)),x) for x,B in H.items() if len(B)==1]
        if not A:break
        a,b=min(A,key=lambda e:(min(mc(U,V1,*e)),e))
        x,i,j=a;y,s,t=b
        c,h=mc(U,V1,a,b)
        if c<=h:ok=block(U,V1,x,y,i,j,0,{(s,t)})
        else:ok=block(DV,DU,x,y,j,i,0,{(t,s)})
        if ok:
            rank+=1
            G={x:y-{b} for x,y in G.items() if x!=a and y-{b}}
        else:
            print("Zero",a,b,flush=True)
            G[a].remove(b)
            if not G[a]:del G[a]
    return rank
def main(i,j):
    cards=systemcards()
    U,V1=map(Module,[cards[i],cards[j]])
    DU,DV=map(Module,[reverse(cards[i]),reverse(cards[j])])
    totals=Counter()
    for t in range(int(i<j),15):
        print(i,j,t,*timer(),flush=True)
        expected=0 if not t and i==j else {5:10,9:18,14:28}.get(t) if i==j==8 else None
        G=systems(U.T,V1.T,t)
        if expected is not None:assert O in G
        totals['cases']+=1;totals['complexes']+=len(G)
        for z,R in G.items():
            prev=0
            for k in range(max(R)+1):
                S=R.get(k,{});T=R.get(k+1,{})
                assert all(m==1 for A in S.values() for _,_,m in A)
                d=sum(len(X) for X in S.values());totals['mult']+=d
                if not k and not t and z==O and i==j:r=calc(U,V1,S,T)
                elif S and T:r=matched(U,V1,DV,DU,graph(U,V1,S,T))
                else:r=0
                if d-prev-r!=int(k==expected and z==O):raise AssertionError(i,j,t,label(z),k,d,prev,r)
                prev=r
    print('Done',i,j,totals,*timer(),flush=True)
def complete(jobs):
    K=systemcards()
    M=list(map(Module,K))
    @cache
    def du(i):return Module(reverse(K[i]))
    totals=Counter()
    for i,j,r in jobs:
        if not r:a,b=M[i],M[j]
        else:a,b=du(j),du(i)
        print("start",i,j,r,*timer(),flush=True)
        for t in range(int(i<j),15):
            s,l=verify(a,b,i,j,t)
            totals["cases"]+=1;totals["mult"]+=s;totals["complexes"]+=l
    print('Done',totals,bgg.cache_info(),one.cache_info(),*timer())
if __name__=='__main__':
    Jobs={1:[],2:[],3:[]}
    H=[5,8]
    for i in range(9):
        for j in range(9):
            if i in H and j in H:continue
            if i==j==7:Jobs[3].append((i,j,False));continue
            if 7 in (i,j) and (i in H or j in H):Jobs[2].append((i,j,i==7));continue
            Jobs[1].append((i,j,j in H+[7]))
    mode=int(sys.argv[2])
    if mode==4:
        for i,j in [(5,5),(5,8),(8,5),(8,8)]:main(i,j)
    else:complete(Jobs[mode])
