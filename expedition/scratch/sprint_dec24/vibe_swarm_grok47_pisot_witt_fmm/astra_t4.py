"""Certify the Tetranacci Lucas formulas from finite graph data."""
from astra_graph import Clock, trace, lucas

F = [1,-1,-3,3,-2,0,14,-8,-12,6,3,-1,-1,1]
B = [1,0,0,0,-2,-1]
C = [1,0,0,0,-4,1,0,0,4,-2,1]

def mul(A,B):
    P=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):P[i+j]+=a*b
    return P

def L(P,n):
    return lucas(n,{j:-x for j,x in enumerate(P) if j})

def formula(n):
    f,b,c=L(F,n),L(B,n),L(C,n)
    assert (b-2*c)%3==0
    D=f-2*c+7-6*(n%2==0)-4*(n%4==0)
    U=f+2*((b-2*c)//3)+1-6*(n%2==0)+2*(n%4==0)
    return D,U

def outside(G):
    """Remove the two first-return components and check their full monodromy."""
    taken=set()
    branch=[w for w,row in G.items() if len(row)>1]
    assert len(branch)==2
    for w in branch:
        root=set([w])
        returns=[]
        for v,p,d in G[w]:
            length=1
            while v!=w:
                assert length<=5
                root.add(v)
                (v,q,d),=G[v]
                p=tuple(p[i] for i in q)
                length+=1
            returns.append((length,p))
        assert sorted(returns)[:2]==[(4,(0,1,2))]*2
        assert sorted(returns)[2] in [(5,(1,2,0)),(5,(2,0,1))]
        assert not taken.intersection(root)
        taken.update(root)
    return {w:v for w,v in G.items() if w not in taken}

def check_period(G):
    """The four-step iterate fixes every remaining vertex and every strand."""
    for w in G:
        v=w;p=tuple(range(len(w)))
        for _ in range(4):
            (v,q,d),=G[v]
            p=tuple(p[i] for i in q)
        assert v==w and p==tuple(range(len(w)))

def verify():
    clock=Clock('T4')
    clock.pairs()
    G=clock.configs(2)
    assert len(G)==26
    # trace(...,p=0) performs no endpoint subtraction, and D at r=2 has weight 1.
    a=[v[1] for v in trace(G,2,0,len(G))]
    P=[1]
    for i in range(1,len(G)+1):
        x=-sum(P[i-j]*a[j] for j in range(1,i+1))
        assert x%i==0
        P.append(x//i)
    Q=F
    assert P==Q+[0]*(len(P)-len(Q))
    print('det(I-zA)',Q)
    # Fourier determinant for the two nontrivial C3 characters.
    assert C==[x+y for x,y in zip(mul(B[:5],B[:5])+[0,0],[0]*5+B[:5]+[1])]
    small=[]
    for r in range(2,7):
        G=clock.configs(r)
        if r==2:G={}
        if r==3:G=outside(G)
        check_period(G)
        z=trace(G,r,4,4)[1:]
        small.append([(d,u) for e,d,u in z])
        print('r',r,'outside contribution minus endpoints',small[-1])
    assert not clock.configs(7)
    assert [tuple(map(sum,zip(*row))) for row in zip(*small)]==[(7,1),(1,-5),(7,1),(-3,-3)]
    # Extra direct check. The proof only needs the finite identities above.
    N=60
    totals=[trace(clock.configs(r),r,4,N) for r in range(2,7)]
    for n in range(1,N+1):
        d,u=formula(n)
        assert (d,u)==tuple(sum(row[n][k] for row in totals) for k in [1,2])
        if n<=8:print(n,d,u)
    print('D and U checked through',N)

if __name__=='__main__':verify()
