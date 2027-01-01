"""Generation and periodicity for E7/P1. Run with argument 7 and assertions enabled."""
from lie import *
from pathlib import Path
assert n==7 and p==0
q=6
I=tuple(range(6))
J=tuple(range(1,6))
rho=(1,)*n
rt=tuple(tuple(2 if i==j else -1 if j in adj[i] else 0 for j in V) for i in V)
def z(i,k):return twist(w(i),k)
def ytw(x,k):return x[:6]+(x[6]+k,)
def dominant(x,A):return all(x[i]>=0 for i in A)
def degree(x):return dot(d,x)

@cache
def anchors(j,s):
    # s is 849/100 or 899/100, recorded as its numerator.
    stack=[((),w(j+1))]
    R={}
    for word,v in stack:
        if v in R:continue
        b=tuple(1+s*c//100 for c in v)
        for i in reversed(word):b=sr(b,i)
        x=sub(b,rho)
        assert all(c>=0 for i,c in enumerate(x) if i!=j)
        R[v]=x
        for i in V:
            if v[i]>0:stack.append((word+(i,),sr(v,i)))
    assert len(set(R.values()))==len(R)=={p:126,q:56}[j]
    return set(R.values())

@cache
def weyl_dim(x,A):
    R=makeRoots(A)
    return prod(dot(x,a)+sum(a) for a in R)//prod(sum(a) for a in R)

@cache
def longest(A):
    x=rho;word=[]
    while any(x[i]>0 for i in A):
        i=next(i for i in A if x[i]>0)
        x=sr(x,i);word.append(i)
    return word

@cache
def branch(x,A,B):
    # D_{w_A}=D_{w_B} D_{w_B w_A}. Evaluate the second factor first.
    assert dominant(x,A) and set(B)<=set(A)
    r=rho
    for i in longest(A)+longest(B):r=sr(r,i)
    word=[]
    while any(r[i]<0 for i in A):
        i=next(i for i in A if r[i]<0)
        r=sr(r,i);word.append(i)
    assert r==rho and len(word)==len(longest(A))-len(longest(B))
    C={x:1}
    for i in reversed(word):
        D=Counter()
        for u,m in C.items():
            if u[i]>=0:
                v=u
                for _ in range(u[i]+1):
                    D[v]+=m; v=sub(v,rt[i])
            else:
                v=sr(u,i)
                for _ in range(-u[i]-1):
                    v=sub(v,rt[i]); D[v]-=m
        C={u:m for u,m in D.items() if m}
    M=Counter()
    for u,m in C.items():
        b=bb(u,B)
        if b:M[b[0]]+=m*(-1)**b[1]
    assert all(v>=0 for v in M.values())
    assert sum(m*weyl_dim(u,B) for u,m in M.items())==weyl_dim(x,A)
    return +M

@cache
def restricted_Y(a):
    if a[q]:
        return {ytw(x,a[q]) for x in restricted_Y(ytw(a,-a[q]))}
    return set(branch(a,I,J))

@cache
def product_J(b,x):
    if b==O:return {x}
    M=Counter()
    for u,m in branch(b,J,()).items():
        v=bb(add(u,x),J)
        if v:M[v[0]]+=m*(-1)**v[1]
    assert all(m>=0 for m in M.values())
    assert sum(m*weyl_dim(u,J) for u,m in M.items())==weyl_dim(x,J)*weyl_dim(b,J)
    return set(+M)

@cache
def projected(b,t,a):
    # P_{1,7} bundle of weight b+t*omega1 tensored by q^*U_a, then pushed to X.
    assert dominant(b,J) and dominant(a,I)
    out=set()
    for x in restricted_Y(a):
        for u in product_J(b,x):
            r=bb(twist(u,t),L)
            if r:out.add(r[0])
    return out

def seed():
    A={z(i,t) for i in (0,7,77,777) for t in range(17)}
    A.update(z(3,t-1) for t in range(16))
    A.update(z(2,t) for t in range(16))
    for i in (5,6,33):
        A.update(z(i,t-(2 if i==33 else 0)) for t in range(15))
    return A

def period(A):
    Z={ytw(x,-4) for x in anchors(q,899)}
    end=w(7777)
    assert end in Z
    assert all(bb(ytw(a,-4)) is None for a in Z-{end})
    for t in range(8,17):
        assert all(projected(O,t,a)<=A for a in Z-{end})
        assert projected(O,t,end)=={z(7777,t)}
        r=bb(ytw(O,-14),L)
        assert r==(z(7777,-9),10)
    print('Period test passed for 9 twist values, 55 orthogonal objects each.')

B=[O,w(7),w(77),w(777),z(3,-1),z(0,1),w(2),z(2,-1),z(5,-1),z(33,-2),w(3),z(0,2)]
def shift_allowed(a):
    return not any(bb(u) for b in B for u in mul(dual(a),b))

def accept(A,U):
    missed=U-A
    assert len({degree(x) for x in missed})<=1
    A.update(missed)

def vec(s):
    u=tuple(map(int,s.split(',')))
    assert len(u)==7
    return u

def run():
    A=seed()
    assert len(A)==145
    period(A)
    dirs=set(); counters=Counter()
    started=False; stable=False
    for line in Path(__file__).with_name('complete.cert').read_text().splitlines():
        op,*args=line.split()
        counters[op]+=1
        if op=='r':
            a,b=map(vec,args)
            assert a in A and dominant(b,V)
            U={v for y in branch(b,V,L) for v in mul(a,y)}
            accept(A,U)
        elif op=='K':
            assert not started
            A.update(z(7777,t) for t in [9,10,11,12,14,15,16])
            started=True
        elif op=='f':
            b=vec(args[0]); t,s=map(int,args[1:])
            assert all(projected(b,t,ytw(x,s))<=A for x in anchors(q,899))
            dirs.add((b,t))
        elif op=='y':
            b,t,a=vec(args[0]),int(args[1]),vec(args[2])
            assert (b,t) in dirs
            accept(A,projected(b,t,a))
        elif op=='l':
            if not stable:
                assert started and all(z(7777,t) in A for t in range(8,17))
                print('Rotation stable after',sum(counters.values())-1,'rows;',len(A),'weights.')
                stable=True
            x,e=vec(args[0]),int(args[1])
            assert x in A and e in (-1,1)
            y=twist(x,e)
            assert shift_allowed(y if e==1 else x)
            A.add(y)
        else:raise ValueError(line)
    goals={twist(x,8) for x in anchors(p,849)}
    assert stable and goals<=A
    print('Fullness OK.',len(A),'weights,',len(goals),'anchors.',dict(counters))

if __name__=='__main__':run()
