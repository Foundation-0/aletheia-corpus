from six import *
q=0
I=tuple(i for i in V if i!=q)
J=tuple(i for i in I if i!=p)
rho=(1,)*n
rt=roots
def z(i,k):return twist(w(i),k)
def ytw(x,k):return (x[0]+k,)+x[1:]
def dominant(x,A):return all(x[i]>=0 for i in A)
def degree(x):return dot(d,x)
@cache
def anchors(j,s):
    # s is a rational weight, recorded as its numerator.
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
    assert len(set(R.values()))==len(R)=={p:72,q:27}[j]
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
    # P_{1,2} bundle of weight b+t*omega2 tensored by q^*U_a, then pushed to X.
    assert dominant(b,J) and dominant(a,I)
    out=set()
    for x in restricted_Y(a):
        for u in product_J(b,x):
            r=bb(twist(u,t),L)
            if r:out.add(r[0])
    return out

X0={z(i,t) for i in [0,1,6,11,66] for t in range(11)}|{z(4,t-1) for t in range(10)}
def narrow(X,ops,K):
    while True:
        old=len(X)
        for b in ops:
            for a in sorted(X):
                if abs(degree(a)-10)>21 or dim(a)>10000:continue
                U={y for v in branch(w(b),V,L) for y in mul(a,v)}-X
                if U and len({degree(y) for y in U})==1:
                    X.update(U)
                    K.append((a,b))
        if old==len(X):break
    return X
def addfib(H,show=False):
 old=len(H)
 for b in [0,3,4,5,6,66,33,55,44,36,46,56]:
    Z=anchors(q,101)
    for t in range(-3,11):
        ok=next((s for s in range(-11,11) if all(projected(w(b),t,ytw(a,s))<=H for a in Z)),None)
        if ok is None:continue
        if show:print('OK',b,t,ok,flush=True)
        for a in [0,2,3,4,5,6,22,23,26,33,34,36,44,45,46,55,56,66,666,222]:
          for i in range(-15,12):
            U=projected(w(b),t,ytw(w(a),i))-H
            if U and len({degree(y) for y in U})==1:
                H.update(U)

                if show:print('added',b,t,ok,a,i,list(map(label,U)))
 print('fib',len(H)-old)

ops=[1,6,2,3,5,4,11,66]
B=narrow(X0.copy(),ops,[])
D={ytw(x,3-max(y[0] for y in anchors(q,101))) for x in anchors(q,101)}
assert len(D)==27 and w(111) in D
Z=D-{w(111)}
assert all(bb(ytw(a,-3)) is None for a in Z)
assert all(projected(O,6,a)<=B for a in Z)
assert projected(O,6,w(111))=={z(111,6)}
assert bb(ytw(O,-9),L)==(z(666,-6),5)
print("Period",len(B),"generators from rectangle")
H=B|{z(111,t) for t in [0,1,2,4,5]}|{w(666)}
narrow(H,ops,[])
for i in range(4):
    old=len(H)
    addfib(H)
    Y=set(map(invol,H))
    addfib(Y)
    H.update(map(invol,Y))
    narrow(H,ops,[])
    if old==len(H):break
assert all(z(i,t) in H for i in (111,666) for t in range(11))
goal={twist(x,10) for x in anchors(p,1)}
print(len(H),"known. Missing",sorted(goal-H))
if goal-H:
    assert goal-H=={w(444)} and z(444,-1) in H
    assert all(not pairs(w(444),x,0) for x in [O,w(1),w(6),w(11),w(66),F,twist(O,1)])
    H.add(w(444))
assert goal<=H and len(goal)==72
print("All 72 attained.")
