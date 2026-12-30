import sys
sys.setrecursionlimit(100000)
OPS=[0]
def add1(p,q):
    r=[]
    for i in range(max(len(p),len(q))):
        a=p[i] if i<len(p) else None; b=q[i] if i<len(q) else None
        if a is None: r.append(b)
        elif b is None: r.append(a)
        else: OPS[0]+=1; r.append(a+b)
    return r
def smul1(c,p): OPS[0]+=len(p); return [c*a for a in p]
def mul1(p,q):
    if not p: return []
    return add1(smul1(p[0],q),[0]+mul1(p[1:],q))
def add2(p,q):
    r=[]
    for i in range(max(len(p),len(q))):
        if i>=len(p): r.append(q[i])
        elif i>=len(q): r.append(p[i])
        else: r.append(add1(p[i],q[i]))
    return r
def neg2(p): return [smul1(-1,a) for a in p]
def mul2(p,q):
    if not p: return []
    return add2([mul1(p[0],b) for b in q], [[]]+mul2(p[1:],q))
def pow2(p,n):
    r=[[1]]
    for _ in range(n): r=mul2(r,p)
    return r
X=[[],[1]]; Y=[[0,1]]
def c(n): return [[n]]
def add(a,b): return add2(a,b)
def sub(a,b): return add2(a,neg2(b))
mul=mul2; pw=pow2
def J(q,u): return mul(sub(mul(q,u),c(1)),sub(u,c(1)))
def H(q,z,t):
    A=add(add(c(1),mul(pw(q,3),z)),mul(pw(q,6),pw(z,2)))
    b=sub(add(mul(pw(q,4),pw(z,2)),mul(add(q,c(1)),z)),c(1))
    a=sub(mul(pw(q,3),z),c(1)); v=sub(mul(pw(q,4),z),c(1)); f=sub(mul(pw(q,10),pw(z,3)),c(1))
    m=sub(mul(A,f),mul(v,t))
    p=add(mul(mul(mul(c(4),q),a),sub(mul(mul(A,sub(A,c(1))),f),mul(mul(mul(c(2),sub(A,c(1))),v),t))),mul(pw(v,2),pw(t,2)))
    return add(mul(mul(mul(mul(p,z),add(q,c(1))),sub(mul(pw(q,2),z),c(1))),pw(v,2)),
      mul(mul(c(4),a),add(sub(mul(mul(m,sub(m,v)),J(q,mul(q,z))),mul(mul(mul(mul(c(2),b),m),v),J(q,mul(pw(q,5),pw(z,2))))),mul(mul(mul(b,add(b,c(1))),pw(v,2)),J(q,mul(pw(q,9),pw(z,3)))))))
def cc(q): return add(add(sub(sub(mul(c(2),pw(q,5)),mul(c(2),pw(q,4))),pw(q,3)),mul(c(3),q)),c(1))
for name,qs,ys in [('shifted',add(X,c(2)),add(Y,c(1))),('plain',X,Y)]:
    OPS[0]=0
    G=mul(c(-2),H(qs,pw(ys,2),mul(cc(qs),pw(ys,3))))
    print(name,'ops',OPS[0],'outer len',len(G),'max inner',max(len(r) for r in G), 'maxbits', max((abs(x).bit_length() for r in G for x in r), default=0))
