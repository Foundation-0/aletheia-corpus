from fractions import Fraction as F

def trim(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    return p
def add(a,b):
    n=max(len(a),len(b)); r=[F(0)]*n
    for i in range(len(a)): r[i]+=a[i]
    for i in range(len(b)): r[i]+=b[i]
    return trim(r)
def sub(a,b): return add(a,[-x for x in b])
def mul(a,b):
    if not a or not b: return []
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return trim(r)
def scale(a,c): return trim([x*F(c) for x in a])
def deriv(a): return trim([a[i]*i for i in range(1,len(a))])
def evalp(a,x): 
    r=F(0)
    for c in reversed(a): r=r*x+c
    return r
def divmodp(a,b):
    a=trim(a); b=trim(b)
    if not b: raise ZeroDivisionError
    q=[F(0)]*max(0,len(a)-len(b)+1)
    r=list(a)
    while len(r)>=len(b) and r:
        d=len(r)-len(b); c=r[-1]/b[-1]
        q[d]=c
        for i in range(len(b)): r[d+i]-=c*b[i]
        r=trim(r)
    return trim(q),trim(r)
def gcdp(a,b):
    a=trim(a); b=trim(b)
    while b:
        _,r=divmodp(a,b); a,b=b,r
    if a:
        lc=a[-1]; a=[x/lc for x in a]
    return trim(a)
def oddpart(a):
    a=trim(a)
    if len(a)<=1: return [F(1)] if a else []
    g=gcdp(a,deriv(a))
    f,_=divmodp(a,g)
    v=oddpart(g)
    h=gcdp(f,v)
    fh,_=divmodp(f,h); vh,_=divmodp(v,h)
    u=mul(fh,vh)
    if u:
        lc=u[-1]; u=[x/lc for x in u]
    return trim(u)
def sturm_chain(p):
    p=trim(p)
    if not p: return []
    ch=[p, deriv(p)]
    while ch[-1] and len(ch[-1])>0:
        _,r=divmodp(ch[-2],ch[-1])
        if not r: break
        ch.append(scale(r,-1))
        if len(ch[-1])<=1: break
    return ch
def sign_at(p,x):
    v=evalp(p,x)
    return (v>0)-(v<0)
def variations(chain,x):
    s=[sign_at(p,x) for p in chain]
    s=[v for v in s if v!=0]
    return sum(1 for i in range(len(s)-1) if s[i]*s[i+1]<0)
def roots_open(p,a,b):
    p=trim(p)
    if len(p)<=1: return 0
    ch=sturm_chain(p)
    return variations(ch,F(a))-variations(ch,F(b))
def div_linear(p,r):
    # divide by (s - r)
    q=[F(0)]*max(0,len(p)-1)
    rem=list(p)
    for i in range(len(rem)-1,0,-1):
        c=rem[i]; q[i-1]=c
        rem[i-1]+=c*r
    assert rem[0]==0
    return trim(q)
def stable(T,a,b):
    # T polynomial, test |T|<=2 on [a,b] closed; a<b
    A=F(a); B=F(b)
    res={}
    for sgn,name in [(1,'2-T'),(-1,'2+T')]:
        # P = 2 + sgn*T ; for 2-T sgn=-1 ; for 2+T sgn=+1
        P=add([F(2)],[F(sgn)*c for c in T])
        P=trim(P)
        if not P: res[name]=True; continue
        Q=P
        # divide all (s-a),(b-s)
        while evalp(Q,A)==0: Q=div_linear(Q,A)
        while evalp(Q,B)==0: Q=div_linear(Q,F(-1)*B) if False else None
        # divide by (b-s) = -(s-b); use root B
        while evalp(Q,B)==0: Q=scale(div_linear(Q,B),-1) if False else None
        # careful: divide by (b-s) = -(s-b): div_linear by (s-B) then multiply by -1
        res[name]=(Q,)
    return res

# Let's just test T witness properly with a helper that divides (s-a) and (b-s)
def strip_endpoints(P,A,B):
    Q=trim(P)
    while Q and evalp(Q,A)==0:
        Q=trim(div_linear(Q,A))
    while Q and evalp(Q,B)==0:
        # divide by (b-s) = -(s-b): g = -(Q/(s-B))
        q=trim(div_linear(Q,B))
        Q=scale(q,-1)
    return Q
def stable_full(T,a,b):
    A=F(a); B=F(b)
    if A==B:
        return abs(evalp(T,A))<=2
    out={}
    for sgn,name in [(-1,'2-T'),(1,'2+T')]:
        P=trim(add([F(2)],[F(sgn)*c for c in T]))
        if not P: out[name]=(True,'zero'); continue
        Q=strip_endpoints(P,A,B)
        if not Q: out[name]=(True,'all endpoints'); continue
        if evalp(Q,A)<=0 or evalp(Q,B)<=0:
            out[name]=(False,'endpoint sign'); continue
        U=oddpart(Q)
        rc=roots_open(U,A,B) if len(U)>1 else 0
        out[name]=(rc==0,f'roots={rc}')
    return out

T=[F(1),F(-5),F(6),F(-2)]
print("T witness", stable_full(T,0,2))
# verify factorization
for a in range(-3,4):
    for b in [1,2,3]:
        s=F(a,b); x=s-1
        assert evalp(T,s)==x*(1-2*x*x)
print("factor ok")
# unstable witness T1 = -1+9s-2s^3 on [0,2]
T1=[F(-1),F(9),F(0),F(-2)]
print("T1", stable_full(T1,0,2), "T1(1)=",evalp(T1,F(1)))
T2=[F(2),F(3),F(-2),F(-1)]
print("T2", stable_full(T2,0,1), "T2(1/2)=",evalp(T2,F(1,2)))
# trace matrices
def mm(A,B):
    n=len(A); k=len(B); m=len(B[0])
    return [[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
def Hs(s): return [[F(1),F(0)],[F(s),F(1)]]
def trace_prod(A,B,C,s):
    M=mm(mm(mm(mm(mm(Hs(s),A),Hs(-s)),B),Hs(s)),C)
    return M[0][0]+M[1][1]
A=[[F(1),F(1)],[F(0),F(1)]]
B=[[F(-2),F(1)],[F(-1),F(0)]]
C=[[F(-1),F(2)],[F(0),F(-1)]]
for s in [F(0),F(1),F(2),F(1,2),F(-1)]:
    print("trace witness",s,trace_prod(A,B,C,s),evalp(T,s))
A1=[[F(1),F(2)],[F(0),F(1)]]
B1=[[F(-1),F(-1)],[F(-1),F(-2)]]
C1=[[F(-1),F(-1)],[F(1),F(0)]]
for s in [F(0),F(1),F(2),F(1,2),F(-1)]:
    print("trace T1",s,trace_prod(A1,B1,C1,s),evalp(T1,s))
