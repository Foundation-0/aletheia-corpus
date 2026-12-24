from itertools import combinations, permutations
def add(a,b,s=1):
    r=dict(a)
    for x,u in b.items():
        r[x]=r.get(x,0)+s*u
    return {x:v for x,v in r.items() if v}
def mul(a,b):
    r={}
    for x,u in a.items():
        for y,v in b.items():
            r[x+y]=r.get(x+y,0)+u*v
    return {x:v for x,v in r.items() if v}
def neg(a):
    return {k:-v for k,v in a.items()}
one={0:1}
A,H,U,V,L,C=[add(one,{64**i:1}) for i in range(6)]
b,c={64**5:1},{64**6:1}
spin={'41':({},one),'14':(one,{}),'42':(one,neg(one)),'24':(one,mul(A,L)),
      '34':(one,neg(A)),'43':(one,L),'31':(one,neg(mul(mul(H,A),U))),
      '21':(one,mul(mul(H,V),mul(A,L))),'12':(V,neg(one)),'13':(U,L),
      '32':(one,neg(b)),'23':(one,c)}
def row(i,S):
    P=[one]
    for j in S:
        if i==j:
            continue
        x,y=spin[i+j]
        P=[add(mul(b,x),mul(a,y)) for a,b in zip([{}]+P,P+[{}])]
    return P
def det(S):
    R=[row(i,S) for i in S]
    P={}
    for w in permutations(range(len(S))):
        sign=(-1)**sum(i>j for i,j in combinations(w,2))
        term=one
        for i,j in enumerate(w):
            term=mul(term,R[i][j])
        P=add(P,term,sign)
    return P
spin['32']=(one,neg(b))
spin['23']=(one,c)
f=det('1234')
g=[det(S) for S in combinations('1234',3)]
d=add(mul(f,f),mul(mul(g[0],g[1]),mul(g[2],g[3])),-1)
coeff=[[{} for j in range(3)] for i in range(3)]
for x,v in d.items():
    coeff[(x//64**5)%64][x//64**6][x%64**5]=v
def prod(*factors):
    r=one
    for x in factors:
        r=mul(r,x)
    return r
def sub(x,y):
    return add(x,y,-1)
B=mul(A,L)
P=mul(U,sub(sub(prod(H,B,V,V),one),mul(sub(B,one),V)))
R=mul(V,sub(sub(prod(H,A,U,U),L),mul(sub(A,L),U)))
W=add(P,R)
K=mul(sub(A,one),add(L,one))
D=sub(mul(K,P),mul(sub(B,one),W))
Z=mul(B,sub(W,prod(U,V,sub(H,one),K)))
T=mul(W,W)
H0,H1={},{}
WZ=mul(W,Z)
for i,j,a,t in [(0,0,T,{}),(1,0,mul(W,D),T),(0,1,{},T),(1,1,WZ,{}),(2,0,add(mul(D,D),WZ),mul(W,D)),(0,2,WZ,neg(mul(W,D))),(2,1,mul(Z,D),WZ),(1,2,{},WZ),(2,2,mul(Z,Z),{})]:
    H0=add(H0,mul(a,coeff[i][j]))
    H1=add(H1,mul(t,coeff[i][j]))
def stat(h):
    print(len(h),min(h.values()),sum(v<0 for v in h.values()),max(h.values()),[max((x//64**i)%64 for x in h) for i in range(5)],flush=True)
stat(H1)
stat(add(H0,mul(L,H1)))
stat(add(H0,mul(B,H1)))
def emit(p):
    print(len(p))
    for x,y in sorted(p.items()):
        print(*[(x//64**i)%64 for i in range(5)],y)
for poly in (H1,add(mul(Z,H1),mul(D,H0)),neg(H0),mul(W,H0)):
    emit(poly)
