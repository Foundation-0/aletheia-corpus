import json
def deg(a): return a.bit_length()-1
def mod(a,b):
    while a and deg(a)>=deg(b): a^=b<<(deg(a)-deg(b))
    return a
def gcd(a,b):
    while b: a,b=b,mod(a,b)
    return a
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1;b>>=1
    return r
P=lambda *e: __import__('functools').reduce(lambda x,y:x^(1<<y),e,0)
def cm(L,a,b): return deg(gcd(gcd(a,b),(1<<L)|1))
print("GB254",cm(127,P(0,15,20,28,66),P(0,58,59,100,121)))
print("GB126",cm(63,P(0,1,14,16,22),P(0,3,13,20,42)))
print("L7", cm(7,P(0,1,3),P(0,2,3)), cm(7,P(0,1,3),P(0,1,3)))
for L in (2,4,8,12): print("even",L,cm(L,P(0,1),P(0,1)),cm(L,P(0,2),P(0,2)), cm(L,P(0,1,2,3),P(0,2)))
for e in (0,1):
    d=1
    for i in range(20):
        a=pow(13,i,41); p=P(a)^P(41-a)^e; d=mul(d,p)
    d^=1; print("layered",e,deg(d),deg(gcd(d,(1<<41)|1)))
# BB cyclic: x=t^9,y=t^7 Z7xZ9?
import itertools
doc=json.load(open('../../qldpc_break150/deliverable/codes/p127.json'))
def solve(rows,n,targets):
    # find x with rows.x = e_t ; eliminate with row tracking on pivot cols
    m=len(rows); R=[ (sum(1<<c for c in r)) for r in rows]
    aug=[1<<i for i in range(m)]
    piv=[]
    r=0
    for c in range(n):
        p=next((i for i in range(r,m) if R[i]>>c&1),None)
        if p is None: continue
        R[r],R[p]=R[p],R[r]; aug[r],aug[p]=aug[p],aug[r]
        for i in range(m):
            if i!=r and R[i]>>c&1: R[i]^=R[r]; aug[i]^=aug[r]
        piv.append(c); r+=1
        if r==m: break
    print("rank",r)
    out=[]
    for t in targets:
        out.append(sum(1<<piv[i] for i in range(m) if aug[i]>>t&1))
    return out
res={}
for k in ("H_X","H_Z"):
    rows=doc[k]
    sols=solve(rows,1270,[i*127 for i in range(4)])
    # H x = e_{(i,0)}; column (j,r): block polynomial sum t^r
    res[k]=[[ (s>>(127*j))&((1<<127)-1) for s in sols] for j in range(10)]
    print(k,[[hex(v) for v in row] for row in res[k]][:2])
    # shift table
    tab=[[None]*10 for _ in range(4)]
    for i in range(4):
        for q in rows[i*127]: tab[i][q//127]=q%127
        for r in range(127): assert sorted(rows[i*127+r])==sorted(j*127+(r+s)%127 for j,s in enumerate(tab[i]) if s is not None)
    res[k+"_tab"]=tab; print(tab)
json.dump(res,open('p127cert.json','w'))
