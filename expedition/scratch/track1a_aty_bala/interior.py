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
A,H,U,V,B,C=[add(one,{32**i:1}) for i in range(6)]
b,c={32**4:1},{32**5:1}
spin={'41':({},one),'14':(one,{}),'42':(one,neg(one)),'24':(one,one),
      '34':(one,neg(A)),'43':(A,one),'31':(one,neg(mul(mul(H,A),U))),
      '21':(one,mul(H,V)),'12':(V,neg(one)),'13':(mul(A,U),one),
      '32':(B,neg(add(one,mul(A,b)))),'23':(mul(A,C),add(one,mul(A,c)))}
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
f=det('1234')
g=[det(S) for S in combinations('1234',3)]
print(len(f),[len(x) for x in g],flush=True)
d=add(mul(f,f),mul(mul(g[0],g[1]),mul(g[2],g[3])),-1)
print(len(d),min(d.values()),sum(v<0 for v in d.values()),max(d.values()))
def unpack(x):
    return tuple((x//(32**i))%32 for i in range(6))
from collections import Counter
print(Counter(unpack(x)[4:] for x,v in d.items() if v<0))
print(Counter(unpack(x)[1] for x,v in d.items() if v<0))
