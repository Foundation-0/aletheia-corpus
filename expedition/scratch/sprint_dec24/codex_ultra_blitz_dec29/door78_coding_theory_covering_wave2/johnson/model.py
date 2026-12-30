from math import comb,prod
from itertools import combinations,combinations_with_replacement,permutations,product
from functools import cache
from collections import defaultdict

def fall(n,r):
    return prod(range(n-r+1,n+1))

@cache
def H(m,a,i,j,t):
    return sum((-1)**(a-h)*comb(a,h)*fall(t,h)*fall(m-i-j+t,h)*fall(i-t,a-h)*fall(j-t,a-h) for h in range(a+1))

def bnd(parts,d):
    return recursive(tuple(sorted((n,min(w,n-w)) for n,w in parts if 0<w<n)),d)

@cache
def recursive(parts,d):
    if sum(w for n,w in parts)<d:return 1
    U=prod(comb(n,w) for n,w in parts)
    for k,(n,w) in enumerate(parts):
        if k and parts[k-1]==parts[k]:continue
        for z in set([w,n-w]):
            U=min(U,n*bnd(parts[:k]+parts[k+1:]+((n-1,z-1),),d)//z)
    while U>=2:
        DD=0
        for n,w in parts:
            a,b=divmod(U*w,n)
            DD+=U*U*w-((n-b)*a*a+b*(a+1)**2)
        if DD >= d*U*(U-1):break
        U-=1
    return U

def accumulate(f,a,t):
    for j,c in a.items():f[j]+=c*t

def lin(*pairs):
    f=defaultdict(int)
    for t,a in pairs:accumulate(f,a,t)
    return dict((i,c) for i,c in f.items() if c)

def splits(k):
    if not k:yield ();return
    for p in splits(k-1):
        for j in range(len(p)):
            yield p[:j]+(p[j]+(k-1,),)+p[j+1:]
        yield p+((k-1,),)

class Model:
    def __init__(self,n,D,w,M):
        self.n=n; self.D=D;self.w=w;self.M=M
        d=D//2
        self.shells=ss=[0]+list(range(d,w+1))
        self.triples=triples=[]
        self.keys=keys=[]
        for i,j,k in combinations_with_replacement(ss,3):
            for t in range(max(0, w-i-j),min(w-k,n-i-j-k)+1):
                h=len(keys)
                keys.append((i,j,k,t))
                for a,b,c in sorted(set(permutations((i,j,k)))):
                    triples.append((a,b,c,t,h))
        self.ones=O={0:1}
        self.pair=P={i:{keys.index((0,i,i,w-i)):1} for i in ss}
        self.E=E=[]
        self.I=I=[]
        self.B=B=[];self.block_labels=[];self.split_labels=[]
        E.append(lin(*[(1,P[i]) for i in ss],(-M,O)))
        for i in ss[1:]:
            E.append(lin(*[(1,{h:1}) for a,b,c,t,h in triples if i==a],(-M,P[i])))
        for h in range(1,len(keys)):I.append({h:1})
        for a in range(1,w+1):
            I.append(lin(*[(H(n,a,w,w,w-i),P[i]) for i in ss]))
    def blocks(self,out=False):
        w,n=self.w,self.n
        for a in range(w//2+1):
            for b in range(min(w,(n-w)//2)+1):
                for flag in range(1+int(out)):
                    rows=[i for i in (range(w+1) if flag else self.shells) if a<=i<=w-a and b<=i<=n-w-b]
                    if not rows:continue
                    blocks={(i,j):defaultdict(int) for j in rows for i in rows if i<=j}
                    for i,j,k,t,h in self.triples:
                        if (i,j) in blocks:
                            blocks[i,j][h]+=(-1)**flag*H(w,a,i,j,t+i+j-w)*H(n-w,b,i,j,w-k-t)
                    if flag:
                        for (i,j),mat in blocks.items():
                            for k in self.shells:
                                for t in range(max(0,w-i-j,w-i-k,w-j-k),min(w-i,w-j,w-k,n-i-j-k)+1):
                                    count=comb(w-k,t)*comb(k,w-i-t)*comb(k,w-j-t)*comb(n-w-k,i+j+t-w)
                                    accumulate(mat,self.pair[k],count*H(w,a,i,j,t+i+j-w)*H(n-w,b,i,j,w-k-t))
                    B=[lin((1,m)) for m in blocks.values()]
                    self.B.append((len(rows),B))
                    self.block_labels.append((a,b,flag))
    def split(self,maxparts=4):
        w,n,d=self.w,self.n,self.D//2
        for i in self.shells[1:]:
            sizes=(w-i,i,i,n-w-i)
            seen=set()
            for p in splits(4):
                if not 2<=len(p)<=maxparts:continue
                ns=tuple(sum(sizes[x] for x in e) for e in p)
                groups=defaultdict(lambda:defaultdict(int))
                for a,b,c,t,h in self.triples:
                    if i!=a or not b*c:continue
                    s=(t,w-b-t,w-c-t,b+c+t-w)
                    ws=tuple(sum(s[x] for x in e) for e in p)
                    groups[ws][h]+=1
                for ws,g in groups.items():
                    cap=bnd(tuple(zip(ns,ws)),d)
                    if cap>=self.M-2:continue
                    z=lin((cap,self.pair[i]),(-1,g))
                    key=tuple(sorted(z.items()))
                    if key not in seen:
                        self.I.append(z);seen.add(key)
                        self.split_labels.append((i,p,ws,cap))
    def moments(self):
        n,w,d,M=self.n,self.w,self.D//2,self.M
        for a in range(w-d+1):
            for b in range(n-w-d+1):
                if a+b<1:continue
                c0=comb(n,a)*comb(n-a,b)
                c1=comb(w,a)*comb(n-w,b)
                c2=lin(*[(comb(w-i,a)*comb(n-w-i,b),p) for i,p in self.pair.items()])
                c3=lin(*[(comb(t,a)*comb(n-i-j-k-t,b),{h:1}) for i,j,k,t,h in self.triples])
                U=min(M,bnd(((n-a-b,w-a),),d))
                h=M*c1//c0
                for l in sorted(set(range(min(U+1,h+3)))|{U-1}):
                    self.I.append(lin((M,c2),(l*(l+1)*c0-(2*l+1)*M*c1,self.ones)))
                    self.I.append(lin((1,c3),(-2*l-1,c2),(l*(l+1)*c1,self.ones)))
                    self.I.append(lin((-M,c3),(M*(U+2*l+1),c2),(U*l*(l+1)*c0-M*(U*(2*l+1)+l*(l+1))*c1,self.ones)))
