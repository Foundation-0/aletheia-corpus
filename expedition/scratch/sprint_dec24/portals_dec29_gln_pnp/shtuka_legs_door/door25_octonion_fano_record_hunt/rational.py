"""Exact local moves and structured starts. Run from the search scratch directory."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd,lcm
from random import Random
from collections import defaultdict,Counter
from functools import lru_cache

@lru_cache(200000)
def primitive(x):
    g=gcd(*x)
    if not g:return 0,x
    if next(v for v in x if v)<0:g=-g
    return g,tuple(t//g for t in x)

def term(w,*vectors):
    out=[]
    for v in vectors:
        g,u=primitive(tuple(v))
        if not g:return None
        out.append(u)
        w*=g
    return (w,*out) if w else None

def replace(t,i,v,c):
    x=list(t[1:])
    x[i-1]=v
    return term(c,*x)

def raw(L):
    return [term(Q(1,d),a,b,c) for d,a,b,c in L]

def export(L):
    return [[w.denominator,list(a),list(b),[w.numerator*x for x in c]] for w,a,b,c in L]

def move(a,b,i,p):
    # a + p b with denominator cleared.
    r=p.numerator
    s=p.denominator
    vec=tuple(x*s+y*r for x,y in zip(a[i],b[i]))
    return replace(a,i,vec,a[0]/s)

def legal(t,domain):
    if t is None:return True
    if domain=='Z' and t[0].denominator!=1:return False
    return max(abs(t[0].numerator),t[0].denominator)<=10**8 and max(abs(o) for v in t[1:] for o in v)<=3000

def compare(L,base):
    def tensor(L):
        S=defaultdict(int)
        for w,*v in L:
            for (i,x),(j,y),(k,z) in product(*[[(i,x) for i,x in enumerate(a) if x] for a in v]):
                S[i,j,k]+=w*(x*y*z)
        return {k:v for k,v in S.items() if v}
    if tensor(L)!=tensor(base):raise ArithmeticError("endpoint")

def walk(L,domain,seed,rounds):
    rng=Random(seed)
    vals=[Q(-1),Q(1)]
    if domain=='Q':vals.extend([Q(-1,2),Q(1,2),Q(-2),Q(2)])
    best=L
    count=Counter()
    for outer in range(rounds):
        curr=best[:]
        for step in range(80):
            groups=defaultdict(list)
            for a,t in enumerate(curr):
                for i in (1,2,3):groups[i,t[i]].append(a)
            pairs=[(i,a,b) for (i,_),g in groups.items() for a,b in combinations(g,2)]
            reducers=[(i,a,b) for i,a,b in pairs if curr[a][i%3+1]==curr[b][i%3+1]]
            if reducers and rng.randrange(3):
                # A split also creates pairs sharing just one slot. Occasionally
                # defer the inverse merge so an isolated start can escape.
                loose=[(i,a,b) for i,a,b in pairs if sum(x==y for x,y in zip(curr[a][1:],curr[b][1:]))==1]
                if loose:reducers,pairs=[],loose
            if reducers:
                i,a,b=rng.choice(reducers)
                j=(i+1)%3+1
                t=move(curr[a],curr[b],j,curr[b][0]/curr[a][0])
                if not legal(t,domain):break
                curr.pop(b)
                if t:curr[a]=t
                else:curr.pop(a)
                count['merges']+=1
                if len(curr)<len(best):best=curr[:]
            elif len(curr)<len(best)+3 and (not pairs or rng.randrange(9)==0):
                a,b=rng.sample(range(len(curr)),2)
                i=rng.randrange(1,4)
                q=rng.choice(vals)
                A,B=curr[a],curr[b]
                C=move(A,B,i,q)
                D=replace(A,i,B[i],-q*A[0])
                if not C or not all(legal(t,domain) for t in (C,D)):continue
                curr[a]=C
                curr.append(D)
                count['splits']+=1
            elif pairs:
                i,a,b=rng.choice(pairs)
                if rng.randrange(2):a,b=b,a
                j,k=i%3+1,(i+1)%3+1
                A,B=curr[a],curr[b]
                if rng.randrange(2):
                    x,y=rng.choice([(x,y) for x,y in zip(A[j],B[j]) if y])
                    q=Q(-x,y) if x else rng.choice(vals)
                else:q=rng.choice(vals)
                C=move(A,B,j,q)
                D=move(B,A,k,-q*A[0]/B[0])
                if not all(legal(t,domain) for t in (C,D)):continue
                if not C or not D:raise ArithmeticError('missed reduction')
                if rng.randrange(3) and (len(groups[j,A[j]])+len(groups[k,B[k]])-2 >
                                         len(groups[j,C[j]])+len(groups[k,D[k]])):continue
                curr[a],curr[b]=C,D
                count['flips']+=1
            else:break
        if outer%100==0:compare(curr,L)
    compare(best,L)
    print(domain,len(L),len(best),dict(count),flush=True)
    return best

def quaternion(O):
    # Walsh transform on C2^2 with four signed corrections.
    H=[]
    for h in range(4):
        u=[(-1)**((h&i).bit_count()) for i in range(4)]
        H.append(term(Q(1,4),u,u,[-1]+u[1:]))
    E=[[int(i==j) for i in range(4)] for j in range(4)]
    for i,j in ((0,0),(1,3),(2,1),(3,2)):
        H.append(term(Q(2 if i==0 else -2),E[i],E[j],E[i^j]))
    def embed(x,block,conj):
        u=[x[0]]+[-t if conj else t for t in x[1:]]
        if block:u[3]*=-1
        return [0]*4+u if block else u+[0]*4
    out=[]
    for s,a,b,c in H:
        out.extend([term(s,embed(a,0,0),embed(b,0,0),embed(c,0,0)),
                    term(-s,embed(b,1,0),embed(a,1,1),embed(c,0,0)),
                    term(s,embed(b,0,0),embed(a,1,0),embed(c,1,0)),
                    term(s,embed(a,1,0),embed(b,0,1),embed(c,1,0))])
    compare(out,O)
    return H,out

def fano_start(L,O):
    # Add diagonal products and Karatsuba scalar/imaginary products.
    E=[[int(i==j) for i in range(8)] for j in range(8)]
    M=[term(w,[0,*a],[0,*b],[0,*c]) for w,a,b,c in L]
    M.append(term(Q(1),E[0],E[0],[1]+[-1]*7))
    for i in range(1,8):
        a=[1]+E[i][1:]
        M.extend([term(Q(-1),E[i],E[i],a),term(Q(1),a,a,E[i])])
    compare(M,O)
    return M

def zorn_start(Z):
    # e11,e22,u1,v1 are an ordinary M2. Replace their eight atoms by Strassen.
    sub=[0,2,3,1]
    def emb(x):
        y=[0]*8
        for i,k in enumerate(sub):y[k]=x[i]
        return y
    L=[term(Q(1,d),emb(a),emb(b),emb(c)) for d,a,b,c in D['M222']]
    with open('freshZ22') as f:
        next(f)
        for line in f:
            v=list(map(int,line.split()))
            if any(v[8*i+j] for i in range(3) for j in range(4,8)):
                L.append(term(Q(1),v[:8],v[8:16],v[16:]))
    compare(L,Z)
    return L

def unit_change(L):
    # Columns of Z <- split units, inverse = transpose / 2.
    def transform(x):return (x[0]+x[1],x[2]-x[3],x[4]-x[5],x[7]-x[6],
                             x[0]-x[1],-x[2]-x[3],-x[4]-x[5],-x[6]-x[7])
    return [term(c/2,*map(transform,t)) for c,*t in L]

if __name__=='__main__':
    D=json.load(open('D.json'))
    S={k:raw(D[k]) for k in ['O24','O26','O29','F21','F24','Z22']}
    S['F20']=raw(json.load(open('F20.json')))
    for k,path in [('Z21','smallsZ22-2.21'),('F22','sF24-3.22'),('F21T','sF24-5.21'),('O28','sO29-3.28')]:
        with open(path) as f:
            n=int(next(f).split()[0])
            S[k]=[term(Q(1),v[:n],v[n:n*2],v[n*2:]) for v in (list(map(int,l.split())) for l in f)]
    S['H8'],S['CD32']=quaternion(S['O24'])
    S['Z31']=zorn_start(S['Z22'])
    S['split21']=unit_change(S['Z21'])
    for k in ('F20','F21','F21T'):S['extend'+k]=fano_start(S[k],S['O24'])
    for k,L in list(S.items()):
        if k=='H8':continue
        for domain in (['Q','Z'] if all(t[0].denominator==1 for t in L) else ['Q']):
            print(k,end=' ')
            best=walk(L,domain,142503,450)
            if len(best)<len(L):json.dump(export(best),open(k+domain+'-drop.json','w'))
