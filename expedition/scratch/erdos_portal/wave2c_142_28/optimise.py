from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr,combinations
from functools import cache
from math import factorial as f
import re,sys,json
d=int(sys.argv[1])
def basis(d,t):
    off=list(combinations(range(d+1),2))
    if t==0:return [(i,i) for i in range(d)]+off
    if t==1:return off
    return list(cwr(range(6),2))[:-1]
def start():
    a=open("hesse.txt").read().split("Symmetric 1\n",1)[1].split("\f")[0]
    for t,r in zip((0,0,1,1,2),re.split("(?:Symmetric 2|Antisymmetric [12]|Product)\n",a)):
        data=dict(zip(basis(5,t),map(int,re.findall(r'-?\d+',r))))
        yield [Q(data.get(x,0),10**15) for x in basis(d,t)]
@cache
def L(i):
    row=[Q(1)]
    for j in range(i,0,-1):row.append(-row[-1]*j*(2*j-1)/(4*(i-j+1)))
    return row[::-1]
@cache
def P(i,j):
    out={}
    for a,u in enumerate(L(i)):
        for b,v in enumerate(L(j)):
            t=abs(a-b)
            for l in range(t//2+1):
                c=Q((-1)**l*t*f(t-l-1),2*f(l)*f(t-2*l)) if t else 1
                ix=(min(a,b)+l,t-2*l)
                out[ix]=out.get(ix,0)+u*v*c
    return out
pairs=list(cwr(range(d+1),2))[:-1]
@cache
def M(i,j,k,l):
    r=[0]*len(pairs)
    for (a,b),v in P(i,j).items():
        for (c,e),w in P(k,l).items():
            t=pairs.index((min(a,c),max(a,c)))
            r[t]+=v*w*Q(f(2*a+2*c+b+e),f(2*a+2*c)*2**(b+e))
    return r
def m(i,j,k,l):
    return M(*sorted((i,j)),*sorted((k,l)))
scale=10**45
def mat(t):
    B=basis(d,t)
    T=[]
    for i,j in B:
        A=[]
        for k,l in B:
            if t==2:q=m(i,j,k,l)
            else:
                q=m(i,l,j,k)
                if i!=j and k!=l:q=[2*(a+(-1)**t*b) for a,b in zip(q,m(i,k,j,l))]
                elif i!=j or k!=l:q=[2*a for a in q]
            u=Q(f(2*i)*f(2*k),16**(i+k)) if t==0 and i==j and k==l else 0
            A.append([round(v*scale) for v in [u]+q])
        T.append(A)
    return T
def linear(M):
    n=len(M)
    for k in range(n):
        p=max(range(k,n),key=lambda a:abs(M[a][k]))
        M[p],M[k]=M[k],M[p]
        B=M[k]
        if not B[k]:B[k]=scale
        M[k]=[v*scale//B[k] for v in B]
        for a in range(k+1,n):
            x=M[a][k]
            M[a]=[v-u*x//scale for v,u in zip(M[a],M[k])]
    out=[]
    for a in range(n-1,-1,-1):out.insert(0,M[a][-1]-sum(x*y for x,y in zip(M[a][a+1:],out))//scale)
    return out
def ev(X):
    J=[ [sum(a*b for a,b in zip(l,x))//scale for l in zip(*row)] for T,x in zip(Ts,X) for row in T]
    E=[sum(a*b for a,b in zip(l,sum(X,[])))//scale for l in zip(*J)]
    return E,list(zip(*J))
def step(X,eta):
    E,J=ev(X)
    g=J[0]
    A=J[1:]
    wt=[h*h for h in weights]
    Y=[[v*scale**2//w for v,w in zip(a,wt)] for a in A]
    G=[[sum(v*w for v,w in zip(y,a))//scale for a in A] for y in Y]
    b=[sum(v*w for v,w in zip(y,g))//scale + (e-scale*(i==0))*scale//(2*eta) for i,(y,e) in enumerate(zip(Y,E[1:]))]
    z=linear([row+[v] for row,v in zip(G,b)])
    delta=[(v*scale-sum(a*b for a,b in zip(col,z)))*eta//w for col,v,w in zip(zip(*A),g,wt)]
    return [[a+delta.pop(0) for a in row] for row in X]
Ts0=[mat(t) for t in range(3)]
types=[0,0,1,1,2]
Ts=[Ts0[t] for t in types]
weights=[max(scale//1000,scale*f(i)*f(j)//(2**(i+j))) for t in types for i,j in basis(d,t)]
X=[[round(q*scale) for q in row] for row in start()]
if len(sys.argv)>3:
    old=int(sys.argv[3])
    X=[[dict(zip(basis(old,t),row)).get(x,0) for x in basis(d,t)] for row,t in zip(json.load(open("save"+str(old)+".json")),types)]
def report(X):
    E,J=ev(X)
    cost=sum(abs(v)*(f(i)*f(j))**2*4*2**(i+j) for (i,j),v in zip(pairs[1:],E[2:]))
    print(E[0]*10**14//scale,E[1]*10**14//scale,cost*10**14//scale,E[0]*10**14//(E[1]+cost),flush=True)
report(X)
for i in range(int(sys.argv[2])):
    X=step(X,scale//4)
    if i%10==0:
        save=X
        for _ in range(4):save=step(save,10**17)
        report(save)
        json.dump(save,open('save'+str(d)+'.json','w'))
