from collections import Counter, defaultdict, deque
from functools import cache
import sys, itertools
n=int(sys.argv[1])
p={6:1,7:0,8:7}[n]
V=tuple(range(n)); L=tuple(i for i in V if i!=p)
adj=tuple(tuple(j for j in V if (min(i,j),max(i,j)) in [(0,2),(1,3)]+[(k,k+1) for k in range(2,n-1)]) for i in V)
d={6:(1,2,2,3,2,1),7:(2,2,3,4,3,2,1),8:(2,3,4,6,5,4,3,2)}[n]
h=sum(d)
O=(0,)*n
def w(k=0):
    x=list(O)
    if k:
        for i in str(k): x[int(i)-1]+=1
    return tuple(x)
def label(x):
    a=''.join((str(i+1)*x[i]) for i in L)
    return (a or '_') + (f'({x[p]})' if x[p] else '')
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sr(x,i):
    y=list(x)
    y[i]=-x[i]
    for j in adj[i]:y[j]+=x[i]
    return tuple(y)
def twist(x,k):
    y=list(x); y[p]+=k; return tuple(y)
def dual(x):return twist(x,-dot(x,d))
def bb(x,I=V):
    x=tuple(a+1 for a in x);k=0
    while True:
        for i in I:
            if x[i]==0:return None
            if x[i]<0:
                x=sr(x,i);k+=1
                break
        else:return tuple(a-1 for a in x),k
def makeRoots(I):
    R={w(i+1) for i in I}
    q=list(R)
    for a in q:
        for i in I:
            if sum(a[j] for j in adj[i])>2*a[i]:
                b=add(a,w(i+1))
                if b not in R:
                    R.add(b);q.append(b)
    return R
R=makeRoots(L)
from math import prod
@cache
def dim(x):return prod(dot(x,a)+sum(a) for a in R)//prod(sum(a) for a in R)
# Demazure character
@cache
def ch(x):
    if x[p]!=0:return {twist(y,x[p]):m for y,m in ch(twist(x,-x[p])).items()}
    roots=tuple(tuple(2 if i==j else -1 if j in adj[i] else 0 for j in V) for i in V)
    rho=(1,)*n
    C={x:1}
    while True:
        i=next((j for j in L if rho[j]>0),None)
        if i==None:break
        rho=sr(rho,i)
        D=Counter()
        for a,m in C.items():
            b=a
            if b[i]<0:
                b=sr(a,i)
                for _ in range(-a[i]-1):
                    b=sub(b,roots[i]);D[b]-=m
            else:
                for _ in range(a[i]+1):
                    D[b]+=m;b=sub(b,roots[i])
        C=+D
    assert sum(C.values())==dim(x)
    return C
@cache
def mul0(a,b):
    if dim(a)>dim(b):a,b=b,a
    M=Counter()
    for x,m in ch(a).items():
        t=bb(add(x,b),L)
        if t:
            y,k=t
            M[y]+=(-1)**k*m
    assert all(m>=0 for m in M.values())
    return +M
def mul(a,b):
    return {twist(x,a[p]+b[p]):m for x,m in mul0(twist(a,-a[p]),twist(b,-b[p])).items()}
