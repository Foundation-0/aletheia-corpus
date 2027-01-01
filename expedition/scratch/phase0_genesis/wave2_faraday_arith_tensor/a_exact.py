"""Exact image of all nonconstant binary words, LSB first.
Each interned node stores children for 0 and 1 and an empty-word flag."""
from functools import cache
import time
start=time.process_time_ns()
N=75
nodes=[(0,0,0),(0,0,1)]
index={v:k for k,v in enumerate(nodes)}
def node(a,b,c):
    t=a,b,c
    if t not in index:
        index[t]=len(nodes)
        nodes.append(t)
    return index[t]
@cache
def union(i,j):
    if i==j or not i or not j:return i or j
    a,b,c=nodes[i];d,e,f=nodes[j]
    return node(union(a,d),union(b,e),c|f)
@cache
def image(i,x,u,h,g):
    # Current x, first bit u, incoming carries h and g.
    if i==0:return 0
    v=[0,0]
    for y in (0,1):
        t=(x+y+h)//2
        z=x+(y^t)+g
        d=image(nodes[i][y],y,u,t,z//2)
        if y==u and nodes[i][2]:d=union(d,1)
        v[z%2]=union(v[z%2],d)
    return node(*v,0)
@cache
def count(i,k):
    if not i:return 0
    if k==0:return nodes[i][2]
    return min(N+1,count(nodes[i][0],k-1)+count(nodes[i][1],k-1))
def refresh(root):
    global nodes,index
    union.cache_clear()
    image.cache_clear()
    count.cache_clear()
    old=nodes
    nodes=[(0,0,0),(0,0,1)]
    index={v:k for k,v in enumerate(nodes)}
    remap={0:0,1:1}
    def visit(i):
        if i not in remap:
            a,b,c=old[i]
            remap[i]=node(visit(a),visit(b),c)
        return remap[i]
    result=visit(root)
    old.clear()
    return result
def step(x,n):
    r=(x>>1)|((x&1)<<(n-1))
    return (x+(r^((x^r^(x+r+1))>>1)))% (1<<n)
H={n:max(n//2*2,n+(n-3).bit_length()-4) for n in range(3,N+1)}
for n,h in H.items():
    p=(n-1)|1
    seed=(1<<p)-2
    for j in range((n-1).bit_length()):
        x=2
        for _ in range((1<<j)+j-1):
            x=step(x,n)
        assert x==(1<<((1<<j)+1))-2,(n,j,x)
    orbit=set()
    x=seed
    while x not in orbit:
        assert len(orbit)<p and 0<x<(1<<n)-1
        orbit.add(x)
        x=step(x,n)
    assert len(orbit)==p and x==seed
    if n>=11:
        x=2
        for t in range(h):
            assert x not in orbit
            x=step(x,n)
        assert x in orbit
# full, contains a one, contains a zero
full,one,zero=1,0,0
for _ in range(N-1):
    full,one,zero=node(full,full,1),node(one,full,0),node(full,zero,0)
i=node(one,zero,0)
for t in range(1,max(H.values())+1):
    i=union(*[image(nodes[i][x],x,x,1,0) for x in (0,1)])
    for n,h in H.items():
        if t==h-1 or t==h:
            k=count(i,n)
            p=(n-1)|1
            assert k==p if t==h else k>p,(n,t,k,h)
    i=refresh(i)
print("A all nonconstant words, widths 3..",N,"CPU ns",time.process_time_ns()-start)
