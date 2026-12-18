"""Supplementary test of the seam lower bound on the actual public grid choices."""
from runpy import run_path
from math import gcd
from collections import Counter
from fractions import Fraction

build=run_path("replay/layout.py")["layout"]
rate=run_path("replay/arithmetic.py")["rate"]

def examine(u,v,g):
    a,b,c=u*u,v*v-u*u,u*v
    target,groups=build(u,v,g)
    def tiles():
        for start,way,end,cols,rows in sum(groups,[]):
            def at(i,j):
                return tuple(t+(r-t)*i//cols+(s-t)*j//(rows or cols) for t,r,s in zip(start,way,end))
            for i in range(cols):
                for j in range(rows or cols-i):
                    yield at(i,j),at(i+1,j),at(i,j+1)
                    if rows or i+j<cols-1:
                        yield at(i+1,j+1),at(i+1,j),at(i,j+1)
    def line(p,q):
        x=q[0]-p[0]
        y=q[1]-p[1]
        d=gcd(x,y)
        if x<0 or x==0 and y<0:
            d=-d
        return (x//d,y//d,(x*p[1]-y*p[0])//d)
    sides={line(p,q) for p,q in zip(target,target[1:]+target[:1])}
    endpoints=Counter()
    ext=total=0
    for t in tiles():
        total+=1
        lengths=[]
        for p,q in zip(t,t[1:]+t[:1]):
            dx=q[0]-p[0]
            dy=q[1]-p[1]
            length=u*(dx**2+dy**2)+v*dx*dy
            lengths.append(length)
            key=line(p,q)
            if key in sides:
                ext += length==u**3*a*a
            else:
                endpoints[p,key,p<q]+=1
                endpoints[q,key,q<p]+=1
        if sorted(lengths)!=sorted(u**3*d*d for d in [a,b,c]):
            raise ValueError((t,lengths))
    # A maximal segment endpoint has two terminating edges. At a T exactly
    # one collinear pair terminates from opposite directions on the same side
    # of the line, whereas the edge on the far side passes through it.
    # Count endpoints by their starting half-ray to distinguish these.
    if total!=g*g*b:
        raise ValueError(total)
    return ext, endpoints
print("u v g N outer_a T lower_bound")
for u in range(2,10):
    for v in range(u+1,2*u):
        if gcd(u,v)>1:
            continue
        g=v+2*((v-1)//(v-u))
        ext,ends=examine(u,v,g)
        unmatched={p for (p,k,forward),count in ends.items() if count==1}
        if any(n not in (1,2) for n in ends.values()) or 2*len(unmatched)!=sum(n==1 for n in ends.values()):
            raise ValueError('half-ray count')
        bound=rate(u,v)*(g*(u+v)+ext)
        if len(unmatched)<bound:
            raise ValueError((u,v,ext,bound,len(unmatched)))
        print(u,v,g,(v*v-u*u)*g*g,ext,len(unmatched),-(-bound//1))
