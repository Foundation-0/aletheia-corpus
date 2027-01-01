"""Independent audit of the uniform finite test, not used by the proof.
Run in a separate working directory with numpy and python-sat installed.
Input: only the rank among 2,4,6,7,8. No files or hints from uniform.cpp.
"""
import itertools as it
import sys
import csv
import os
import multiprocessing as mp
import numpy as np
from pysat.solvers import Solver

n = int(sys.argv[1])
assert n in [2,4,6,7,8]
unit = np.eye(n,dtype=np.int64)
cartan = 2*unit
for i in range(1,n):
    cartan[i-1,i]=cartan[i,i-1]=-1
if n>4:
    cartan[0,1]=cartan[1,0]=cartan[1,2]=cartan[2,1]=0
    cartan[0,2]=cartan[2,0]=cartan[1,3]=cartan[3,1]=-1
elif n==2:
    cartan[0,1]=-3
else:
    cartan[2,1]=-2

def orbit(x, root=False):
    todo=[tuple(map(int,x))]
    seen=set(todo)
    for q in todo:
        for i in range(n):
            if root:
                c=sum(q[j]*int(cartan[i,j]) for j in range(n))
                p=q[:i]+(q[i]-c,)+q[i+1:]
            elif q[i]>0:
                p=tuple(q[j]-q[i]*int(cartan[i,j]) for j in range(n))
            else:
                continue
            if p not in seen: seen.add(p); todo.append(p)
    return seen

roots=set().union(*(orbit(x,True) for x in unit))
order=sorted(roots)
N=len(order)
assert N=={2:12,4:48,6:72,7:126,8:240}[n]
index={x:i for i,x in enumerate(order)}
R=np.asarray(order)
negative=np.arange(N)[::-1]
assert (R[negative]==-R).all()
sums=[(i,j,index[t]) for i,x in enumerate(R)
          for j,y in enumerate(R) if (t:=tuple(x+y)) in index]
# Characteristic two linear forms explicitly restricted to roots
mod2=(np.asarray(list(it.product(range(2),repeat=n)))@R.T)%2
def truth(i):return 1+int(i)
def negheight(w,i):return (2+2*w)*N+1+int(i)
def tangent(w,i):return (3+2*w)*N+1+int(i)

# Negheight is strict, in contrast to the >=0 variables in C++.
base=[]
for i in range(N):
    j=int(negative[i])
    base.extend([[truth(i),truth(j)],[-truth(i),-truth(j)]])
    for w in [0,1]:
        x,y=negheight(w,i),negheight(w,j)
        base.extend([[-x,-y],[-tangent(w,i),x],[-truth(i),-x,tangent(w,i)]])
for i,j,k in sums:
    if i<=j:base.append([-truth(i),-truth(j),truth(k)])
    for w in [0,1]:
        x,y,z=(negheight(w,t) for t in (i,j,k))
        base.extend([[x,y,-z],[-x,negheight(w,negative[j]),z],
                     [-tangent(w,i),-truth(j),y,-z,tangent(w,k)]])

def span(w, which, forms):
    for choice in set(tuple(np.flatnonzero(m&which)) for m in forms):
        yield [tangent(w,j) for j in choice]

def impossible(ai,M,K,da,db,A,B):
    fixed=[[truth(ai)]]
    for i,j,k in sums:
        if k==ai:fixed.append([-truth(i),-truth(j)])
    for w,E,F,d,lo,hi in [(0,M,K,da,A,B),(1,K,M,db,B,A)]:
        ok=(E>=0)&(F>=-d)&((E!=0)|(F>=0))
        fixed += [[-tangent(w,t)] for t in np.flatnonzero(~ok)]
        face=E==0
        fixed += list(span(w,face,mod2[mod2[:,face].any(axis=1)]))
        if min(A,B)>=0:
            good=ok & (E<=lo) & (F<=hi+d*np.maximum(lo-E-2,0))
            fixed += list(span(w,good,mod2[mod2[:,ai]==1]))
    # No common stabilizer normalization, no extra sign comparisons.
    with Solver(name=os.environ.get("SAT_ENGINE","g4"),bootstrap_with=base) as s:
        s.append_formula(fixed)
        return not s.solve()

def transport(x,al):
    # Move each normal in this batch and its copy of the root together.
    # Apply every simple reflection with negative current label, in
    # decreasing index order, and repeat until all labels are nonnegative.
    q=x.copy()
    y=np.broadcast_to(al,x.shape).copy()
    while (q<0).any():
        for i in reversed(range(n)):
            hit=q[:,i]<0
            if hit.any():
                q[hit]-=q[hit,i,None]*cartan[i]
                y[hit,i]-=y[hit]@cartan[i]
    return q,y
def cases(BB,which):
    nt=0
    pending=[]
    for ai,al in enumerate(R):
        w=cartan@al
        for i in np.flatnonzero(al>=2):
            m=int(al[i])
            other=np.delete(w,i)
            if np.min(other)<0 or np.max(other)==0: continue
            a=unit[i]
            M=R[:,i]
            keep=(BB@al<=-2)&((BB+a).any(axis=1))
            for j in np.flatnonzero((w==0)&(a==0)):
                keep &= BB[:,j]>=0
            candidates=BB[keep]
            if not len(candidates): continue
            # The chamber transport does not depend on the two numerators.
            # Cache it for this (alpha,i) and all surviving b.
            chamber=[transport(p*a+q*candidates,al) for p,q in ratios]
            for row,b in enumerate(candidates):
                K=R@b
                l=-int(K[ai])
                for r in range(1,m):
                    for t in range(1,l):
                        D=m*t-r*l
                        if D<=0:continue
                        da,db=D//m,D//l
                        for (p,q),(normals,roots_) in zip(ratios,chamber):
                            normal=normals[row]
                            root=roots_[row]
                            lower=sum(int(d)*(-(r*int(k)//m) if k>0 else
                                              max(1,-(t*int(k)//l)))
                                      for d,k in zip(normal,root) if d)
                            cost=q*t-p*r-lower
                            if cost<0:break
                            if cost<p:da=min(da,cost//q)
                            if cost<q:db=min(db,cost//p)
                        else:
                            if da*db==0:da=db=0
                            args=(ai,M,K,da,db,m-2*r,2*t-l)
                            fields=[i+1,*al,*b,r,m,t,l,da,db,which+1]
                            pending.append((fields,args))
                            nt+=1
    for fields,ok in zip((x[0] for x in pending),
                         workers.starmap(impossible, (x[1] for x in pending),
                                         chunksize=1)):
        if not ok: raise RuntimeError(fields)
        output.writerow(fields)
    file.flush()
    return nt

import math
# Test all reduced positive ratios with numerator and denominator <=6.
ratios=[(i,j) for i,j in it.product(range(1,7),repeat=2) if math.gcd(i,j)==1]
if sys.argv[2:] == ["--replay"]:
    # This optional comparison uses external tuples only after both
    # independently generated lists have been compared.
    with open(f"tighter{n}.tsv") as source:
        cases_to_check = list(csv.reader(source, delimiter="\t"))[1:]
    print("row\tM_a\tM_b\tM_a_SAT\tM_b_SAT\textra_ratio_and_margin\tresult")
    for number, record in enumerate(cases_to_check, 1):
        row=list(map(int,record))
        a=unit[row[0]-1]
        al=np.array(row[1:n+1])
        b=np.array(row[n+1:2*n+1])
        r,m,t,l,da,db,ea,eb=row[2*n+1:]
        D=m*t-r*l
        M=R@a
        K=R@b
        small={(1,1),(l,m)}
        for u,v in zip(-K,M):
            if u>0 and v>0:
                g=math.gcd(u,v)
                small.add((int(u//g),int(v//g)))
        def limits(pairs):
            x,y=D//m,D//l
            steps=[]
            for p,q in sorted(pairs):
                normal,root=transport((p*a+q*b)[None,:],al)
                lower=sum(int(d)*(-(r*int(k)//m) if k>0 else
                                    max(1,-(t*int(k)//l)))
                          for d,k in zip(normal[0],root[0]))
                gap=q*t-p*r-lower
                assert gap>=0
                if gap<p: x=min(x,gap//q)
                if gap<q: y=min(y,gap//p)
                if p and q and (p,q) not in small and (
                        (gap<p and gap//q<da) or (gap<q and gap//p<db)):
                    steps.append(f"{p},{q}={gap}")
            if x*y==0: x=y=0
            return (x,y),steps
        assert limits(small)[0]==(da,db)
        tight,steps=limits(ratios)
        assert tight==(ea,eb) and steps and tight!=(da,db)
        assert impossible(index[tuple(al)],M,K,da,db,m-2*r,2*t-l)
        print(number,da,db,ea,eb," ".join(steps),"UNSAT",sep="\t",flush=True)
    print("PASS",len(cases_to_check),"replayed with the original bounds")
    sys.exit()
assert len(sys.argv)==2
total=nc=0
workers=mp.get_context("fork").Pool(int(os.environ.get("SAT_JOBS","1")))
file=open(f"independent{n}.tsv","w",newline="")
output=csv.writer(file,delimiter="\t",lineterminator="\n")
output.writerow(["i",*[f"alpha{i+1}" for i in range(n)],
                 *[f"b{i+1}" for i in range(n)],"p1","m1","p2","m2",
                 "M_a","M_b","orbit"])
for j in range(n):
    B=np.array(list(orbit(unit[j])),dtype=np.int64)
    t=cases(B,j)
    print("rank",n,"b node",j+1,"orbit",len(B),"tested",t,flush=True)
    total+=t
    nc+=len(B)
file.close()
workers.close()
workers.join()
print("independent pass",n,nc,total)
