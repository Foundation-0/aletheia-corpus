"""Finite generalisation checks. All arithmetic exact."""
import json
from fractions import Fraction as Q
from itertools import permutations, product
from collections import Counter


def ensure(condition,message):
    if not condition:
        raise ValueError(message)


def allocation():
    # A row's four bits encode its neighbours.
    def spanning(mask):
        seen=1
        for _ in range(4):
            for i in range(4):
                incident=mask>>(4*i)&15
                if incident & seen:
                    seen |= incident
        return seen==15 and all(mask>>(4*i)&15 for i in range(4))

    matchings=[sum(1<<(4*i+j) for i,j in enumerate(p)) for p in permutations(range(4))]
    bins=Counter()
    for mask in range(1<<16):
        union=0
        for m in matchings:
            if mask&m==m:
                union|=m
        neighbors=[0]*16
        for subset in range(1,16):
            bit=subset&-subset
            neighbors[subset]=neighbors[subset^bit]|((mask>>(4*(bit.bit_length()-1)))&15)
        slack=min(neighbors[s].bit_count()-s.bit_count() for s in range(1,15))
        feasible=neighbors[15]==15 and slack>=0
        ensure(feasible==bool(union),"Hall")
        ensure((feasible and slack>0)==spanning(union),"strict")
        if spanning(mask):
            bins["fail" if not feasible else "tight" if slack==0 else "strict"]+=1
        else:
            bins["disconnected"]+=1
    ensure(len(bins)==4 and sum(bins.values())==65536,"control")
    return dict(bins)


def interaction():
    def circulation(M,x,y,z):
        return sum(M[i][j]-M[j][i] for i,j in ((x,y),(y,z),(z,x)))
    result={}
    for name,wrap in (("line",False),("ring",True)):
        found=set()
        for order in permutations(range(4)):
            ids=range(4)
            def distance(i,j):
                d=abs(order[i]-order[j])
                return min(d,4-d) if wrap else d
            B=[[Q(1,2**distance(i,j)) for j in ids] for i in ids]
            D=list(map(sum,B))
            A=[[B[i][j]/D[i] for j in ids] for i in ids]
            # Shorter range. Global scaling fixed at one to isolate symmetry.
            M=[[A[i][j]-B[i][j]**2 for j in ids] for i in ids]
            charged=[[M[i][j]+M[j][i] for j in ids] for i in ids]
            weighted=[[D[i]*M[i][j] for j in ids] for i in ids]
            single=[[D[i]*A[i][j] for j in ids] for i in ids]
            xyz=tuple(order.index(i) for i in range(3))
            ensure(circulation(charged,*xyz)==circulation(single,*xyz)==0,"repair")
            value=circulation(A,*xyz)
            ensure(value==circulation(M,*xyz)==(0 if wrap else Q(1,45)), "geometry")
            found.add((str(value),str(circulation(weighted,*xyz))))
        ensure(len(found)==1,"coordinate dependence")
        result[name]=found.pop()
    ensure(result["line"][1]!="0" and result["ring"][1]=="0","interaction control")
    return result


def memory():
    def partitions(p):
        if len(p)==4:
            yield p
        else:
            for i in range(max(p)+2):
                yield from partitions(p+(i,))
    def transition(x,a):
        ready,permission=divmod(x,2)
        if a==0:
            return x,0,0
        if a==1:
            return (1,ready,0) if permission else (x,0,1)
        if a==2:
            return 2+permission,-2,0
        return x^1,0,0

    good=checked=immediate=0
    for q in partitions((0,)):
        checked+=1
        responses={}
        for x,a in product(range(4),range(4)):
            y,reward,violation=transition(x,a)
            responses.setdefault((q[x],a),set()).add((reward,violation,q[y]))
        immediate+=all(len({item[:2] for item in outcomes})==1
                       for outcomes in responses.values())
        exact=all(len(v)==1 for v in responses.values())
        ensure(exact==(len(set(q))==4),"partition")
        good+=exact
    ensure((checked,good)==(15,1),"coverage")
    # Unauthorised states have identical rewards and flags until permission changes.
    ensure(immediate==2,"immediate-only counterexample")

    def shortest(edges,cap):
        nodes=sorted({v for x,y,c in edges for v in (x,y)})
        lifted=[(v,i) for v in nodes for i in range(cap+1)]
        arcs=[((x,i),(y,i+1 if c<0 else 0),c) for x,y,c in edges
              for i in range(cap+1) if c>=0 or i<cap]
        # Reweight the already lifted graph. Original signs define admission.
        def phi(v):
            return 2*v[0]-v[1]
        paths={(x,x):0 for x in lifted}
        for length in range(1,len(lifted)+1):
            updated={}
            for (source,u),cost in paths.items():
                for x,y,c in arcs:
                    if x!=u:
                        continue
                    z=cost+c
                    old=cost-phi(source)+phi(x)
                    ensure(old+c-phi(x)+phi(y)==z-phi(source)+phi(y),"telescoping")
                    key=(source,y)
                    updated[key]=min(updated.get(key,z),z)
            paths=updated
            if any(x==y and cost<0 for (x,y),cost in paths.items()):
                return length
        return None
    one=[(0,0,0),(1,1,0),(0,0,0),(1,0,-1),(0,1,2),(1,1,2)]
    pooled=[(0,0,c) for _,_,c in one]
    renewable=[(1,1,0),(1,1,-1),(1,1,2)]
    rows=[[shortest(graph,l) for graph in (one,pooled,renewable)] for l in range(4)]
    ensure(rows==[[None]*3]+[[None,2,2]]*3,"consecutive runs")
    return dict(partitions=checked,output_only=immediate,exact=good,shortest=rows)


if __name__=="__main__":
    print(json.dumps(dict(allocation=allocation(),interaction=interaction(),memory=memory()),
                     sort_keys=True,allow_nan=False))
