"""Rebuild necessary clauses from the displayed matrices and logical supports."""
from itertools import combinations,product
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent

def require(cond,reason):
    if not cond:raise ValueError(reason)

def verify_logs(rows,opposite,supports,n,d):
    def word(h):return sum(1<<q for q in h)
    piv={}
    def reduce(v):
        while v and v&-v in piv:v^=piv[v&-v]
        return v
    for r in rows:
        a=reduce(word(r))
        if a:piv[a&-a]=a
    checks=list(map(word,opposite))
    for h in supports:
        require(len(h)==d and all(type(q)==int and 0<=q<n for q in h) and sorted(set(h))==h,'bad support')
        x=word(h)
        require(reduce(x) and all(not ((x&y).bit_count()&1) for y in checks),'logical test')
    return list(map(frozenset,supports))

def reconstruct(s,p,enhance):
    obj=json.loads((ROOT/'results'/'codes'/(s+'.json')).read_bytes())
    n=obj['n'];X=obj['hx'];Z=obj['hz']
    m=len(X);H=X+Z;w=len(H[0])
    require(len(X)==len(Z) and m%p==n%p==0 and all(len(r)==w for r in H),'regular rows')
    D=w+1
    cert='logicals132.json' if n==132 else 'logicals.json'
    families=json.loads((ROOT/'inputs'/cert).read_bytes())
    logs=[verify_logs(X,Z,families[0],n,obj['d']),verify_logs(Z,X,families[1],n,obj['d'])]
    inc=[{i for i,h in enumerate(H) if q in h} for q in range(n)]
    alloc={}
    def num(key):return alloc.setdefault(key,len(alloc)+1)
    gates={};prec={}
    for i,h in enumerate(H):
        for q in h:
            gates[i,q]=[num(('tick',i//p,q//p,(q-i)%p,t)) for t in range(D)]
    for q,J in enumerate(inc):
        for i,j in combinations(sorted(J),2):
            b=num(('cmp',q//p,i//p,j//p,(i-q)%p,(j-q)%p))
            prec[i,j,q]=b
            prec[j,i,q]=-b
    result=set()
    def emit(L):result.add(tuple(sorted(L)))
    for v in gates.values():
        emit(v)
        for a,b in combinations(v,2):emit([-a,-b])
    for i,h in enumerate(H):
        columns=list(zip(*(gates[i,q] for q in h)))
        for v in columns:
            for a,b in combinations(v,2):emit([-a,-b])
        for a,b in combinations(columns,2):emit(a+b)
    for (i,j,q),b in prec.items():
        u=gates[i,q];v=gates[j,q]
        for t,a in enumerate(u):
            emit([-a,-v[t]])
            emit([-a,b]+v[:t])
            emit([-a,-b]+v[t+1:])
    for i,h in enumerate(X):
        for j,g in enumerate(Z,m):
            shared=set(h)&set(g)
            if shared:
                a,b=shared
                u,v=prec[i,j,a],prec[i,j,b]
                emit([u,-v]);emit([-u,v])
    pairs=[{pair for f in group for pair in combinations(sorted(f),2)} for group in logs]
    for i in range(0,len(H),p):
        side=i//m
        other=[{k for k in J if k//m!=side} for J in inc]
        for length in range(2,w//2+1):
            for P in combinations(H[i],length):
                F=[f.difference(P) for f in logs[side] if f.issuperset(P)]
                if not F:continue
                v=num(('end',i,P))
                boundary={j:prec[j,i,q] for q in P for j in other[q] if len(set(H[j]).intersection(P))==1}
                for sign in [1,-1]:
                    grid={q:gates[i,q][::sign] for q in H[i]}
                    early={q:num(('early',i,sign,q,length)) for q in P}
                    emit([v]+[-e for e in early.values()])
                    for q in P:
                        for b in grid[q][:length]:emit([-b,early[q]])
                        for hole in range(length):
                            emit([v,-grid[q][length]]+[-early[a] for a in P if a!=q]+
                                [grid[z][hole] for z in H[i]])
                    no=[-v]+[sign*k for k in boundary.values()]
                    emit(no)
                    for j in boundary:
                        cl=no.copy();cl.remove(sign*boundary[j])
                        if length==3:
                            emit(cl)
                            continue
                        for q in H[j]:
                            eligible=[f for f in F if q in f]
                            if not eligible:continue
                            peers=other[q]-{j}
                            for k in range(len(peers)+1):
                                for I in combinations(sorted(peers),k):
                                    first=set(I)|{j}
                                    conditions=[sign*prec[a,b,q] for a in other[q]-first for b in first]
                                    for f in eligible:
                                        for sites in product(*[(set(H[r])&f)-{q} for r in I]):
                                            if len(set(sites))!=k:continue
                                            emit(cl+conditions+[sign*prec[a,b,x] for x,b in zip(sites,I)
                                                                for a in other[x]-{b}])
                    if not enhance:continue
                    if length==2:
                        for a,b in [P,P[::-1]]:
                            u=0 if sign==1 else D-1
                            t=u+sign
                            trigger=[-grid[a][0],-grid[b][1]]
                            emit(trigger+[gates[j,b][u] for j in other[b]])
                            for j in other[b]:
                                lock=trigger+[-gates[j,b][u]]
                                for q in set(H[j]).intersection(set().union(*F)):
                                    peers=other[q]-{j}
                                    emit(lock+[sign*prec[k,j,q] for k in peers])
                                    fixed=lock+[-gates[j,q][t]]
                                    emit(fixed+[gates[k,q][u] for k in peers])
                                    if tuple(sorted((b,q))) in pairs[1-side]:emit(fixed)
                    for copies in (2,3):
                        for subset in combinations(boundary,copies):
                            locked=[-v]+[(-sign if j in subset else sign)*b for j,b in boundary.items()]
                            for change in combinations(subset,copies+2-length):
                                for f in F:
                                    for partners in product(*(f.intersection(H[j]) for j in change)):
                                        if len(set(partners))==len(change):
                                            emit(locked+[sign*prec[k,j,q] for j,q in zip(change,partners)
                                                         for k in other[q]-{j}])
    return sorted(result)

def proof(clauses,path):
    database=dict(enumerate(clauses,1))
    latest=len(database);count=0;derived=None
    with path.open() as stream:
        for row in stream:
            nums=list(map(int,row.split()))
            stop=nums.index(0)
            require(stop>=1 and nums[0]>latest and nums[-1]==0,'hint format')
            derived=nums[1:stop]
            falsified=set(derived)
            conflict=False
            for hint in nums[stop+1:-1]:
                require(hint in database and not conflict,'hint reference')
                remaining=set(database[hint])-falsified
                require(len(remaining)<=1,'not unit')
                if remaining:falsified.add(-remaining.pop())
                else:conflict=True
            require(conflict,'no contradiction')
            latest=nums[0]
            database[latest]=derived;count+=1
    require(derived==[],'no empty clause')
    return count

def verify():
    out=[]
    for s,p,e,file in [('132-2-14',22,False,'132.lrat'),('144-18-10',8,True,'144.lrat')]:
        base=reconstruct(s,p,e)
        out.append((s,p,len(base),proof(base,ROOT/'results'/'obstruction'/file)))
    return out
if __name__=='__main__':print(verify())
