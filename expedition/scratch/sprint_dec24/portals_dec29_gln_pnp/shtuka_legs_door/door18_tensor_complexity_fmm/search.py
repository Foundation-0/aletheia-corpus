"""Door 18. Exact seeded discovery replay and matched FMM replacement searches."""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from random import Random

LINES = ((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,6,4),(2,6,3),(2,5,4))


def require(p, reason):
    if not p:
        raise ArithmeticError(reason)


def table():
    t = [[1 if i*j == 0 else -1 for j in range(8)] for i in range(8)]
    for x,y,z in LINES:
        a,b,c=x+1,y+1,z+1
        t[a][b]=t[b][c]=t[c][a]=1
    return t


def tensor(target):
    if target=='z':
        tt={(0,0,0):1,(1,1,1):1}
        for i in (2,4,6):
            for a,b,c in ((0,i,i+1),(1,i+1,i)):
                tt[a,b,c]=tt[b,c,a]=tt[c,a,b]=1
        for i,j,k in ((2,4,6),(3,7,5)):
            tt[i,j,k]=tt[j,k,i]=tt[k,i,j]=1
            tt[j,i,k]=tt[k,j,i]=tt[i,k,j]=-1
        return tt
    t=table()
    return {(i,j,i^j):t[i][j] for i,j in product(range(8),repeat=2) if target!='f' or (i and j and i!=j)}


@lru_cache(None)
def neg(v):return tuple(-a for a in v)


@lru_cache(50000)
def add(a,b,sign,binary):
    if binary:return tuple(x^y for x,y in zip(a,b)),1
    u=tuple(x+sign*y for x,y in zip(a,b))
    if 2 in u or -2 in u:return None,0
    if u<neg(u):return neg(u),-1
    return u,1


def sparse(tt,binary):
    return [(tuple(tuple(int(i==a) for i in range(8)) for a in r),1 if binary else t) for r,t in tt.items()]


def replace(u,j,x):return u[:j]+(x,)+u[j+1:]


def flip(a,b,i,q,binary):
    u,s=a
    v,t=b
    j,k=(i+1)%3,(i+2)%3
    w,r=add(u[j],v[j],q,binary)
    if not r:return
    z,h=add(v[k],u[k],-s*q*t,binary)
    if not h:return
    return [(replace(u,j,w),r*s),(replace(v,k,z),t*h)]


def merge(a,b,i,binary):
    u,s=a
    v,t=b
    w,h=add(u[i],v[i],s*t,binary)
    if h:return [(replace(u,i,w),s*h)] if any(w) else []


def reduce_walk(L,seed,steps,binary=False,stats=None):
    rng=Random(seed)
    active={}
    allpairs={}
    def insert(idx):
        U,_=L[idx]
        for i in range(3):
            key=i,U[i]
            ids=active.setdefault(key,[])
            for j in ids:
                allpairs[min(j,idx),max(j,idx),i]=1
            ids.append(idx)
    def remove(idx):
        U,_=L[idx]
        for i in range(3):
            ids=active[i,U[i]]
            ids.remove(idx)
            for j in ids:
                del allpairs[min(j,idx),max(j,idx),i]
    for i in range(len(L)):insert(i)
    for step in range(steps):
        pairs=list(allpairs)
        if not pairs:return
        for _ in range(8):
            a,b,k=rng.choice(pairs)
            j=(k+1)%3
            if L[a][0][j]==L[b][0][j]:
                m=merge(L[a],L[b],(k+2)%3,binary)
                if m is not None:
                    return step,L[:a]+L[a+1:b]+L[b+1:]+m
            if rng.getrandbits(1):a,b=b,a
            r=flip(L[a],L[b],k,2*rng.getrandbits(1)-1,binary)
            if r is None or any(not all(map(any,t)) for t,s in r):continue
            a1,b1=r
            kj=(k+2)%3
            oldscore=len(active[j,L[a][0][j]])+len(active[kj,L[b][0][kj]])-2
            newscore=len(active.get((j,a1[0][j]),()))+len(active.get((kj,b1[0][kj]),()))
            if newscore<oldscore and rng.randrange(4):continue
            if stats is not None:stats[0]+=1
            remove(a)
            remove(b)
            L[a],L[b]=r
            insert(a)
            insert(b)
            break


def plus(L,rng,binary=False):
    for _ in range(25):
        a,b=rng.sample(range(len(L)),2)
        i=rng.randrange(3)
        x,s=L[a]
        y,t=L[b]
        u=1 if binary else rng.choice((-1,1))
        z,h=add(x[i],y[i],-u,binary)
        if h and any(z):
            return L[:a]+L[a+1:]+[(replace(x,i,z),s*h),(replace(x,i,y[i]),s*u)]


def oct_seed():
    # Polarize all unordered imaginary pairs, share the diagonal products.
    def e(i):
        return tuple(int(k==i) for k in range(8))
    tab=tensor("f")
    L=[]
    for i,j in combinations(range(1,8),2):
        s=tab[i,j,i^j]
        L.append(((add(e(i),e(j),1,False)[0],add(e(i),e(j),-1,False)[0],e(i^j)),-s))
    for i in range(1,8):
        w=tuple(tab.get((i,i^k,k),0)-int(k==0)-int(k==i) for k in range(8))
        L.append(((e(i),e(i),neg(w)),-1))
    for i in range(1,8):
        a=add(e(0),e(i),1,False)[0]
        L.append(((a,a,e(i)),1))
    return L+ [((e(0),e(0),(1,)+(-1,)*7),1)]


def replay(D):
    for name,seed,stop,limit in (("Z22",17,22,35000),("F24",38,24,24000),("O29",0,30,24000)):
        L=oct_seed() if name=="O29" else sparse(tensor(name[0].lower()),False)
        steps=[]
        while len(L)>stop:
            result=reduce_walk(L[:],seed*1000+len(L),limit)
            require(result is not None, "search replay exhausted")
            step,L=result
            steps.append(step+1)
        if name=="O29":
            rng=Random(18)
            for _ in range(3):
                M=plus(L,rng)
                if M is None:continue
                for _ in range(3):
                    result=reduce_walk(M[:],rng.getrandbits(32),12000 if len(M)>len(L) else 32000)
                    if not result:break
                    step,M=result
                    if len(M)<=len(L):L=M
                    if len(L)==29:break
        rows=[]
        for (a,b,c),s in L:
            if name=="Z22":c=[c[k if k<2 else k^1] for k in range(8)]
            if name=="F24":a,b,c=a[1:],b[1:],c[1:]
            rows.append([1,list(a),list(b),[s*x for x in c]])
        require(rows==D[name], name+" walk mismatch")
        print("discovery",name,"initial reduction steps",steps)


def masks(U):
    return tuple(sum((x&1)<<j for j,x in enumerate(v)) for v in U)


def pack(term,binary,spacing=4):
    # Base 16 is injective on differences of sums of at most three signed terms per side.
    (u,v,w),s=term
    m,n=len(v),len(w)
    return sum((s*x*y*z) << ((i*m*n+j*n+k)*(1 if binary else spacing))
               for i,x in enumerate(u) if x for j,y in enumerate(v) if y
               for k,z in enumerate(w) if z)


def joint(vals,binary):
    a=0
    for b in vals:a=a^b if binary else a+b
    return a


def initial(rows,binary):
    L=[]
    for d,*cols in rows:
        require(d==1,"nonintegral seed")
        s=1
        U=[]
        for col in cols:
            v=tuple(x&1 for x in col) if binary else tuple(col)
            if v<neg(v):
                s=-s
                v=neg(v)
            U.append(v)
        L.append((tuple(U),s))
    return L


def flip_trials(D):
    for name in ("M223","M233","M333"):
        for binary in (False,True):
            base=initial(D[name],binary)
            exact=joint((pack(t,binary,6) for t in base),binary)
            for seed in (18,63,1344):
                rng=Random(seed)
                pool=dict.fromkeys(base)
                stats=[0]
                best=len(base)
                reductions=0
                for _ in range(8):
                    L=plus(base,rng,binary)
                    require(L is not None,"no split")
                    # Two passes of 80 iterations per restart, retaining the
                    # last position when no reduction occurs.
                    for _ in range(2):
                        r=reduce_walk(L,rng.getrandbits(32),80,binary,stats)
                        if r:
                            _,L=r
                            reductions+=1
                        best=min(best,len(L))
                        require(len(L)+len(base)<64,"signed radix capacity")
                        require(joint((pack(t,binary,6) for t in L),binary)==exact,"corrupt flip")
                        pool.update(dict.fromkeys(L))
                # Three-term local replacement over a fixed dictionary.
                # Include the entire seed and a random mix of walk factors.
                terms=dict.fromkeys(base)
                sampled=list(pool)
                rng.shuffle(sampled)
                terms.update(dict.fromkeys(sampled[:48]))
                while len(terms)<128:
                    U=tuple(rng.choice(sampled)[0][i] for i in range(3))
                    terms[U,1 if binary else rng.choice((1,-1))]=None
                codes={}
                for t in terms:codes.setdefault(pack(t,binary),masks(t[0]))
                require(len(codes)==128,"dictionary collision")
                blocks=[tuple(sorted(rng.sample(range(len(base)),3))) for _ in range(8)]
                yield (name,binary,seed,stats[0],reductions,best), (binary,list(codes),list(codes.values()),blocks)


def span(v):
    b={0}
    for x in v:b.update([y^x for y in b])
    return b


def caps(block,ms):
    # Exact mod-two ranks of the three unfoldings. If both left and right
    # factors are independent, rank is three, otherwise it is smaller.
    live=set(range(len(ms)))
    tight=0
    for i in range(3):
        U=[ms[q][i] for q in block]
        V=[ms[q][(i+1)%3] for q in block]
        W=[ms[q][(i+2)%3] for q in block]
        left=span(U)
        if len(left)!=8:continue
        right=span([sum(w<<(9*k) for k in range(v.bit_length()) if v>>k&1)
                    for v,w in zip(V,W)])
        if len(right)==8:
            tight+=1
            live={j for j in live if ms[j][i] in left}
    return sorted(live),tight


def solve(batch,prune):
    binary,codes,ms,blocks=batch
    results=[]
    probes=0
    survivors=0
    for block in blocks:
        target=joint((codes[q] for q in block),binary)
        live,tight=caps(block,ms) if prune else (list(range(len(ms))),0)
        survivors+=len(live)
        where={codes[j]:j for j in live}
        sols=[]
        if not tight:
            if not target:sols.append(())
            j=where.get(target)
            if j is not None:sols.append((j,))
        for h,i in enumerate(live):
            a=target^codes[i] if binary else target-codes[i]
            if not tight:
                j=where.get(a,-1)
                if j>=i:sols.append((i,j))
            for j in live[h:]:
                k=where.get(a^codes[j] if binary else a-codes[j],-1)
                if k>=j:sols.append((i,j,k))
            probes+=len(live)-h
        results.append(sols)
    return results,probes,survivors


def benchmark(D,timing=False):
    from time import perf_counter_ns
    batches={}
    for desc,batch in flip_trials(D):
        name,binary,seed,flips,reductions,best=desc
        raw,n,_=solve(batch,False)
        cut,m,s=solve(batch,True)
        require(raw==cut and all(raw),"incorrect cap filter")
        counts=Counter(len(v) for p in raw for v in p)
        print("bench",name,"F2" if binary else "ZT",seed,flips,reductions,best,
              s,n,m,counts[1]+counts[2],counts[3])
        batches.setdefault((name,binary),[]).append(batch)
    if timing:
        for key,B in batches.items():
            samples=[[],[]]
            for r in range(7):
                for p in (r%2,1-r%2):
                    start=perf_counter_ns()
                    for b in B:solve(b,p)
                    samples[p].append(perf_counter_ns()-start)
            a,b=(sorted(z)[3] for z in samples)
            print("medians_ns",key[0],"F2" if key[1] else "ZT",a,b,"ratio_x100",100*a//b)


if __name__=="__main__":
    from pathlib import Path
    import json
    data=json.loads(Path(__file__).with_name("schemes.json").read_text())
    replay(data)
    benchmark(data,True)
