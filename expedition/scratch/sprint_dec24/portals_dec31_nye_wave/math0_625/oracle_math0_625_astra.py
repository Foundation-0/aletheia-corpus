#!/usr/bin/env python3
"""Independent finite witnesses for LPI-485. Run python3 -I -B on Linux with cc.
No repository imports, input files, package installs or retained build products.
Two separate integer elimination kernels for speed. Seeded samples are replayable.
"""
import ctypes as ct
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

PRIMES = (67108859, 67108837)
Word = ct.c_uint64
# p < 2^26. Each accumulator starts below p and receives at most
# 4095 products of residues before reduction, strictly below 2^64.
SOURCE = r"""
#include <stdint.h>
typedef uint64_t W;

/* Primal: eliminate below a row pivot in each successive column.
   Stale columns before the pivot are never consulted. */
int forward(W *a, int nr, int nc, W p) {
    int i=0;
    for(int j=0; j<nc && i<nr; ++j) {
        int t=i;
        while(t<nr && !(a[t*nc+j]%p)) ++t;
        if(t==nr) continue;
        W *r=a+i*nc, *s=a+t*nc;
        for(int k=j;k<nc;++k){ W tmp=r[k]; r[k]=s[k]; s[k]=tmp; }
        W x=r[j]%p, inv=1;
        for(W e=p-2;e;e>>=1){ if(e&1) inv=inv*x%p; x=x*x%p; }
        for(int k=j+1;k<nc;++k) r[k]=(r[k]%p)*inv%p;
        for(int l=++i;l<nr;++l) {
            W *restrict row=a+l*nc;
            W z=row[j]%p;
            if(z) {
                W f=p-z;
                for(int k=j+1;k<nc;++k) row[k]+=f*r[k];
            }
        }
    }
    return i;
}

/* Dual: insert one polynomial at a time, highest monomial first.
   Retain unnormalised rows. Use Euclid for pivot inverses. */
int insert(W *a, int nr, int nc, W p, int *lead) {
    W neginv[4096];
    for(int j=0;j<nc;++j) lead[j]=-1;
    int dim=0;
    for(int i=0;i<nr;++i) {
        W *u=a+i*nc;
        for(int j=nc-1;j>=0;--j) {
            W c=u[j]%p;
            if(!c) continue;
            if(lead[j]<0) {
                int64_t r=p,s=c,x=0,y=1;
                while(s) {
                    int64_t q=r/s, t=r-q*s, z=x-q*y;
                    r=s; s=t; x=y; y=z;
                }
                neginv[j]=((int64_t)p-x)%p;
                lead[j]=i;
                for(int k=0;k<=j;++k) u[k]%=p;
                ++dim;
                break;
            }
            const W *v=a+lead[j]*nc;
            W mult=c*neginv[j]%p;
            for(int k=0;k<j;++k) u[k]+=mult*v[k];
        }
    }
    return dim;
}
"""


def build(folder):
    path = str(Path(folder) / "fields.so")
    run(["cc","-std=c99","-O3","-march=native","-shared","-fPIC","-x","c",
         "-", "-o", path], input=SOURCE, text=True, check=True)
    lib = ct.CDLL(path)
    common = [ct.POINTER(Word), ct.c_int, ct.c_int, Word]
    lib.forward.argtypes = common
    lib.insert.argtypes = common + [ct.POINTER(ct.c_int)]
    return lib


def require(ok, details):
    if not ok:
        raise ArithmeticError(details)


def tri(x):
    return comb(max(1, x+1), 2)


def prediction(d, sizes):
    a = sorted(sizes, reverse=True)
    n = sum(a)
    m = n-d-1
    holes = sum(comb(i, 2) for i in a)
    if m < a[0]:
        return comb(n, 2)-holes, None
    scores = [holes-tri(m),
              sum(max(0,tri(a[0]+i-m)-i) for i in a[1:])-a[0]]
    if len(a) >= 3:
        u = sum(a[:3])
        scores.append(sum(tri(u-i-m) for i in a[:3])-tri(u-2*m)-u)
    return n*d-tri(d)-max(0,*scores), tuple(scores)


def stress_prediction(d,a):
    """Maximal equality support and predicted generic stress matrix rank."""
    _, scores = prediction(d,a)
    if scores is None:
        return 0, "free edges"
    m = sum(a)-1-d
    delta = max(0,*scores)
    if delta == scores[0]:
        return 0, "zero stress"
    if delta == 0 and max(scores)<0:
        return m, "strict"
    # The maximal nonempty support must realize a star or triangle.
    # Include zero-profit leaves to avoid shrinking the support.
    candidates = []
    for i,x in enumerate(a):
        gain = [(tri(x+y-m)-y,y) for j,y in enumerate(a) if i!=j]
        if sum(max(0,z) for z,y in gain)-x == delta:
            candidates.append([x]+[y for z,y in gain if z>=0])
    for group in combinations(a,3):
        u = sum(group)
        if sum(tri(u-y-m) for y in group)-tri(u-2*m)-u == delta:
            candidates.append(list(group))
    top,*rest = sorted(max(candidates,key=len), reverse=True)
    b = m-top
    h = top-sum(max(y-b,0) for y in rest)
    require(h>0 and b>0 and min(rest)>b,(a,top,rest,h,b))
    if h<b or (h==b and len(rest)==2):
        require(len(rest)==2,("triangle",rest))
        return 4*(h//2), "skew"
    return 2*b, "cross"


def primal(d, a, p, rng, cut):
    n = sum(a)
    points = [[rng.randrange(p) for _ in range(d)] for _ in range(n)]
    label = [i for i,count in enumerate(a) for _ in range(count)]
    edges = [(i,j) for i,j in combinations(range(n),2)
             if label[i]!=label[j] and (i,j)!=cut]
    width = n*d
    require(max(width,len(edges))<4096, "primal size")
    matrix = (Word*(len(edges)*width))()
    for row,(i,j) in enumerate(edges):
        base = row*width
        for h in range(d):
            diff = points[i][h]-points[j][h]
            matrix[base+d*i+h] = diff%p
            matrix[base+d*j+h] = (-diff)%p
    return len(edges), lib.forward(matrix,len(edges),width,p)


def insert(rows, width, p):
    require(max(len(rows),width)<4096, "dual size")
    data = (Word*(len(rows)*width))(*(x for row in rows for x in row))
    lead = (ct.c_int*width)()
    rank = lib.insert(data,len(rows),width,p,lead)
    return rank, data, lead


def gale(d, a, p, rng, cut):
    n = sum(a)
    m = n-1-d
    pairs = []
    start = 0
    for count in a:
        pairs.extend(combinations(range(start,start+count),2))
        start += count
    if cut is not None:
        pairs.append(cut)
    if m <= 0:  # empty affine kernel, only the simplex control
        return comb(n,2)-len(pairs), 0, 0
    vectors = [[rng.randrange(p) for _ in range(m)] for _ in range(n)]
    mon = list(combinations_with_replacement(range(m),2))
    rows = []
    for i,j in pairs:
        x,y = vectors[i],vectors[j]
        rows.append([(x[u]*y[v]+(u!=v)*x[v]*y[u])%p for u,v in mon])
    r, data, lead = insert(rows,len(mon),p)
    # Solve for a random symmetric form in the annihilator. Verify it
    # against the original, unreduced products, then measure its rank.
    sol = []
    for j,i in enumerate(lead):
        if i < 0:
            sol.append(rng.randrange(p))
        else:
            base = i*len(mon)
            val = sum(data[base+k]*z for k,z in enumerate(sol))
            sol.append((-val*pow(data[base+j],-1,p))%p)
    require(all(sum(x*y for x,y in zip(row,sol))%p==0 for row in rows),"stress")
    form = [[0]*m for _ in range(m)]
    for (u,v),z in zip(mon,sol):
        form[u][v] = form[v][u] = z
    stress_rank = insert(form,m,p)[0]
    return comb(n,2)-len(pairs)-(len(mon)-r), stress_rank, len(pairs)


def check(d,a,drop=None,verbose=False):
    pred, scores = prediction(d,a)
    cut = None
    if drop is not None:
        i,j = drop
        cut = (sum(a[:i]),sum(a[:j]))
        merged = [x for h,x in enumerate(a) if h not in drop]+[a[i]+a[j]]
        pred -= int(pred-prediction(d,merged)[0] == a[i]*a[j])
    m = sum(a)-1-d
    full = scores is not None and max(scores)<0
    expected_s, kind = stress_prediction(d,a) if cut is None else (None,"cut")
    samples = []
    for p in PRIMES:
        key = repr((d,a,p,drop))
        edges,r = primal(d,a,p,Random("points"+key),cut)
        g,s,count = gale(d,a,p,Random("forms"+key),cut)
        require(r==g==pred,(d,a,p,cut,pred,r,g))
        if cut is None and m>0:
            require(s==expected_s,("stress rank",d,a,p,s,expected_s,kind))
            require((s==m)==full,("full stress?",d,a,p,s,m,full))
        samples.append(s)
        bounds[0] = max(bounds[0],r)
        bounds[1] = max(bounds[1],2*min(count,tri(m)))
    if verbose:
        print(d,a,drop,"m",m,"scores",scores,"E",edges,"P=G",r,"S",*samples,kind)
    return full


def partitions(n, cap):
    if not n:
        yield ()
    for x in range(1,min(cap,n)+1):
        for tail in partitions(n-x,x):
            yield (x,)+tail


def squares():
    # Full Sym^2 on either side of the fourth-space cutoff, including
    # equality, then the h=b, v=a1 and disjoint thresholds.
    for m,a in [(19,(13,12,10,i)) for i in (1,2,3,4)]+[
            (16,(13,8,8)),(12,(9,6,6,6)),(14,(7,7,7,6))]:
        star = sum(tri(a[0]+x-m) for x in a[1:])
        triple = sum(tri(x+y-m) for x,y in combinations(a[:3],2))-tri(sum(a[:3])-2*m)
        for p in PRIMES:
            rng = Random(repr((m,a,p)))
            rows = []
            for x in a:
                block = [[rng.randrange(p) for _ in range(m)] for _ in range(x)]
                for u,v in combinations_with_replacement(block,2):
                    rows.append([(u[i]*v[j]+u[j]*v[i])%p
                                 for i,j in combinations_with_replacement(range(m),2)])
            rank = insert(rows,tri(m),p)[0]
            require(len(rows)-rank==max(0,len(rows)-tri(m),star,triple),(m,a,p,rank))
        print("Q",m,a,"w",len(rows)-rank,"q",tri(m)-rank)


def cubes():
    # Q analogue: four 3-spaces in 5-space. Multiply actual linear forms
    # in a commutative polynomial ring using exponent multisets.
    m = 5
    mon = list(combinations_with_replacement(range(m),3))
    source = list(combinations_with_replacement(range(3),3))
    naive = max(0,4*len(source)-len(mon),3) # star = triangle = 3
    for p in PRIMES:
        rng = Random(p)
        rows = []
        for _ in range(4):
            plane = [[rng.randrange(p) for _ in range(m)] for _ in range(3)]
            for indices in source:
                poly = {():1}
                for i in indices:
                    new = {}
                    for term,c in poly.items():
                        for v,x in enumerate(plane[i]):
                            t = tuple(sorted(term+(v,)))
                            new[t] = (new.get(t,0)+c*x)%p
                    poly = new
                rows.append([poly[t] for t in mon])
        rank = insert(rows,len(mon),p)[0]
        print("S3 p",p,"rows",len(rows),"cols",len(mon),"rank",rank,
              "kernel",len(rows)-rank,"naive",naive)
        require(len(rows)-rank==6>naive,"cube")


FOCUS = [
    (2,(2,1,1)), (2,(2,2)), (4,(3,1)), (3,(5,5)), (3,(6,5)),
    (1,(1,1)), (3,(2,1,1)), (12,(13,8,8)), (13,(15,5,5,5)),
    (23,(25,5,5,5,5,5)), (7,(9,6,3)), (16,(17,8,6,5)),
    (17,(9,8,8,8)), (17,(13,12,10,2)), (17,(12,12,9,3)), (17,(13,12,7,4)),
    (17,(12,9,6,2,2,2)), (17,(13,9,9,2,2)), (17,(11,10,4,4,4)),
    (18,(14,8,5,2,2,2,2)), (19,(15,7,4,2,2,2,2,2)), (20,(7,7,7,7,7)),
    (21,(10,10,3,3,3,3,2,2)), (22,(7,6,6,6,6,5)), (23,(15,11,10,2,2,2,2)),
    (24,(17,10,9,4,3,3)), (25,(16,9,8,3,3,2,2,2)), (26,(16,13,10,3,3,2,2)),
    (27,(6,6,6,6,6,6,6)), (27,(17,10,6,3,3,3,3,3)), (27,(13,13,13,2)),
    (28,(14,14,14,2,2,2,2,2)), (28,(13,13,4,4,4,4,3,3)), (28,(14,14,14,13)),
    (28,(17,10,9,4,3,3,2,2)), (28,(15,14,14,13)), (28,(28,10,6,5,4,3,1)),
    (28,(29,10,6,5,4,3,1)), (28,(29,10,6,5,4,3,1,1)), (28,(30,)+(1,)*28),
    (28,(30,)+(1,)*29), (28,(30,)+(1,)*27), (28,(16,)+(2,)*14),
]


def main():
    for p in PRIMES:
        require(p<2**26 and all(p%i for i in range(2,isqrt(p)+1)),p)
    print("fields",PRIMES,"P=G requires both ranks in both fields. S = sampled form ranks")
    outside_star = sum(max(0,tri(2+x-1)-x) for x in (1,1))-2
    print("scope d=2 (2,1,1) m=1 invalid extrapolation sigma",outside_star)
    require(outside_star==2,"scope")
    for d,a in FOCUS:
        check(d,a,verbose=True)
    for pair in combinations(range(3),2):
        check(7,(9,6,3),pair,True)
    print("focus",len(FOCUS),"deletions",3)
    grid = 0
    for d in range(17,29):
        for k in range(4,9):
            for diff in (-1,0,1):  # n1-m, split the other d+1-diff evenly
                x,y = divmod(d+1-diff,k-1)
                a = (x+1,)*(1+y)+(x,)*(k-1-y)
                check(d,a)
                grid += 1
    print("grid d=17..28 k=4..8 n1-m=-1,0,1",grid)
    base = full = drops = losses = 0
    for n in range(3,11):
        for a in partitions(n,n):
            for d in range(1,n-1):
                full += check(d,a)
                base += 1
                seen = set()
                for i,j in combinations(range(len(a)),2):
                    if (a[i],a[j]) in seen:
                        continue
                    seen.add((a[i],a[j]))
                    check(d,a,(i,j))
                    b = [x for k,x in enumerate(a) if k not in (i,j)]+[a[i]+a[j]]
                    losses += prediction(d,a)[0]-prediction(d,b)[0] == a[i]*a[j]
                    drops += 1
    print("small N=3..10 d=1..N-2 originals",base,"full",full,
          "deletions",drops,"losses",losses)
    print("rank comparisons per field including repeat controls",len(FOCUS)+3+grid+base+drops)
    print("minor degree caps, primal and Gale",*bounds)
    squares()
    cubes()
    print("PASS")


if __name__ == "__main__":
    bounds = [0,0]
    with TemporaryDirectory(prefix="astra625-") as folder:
        lib = build(folder)
        main()
