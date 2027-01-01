#!/usr/bin/env python3
"""Certifying two-prime stress oracle. Requires Python and cc only.
python3 -I -B oracle_global_rigidity.py
python3 -I -B oracle_global_rigidity.py --case 17 13 12 10 2 --dump witness.json
"""
import argparse
import csv
import ctypes as ct
import json
import random
import resource
import subprocess
import tempfile
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path

PRIMES = (67108859, 67108837)
DIMS = (1, 2, 3, 4, 5, 6, 8, 10, 17, 18, 20, 22, 25)
SEED = 4892027
W, I = ct.c_uint64, ct.c_int
PW, PI = ct.POINTER(W), ct.POINTER(I)

SOURCE = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t W;
#define STEP 2048
/* p < 2^26. 2048 products plus a residue fit in uint64_t. */
static W inverse(W x,W p){
    W r=1;
    for(W e=p-2;e;e>>=1){ if(e&1) r=r*x%p; x=x*x%p; }
    return r;
}
static W dot(const W *x,const W *y,int n,W p){
    W a=0;
    for(int j=0;j<n;j++){
        a+=x[j]*y[j];
        if((j+1)%STEP==0) a%=p;
    }
    return a%p;
}
static void add(W *restrict a,const W *restrict b,W c,int n){
    for(int j=0;j<n;j++) a[j]+=c*b[j];
}
/* Entries before each pivot are ignored and may be stale. */
int echelon(W *a,int nr,int nc,W p,int *piv){
    int k=0;
    for(int j=0;j<nc && k<nr;j++){
        int t=k;
        while(t<nr && !(a[(size_t)t*nc+j]%p)) t++;
        if(t==nr) continue;
        W *r=a+(size_t)k*nc,*s=a+(size_t)t*nc;
        W z=inverse(s[j]%p,p);
        for(int i=j;i<nc;i++){ W tmp=r[i]; r[i]=s[i]%p*z%p; if(t!=k) s[i]=tmp; }
        piv[k++]=j;
        for(int i=k;i<nr;i++){
            W *u=a+(size_t)i*nc;
            W c=u[j]%p;
            if(c) add(u+j+1,r+j+1,p-c,nc-j-1);
            if(k%STEP==0) for(int l=j+1;l<nc;l++) u[l]%=p;
        }
    }
    return k;
}
static void product(W *row,const W *x,const W *y,int m,W p){
    for(int i=0;i<m;i++){
        *row++=x[i]*y[i]%p;
        for(int j=i+1;j<m;j++) *row++=(x[i]*y[j]+x[j]*y[i])%p;
    }
}
int constraints(W *a,W *v,int n,int m,int *label,int nc,W p,int *piv){
    int t=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
        if(label[i]==label[j])
            product(a+(size_t)t++*nc,v+(size_t)i*m,v+(size_t)j*m,m,p);
    return echelon(a,t,nc,p,piv);
}
/* Is a measurement in the row span? */
static int forced(W *u,const W *x,const W *y,int m,W p,const W *a,int nc,int r,const int *piv){
    product(u,x,y,m,p);
    int i=0;
    for(int j=0;j<nc;j++){
        W c=u[j]%p;
        if(i==r || piv[i]!=j){ if(c) return 0; continue; }
        if(c) add(u+j+1,a+(size_t)i*nc+j+1,p-c,nc-j-1);
        i++;
        if(i%STEP==0) for(int l=j+1;l<nc;l++) u[l]%=p;
    }
    return 1;
}
/* Back substitute. Form M and Omega. Check every nonedge. Of remaining
   zeros, certify which are forced on the entire stress space. */
int witness(W *a,int nc,int r,int *piv,W *v,int n,int m,int *label,W p,
            W *x,W *mat,W *omega,int *diag,int *coloops){
    for(int i=r-1;i>=0;i--){
        int j=piv[i];
        x[j]=(p-dot(a+(size_t)i*nc+j+1,x+j+1,nc-j-1,p))%p;
    }
    W *tmp=malloc(((size_t)n*m+nc)*sizeof(W));
    W *cpy=malloc((size_t)m*m*sizeof(W));
    int *idx=malloc((size_t)m*sizeof(int));
    if(!tmp || !cpy || !idx) abort();
    W *u=tmp+(size_t)n*m;
    int t=0;
    for(int i=0;i<m;i++) for(int j=i;j<m;j++)
        mat[(size_t)i*m+j]=mat[(size_t)j*m+i]=x[t++];
    for(int i=0;i<n;i++) for(int j=0;j<m;j++)
        tmp[(size_t)i*m+j]=dot(v+(size_t)i*m,mat+(size_t)j*m,m,p);
    *coloops=0;
    for(int i=0;i<n;i++){
        W total=0;
        for(int j=0;j<n;j++){
            W z=dot(tmp+(size_t)i*m,v+(size_t)j*m,m,p);
            omega[(size_t)i*n+j]=z;
            total=(total+z)%p;
            if(i>j) continue;
            if(i!=j && label[i]==label[j]){ if(z) abort(); continue; }
            if(!z && forced(u,v+(size_t)i*m,v+(size_t)j*m,m,p,a,nc,r,piv)){
                if(i==j) diag[i]=1;
                else (*coloops)++;
            }
        }
        if(total) abort();
    }
    memcpy(cpy,mat,(size_t)m*m*sizeof(W));
    int rank=echelon(cpy,m,m,p,idx);
    free(idx); free(cpy); free(tmp);
    return rank;
}
"""

def compile_kernel(folder):
    so = str(Path(folder) / "stress.so")
    subprocess.run(["cc", "-O3", "-std=c99", "-march=native", "-shared", "-fPIC",
                    "-x", "c", "-", "-o", so], input=SOURCE, text=True, check=True)
    lib = ct.CDLL(so)
    lib.echelon.argtypes = [PW, I, I, W, PI]
    lib.constraints.argtypes = [PW, PW, I, I, PI, I, W, PI]
    lib.witness.argtypes = [PW, I, I, PI, PW, I, I, PI, W, PW, PW, PW, PI, PI]
    return lib

def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def T(x):
    return x*(x+1)//2 if x>0 else 0

def holes(a):
    return sum(T(x-1) for x in a)

def prediction(d,a):
    """Sorted parts. Return stress dimension, max rank, branch, scores."""
    m=sum(a)-d-1
    if m<=0:
        return 0,0,"simplex",()
    if a[0]>m:
        return 0,0,"outside",()
    b=m-a[0]
    mu=holes(a)-T(m)
    sigma=sum(max(0,T(x-b)-x) for x in a[1:])-a[0]
    scores=(mu,sigma)
    if len(a)>=3:
        u=sum(a[:3])
        theta=sum(T(u-x-m) for x in a[:3])-T(u-2*m)-u
        scores+=(theta,)
    delta=max(0,*scores)
    s=delta-mu
    if not s:
        return s,0,"zero",scores
    if max(scores)<0:
        return s,m,"full",scores
    if len(a)>=3 and theta==delta and a[1]+a[2]>=m:
        h=2*m-u
        return s,4*(h//2),"skew-odd" if h%2 else "skew-even",scores
    return s,2*b,"cross",scores

def classify(d,a):
    s,r,branch,scores=prediction(d,a)
    m=sum(a)-d-1
    ggr=(a[0]==1 if m<=0 else r==m)
    rigid=(a[0]==1 if m<=0 else T(m)-holes(a)==s)
    bad=(not ggr and len(a)>=3 and m-a[0]==1 and a[2]>=3)
    hc=(a[0]<=m and rigid and s>0 and not bad)
    return s,r,ggr,hc,rigid,branch,scores

def merge_coloops(d,a,s):
    """Separate all-edge check by merging part pairs, including flexible cases."""
    count=0
    for i,j in combinations(range(len(a)),2):
        merged=[x for t,x in enumerate(a) if t!=i and t!=j]+[a[i]+a[j]]
        if prediction(d,sorted(merged,reverse=True))[0]==s:
            count+=a[i]*a[j]
    return count

def matrix_rank(lib,rows,p):
    nr,nc=len(rows),len(rows[0])
    work=(W*(nr*nc))(*(x for row in rows for x in row))
    return lib.echelon(work,nr,nc,p,(I*nc)())

def cap(lib,rows,groups,p,lower):
    """Upper bound from certified totally isotropic groups only."""
    m=len(rows[0])
    best=m
    for g in groups:
        best=min(best,2*(m-matrix_rank(lib,g,p)))
        if best==lower:
            return best
    for a,b,c in combinations(groups,3):
        if min(len(a)+len(b),len(b)+len(c),len(c)+len(a))<m:
            continue
        if any(matrix_rank(lib,g+h,p)<m for g,h in ((a,b),(b,c),(a,c))):
            continue
        zero=[0]*m
        block=[v+v for v in a]+[v+zero for v in b]+[zero+v for v in c]
        if matrix_rank(lib,block,p)==len(block):
            best=min(best,4*((2*m-len(block))//2))
            if best==lower:
                break
    return best

def affine(rows,d,p):
    """The last d+1 points form the standard affine simplex (origin last)."""
    m=len(rows[0])
    if not m:
        return [[int(i==j) for j in range(d)] for i in range(len(rows))]
    return [[(-rows[m+j][i])%p for j in range(d)] for i in range(m)]+[
            [int(i==j) for j in range(d)] for i in range(d+1)]

def field(lib,d,a,p,seed,dump=None,primal=False):
    n=sum(a)
    m=max(0,n-1-d)
    h=holes(a)
    ne=T(n-1)-h
    rng=random.Random(seed)
    labels=[i for i,x in enumerate(a) for _ in range(x)]
    rows=[[int(i==j) for j in range(m)] for i in range(m)]
    if m:
        rows.extend([[rng.randrange(p) for _ in range(m)] for _ in range(d)])
        rows.append([(-sum(v[j] for v in rows))%p for j in range(m)])
    else:
        rows=[[] for _ in range(n)]
    nc=T(m)
    if max(n,h,nc)>=2**31:
        raise OverflowError("C dimensions require signed 32-bit counters")
    V=(W*(n*m))(*(x for v in rows for x in v))
    label=(I*n)(*labels)
    A=(W*(nc*h))()
    piv=(I*nc)()
    r=lib.constraints(A,V,n,m,label,nc,p,piv) if m else 0
    s=nc-r
    if s:
        diag=(I*n)()
        M=(W*(m*m))()
        om=(W*(n*n))()
        count=I()
        for trial in range(8):
            coeff=(W*nc)(*(rng.randrange(p) for j in range(nc)))
            low=lib.witness(A,nc,r,piv,V,n,m,label,p,coeff,M,om,diag,ct.byref(count))
            high=m
            if low<m:
                groups=[]
                pos=0
                for size in a:
                    if all(diag[pos:pos+size]):
                        groups.append(rows[pos:pos+size])
                    pos+=size
                high=cap(lib,rows,groups,p,low)
            check(low<=high,("inconsistent certificate",d,a,p,low,high))
            if low==high:
                break
        check(low==high,("uncertified maximum",d,a,p,low,high))
        col=count.value
        mask=tuple(i for i in range(len(a)) if diag[sum(a[:i])])
        check(all(bool(diag[i])==(labels[i] in mask) for i in range(n)),
              ("asymmetric special sample",d,a,p))
    else:
        low=high=0
        col=ne
        mask=tuple(range(len(a)))
    if primal or dump is not None:
        points=affine(rows,d,p)
        check(all(sum(rows[i][j] for i in range(n))%p==0 and
                  all(sum(rows[i][j]*points[i][k] for i in range(n))%p==0
                      for k in range(d)) for j in range(m)),("Gale",a,d,p))
        if primal:
            R=[]
            for i,j in combinations(range(n),2):
                if labels[i]!=labels[j]:
                    row=[0]*(d*n)
                    for t in range(d):
                        row[d*i+t]=(points[i][t]-points[j][t])%p
                        row[d*j+t]=(-row[d*i+t])%p
                    R.append(row)
            check(matrix_rank(lib,R,p)==ne-s,("primal",d,a,p,s))
    if dump is not None:
        dump.update(p=p,seed=seed,points=points,V=rows,dimension=s,maximum=low,
                    cap=high,coloops=col,zero_diagonal_parts_1_based=[i+1 for i in mask],
                    pivot_columns_0_based=piv[:r],
                    constraints_echelon=[[0]*j+A[i*nc+j:(i+1)*nc] for i,j in enumerate(piv[:r])],
                    M=[M[i*m:(i+1)*m] if s else [0]*m for i in range(m)],
                    Omega=[om[i*n:(i+1)*n] if s else [0]*n for i in range(n)])
    return s,low,high,col,mask

ANCHORS = [
    (1,(1,1)),(1,(2,2)),(2,(3,3)),(2,(4,3)),(3,(5,5)),(3,(6,4)),
    (6,(9,6,2)),(7,(9,6,3)),(8,(9,6,2,2)),(11,(11,8,7)),(12,(13,8,8)),
    (13,(12,9,6,2)),(13,(10,10,10)),(17,(12,12,9,3)),(17,(13,12,7,4)),
    (17,(13,12,10,2)),(17,(9,8,8,8)),(17,(7,7,7,7,6)),(17,(17,8,6,5)),
    (17,(6,)*6),(20,(7,)*5),(25,(16,9,8,3,3,2,2,2)),
    (27,(13,13,13,2)),(28,(17,10,9,4,3,3,2,2)),(28,(14,14,14,2,2,2,2,2)),
    (28,(15,14,14,13)),(28,(28,8,8,8,8)),
]
def parts(n,limit,k):
    if n==0:
        yield ()
    elif k:
        for j in range(min(n,limit),0,-1):
            for tail in parts(n-j,j,k-1):
                yield (j,)+tail

def cases():
    rng=random.Random(SEED)
    result=defaultdict(set)
    def put(tag,d,a):
        result[d,tuple(sorted(a,reverse=True))].add(tag)
    for j in range(7):
        put('cone',3+j,(5,5)+(1,)*j)
    for j in range(6):
        put('triangle-family',19+2*j,(15,15,15)+(2,)*j)
    for d,a in ANCHORS:
        put("anchor",d,a)
        if d>=6:
            for i,v in enumerate(a):
                for delta in (-1,1):
                    if v+delta>0:
                        put("vertex",d,(*a[:i],v+delta,*a[i+1:]))
    for n in range(2,13):
        for a in parts(n,n,8):
            if len(a)>=2:
                for d in DIMS:
                    if d<=n-2:
                        put("small",d,a)
    for d in DIMS:
        for k in range(2,9):
            for offset in (-1,0,1,2):
                q=d+1+offset
                if q>=k-1:
                    size,rem=divmod(q,k-1)
                    rest=[size+1]*rem+[size]*(k-1-rem)
                    put("cut",d,(max(rest),*rest))
                    put("cut",d,(max(rest)+2,*rest))
            # Even in low d, include all k, with and without singleton cones.
            put("grid",d,(1,)*k)
            put("grid",d,(max(2,d//(k-1)+2),)*k)
        put("classical",d,(d+1,d+1))
        put("classical",d,(d,d,2))
        if d<=6:
            for u in range(-1,2):
                n=T(d+1)+u
                for b in {d+1,d+2,n//2}:
                    if b<n:
                        put("bip-border",d,(n-b,b))
        for k in range(3,9):
            pools=defaultdict(list)
            for _ in range(210):
                n=rng.randint(max(k,d+2),max(k+1,d+1+min(d+4,22)))
                cuts=[0]+sorted(rng.sample(range(1,n),k-1))+[n]
                a=tuple(sorted((j-i for i,j in zip(cuts,cuts[1:])),reverse=True))
                s,r,g,hc,rig,kind,sc=classify(d,a)
                key=kind if kind!="zero" else ("minimal" if rig else kind)
                pools[key].append(a)
            for key,pool in pools.items():
                for a in sorted(set(pool))[:(2 if key in ("outside","zero") else 4)]:
                    put("stratified",d,a)
    # Search the four-part boundaries, separately reserving small stress spaces,
    # no-singleton counterexamples, parity cases and nonredundant tight stars.
    pools=defaultdict(list)
    for d in (6,7,8,10,11,12,13,14,15,16,17,18,20,22,25):
        for m in range(5,min(26,d+7)):
            n=m+d+1
            for u in range((n+3)//4,m+1):
                for v in range((n-u+2)//3,min(n-u-2,u)+1):
                    for w in range((n-u-v+1)//2,min(n-u-v-1,v)+1):
                        a=(u,v,w,n-u-v-w)
                        s,r,g,hc,rig,kind,sc=classify(d,a)
                        if hc and s<=3:
                            pools[d,"hc"+str(s),g,a[-1]==1].append(a)
                        if hc and not g:
                            pools[d,"counter",kind,a[-1]==1].append(a)
                        if rig and s and not hc:
                            pools[d,"bad-edge"].append(a)
                        if kind.startswith("skew"):
                            pools[d,kind,v+w==m].append(a)
                        if kind=="cross" and not rig:
                            pools[d,"cross-flex"].append(a)
                        if rig and not s:
                            pools[d,"minimal"].append(a)
                        if sc.count(max(0,*sc))>=2:
                            pools[d,"tie"].append(a)
    for (d,tag,*rest),pool in pools.items():
        for a in rng.sample(pool,min(4,len(pool))):
            put(tag,d,a)
            if tag=="minimal":
                put("vertex",d,(a[0]+1,*a[1:]))
    return result

def expected_J(a,m,s,scores):
    if not s:
        return tuple(range(len(a)))
    delta=max(0,*scores)
    forced=set()
    for i,x in enumerate(a):
        profit={j:T(x+y-m)-y for j,y in enumerate(a) if i!=j}
        if sum(max(0,g) for g in profit.values())-x==delta:
            forced.add(i)
            forced.update(j for j,g in profit.items() if g>=0)
    for tri in combinations(range(len(a)),3):
        total=sum(a[i] for i in tri)
        if sum(T(total-a[i]-m) for i in tri)-T(total-2*m)-total==delta:
            forced.update(tri)
    return tuple(sorted(forced))

def run(lib,inputs,single,dump_file,target):
    lines=[]
    fields=["d","parts","k","N","m","mu","sigma","theta","branch","dim","rank",
            "rigid","GGR","HC","counterexample","coloops","forced_parts","tags","primal"]
    for p in PRIMES:
        check(p<2**26 and all(p%i for i in range(2,isqrt(p)+1)),p)
        fields.extend(f"{x}_{p}" for x in ("seed","dim","lower","upper","coloops"))
    for (d,a),tags in sorted(inputs.items()):
        n=sum(a)
        m=n-d-1
        s,r,ggr,hc,rigid,kind,scores=classify(d,a)
        col=merge_coloops(d,a,s)
        mask=expected_J(a,m,s,scores)
        primal=sum(a)<=10 or ((d,a) in ANCHORS and d<=17)
        if single:
            primal=n<=45
        row=[d,".".join(map(str,a)),len(a),n,m,*scores,*([""]*(3-len(scores))),
             kind,s,r,int(rigid),int(ggr),int(hc),int(hc and not ggr),col,
             ".".join(str(i+1) for i in mask),"+".join(sorted(tags)),int(primal)]
        dumps=[]
        for p in PRIMES:
            seed=random.Random(str((SEED,d,a,p))).getrandbits(63)
            data={} if dump_file else None
            observed=field(lib,d,a,p,seed,data,primal)
            if data is not None:
                dumps.append(data)
            dim,lo,hi,z,observed_J=observed
            rigid_p=(T(m)-holes(a)==dim if m>0 else a[0]==1)
            hc_p=rigid_p and m>=a[0] and z==0
            gg_p=(lo==m if m>0 else a[0]==1)
            check((s,r,r,col,mask,rigid,hc,ggr)==(*observed,rigid_p,hc_p,gg_p),
                  ("FAIL",d,a,p,(s,r,col,mask,rigid,hc,ggr),observed,rigid_p,hc_p,gg_p))
            row.extend([seed,dim,lo,hi,z])
        if dump_file:
            Path(dump_file).write_text(json.dumps(dict(d=d,parts=a,fields=dumps),indent=1)+"\n")
        lines.append(row)
    if single:
        print(dict(zip(fields,lines[0])))
    else:
        with open(target,"w",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(fields)
            writer.writerows(lines)
        print("DISTINCT",len(lines),"FIELDS",PRIMES,"CERTIFICATES",2*len(lines),"FAIL=0")
        for key in ("branch","d","k","rigid","GGR","HC","counterexample","primal"):
            print(key,sorted(Counter(row[fields.index(key)] for row in lines).items()))
        print("k4 HC by small stress dimension",Counter(row[9] for row in lines
              if row[2]==4 and row[9] in (1,2,3) and row[13]))
        print("tags",Counter(tag for tags in inputs.values() for tag in tags))


def edge_controls(lib):
    """Change the nonedge list by one pair. Recompute directly in a fresh matrix."""
    for d,a in ((2,(3,3)),(17,(9,8,8,8)),(17,(12,12,9,3)),(20,(7,)*5)):
        vals=[]
        for p in PRIMES:
            n=sum(a)
            m=n-1-d
            ncol=T(m)
            data={}
            field(lib,d,a,p,SEED+p,data)
            check(data["dimension"]==0,(d,a))
            v=data["V"]
            labels=[i for i,t in enumerate(a) for _ in range(t)]
            holeset={(i,j) for i,j in combinations(range(n),2) if labels[i]==labels[j]}
            check(len(holeset)==ncol,(d,a))
            slots=list(combinations(range(m),2))
            slots=sorted(slots+[(i,i) for i in range(m)])
            def row(i,j):
                return [(v[i][l]*v[j][r]+(l!=r)*v[i][r]*v[j][l])%p for l,r in slots]
            types=[]
            for pairs in (holeset|{(0,a[0])},holeset-{(0,1)}):
                buf=(W*(ncol*len(pairs)))(*(z for pair in sorted(pairs) for z in row(*pair)))
                piv=(I*ncol)()
                rank=lib.echelon(buf,len(pairs),ncol,p,piv)
                nullity=ncol-rank
                check(nullity==int(len(pairs)<ncol),(a,p,rank))
                if not nullity:
                    types.append((0,0))
                    continue
                x=[1]*ncol
                for i in reversed(range(rank)):
                    j=piv[i]
                    x[j]=-sum(x[t]*buf[i*ncol+t] for t in range(j+1,ncol))%p
                mat=[[0]*m for _ in range(m)]
                for (l,r),z in zip(slots,x):
                    mat[l][r]=mat[r][l]=z
                check(all(sum(y*z for y,z in zip(row(*pair),x))%p==0 for pair in pairs),(a,p))
                types.append((1,matrix_rank(lib,mat,p)))
            vals.append(types)
        check(vals[0]==vals[1],(a,vals))
        print("EDGE",d,a,"delete / add (dim,rank)",*vals[0])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case",nargs="+",type=int,metavar="N")
    parser.add_argument("--dump",help="JSON with two explicit Gale and stress witnesses for --case")
    parser.add_argument("--csv",default="oracle_global_rigidity.csv")
    args=parser.parse_args()
    if args.case:
        if min(args.case)<1 or len(args.case)<3:
            parser.error("expected positive d followed by at least two positive part sizes")
        inputs={(args.case[0],tuple(sorted(args.case[1:],reverse=True))):{"single"}}
    elif args.dump:
        parser.error("--dump requires --case")
    else:
        inputs=cases()
        check(len(inputs)>=1500,len(inputs))
    with tempfile.TemporaryDirectory() as folder:
        lib=compile_kernel(folder)
        run(lib,inputs,bool(args.case),args.dump,args.csv)
        if not args.case:
            edge_controls(lib)
    total=0
    for kind in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN):
        usage=resource.getrusage(kind)
        total+=usage.ru_utime+usage.ru_stime
    print(f"CPU (including compiler) {total:.3f} s")

if __name__=="__main__":
    main()
