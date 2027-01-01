"""Independent test generator, integer predictions and two-prime comparison.
Run after compiling the adjacent C file as ./astra_r2 (see report).
"""
from collections import Counter, namedtuple
from itertools import combinations, chain
from math import comb
from pathlib import Path
import random
import subprocess
import csv

root = Path(__file__).resolve().parent
rng = random.Random(178191)
Job = namedtuple('Job','d n r pair cut')
Obs = namedtuple('Obs','edges rank s rho cl block active kappa tests bad')
Base = namedtuple('Base','s rho gen star tri')
jobs = {}
match_cases = {}
def put(tag, d, n, pair=(0,1), cut=(), r=(0,0)):
    j = Job(d,tuple(n),r,pair,tuple(cut))
    assert all(0 <= x < n[pair[0]] and 0 <= y < n[pair[1]] for x,y in cut)
    assert len(set(cut))==len(cut)
    jobs.setdefault(j,tag)
    return j

def T(x):
    return comb(max(0,x)+1,2)

def base(n,d):
    # Integer scores for sampling and prediction only. C receives graph data alone.
    n=sorted(filter(bool,n),reverse=True)
    m=sum(n)-d-1
    if len(n)<2 or n[0]>m:
        return Base(0,0,0,0,0)
    b=m-n[0]
    g=T(m)-sum(comb(x,2) for x in n)
    a=g-n[0]+sum(max(0,T(x-b)-x) for x in n[1:])
    t=-10**6
    tri=False
    if len(n)>=3:
        u=2*m-sum(n[:3])
        t=g+sum(T(x+y-m) for x,y in combinations(n[:3],2))-T(-u)-sum(n[:3])
        tri=n[1]+n[2]>=m
    s=max(0,g,a,t)
    rho=0 if not s else m if g>max(0,a,t) else 4*(u//2) if tri and t==s else 2*b
    return Base(s,rho,g,a,t)

def predict(j):
    d,n,_,(i,l),_=j
    m=sum(n)-d-1
    b=m-n[0]
    v=base(n,d)
    leaves=b==1 and i>0 and n[l]>=3
    a1=leaves and v.gen==v.star+1 and v.star>=1
    # Restrict the competing triangle to the #632 rank branch. Also test raw score.
    a2=(b==2 and i>0 and n[i]+n[l]==m-1 and v.s==v.star and
        (n[1]+n[2]<m or v.star>v.tri) and
        2-sum(comb(x,2) for h,x in enumerate(n) if h not in (0,i,l))==v.s-1>=1)
    full=m>0 and v.rho==m and v.s>=2 and n[i]<m and not a1
    if not v.s:
        return (0,0,full,'zero')
    if n[i]==m:
        w=base([x-(h==i) for h,x in enumerate(n)],d)
        return (w.s,w.rho,full,'degree')
    if leaves and v.s==v.star:
        return (v.s,v.rho,full,'coloop')
    if v.s==1:
        return (0,0,full,'last')
    if a1 or a2:
        return (v.s-1,2,full,'I' if a1 else 'II')
    return (v.s-1,v.rho,full,'normal')

def parts(N,k,cap=64):
    if k==1:
        if 1<=N<=cap: yield (N,)
        return
    for x in range(min(N-k+1,cap),(N-1)//k,-1):
        for xs in parts(N-x,k-1,x):
            yield (x,)+xs

def single(n,d,tag):
    put('base',d,n)
    seen=set()
    for i,l in combinations(range(len(n)),2):
        if (n[i],n[l]) not in seen:
            seen.add((n[i],n[l]))
            put(tag,d,n,(i,l),((0,0),))

def generate():
    for N in range(3,20):
        for k in range(2,6):
            for n in parts(N,k):
                for d in range(1,min(16,N-1)):
                    single(n,d,'small')
    # Supplemental dimensions, repeated sizes, extreme imbalances and tight scores.
    for d in range(1,16):
        for k in range(2,6):
            for b in range(-1,4):
                total=d+1+b
                if total<k-1: continue
                tail=[1]*(k-1)
                for _ in range(total-k+1):
                    tail[rng.randrange(k-1)]+=1
                tail.sort(reverse=True)
                for inc in (0,rng.randint(1,6)):
                    n=(tail[0]+inc,*tail)
                    if sum(n)<=38 and sum(n)>=d+2: single(n,d,'boundary')
    for n,d in [((10,6,3),7),((12,6,4),8),((12,7,6),10),((12,7,6,2),12),
                ((15,9,7),12),((15,9,8),13),((17,10,10),15)]:
        single(n,d,'boundary')
    for d in range(5,16):
        for k in (3,4,5):
            for b in (1,2,3):
                options=[]
                for tail in parts(d+1+b,k-1):
                    for x in range(tail[0], min(21,38-sum(tail))+1):
                        n=(x,)+tail
                        v=base(n,d)
                        if v.s and (abs(v.gen-v.star)<=1 or abs(x+b-sum(tail[:2]))<=1 or
                                    abs(v.gen-v.tri)<=1 or v.s<=2):
                            options.append(n)
                rng.shuffle(options)
                for n in options[:6]: single(n,d,'boundary')
    # Add bounded cliff candidates through d=15 and their nearby ties.
    for b in (1,2):
        for d in range(4,16):
            for k in (3,4,5):
                for tail in parts(d+1+b,k-1):
                    for x in range(tail[0],min(24,40-sum(tail))+1):
                        n=(x,)+tail
                        if tail[1]<3: continue
                        g=T(x+b)-sum(comb(y,2) for y in n)
                        a=g-x+sum(max(0,T(y-b)-y) for y in tail)
                        if (b==1 and a>=1 and 0<=g-a<=1) or (b==2 and sum(tail[:2])==x+1 and a>=1 and g<=a):
                            single(n,d,'boundary')
    # Matching law, all three-part sizes with d<=15, 1<=c<=b+1, b=1..4.
    # Additional k=4,5 cases (two extend to d=16).
    for b in range(1,5):
        specs = [(x+y+c-b,x,y)
                 for x in range(b+2,17+b) for y in range(b+2,x+1)
                 if x+y<=16+b for c in range(1,b+2)]
        specs += {1:[],2:[(12,7,6,2)],
                  3:[(14,8,8,2),(15,9,7,2),(14,8,8,3),(15,9,7,2,1)],
                  4:[(16,11,8,2),(17,11,8,2)]}[b]
        for n in specs:
            d=sum(n[1:])-1-b
            assert n[0]+b>sum(n[1:3])
            put('base',d,n)
            q=comb(b,2)
            matching=tuple((j,j) for j in range(q))
            if b<=2 and d<=15:
                single(n,d,'boundary')
            # For M0 use a separate readout of the leaf-to-leaf block.
            job=put(f'M{q}',d,n,(1,2),matching)
            match_cases[job]=b
            if b>=3:
                for t in range(1,q): put('prefix',d,n,(1,2),matching[:t])
                if n in [(8,5,5),(10,6,6),(13,10,5),(14,8,8),(15,9,7),(15,9,8),
                         (9,6,6),(13,8,8),(14,11,6),(16,10,9),(17,10,10),
                         (17,11,8),(18,11,8),(19,11,8)] or len(n)>3:
                    put('fan',d,n,(1,2),tuple((0,j) for j in range(q)))
                    put('bent',d,n,(1,2),((0,0),(0,1))+matching[2:])
                    put('grid',d,n,(1,2),tuple((j//(b-1),j%(b-1)) for j in range(q)))
    # Positive factors x,y. All graphs through d=9 and all with N<=26, up to interchange.
    for d in range(6,16):
        for c in range(1,d):
            for x in range(1,d-c-1):
                y=d-c-1-x
                for b1 in range(1,(x*y-1)//2+1):
                    b2=x*y-1-b1
                    if b1==b2 and x>y: continue
                    n=(d+1+b2,d+1+b1)
                    if d<=9 or sum(n)<=26 or (x==1 and y==3 and b1==b2==1): put('B',d,n,r=(x+c+1,y+c+1))
    for d,n,r in [(6,(8,8),(3,5)),(6,(9,8),(4,4)),(7,(10,9),(6,3)),
                  (8,(10,10),(5,7)),(7,(11,10),(4,5)),(8,(13,12),(4,6)),
                  (9,(13,12),(6,7)),(10,(15,14),(6,8)),(12,(16,16),(5,11))]:
        put('B',d,n,r=r)
    put('negative',6,(16,9),r=(12,8))

def line(j):
    data=(j.d,len(j.n),*j.n,*j.r,*j.pair,len(j.cut),*chain.from_iterable(j.cut))
    return ' '.join(map(str,data))+'\n'

def compare(rows, write=True):
    data={}
    it=iter(rows)
    for j in jobs:
        u,v=[Obs(*map(int,next(it).split())) for _ in range(2)]
        assert u==v, ('prime disagreement', j,u,v)
        E=comb(sum(j.n),2)-sum(comb(x,2) for x in j.n)+sum(comb(x,2) for x in j.r)-len(j.cut)
        assert E==u.edges and u.rank+u.s==E
        data[j]=u
    assert next(it,None) is None
    counts=Counter(jobs.values())
    checks=Counter()
    single_types=Counter()
    single_dims=set()
    mismatches=[]
    table=[]
    for j,a in data.items():
        tag=jobs[j]
        d,n,r,(i,l),cut=j
        N=sum(n)
        m=N-d-1
        b=m-n[0]
        pred=''
        if tag=='base':
            v=base(n,d)
            assert (a.s,a.rho)==v[:2],(j,a,v)
            pred=f'base {v.s} {v.rho}'
        if tag=='prefix' and len(cut)>1:
            parent=data[Job(d,n,(0,0),(0,1),())]
            checks['intermediate cuts']+=1
            assert parent.s-a.s==len(cut)
        if len(cut)==1:
            s,rho,full,kind=predict(j)
            pred=f'{kind} {s} {rho} {int(full)}'
            single_types[kind]+=1
            single_dims.add((d,len(n)))
            checks['single']+=1
            checks['single d<=15']+=d<=15
            checks['d<=15 largest']+=d<=15 and (n[i],n[l])==n[:2]
            checks['d<=15 smallest']+=d<=15 and (n[i],n[l])==n[-2:]
            checks['d<=15 equal']+=d<=15 and n[i]==n[l]
            checks['rank mismatch']+=(s,rho)!=(a.s,a.rho)
            checks['global mismatch']+=full!=(a.rho==m)
            checks['single b='+str(b)]+=1
            checks['equal']+=n[i]==n[l]
            checks['largest']+=(n[i],n[l])==n[:2]
            checks['smallest']+=(n[i],n[l])==n[-2:]
            if (s,rho,full)!=(a.s,a.rho,a.rho==m): mismatches.append((j,a,pred))
            v=base(n,d)
            raw=v.rho if kind=='II' and v.tri==v.star else rho
            checks['raw triangle mismatch']+=raw!=a.rho
            if kind=='I':
                total=sum(x*y for x,y in combinations(n[1:],2) if y>=3)
                assert a.active==total-1
            if kind=='II': assert a.block==n[i]*n[l]-1
            if n[i]<m and v.s>1:
                merged=[n[i]+n[l]]+[x for h,x in enumerate(n) if h not in (i,l)]
                w=base(merged,d)
                diff=v.s-w.s
                checks['block codim >=2']+=diff>=2
                assert diff>=0
                assert (a.s,a.rho)==(w[:2] if diff<=1 else (v.s-1,v.rho)),(j,a,v,w)
        if j in match_cases or tag in ('fan','bent','grid'):
            x,y=n[1:3]
            c=m-x-y
            q=comb(b,2)
            parent=data[Job(d,n,(0,0),(0,1),())]
            target=(b*c,2*min(b,c),x*y-q)
            pred+=f' | block {target}'
            key=f'M_b{b}' if j in match_cases else tag
            checks[key+' count']+=1
            fail=(a.s,a.rho,a.block)!=target or parent.rho!=2*b
            checks[key+' any failure']+=fail
            checks[key+' rank or support failure']+=(a.rho,a.block)!=target[1:]
            if parent.s-a.s==q:
                checks[key+' independent rank or support failure']+=(a.rho,a.block)!=target[1:]
            if j in match_cases:
                assert parent.s-a.s==q
                checks['matching failures']+=fail
                checks['matching rank or support failures']+=(a.rho,a.block)!=target[1:]
                checks['pure matchings']+=len(n)==3 and parent.s==b*c+q
            checks[key+' wrong s']+=a.s!=target[0]
            checks[key+' wrong rho']+=a.rho!=target[1]
            checks[key+' wrong support']+=a.block!=target[2]
            checks[key+' independent']+=parent.s-a.s==q
            checks[key+' independent failures']+=fail and parent.s-a.s==q
            if len(n)==3 and parent.s==b*c+q:
                checks[key+' pure']+=1
                checks[key+' pure fails']+=fail
                if tag in ('fan','grid','bent'):
                    checks[key+' pure dependent']+=parent.s-a.s!=q
                else:
                    assert not fail,(j,a,target)
        if tag in ('B','negative'):
            b1,b2=n[1]-d-1,n[0]-d-1
            c=sum(r)-d-1
            x,y=[t-c-1 for t in r]
            assert x*y==1+b1+b2 and 1<=b1<=b2 and c>=1 and 2*b1+c<m
            assert all(2<=ri<ni for ri,ni in zip(r,n))
            pred=f'{b1*b2+T(c)} {2*b1+c}'
            assert a.rank==d*N-T(d) and a.cl==a.bad==0 and a.kappa==n[1] and a.tests==a.edges
            assert a.s==b1*b2+T(c)
            checks[tag+' deletions']+=a.tests
            if tag=='B':
                assert x>0 and y>0 and a.rho==2*b1+c
                checks['B rank '+str(a.rho)]+=1
                checks['B odd']+=a.rho%2
            else:
                assert x<0 and y<0 and a.rho==m
        table.append([tag,line(j).strip(),pred,*a])
    print('Jobs',len(jobs),'both fields agree',counts)
    print('Single',single_types,'dimensions',len(single_dims))
    assert set((d,k) for d in range(1,16) for k in range(2,6))<=single_dims
    print('Mismatches in normalized single-edge law:',len(mismatches),mismatches[:10])
    for name,count in sorted(checks.items()): print(name,count)
    if write:
        with (root/'astra_results.csv').open('w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['suite','C input','prediction',*Obs._fields])
            w.writerows(table)
    return data

if __name__=='__main__':
    generate()
    output=subprocess.run([str(root/'astra_r2')],input=''.join(map(line,jobs)),text=True,
                          capture_output=True,check=True,timeout=170)
    compare(output.stdout.splitlines())
