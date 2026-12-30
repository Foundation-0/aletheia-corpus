"""Independent integer certificate checker. All file reads are relative to this file."""
import collections
from copy import deepcopy
from hashlib import sha256
from itertools import combinations, product
import json
import multiprocessing
from pathlib import Path
import runpy
import sys

ROOT=Path(__file__).resolve().parent
BASE=ROOT/'results'
CASES={'126-12-10':7,'132-2-14':6,'140-20-9':7,'144-12-12':7,'144-12-12-r':7,
       '144-18-10':7,'150-30-11':9,'154-6-11':6,'160-32-10':8,'168-4-14':6,
       '180-4-14':5,'180-12-12':7}

def check(test,msg):
    if not test:raise ValueError(msg)

def invalid(value):
    raise ValueError('noninteger number')

def unique(entries):
    obj=dict(entries)
    check(len(obj)==len(entries),'duplicate key')
    return obj

def load(path):
    return json.loads(path.read_bytes(),object_pairs_hook=unique,parse_float=invalid,parse_constant=invalid)

def data(folder,s):
    return load(BASE/folder/(s+'.json'))

def support(x):
    while x:
        yield x.bit_length()-1
        x^=1<<(x.bit_length()-1)

def pack(indices):
    return sum(1<<i for i in indices)

def span(rows):
    # Reduce *all* pivot coordinates, to get linear quotient labels.
    basis={}
    for h in rows:
        x=pack(h)
        while x:
            j=x.bit_length()-1
            if j not in basis:
                basis[j]=x
                break
            x^=basis[j]
    return sorted(basis.items(),reverse=True)

def coset(x,basis):
    for j,b in basis:
        if x>>j&1:x^=b
    return x

def syn(x,H):
    return sum(((x&r).bit_count()&1)<<i for i,r in enumerate(H))

def structure(c):
    X,Z=c['hx'],c['hz']
    n=c['n']
    for h in X+Z:
        check(h and all(type(q) is int and 0<=q<n for q in h) and sorted(set(h))==h,'support')
    check(n-len(span(X))-len(span(Z))==c['k']>0,'rank')
    check(all((pack(x)&pack(z)).bit_count()%2==0 for x in X for z in Z),'CSS')
    profiles={}
    for key,rows in [('X',X),('Z',Z),('all',X+Z)]:
        degree=collections.Counter(q for r in rows for q in r)
        profiles[key]={'row':[len(r) for r in rows],'data':[degree[q] for q in range(n)]}
    return profiles

def schedule(c,T,D):
    n=c['n'];X,Z=c['hx'],c['hz'];mid=n+len(X)
    check(len(T)==D and all(T),'depth')
    expected={(a,q) if a<mid else (q,a) for a,h in enumerate(X+Z,n) for q in h}
    stamp={}
    for t,L in enumerate(T):
        w=[q for gate in L for q in gate]
        check(all(type(i) is int for i in w) and len(w)==len(set(w)),'collision')
        for a,b in L:
            check((a,b) not in stamp,'repeat')
            stamp[a,b]=t
    check(set(stamp)==expected,'incidence')
    for a,h in enumerate(X,n):
        for b,r in enumerate(Z,mid):
            check(sum(stamp[a,q]<stamp[q,b] for q in set(h)&set(r))%2==0,'cross transfer')
    N=mid+len(Z)
    for mode in [0,1]:
        live=[1<<i for i in range(N)]
        want=live.copy()
        for e in expected:want[e[mode^1]]^=1<<e[mode]
        for L in T:
            for e in L:live[e[mode^1]]^=live[e[mode]]
        check(live==want,'tableau')

def symmetries(c,T,s,p):
    n=c['n'];a=n+len(c['hx']);N=a+len(c['hz'])
    if s=='180-12-12':
        maps=load(BASE/'sweep'/f'{s}.permutations.json')
    else:
        def image(i,g):
            b,j=divmod(i,p)
            if s.startswith('144-12'):return b*p+6*((j//6+g//6)%12)+(j+g)%6
            if n==160:return b*p+2*((j//2+g//2)%8)+(j+g)%2
            return b*p+(j+g)%p
        check(type(p) is int and 1<=p<=n,'lift')
        maps=[[image(i,g) for i in range(N)] for g in range(p)]
    edges=[set(map(tuple,L)) for L in T]
    for f in maps:
        check(sorted(f)==list(range(N)) and all((q<n)==(f[q]<n) and (q<a)==(f[q]<a) for q in f),'bijection')
        for L in edges:
            check(all((f[i],f[j]) in L for i,j in L),'automorphism')
    check(list(range(N)) in maps,'identity')
    # Every chosen column must be an image of the root. Each earlier
    # orbit is explicitly invariant, so inverse maps preserve its absence.
    return [[[f[i]-start for i in range(start,end)] for f in maps] for start,end in [(a,N),(n,a)]]

def detector(c,T):
    """Enumerate actual site failures using sparse forward propagation."""
    n=c['n'];X,Z=c['hx'],c['hz'];a=n+len(X);N=a+len(Z);D=len(T)
    H=[list(map(pack,Z)),list(map(pack,X))]
    spans=[span(X),span(Z)]
    arrows=[(dict(L),{b:a for a,b in L}) for L in T]
    table={};labels=[{},{}];readouts=[{},{}];counts=[set(),set()]
    summary=[];sites=[0,0,0]
    for t in range(D+2):
        ends=t in (0,D+1)
        active=[(j,) for j in range(n,N)] if ends else list(map(tuple,T[t-1]))
        idle=sorted(set(range(N))-{i for loc in active for i in loc})
        sites[0 if ends else 2]+=len(active);sites[1]+=len(idle)
        events=0;digest=sha256();memo={}
        def propagate(u,ch):
            key=(u,ch)
            if key in memo:return memo[key]
            for step in arrows[t:]:
                out=step[ch]
                u^=pack(out[j] for j in support(u) if j in out)
            x=u&((1<<n)-1)
            m=(u>>a) if ch==0 else ((u>>n)&((1<<len(X))-1))
            h=syn(x,H[ch]);v=coset(x,spans[ch])
            check(labels[ch].setdefault(h,v)==v,'projection collision')
            readouts[ch].setdefault(h,set()).add(m)
            if h or m:counts[ch].add((m,h))
            memo[key]=(x,m,m^h)
            return memo[key]
        for loc in active+[(j,) for j in idle]:
            if len(loc)==2:errors=[x+y for x,y in product('IXYZ',repeat=2) if x+y!='II']
            elif ends and loc[0]>=n:errors=['Z' if loc[0]<a else 'X']
            else:errors='XYZ'
            for word in errors:
                xx,b,d=propagate(pack(q for q,g in zip(loc,word) if g in 'XY'),0)
                zz,e,f=propagate(pack(q for q,g in zip(loc,word) if g in 'ZY'),1)
                out=(xx,zz,b,d,e,f)
                table[t,loc,word]=out
                digest.update((json.dumps([t,loc,word,*out],separators=(',',':'))+'\n').encode())
                events+=1
        summary.append({'tick':t,'events':events,'sha256':digest.hexdigest()})
    for l,o in zip(labels,readouts):
        check(l.pop(0)==0 and all(m.bit_count()<=1 for m in o[0]),'zero column')
    return table,labels,readouts,dict(sites=sites,columns=list(map(len,counts)),projected=list(map(len,labels)),ticks=summary)

def witness(W,table,j,H,S):
    used=set();total=[0]*6
    for t,loc,p in W:
        event=(t,tuple(loc),p)
        check(type(t) is int and all(type(q) is int for q in loc) and event in table,'fault alphabet')
        check(event[:2] not in used,'location reuse')
        used.add(event[:2])
        for k,d in enumerate(table[event]):total[k]^=d
    check(not any(total[2:]) and not syn(total[j],H),'detected fault')
    check(coset(total[j],S),'stabilizer')

def timing(parts,choices,left):
    check(0<=left<=1,'uncovered slack')
    # A readout outside the variable support cannot be changed.
    fixed=0;vary=0;lists=[]
    for h in parts:
        v=choices[h]
        if len(v)==1:fixed^=next(iter(v))
        else:
            lists.append(v)
            for u in v:vary|=u
    if (fixed&~vary).bit_count()>left:return
    A={fixed};B={0}
    for v in sorted(lists,key=len,reverse=True):
        if len(A)>len(B):A,B=B,A
        A={x^y for x in A for y in v}
    check(A.isdisjoint(B),'silent failure')
    if left:
        if len(A)>len(B):A,B=B,A
        for x in A:
            for i in support(vary|fixed):
                check(x^(1<<i) not in B,'readout repair')

def lower(labels,perms,W,r,options=None):
    """Enumerate syndrome dependencies, with a collision-safe last-three filter."""
    check(W>=r>2 and W-r<=2,'gap')
    remaining=set(labels)
    C=[];roots=[]
    for h in sorted(labels,key=lambda x:(x.bit_count(),x)):
        if h not in remaining:continue
        bits=list(support(h))
        orbit=sorted({pack(p[i] for i in bits) for p in perms})
        check(remaining.issuperset(orbit) and h in orbit,'orbit partition')
        # Use h as root. For any g taking h to h', pull a solution
        # containing h' back by inverse(g). Check previous blocks are stable.
        roots.append(len(C))
        C.extend([h]+[z for z in orbit if z!=h])
        remaining.difference_update(orbit)
    M=len(C);rows=len(perms[0])
    index={h:i for i,h in enumerate(C)}
    check(len(index)==M and not remaining,'orbit coverage')
    # Check preservation without assuming the listed maps form a group.
    stop=roots[1:]+[M]
    for lo,hi in zip(roots,stop):
        for h in C[lo:hi]:
            bits=list(support(h))
            check(all(lo<=index[pack(p[i] for i in bits)]<hi for p in perms),'orbit stability')
    R=[0]*rows
    P=[labels[h] for h in C]
    tails={}
    for k,h in enumerate(C):
        bit=1<<k
        for i in support(h):R[i]|=bit
        tails.setdefault(h,[]).append((bit,P[k]))
        for j in range(k):
            tails.setdefault(h^C[j],[]).append((bit|(1<<j),P[k]^P[j]))
    # Never use a hash as a proof of equality. The filter also marks
    # empty, singleton and pair tails via the zero padding columns.
    use=W>=9 or (W>=8 and M>320)
    F=[0]*M
    if use:
        hashes=[int.from_bytes(sha256(bytes([i])).digest()[:4],'little')&((1<<27)-1) for i in range(rows)]
        for k,h in enumerate(C):
            for i in support(h):F[k]^=hashes[i]
        quick=bytearray(1<<24)
        bitm=[1<<j for j in range(8)]
        padded=[0,0,0]+F
        for i,x in enumerate(padded):
            for j in range(i+1,len(padded)):
                v=x^padded[j]
                for z in padded[j+1:]:
                    a=v^z
                    quick[a>>3]|=bitm[a&7]
    minimum=W;leaves=[];maxweight=max(map(int.bit_count,C))
    def consider(taken):
        nonlocal minimum
        q=taken.bit_count()
        check(options is not None and q>=r,'smaller dependency')
        minimum=min(q,minimum)
        leaf=[C[j] for j in support(taken)]
        timing(leaf,options,W-1-q)
        leaves.append(leaf)
    def visit(s,v,b,free,taken,h):
        if not s:
            if v:consider(taken)
            return
        if s.bit_count()>maxweight*b:return
        if b<=2:
            for mask,par in tails.get(s,()):
                if par!=v and free&mask==mask and mask.bit_count()<=b:consider(taken|mask)
            return
        # Pack disjoint residual checks and branch on a shortest one.
        pending=s;cover=0;bound=0;size=M+1
        while pending:
            i=pending.bit_length()-1
            pending^=1<<i
            row=R[i]&free
            if not row:return
            count=row.bit_count()
            if count<size:size=count;cand=row
            if not row&cover:
                bound+=1
                if bound>b:return
                cover|=row
        if b==4 and use:
            while cand:
                k=cand.bit_length()-1
                bit=1<<k;cand^=bit;free^=bit
                t=h^F[k]
                if quick[t>>3]&bitm[t&7]:
                    visit(s^C[k],v^P[k],3,free,taken|bit,t)
        else:
            while cand:
                k=cand.bit_length()-1
                bit=1<<k;cand^=bit;free^=bit
                visit(s^C[k],v^P[k],b-1,free,taken|bit,h^F[k])
    for i in roots:
        visit(C[i],P[i],W-2,(1<<M)-(2<<i),1<<i,F[i])
    check(minimum==r,'incorrect projected minimum')
    return leaves

def auditsector(s,j):
    c=data('codes',s)
    n=c['n'];a=data('schedules',s);T=a['ticks']
    perms=symmetries(c,T,s,a.get('lift',72))[j]
    tb,labels,opts,summary=detector(c,T)
    H=list(map(pack,[c['hz'],c['hx']][j]))
    S=span([c['hx'],c['hz']][j])
    d=c['d']
    entry=data('distances',s)['XZ'[j]]
    L=entry['logical']
    check(len(set(L))==len(L)==d and all(type(q) is int and 0<=q<n for q in L),'logical weight')
    check(coset(pack(L),S) and not syn(pack(L),H),'logical action')
    check(c.get('l'+'xz'[j],L)==L,'source logical')
    W=len(entry['faults'])
    witness(entry['faults'],tb,j,H,S)
    check(entry['interval']==[W,W],'interval')
    simple={}
    for i in range(n):
        syndrome=syn(1<<i,H)
        check(syndrome and syndrome not in simple,'data projection')
        simple[syndrome]=coset(1<<i,S)
    lower(simple,perms,d,d)
    leaves=lower(labels[j],perms,W,entry['projected_min'],opts[j])
    return leaves

def dual(s,leaves):
    """Check an isomorphism of projected columns between the CSS sectors."""
    c=data('codes',s)
    n=c['n'];p=n//2
    a=data('schedules',s)
    _,labels,opts,_=detector(c,a['ticks'])
    def mirror(u):
        return pack((1-i//p)*p+(-i)%p for i in support(u))
    def other(u):
        return pack((-i)%p for i in support(u))
    S=span(c['hz'])
    check({mirror(pack(h)) for h in c['hx']}==set(map(pack,c['hz'])),'dual checks')
    check(set(map(other,labels[0]))==set(labels[1]),'dual projections')
    for h,v in labels[0].items():
        check(coset(mirror(v),S)==labels[1][other(h)],'dual labels')
    check(data('distances',s)['Z']['projected_min']==data('distances',s)['X']['projected_min'],'dual projected minimum')
    width=len(data('distances',s)['Z']['faults'])
    check(width==len(data('distances',s)['X']['faults']),'dual ceiling')
    paths=[[other(h) for h in F] for F in leaves]
    for F in paths:timing(F,opts[1],width-1-len(F))
    return paths

def bulk(s,j):
    leaves=auditsector(s,j)
    if s=='180-4-14':
        check(j==0,'dual case')
        return [leaves,dual(s,leaves)]
    return [leaves]

JOBS=[(s,j) for s in ['180-4-14','180-12-12','168-4-14','144-12-12-r','150-30-11','132-2-14',
                      '144-12-12','160-32-10','126-12-10','154-6-11','144-18-10','140-20-9']
       for j in range(1 if s=='180-4-14' else 2)]

def save_proof(folder,s,j):
    for i,paths in enumerate(bulk(s,j),j):
        (folder/(s+'XZ'[i])).write_text(json.dumps(paths,separators=(',',':'))+'\n')
    return s,j

def execute(folder,workers):
    check(set(s for s,_ in JOBS)==set(CASES),'jobs')
    with multiprocessing.get_context('fork').Pool(workers) as pool:
        pool.starmap(save_proof,[(folder,s,j) for s,j in JOBS],chunksize=1)
    for s in CASES:
        for sector in 'XZ':
            path=folder/(s+sector)
            print(s,sector,len(load(path)),sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    execute(Path(sys.argv[1]),int(sys.argv[2]))
