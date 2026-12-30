"""Independent replay of the full-distance metacyclic case. Run with the output directory."""
from pathlib import Path
from hashlib import sha256
import json
import runpy
import sys
import multiprocessing

ROOT=Path(__file__).resolve().parent
CORE=runpy.run_path(str(ROOT/'verify_sectors.py'))
data,check,support,pack,coset,span,syn,timing=(CORE[k] for k in
    ('data','check','support','pack','coset','span','syn','timing'))
NAME='180-12-12-b'

def filters(shifts,C,roots):
    # Compute a 36-bit linear image of every syndrome, equivariant under
    # the 45 verified translations. Low-weight completions can then be
    # tabulated up to translation. False positives cost time only.
    I=tuple(range(90))
    group=set(map(tuple,shifts))
    check(len(group)==45 and I in group,'translation count')
    def mul(p,q):
        return tuple(p[i] for i in q)
    def powers(p):
        seq=[I];q=p
        while q!=I:
            seq.append(q);q=mul(p,q)
        return seq
    G=sorted(group)
    A=next(powers(p) for p in G if len(powers(p))==3)
    B=next(powers(p) for p in G if len(powers(p))==3 and p not in A)
    D=next(powers(p) for p in G if len(powers(p))==5)
    coords={mul(a,mul(b,d)):(i,j,k) for i,a in enumerate(A)
            for j,b in enumerate(B) for k,d in enumerate(D)}
    check(set(coords)==group,'action factors')
    # Nine copies of the four-bit linear map x -> tx mod (t^4+t+1).
    def step(x):
        return (x<<1)^(19 if x>=8 else 0)
    powers4=[list(range(16))]
    for _ in range(15):
        powers4.append([step(q) for q in powers4[-1]])
    check(powers4[-1]==powers4[0],'linear cycle')
    weights=[(0,0),(1,2),(2,0),(0,2),(2,1),(2,2),(1,0),(0,1),(1,1)]
    def chunk(tables,start):
        f,g,h=tables[start:start+3]
        return [f[q&15]|(g[(q>>4)&15]<<4)|(h[q>>8]<<8) for q in range(4096)]
    action=[]
    for p in G:
        i,j,k=coords[p]
        mats=[powers4[(5*(a*i+b*j)+3*k)%15] for a,b in weights]
        action.append([chunk(mats,h) for h in (0,3,6)])
    def transform(z,m):
        return m[0][z&4095]|(m[1][(z>>12)&4095]<<12)|(m[2][z>>24]<<24)
    rows=[None]*90
    for i in range(90):
        if rows[i] is not None:continue
        seed=sum(((v%15)+1)<<(4*j) for j,v in enumerate(sha256(bytes([i])).digest()[:9]))
        for p,m in zip(G,action):rows[p[i]]=transform(seed,m)
    check(all(transform(rows[i],m)==rows[p[i]] for i in range(90) for p,m in zip(G,action)),'linear image')
    F=[]
    for c in C:
        t=0
        for i in support(c):t^=rows[i]
        F.append(t)
    # Normalize by the high 12 bits. Ambiguous orientations always
    # pass. A unique orientation acts on the two lower chunks too.
    zero=[0]*4096
    normalize=[];idx={}
    middle=[[q<<12 for q in m[1]] for m in action]
    for x in range(4096):
        images=[m[2][x] for m in action]
        small=min(images)
        if images.count(small)!=1:
            normalize.append((0,zero,zero))
        else:
            tag=idx.setdefault(small,len(idx))
            z=images.index(small)
            normalize.append(((tag&63)<<24,middle[z],action[z][0]))
    # For any completion, translate its first occupied orbit so a
    # selected column is the first representative. There are at most
    # three remaining columns, all later in the list.
    tiny=[1<<i for i in range(8)]
    table=bytearray(1<<27);table[0]=1
    for first in roots:
        rest=[0,0,0]+F[first+1:]
        for i,x in enumerate(rest):
            s=x^F[first]
            for j in range(i+1,len(rest)):
                v=s^rest[j]
                for z in rest[j+1:]:
                    h=v^z
                    tag,mid,low=normalize[h>>24]
                    a=tag|mid[(h>>12)&4095]|low[h&4095]
                    table[a>>3]|=tiny[a&7]
    # For three columns a direct bitmap avoids quotient normalization.
    signs=bytearray(1<<26)
    padded=[0,0,0]+[(v^(v>>23))&((1<<29)-1) for v in F]
    for i,x in enumerate(padded):
        for j in range(i+1,len(padded)):
            v=x^padded[j]
            for z in padded[j+1:]:
                a=v^z
                signs[a>>3]|=tiny[a&7]
    return F,normalize,table,signs,tiny

def solve(side):
    c=data('codes',NAME)
    ticks=data('schedules',NAME)['ticks']
    CORE['structure'](c)
    CORE['schedule'](c,ticks,7)
    maps=CORE['load'](ROOT/'results'/'sweep'/(NAME+'.permutations.json'))
    edges=[set(map(tuple,w)) for w in ticks]
    for p in maps:
        check(sorted(p)==list(range(360)) and all(p[i]//90==i//90 for i in range(360)),'wire permutation')
        check(all((p[x],p[y]) in es for es in edges for x,y in es),'symmetry')
    off=270-90*side
    shifts=[[p[i]-off for i in range(off,off+90)] for p in maps]
    events,L,opts,summary=CORE['detector'](c,ticks)
    labels=L[side]
    options=opts[side]
    check(len(labels)==450,'projected columns')
    path=data('distances',NAME)['XZ'[side]]
    H=list(map(pack,[c['hz'],c['hx']][side]))
    S=span([c['hx'],c['hz']][side])
    check(path['projected_min']==10 and path['interval']==[12,12] and len(path['faults'])==12,'target')
    CORE['witness'](path['faults'],events,side,H,S)
    word=path['logical']
    check(len(set(word))==len(word)==12 and all(0<=q<180 for q in word),'logical support')
    check(not syn(pack(word),H) and coset(pack(word),S),'static upper')
    # Every static support embeds at the closing tick with readout zero.
    for i in range(180):
        h=syn(1<<i,H)
        check(0 in options[h] and labels[h]==coset(1<<i,S),'static embedding')
    C=[];roots=[];remaining=set(labels)
    for h in sorted(labels,key=lambda s:(-s.bit_count(),s)):
        if h not in remaining:continue
        group={pack(p[i] for i in support(h)) for p in shifts}
        check(h in group and group<=remaining,'projection orbits')
        for u in group:
            bits=list(support(u))
            check(all(pack(p[i] for i in bits) in group for p in shifts),'orbit invariance')
        remaining-=group
        roots.append(len(C));C.extend([h]+sorted(group-{h}))
    check(not remaining and len(C)==450,'coverage')
    m=len(C)
    P=[labels[c] for c in C]
    R=[0]*90
    T={}
    F,normalize,table,signs,tiny=filters(shifts,C,roots)
    bits=[1<<i for i in range(m)]
    for j,cj in enumerate(C):
        bit=bits[j]
        for i in support(cj):R[i]|=bit
        T.setdefault(cj,[]).append((bit,P[j]))
        for i in range(j):
            T.setdefault(cj^C[i],[]).append((bits[i]|bit,P[i]^P[j]))
    leaves=[]
    def collect(taken):
        leaf=[C[i] for i in support(taken)]
        check(len(leaf)>=10,'short projected support')
        timing(leaf,options,11-len(leaf))
        leaves.append(leaf)
    def branch(s,par,b,free,taken,h):
        if not s:
            if par:collect(taken)
            return
        if b==2:
            for mask,x in T.get(s,()):
                if x!=par and mask&free==mask:collect(taken|mask)
            return
        if s.bit_count()>b*6:return
        left=s;union=0;packets=0;best=22
        while left:
            i=left.bit_length()-1;left^=bits[i]
            row=R[i]&free
            if not row:return
            count=row.bit_count()
            if count<best:best=count;eligible=row
            if not row&union:
                packets+=1
                if packets>b:return
                union|=row
        if b==5:
            while eligible:
                k=eligible.bit_length()-1
                bit=bits[k];eligible^=bit;free^=bit
                f=h^F[k]
                tag,mid,low=normalize[f>>24]
                a=tag|mid[(f>>12)&4095]|low[f&4095]
                if table[a>>3]&tiny[a&7]:
                    branch(s^C[k],par^P[k],4,free,taken|bit,f)
        elif b==4:
            while eligible:
                k=eligible.bit_length()-1
                bit=bits[k];eligible^=bit;free^=bit
                f=h^F[k]
                a=(f^(f>>23))&((1<<29)-1)
                if signs[a>>3]&tiny[a&7]:
                    branch(s^C[k],par^P[k],3,free,taken|bit,f)
        else:
            while eligible:
                k=eligible.bit_length()-1
                bit=bits[k];eligible^=bit;free^=bit
                branch(s^C[k],par^P[k],b-1,free,taken|bit,h^F[k])
    check(max(r.bit_count() for r in R)<=21 and max(q.bit_count() for q in C)<=6,'degree')
    for i in roots:
        branch(C[i],P[i],10,(1<<m)-(2<<i),bits[i],F[i])
    check(min(map(len,leaves))==10,'minimum')
    return leaves

def write(folder,side):
    leaves=solve(side)
    name=NAME+'XZ'[side]
    payload=(json.dumps(leaves,separators=(',',':'))+'\n').encode()
    (Path(folder)/name).write_bytes(payload)
    return name,len(leaves),sha256(payload).hexdigest()

def run(folder):
    with multiprocessing.get_context('fork').Pool(2) as pool:
        for fields in pool.starmap(write,[(folder,i) for i in range(2)]):
            print(*fields)

if __name__=='__main__':
    run(sys.argv[1])
