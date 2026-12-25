
def check_themes():
    def counts(line,tag):
        s=line.split(tag)[-1]
        d=re.findall(r'([A-Za-z ]+)\d+\.\d+%([\d,]+)',s)
        return {k:int(v.replace(',','')) for k,v in d}
    train,roll=[s for s in PORTAL if s.startswith('Main theme0%')]
    P=counts(train,'Passages')
    Q=counts(roll,'Rollouts')
    n,m=sum(P.values()),sum(Q.values())
    require((len(P),len(Q),n,m)==(13,15,1689,2**20) and set(P)<set(Q),'tables')
    keys=sorted(Q)
    p=[P.get(k,0) for k in keys]
    q=[Q[k] for k in keys]
    imbalance=[b*n-a*m for a,b in zip(p,q)]
    v=sum(abs(x) for x in imbalance)//2
    tv=F(v,m*n)
    require(gcd(n,m)==1 and v==250681990 and tv==F(125340995,885522432),'TV numerator')
    require(sum(min(b*n,a*m) for a,b in zip(p,q))==m*n-v,'coupling bound')
    # Integral maximum-coupling witness and lower certificate.
    left=[max(-x,0) for x in imbalance]
    right=[max(x,0) for x in imbalance]
    t=[[0]*15 for _ in keys]
    for i,j in product(range(15),repeat=2):
        d=min(left[i],right[j])
        t[i][j]=d
        left[i]-=d
        right[j]-=d
    for i in range(15):t[i][i]=min(p[i]*m,q[i]*n)
    require([sum(row) for row in t]==[x*m for x in p] and
            [sum(row) for row in zip(*t)]==[x*n for x in q],'coupling witness')
    shared=sum(Q[k] for k in P)
    common=sum(abs(F(P[k],n)-F(Q[k],shared)) for k in P)/2
    require((shared,common)==(977486,F(62022209,550324618)),'shared TV')
    # Max over all cuts by dynamic extension.
    cuts=[0]
    for x in imbalance:cuts+=[a+x for a in cuts]
    require(max(cuts)==v and cuts.count(v)==1,'unique maximizing cut')
    r=2*n*(tv*m/(n+m))**2
    require(r>67 and 2**95 < F(27,10)**67,'tails')
    pool=[a+b for a,b in zip(p,q)]
    margins=[sum(pool[:j]) for j in range(1,16)]
    rng=random.Random(3344)
    mx=hits=0
    for _ in range(999):
        a=Counter(bisect_right(margins,j) for j in rng.sample(range(n+m),n))
        z=sum(max(0,n*x-(n+m)*a[j]) for j,x in enumerate(pool))
        mx=max(mx,z)
        hits+=z>=v
    require((hits,mx)==(0,107912080),'matched table replay')
    print('themes',tv,'shared',common,'unmatched',v,'permutation >=obs',hits,'/999 max numerator',mx)


def check_pairs():
    from functools import cache
    raw=json.loads((SPRINT/'eim1_opus56_analysis/eim1_page_payload_extract.json').read_text())['ring_pairs']
    require(len(set(frozenset(row[:2]) for row in raw))==136 and sum(t[3] for t in raw)==44,'pairs')
    P=[t for t in raw if 'Voice' not in t]
    require(sum(t[3] for t in P)==23,'lead removal')
    rng=random.Random(4344)
    def hyp(S):
        N=len(S)
        K=sum(r>0 for i,j,r,k in S)
        n=sum(k>0 for i,j,r,k in S)
        obs=sum(k*r>0 for i,j,r,k in S)
        num=sum(comb(K,k)*comb(N-K,n-k) for k in range(obs,n+1))
        t=sum(sum(i<K for i in rng.sample(range(N),n))>=obs for _ in range(999))
        return (N,K,n,obs),F(num,comb(N,n)),t
    p0,p1=hyp(raw),hyp(P)
    require(p0[:2]==((136,71,33,26),F(1063045933965141,2989262529030334370))
            and p1[:2]==((120,60,17,15),F(1036585,1901757117)),'edge tails')
    print('pairs hypergeom N,K,n,h,p,MC/999',p0,p1)
    d=Counter(i for x in P if x[3] for i in x[:2])
    names=sorted(d,key=lambda v:(-d[v],v))
    rings={frozenset([i,j]) for i,j,r,k in P if r}
    nr=len(names)
    nonring={(i,j) for i in range(nr) for j in range(i+1,nr) if frozenset([names[i],names[j]]) not in rings}
    def branches(ds):
        for s in combinations([i for i,x in enumerate(ds[1:]) if x],ds[0]):
            t=list(ds[1:])
            for j in s:t[j]-=1
            yield s,tuple(t)
    def canonical(ds):return tuple(sorted(ds,reverse=True))
    @cache
    def ways(ds):
        if not ds:return 1
        return sum(ways(canonical(t)) for s,t in branches(ds))
    @cache
    def tail(ds,b):
        if not ds:return 1
        i=nr-len(ds)
        if sum(ds)<=2*b:return ways(canonical(ds))
        total=0
        for s,t in branches(ds):
            miss=sum((i,i+j+1) in nonring for j in s)
            if miss<=b:total+=tail(t,b-miss)
        return total
    degree=tuple(d[x] for x in names)
    h=tail(degree,2)
    total=ways(degree)
    require(total==111177746400 and h==30624465,'degree matched tail')
    # Independent count using binary stub choices for all labelled 5-vertex graphs.
    small=Counter()
    for mask in range(1024):
        a=[0]*5
        for k,(i,j) in enumerate(combinations(range(5),2)):
            if mask>>k&1:
                a[i]+=1
                a[j]+=1
        small[tuple(a)]+=1
    require(all(ways(canonical(s))==v for s,v in small.items()),'degree recurrence')
    hits=0
    for _ in range(99):
        ds=degree
        r=rng.randrange(total)
        misses=0
        for i in range(nr):
            for s,t in branches(ds):
                wt=ways(canonical(t))
                if r<wt:
                    misses+=sum((i,i+j+1) in nonring for j in s)
                    ds=t
                    break
                r-=wt
        require(not ds and r==0,'graph unranking')
        hits+=misses<=2
    print('pairs fixed degrees',h,total,F(h,total),'MC/99',hits)


def check_poem():
    square=re.findall(r'Line\d([\u4e00-\u9fff]{8})',PORTAL[2099])
    a,b=re.findall(r'[\u4e00-\u9fff]{8}',PORTAL[2107])
    def score(p):
        return sum((s[j]==x)+(s[7-j]==y) for s,x,y,j in zip(square,a,b,p))
    hist=Counter(map(score,permutations(range(8))))
    require(hist[15]==1 and score(range(8))==max(hist)==15 and sum(hist.values())==40320,'transversals')
    ways=Counter({0:1})
    for s,x,y in zip(square,a,b):
        v=Counter()
        for j,k in permutations(range(8),2):
            for z,c in ways.items():v[z+(s[j]==x)+(s[k]==y)]+=c
        ways=v
    rng=random.Random(5344)
    def draw():
        return sum((s[j]==x)+(s[k]==y) for s,x,y in zip(square,a,b)
                   for j,k in [rng.sample(range(8),2)])
    require(sum(ways.values())==56**8 and max(ways)==15 and F(ways[15],56**8)==F(1,1727094849536),'row null')
    print('Darwin max paths',hist[15],'/40320 exact row null',F(ways[15],56**8),
          'MC/999',sum(draw()>=15 for _ in range(999)))
    require('34.5 bits' in ''.join(PORTAL) and '44 in uniform' in ''.join(PORTAL),'game capture')
    require(16**11==8*32*16**9==2**44 and 384**11!=2**44,'rhythm underdetermination')
    # Tight fair independent balance bound under N>=4; two-voice counterexample.
    require(F(1,2)**93>F(1,2**97)>F(6,16)**93 and F(1,2)**(93+4)==F(1,2**97),'voices')
