
def check_daughter():
    df=SPRINT/'daughter_forensics'
    def source(name):
        return (df/name).read_text(encoding='utf8')
    for row in source('SHA256SUMS').splitlines():
        h,name=row.split()
        require(sha256((df/name).read_bytes()).hexdigest()==h, name)
    page=source('raw_index.html')
    scripts=re.findall(r'<script\b[^>]*>(.*?)</script>',page,re.S)
    require(scripts==[source('script_%d.js'%i) for i in range(4)],'HTML provenance')
    worker,ui=scripts[:2]
    meta=json.loads(re.search(r'const meta = (.*);',ui)[1])
    packed=base64.b64decode(re.search(r"const packed = '([^']+)';",ui)[1],validate=True)
    require(meta==json.loads(source('meta.json')) and len(packed)==4*638976,'size')
    # Read *integer bit patterns*. Interpret dyadics directly, without host FP.
    words=meta['page']
    require(len(set(words))==len(words)==384 and words[:2]=='~＊','vocabulary')
    mats={}
    pos=0
    for name,(r,c) in meta['weights']:
        mats[name]=[struct.unpack_from('<%dI'%c,packed,pos+4*i*c) for i in range(r)]
        pos+=4*r*c
    require(pos==len(packed) and len(mats)==31 and all((x>>23)&255!=255
             for mat in mats.values() for row in mat for x in row),'tensor stream')
    def scaled(v):
        e=(v>>23)&255
        t=(v&8388607) + (8388608 if e else 0)
        return (-t if v>>31 else t)<<max(e-1,0)
    def dy(v):
        return F(scaled(v),1<<149)
    # Full row rank certified by a nonzero minor modulo 101 after common scaling.
    def rank(mat,p):
        a=[[x%p for x in row] for row in mat]
        r=0
        for j in range(len(a[0])):
            if r==len(a):break
            s=next((k for k in range(r,len(a)) if a[k][j]),None)
            if s is None:continue
            a[r],a[s]=a[s],a[r]
            v=pow(a[r][j],-1,p)
            for k in range(r+1,len(a)):
                t=v*a[k][j]%p
                if t:a[k]=[(x-y*t)%p for x,y in zip(a[k],a[r])]
            r+=1
        return r
    D=mats['descriptors']
    I=[[int(scaled(x)>0) for x in row] for row in D[:96]]
    require(rank(I,2)==96 and rank([[scaled(x) for x in row] for row in D],101)==128,'rank certificates')
    tags=list(zip(*I))
    require([i for i,s in enumerate(tags) if not any(s)]==[1] and max(map(sum,tags))==13,'tag supports')
    # Enclose 2/sqrt(k) by consecutive multiples of 10^-14. Compare centred table entrywise.
    L=10**14
    amp=[isqrt(4*L*L//max(1,sum(t))) for t in tags]
    for i,row in enumerate(I):
        total=sum(x*y for x,y in zip(row,amp))
        for j,z in enumerate(row):
            a=384*amp[j]*z-total
            require(abs(384*L*dy(D[i][j])-a)+384 < F(8381,10**11)*384*L,'centered incidence')
    sem,pho=list(zip(*D[:96])),list(zip(*D[96:]))
    def pairs(xs):return sum(comb(k,2) for k in Counter(xs).values())
    def aliases(xs):
        return [tuple(i for i,x in enumerate(xs) if x==k) for k,v in Counter(xs).items() if v>1]
    both=list(zip(sem,pho))
    require([len(set(t)) for t in (sem,pho,both)]==[325,308,378] and
            [''.join(words[i] for i in a) for a in aliases(both)]==['~。\n？！','， ','裏裡'],'descriptor collisions')
    require(len(set(zip(*mats['input.word'])))==len(set(zip(*mats['output.word'])))==384,'residual word tables')
    # Word/POS association is not inferred. Control keeps both partition histograms.
    rng=random.Random(2344)
    def null_hits(fix):
        q=list(range(384))
        u=[i for i in q if i not in fix]
        vals=[]
        for _ in range(999):
            for i,k in zip(u,rng.sample(u,len(u))):q[i]=k
            vals.append(pairs([(sem[j],pho[q[j]]) for j in q]))
        return sum(x>=pairs(both) for x in vals),max(vals)
    fixed={i for i,w in enumerate(words) if w in '！，\n＊。 ？~'}
    require(len(fixed)==8 and pairs(both)==12 and len(set(pho[i] for i in fixed))==1,'control set')
    require((pairs(sem),pairs(pho),pairs([sem[i] for i in fixed]),pairs([pho[i] for i in fixed]))==(101,110,11,28),'partition margins')
    require(not {sem[i] for i in fixed}.intersection(sem[i] for i in range(384) if i not in fixed),'punctuation block')
    # Exact gauge shifts and the rank statement use rational algebra, not float reassociation.
    for side in ('input','output'):
        A,B=mats[side+'.word'],mats[side+'.meaning']
        for r,j in [(1,0),(2,17),(5,90),(16,343)]:
            t=[scaled(x) for x in B[r]]
            w=scaled(A[r][j])<<149
            col=[scaled(row[j]) for row in D]
            perturb=[(-1)**k*(k+1) for k in range(128)]
            lhs=w+sum(x*y for x,y in zip(t,col))
            rhs=w-sum(x*y for x,y in zip(perturb,col))+sum((x+a)*y for x,y,a in zip(t,col,perturb))
            require(lhs==rhs,'gauge')
    print('Daughter ranks=96,128 distinct=325,308,378 pairs=',pairs(sem),pairs(pho),pairs(both),
          'unrestricted/fix-controls >=12,max',null_hits(set()),null_hits(fixed))
    # exp series on [0,6], positive geometric majorant on the omitted terms.
    def exp_bounds(x):
        if x<0:
            a,b=exp_bounds(-x)
            return 1/b,1/a
        require(x<=6,'exp range')
        t=s=F(1)
        for i in range(1,37):
            t=t*x/i
            s+=t
        return s,s+t*x/(37-x)
    require(len(set(mats['bias']))==1,'bias rows')
    b=mats['bias'][0]
    n=57714
    bounds={x:exp_bounds(dy(x)) for x in set(b)}
    counts=[]
    eps=F(1,10**6)
    for x in b:
        l,h=bounds[x]
        lo,hi=l*n*(1-eps)/384,h*n/(384*(1-eps))
        require(lo.numerator//lo.denominator+1==hi.numerator//hi.denominator and hi-lo<1,'count enclosure')
        m=hi.numerator//hi.denominator
        require(l*(1+eps)>F(384*m,n) and h<F(384*m,n)*(1+eps),'bias residual')
        counts.append(m)
    require(sum(counts)==n and counts[:6]==[1690,1865,8730,3568,2696,1559] and
            min(counts)==1 and min(h for l,h in bounds.values())*(n-1)<384*(1-eps),'minimal scale')
    total_lo,total_hi=[sum(bounds[x][j] for x in b) for j in range(2)]
    require(F(384000002,10**6)<total_lo<=total_hi<F(384000004,10**6),'stored sum')
    print('Daughter minimum scale=57714 first six=',counts[:6],'bias partition in (384.000002,384.000004)')
    # Functional tests on exact small parameters and source pinning.
    for token in ['memory.slice(c.period/2)','this.#memory = [];','for (const {word} of earlier) step(word, this.#memory);',
                  'logp[1] = -Infinity','probabilities[memory[i].word] += both[c.vocab + i]','k.set(now ? memory[now - 1][name].next : zeroKey)',
                  'generator((d.seed+i) >>> 0)']:
        require(token in worker,token)
    require(meta['c']['period']==128 and "slice(-256)" in ui and gcd(0x6D2B79F5,2**32)==1,'context')
    def memory(s,h):
        m=[]
        for x in s:
            if len(m)==2*h:m=m[h:]
            m.append(x)
        return m
    for h in (1,2,3,64):
        for n in range(1,8*h+1):
            size=n if n<=h else h+1+(n-h-1)%h
            require(memory(range(n),h)==list(range(n-size,n)),'suffix')
        for p in range(1,h+1):
            a=2*h+1-p
            require(all((memory([1]*(h+p)+[0]*j,h)==memory([2]*(h+p)+[0]*j,h))==(j>=a)
                        for j in (a-1,a,a+1)),'coalescence')
    for h in (1,2,3):
        states=[s for k in range(h+1,2*h+1) for s in product((0,1),repeat=k)]
        for j in range(1,10):
            trace=0
            for start in states:
                for extra in product((0,1),repeat=j):
                    trace+=tuple(memory(start+extra,h))==start
            require(trace==(h*2**j if j%h==0 else 0),'graph trace')
    refs=json.loads(source('node_ref.json'),parse_float=F)
    require([len(o['text']) for o in refs]==[32,145,24] and all(len(o['logps'])==len(o['text'])
            and all(len(x)==384 for x in o['logps']) and '＊' not in o['text'] for o in refs),'node fixture')
    print('Daughter state cycles h=1..3,64; reference lengths=32,145,24 tilde counts=',[x['text'].count('~') for x in refs])
