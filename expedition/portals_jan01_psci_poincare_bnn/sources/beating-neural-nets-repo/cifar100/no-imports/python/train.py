# Make an inventory of pairs of contrasts. Most are short strokes,
# colours or the same stroke seen in two different places.
seed=777
def pick(n):
    global seed
    seed=(seed*1664525+1013904223)&4294967295
    return seed*n>>32

def stroke(i,k,r):
    d=(1,4,5,6)[k]*r
    return i+19-d,i+19+(d if pick(3) else 0)

def colour(i):
    return i+3+pick(3), i+3+pick(3) if pick(2) else pick(3)

def propose():
    i=pick(8)*32
    j=i if pick(3) else pick(8)*32
    k,r=pick(4),1+pick(2)
    t=r if pick(3) else 1+pick(2)
    a,b=stroke(i,k,r)
    c,d=stroke(j,k^2 if pick(2) else pick(4),t)
    kind=pick(10)
    if kind==0:a,b=colour(i)
    elif kind==1:(a,b),(c,d)=colour(i),colour(j)
    elif kind==2:
        a,b=colour(i)
        c,d=j+a%32,j+b%32
    elif kind==3:
        if pick(2):a,b=colour(i)
        c,d=2,0
    elif kind==7:c,b,d=b,i+19,i+19
    elif kind>7:a,b,c,d=i+pick(32),i+pick(32),j+pick(32),j+pick(32)
    if not pick(3):b,c=c,b
    return a,b,c,d

# Sites in rows which hold the original and reflected image side by side.
sites=(136,904,514,526,390,650,520,522)
def identify(c):
    i,k=divmod(c,32)
    if k<3:return -1-k
    if k<7:return sites[i]+(k-3 if k<6 else 1)*2048
    y,x=divmod(k-7,5)
    return sites[i]+1918+x+64*y

def segment(a,b):
    x,y=sorted((a,b))
    return (x,y) if x!=y else (-1,-1)

def inventory(n):
    pool={}
    while len(pool)<n:
        q=propose()
        a,b,c,d=map(identify,q)
        first,second=sorted((segment(a,b),segment(c,d)))
        if first!=second and max(first+second)>=0:
            key=(first,second)
            if key not in pool:pool[key]=q
    return list(pool.values())

# Compact each window from 32 stripes into 512 contiguous bytes.
# Five interleaving steps do all the copies within a Python integer.
T=bytes(2**((v+16)//32)-1 for v in range(256))
M=int.from_bytes(b'\xff'*512)
fold=[]
for j in range(6):
    k=128<<j
    fold.append((k,(2**8192-1)//(2**k+1)))
def windows(p,sites):
    q=b''.join(r+r[::-1] for i in range(3040,-1,-32) if (r:=p[i:i+32]))
    x=int.from_bytes(q.translate(T))
    crop=fold[0][1]
    tiles={-1:0,-2:M//17,-3:M}
    for j in sites:
        if j>=0:
            a=x>>(8*j)&crop
            for k,mask in fold[1:]:
                a=(a | a>>(k//2)) & mask
            tiles[j]=a
    return tiles

def collect(pool):
    sites=set()
    masks={}
    def points(*cs):
        subset=set()
        for c in cs:
            if c in subset:subset.remove(c)
            else:subset.add(c)
        if -1 in subset:subset.remove(-1)
        return masks.setdefault(tuple(sorted(subset)),len(masks))
    rules=[]
    for q in pool:
        a,b,c,d=map(identify,q)
        sites.update((a,b,c,d))
        rules.append((points(a,b),points(c,d),points(a,b,c,d)))
    singles=[t for t in masks if len(t)<=1]
    pairs=[t for t in masks if len(t)==2]
    longer=[t for t in masks if len(t)>2]
    new={masks[t]:i for i,t in enumerate(singles+pairs+longer)}
    rules=[(new[i],new[j],new[k]) for i,j,k in rules]
    ones=[t[0] if t else -1 for t in singles]
    fours=[t+(-1,) if len(t)==3 else t for t in longer]
    sites=[j for j in sites if j>=0]
    photos=open('train.x','rb')
    rows=bytearray()
    while p:=photos.read(3072):
        s=windows(p,sites)
        v=[s[a].bit_count() for a in ones]
        v.extend((s[a]^s[b]).bit_count() for a,b in pairs)
        v.extend((s[a]^s[b]^s[c]^s[d]).bit_count() for a,b,c,d in fours)
        rows.extend(32+32*(v[a]-v[b])//(64+v[c]) for a,b,c in rules)
    return rows

def standardize(pool,rows):
    for j,rule in enumerate(pool):
        col=rows[j::len(pool)]
        avg=sum(col)/len(col)
        var=sum(map_square[v] for v in col)/len(col)-avg*avg
        center=int(.5+avg)
        spread=max(1,int(.5+max(0,var)**.5))
        norm=bytes(12+max(-12,min(12,4*(v-center)//spread)) for v in range(256))
        yield bytes((*rule,center,spread)),bytes(col).translate(norm)
map_square=[v*v for v in range(256)]

def pack(values,width):
    return sum(x<<(width*j) for j,x in enumerate(values))

def bits(word):
    return [(word>>c)&1 for c in range(100)]

def unpack(word,width):
    mask=(1<<width)-1
    return [(word>>(c*width))&mask for c in range(100)]

# Keep odds and costs for all 100 classes in parallel lanes.
one=pack([1]*100,48)
high=one<<47
unit=pack([1]*100,16)
guard=unit<<15
chunk=unit*16
mod=(1<<48)-1
ODDS=65536
PRICE=4096
E=2.718281828459045

def exp_table(temp):
    shift=2 if temp>=48 else 1 if temp>=24 else 0
    e=[round(65535*E**(-(k<<shift)/temp)) for k in range(256)]
    return bytes(v%256 for v in e),bytes(v//256 for v in e),shift

def census(rows,table):
    # rows hold a shared upper bound minus each class's score, plus
    # a guard bit. Move that bound to within 15 points of the leader.
    # Saturate gaps at 255 to index a byte translation table.
    lo,hi,shift=table
    buf=bytearray(600)
    clip=unit*(255<<shift)
    keep=one*131071
    rounding=one*(1<<23)
    probs=[]
    for i,z in enumerate(rows):
        while z&guard!=guard:z+=chunk
        while (z-chunk)&guard==guard:z-=chunk
        rows[i]=z
        large=(z-clip)&guard
        g=((z>>shift)|large-(large>>15)).to_bytes(200,'little')[::2]
        a=g.translate(lo)
        b=g.translate(hi)
        buf[::6],buf[1::6]=a,b
        mass=sum(a)+256*sum(b)
        scale=((ODDS<<24)+mass//2)//mass
        probs.append(((int.from_bytes(buf,'little')*scale+rounding)>>24)&keep)
    return probs

def credited(labels,columns,temp):
    # The -d[label] term is independent of what the program says now.
    for col in columns:
        totals=[0]*100
        for y,v in zip(labels,col):totals[y]+=v-12
        yield pack([round(v*(ODDS*PRICE*.5/temp)) for v in totals],48)

def rebalance(labels,bias,probs,temp):
    freq=[labels.count(c) for c in range(100)]
    mass=unpack(sum(probs),48)
    # Use the same upper bound to price a constant vote. It is
    # convex in the proposed change, so locate its minimum by search.
    table=[E**(k/temp) for k in range(-255,256)]
    delta=[]
    for c,v in enumerate(bias):
        count=freq[c]*ODDS
        lo,hi=0,255
        j=255-v
        while lo<hi:
            mid=(lo+hi)//2
            change=mass[c]*(table[mid+j+1]-table[mid+j])*temp-count
            if change>0:hi=mid
            else:lo=mid+1
        delta.append(lo-v)
        bias[c]=lo
    return pack(delta,16)


# price a yes/no vote of +/- z nats against current guesses P[c].
# Its new label codelength minus the old is at most
# sum_c P[c]*(exp(vote[c])-1) - vote[label]   (log x <= x-1).
# Split exp(+/-z) into its average and half-difference. The first
# charges a flat fee per picture. The second is what's at stake in
# each class. Compare the two full edits and keep the cheaper one.
def terms(labels,columns,temp):
    costs=[];stake=[]
    for v in range(-12,13):
        yes=E**(v*.5/temp)
        costs.append(round(((yes+1/yes)*.5-1)*PRICE))
        stake.append(round((yes-1/yes)*.5*PRICE))
    for col,credit in zip(columns,credited(labels,columns,temp)):
        fee=ODDS*sum(col.count(v)*d for v,d in enumerate(costs))
        yield col,credit,fee,stake

def price(rule,probs):
    col,credit,fee,stake=rule
    grouped=[0]*25
    for v,p in zip(col,probs):grouped[v]+=p
    want=credit-sum(g*v for g,v in zip(grouped,stake))
    yes=(high+want-one)&high
    b=yes>>47
    positive=(high+want)&(yes-b)
    return (2*positive-want)%mod-fee,b

def shuffled(n):
    order=list(range(n))
    for i in range(1,n):
        j=pick(i+1);order[i],order[j]=order[j],order[i]
    return order

def update(rows,term,answer,sign):
    word=pack(answer,16)*sign
    step=[word*(v-12) for v in range(25)]
    return [h-step[v] for h,v in zip(rows,term[0])]

def teach(bank,labels,temp,size,passes,calibrate=True,start=None):
    rules,cols=zip(*bank)
    bids=list(terms(labels,cols,temp))
    table=exp_table(temp)
    rows=[guard]*len(labels)
    answers=[None]*size
    bias=bytearray([128]*100)
    if start:rows,bias=start
    bench=[]
    for epoch in range(passes):
        field=shuffled(len(bank))
        for turns,k in enumerate(shuffled(size)):
            group=field[k::size]+bench
            if answers[k] is not None:
                old,b=answers[k]
                rows=update(rows,bids[old],b,-1)
                group.append(old)
            probs=census(rows,table)
            finalists=sorted(((*price(bids[j],probs),j) for j in dict.fromkeys(group)),reverse=True)
            gain,w,j=finalists[0]
            bench=[i for _,_,i in finalists[1:4]]
            b=unpack(w,48)
            rows=update(rows,bids[j],b,1)
            answers[k]=(j,b)
            if calibrate and (turns%8==7 or turns==size-1):
                shift=rebalance(labels,bias,census(rows,table),temp)
                rows=[v-shift for v in rows]
        print('pass',epoch+1,flush=True)
        yield (rows,bias),[(rules[j],b) for j,b in answers]

resolution=bytes(2**v.bit_count()-1 for v in range(256))

def repaint(v):
    return int.from_bytes(v.to_bytes(512).translate(resolution))

def shades(tiles,words):
    page=[(M,M,0,0)]*4
    for a,b,c,d in words:
        m,n=tiles[a]^tiles[b],tiles[c]^tiles[d]
        g=repaint(m&~n)
        h=repaint(n&~m)
        forms=((g,h),(g,0),(h,0),(repaint(m^n),repaint(M^m^n)))
        for p,q in forms:
            page.append((p^q,p,p.bit_count()-q.bit_count(),(p^q).bit_count()))
    return page

def read_pairs(pairs,motifs):
    words=[tuple(map(identify,q[:4])) for q in motifs]
    sites={i for row in words for i in row if i>=0}
    find=[(4*i+k,4*j+l,1+bool(j)) for i,j,k,l in pairs]
    rows=bytearray()
    with open('train.x','rb') as f:
        while p:=f.read(3072):
            page=shades(windows(p,sites),words)
            row=bytearray(len(pairs))
            for z,(a,b,unit) in enumerate(find):
                m,g,i,j=page[a]
                n,h,k,l=page[b]
                scope=m&n
                shared=scope.bit_count()
                conflict=(scope&(g^h)).bit_count()
                local=32*(shared-2*conflict)//(64+shared)
                chance=32*i*k//(j*l+64*4096)
                row[z]=32+(local-chance)//unit
            rows.extend(row)
    return rows

def combinations(n,count,full):
    # Consult words alone or let them qualify one another. Don't
    # ask two questions which differ only by which witness went first.
    opts={}
    for i in range(1,n+1):opts[i,0,0,0]=None
    limit=n+n*(n-1)//2*(16 if full else 1)
    while len(opts)<min(count,limit):
        i,j=pick(n)+1,pick(n)+1
        if i<=j:continue
        k,l=(pick(4),pick(4)) if full and pick(3) else (0,0)
        opts[i,j,k,l]=None
    return list(opts)


def write_m(path,bias,pages,script):
    data=bytearray(bias)
    data.append(len(pages))
    for rule in pages:data.extend(rule[:4])
    for rule,answer in script:
        data.extend(rule)
        data.extend(pack(answer,1).to_bytes(13))
    open(path,'wb').write(data)


# Discovery uses eight brightness levels. Final votes use all 256.
def address(c):
    starts=(72,456,258,270,198,330,264,266)
    site,k=divmod(c,32)
    start=starts[site]
    if k<3:return 3072
    if k<7:return start+(k-3 if k<6 else 1)*1024
    y,x=divmod(k-7,5)
    return start+958+x+32*y

def triples(n):
    r={}
    while len(r)<n:
        a,b,c,d=propose()
        a,b,c=map(address,(a,b if pick(2) else d,c))
        if a!=c:r.setdefault((min(a,c),b,max(a,c)),None)
    return list(r)

lut=bytes(2**((k+16)//32)-1 for k in range(256))
def read_strips(pool,approximate):
    # Intern the three pair distances for each question.
    windows=sorted(set(i for triple in pool for i in triple))
    index={j:i for i,j in enumerate(windows)}
    lengths={(-1,-1):0}
    def edge(a,b):
        if a==b:return 0
        i,j=sorted((index[a],index[b]))
        return lengths.setdefault((i,j),len(lengths))
    questions=[(edge(a,b),edge(c,b),edge(a,c)) for a,b,c in pool]
    pairs=list(lengths)[1:]
    f=open('train.x','rb')
    rows=bytearray()
    # With 24 bits per pixel, a whole strip's SAD fits in one lane.
    staging=bytearray(448*3)
    mod=2**24-1
    high=int.from_bytes(b'\x80\0\0'*448)
    padding=bytes(448)
    noise=16 if approximate else 500
    while p:=f.read(3072):
        p+=padding
        if approximate:
            t=p.translate(lut)
            win=[int.from_bytes(t[a:a+448]) for a in windows]
            d=[0]+[(win[a]^win[b]).bit_count() for a,b in pairs]
        else:
            win=[];s=[]
            for a in windows:
                tile=p[a:a+448]
                staging[2::3]=tile
                win.append(int.from_bytes(staging))
                s.append(sum(tile))
            d=[0]
            for a,b in pairs:
                delta=high+win[a]-win[b]
                ok=delta&high
                pos=delta&(ok-(ok>>23))
                d.append(2*(pos%mod)-s[a]+s[b])
        rows.extend(64+64*(d[i]-d[j])//(d[k]+noise) for i,j,k in questions)
    for j,rule in enumerate(pool):
        col=rows[j::len(pool)]
        mean=round(sum(col)/len(col))
        spread=min(63,max(1,round((sum((v-mean)**2 for v in col)/len(col))**.5)))
        translation=bytes(12+max(-12,min(12,4*(v-mean)//spread)) for v in range(256))
        yield (*rule,mean,spread),bytes(col).translate(translation)

def export(rules,answers):
    value=0
    for j,bits in reversed(answers):
        a,b,c,m,s=rules[j]
        value=value<<149|s<<143|m<<136|c<<124|b<<112|a<<100|pack(bits,1)
    open("m","wb").write(value.to_bytes((149*len(answers)+7)//8))
def elect(bank,labels,temp,size,passes,answers=None):
    rules,cols=zip(*bank)
    bids=list(terms(labels,cols,temp))
    table=exp_table(temp)
    rows=[guard]*len(labels)
    fixed=answers is not None
    if fixed:
        for j,b in answers:rows=update(rows,bids[j],b,1)
    else:answers=[None]*size
    bench=[]
    for _ in range(passes):
        field=shuffled(len(bank))
        for k in shuffled(size):
            group=[] if fixed else field[k::size]+bench
            if answers[k] is not None:
                j,b=answers[k];group.append(j)
                rows=update(rows,bids[j],b,-1)
            probs=census(rows,table)
            ranked=sorted(((*price(bids[j],probs),j) for j in dict.fromkeys(group)),reverse=True)
            gain,w,j=ranked[0]
            bench=[i for _,_,i in ranked[1:5]]
            b=unpack(w,48)
            rows=update(rows,bids[j],b,1)
            answers[k]=(j,b)
        export(rules,answers)
    return [(rules[j][:3],b) for j,b in answers]

def fit(pool,size,temp,passes):
    labels=open('train.y','rb').read()
    short=elect(list(read_strips(triples(pool),True)),labels,temp,size,passes)
    rules,bits=zip(*short)
    actual=list(read_strips(rules,False))
    elect(actual,labels,temp,size,3,list(enumerate(bits)))

def fit_pairs(labels,questions):
    bank=list(standardize(questions,collect(questions)))
    for start,clauses in teach(bank,labels,16,128,3):pass
    pages=list(dict.fromkeys(r for r,b in clauses))
    assert pages
    pairs=combinations(len(pages),9216,True)
    album=[]
    for (a,b,g,h,mean,scale),col in standardize(pairs,read_pairs(pairs,pages)):
        assert mean<64 and 1<=scale<64
        album.append((bytes([a,b,g*64+mean,h*64+scale]),col))


    for (_,bias),script in teach(album,labels,45,857,3):pass
    write_m('m',bias,pages,script)

if __name__=='__main__':
    preset=input()
    sizes={'py42':(9,42,6),'py167':(16,167,6),'py812':(40,812,4)}
    if preset=='py17':
        fit(2048,17,6,4)
    elif preset=='cooccur' or preset in sizes:
        labels=open('train.y','rb').read()
        questions=inventory(4096)
        if preset=='cooccur':
            fit_pairs(labels,questions)
        else:
            bank=list(standardize(questions,collect(questions)))
            for (_,bias),chosen in teach(bank,labels,*sizes[preset]):pass
            model=bias+b''.join(rule+pack(bits,1).to_bytes(13) for rule,bits in chosen)
            with open('m','wb') as f:f.write(model)
    else:
        raise SystemExit('choose py17, py42, py167, py812, or cooccur')
