
def check_cube():
    from functools import reduce
    from operator import xor
    def syn(S):
        return reduce(xor,(H[i] for i in S),0)
    pts=list(product(range(4),repeat=3))
    H=[(1<<(4*i+j))|(1<<(16+4*i+k))|(1<<(32+4*j+k)) for i,j,k in pts]
    require(xor_rank(H)==37,'line check rank')
    boxes=[tuple(16*i+4*j+k for i,j,k in product(*ij)) for ij in product(combinations(range(4),2),repeat=3)]
    require(len(boxes)==216 and all(syn(b)==0 for b in boxes),'corner words')
    require(xor_rank([sum(1<<j for j in b) for b in boxes])==27,'tensor dimension')
    overlap=Counter(p for b in boxes for p in combinations(b,2))
    require(all(overlap[i,j]==3**sum(a==b for a,b in zip(pts[i],pts[j]))
                for i,j in combinations(range(64),2)), 'adjacency recovery')
    # Isometries determined by the image of an origin and its three neighbor cliques.
    maps=[]
    for p in permutations(range(4)):
        maps.extend((tuple(16*p[i]+4*j+k for i,j,k in pts),
                     tuple(16*i+4*p[j]+k for i,j,k in pts),
                     tuple(16*i+4*j+p[k] for i,j,k in pts)))
    maps.extend(tuple(16*v[a]+4*v[b]+v[c] for v in pts) for a,b,c in permutations(range(3)))
    require(all(syn(m[t] for t in b)==0 for m in maps for b in boxes) and 64*6*6**3==82944,'automorphisms')
    # Filter row/column parity directly, then split 4 slices into two unordered pairs of ordered slices.
    planes=[x for x in range(65536) if all((x & (15<<(4*i))).bit_count()%2==0 and
                  (x & (0x1111<<i)).bit_count()%2==0 for i in range(4))]
    require(len(planes)==512,'slice size')
    def conv(A,B):
        R=Counter()
        for i,a in A.items():
            for j,b in B.items():
                R[i+j]+=a*b
        return R
    weights=Counter()
    for z in planes:
        h=Counter(x.bit_count()+(x^z).bit_count() for x in planes)
        weights.update(conv(h,h))
    # Independent evaluation via Walsh transform over the nine inner bits.
    inner=lambda x: sum(((x>>(4*i+j))&1)<<(3*i+j) for i,j in product(range(3),repeat=2))
    z=1<<28
    T=[0]*512
    for x in planes:
        T[inner(x)]=z**x.bit_count()
    for r in range(9):
        d=1<<r
        for i in range(512):
            if not i&d:
                T[i],T[i+d]=T[i]+T[i+d],T[i]-T[i+d]
    require(sum(t**4 for t in T)==512*sum(v*z**k for k,v in weights.items()),'Walsh enumerator')
    require(weights[0]==1 and sum(weights.values())==2**27 and min(i for i in weights if i)==8 and weights[8]==216,'distance')
    def mac(W,k):
        out={}
        for j in range(65):
            w=sum(a*sum((-1)**t*comb(i,t)*comb(64-i,j-t) for t in range(j+1)) for i,a in W.items())
            require(w>=0 and w%(1<<k)==0,'dual integer')
            if w:out[j]=w>>k
        return out
    dual=mac(weights,27)
    require(mac(dual,37)==dict(weights) and min(i for i in dual if i)==4 and dual[4]==48,'dual')
    S={syn(t) for j in range(4) for t in combinations(range(64),j)}
    require(len(S)==43745,'bounded distance')
    layer=Counter(syn(t) for t in combinations(range(64),4))
    hist=Counter(layer.values())
    require(hist=={4:108,2:6912,1:comb(64,4)-2*6912-4*108} and S.isdisjoint(layer),'four-flip multiplicities')
    # Coset enumerator by direct bit subsets vs syndrome DP on a 3x2x2 toy cube.
    small=[(1<<(3*i+j))|(1<<(6+3*i+k))|(1<<(12+2*j+k)) for i,j,k in product(range(3),range(2),range(2))]
    group=Counter()
    for m in range(4096):
        s=reduce(xor,(x for i,x in enumerate(small) if m>>i&1),0)
        group[s]+=13**m.bit_count()
    # Independent syndrome recurrence, all 2^10 fibers, using packed coefficients.
    polys={0:1}
    for h in small:
        d=Counter(polys)
        for a,v in polys.items():d[a^h]+=13*v
        polys=d
    require(group==polys and len(group)==1024,'syndrome recurrence')
    def burst_ok(order,b,two):
        slices=[set(order[i:i+b]) for i in range(65-b)]
        return all(xor_rank([H[j] for j in s])==len(s) for s in
                   ((a|b for a,b in combinations(slices,2)) if two else slices))
    require(burst_ok(range(64),21,False) and not burst_ok(range(64),22,False)
            and burst_ok(range(64),5,True) and not burst_ok(range(64),6,True),'burst cutoffs')
    rng=random.Random(1344)
    null=Counter()
    for _ in range(32):
        p=rng.sample(range(64),64)
        null[burst_ok(p,22,False),burst_ok(p,6,True)]+=1
    require(sum(null.values())==32,'permutation null')
    print('Lear A=',sorted(weights.items()))
    print('Lear dual=',sorted(dual.items()))
    print('Lear aut=82944 layer4=',sorted(hist.items()),'permuted(22,6)=',sorted(null.items()))
