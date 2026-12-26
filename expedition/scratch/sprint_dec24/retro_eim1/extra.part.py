
def check_extensions():
    # Arbitrary per-center masks. Compare the graph product with direct bit flips.
    for C,n in [((0,7,25,30),5),((0,7),4)]:
        edges=[(i,j) for i,j in combinations(range(len(C)*n),2)
               if ((C[i//n]^(1<<(i%n)))^(C[j//n]^(1<<(j%n)))).bit_count()==1]
        for m in range(1,n+1):
            for S in product(tuple(combinations(range(n),m)),repeat=len(C)):
                nodes={n*k+j for k,A in enumerate(S) for j in A}
                masks={x^(1<<j) for x,A in zip(C,S) for j in A}
                e=sum(i in nodes and j in nodes for i,j in edges)
                require(sum((x^(1<<j)) in masks for x in masks for j in range(n))==2*e,'variable masks')
    # Checksum coloring on blocks over punctured nonperfect and perfect codes:
    # all one-position changes violate the checksum.
    for n in (4,7):
        for l in (1,2,3):
            A={v for v in product(range(n),repeat=l) if sum(v)%n==0}
            require(len(A)==n**(l-1) and all(sum(a!=b for a,b in zip(x,y))>=2
                    for x,y in combinations(A,2)),'checksum')
    # Device state spectrum: verify det identity via independent elimination.
    def det(mat):
        m=list(map(list,mat))
        prev=1
        for i in range(len(m)-1):
            piv=m[i][i]
            require(piv!=0,'pivot')
            for j in range(i+1,len(m)):
                t=m[j][i]
                for k in range(i+1,len(m)):
                    val=m[j][k]*piv-m[i][k]*t
                    require(val%prev==0,'exact division')
                    m[j][k]=val//prev
            prev=piv
        return m[-1][-1]
    for h in (1,2):
        for q in (1,2):
            st=[s for i in range(h+1,2*h+1) for s in product(range(q),repeat=i)]
            n=len(st)
            for x in range(3,n+4):
                a=[[x*(i==j)-int((s[h:] if len(s)==2*h else s)==t[:-1])
                    for j,t in enumerate(st)] for i,s in enumerate(st)]
                require(det(a)==x**(n-h)*(x**h-q**h),'state graph spectrum')
    for h in (2,3,64):
        for r in range(1,h+1):
            for j in range(3):
                L=h+r+h*j
                length=h+1+(L-1)%h
                require(length==h+r and ((L%h==0)==(length==2*h)), 'phase')
    # Two-bit implementation and conditional mask tradeoff.
    require(2**54==4**27 and 3*6**3==648 and 2*6912+4*108+621120==comb(64,4),'paired symbols')
    for n in (4,5,64):
        odds=n+comb(n,3)
        evens=comb(n,2)
        require(n*evens==n*(n-1)+3*comb(n,3) and odds>=evens, 'incidence degrees')
    # Audit E17-E20 and a matched within-row permutation control on the raw capture.
    raster=[[ord(c)-10240 for c in row[:20]] for row in PORTAL if re.match('[\u2800-\u28ff]{20}',row)]
    row_totals=[sum(c.bit_count() for c in row) for row in raster]
    E=sum(row_totals)
    L=len(raster)+20*sum(x!=0 for x in row_totals)
    N=sum(bool(c) for row in raster for c in row)
    sw=L+sum(3+(comb(8,c.bit_count())-1).bit_length() for row in raster for c in row if c)
    require((len(raster),E,L+8*N,sw,(comb(20640,E)-1).bit_length())==(129,1038,7737,6867,5931),'raster')
    def active(a,k):
        return 1-F(comb(a-8,k),comb(a,k))
    mu=L+160*sum(active(160,k) for k in row_totals)
    mu0=129+2580*(1-F(comb(20640-160,E),comb(20640,E)))+20640*active(20640,E)
    rng=random.Random(6344)
    trials=[L+8*sum(len({j//8 for j in rng.sample(range(160),k)}) for k in row_totals) for _ in range(99)]
    require((int(100*mu),int(100*mu0),min(trials))==(846898,968981,8257) and 7737<mu<mu0,'raster matched rows')
    print('raster S2=7737 SW=6867 exact E[S2] floors at 0.01 (rows,global)',int(100*mu),int(100*mu0),'row MC99 min',min(trials))
    print('PASS variable masks, checksum, two-bit lift, independent spectrum determinant')


def main():
    require(os.environ.get("CUDA_VISIBLE_DEVICES")=="","disable CUDA before starting")
    tree=ast.parse(Path(__file__).read_text(encoding="utf8"))
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(tree)),'bare assertion')
    require(not any(isinstance(n,ast.Constant) and isinstance(n.value,float) for n in ast.walk(tree)),'floating literal')
    for f in (check_clock,check_queue,check_plays,check_vow,check_cube,check_daughter,
              check_themes,check_pairs,check_poem,check_extensions):
        f()
    print("PASS Stage 1B / 10 suites / integer and rational checks / 0 failures")

if __name__=="__main__":
    main()
