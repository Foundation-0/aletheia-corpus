"""Run from the field-test directory with pinned repos available, using python3 -B."""
from pathlib import Path
from math import factorial,comb,isqrt,lcm,prod
from itertools import combinations,accumulate
from functools import cache
import json,subprocess,ast,re
base=Path('[REDACTED_SECRET:unix_home_path]/Projects')
refs={'repo':'28328e858','math0':'bb2f250','continuum':'1f61088'}
@cache
def read(tree,rev,file):
    path=Path('repo') if tree=='repo' else base/tree
    return subprocess.check_output(['git','-C',path,'show',rev+':'+file],text=True).splitlines()
inventory=json.loads(Path('NEW_SOLVES_INVENTORY.json').read_text().replace(')" multiset',') multiset'))
assert len(inventory)==28
A=[]; extra=[]
def add(idx,name,file,lines,desc,kind,data,tree='repo',rev=None):
    rev=rev or refs[tree]
    if not file.endswith(('.md','.lean','.py')): file='lean/Conjectures/'+file+'.lean'
    raw=read(tree,rev,file)
    for number in re.findall(r'\d+',lines):assert 0<int(number)<=len(raw)
    obj=dict(id=name,domain=inventory[idx-1]['id'] if idx else name.split('.')[0],source_file=f'{tree}@{rev}/{file}',source_lines=lines,description=desc)
    if kind=='M':
        n=len(data)
        assert 1<=n<=8 and all(len(r)==n for r in data) and data==[list(r) for r in zip(*data)]
        obj.update(kind='sym_matrix',dim=n,entries=sum(data,[]))
    if kind=='P':obj.update(kind='poly',coeffs=data)
    if kind=='S':obj.update(kind='sequence',terms=data)
    (A if tree=='repo' else extra).append(obj)
def mat(n,f):return [[int(f(i,j)) for j in range(n)] for i in range(n)]
def cycle(n):return mat(n,lambda i,j:(i-j)%n in (1,n-1))
def gram(rows):return [[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows]
def diag(v):return mat(len(v),lambda i,j:v[i] if i==j else 0)
R='results/'
add(1,'perm.cube','PermExpandersAccounting','474-485','n=6, three disjoint swaps. Unweighted Cayley adjacency in binary order, not an expansion claim.','M',mat(8,lambda i,j:(i^j).bit_count()==1))
f=R+'erdos-616-local-transversals/LINEAR-ERRORS.md'
add(2,'e616.lower',f,'13-16','Largest integer t satisfying 16t <= 3r for r=3..34. Construction threshold only.','S',[3*r//16 for r in range(3,35)])
add(2,'e616.upper',f,'4-13','Ceiling upper bound for r=3..34 via exact rational division.','S',[(10**8*(r+2)+500000000)//500000001 for r in range(3,35)])
def extremal(n,t):
    best=0
    for mask in range(1<<n):
        if mask.bit_count()<=best: continue
        sums=1
        for j in range(n):
            if mask>>j&1:sums|=sums<<(j+1)
        if not (sums>>t&1):best=mask.bit_count()
    return best
F=[extremal(n,n+1-n%2) for n in range(1,17)]
assert F==[n//2 for n in range(1,17)]
add(3,'e361.odd','Erdos361OddTarget','33-39,79-80','N=1..16, t least odd >=N, q=2. Exhaustive F equals floor(N/2). Removing t itself never changes avoidance.','S',F)
add(4,'folkman.symp2','DensityFolkmanSymplectic','43-46','Coordinate matrix of the alternating form over F2, canonical bit representatives. Symmetric only in characteristic two.','M',mat(4,lambda i,j:i^j==1))
add(5,'bell.logder',R+'bell-skandera/PROOF.md','42-46','Numerator of the logarithmic derivative in the trace estimate.','P',[24,-78,29])
add(6,'e676.hits','Erdos676SquareDensity','42-48','w identically 1 and a0=1. Number of bases m>=2 with a hit, n=1..64.','S',[sum(n%(m*m)==0 for m in range(2,isqrt(n)+1)) for n in range(1,65)])
add(9,'e158.exponent','Erdos158TwoRepresentations','19-24','Minimal polynomial of the positive exponent sqrt(6)-2, obtained by squaring x+2.','P',[-2,4,1])
add(10,'e1194.code','Erdos1194PerfectDifferences/CloseLevels','46-53','Identifier polynomial in i with J=2M=40000 per repo/lean/Conjectures/Erdos1194PerfectDifferences.lean:36-40.','P',[0,4*40000**2+1,1])
add(11,'e404.prefix',R+'erdos-404-factorial-sums/fixed-start.md','3-12,16-22','Consecutive admissible sums 1!+...+n!, n=1..20, not maximal valuations.','S',list(accumulate(map(factorial,range(1,21)))))
@cache
def stir(n,k):
    if not n or not k:return int(n==k)
    return stir(n-1,k-1)+k*stir(n-1,k)
def nested(n):
    # append a zero row and column, then order the nonzero row and column classes.
    return sum((factorial(k)*stir(n+1,k+1))**2 for k in range(n+1))
add(12,'e761.nested','Erdos761Orientations','59-66','Number of labelled nested t by t Boolean matrices, t=1..10. Sum over k of (k! S(t+1,k+1))^2 using ordered nonzero row and column blocks.','S',list(map(nested,range(1,11))))
marks=[0]; used=set(); vals=[0]
for n in range(24):
    v=vals[-1]+1
    while used & {marks[-1]+v-x for x in marks}: v+=1
    used.update(marks[-1]+v-x for x in marks)
    marks.append(marks[-1]+v);vals.append(v)
    assert len(used)==comb(len(marks),2)
add(13,'e357.greedy','Erdos357Greedy','23-42','a_0..a_24, first increasing choice preserving distinct interval sums.','S',vals)
def unitfree(n):
    den=lcm(*range(1,n+1))
    # For each candidate set, test subset sums of the smaller reciprocals.
    for k in range(n,0,-1):
        for subset in combinations(range(1,n+1),k):
            sums={0}
            for a in subset[::-1]:
                if den//a in sums: break
                sums|={s+den//a for s in sums if s+den//a<=den}
            else:return k
add(14,'e301.max','Erdos301Density','38-41,311-314','Exhaustive unitFree maximum on [1,n], n=1..14, common-denominator subset sums.','S',list(map(unitfree,range(1,15))))
add(15,'e1192.delta',R+'erdos-1192-quadratic-energy/PROOF.md','7-21','Energy threshold delta for r=3..14 at d=r-2.','S',[comb(r-1,2) for r in range(3,15)])
def bound(k):
    d=10**45
    roots=[isqrt(j*d*d) for j in range(1,k+1)]
    lo,hi=[10**6*k**4*prod(6*d+s+int(up and s*s!=j*d*d) for j,s in enumerate(roots,1))//d**k for up in (0,1)]
    assert lo==hi
    return 1+lo
add(16,'e554.upper','Erdos554OddCycleRatios/Five','1013-1017','Floor of proved C5 Ramsey upper bound for k=1..8. Integer square-root enclosures agree after flooring.','S',list(map(bound,range(1,9))))
add(17,'rainbow.C7','RainbowSevenCycleDefs','315-318,333','Adjacency of the cycle template on residues modulo 7. See results/rainbow-seven-cycle/README.md:7.','M',cycle(7))
add(18,'jalan.H4','JalanMoshkovitzGroups','506-516','Character table for two cyclic factors of order 2 in binary order.','M',mat(4,lambda i,j:(-1)**((i&j).bit_count())))
# One slot per label in A and B_1 at q=2, m=1. All A labels, and B_1 labels restricted to d<2.
def gadget(i,j):
    if i//4==j//4:return i!=j
    a,b=sorted((i,j))
    return (b-4)//2!=a//2+a%2
add(19,'afkk.labels','AFKKRandomInducedSubgraphs','391-402,419-429,436-446','Induced label block at q=2,m=K=s=1. A then B1, each with binary labels 00,01,10,11. Symmetrized grpRel, not a whole counterexample.','M',mat(8,gadget))
def weak(n,a):
    S={0}; h=0
    while len(S)<n:
        S|={(x+a+y)%n for x in S for y in (0,1)}; h+=1
    return h
add(20,'leqiu.D','LeQiuExactRatio','351-353','Minimum weak order over consecutive pairs for n=2..33, including zero-fold sums per LeQiuOrderRatio.lean:38-52.','S',[min(weak(n,a) for a in range(n)) for n in range(2,34)])
add(21,'ng.blowup2','AbreuBrondaniEqualityCase','15-18,1330-1337','Balanced path blow-up t=2 in consecutive pairs, endpoint pairs cliques.','M',mat(8,lambda i,j:abs(i//2-j//2)==1 or i!=j and i//2==j//2 in (0,3)))
add(22,'cover.smooth',R+'erdos-1188-covering-systems/proof.md','22-29','Upper count x minus sum floor(x/p) for primes sqrt(x)<p<=x, x=2..33, includes 1.','S',[x-sum(x//p for p in range(isqrt(x)+1,x+1) if all(p%i for i in range(2,isqrt(p)+1))) for x in range(2,34)])
add(23,'sidon.size','BinarySidonCyclicCodes','18-22','Extremal cyclic code cardinality for k=4..19.','S',[2**k+1 for k in range(4,20)])
add(24,'pentagon.gram',R+'turan-augmented-pentagon/PROOF.md','3-6,22-23','r=3 edge incidence Gram. Each triple is the common stem plus a cycle edge.','M',gram([[1]+[int(j in (i,(i+1)%5)) for j in range(5)] for i in range(5)]))
add(25,'mccrea.H3',R+'mccrea-single-crossover/PROOF.md','32-44','Denominator factor H for the first admissible k=3.','P',[1,-2,0,0,1])
add(26,'swanson.B','SaganSwansonNormality','60-62,97-103','First-kind type B c_B[3,0]=[1][3][5].','P',[sum(i+j==k for i in range(3) for j in range(5)) for k in range(7)])
add(27,'convex.distance','FranklGeherSagdeevTothStrictConvexity','16-18','Twice the distance multiplier as a polynomial in t_i+t_k.','P',[2,0,1])
add(28,'star.ranks','HolroydTalbotDoublePartitions/Core','19-24','Full star sizes at ranks 1..4 on eight blocks each with two singleton classes. Choose other blocks and labels per HolroydTalbotDoublePartitions/Compress.lean:43.','S',[comb(7,r-1)*2**(r-1) for r in range(1,5)])
add(0,'weetman.C5','WeetmanLocalFinite','12-17,37-43','Local SRG instance (5,2,0,1), link of the icosahedron. Boundary lambda=0, not the new positive-lambda case.','M',cycle(5))
add(0,'betermin.FCC','BeterminColdSpots','11-13,768-770','D3 basis 011,101,110 of determinant 2.','M',gram([[0,1,1],[1,0,1],[1,1,0]]))
add(0,'betermin.BCC','BeterminColdSpots','11-13,772-774','Four times the Gram of the dual basis of the FCC entry. Twice the basis is J-2I.','M',gram(mat(3,lambda i,j:1-2*(i==j))))
rows=[(x,y) for x in range(4) for y in range(-5,6) if x or y>0]
assert len(rows)==38
add(0,'zonotope.box',R+'cosimple-zonotope-containment/PROOF.md','22-30,141-147','Relation Gram A^T A of the 38 representatives with half-sides 3 and 5.','M',gram(list(zip(*rows))))
add(0,'dukes.p7','DukesRevstackFiniteRows000To007','93-98','Reduced revstack coefficient row at order seven.','P',[1,119,1183,2398,1183,119,1])
add(0,'plactic.row10','SaganWilsonPlacticModeCounterexample','39-44,58-60','Length-ten centralizer coefficients k=0..9 in the source basis, kept as a sequence.','S',[0,1,250,4917,29648,75095,88704,43414,4861,1])
def cluster():
    coeff=[0]*7
    for mask in range(64):
        groups=[{i} for i in range(4)]
        for bit,(u,v) in enumerate(combinations(range(4),2)):
            if mask>>bit&1:
                groups[u]|=groups[v]
                for x in groups[u]: groups[x]=groups[u]
        coeff[mask.bit_count()]+=2**len({id(g) for g in groups})
    return coeff
add(0,'tutte.K4','research/tutte-growth-lean/Conjectures/TutteGrowth/Polynomial.lean','348-359','Random-cluster form Z(K4,2,w) enumerating all edge subsets of the smallest simple cubic graph.','P',cluster(),rev='9ec5947dd')
add(0,'planar.penalty',R+'erdos-unit-distance-moments/MOMENTS.md','23-28','Single pair penalty u=(r-1)^2 in the scaled squared distance.','P',[1,-2,1],rev='9d041acc5')
def own(name,file,lines,desc,kind,data,rev='bb2f250'):
    add(0,name,file,lines,desc,kind,data,'math0',rev)
f='studies/erdos23-odd-girth-7-sharp/README.md'
own('m23.C7',f,'13-15','Balanced C7 blow-up at m=1.','M',cycle(7),'1b0c483')
own('m23.cut',f,'13-15','Sharp D2 of balanced C7 blow-ups for m=1..12.','S',[i*i for i in range(1,13)],'1b0c483')
for line,name,d,lam,mu in [(41,'Petersen',3,0,1),(42,'HoffmanSingleton',7,0,1),(43,'Clebsch',5,0,2),(44,'Schlafli',16,10,8)]:
    u,v=lam-mu,d-mu
    own('srg.'+name,'certs/graph-theory/extremal-graph/docs/srg.md',f'9-20,32-{line}',f'Minimal polynomial (x-d)(x^2-ux-v) for {name}, parameter row {line}.','P',[d*v,d*u-v,-u-d,1])
f='studies/matmul-rank-sparsity-zero-import/verify_matmul_schemes.py'
for name,start,end in [('Strassen',21,27),('Laderman',50,72)]:
    scheme=read('math0','53dc26c',f)[start-1:end]
    if name=='Strassen':
        own('mm.Strassen',f,'15-28','Gram of seven left-input coefficient vectors in scheme order.','M',gram([[{'+':1,'-':-1,'0':0}[c] for c in row.split()[0]] for row in scheme]),'53dc26c')
    else:
        own('mm.Laderman',f,'15-17,49-73','Nonzero support of each rank-one tensor term in listed order, product of three factor supports. Order dependent.','S',[prod(len(x.strip().replace('0','')) for x in row.split()) for row in scheme],'53dc26c')
f='studies/exact-bareiss-diagdom-psd/verify_exact_bareiss_diagdom_psd.py'
for i in [122,125,128]:
    name,value=read('continuum','1f61088',f)[i-1].split('=')
    add(0,'psd.'+name.strip(),f,str(i),'Exact verifier matrix '+name.strip()+'.','M',ast.literal_eval(value),'continuum')
add(0,'kahler.eta4','packages/kahler-schur-ptkrein/verify_kahler_schur_ptkrein.py','580','KREIN_ETA4 metric.','M',diag([2,2,1,-3]),'continuum')
merged=Path('../lpi294_doors_deep_strike/MERGED_ALGEBRAIC_OBJECTS.json')
ref=json.loads(merged.read_text())
for key,side in [('OUR_MATH','modern_objects'),('HISTORICAL','historical_objects')]:
    targets=ref[side]
    for x in targets:
        line=next(i for i,s in enumerate(merged.read_text().splitlines(),1) if '"id": "'+x['id']+'"' in s)
        x.setdefault('source_file',str(merged))
        x.setdefault('source_lines',str(line))
    targets=targets+(extra if key=='OUR_MATH' else [])
    print(key,len(A),len(targets))
    assert len(A)==35 and len(extra)==12 and len({o['id'] for o in A+targets})==len(A+targets)
    packet=dict(schema='aletheia.alg_sieve.v1',source_objects=A,target_objects=targets)
    Path('CATALOG_1337_VS_'+key+'.json').write_text(json.dumps(packet,indent=2,ensure_ascii=False)+'\n')
