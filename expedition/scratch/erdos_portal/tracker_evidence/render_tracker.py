import json
import pathlib
import re
from collections import Counter, defaultdict
from urllib.parse import quote

D = pathlib.Path(__file__).parent
OUT = D.parent / 'MATH0_ERDOS_TRACKER_ISSUE.md'
MAIN = '3bebf8dcd7c7f1004f9488bfbfa01b6b20515f5a'
M = 'Foundation-0/math0'
I = 'Foundation-0/incentre-lattices'
G = 'Foundation-0/ground0'
Q = 'Foundation-0/quotient-lp-bounds'
C = 'Foundation-0/covering-min-modulus'
Z = '0thernes/erdos142-z4-4-exact128-hadamard'
B = '0thernes/barker-hadamard-frontier'
F = 'google-deepmind/formal-conjectures'
J = '1337isnot1337/solved-conjectures'
used = {}
rows = {}
details = {}
def read(repo, n):
    return json.loads((D / (repo.replace('/','__')+'__'+str(n)+'.json')).read_text())
def link(label, url):
    return f'[{label}]({url})'
def problem(n):
    return link(f'#{n}', f'https://www.erdosproblems.com/{n}')
def pr(repo,n):
    p=read(repo,n)
    used[repo,n]=p
    return link(f'{repo.split("/")[1]} #{n}',p['url'])
def branch(repo,n):
    p=read(repo,n)
    if p['state']=='OPEN':
        hr=p['headRepositoryOwner']['login']+'/'+p['headRepository']['name']
        b=p['headRefName']
        return link(b,'https://github.com/'+hr+'/tree/'+quote(b,safe='/'))
    return link('main','https://github.com/'+repo+'/tree/main')
def file(repo,n,path,label=None):
    p=read(repo,n)
    assert path in {x['path'] for x in p['files']} or path in {x['path'] for x in json.loads((D/(repo.replace('/','__')+'__'+str(n)+'_tree.json')).read_text())['tree']}, (repo,n,path)
    return link(label or path.rsplit('/',1)[-1],f'https://github.com/{repo}/blob/{p["headRefOid"]}/{quote(path,safe="/")}')
def mainfile(path,label=None):
    assert path in {x['path'] for x in json.loads((D/'math0_tree.json').read_text())['tree']},path
    return link(label or path.rsplit('/',1)[-1],f'https://github.com/{M}/blob/{MAIN}/{quote(path,safe="/")}')
def files(repo,n,base,names):
    return ', '.join(file(repo,n,base+x) for x in names.split())
def pbranch(repo,n):
    return f'{pr(repo,n)} ({read(repo,n)["state"]}), {branch(repo,n)}'
def add(n,summary,status,key,checks,prs,primary,body):
    rows[n]=[problem(n),summary,status,key,checks,prs,primary]
    details[n]=body
def proof_files(repo,n,base,names):
    return '**Proofs and reproduction.** '+files(repo,n,base,names)+'.'

s1088='studies/erdos_1088/'
s217='studies/erdos_217/'
s317='studies/erdos_317_287/'
s203='erdos_203/'
p164=pbranch(M,164);p165=pbranch(M,165);p166=pbranch(M,166);p133=pbranch(I,133)
add(1088,'Rainbow subsets in high dimensions','Sharp Theorem / Partial / Unconditional Bound',
    '$\\log_2 f_d(n)\\le 2^{44}n^2\\sqrt d$; sharp Hamming maximum 1,024',
    '22,200,218 checks, 28 cross-checks, 21 mutations',p164,
    files(M,164,s1088,'README.md uniform.md codes.md verify.py'),
    f'''{p164}.

Let $f_d(n)$ be the least size of a set in $\\mathbb R^d$ guaranteeing an $n$-point subset with all $\\binom n2$ distances distinct. Howe, Huffman, Kohlmeyer and Kruer already proved the fixed-$n$ subexponential bound ([paper](https://hexagonmath.org/pdf/2611.00766v1)). Eibl obtained $2^{{O_n(\\sqrt d)}}$ ([proof](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex)). The submitted written proof makes the dependence on $n$ explicit: for $d\\ge1,n\\ge3$, $\\log_2 f_d(n)\\le2^{{44}}n^2\\sqrt d$. This is subexponential when $n=o(d^{{1/4}})$ and gives rainbow subsets of size $\\Omega(\\sqrt R\\,d^{{1/4}})$ in binary codes of rate at least $R>0$. Brukhim, Bruner and Raz give the stronger constant-density estimate ([paper](https://arxiv.org/abs/2510.10869)). The general order for fixed $n\\ge4$ remains open.

- With $D=d+1$, $f_d(4)\\ge\\binom D5+2D+1$ for $d\\ge5$. For each fixed $n\\ge5$ the signed layers add $\\Omega_n(D^{{n-3}})$ to the $\\binom D{{\\binom n2-1}}$ construction for large $D$.
- Keeping the entire centred weight-five layer in the zero-sum hyperplane, for all sufficiently large $D$ the maximum number of extra points avoiding a rainbow quadruple is between $2D$ and $2D+13$.
- In the extended binary $[16,11,4]$ Hamming code, a rainbow-four-free subset has at most 1,024 words, with equality precisely for transversals of the complement pairs. At size $1024-e$ there are at most $2e$ complete pairs. A separate Delsarte dual gives the sharp 1,024 maximum for 15-bit codes with distances $\\{{4,6,8,10,12\\}}$. The root constructions with 25 and 241 points give finite examples in dimensions 4 and 8.
- Exact verification reports 22,200,218 finite checks (including 2,096,128 codeword pairs, 65,536 complement occupancy masks, all quadruples in the 32-word block and 72- and 144-point constructions, 243 elimination coefficients), 28 independent comparisons and 21 rejected mutations. Three isolated Python modes give identical JSON. The verifier prints the certificate to standard output at this revision. The general arguments are written proofs submitted for review.

{proof_files(M,164,s1088,'README.md uniform.md rectangles.md layers.md extensions.md matching.md codes.md verify.py exact.py matching.py geo_oracle.py ham_oracle.py spectral_oracle.py matching_oracle.py')}

Related questions are {problem(503)} (isosceles triples, Blokhuis's bound), {problem(1089)} (distinct distances in the entire set) and {problem(1208)} (fixed dimension, input size tending to infinity). The distinctions and inequalities are in {file(M,164,s1088+'README.md')}.''')
add(217,'Planar crescent configurations','Obstruction / Sharp Theorem','Six-vector shell: nine points force ≥9 distances; marked eight-point extensions excluded through 14','25,006 checks, 9,039 cross-checks, 17/17 mutations',p133,files(I,133,s217,'README.md shell.md verify.py ERDOS_217_CERT.json'),
f'''{p133}.

A crescent of size $n$ is in general position (no three collinear, no four concyclic) and its distinct distances have multiplicities $1,\\ldots,n-1$. The sharp lattice theorem applies to nine triangular-lattice points in general position with exactly eight pairs on one squared-length shell represented by six vectors. They determine at least nine distances, with equality attained. There is no restriction on diameter, and shells of greater size remain outside the argument.

- For the marked eight-site pattern $(0,0),(-2,1),(-1,-1),(0,2),(2,0),(-2,-1),(1,-3),(3,-2)$ in the basis $1,e^{{i\\pi/3}}$, the distance multiplicities are $1,4,5,6,7,2,3$ at squared lengths $1,3,4,7,13,19,21$. Mixed cubic Gram minors force the pattern up to similarity, including each of the 28 single-edge releases. For extensions to 9, 10, 11, 12, 13 and 14 points in the real plane the distinct-distance minima are 9, 10, 11, 13, 14 and at least 14 respectively. Thus no crescent of those sizes contains the specified pattern even after one edge is released.
- For triangular squared diameter at most 81, nine points with multiplicities 1 through 8 have at least three violations (collinear triples plus genuine concyclic quadruples), attained by one similarity class. The nine-point equality pattern itself forces similarity in the real plane. The bounded search also gives one eight-point crescent similarity class. Square-lattice controls exclude five points through squared diameter 20 and seven through 40.
- 25,006 exact checks, including 9,039 independent comparisons and 17/17 rejected mutations. The two plane enumerations agree on 696 rational and 2,092 irrational candidate points before the general-position filter. All three isolated Python modes reproduce the committed certificate byte for byte.

Credit Pomerance, Palásti, Chen et al. ([classification](https://arxiv.org/abs/1610.07836)), IheartTesla's [nine-point example](https://www.erdosproblems.com/forum/thread/217#post-8735), and Wang's [nine-point exclusion](https://arxiv.org/abs/2611.03688) and [subsequent asymptotic claim](https://hexagonmath.org/2612.02041v1). Our calculations have the restricted scopes above. The two recent preprints have yet to be independently replayed here.

{proof_files(I,133,s217,'README.md shell.md ERDOS_217_CERT.json verify.py extensions.py geometry.py lattice.py motion.py mutants.py oracle.py rigidity.py shell.py')}''')
add(317,'Signed reciprocal sums, part 2','Partial / Unconditional Bound','All-cutoff digit criterion; equality only at 1–4 through $2\\cdot10^9$; density bound','98,308,118 checks jointly with #287, 80,425 cross-checks, 19/19 mutations',p165,files(M,165,s317,'SIGNED.md DENSITY.md verify.py CERT.json'),
f'''{p165}.

Put $L_n=\\operatorname{{lcm}}(1,\\ldots,n)$ and $B(n)=L_n$ times the least positive absolute value of $\\sum_{{k\\le n}}\\delta_k/k$, $\\delta_k\\in\\{{-1,0,1\\}}$. The written construction gives necessary and sufficient prime-power first-digit tests for $B(n)=1$ for every cutoff. More generally it constructs signs for each admissible scaled integer $u$ with $|u|/L_n\\le 2H_{{\\lfloor\\sqrt n\\rfloor}}-H_n$. The density theorem gives upper density at most $6\\alpha$ for $\\{{n:B(n)\\le e^{{\\alpha n}}\\}}$ for $0<\\alpha\\le1/8$, with a further nontrivial estimate for $\\alpha<233/1830$.

The interval sweep establishes $B(n)=1$ exactly at $1,2,3,4$ among $n\\le2\\cdot10^9$ and $B(n)>\\sqrt n$ for every $29\\le n\\le2\\cdot10^9$. This extends the [earlier computation to one billion](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals). Isolated equalities beyond the cutoff remain possible.

The joint verifier for #317 and #287 records 98,308,118 checks, 80,425 cross-checks and 19/19 rejected mutations, counted once for the combined study. The independent oracle enumerates signs through $n=11$ and directly computes the first failing prime through 2,000. The full sweep checks constant intervals with an independent count of their events. Three isolated Python modes reproduce the certificate.

{proof_files(M,165,s317,'README.md SIGNED.md DENSITY.md signed.py intervals.py oracle.py mutations.py verify.py CERT.json')}''')
add(287,'Unit fractions summing to one, gaps at most two','Partial / Unconditional Bound','Exact one-prime completion; consecutive-denominator exclusions past $4\\cdot10^{1096}$','Shared #317/#287 count above',p165,files(M,165,s317,'GAPS.md pairs.json verify.py CERT.json'),
f'''{p165}.

Erdős asks whether every expression of one as a sum of distinct unit fractions with denominators greater than one must have a gap of at least three. The one-prime completion test decides feasibility for arbitrary prescribed inclusions and omissions. The two-multiple exclusion, combined with the small cases, covers every candidate largest denominator $b\\le145235941862$. At depth at most five the finite chain covers all $b\\le\\lfloor27\\cdot425535101^{{127}}/5\\rfloor>4\\cdot10^{{1096}}$. The certificate gives the full integer and 2,727 prime-power rows. These are bounded exclusions. Chen's [prime-power chain](https://doi.org/10.5281/zenodo.25079898) supplies a construction used in the second portion of the witness list. The verification covers intervals from the beginning and is independent of the proposed asymptotic arguments of [Peng](https://hexagonmath.org/2612.00039v1) and Chen.

The combined exact verification counts are those in #317. The independent oracle checks small partial assignments by rational enumeration and checks the chain. The supply of further prime pairs needed for an unlimited chain remains open.

{proof_files(M,165,s317,'README.md GAPS.md chains.py gaps.py pairs.json oracle.py mutations.py verify.py CERT.json')}''')
add(203,'Covering the exponent plane for $2^k3^\\ell m+1$','Obstruction','At least 2,137 primes beyond one million and image order >20,000; no period cutoff','166,625 checks, 162,325 cross-checks, 29/29 mutations',p166,files(M,166,s203,'README.md proof.md check.py certificate.json'),
f'''{p166}.

For $p\\ge5$ let $d_p=|\\langle2,3\\rangle\\bmod p|$. A divisor condition on $2^k3^\\ell m+1$ selects a translate of a kernel in $\\mathbb Z^2$. Let $P$ contain the primes satisfying at least one of $p\\le10^6$, $d_p\\le20000$, $d_p\\mid1441440$ or $d_p<14000(5/3)^{{w(d_p)}}$, where $w$ counts distinct prime factors at least five. The exact census gives 78,599 primes. For every selection of one coset per prime in $P$, a weighted measure of the uncovered set has mass at least $6488963246239707011893/42515280000000000000000$. Each further coset has mass at most $1/14000$. Consequently any finite one-coset-per-prime cover needs at least **2,137** further primes. This is independent of the common period. A surviving term may still be composite by other primes.

| Period | Primes | Sum of coset densities | Upper bound | With power classes |
|---:|---:|---:|---:|---:|
| 5040 | 31 | 143/140 | 537371/725760 | 1427135149/1658880000 |
| 720720 | 99 | 900149/720720 | 3976259/4633200 | 3195306072619/3344302080000 |
| 1441440 | 114 | 260399/205920 | 365797/421200 | 5977106054573/6193152000000 |

The last column permits a translate of $4\\mathbb Z^2$ and one translate of $q\\mathbb Z^2$ for each of any finite list of odd primes. At 5040 the explicit multiplier in the proof covers 18,217,229 of 25,401,600 pairs. None of 9,279 one-prime replacements improves it. The bound uses two distinct sharp intersection coefficients at $q=5$, $35/36$ and $25/18$, and incorporates 4,603,168 pairs over 82 charged layers.

166,625 checks, 162,325 cross-checks and 29/29 rejected mutations. Two independent computations recover the prime census, characters and distortion contributions. All three isolated Python modes reproduce the certificate. Prior work includes [the problem discussion](https://www.erdosproblems.com/forum/discuss/203), [Veljjanoski's searches](https://github.com/veljjanoski/erdos203), [the quotient calculation](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools), and Balister, Bollobás, Morris, Sahasrabudhe and Tiba's [distortion method](https://arxiv.org/abs/2211.01417). Existence of the desired multiplier is still open.

{proof_files(M,166,s203,'README.md proof.md certificate.json SHA256SUMS check.py kernels.py distortion.py projection.py lower.py census_oracle.py lower_oracle.py moment_oracle.py projection_oracle.py controls.py')}''')

# Earlier formal catalogue, with a concise scope and the precise files for each declaration.
earlier={
10: ('Prime plus powers of two','Obstruction','Grechuk: 1,117,175,146 is not a prime plus at most three powers of two.','This is the known single integer counterexample to the three-power representation, with repetitions allowed. It leaves the larger question open.'),
1000: ('Diophantine approximation density','Partial / Unconditional Bound','For $r_k=\\varphi_A(k)/n_k$, $\\liminf r_k=0$ implies $\\limsup r_k=1$; $r_k$ cannot tend to zero.','Both variants are known theorems of Erdős (1964), one first formalization in this catalogue and one independent proof. Haight solved the main question about the averages.'),
1008: ('Large $C_4$-free subgraphs','Partial / Unconditional Bound','Every $m$-edge graph has a $C_4$-free subgraph with at least $\\sqrt m/2$ edges.','Independent formal proof of the elementary weaker lower bound. Conlon, Fox and Sudakov proved the stronger $m^{2/3}$ result.'),
1010: ('Triangles above the Turán threshold','Sharp Theorem','Exactly $\\lfloor n^2/4\\rfloor+1$ edges force at least $\\lfloor n/2\\rfloor$ triangles.','Independent formal proof of Rademacher’s classical one-extra-edge theorem. The many-extra-edge theorem is due to Lovász–Simonovits and Nikiforov–Khadzhiivanov.'),
1026: ('Weighted monotone subsequence','Sharp Theorem','Every admissible asymptotic constant is at most 1.','Independent formal proof of Cambie’s construction. The admissible constant multiplies the total sum divided by $\\sqrt n$. The weighted Erdős–Szekeres theorem of Tidor, Wang and Yang and Wagner supplies the other inequality.'),
1048: ('Diameter of polynomial lemniscates','Sharp Theorem','For $n\\ge1$, the component of $\\{|z^n|\\le1\\}$ containing zero has diameter 2.','Formalizes the classical example attaining the Erdős–Herzog–Piranian bound.'),
1098: ('Noncommuting graph clique bound','Partial / Unconditional Bound','If $[G:Z(G)]=n<\\infty$, the noncommuting graph is $K_{n+1}$-free.','Independent formal proof of Neumann’s centre-index bound, from his 1976 work.'),
1119: ('Erdős–Wetzel interpolation','Solved (known conditional theorem)','If $\\aleph_1<\\mathfrak c$, a pointwise countable-valued family of entire functions is countable.','Independent formal proof of the stated implication of Erdős’s 1964 theorem. The continuum-hypothesis direction is separate.'),
1121: ('Covering nonseparable balls','Solved (known variant)','A finite nonseparable family of closed balls in $\\mathbb R^d$ lies in a ball of radius $\\sum_i r_i$.','Formal proof of the higher-dimensional Goodman–Goodman theorem (1945). Nonseparability means any hyperplane avoiding all balls puts their centres on one side.'),
1136: ('Sets avoiding power-of-two sums','Sharp Theorem','Density 1/2 is attainable and bounds lower density above; multiples of 3 give density 1/3.','Three formalizations of known facts. Müller’s set is $\\{n:n\\equiv3\\cdot2^i\\pmod{2^{i+2}}\\text{ for some }i\\ge0\\}$. The avoidance condition includes equal summands. Müller (2011) proved sharpness.'),
1148: ('Difference of three squares','Partial / Unconditional Bound','Every natural $n=x^2+y^2-z^2$ with $\\max(x^2,y^2,z^2)\\le n+2\\sqrt n$.','Formal proof of the known relaxed statement (natural-number truncated subtraction). The tighter bound by $n$ is distinct.'),
1180: ('Reciprocals modulo primes','Obstruction','The pinned all-primes constant must exceed $\\epsilon^{-2}$ along $\\epsilon=1/(m+1)$ for arbitrarily large $m$.','Refutes the defective version requiring one bound for all primes. The intended asymptotic question concerns sufficiently large primes depending on epsilon. Prior bounds are due to Shparlinski and others.'),
1193: ('Additive representation functions','Disproved (literal questions, known)','Take $A=\\mathbb N$ and $g(n)=n+1$: the equality set has both densities 1.','Independent Lean proofs of both literal parts (ordered pairs, zero included). The intended nontrivial question is distinct.'),
319: ('Minimal signed zero-sum reciprocal sets','Obstruction','No single constant equals the greatest size of a primitive signed zero-sum subset of $[1,N]$ for all $N$.','The pinned answer slot lacked dependence on $N$. Croot’s result gives the known lower bound $(1-1/e+o(1))N$ via Adenwalla; the actual extremal question remains open.'),
367: ('Products of higher-full parts','Partial / Unconditional Bound','For $r\\ge3,k\\ge2$, the normalized product of $r$-full parts of $k$ consecutive integers has infinite limsup with exponent $1+1/(2r)$.','Formalizes the stated known variant. The $r$-full part multiplies exactly the prime-power factors with valuation at least $r$. The main question is distinct.'),
409: ('Iteration of $\\varphi(n)+1$','Obstruction','No constant equals the least iteration at which a prime is reached for every $n>0$.','The pinned answer slot lacked dependence on $n$. The iteration counts at 2 and 4 are 0 and 1. The genuine growth question remains open.'),
723: ('Orders of projective planes','Partial / Unconditional Bound','There exists a projective plane of every prime-power order.','Formalizes the classical Desarguesian construction of Veblen and Bussey. The converse prime-power conjecture remains open.'),
750: ('Infinite chromatic number and independent sets','Partial / Unconditional Bound','For every $c>1/4$ an infinite-chromatic graph has an independent set of size at least $m/2-cm$ in every $m$-vertex subset.','Independent formal proof of the classical shift-graph variant of Erdős–Hajnal, using truncated subtraction in the formal statement.'),
775: ('Distinct maximal-clique sizes','Partial / Unconditional Bound','At most $n-\\log_2 n+1$ maximal-clique sizes in a graph on $n$ vertices.','Formal proof of the known Moon–Moser graph bound, with Spencer’s matching-order construction. Gao’s hypergraph result addresses the main question.'),
816: ('Equal-degree endpoints at distance three','Sharp Theorem','The graph $K_{n,n+1}$ has $n^2+n$ edges and no equal-degree distinct endpoints joined by a path of length 3.','Formal proof of the known extremal example. Chen and Ma proved the main theorem and eventual uniqueness.'),
834: ('Critical 3-uniform hypergraphs','Solved (part ii, known)','A 9-vertex, 22-edge 3-critical 3-uniform hypergraph with minimum degree ≥7 exists.','Li’s 2025 construction answers the chromatic version. The Lean proof checks the three-colouring, edge and vertex criticality, and degree condition. The transversal interpretation is a separate question.'),
835: ('Johnson graph chromatic number','Partial / Unconditional Bound','$\\chi(J(18,9))\\ge11$, excluding $k=9$ in the equality question.','Formalizes the known constant-weight-code bound of Johnson. The existence question over other $k>2$ is still open.'),
1202: ('Sieve by half of each prime’s residue classes','Obstruction (formal statement); Disproved (prior work)','At $N=100000$ the pinned Green 44 statement has 10,005 survivors, exceeding $N/10$.','The construction uses the 1,000 primes from 20,011 through 30,161 and deletes the upper half of each residue system. It exploits the missing large-$N$ threshold; for $N\\ge5^{10}$ the construction fails. Price’s large-$N$ disproof independently resolves the original problem negatively. The catalogue reclassified this entry in PR 73.')
}
catalog=json.loads((D/'main__catalog.json').read_text())['results']
by_num=defaultdict(list)
for item in catalog:
    m=re.match(r'erdos(\d+)-',item['slug'])
    if m:by_num[int(m.group(1))].append(item)
    elif item['slug']=='green44-green-44':by_num[1202].append(item)
cat_pr=pbranch(M,1)
fix_pr=pbranch(M,73)
def formal_files(n,short=False):
    out=[]
    for item in by_num[n]:
        suffix=item['slug'].split('-')[-1] if len(by_num[n])>1 else ''
        result='results/'+item['slug']+'/'
        out.append(mainfile(item['lean_file'],('Lean '+suffix).strip()))
        out.append(mainfile(result+'README.md',('notes '+suffix).strip()))
        if not short:
            for ext in ('paper.tex','paper.pdf'):
                if any(x['path']==result+ext for x in json.loads((D/'math0_tree.json').read_text())['tree']):
                    out.append(mainfile(result+ext,(ext+' '+suffix).strip()))
    return ', '.join(out)
for n,(summary,status,key,scope) in earlier.items():
    p=cat_pr
    extra=''
    if n in (319,409,1180,1202):
        p+=', '+fix_pr
        if n in (319,409,1180):
            fix={319:7990,409:8015,1180:7217}[n]
            extra=f' The corrected upstream statement is in {pr(F,fix)} (merged).'
        else:extra=f' See {link("upstream issue 6702","https://github.com/"+F+"/issues/6702")} and {pr(F,8125)}.'
    count=len(by_num[n])
    add(n,summary,status,key,f'{count} catalogue statement check'+('s' if count>1 else ''),p,formal_files(n,True),
        f'{p}. {key} {scope}{extra}\n\n**Formal evidence.** {formal_files(n)}.')

# Number 142: catalogue refutations, LP certificates and new finite-group return.
qbase='studies/erdos142_sa_4n7_bounds/'
qpr=pbranch(Q,15);zpr=pbranch(Z,1);bpr=pbranch(B,1)
add(142,'Arithmetic-progression-free sets','Partial / Unconditional Bound / Obstruction',
    'SA-1 $4N/7$; 4-AP-free sets in $(\\mathbb Z/4)^5$ have ≤476 elements; fixed answer-slot refutations',
    '2 catalogue checks; 7 SA-1 audited names, 9 rational bounds; 165 independent fiber checks, 12 mutants',
    cat_pr+', '+fix_pr+', '+qpr+', '+zpr,
    formal_files(142,True)+', '+files(Q,15,qbase,'sa1_dual_certs.json verify_erdos142_sa.py')+', '+file(Z,1,'paper/main.tex','fiber paper'),
    f'''Three contributions concern distinct formulations of this question.

- The two merged catalogue proofs refute the pinned $k$-independent asymptotic and $\\Theta$ answer slots by the $k=1,2$ cases ($r_1(N)=N$, $r_2(N)\\le1$). {pr(M,73)} records the correction in {pr(F,7990)}. The corrected conjectures allow dependence on $k$. {formal_files(142)}.
- {qpr}. Sherali–Adams level one gives $7r_3(N)\\le4N$ with kernel-checked explicit instances at $N=11,12,14$ and a general certificate-soundness theorem, strictly within the axiom set $\\{{\\texttt{{propext}},\\texttt{{Quot.sound}}\\}}$. The exact rational certificate checks also cover $N=11,\\ldots,18,21$ (nine bounds). Exhaustive maxima and witnesses cover $N\\le18$ only. $N=10$ is a weak-duality control. Seven named exports were audited and the PR has nine successful CI checks. {proof_files(Q,15,qbase,'README.md sa1_dual_certs.json verify_erdos142_sa.py test_erdos142_sa_4n7.py lean/Erdos142SA/Challenge.lean lean/Erdos142SA/SheraliAdams142.lean lean/VerifyAxioms.lean')}
- {zpr}. In $G=(\\mathbb Z/4\\mathbb Z)^n$ the correct distinct-four-term criterion is $2d\\ne0$, as $d=2$ yields $(0,2,0,2)$. Elsholtz and Pach ([paper](https://arxiv.org/pdf/1903.08266)) already proved the criterion and exact maximum 128 in dimension four. The general odd-circuit fiber estimate gives density $33/64$ in dimension five (528) and $55/112$ in dimension six. The stronger finite argument gives at most **476** elements in dimension five, or 474 when a fiber exceeds 16. The independent graph search enumerated 76,856 rooted maximal cliques, of which 616 have size 11. The exact computation records 165 independent checks and 12 rejected fiber mutations. The pre-existing oracle replayed 61,440 ordered progressions, the rank-five test and the 13-normal SAT refutation, and all 18 manifest entries passed locally. The new argument is written with a Python check. The finite-group bound leaves the general interval problem open. {files(Z,1,'','paper/main.tex scripts/verify_fiber_bound.py CHECKSUMS.sha256')}.
- The related Rényi atlas already has the correct groups: $(16,3)$ and $(16,13)$ have maxima 12 and 10, with 8 and 768 maximizers, and 3 and 7 cuts respectively. Independent check count 8,208, upstream oracle 14 groups and 68 cuts. See the [existing atlas](https://github.com/0thernes/erdos142-exact-renyi-entanglement/blob/53284809a1ef24f88f77af17c3a5502e19c7783e/paper/main.tex).''')

# Classical covering-system preparation.
cbase='projects/covering-min-modulus/'
cp=pbranch(M,95)+', '+pbranch(C,7)+', '+pr(C,11)+', '+pr(C,12)
add(2,'Minimum modulus of distinct covering systems','Disproved (prior work) / Active / Queued','Hough’s boundedness theorem; independent check of Owens’s 42 and construction of 43 pending','6 toy controls; historical covers await transcription',cp,
    mainfile(cbase+'README.md')+', '+mainfile(cbase+'tools/check_coverage.py')+', '+mainfile(cbase+'tools/check_coverage_independent.py'),
    f'''{cp}. Hough disproved the unbounded-minimum-modulus conjecture in 2015. Balister et al. improved the upper bound to 616,000. Owens’s construction with minimum modulus 42 and Nielsen’s 40 are prior results. Our project prepares independent verification and a search for minimum modulus 43. The historical congruence lists have yet to be transcribed and independently certified. Two separate exact checkers (bitmap and recursive residue classes) passed six toy controls and refuse to infer coverage on exceeding their resource caps. Public record: {mainfile(cbase+'README.md')}, {mainfile(cbase+'notes/methods-40-42.md')}, {mainfile(cbase+'notes/transcription-status.md')}, {mainfile(cbase+'operations/verification-report.md')}, {mainfile(cbase+'tools/check_coverage.py')}, {mainfile(cbase+'tools/check_coverage_independent.py')}, {mainfile(cbase+'tests/test_coverage.py')}, {mainfile(cbase+'tools/compare_transcriptions.py')}, {mainfile(cbase+'tools/replay_both.py')}.''')

# Sidon and Erdős–Straus from sibling repositories.
sid='studies/sidon-gramian-heritage/'
g50='studies/popper-to-lean-and-kissing-d17-23/'
p59=pbranch(M,59);p50=pbranch(G,50)
add(30,'Maximum size of a Sidon set','Partial / Unconditional Bound','Elementary universal difference-count bound, Singer constructions and exact small case','21 axiom-free theorems and 20/20 mutants for mixed study; separate 81-theorem study',p59+', '+p50,
    files(M,59,sid,'ConjecturesAndHeritage.lean conjectures_heritage_certificate.json verify_conjectures_heritage.py'),
    f'''{p59}; {p50}. Erdős–Turán ask whether $h(N)=\\sqrt N+O_\\epsilon(N^\\epsilon)$. The elementary distinct-difference counting bound is $k(k-1)\\le2N$, with $N$ denoting span in the difference count. The study checks the Singer modular difference sets for $q=2,3,4$ in Lean and $q=2,3,4,5,7$ by exact rational computation, plus the size-four witness $\\{{0,1,4,9,11\\}}$ and sharpness at span 11. The mixed study has 21/21 audited empty-axiom theorems and 20/20 rejected negative controls. The subsequent ground0 study proves elementary Sidon inequalities $k(k-1)\\le2\\,\\mathrm{{span}}$, $k^2\\le4\\,\\mathrm{{span}}$ and $2|A+A|\\le3(\\mathrm{{span}}+1)$ in its stated hypotheses, with 81 audited theorems across all topics and 21/21 mutations. Singer's and Erdős–Turán's classical results precede this work, and the current asymptotic upper bounds are stronger than the elementary estimate.

{proof_files(M,59,sid,'README.md REPORT.md ConjecturesAndHeritage.lean VerifyAxioms.lean axiom_audit.log conjectures_heritage_certificate.json conjectures_heritage_spec.json verify_conjectures_heritage.py')}
{proof_files(G,50,g50,'README.md lean/PopperSurvivors.lean lean/VerifyAxioms.lean certificates/popper_escalation_witnesses.json python/verify_all.py tests/test_mutations.py')}''')
g48='theorems/frontier-math-certificates/'
g49='studies/frontier-math-certificates-w2/'
p48=pbranch(G,48);p49=pbranch(G,49)
add(242,'Erdős–Straus unit fractions','Partial / Unconditional Bound','Mod-840 reduction and prime scans through $10^8$, $10^{10}$','5,761,455 and 455,052,511 primes; zero failures, 14/14 and 18/18 study mutations',p48+', '+p49+', '+p50,
    files(G,49,g49,'README.md certificates/erdos_straus_10e10_receipt.json src/erdos_straus_10e10.c'),
    f'''{p48}. For $4/n=1/x+1/y+1/z$, the formal study gives multiplicative closure, 12 parametric identities eliminating 834 of the 840 classes modulo 840, leaving the six classical Mordell classes $1,121,169,289,361,529$. The 25 public Lean theorems certify the reduction and five hard-prime witnesses. The C11 scan covers 5,761,455 primes through $10^8$, including 179,468 in those six classes, with zero failures. Digest `886c66e1936ee1b9`. The larger mixed study reports 130 audited theorems, 5/5 kernel replays and 14/14 rejected mutations.

{proof_files(G,48,g48,'README.md certificates/erdos_straus_scan_receipt.json src/erdos_straus_scan.c python/verify_frontier_certificates.py python/mutation_suite.py check.sh')}
{file(G,48,'packages/frontier-math-certificates-lean/ErdosStrausReductionCert.lean')}, {file(G,48,'packages/frontier-math-certificates-lean/VerifyAxioms.lean')}, {file(G,48,'packages/frontier-math-certificates-lean/axioms_manifest.txt')}.

{p49}. The exact segmented scan covers all 455,052,511 primes at most $10^{{10}}$, including 14,215,707 hard-residue primes, with zero failures and maximum offset 77. Digest `0x3f74560d6738247f`. The five hardest witnesses have arbitrary-precision Python and independent C11 256-bit parity. The mixed study reports 18/18 rejected mutations and identical Python output across three interpreter modes.

{proof_files(G,49,g49,'README.md certificates/erdos_straus_10e10_receipt.json src/erdos_straus_10e10.c python/verify_frontier_w2.py python/mutation_suite_w2.py check.sh')}

{p50}. The merged formal study proves the least-denominator lower bound $4x>n$ for an ordered positive triple and constructive identities for $n\\ge2$ with $n\\not\\equiv1\\pmod4$ under its formal predicate. The integer divisor search at $p=526681$ gives the first feasible offset corresponding to $4x-p=47>40$. {file(G,50,g50+'lean/PopperSurvivors.lean')}, {file(G,50,g50+'certificates/popper_escalation_witnesses.json')}, {file(G,50,g50+'python/verify_all.py')}.

These counts establish the stated bounded scans and algebraic reductions. The problem asks for distinct denominators for $n>2$. The public problem page records an earlier numerical verification through $10^{{18}}$ by Mi and Du, so these smaller scans are reproducible independent checks. The universal question remains open.''')

# Contact-number and rigidity work provides inputs to both still-active targets.
def related_pr(repo,n,base,names):
    return pbranch(repo,n)+' — '+files(repo,n,base,names)
g51='studies/lattice-kissing-10d-harmonic-lp/'
add(1084,'Contact numbers of unit-separated points','Active / Queued','Exact kissing-number inputs; dedicated contact-number result pending','22 dimensions (d=3..24); 25 formal complement-dimension theorems; separate 33-theorem lattice study',p48+', '+p49+', '+p50+', '+pbranch(G,51),
    files(G,49,g49,'certificates/kissing_atlas_d3_24.json src/kissing_exact_check_w2.c'),
    f'''The contact-number question asks for the maximum count of unit-distance pairs among $n$ points separated by at least one in $\\mathbb R^d$. Harborth gives $f_2(n)=\\lfloor3n-\\sqrt{{12n-3}}\\rfloor$ for $n\\ge2$ and Bezdek and Reid's three-dimensional upper bound is $6n-0.926n^{{2/3}}$. We are studying surface-defect bounds and the finite equality cases.

- {p48}. Exact rational Delsarte–Gegenbauer certificates for $d=3,\\ldots,16,24$ (15 dimensions), including classical sharp bounds 240 at $d=8$ and 196,560 at $d=24$. 56 public Lean certificate theorems. The harmonic positivity premise is classical analysis supplied to the formal argument. {files(G,48,g48,'certificates/kissing_atlas_d3_16_24.json src/kissing_exact_check.c python/verify_frontier_certificates.py')}, {file(G,48,'packages/frontier-math-certificates-lean/KissingDelsarteCert.lean')}.
- {p49}. Exact atlas in all 22 dimensions $3\\le d\\le24$, 21 zero residuals and one rational quadratic residual at $d=3$, including the bounds $12218,17877,25900,37974,56851,86537,128095$ in dimensions 17 through 23. Independently checked in C11 and Python. The bounds are classical LP values with exact integer floors. {files(G,49,g49,'README.md certificates/kissing_atlas_d3_24.json src/kissing_exact_check_w2.c python/verify_frontier_w2.py')}.
- {p50}. 25 formal theorems for dimensions 17 through 23, with Schoenberg positivity as an explicit hypothesis, including the floor 128095 for $d=23$. {files(G,50,g50,'README.md lean/KissingD17To23.lean lean/VerifyAxioms.lean certificates/kissing_d17_23_certs.json python/verify_all.py')}.
- {pbranch(G,51)}. On Li and Zong's [10-dimensional lattice kissing theorem](https://arxiv.org/abs/2612.18655), an exact 336-minimal-vector lattice witness, 33 Lean theorems and 16/16 rejected mutations. The formalized upper-bound core assumes the geometric case-split hypotheses of the cited proof. The exact LP study identifies the degree-four antipodal wall at $d\\ge10$ and degree-six wall at $d\\ge18$. {files(G,51,g51,'README.md lean/LatticeKissing10D.lean python/verify_all.py tests/test_mutations.py')}.
- Related source material: the [crystal and root study]({read(I,106)['url']}), [boundary leaf and apex study]({read(I,128)['url']}) and [Leech covering-angle study]({read('Foundation-0/continuum',84)['url']}) supply geometric inputs. Each is recorded in the cross-repository links below.

The degree bound from kissing only gives $f_d(n)\\le\\tau_d n/2$. The dedicated contact-number investigation is ongoing. No dedicated public result or finite contact-number certificate was available at refresh.''')
add(668,'Incongruent maximizers of planar unit distances','Active / Queued','Rigid-realization and distance-equality tools; unrestricted extremizers pending','Related #217 exact results only',p133+', '+pbranch('Foundation-0/rigid-realizations',28),
    files(I,133,s217,'README.md rigidity.py motion.py'),
    f'''This asks whether the number of incongruent $n$-point maximizers of unit distances in the plane tends to infinity and whether it is always greater than one for $n>3$. The second clause has the known $n=4$ counterexample (two equilateral triangles sharing an edge). The problem page distinguishes recent graph-isomorphism enumerations from congruence; they are insufficient to determine the number of geometric realizations. Unlike #1084, the points here need not be separated by one. The cubic Gram-minor rigidity calculation of {p133} and the adaptive stress-matrix guard of {pbranch('Foundation-0/rigid-realizations',28)} are relevant techniques. The unrestricted asymptotic question and a dedicated public proof submission remain open. {files(I,133,s217,'README.md rigidity.py motion.py verify.py ERDOS_217_CERT.json')}.''')
add(1150,'Uniform lower bound on Littlewood polynomial sup norms','Active / Queued / Partial / Unconditional Bound (finite comparisons)',
    'Exact fixed-order Hadamard row fourth moments and aperiodic autocorrelation',
    '80,397 row checks, 85 spectral checks, 18 mutations; 40,040 restrictions',
    bpr+', '+pbranch(M,102),files(B,1,'','examples/README.md examples/hadamard16.py tests/test_all.py'),
    f'''Does some $c>0$ force $\\max_{{|z|=1}}|P(z)|>(1+c)\\sqrt n$ for every large degree-$n$ polynomial with coefficients $\\pm1$? The finite comparison in {bpr} uses $\\|P\\|_4^4=N^2+2\\sum_{{k>0}}c_k^2$ for a word of length $N$ and merit factor $N^2/(2\\sum c_k^2)$. The minima of the five ordered Sloane Had.16 representatives are as follows (row indices zero-based).

| Representative | Best rows | Energy | Merit factor | $\\|P\\|_4^4/256$ |
|---|---|---:|---:|---:|
| .0 | 14, 15 | 248 | 16/31 | 47/16 |
| .1 | 11, 13 | 200 | 16/25 | 41/16 |
| .2 | 10, 11 | 120 | 16/15 | 31/16 |
| .3 | 10, 13, 15 | 120 | 16/15 | 31/16 |
| .4 | 5 | 88 | 16/11 | 27/16 |

The best Had.16.3 row improves merit factor by $31/15$ relative to Sylvester, while Had.16.4 does better under the published ordering. Among the 8,008 six-element supports, precisely 448 give zero nontrivial XOR autocorrelation and none give zero cyclic autocorrelation. The independent check records 80,397 matrix/row checks and 85 spectral checks, plus 18 rejected mutations, including comparison of all 80 row fourth moments and 40,040 restrictions. The upstream local tests include 15 Python tests, five Rust tests, 25,000 + 100,000 C11 fuzz iterations and 71/71 applicable audit checks. [Sloane's catalogue](https://neilsloane.com/hadamard/) and [Wu's exact six-column comparison](https://github.com/KenWuqianghao/kenwu-lab/blob/colt-hadamard-boosting-gap-v1/results/colt-hadamard-boosting-gap/NUMBERS.md) are prior inputs. The fourth moments give lower bounds for the sup norm at fixed length; the asymptotic Littlewood question remains open.

{files(B,1,'','examples/README.md examples/hadamard16.py tests/test_all.py')}. Related {pbranch(M,102)} proves the known real circulant order-16 obstruction unconditionally, and constructs complex quadratic-phase flat spectra. Its order-36 result uses Turyn's external divisibility step. 264 named Lean theorems with empty axiom sets, 168/168 rejected mutations and byte-identical Python/C11 certificates. These are circulant/complex-alphabet results with their stated hypotheses.''')
add(307,'Product of two reciprocal-prime sums','Active / Queued','Squarefree arithmetic-derivative reformulation under investigation','No public certificate yet','—','—',
    'The question asks whether two finite sets of primes $P,Q$ can satisfy $(\\sum_{p\\in P}1/p)(\\sum_{q\\in Q}1/q)=1$. The problem page gives disjointness and $|P\\cup Q|\\ge60$. We are interested in the equivalent squarefree derivative two-cycle and divisibility constraints. No public proof or verifier for a general exclusion has been submitted.')
# Catalogue cross references to the related question only.
for n,summary,key in [(503,'Largest isosceles set','The classical Blokhuis upper bound gives $f_d(3)\\le\\binom{d+2}2+1$.'),(1089,'Distinct distances in the whole set','$g_d(\\binom n2)\\le f_d(n)$, relating two extremal functions.'),(1208,'Rainbow subsets, fixed dimension','The uniform dimension estimate of #1088 and this fixed-dimension regime concern related but different asymptotics.')]:
    add(n,summary,'Partial / Unconditional Bound (related observation)',key,'See #1088',p164,file(M,164,s1088+'README.md'),f'{key} The scope and relationship are recorded in {file(M,164,s1088+"README.md")}. This entry records the connection to #1088.')

# Render once, then register supporting links.
cross=[]
for r,n,base,names,why in [
 (I,119,'studies/','', 'Signless incidence and crystal identities used in the #217 velocity calculation.'),
 (I,126,'studies/','', 'Triangular coordinates and hull predicates used in #217.'),
 (I,128,'studies/','', 'Paired deletion and boundary-leaf inequality, with geometric-certificate hypotheses, relevant to #1084.'),
 (I,106,'studies/','', 'Golay and close-packing root construction relevant to #1088 and #1084.'),
 (I,130,'studies/','', 'Exact prime and affine-cover arithmetic, a structural input for #203.'),
 ('Foundation-0/continuum',81,'studies/','', 'Gale duality and complementary signs used by #217.'),
 ('Foundation-0/continuum',84,'studies/','', 'Leech covering-angle shell moments, a geometric input for #1084.'),
 ('Foundation-0/continuum',83,'studies/','', 'Reciprocal root confinement as a spectral input for #1150.'),
 ('Foundation-0/continuum',85,'studies/','', 'Reciprocal polynomial and inertia methods relevant to spectral certificates.'),
 (M,158,'studies/','', 'Finite abelian character separation, related to the kernel-covering formulation of #203.'),
 (M,159,'studies/','', 'Minimum-support Farkas certificates, related dual arithmetic for #203.'),
 ('Foundation-0/gfq-codes',21,'studies/','', 'Exact Delsarte polynomial LP sharpness, related to #1088.'),
 ('Foundation-0/gfq-codes',24,'projects/','', 'Exact MacWilliams and Farkas LP tools, related to #1088.'),
 ('Foundation-0/gfq-codes',27,'studies/','', 'Qudit MacWilliams LP soundness and involution, related certificate methods.'),
 ('Foundation-0/fractals',69,'studies/','', 'Signed rational carry and valuation identities, related arithmetic tools for #317/#287.'),
 ('Foundation-0/bayt-al-hikma',39,'studies/','', 'Exact quadratic-unit chord coordinates, a cross-domain algebraic method.'),
 ('Foundation-0/bi0',6,'studies/','', 'Exact binomial-LCM arithmetic related to the prime-power arguments.'),
 ('Foundation-0/rigid-realizations',28,'studies/','', 'Exact rigidity and stress-matrix methods for #217/#668.'),
 (M,155,'studies/','', 'Independent trifferent-code puncture certification, related to the code-shortening methods of #1088.'),
 ('Foundation-0/point-charges',26,'studies/','', 'Related rigidity and geometric certificate methods.'),
 ('Foundation-0/point-charges',43,'studies/','', 'Related exact geometric calculations.'),
 ('Foundation-0/point-charges',45,'studies/','', 'Related exact geometric calculations.'),
 (M,102,'studies/','', 'Classical circulant and complex Hadamard proofs supporting the spectral comparison of #1150.'),
]:
    p=read(r,n)
    # Link the primary public mathematical reports, scripts and certificate files.
    selected=[x['path'] for x in p['files'] if x['path'].startswith(('studies/','projects/','results/','packages/')) and (x['path'].endswith(('README.md','REPORT.md','CERT.json','certificate.json','verify.py','check.sh')) or (x['path'].endswith('.py') and 'verify' in x['path'].split('/')[-1])) and not re.search(r'sop|strike|wave |audit-|codex|claude|gpt|aletheia|neon|gemini',x['path'],re.I)]
    if not selected:
        selected=[x['path'] for x in p['files'] if x['path'].endswith('.lean')][:2]
    cross.append(f'- {pbranch(r,n)}. {why} '+', '.join(file(r,n,x) for x in selected[:6])+'.')
# Related joint work and upstream contributions.
joint='studies/joint-1337-portfolio-unlocks/'
joint_lines=[f'- {pbranch(M,146)} — joint work by Cinna Davis and Ahraz Arifuddin. For every $t\\ge1$ and nonempty $H\\subseteq\\{{7t-2,7t,7t+2\\}}$, the packing density avoiding $\\{{1,3,4\\}}\\cup H$ is $2t/(7t+1)$. The winding theorem gives $(m-1)\\lfloor m/2\\rfloor$ exceptions at gap $2m$ and unbounded winning winding at odd gaps. The second permanental compound has variance coefficient at least $7/20$ under the stated hypotheses; the mixed-grid argument gives sharp minimal covers. The certificate records 6,483 gap cases, 66 graph certificates, 6,363 graph states, 199 matrices, 26,752 assignments and 27,136 coefficients. Three isolated modes reproduced both certificates, and four altered certificates were rejected. {files(M,146,joint,"README.md THEOREMS_AND_PEEL.md PORTFOLIO_1337_UNLOCKS_CERT.json verify_1337_portfolio_unlocks.py SHA256SUMS")}.']
for n,description in [(2574,'Three forbidden-distance windings, even/odd gap exceptions'),(2575,'Tight-period obstruction and exact density with extra forbidden distances'),(2576,'Permanental-compound norm inequality and variance coefficient'),(2577,'Saxton–Yu capacity theorem and mixed-grid covers')]:
    p=read(J,n)
    fs=[x['path'] for x in p['files'] if x['path'].startswith('research/') and x['path'].endswith(('.md','.py','.json'))]
    joint_lines.append(f'- {pbranch(J,n)}. {description}. '+', '.join(file(J,n,x) for x in fs)+'.')
joint_lines.append(f'- {pbranch("1337isnot1337/alpoge-lean-deobfuscated",594)} gives a reading guide to local concentration in the Erdős–Szemerédi argument, with source-line cross-references. {files("1337isnot1337/alpoge-lean-deobfuscated",594,""," ".join(x["path"] for x in read("1337isnot1337/alpoge-lean-deobfuscated",594)["files"]))}. The related {pbranch(M,97)} preserves 41 upstream unproved statements, including {file(M,97,"statements_only/ErdosSzemeredi.lean")}. They are reference statements and carry no proof claim.')
# Upstream open claims recorded by collaboration sweep, no attribution to us.
joint_lines.append(f'- External {pr(J,2580)} contains a submitted formal endpoint for #176. The broader portfolio also has claims concerning #66, #611, #819 and #1035. These references are leads for review; their acceptance and full problem-site resolution are independent of our work.')
# Summary of earlier proof checks and exact provenance.
intro=f'''This issue follows our exact-arithmetic, written-proof and Lean work on [Erdős problems](https://www.erdosproblems.com/) across math0 and the Foundation-0 repositories. Each entry gives the extent of the result, the verification reported at its source revision and the public proof and reproduction files, with prior results credited where known. The status describes the mathematical scope of the contribution, and the PR state describes its publication and review status independently.

**Last inventory refresh:** 18 December 2026 (UTC). Proof and certificate links are pinned to full commit SHAs. The check counts are historical reported runs or committed certificate counts at those revisions. This inventory refresh inspects source and GitHub check records without rebuilding the proofs or rerunning the large searches.

## Master progress table

| Erdős # | Problem Summary | Status | Key Result | Exact Checks / Verification | PR & Branch | Primary Proof / Verifier Files |
|---|---|---|---|---|---|---|'''
order=[1088,217,317,287,203,1084,668,142,1150,307,242,2,30]+sorted(n for n in rows if n not in [1088,217,317,287,203,1084,668,142,1150,307,242,2,30])
def tablecell(x):
    # Math vertical bars inside cells need escaping.
    return re.sub(r'(?<!\\)\|',r'\\|',x.replace('\n',' '))
table='\n'.join('| '+' | '.join(map(tablecell,rows[n]))+' |' for n in order)
catalogue=f'''## Earlier formal catalogue provenance

{pr(M,1)}, {pr(M,72)} and {pr(M,73)} are the original results import, restored commit ancestry and scope corrections. The current [catalogue]({f'https://github.com/{M}/blob/{MAIN}/catalog.json'}) and [results index]({f'https://github.com/{M}/blob/{MAIN}/RESULTS.md'}) include {sum(len(v) for v in by_num.values())} Erdős-related declarations (including Green 44), with one statement check per entry. The original collection reported 153 distinct statement checks, four independent kernel-replay shards, the axiom audit and 11 rejected audit tests plus one accepted control. The five refutations across four numbered questions in the original catalogue concern misformalizations at the pinned upstream revision `c77fdd446d23539302aa73bcfae4a9fa962b8382`; Green 44 was subsequently reclassified. The remaining entries record formalizations of known results, stronger or weaker variants and finite cases. The allowed standard axioms on these catalogue proofs are `propext`, `Classical.choice` and `Quot.sound`. See the [original verification run](https://github.com/Foundation-0/math0/actions/runs/40919245702) and the individual proof files below.'''
# Add live state and check snapshots when rendered. Open head branches are verified separately.
def ci_summary(p):
    counts=Counter(c.get('conclusion') or c.get('state') or c.get('status') for c in p['statusCheckRollup'])
    return ', '.join(f'{k.lower().replace("_"," ")} {v}' for k,v in sorted(counts.items())) or 'no check runs in PR rollup'
def rev(repo,n,p):
    sha=p['headRefOid']
    hc=link(sha,f'https://github.com/{repo}/commit/{sha}')
    merge=p.get('mergeCommit')
    bs=branch(repo,n)
    if p['state']=='MERGED' and merge:
        bs+=', merge '+link(merge['oid'][:12],f'https://github.com/{repo}/commit/{merge["oid"]}')
    return f'| {link(repo.split("/")[1]+ " #"+str(n),p["url"])} | {p["state"]} | {bs} | {hc} | {ci_summary(p)} |'
top='\n\n'.join([intro,table,catalogue,'## Detailed per-problem breakdown']+[f'### {problem(n)} · {rows[n][1]}\n\n{details[n]}' for n in order])
upstream='''## Cross-repository and upstream collaboration

These links establish the geometric, algebraic and exact-verification inputs to the numbered questions, along with joint public mathematical work. The scope of the related studies is recorded in their own proof documents.

'''+ '\n'.join(cross)+'\n\n### Joint and upstream contributions\n\n'+'\n'.join(joint_lines)
active=f'''## Active / next open targets

- {problem(203)} — submitted obstruction in {pr(M,166)}. Finite covering existence and the general compositeness question remain open.
- {problem(1084)} — contact-number surface-defect analysis, pending a dedicated public submission.
- {problem(668)} — planar unit-distance maximizer uniqueness/congruence analysis, pending a dedicated public submission.
- {problem(1150)} — extend the fixed-order polynomial diagnostics to a uniform asymptotic statement.
- {problem(307)} — reciprocal-prime product and squarefree-derivative constraints, queued.
- {problem(217)}, {problem(1088)}, {problem(317)} and {problem(287)} — continue beyond the precise scopes of the submitted theorems.
- {problem(142)} — dimension-five four-term progression-free maximum and interval asymptotics remain open. Extend the exact rational LP work and the kernel-checked finite cases.

When a result changes, update its row and subsection together, with the exact new theorem, scope, verification count, PR state and full revision pin. Record which counts are shared by multiple problems. A proof of a statement at a historical revision retains that revision's scope.'''
metadata='## Pull request revision and check index\n\nThe check rollup is the GitHub state observed at refresh. Merged entries link the current integration branch and immutable former head. Open entries link the public head branch.\n\n| Pull request | State | Branch / merge | Exact head commit | GitHub check rollup |\n|---|---|---|---|---|\n'+'\n'.join(rev(r,n,p) for (r,n),p in sorted(used.items()))
body='\n\n'.join([top,upstream,active,metadata])+'\n'
OUT.write_text(body)
(D/'tracker_counts.json').write_text(json.dumps({'problems':len(rows),'prs':len(used),'repos':sorted({r for r,n in used}),'problem_numbers':order,'pr_list':list(map(list,used))},indent=2))
print('PROBLEMS',len(rows),'PRS',len(used),'CHARS',len(body),'BYTES',len(body.encode()))
