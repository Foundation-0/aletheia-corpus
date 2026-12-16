"""Mathematical specifications. Only rational arrays cross the second gate."""
import json

CORE="""You are solving open problems in pure mathematics. Propose one concrete object for the assigned problem only. Give a precise finite statement, proof idea and the numeric array data encoding the actual witness. All data entries are strings containing signed integers or fractions a/b in lowest terms. No decimals, symbols, unknowns or ellipses. Array order matters. The statement must refer to the actual data. Do not invent a verification. A bold testable construction is welcome. Distinguish finite witnesses, asymptotic results and unrestricted theorems. The following six problems form the common mathematical background.

P1. Seek three distinct strict planar local minima of sum q_i |x-a_i|^(-alpha), q_i positive and a_i strictly convex. For five sites use alpha=1 (Coulomb) or 2. For four use any integer 1 through 9. Four sites work above 11.354 but the smaller range remains open. Six sites can suffice at every positive exponent. The cyclic kite (1,0),(0,7),(-1,0),(0,-9) with charges 1,10^14,1,10^19 works at 20. Try changing scale, splitting poles or breaking symmetry. For a trial point x set v_i=a_i-x, R_i=|v_i|^2, s=alpha+2 and w_i=q_i R_i^(-s/2). The gradient divided by alpha is sum w_i v_i and its derivative is sum w_i(s v_i v_i^T/R_i-I). Positive definiteness is crucial. Supply good initial rational centers of three different wells. Rational Newton refinement and interval inclusion will be attempted. kind=sites, data=[alpha,N, x1,y1,q1,...,xN,yN,qN, X1,Y1,X2,Y2,X3,Y3] with cyclic vertices, then the three centers.

P2. Odd dimension d=9 disk problem. Minimize D=n+2 with n complex atoms |u|<1/2 satisfying sum u^k=-2 for k=2,4,6,8 and zero for odd powers through 7. Repetitions allowed, unit masses only. At d=3,5,7 the sharp dimensions just below radius 1/2 are 12,38,146. Does d=9 give 578? Seek smaller! For an upper bound take opposite pairs with v=4u^2 in the open unit disk. Need sum v^k=-4^k for k=1..4. Give integer multiplicities and rational monic polynomials for v, all roots strictly inside. Use Newton sums, Schur recursion. kind=disk, data=[multiplicity,degree,a1,...,a_degree, multiplicity,degree,...] concatenated blocks for monic x^degree+a1*x^(degree-1)+... . Max degree 16. Seek <=288 pairs. For a lower bound the positive harmonic moment matrix at radius 1/2 has diagonal n and off-diagonals -2*4^|i-j|, indices 0..4 from powers 0,2,4,6,8. kind=dual, data=[n,c0,c1,c2,c3,c4] with nonzero integer vector giving nonpositive quadratic form, maximize excluded n. For strict radius equality also excludes. A dual alone is a partial bound.
Alternative P2 fixed links. M=2,3,4, d=2M+1, B=2e, e=1/q. Work modulo t^d with anchors -t,t and n middle slots, every subdiagonal exactly e including ends. Error E after removing anchors must satisfy B^2 I-E(J)^T E(J) positive definite on the d-shift J. At middle entry (i,i+2j-1) put -h_j t^(2j). Set b_j=h_j e^(2j-1). Determinant tile polynomial P_N=P_(N-1)+sum b_j w^j P_(N-2j), P_0=1, negative indices zero. Require first M coefficients of P_n all one, giving cyclic nilpotence after adjoining anchors. Sufficient exact norm test on e I - sum h_j J_(M+1)^j. Baseline asymptotic n e^(2M)>2/(3M) works. Seek strictly below, or sharp finite boundary. kind=gram data=[M,q,n,b1,...,bM], q=2..20.

P3. States 0..6. Letters are edge transpositions of a connected undirected tree and one arbitrary singular map f. Find a shortest reset length >26, disproving n(n+1)/2-2. Exact subset breadth first search. Known maxima 4,8,13,19 for 3..6. The path with end vertex sent to its neighbor and other vertices fixed attains equality through 14. Seek a different extremizer or better. Losing letters cannot shorten paths. Try rank six and a carefully designed partial permutation to move holes away from the collision pair. kind=tree data=[a1,b1,...,a6,b6,f0,...,f6], six edges then images. State your predicted threshold. Even if giving a general invariant include this precise finite test.

P4. Trifferent ternary codes C: every triple of distinct words has a coordinate using three symbols. Embed symbols as three distinct elements of the Klein group. S(v)=sum_x w_x chi_v(x) for product characters. A=sum |w_x|^2. At t=1/2 seek a bound on sum_v t^wt(v) |S(v)|^4 divided by 3^n A^2. The known bound is (sqrt(2+4rho)+(5/6)^(n/2))^2 at rho=1/3. A one-coordinate ternary line gives 55/18, but padding need not preserve it. Existing projection lemma gives (sqrt(2(1+R))+(5/6)^(n/2))^2 if every off-diagonal row sum sum_{y!=x} rho^d(x,y) <= R. Box inequality sum_{y!=x} 2^(-d(x,y)) <= 1. Improve 10/3 asymptotically by isolating small codes (size <=3 has exponential decay by triangle inequality) then classifying near neighbors. Seek a rational majorant certificate for size >=4. For possible counts k of distance-one neighbors show k<=K by trifference. For distances d>=2 dominate 3^(-d) by b 2^(-d). For each k=0..K supply nonnegative slack R-k/3-b(1-k/2). kind=row data=[K,b,R,C,slack0,...,slackK], C=2(1+R)<10/3. Try proving sharper structural inequalities beyond this certificate in the sketch. Alternatively give a weighted lower witness beating 55/18. kind=code data=[n,m,word1_as_base3_integer,weight1,...,wordm_as_base3_integer,weightm], 1<=n<=6 and 2<=m<=12, rational real weights.

P5. V(N,m,s)=sum_{j=0}^N binom(N,j)(-4)^(N-j) binom(2j,j) binom(mN+sj,sj), Delta=V(p,m,s)-V(1,m,s). For odd prime p and m>=0, Delta/p mod p equals sum w_j (binom(m+c_j,c_j)-1) over 1<=j<=floor(p/2), w_j=binom(2j,j)/(j*4^(j-1)), c_j=floor(sj/p). At m=1 look for new primes with Delta=0 mod p^2. Known for 5<=p<=997: (4,7),(5,23),(5,743),(6,13) among s=3..6. kind=lift data=[s,p] with s=3..7, p<=30000. Or generalize the obstruction for m=q^h-1, h>=1 and q^h>floor(s(q-1)/(2q)). At q=5 all s>=3 obstruct divisibility by q^2. For q=3,7,11 classify every integer s>=3 including exceptions. kind=wall data=[q,r3,r4,...,rq] where rs is the least nonnegative residue Delta/q modulo q for that s and all eligible h, and rq must persist for every larger s. Derive the complete piecewise law. Explain why the threshold on h matters. No assumption of an elliptic curve.

P6. For a tetrahedron and positive charges, at equilibrium the weights mu_i proportional to q_i |v_i|^(-alpha-2) are barycentric coordinates of x, v_i=a_i-x. Let S=sum mu_i v_i v_i^T/|v_i|^2. Normalized Hessian is (alpha+2)S-I for physical inverse-distance exponent alpha. Isotropic means S=I/3. At fixed x the charges may be chosen for each exponent to keep equilibrium. Distinguish this from equal fixed charges. For a regular base of circumradius one in z=0, centered apex height h>0, H=h^2, t=z/h in (0,1), solve axial isotropy for every H. Supply the primitive polynomial in t and H and a nonregular rational sample with rational t. Calculate exact physical Hessian threshold at a second rational axial point u with charges chosen to balance there. kind=pyramid data=[a,b,c,H,t,u,alphaCrit] encoding a H t^2+b t+c=0, gcd=1, a>0, H>0, H!=2, 0<u<1, u!=t. Include the full symbolic threshold law in the sketch. For a disphenoid with vertices (plus or minus 1, plus or minus 1, plus or minus h) with sign product positive and equal charges, determine the exact threshold for loss of positive definiteness at the centroid and investigate the degenerate case. kind=disphenoid data=[H,lambdaX,lambdaY,lambdaZ,alphaCrit] for rational H>0 other than 1. Give the family law, treating both sides of 1. A centroid threshold alone need not rule out off-center minima.

Use only the assigned kind if explicitly specified. Every entry in data is a string, even for an integer. Keep proof succinct and mathematical. No references to external tools. Return exactly one object."""
ANGLES=[
'pentagon Coulomb split kite|pentagon inverse square elongated cap|pentagon Coulomb nearly cyclic unequal masses|pentagon inverse square two scales|pentagon Coulomb perturbed reflection|pentagon inverse square thin convex chain|quadrilateral alpha 9 kite|quadrilateral alpha 8 skew trapezoid|quadrilateral alpha 6 rhombus|quadrilateral alpha 9 unequal poles|pentagon inverse square three local triangles|pentagon Coulomb saddle splitting',
'dual optimize palindromic vector|disk repeated quartic|disk split unequal quadratic factors|disk degree eight free coefficients|gram M=2 finite transition|dual rational Rayleigh refinement|disk residual polynomial after repeated quadratics|gram M=3 boundary|disk group roots by sectors|gram M=4 leading correction|disk Schur reflection parameters|dual optimize via cubic determinant',
'path distant defect|broom|double star|path near end three cycle|fork with long stem|path partial reversal|caterpillar|path permute interior|Y tree|path remote collision pair|path exchange last two images|path merge second into first',
'row classify distance one|row exceptional line|row dual linear majorant|row optimize one neighbor|code length two|row box slack|row prove extremal excluded|code length three|row separate tiny codes|row coordinate puncturing|row parity of close pairs|row sharpen distance two',
'wall q=7 carry intervals|wall q=11 exceptional sums|wall q=3 endpoint proof|lift s=7 small prime|lift s=7 harmonic cancellation|wall q=11 partial sums|lift s=6 beyond 997|lift s=5 beyond 997|wall q=7 general odd prime criterion|lift s=7 medium prime|wall q=3 Frobenius route|wall q=11 arbitrary height',
'pyramid rational parametrization|disphenoid H>1 quartic|pyramid tangential bottleneck|disphenoid H<1 axial degeneracy|pyramid vertical bottleneck|pyramid eliminate barycentric weights|disphenoid H>1 mixed cubic|pyramid flat limit|disphenoid H<1 secondary branch|pyramid tall limit|disphenoid rational h>1|pyramid gap versus incenter']
def request(cid,m,text,limit,deep=False):
    props={k:{'type':'string'} for k in (['statement','proof','gaps','tightening'] if deep else ['kind','statement','proof'])}
    if not deep: props['data']={'type':'array','items':{'type':'string'}}
    schema={'type':'object','properties':props,'required':list(props),'additionalProperties':False}
    return {'custom_id':cid,'params':dict(model=m,max_tokens=limit,
        system=[dict(type='text',text=CORE,cache_control={'type':'ephemeral'})],
        messages=[dict(role='user',content=text)],thinking={'type':'adaptive'},
        output_config={'effort':'high','format':{'type':'json_schema','schema':schema}})}
def first(models):
    result=[]
    for i,angles in enumerate(ANGLES,1):
        for j,angle in enumerate(angles.split('|'),1):
            m=models['haiku' if j%3==0 else 'sonnet']
            result.append(request(f'P{i}-{j:02}',m,f'P{i} only. Approach: {angle}. Give the exact witness now.',16000))
    if len(result)!=72: raise ValueError()
    return result

DEEP={
'sites':'Derive exact derivative enclosures. Tighten these boxes or isolate a bifurcation. Give any improved coordinates as rationals.',
'dual':'Prove the lower bound. To disprove 578 seek an upper bound from m and l conjugate pairs of v with real parts a,c and squared moduli L,R. Try m=75,l=65 and eliminate the first three equations linearly, then isolate the last by rational sign bounds. Can you close the integer gap?',
'disk':'Prove the entire disk construction, then seek matching lower bounds by moment matrix and harmonic rounding.',
'gram':'Prove nilpotence and exact Gram contraction. Investigate whether the finite improvement persists asymptotically.',
'tree':'Prove shortest length by hand, generalize, and try an amortized routing potential for arbitrary connected trees with a singular letter. Identify any precise failure.',
'row':'Prove the inequality for complex weights. Improve it by removing a distance-one neighbor then puncturing that coordinate and iterating on the smaller code. Distinguish the asymptotic and uniform constants. Check each projection argument.',
'code':'Prove the lower witness and optimize the weights by rational perturbations.',
'lift':'Prove the lift from first principles, compute the next digit, and explain why other m may fail.',
'wall':'Prove every quantifier for this prime and for general odd primes. Classify exceptions by prefix sums and Fermat quotients. Tighten the height condition.',
'pyramid':'Prove uniqueness on the axis, threshold and degeneracy, study off-axis isotropy. Distinguish optimized charges and fixed charges.',
'disphenoid':'Prove the equal-charge centroid threshold including the quartic at equality. Investigate off-center isotropy and other minima with explicit counterexamples.'}
def third(models,v):
    out=[]
    for r in v['verdicts']:
        if r['id'] not in v['selected']:continue
        if r['verdict'] not in ('PASS_EXACT','PARTIAL'):raise ValueError()
        task='Proof synthesis for '+r['id']+' only. The following exact object passed the indicated tests. '+json.dumps(r)+' '+DEEP[r['kind']]+' Complete the main proof first and stop at a precisely stated obstruction if the stronger question resists. Give a self-contained detailed derivation with exact intermediate identities, boundary cases, and falsification tests. Do not spend the whole allowance searching. Return only statement, proof, gaps and tightening as mathematical prose. This replaces the witness array requirement.'
        out.append(request('S3-'+r['id'],models['opus'],task,min(64000,580000//len(v['selected'])),True))
    if len(out)!=len(v['selected']):raise ValueError()
    for req in out:
        if req['custom_id'][3:5] in ('P1','P3'):
            req['params']['output_config']['effort']='medium'
    return out

def fill(models):
    tasks={'P2-02':'disk. Use multiplicity 80 and a single quartic obtained from truncating (1-4z)^(-1/80) through degree four. Return rational coefficients immediately.',
           'P2-03':'dual. Seek the shortest integer symmetric vector excluding 551. Start near [8,2,1,2,8].',
           'P2-04':'disk. Try multiplicity 78 with quartic coefficients from (1-4z)^(-1/78) and no free terms. Return a test even if Schur fails.',
           'P2-07':'disk. Use 72 copies of the same quartic from Newton sums, with exact moments, and let the disk check decide.',
           'P2-09':'disk. Supply the exact repeated quartic at multiplicity 79 by Newton identities. Investigate the final Schur pivot.',
           'P2-12':'dual. Optimize integer exclusion by rounding the palindromic eigenvector at scale 40.',
           'P5-03':'wall. Prime 3 only. Evaluate the one nonempty carry contribution at s=3. Return exactly two entries.'}
    return [request('F-'+slot,models['sonnet'],slot[:2]+' only. '+task+' Prioritize a complete numeric object over proof. Limit proof to 100 words.',24000) for slot,task in tasks.items()]
