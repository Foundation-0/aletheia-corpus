"""Finite rational proposals for Pilot 3."""
import json
from pathlib import Path
def task(q,j):
    if q==1:
        if j>=10:
            return "Convex kite sites (-1,0),(0,-b),(1,0),(0,c) with charges 1,B,1,C at distance exponent 8. Seek three strict minima (0,y),(+-x,z) of sum charge/distance^8. Give [b,c,B,C,y,x,z] positive parameters, signed centres, motivated by far pole degeneration. Try c near "+str([4,7,15][j-10])
        a=1+j%2
        return f"Seek four strict minima for potential sum 1/distance^{a} with unit charges at strictly convex heptagon (a,0),(b,+-c),(d,+-e),(f,+-g). Try two reflected pairs of minima. Return [a,b,c,d,e,f,g,x1,y1,x2,y2] with rough positive y centres. Adapt unit pentagon (3,0),(2,+-4),(-2,+-2) by splitting a pair, or extend long symmetric zigzag. Try aspect ratio near {j+2}/5."
    if q==2:
        return f"Want 277 complex nodes |v|<1 with sum v^k=-4^k, k=1..4. Take m={71+j%6} conjugate pairs with real part a, l={65-j%6} conjugate pairs with real part b and all pairs radius r<1, then five remaining roots by Newton sums and free real constant term c of their monic quintic. Propose [a,b,r,c] for Schur stability. Reference 278-node solution m=74,l=63,a=.623,b=-.7544,r=.9999 with residual quartic. Explore c of sign {1 if j<6 else -1}."
    if q==3:
        return f"On path 0..7 with letters all neighbouring swaps and one rank-seven map f seek shortest full reset length >=34 (subset BFS). Propose the eight images [f0,...,f7] having collision pair {[(0,1),(0,2),(1,2),(0,3)][j%4]} and {'a nontrivial permutation of tail states' if j<4 else 'small displacement from identity' if j<8 else 'a short cycle near 0'}. Long reset conjecture n(n+1)/2-2."
    if q==4:
        return f"For trifferent ternary code length {5+j%3}, any three words have a rainbow coordinate. Propose a dense code of size at least {[10,13,16][j%3]} as a flat array of distinct base-3 word indices (zero-based). This gives feasible triple statistics. Try "+['affine geometry','recursive extension','ternary cyclic orbits','greedy blocks'][j//3]+". Even a smaller valid code is useful."
    if q==5:
        p=[7,17,29,31,37,41,43,47,53,59,61,67][j]
        return f"For p={p} seek s in 3..p with prefix sum binom(2j,j)/(j*4^(j-1)) over 1<=j<=floor((p-1)/s) congruent to 8*(2^(p-1)-1)/p mod p. Maximize p-adic order of A=4+sum (-4)^(p-j)*binom(p,j)*binom(2j,j)*(-1)^(s*j)*binom(p-1,s*j) over 0<=j<=floor((p-1)/s). Return [s,ord_p(A)] or [0,0] if no such s."
    n=5+j
    return f"For a {['ring','star','complete'][j%3]} graph on n={n}, all edge stiffnesses one except one replaced by -t. Find t>=0 at which the grounded Laplacian is singular. Also find Riesz critical distance exponent at centroid for equal-radius symmetric sites in D={n} dimensions with centered diagonal covariance proportional to diag(1,1,H,...,H), H={j+1}/3. Return [t,alpha]."

def request(cid,m,text,cap,deep=False):
    props=({'claim':{'type':'string'},'derivation':{'type':'string'},'limits':{'type':'string'}} if deep else {'data':{'type':'array','items':{'type':'string'}}})
    schema=dict(type='object',properties=props,required=list(props),additionalProperties=False)
    return dict(custom_id=cid,params=dict(model=m,max_tokens=cap,system="Pure mathematics and exact classical mechanics only. No tools or references. "+("" if deep else "Return one numeric conjecture. Use ONLY integers or p/q as strings, no labels, units or prose. Give your best attempt even if uncertain. Finish promptly."),messages=[dict(role='user',content=text)],thinking=dict(type='adaptive'),output_config=dict(effort='medium',format=dict(type='json_schema',schema=schema))))
def first(models):
    return [request(f'P3Q{q}_{j:02}',models['haiku' if j%2==0 else 'sonnet'],task(q,j),4608) for q in range(1,7) for j in range(12)]
def read(stage):
    for line in Path(stage+'_results.jsonl').read_text().splitlines():
        r=json.loads(line)
        m=r['result'].get('message',{})
        try:
            d=json.loads(''.join(x['text'] for x in m['content'] if x['type']=='text'))
            if m['stop_reason']!='end_turn' or set(d)!= {'data'} or type(d['data'])!=list or not all(type(x)==str for x in d['data']):d=None
        except (KeyError,TypeError,ValueError):
            d=None
        yield r['custom_id'],d
def fill(models):
    bad={cid for cid,d in read('stage1') if not d or ('Q3' in cid and len(d['data'])!=8)}
    out=[request('F'+r['custom_id'],models['sonnet'],r['params']['messages'][0]['content']+" Give a short guess immediately, no search.",8192) for r in first(models) if r['custom_id'] in bad]
    for x in out:x['params']['output_config']['effort']='low'
    return out
def third(models,v):
    tasks=[
     ('P3Q1_10','For this convex kite at exponent 8, prove a specific obstruction to the proposed 3 minima by checking the axial seed and horizontal curvature on the axis. Potential sum q/|p-site|^alpha. Can this approach exclude other kites below 10?'),
     ('P3Q2_01','This exact Schur failure is a counterexample to the proposed construction. For m=72,l=64 show the failed step explicitly. Seek a rigorous exclusion of 553 complex atoms s with |s|<=1, sums -2*2^k for even k and zero for odd k through 8. Try harmonic rounding around the 8 near zeros (Re s^2=5/8 or -3/4 on circle) of H=(Re(s^2)-5/8)^2(Re(s^2)+3/4)^2 harmonically extended.'),
     ('P3Q2_03','Given this rejected boundary-constant example, change to the continuous relaxation. Prove the exact next asymptotic coefficient for t^M W, W=twice Perron eigenvalue of C with zero diagonal and t^(-|i-j|) off diagonal for i,j=0..M, fixed 0<t<1. Known leading terms 2/(1-t^2)+2(M+O(1))t^M. Use eigenvector u^i+u^(M-i), t-u=u^(M+1)(1-tu).'),
     ('P3Q3_01','The partial hit attained the path extremum with a different kernel. Prove the upper n(n+1)/2-2 for any connected graph edge swaps plus one arbitrary rank n-1 map. Attempt amortization by routing onto its collision pair; give a sharp subclass if unable. Per-round h+1 swaps at h holes fails on path with f=(2,2,1,3), subset {2,3}.'),
     ('P3Q4_03','Using this valid smaller code for orientation, propose an exact triple or 3-coordinate block count obstruction to length 5 size 13, length 6 size 18. Any two symbol classes together puncture to a trifferent code when size>=3. Length 2,3,4 maxima 4,6,9.'),
     ('P3Q4_04','Seek strict improvement to the asymptotic fourth moment bound 5/2 for trifferent codes via projection. After averaging independently omitted coordinates with probability 1/3 an upper bound is sum over x!=y p_x p_y times expected coefficient, plus o(1) uniformly, p probability vector. Coefficient is 2ab/(a+b-1) for distinct projected fibres sizes a,b containing x,y respectively, or a on identical fibres. E(a-1)=sum_{z!=x}3^(-distance(x,z))<=1/2+o(1) as size grows, and sum 2^(-distance)<=1. Use integer slack and nearest distances.'),
     ('P3Q5_02','Correct this near miss. For s<p, Delta(X)=sum_{j=0}^p (-4)^(p-j) binom(p,j) binom(2j,j) binom(p(X-1)+sj,sj)+4-2binom(X-1+s,s). Prove the valuation for X=p^h at (p,s)=(29,8), using Delta(0), derivative and integrality.'),
     ('P3Q5_01','Explain the order-four constant term at (17,10) via Fermat quotient and elementary harmonic sums, derive general condition for A divisible by p^4 when p/2<s<p.'),
     ('P3Q6_11','Prove threshold in arbitrary D for stated covariance, and analyze equality for stretched complete real nonconstant Fourier basis on D+1 points with first pair unscaled and all other axes scaled by sqrt(H). Equal unit charges, distance exponent alpha.'),
     ('P3Q6_02','Derive grounded determinant and inertia for a single negative edge -t on otherwise unit ring, star and complete graphs; give exact rational robust threshold interval under relative uncertainty in all other edges. State an obstruction to direct identification with Riesz Hessian at isotropy.')]
    out=[]
    for cid,p in tasks:
        v0=next(x for x in v['verdicts'] if x['id']==cid)
        if v0['verdict']=='FAIL' and not v0['detail'].get('schur_gaps'):raise ValueError(cid)
        q,j=map(int,cid.split('Q')[1].split('_'))
        msg="Exact diagnostic for context only. Original experiment: "+task(q,j)+" Observed: "+json.dumps(v0)+" Now address only this proof task: "+p+" Give a self-contained derivation under 350 words. Explicitly delimit unproved parts. No speculative claims or extra examples."
        out.append(request('S3'+cid,models['opus'],msg,12500,True))
    return out
