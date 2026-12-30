I obtained **two candidate N1 results** — a computer-assisted nonexistence proof for \(BH(19,15)\) and a strictly improved upper bound for maximal determinants of order 65.

The \(BH(19,15)\) calculation was independently reproduced by a second implementation. All 500 mutation tests passed. Lean 4.37.1 checked the terminal obstructions, the positive Butson construction, and the determinant rounding inequality with zero axiom dependencies.

**[Open CLOUD_C12_REPORT.md](https://chatgpt.com/space/page_9665ced68b688191a28d70727468dcb2)** — I saved the complete Markdown source in a private Page because the filesystem is read-only.

Global research priority remains unconfirmed. The exhaustive projection enumeration and the general determinant argument still require mathematical review beyond the Lean-checked components.

---

# CLOUD_C12_REPORT.md

## 1. Live table audit and headline record summary

**The certificate below excludes \(BH(19,15)\).** It also gives a strict improvement over Barba at order 65. With \(g_n=\max|\det X|/2^{n-1}\) for sign matrices, I get

\[
3147611894018680787036215118743855955968
\le g_{65}\le
3827929643007201715298525311575818292460.
\]

I checked the sources on 29 December 2026. “N1 candidate” means an unrestricted result that improves the cited baseline. I cannot certify global priority. N2 denotes a restricted result or reproduction. The mathematical proof uses exact enumeration. Lean checks the final obstructions, rounding and a positive control. The reduction to those obstructions is not formalized in Lean.

| family | order/params | live_prior_status | source | new_certified_result | N1/N2 |
|---|---|---|---|---|---|
| Butson | 19,15 | U | [Aalto](https://wiki.aalto.fi/spaces/Butson/pages/120482304/Matrices+up+to+monomial+equivalence), [Dec 28 atlas](https://doi.org/10.5281/zenodo.25692357) | Nonexistence | N1 candidate |
| Maxdet | 65 | \(148\cdot16^{31}\) achieved, Barba ceiling \(16^{32}\sqrt{129}\) | [Orrick](https://wayback.archive-it.org/219/20190316001131/http://www.indiana.edu/~maxdet/d65.html), [survey](https://arxiv.org/abs/2104.06756) | Upper bound above, lower matched | N1 candidate upper, N2 lower |
| Legendre | 115 | Open in [2026 study](https://arxiv.org/abs/2611.31067) | [Earlier list](https://arxiv.org/abs/2111.02105) | Common multipliers confined to 1,24 | N2 |
| Skew Hadamard | 404,428,596,612,668 | Open | [Table 4](https://arxiv.org/abs/2612.12658) | No unrestricted resolution | — |
| Symmetric conference | 146 | Open | [Table 3](https://arxiv.org/abs/2612.12658), [Brouwer](https://aeb.win.tue.nl/graphs/srg/srgtab101-150.html) | No hit in two-circulant searches with a common multiplier | N2 |
| Hadamard | 668,716,892 | Solved | [Egan et al.](https://arxiv.org/abs/2610.27175v3) | No claim | — |
| Weighing | \(4\mid n,\ 4\le n\le108,\ 1\le w\le n\) | All reported constructed | [Macías-Quintero](https://arxiv.org/abs/2610.33976) | No claim | — |

[Sloane](https://neilsloane.com/hadamard/) guarantees coverage through 256. The December survey lists 3452 as the smallest open ordinary order. The skew census already covers 276,292,356,436,452,476,508,532,628. [LP(147)](https://arxiv.org/abs/2101.03116) was solved. I did not establish current status for every other suggested length. Aalto also marks \(BH(15,12)\) and \(BH(17,12)\) undecided. The atlas [CSV](https://raw.githubusercontent.com/GeXi-hub/hadamard-existence-atlas/591fccf69c1a4fa8cf189f717a40321c22a257da/catalog.csv) derives these entries from Aalto.

The original IU site redirects. The [archived table](https://wayback.archive-it.org/219/20190315055616/http://www.indiana.edu/~maxdet/fullPage.shtml) records bound attainment at 26,30,38,41,42,46,50,54,61,62,66. See the survey for 22 and [Brent et al.](https://arxiv.org/abs/1112.4160) for 37. Recent manuscripts report exact \(g_{29}=320\cdot7^{12}\) and \(g_{34}=2^{53}\) ([29](https://doi.org/10.5281/zenodo.25661548), [34](https://doi.org/10.5281/zenodo.24686190)). The archive gives \(441\cdot8^{14},1890\cdot10^{19},3037500\cdot11^{18},133\cdot14^{27},4312\cdot14^{27}\) at 33,43,47,57,59 respectively. At 58 it displays only a rounded \(6.577371626\cdot10^{33}\), and [Sanchez](https://doi.org/10.5281/zenodo.24660471) reports a stricter upper bound.

[Koza](https://doi.org/10.5281/zenodo.25627304) reports **unscaled** lower bounds \(2^{50}3^7 61^3 131^3 211^3,\ 2^{53}13^{24}17\cdot41,\ 2^{78}3^{33}5^{12}\) at 45,53,55. [Bešević](https://doi.org/10.5281/zenodo.25578849) reports \(g_{51}\ge2916\cdot12^{23}\), above [Butbaia et al.](https://arxiv.org/abs/2608.22518v3). These are source reports. I checked recent Zenodo claims through DataCite metadata where Zenodo blocked direct access. I did not independently reproduce all prior records or establish a complete global leaderboard.

## 2. Explicit constructions and algebraic certificates

### Excluding \(BH(19,15)\)

Use the projection and lifting idea of [Bruzda, Czifra, Nagy and Szöllősi, Lemma 2.7](https://arxiv.org/abs/2611.24322). Write an entry as \(\omega^{a_{ij}}\zeta^{b_{ij}}\) for primitive cube and fifth roots. Set \(A=(\omega^{a_{ij}})\). Scale rows and columns of \(A\) to product one. This works since \(19\equiv1\bmod3\) and the column corrections after row normalization have product one.

For any two rows or columns let \(N_{rt}\) count exponent differences \((r,t)\). Orthogonality gives equal fifth-root sums for all three colors \(r\), since \([\mathbb Q(\zeta,\omega):\mathbb Q(\zeta)]=2\). By \(\Phi_5=1+x+x^2+x^3+x^4\), count vectors differ by constant vectors. Subtracting the smallest gives \(N_{rt}=v_t+u_r\) with nonnegative integers. Thus \(3\sum v+5\sum u=19\), forcing sums 3 and 2. The color totals are \(3+5u_r\). Their weighted sum is zero modulo 3 by normalization, leaving exactly \((13,3,3)\) or \((3,8,8)\).

Distance 6 defines classes among distinct rows since \(6+6<16\). Similarly for columns. For row sizes \(R\) and column sizes \(C\),

\[
G=AA^*=9I+15\bigoplus_{r\in R}J_r-5J,\quad G'=A^*A=G(C).
\]

Five representatives give \(24I_5-5J_5\), impossible by positivity. For four classes the determinant divided by \(9^{15}\) is

\[
q-\sum_{r\in R}5rq/(9+15r),\qquad q=\prod_{r\in R}(9+15r).
\]

This follows by a rank-one update. Only \((16,1,1,1)\) and \((15,2,1,1)\) give nonnegative values, 184896 and 33696. Their valuations at 107 and 2 are respectively 1 and 5. Both primes are 2 modulo 3, so their valuations in the Eisenstein norm \(|\det A|^2\) must be even. Indeed \(x^2-xy+y^2=0\) modulo either prime forces \(x=y=0\).

For at most three classes, equality of the traces of the squared Grams gives \(\sum R_i^2=\sum C_j^2\). For one row in a class of size \(r\), let \(U_b\) be its sum on column class \(b\), \(s=\sum U_b\). From \(GA=AG'\), \(3U_b-s\) equals the analogous column expression at every intersection, hence is constant on that block. From the diagonal of \(A(G'-9I)A^*=G(G-9I)\),

\[
3\sum|U_b|^2-|s|^2=113+15r.
\]

A histogram \((a,b,c)\) has coordinates \((a-c,b-c)\) in the basis \(1,\omega\). The second coordinate of the whole row sum is divisible by 3. The verifier intersects allowable row and column expressions, checking symbol totals whenever each histogram is forced. It orders partitions up to transposition. Four possibilities remain, forming two pairs under conjugation after shifting a common off-block exponent to zero.

| Top size \(m\) | Top diagonal histogram | Bottom diagonal histogram | Sorted core counts |
|---|---|---|---|
| 11 | (0,5,6) | (3,2,3) | 2 × 8 |
| 10 | (1,3,6) | (2,2,5) | 1 × 5 |

All off-block cube exponents are zero. Each diagonal core can independently be sorted in both directions by taking a lexicographically minimal row-major representative. The recursion enforces the column order only on still-tied prefixes. Distance six and residue sum nine force three differences of each nonzero color. This covers all possibilities, allowing duplicates.

Now scale fifth phases to make the first exponent row zero, then each row sum zero modulo 5. This preserves the first row since \(19\) is invertible modulo 5. For each row pair the three color-restricted sums of fifth-exponent differences are equal modulo 5 by the count formula. They sum to zero, so each is zero. Sparse elimination tests exact membership in the span of these equations for all 21 cases. It forces the top-left \(m^2\) fifth exponents to zero. For \(m=10\) it also forces columns 10,11,14, indexed from zero, to sum to zero modulo 5 on every top row.

* For \(m=11\), two top rows contribute \(5+3\omega+3\omega^2=2\) on the left. Their eight right quotients must sum to \(-2\). Appending two ones forces all five multiplicities to be two. Thus no pair agrees in any right column, impossible for 11 rows and five symbols.
* For \(m=10\), the left contribution is \(4-3=1\). Append one column of ones to the right block to get \(BH(10,5)\). Its columns are orthogonal since it is square. Among the appended column and the indicated triple, each of six column pairs agrees twice. Yet for \(x+y+z=0\) in \(\mathbb F_5\), the four entries \(0,x,y,z\) have one equal pair unless all are zero, when they have six. The total would satisfy \(12=10+5k\), impossible.

### Positive controls

The \(BH(10,5)\) exponent rows are

~~~text
0144102332
4101420233
1441032023
1014433202
4410123320
0000000000
1234024130
4130232104
4203134012
1043220314
~~~

Doubling the exponents gives the same entries at level 10. The 65 construction starts with the Sylvester signs \((-1)^{\mathrm{popcount}(i\mathbin{\&}j)}\). The seven row quadruples and hexadecimal column masks in the verifier are the complete switching data, with bit zero denoting column zero. Transpose after steps 4–7. The C++20 search found triple \((0,1,54)\) with excess 464. The code applies [Orrick–Solomon bordering](https://arxiv.org/abs/math/0311292) and checks the determinant directly.

### Order-65 upper bound

Normalize sign matrix \(X\) to row and column products \(+1\) as above, using odd order. Put

\[
XX^t=64I+J+4E,\qquad X^tX=64I+J+4F.
\]

Even Hamming distances give integral zero-diagonal \(E,F\). Define

\[
T=\sum_{i<j}\frac{(XX^t)_{ij}^2-1}{8}
=\sum_{i<j}(2E_{ij}^2+E_{ij}).
\]

The value for \(F\) is identical by trace. Each nonzero costs at least its absolute value. Zero total would give a nonsquare Gram determinant \(129\cdot64^{64}\).

Suppose \(1\le T\le19\). Regard nonzeros as graph edges. Transpose so the numbers of nonisolated vertices satisfy \(v_E=v\le u=v_F\le38\). Call the \(65-v\) isolated rows clean. Every off-diagonal Gram entry has absolute value at most \(\sqrt{153}\). For column \(x_j\) of sum \(s_j\) and incident cost \(t_j\) in \(F\), comparing \(((X^tX)^2)_{jj}\) with \(x_j^tXX^t x_j\) gives

\[
s_j^2=129+8t_j-4x_j^t E x_j
\le129+8(t_j+T)\le433.
\]

Thus \(|s_j|\le19\) by oddness. From \((J+4E)X=X(J+4F)\), a clean row and isolated column have equal sums. Hence all clean row sums coincide, and every column of \(XF\) is constant on clean rows.

Let \(d\) be the minimum positive degree of \(F\), so \(du\le38\).

* \(d=1\). Each neighbor of a leaf indexes a column constant on clean rows. Three such columns, oriented positive there, have sum of pairwise inner products at least \(3\cdot27-38=43>3\sqrt{153}\). Thus there are at most two such neighbors and at most two nontrivial tree components. Counting edges yields \(u\le T+2\le21\). A constant column then has absolute sum at least 23.
* \(d=2\). Now \(u\le19\). Two columns with a nontrivial fixed weighted sum on clean rows must be individually constant or proportional there. Their absolute sum or absolute inner product is at least 27.
* \(d=3\). Now \(u\le12\). Orient the three columns so the weights are positive. At least three sign patterns occur on clean rows, since two would give a constant or proportional pair. Subsets of three positions with equal positive weight sum form an antichain. Three of them must be all singletons or all doubletons. Thus the sum of the three pair products is \(-1\) on every clean row and at most 3 elsewhere. The absolute sum of the three inner products is at least \(65-4u\). The sum of their squares is at most \(3+8b\), where \(b=19-\max(0,\lceil3u/2\rceil-3)\) accounts for edges outside the triple. The verifier checks \((65-4u)^2>3(3+8b)\), contradicting Cauchy.
* \(d\ge4\). Here \(5\le u\le9\). Write \(Z\) for the \(g=65-v\) clean rows. Since \(ZZ^t=64I+J\), \(P=Z^t(I-J/g)Z/64\) is an orthogonal projector and \(PF=0\). The image of \(F\) is supported on the \(u\) nonisolated positions, so its dimension is at most the sum there of the diagonal of \(I-P\). This gives

\[
\operatorname{rank}F\le\frac u{64}
\left(u-1+\frac{(u+a)^2}{65-u}\right)<3.
\]

Here \(a=19\) bounds column sums, since removing \(v\) rows changes a sum by at most \(v\). For \(u=9\) use \(a=17\), since at least 18 edges exist and at most eight touch a vertex, giving \(t_j\le9\).

A nonzero edge gives an invertible two-by-two principal block. Rank two forces its Schur complement to vanish. Each other nonisolated vertex therefore connects to exactly one endpoint, and the graph on the support is complete bipartite. Minimum degree four and at most 19 edges force \(K_{4,4}\). At most one edge can differ from \(-1\) by the cost formula. Pick a vertex avoiding it. Its four neighboring columns have constant sum on clean rows. If nonzero, the absolute total is at least \(2\cdot57-4\cdot8>4\cdot19\). If zero, the squared norm is at most \(8\cdot16\), whereas the Gram gives \(4\cdot65+12\). This proves \(T\ge20\).

For a nonsingular matrix let \(\lambda_i\) be the Gram eigenvalues. Their mean is 65 and their sum of squared deviations is \(65\cdot64+16T\). Put \(z^2=1+16T/(65\cdot64)\). Cauchy gives \(\lambda_i\le B=65+64z\). Put \(a=65-z>0\). The quadratic agreeing with \(\log\) at \(a,B\) and tangent at \(a\) majorizes \(\log\) on \((0,B]\) by the interpolation remainder, whose sign is that of \((x-a)^2(x-B)\). Summing uses only two moments, shared by \(B,a,\ldots,a\). Thus \(\det(XX^t)\le Ba^{64}\), decreasing in \(z\). Use \(z\ge\sqrt{14/13}\), then round down in units of \(2^{64}\) since subtracting the first row from all others proves divisibility. The verifier brackets the radical with integers. Singular matrices satisfy the bound automatically.

### Legendre pairs at 115

Normalize each sum to 1 and translate to zero first moment modulo 115. This removes translations from any common multiplier fixing each sequence up to shifts. Compression to residues modulo \(p\mid115\) sums the periodic autocorrelations over shifts in each residue. For \(p=23\) the target is \((222,-10,\ldots,-10)\). For \(p=5\) the combined energy is 186.

An order-11 multiplier fixes residues modulo 5, forcing each of the ten compressed entries to have magnitude 1,21 or 23, impossible. An even-order image modulo 23 gives symmetric compressed sequences \(c,d\). In the cyclic group ring write \(L=(5J-c)/2,\ M=(5J-d)/2\), with \(J\) the group sum. Then \(L^2+M^2=58\delta_0+280J\). Squaring modulo 2 permutes positions by doubling. Thus \(L\equiv M\bmod2\), and reducing their squares modulo 4 gives \(L^2\equiv\delta_0\bmod2\). Hence both have odd parity only at zero. The verifier enumerates all possible off-zero values \(-3,1,5\), finding no complements. An independent C++20 length-23 NTT modulo 47 with root 2 also found 3,850 profiles and zero matches.

The image modulo 23 must therefore be trivial. Order four modulo 5 would force every CRT column to be \((u,v,v,v,v)\), contributing \(2uv+3\ge1\) at shift \((1,0)\), contradicting the required combined \(-2\). Only 1 and 24 remain. This leaves unrestricted existence open.

## 3. Complete Python verifier and mutation output

Python 3.12, run with optimization enabled. The 400 fifth-root replacements and 100 distinct sign flips all failed their respective tests. The upper-bound checks verify the finite inequalities in the proof.

~~~python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import cache
from math import isqrt, prod

def check(b):
    if not b:
        raise ValueError("failed certificate")

def parts(k):
    for a in combinations_with_replacement(range(1,20),k):
        if sum(a)==19:
            yield a[::-1]

four=[]
for r in parts(4):
    q=prod(9+15*x for x in r)
    d=q-sum(5*x*(q//(9+15*x)) for x in r)
    if d>=0:
        four.append((r,d))
check(four==[((16,1,1,1),107*1728),((15,2,1,1),32*1053)])
check(all(107%i for i in range(2,11)) and 1728%107 and 1053%2)
print("four",four)

def hist(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]

def norm(x,y):
    return x*x-x*y+y*y

@cache
def domain(r,C):
    D=defaultdict(list)
    for H in product(*map(hist,C)):
        U=[(a-c,b-c) for a,b,c in H]
        s,t=map(sum,zip(*U))
        if t%3==0 and 3*sum(norm(*p) for p in U)-norm(s,t)==113+15*r:
            D[tuple((3*x-s,3*y-t) for x,y in U)].append(H)
    return D

def profiles():
    S=[r for k in (1,2,3) for r in parts(k)]
    for R,C in product(S,S):
        if R<C or sum(x*x for x in R)!=sum(x*x for x in C):
            continue
        X=[domain(r,C) for r in R]
        Y=[domain(c,R) for c in C]
        for V in product(*X):
            W=list(zip(*V))
            if any(w not in d for w,d in zip(W,Y)):
                continue
            L=[d[v] for d,v in zip(X,V)]
            M=[d[w] for d,w in zip(Y,W)]
            if any(R[i]*l[0][j][k]!=C[j]*m[0][i][k]
                   for i,l in enumerate(L) for j,m in enumerate(M)
                   if len(l)==len(m)==1 for k in range(3)):
                continue
            check(R==C and len(R)==2 and L==M and all(len(l)==1 for l in L))
            (a,b),(c,d)=[l[0] for l in L]
            z=b.index(R[1])
            check(c[z]==R[0])
            yield min(tuple(tuple(h[(z+s*k)%3] for k in range(3))
                            for h in (a,d)) for s in (1,-1))

P=Counter(profiles())
check(P=={((0,5,6),(3,2,3)):2,((1,3,6),(2,2,5)):2})
print("profiles",sorted(P.items()))

def cores(h):
    n=sum(h)
    rows=[]
    for s in combinations(range(n),h[0]):
        for t in combinations(sorted(set(range(n))-set(s)),h[1]):
            rows.append(tuple(0 if i in s else 1 if i in t else 2 for i in range(n)))
    def compatible(p,q):
        return (sum(x!=y for x,y in zip(p,q))==6 and
                sum((x-y)%3 for x,y in zip(p,q))==9)
    def rec(rs,can,tied):
        for j,r in enumerate(can):
            if len(can)-j<n-len(rs):
                break
            if any(r[i]>r[i+1] for i in tied):
                continue
            if len(rs)==n-1:
                yield rs+(r,)
            else:
                yield from rec(rs+(r,),[t for t in can[j+1:] if compatible(r,t)],
                               [i for i in tied if r[i]==r[i+1]])
    yield from rec((),sorted(rows),range(n-1))

def lift(A,m):
    piv={}
    def reduce5(h):
        while h:
            p=min(h)
            x=h[p]
            if p not in piv:
                piv[p]={u:y*pow(x,-1,5)%5 for u,y in h.items()}
                return False
            for u,y in piv[p].items():
                z=(h.get(u,0)-x*y)%5
                if z:
                    h[u]=z
                else:
                    h.pop(u,None)
        return True
    for i in range(19):
        for j in range(i):
            for k in range(3):
                reduce5({19*r+t:v for r,v in ((i,1),(j,4)) if r
                         for t in range(19) if (A[i][t]-A[j][t])%3==k})
    for i in range(1,m):
        for j in range(m):
            check(reduce5({19*i+j:1}))
        if m==10:
            check(reduce5({19*i+j:1 for j in (10,11,14)}))
    return 342-len(piv)

for h,g in sorted(P):
    X,Y=list(cores(h)),list(cores(g))
    m=sum(h)
    cnt=Counter()
    for a,b in product(X,Y):
        A=[r+(0,)*len(b) for r in a]+[(0,)*m+r for r in b]
        for i,j in combinations(range(19),2):
            ds=[(x-y)%3 for x,y in zip(A[i],A[j])]
            check([ds.count(k) for k in range(3)]==
                  ([13,3,3] if (i<m)==(j<m) else [3,8,8]))
        cnt[lift(A,m)]+=1
    print("cores",m,len(X),len(Y),sorted(cnt.items()))
    check(cnt==({24:8,4:6,16:2} if m==11 else {12:4,38:1}))

for x,y in product(range(5),repeat=2):
    z=(-x-y)%5
    check(sum(i==j for i,j in combinations([0,x,y,z],2))==1+5*(x==y==0))
check(all(10+5*k!=12 for k in range(11)))

def entry(i,j):
    a,x=divmod(i,5)
    b,y=divmod(j,5)
    return (((4,2),(1,2))[a][b]*x*x+(1+a*b)*x*y+(1-a)*(1+b)*y*y)%5
H=[[entry(i,j) for j in range(10)] for i in range(10)]
def valid(H):
    return (len(H)==10 and all(len(r)==10 and all(type(x)==int and 0<=x<5 for x in r) for r in H)
            and all(sorted((x-y)%5 for x,y in zip(r,s))==[0,0,1,1,2,2,3,3,4,4]
                    for r,s in combinations(H,2)))
check(valid(H))
bad=0
for i,j,k in product(range(10),range(10),range(1,5)):
    H[i][j]=(H[i][j]+k)%5
    check(not valid(H))
    H[i][j]=(H[i][j]-k)%5
    bad+=1
print('BH(10,5)',bad,'rejected')
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def bareiss(A):
    n=len(A)
    if not all(len(r)==n and all(type(x)==int and abs(x)==1 for x in r) for r in A):
        raise ValueError("alphabet")
    B=[list(r) for r in A]
    prev=sgn=1
    for k in range(n-1):
        j=next((i for i in range(k,n) if B[i][k]),None)
        if j is None:
            return 0
        if j!=k:
            B[k],B[j]=B[j],B[k]
            sgn=-sgn
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                B[i][j],r=divmod(B[i][j]*p-B[i][k]*B[k][j],prev)
                check(r==0)
        prev=p
    return sgn*B[-1][-1]

H=[[(-1)**((i&j).bit_count()) for j in range(64)] for i in range(64)]
for rows,mask in [
    ((28,19,20,27),0x0069006900690069),
    ((37,42,1,14),0x6090609009060906),
    ((62,19,27,54),0xa500a5005a005a00),
    ((31,0,47,48),0x9669000000006996),
    ((0,1,2,3),0x2222260222226220),
    ((48,29,0,45),0x0000a55a5aa50000),
    ((45,37,19,27),0x003c00c300c3003c)]:
    for i in rows:
        H[i]=[(-x if mask>>j&1 else x) for j,x in enumerate(H[i])]
    if rows[0] in (31,0,48,45):
        H=list(map(list,zip(*H)))
check(all(dot(x,y)==0 for x,y in combinations(H,2)))
check(abs(bareiss(H))==64**32)
H[2],H[54]=H[54],H[2]
p=[prod(col) for col in zip(*H[:3])]
N=[[x*y for x,y in zip(r,p)] for r in H]
N=[r if sum(r)>=0 else [-x for x in r] for r in N]
check(sum(map(sum,N))==464)
S={j for j in range(64) if all(r[j]==1 for r in N[:3])}
check(len(S)==16)
A=[[1]*65]+[[-1]+[-x if i>=3 and j in S else x for j,x in enumerate(r)]
             for i,r in enumerate(N)]
lo=148*16**31
check(abs(bareiss(A))==lo*2**64)
for k in range(100):
    i,j=divmod(k*41,65)
    A[i][j]*=-1
    check(abs(bareiss(A))!=lo*2**64)
    A[i][j]*=-1
print("g65 lower",lo,"100 rejected")

check(3*27-38>3*isqrt(153) and 65-42>19)
for u in range(1,13):
    b=19-max(0,(3*u+1)//2-3)
    check((65-4*u)**2>3*(3+8*b))
for u in range(5,10):
    a=17 if u==9 else 19
    check(u*((u-1)*(65-u)+(u+a)**2)<3*64*(65-u))
check(129+8*(19+9)<19**2 and 129+16*19<21**2)
check(2*57-4*8>4*19 and 4*65+12>8*16)
D=10**50
z=isqrt(14*D*D//13)
def upper(w):
    return isqrt((65*D+64*w)*(65*D-w)**64//(D**65*2**128))
U=upper(z)
check(upper(z+1)==U and lo<U<isqrt(129*16**64))
print("g65 upper",U)

W=set()
for t in product((-3,1,5),repeat=11):
    a=1-2*sum(t)
    c=(a,)+t+t[::-1]
    if abs(a)<=5 and dot(c,c)<=199:
        W.add(tuple(dot(c,(c+c)[s:]) for s in range(12)))
matches=sum((222-p[0],)+tuple(-10-x for x in p[1:]) in W for p in W)
check((len(W),matches)==(3850,0))
print("LP115",len(W),matches)
~~~

~~~text
four [((16, 1, 1, 1), 184896), ((15, 2, 1, 1), 33696)]
profiles [(((0, 5, 6), (3, 2, 3)), 2), (((1, 3, 6), (2, 2, 5)), 2)]
cores 11 2 8 [(4, 6), (16, 2), (24, 8)]
cores 10 1 5 [(12, 4), (38, 1)]
BH(10,5) 400 rejected
g65 lower 3147611894018680787036215118743855955968 100 rejected
g65 upper 3827929643007201715298525311575818292460
LP115 3850 0
~~~

## 4. Complete pure-Init Lean 4.37.1 file

The official Linux release ran in memory with a read-only adapter for the release archive. Exit code 0. All four dependency checks reported no axioms.

~~~lean
import Init

abbrev F := Fin 5
abbrev T := F × F × F
def f0 : F := ⟨0, by decide⟩
def f1 : F := ⟨1, by decide⟩
def f2 : F := ⟨2, by decide⟩
def f3 : F := ⟨3, by decide⟩
def f4 : F := ⟨4, by decide⟩
def hit (x y : F) : Nat := if x = y then 1 else 0
def wt (x y z : F) :=
  hit x f0 + hit y f0 + hit z f0 + hit x y + hit x z + hit y z

theorem point : ∀ x y z : F, x + y + z = f0 →
    wt x y z = 1 + 5 * (hit x f0 * hit y f0) := by decide +kernel

def score : List T → Nat
  | [] => 0
  | (x,y,z) :: ts => wt x y z + score ts

theorem total (ts : List T) (h : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = f0) :
    ∃ k : Nat, score ts = ts.length + 5*k := by
  induction ts with
  | nil => exact ⟨0, rfl⟩
  | cons t ts ih =>
    obtain ⟨k,e⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨x,y,z⟩ := t
    refine ⟨hit x f0 * hit y f0 + k, ?_⟩
    change wt x y z + score ts = ts.length + 1 + _
    rw [point x y z (h _ List.mem_cons_self), e, Nat.add_add_add_comm,
      Nat.add_comm 1, Nat.mul_add]

theorem noTen (ts : List T) (n : ts.length = 10)
    (h : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = f0)
    (pairs : score ts = 12) : False := by
  obtain ⟨k,e⟩ := total ts h
  rw [n, pairs] at e
  cases k with
  | zero => exact (by decide : ¬12 = 10 + 5 * 0) e
  | succ k =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm 10, Nat.add_assoc] at e
    have le := Nat.le_add_left 15 (5*k)
    rw [← e] at le
    exact (by decide : ¬15 ≤ 12) le

def tally (x : F) : List F → Nat
  | [] => 0
  | y :: ys => hit x y + tally x ys

theorem pigeon (xs : List F) :
    tally f0 xs + tally f1 xs + tally f2 xs + tally f3 xs + tally f4 xs =
    xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have unit : ∀ a : F, hit f0 a + hit f1 a + hit f2 a + hit f3 a + hit f4 a = 1 :=
      by decide +kernel
    simp only [tally, List.length_cons]
    rw [Nat.add_add_add_comm (hit f0 y), Nat.add_add_add_comm (hit f0 y + _),
        Nat.add_add_add_comm (hit f0 y + _ + _),
        Nat.add_add_add_comm (hit f0 y + _ + _ + _), unit, ih, Nat.add_comm]

theorem noEleven (xs : List F) (n : xs.length = 11)
    (h : ∀ a : F, tally a xs ≤ 1) : False := by
  have e := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h f0) (h f1)) (h f2)) (h f3)) (h f4)
  rw [pigeon, n] at e
  exact (by decide : ¬11 ≤ 5) e

def entry (i j : Nat) : Nat :=
  let a := i / 5
  let b := j / 5
  let x := i % 5
  let y := j % 5
  let u := if b = 1 then 2 else if a = 0 then 4 else 1
  (u*x*x + (1+a*b)*x*y + (1-a)*(1+b)*y*y) % 5

def ten := List.range 10
def balanced (i j : Nat) : Bool :=
  let ds := ten.map fun k => (entry i k + 5 - entry j k) % 5
  (List.range 5).all fun r => ds.count r == 2

theorem witness :
    (ten.all fun i => ten.all fun j => i == j || balanced i j) = true := by
  decide +kernel

def scale : Nat := 10^50
def root : Nat := 103774904332554165119617735473042653634272062309365
def cap : Nat := 3827929643007201715298525311575818292460

theorem rounding :
    13*root^2 ≤ 14*scale^2 ∧ root < 65*scale ∧
    (65*scale + 64*root)*(65*scale-root)^64 <
      (cap+1)^2 * scale^65 * 2^128 ∧
    (cap+1)^2 < 129*16^64 := by
  decide +kernel

#print axioms rounding
#print axioms noTen
#print axioms noEleven
#print axioms witness
~~~

## 5. Four-layer recursive why-peel

1. **Why do PSD filters work?** Periodic correlation becomes squared Fourier magnitude. Complementary sequences have a prescribed sum at every frequency, so one oversized component excludes its entire branch.
2. **Why can compression fail to lift?** It retains only selected characters. A common multiplier can force parity or orbit constraints on the retained sums, as at length 115. Passing them leaves all omitted frequencies to satisfy.
3. **Why does order 19 fail even when the projected Gram is positive?** Cyclotomic multiplicities impose linear conditions on the fifth phases. The remaining phases force more column agreements than the six directions over \(\mathbb F_5\) allow, or require eleven distinct symbols from five.
4. **Why does the determinant ceiling drop?** Both integer Grams must come from the same sign matrix. Their intertwining identity forces a minimum cost of 20 at order 65. That cost increases spectral variance and lowers the maximal product. The argument does not supply a universal obstruction at open Hadamard orders.

---

## Supplementary verification receipts and C++20 source

The preceding five sections reproduce the report. The original report used Python and Lean as its self-contained verifiers. The following additional C++20 source is the independent modular-transform check performed during the original research.

### Exact length-23 NTT check for LP(115)

```cpp
#include <cstdio>
#include <cstdlib>
#include <cstdint>
int A[65536][12], cnt,num,match;
bool used[65536];
int adr(int* x){unsigned h=0;for(int j=0;j<12;j++)h=(h*107+x[j])&65535;
while(used[h]){int i=0;while(i<12&&x[i]==A[h][i])i++;if(i==12)return h;h=(h+1)&65535;}return h;}
int main(){
int P[23];P[0]=1;for(int j=1;j<23;j++)P[j]=2*P[j-1]%47;
for(int s=0;s<177147;s++){
 int C[23]={1},q=s,m=0;
 for(int j=1;j<=11;j++){C[j]=C[23-j]=4*(q%3)-3;q/=3;C[0]-=2*C[j];m+=2*C[j]*C[j];}
 if(abs(C[0])>5||m+C[0]*C[0]>199)continue;
 int x[12];for(int j=0;j<12;j++){
  int r=0;for(int i=0;i<23;i++)r+=P[(i*j)%23]*C[i]; x[j]=(r*r)%47;}
 int h=adr(x);if(!used[h]){used[h]=true;cnt++;for(int j=0;j<12;j++)A[h][j]=x[j];}
 num++;
}
for(int h=0;h<65536;h++)if(used[h]){int y[12];for(int j=0;j<12;j++)y[j]=((j?232:2)-A[h][j]+47)%47;if(used[adr(y)])match++;}
printf("mod 47 words %d profiles %d complementary %d\n",num,cnt,match);
}
```

Recorded output:

```text
mod 47 words 3850 profiles 3850 complementary 0
```

### Lean verification receipt

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)

'rounding' does not depend on any axioms
'noTen' does not depend on any axioms
'noEleven' does not depend on any axioms
'witness' does not depend on any axioms
exit 0
```

### Independent finite-field verification receipt

The second implementation retained all 361 fifth-exponent variables, explicitly imposed the first-row normalization and row-sum equations, and independently obtained the following ranks.

| Top block | Full-system rank over \(\mathbb F_5\) | Multiplicity | Nullity |
|---:|---:|---:|---:|
| 11 | 337 | 8 | 24 |
| 11 | 345 | 2 | 16 |
| 11 | 357 | 6 | 4 |
| 10 | 323 | 1 | 38 |
| 10 | 349 | 4 | 12 |

All 21 cases forced the required top-left zero block. All five cases with \(m=10\) forced the indicated three-column sum relation.

A further independent reduction using only the top-block nonzero-color equations obtained full ranks \(110,110,90\) for the three possible sorted top cores.

### Final certification status

| Verification item | Result |
|---|---|
| Python exact integer arithmetic | Passed |
| Bareiss determinant | Passed |
| Bare Python assertions | 0 |
| Fifth-root mutations | 400/400 rejected |
| Sign mutations | 100/100 rejected |
| Independent Butson enumeration | Reproduced |
| Independent LP modular transform | Reproduced |
| Lean 4.37.1 compilation | Exit 0 |
| Lean dependency checks | Four theorems, zero axioms |
| Complete end-to-end Lean formalization | Incomplete |
| Global priority | Unconfirmed |
| New unrestricted Hadamard or conference construction | None obtained |

**The strongest result is the candidate exclusion of \(BH(19,15)\).** The second is the order-65 bound

\[
\boxed{
D(65)\le
2^{64}\cdot3827929643007201715298525311575818292460
}
\]

with the exact achieved determinant

\[
\boxed{
|\det A|=2^{64}\cdot148\cdot16^{31}.
}
\]