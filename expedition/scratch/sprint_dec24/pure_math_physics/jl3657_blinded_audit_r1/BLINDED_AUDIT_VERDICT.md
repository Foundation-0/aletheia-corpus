# PASS_WITH_FIXES

## Blinded referee audit of problem #3657

**The classification in Theorem B survives.** For $2\le d\le8$, apply the small-graph and singleton rules exactly as in the formal statement. The only reduced tuple passing the size, Maxwell and pair tests while flexible is $d'=8$, $K_{10,6,4}$. I get **91,648 rigid and 329 flexible** among **91,977** window tuples. All five named higher-dimensional examples are flexible. I found no blocking defect in these conclusions.

**Corrections are needed** to the novelty attribution, the scope of the tight-split list and the reproducibility record. In particular the source hash of the verifier in hand differs from the reported one. All twelve requested fresh runs passed. The independent classification reproduced the recorded table digest.

**Additional findings from this audit.** The reduced dimension-9 window has four exceptions to Maxwell plus pairs. $K_{12,6,5}$ is the smallest of the four. Its three companions have surplus edges. With singleton parts allowed, $K_{10,6,4,1}$ is a smaller inherited example. The question in report line 241 about joint sufficiency of P, O and Q has a negative answer as written. Section 5 below gives $K_{17,7,4,4}$ in dimension 13 and a proof.

I read the report and checked the cited literature. I built the standalone [referee checker](review/referee_recheck.py) and fixed its source digest before inspecting the submission's Python implementations. The checker imports only the standard library, reads no submission files and uses no candidate code, seeds or witness data. Reported sizes and test cases are comparison targets. A later [supplement](review/supplement.py) converts my results to the reported ordering, exports explicit coordinates and tests the additional example. It uses only my checker and its output. I kept temporary and output files under `review/`. [Before](review/receipts/snapshot.before.sha256) and [after](review/receipts/snapshot.after.sha256) inventories agree byte for byte on all 23 snapshot files.

## 1. Defects and requested edits

**No blocking defects** were found in the claimed partial classification. I would require the following corrections before publication. The first two affect the evidence and credit.

| ID | Finding and repair |
|---|---|
| N1 | Report lines 25, 339, 354 and `R4_PARITY.json`. The recorded verifier source digest starts `2639d3ce`. The supplied file's digest starts `b3f590dd`. `sha256sum -c SHA256SUMS` exits 1 because [the manifest is absent](review/receipts/additional/manifest.err). Regenerate the receipt and manifest for the exact distributed files. Matching stdout cannot establish source identity. I cannot determine when the discrepancy arose. |
| N2 | Lines 14, 26, 252, 274–275, 282. Attribute the split stress in Q to Bolker–Roth Theorem 1 and discuss Sun–Ye Proposition 5.3. Reserve provisional credit for the multipartite application, examples and classification. Correct the identification of Bolker–Roth's $Q(C)$ with Gale quadrics. Section 6 gives details. |
| N3 | Lines 161–174. Add **all parts at least 2** to the exhaustive list. With singleton parts it omits $(12,6,5,1)$ at 10, $(15,7,5,1)$ at 11 and $(13,7,7,1)$ at 12. The code imposes the omitted hypothesis. |
| N4 | Lines 19, 239, 275, 279. The main verifier's [S] loop checks four higher-dimensional triples. Only the submitted recheck checks the four-part example $(15,6,6,2)$. The submitted recheck makes seven Q calls on six distinct tuples across dimensions 8–12 because it tests the dimension-8 graph twice. The submitted Fraction tests use auxiliary vectors. My checks additionally construct Gale vectors from actual frameworks. |
| N5 | Lines 14, 35–41, 112–114, 133–145, 152, 208, 275. State the span and size hypotheses in summaries, choose a largest part in R4, set empty overlap penalties to zero, and state the constant-rank chart argument in O. Explicitly discharge $N'=0$ before referring to the window. See Section 2. |
| N6 | Lines 19, 241, 260. Say the submission leaves the general criterion unresolved. Describing every remaining window tuple as open is too strong. Individual instances have other tests, and Sections 4–5 settle further instances. The report leaves joint sufficiency open and makes no uniqueness claim at 9 outside its tight-split table. |
| N7 | Lines 56–61, 255, 282. Qualify the file inventory and literature comparison. The supposed Whiteley PDF is Nag's article with contents pages. The 2511.00298 paper does discuss complete tripartite graphs and explicitly connects a completion matroid to ordinary rigidity. |
| N8 | The verifier’s optional `--dmax 2` [exits 1 with a KeyError](review/receipts/additional/optional-dmax2.err). Lines 436 and 438 require an unbuilt dimension-3 table. Guard those examples with `dmax >= 3` or document a minimum supported parameter. This extra test is separate from the requested default runs. |

## 2. Proof audit

Line numbers refer to `SUBMISSION_REPORT.md`. Write $B=dN-\binom{d+1}{2}$, $m=N-d-1$, $D(r)=\binom{r+1}{2}$ and $c=\sum_i\binom{n_i}{2}$. Use $B$ as the generic rigidity target for $N\ge d+1$.

| Report item | Referee result | Step-by-step check |
|---|---|---|
| Setting, 33–43 | Pass with domain guard | Each edge contributes the indicated difference row. On a spanning placement the infinitesimal Euclidean motions have dimension $\binom{d+1}{2}$. Rank is maximal on a dense open set by minors. Thus a full-rank witness suffices, and the upper bound extends to all placements by density. For $N\le d+1$, generic points are affinely independent and the complete graph has independent rows. A missing edge lowers rank. For $N<d+1$ use completeness before applying any numerical Maxwell test. |
| Prop. 1, 67–83 | Pass | (1) Symmetry and the row sums uniquely recover the stress matrix, with off-diagonal sign $-\omega$. (2) For a left inverse $L$ of the Gale matrix $Z$, take $S=L\Omega L^T$. The column and row spaces give $ZSZ^T=\Omega$ and uniqueness. (3) Zero weights on nonedges impose exactly the stated bilinear equations. (4) Subtract their kernel dimension from the number of edges. (5) $\binom N2-D(m)=B$. Congruence by a basis change is invertible. At $m=0$ the stress space is zero, so the identity reduces to rank $\lvert E\rvert$. The full-row-rank criterion follows. |
| Lemma G, 85–99 | Pass | (1) A nonzero modular determinant lifts to a nonzero integer minor. (2) The minor and row-deletion conditions intersect over the infinite field $\mathbb Q$, by taking a product of nonzero polynomials. Vandermonde rows supply each deletion minor. (3) A coordinate vanishing on the entire left kernel would put the associated coordinate vector in the column span, contradicting deletion rank. Avoid the finitely many hyperplanes. (4–5) Rescaling gives zero column sums and a rational orthogonal complement containing $\mathbf1$ of dimension $d+1$. Its basis supplies a spanning placement. (6) Each row scales by $\lambda_u\lambda_v\ne0$. The arbitrary modular matrix need not itself be a Gale matrix. |
| R0′, R0, R1, 103–105 | Pass | In one dimension the generic matrix is a weighted incidence matrix. For nonempty graphs connectivity means at least two parts or one vertex. The empty remainder is rigid by the vacuous convention. A singleton is universal. Coning gives the dimension shift in both directions. For small sizes adjoining the apex preserves and reflects completeness, including the empty base. |
| R2 and R3, 106–110 | Pass | Maxwell is $c\le D(m)$. For $N\ge d+2$ a lone part fails it. Without singletons, any part $\ge N-d$ consumes the whole allowance, while the other parts contribute positively. Hence $n_i\le m$. A reinserted vertex has at least $d+1$ neighbors. Use $d$ of their generic directions as independent pivots in its new columns, then add the remaining edges. Merging removes only cross edges, leaving a spanning subgraph. |
| R4, 111–116 | Pass with ordering edit | Choose $n_1=\max n_i$. If $n_1\ge d+1$, its complement has size at least $d+1$ by R3. Otherwise accumulate whole parts up to the first sum $\ge d+1$. This sum is at most $2d$. For $d\ge3$ the remaining margin is at least $d(d-3)/2$, including equality at 3. At $d=2$, $7-4=3$. Both sides and the total reach the inclusive bipartite thresholds. The resulting bipartite graph spans. Without the maximum convention, “otherwise every $n_i\le d$” need not follow. |
| Lemma P, 118–129 | Pass | (1) Completing the incident edges of a deleted vertex to a cone preserves rigidity upwards. The converse part of coning then applies to its base. (2) The $r$ deletions finish at $\delta=d-r$ and are legal even when $r=0$. (3) For two parts of size at least 2 apply the bipartite iff. For $\delta=1$ connectedness suffices. For $\delta\le0$ there is no test. With no singletons and Maxwell in range, $n_j\le m$ implies $\delta+1=n_i+n_j-m\le n_i$ and symmetrically. |
| Lemma O, 131–148 | Pass with clarification | (1) Off-diagonal rows live in the indicated symmetric squares. (2) An adapted basis proves the symmetric-square intersection identity. The two contained subspaces have common intersection the square of the triple intersection. Subtracting their combined dimension gives an upper bound. (3) Generic intersection data are realizable and open as detailed below. (4) Any excess forces at least that many row relations, retained after adjoining all other rows. (5) Intersect with the open set of maximal primal rank. No special-placement inference is needed. |
| Lemma Q, 150–174 | Pass for the theorem | (1) The counts give nonzero annihilators for both groups. (2) The quadratic form $2\ell_1(x)\ell_2(x)$ is a nonzero polynomial in characteristic zero. (3) Each same-part pair is annihilated, including repeated points. (4) Full column rank of $Z$ preserves nonzeroness under $S\mapsto ZSZ^T$. Row sums preclude a purely diagonal nonzero stress. (5) Tightness turns one left-kernel vector into rank $\le B-1$. Section 3 gives the extension to all placements and corrects the list. |
| Theorem A, 176–190 | Pass | Terminate after $\min(s,d-1)$ singleton removals. Handle dimension 1, empty remainder and small graphs first. A nonempty singleton-free remainder in dimension $\ge2$ cannot be complete. The remaining necessary tests follow from R2, P, O and Q. R4 handles the inclusive upper boundary. Only finitely many integer partitions in each $W_e$, $2\le e\le d$, remain. This reduces the problem to their rigidity statuses, without deciding all dimensions. |
| Theorem B, 192–235 | Pass | The formal statement contains the needed empty and small cases. At $d'=1$ use R0′. At $d'\ge2$, $\delta=1$ cannot violate the size test. R4 handles all large remainders. For the rest, the independent well-founded induction in Section 4 matches (i)–(iv) everywhere. Negative certificates are structural. No negative conclusion depends on rank loss at a sample. |
| Prop. S, 237–241 | Pass | All five pass (i)–(iv), have zero surplus and admit the required split. O also detects each of them, including the triple $(15,6,6)$ inside the four-part example. The report's weaker claim about four triples is true. |
| Law-4, 245–282 | Revise | The standard ingredients deserve N0. The limited classification and explicit exceptional list can retain provisional status relative to this corpus. The stress mechanism itself has a direct predecessor. See Section 6. |

### Details that matter at boundaries

**Coning and uniqueness.** Removing a singleton preserves $N-d$ and $c$. Pair dimensions for surviving parts are unchanged. A pair involving a singleton never requires applying the bipartite iff to a side of size 1. In the Maxwell range $N\ge d+2$ even with singletons the largest part is at most $N-d$, so that pair has $\delta\le1$. In the small range R0 takes precedence. If reduction ends at dimension 1 with one nontrivial part of size $a$, then $c=\binom a2>\binom{a-1}2$, so there is no extra Maxwell-passing exception there. All-singleton graphs are complete. For $k=2$ with both sizes at least 2 the test at $\delta=d$ recovers Jung–Lew exactly. Indeed $x=a-d,y=b-d\ge1$ and the sum threshold imply $xy\ge x+y-1\ge\binom d2$, equivalent to Maxwell. For $K_{1,b}$ in $d\ge2$ only $b=1$ gives rigidity. An exception reducing to dimension 8 in the claimed range has no removed singleton. This proves uniqueness also up to part permutation in the original dimensions.

At $d=2$ the window retains precisely $(3,3)$ and $(2,2,2)$. The latter cannot split $3+3$ and is rigid by adding one vertex to the cone over $K_{2,2}$, or by direct rank. Thus 7 is convenient for this merging proof. The numerical bipartite threshold remains 6. For $K_{4,4}$ at $d=3$, 16 edges fall short of 18. Both named dimension-6 triples $(8,6,2)$ and $(7,7,2)$ have a pair of total size 14 at effective dimension 4, below 15.

**Openness in O.** Take $N\ge d+1$, with the $m=0$ case immediate. On an affine-minor chart use a rational Gale basis, then fix maximal independent row subsets in the parts. If $U_i$ has those basis vectors as columns, the triple intersection has dimension equal to the nullity of
$$
\begin{pmatrix} U_i&-U_j&0\\ U_i&0&-U_l\end{pmatrix}.
$$
Use $[U_i,-U_j]$ for pairs. Here all column counts are fixed. The ordinary dimension lower bounds are attained by generic independent blocks of an unconstrained $X$ by choosing each next subspace transverse to the previous intersections. Simultaneous attainment and all row-deletion ranks hold on a finite intersection of nonempty opens. Apply only the realization steps of G, without assuming any Gale minor of rank $c$. Row rescaling and common basis change preserve these dimensions. This proves the needed open-set assertion. Bare semicontinuity without controlling the part ranks would be insufficient.

For at most three parts the bound is simply the ambient cap on
$$
\sum_i D(a_i)-\sum_{i<j} D((a_i+a_j-m)_+)
  +D((a_1+a_2+a_3-2m)_+),
$$
omitting the final term for fewer than three parts. Here $x_+=\max(x,0)$. The combined subtraction dominates either single subtraction since the triple intersection is contained in each pair intersection. This removes all order dependence and supplies an independent way to evaluate O. In a Maxwell window the two-part excess before the cap is $D((a+b-m)_+)-(a+b)$. For active pairs this is exactly $\binom{\delta+2}2-(a+b)$. Thus two-part O and P agree there.

## 3. Exact primal ranks and stresses

### A structural upper bound for every placement

Let the two unions of parts have sizes $A,B_0$. The Q caps are equivalent to **both sizes being at least $d+2$** since $m-1=N-d-2$. Choose nonzero affine dependencies $\alpha,\beta$ on opposite sides, padded by zeros on the other side. Regardless of the affine span, the symmetric matrix
$$
\Omega=\alpha\beta^T+\beta\alpha^T
$$
is nonzero, vanishes within each side, and kills $[p\ \mathbf1]$. Thus $-\alpha_u\beta_v$ on cross edges, zero elsewhere, gives equilibrium. Every such edge is present. Taking tensor products of bases gives at least
$$
F=(A-d-1)(B_0-d-1)
$$
independent stresses because restriction to one rectangular block distinguishes the basis products. This is precisely the zero-row-sum and zero-column-sum stress construction of Bolker–Roth Theorem 1. For spanning $p$, write $\alpha=Z\ell_1$, $\beta=Z\ell_2$ to recover Q, interchanging group labels if necessary.

With surplus $s=|E|-B$, rank is at most $B-(F-s)$. In particular Q holds for every affinely spanning placement as stated. Its infinitesimal conclusion actually extends to **all** placements via the dependency argument, since the space of trivial velocities has dimension at most $\binom{d+1}{2}$. For a nonspanning placement the full Gale kernel can have more than $m$ columns, so Prop. 1 as written cannot just be substituted there. Generic flexibility follows by the generic rank criterion. An actual continuous flex at *every* special placement would be a different assertion. For instance a connected graph with all vertices coincident and all lengths zero is metrically rigid up to translation.

### Independent numerical evidence

The exact rank routine (checker lines 131–157) performs Gaussian elimination over $\mathbb Q$ using integer rows. It cancels a leading coefficient by a nonzero multiple of the incoming row minus a multiple of its pivot row, then divides by the gcd of the remaining entries. These are invertible changes over $\mathbb Q$ on the retained span. Distinct leading columns certify independence. A second elimination checks the ranks over each of 1,000,003 and 1,000,033. The checker verifies primal edge counts, affine span and both primes. Rank over either field at target proves a nonzero integer minor at that size. Rank below target on its own proves no generic upper bound.

For each negative sample I also computed a rational basis $Z$ of $\ker[p\ \mathbf1]^T$ by Fraction RREF, the annihilators of the two row groups of $Z$, and all the corresponding symmetric products. I checked their nonzeroness, forbidden entries, $\Omega[p\ \mathbf1]=0$, the left-kernel equations against the actual edge rows, and linear independence of the resulting edge weights. The checker uses no floating-point approximations or bare assertions.

| $d$ | Parts | $N$ | $m$ | $c=D(m)$ | Split | $F$ | $B=$ edges | Exact rank | Right kernel | Left kernel | Deficit |
|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 8 | 10,6,4 | 20 | 11 | 66 | 10+10 | 1 | 124 | **123** | 37 | 1 | **1** |
| 9 | 12,6,5 | 23 | 13 | 91 | 12+11 | 2 | 162 | 160 | 47 | 2 | 2 |
| 10 | 15,7,5 | 27 | 16 | 136 | 15+12 | 4 | 215 | 211 | 59 | 4 | 4 |
| 11 | 13,7,7 | 27 | 15 | 120 | 13+14 | 2 | 231 | 228 | 69 | 3 | 3 |
| 12 | 21,8,6 | 35 | 22 | 253 | 21+14 | 8 | 342 | 334 | 86 | 8 | 8 |
| 12 | 15,6,6,2 | 29 | 16 | 136 | 15+14 | 2 | 270 | 267 | 81 | 3 | 3 |

These ranks are also **exact generic ranks**. The positive lower bounds are witnessed by the rational matrices. The maximum triple excesses in O, in row order, are $1,2,4,3,8,3$, giving matching generic upper bounds by Prop. 1. For $(13,7,7)$, the upper bound on the symmetric-square sum is $91+28+28-15-15=117$ against 120 rows. For the triple $(15,6,6)$ at $m=16$, it is $120+21+21-15-15=132$ against 135 rows. These explain the two deficits larger than the single split's product count. The maximum two-part excesses are $-1,-3,-1,-5,-1,-6$.

Every active pair passed the minimum-side and sum tests. The following entries give the pair, its effective dimension, and the sum compared with its threshold. Repeated pairs count separately. Omitted pairs have $\delta\le1$.

| Parts | Active comparisons |
|---|---|
| 10,6,4 | $(10,6),4,\ 16\ge15$ and $(10,4),2,\ 14\ge6$ |
| 12,6,5 | $(12,6),4,\ 18\ge15$ and $(12,5),3,\ 17\ge10$ |
| 15,7,5 | $(15,7),5,\ 22\ge21$ and $(15,5),3,\ 20\ge10$ |
| 13,7,7 | $(13,7),4,\ 20\ge15$ twice |
| 21,8,6 | $(21,8),6,\ 29\ge28$ and $(21,6),4,\ 27\ge15$ |
| 15,6,6,2 | $(15,6),4,\ 21\ge15$ twice |

For $K_{10,6,4}$, $c=45+15+6=66$ and the remaining pair $(6,4)$ has $\delta=-2$. Each group of ten supplies a nonzero annihilator in dimension 11. This forces rank at most 123 at every generic point. Three independently seeded integer placements all attained 123. The 37-dimensional kernel contains a 36-dimensional space of trivial velocities, leaving one dimension modulo rigid motions.

[Explicit frameworks and integer dependency factors](review/receipts/supplement.plain.out) are JSON. Vertices follow ascending part sizes. `cut` separates the two sides, and outer products of `first_factors` with `last_factors` give cross-block weights up to sign. The dimension-8 samples have indices 0, 1, 2. Each other named negative example uses index 0. The entire coordinate algorithm is in checker lines 105–109. The [full stdout](review/receipts/referee_recheck.plain.out) records each exact rank and coordinate digest.

### Exhaustiveness of the split list

For a tight split, $dN-\binom{d+1}{2}\ge AB_0\ge(d+2)(N-d-2)$. Thus $2N\le(d+2)^2-\binom{d+1}{2}$. This gives a separate finite search limit even with singleton parts. I generated all three- and four-part multisets through that limit, enumerated possible group sums by a subset-sum bitset and checked all active pairs. For $2\le d\le12$ and minimum part 2 the table in the report is complete. With minimum part 1 the three omissions in N3 are exhaustive. For example $(12,6,5,1)$ at 10 has $m=13$, splits $12+12$, and still has $c=91$. The exploratory existence claim for every dimension from 8 to 16 also checks out.

## 4. Exhaustive certification and the dimension-9 diagnostic

### Counting without classification assumptions

The tree in `shapes` appends each legal part at least as large as the last, stopping only at the total cap. Every nonempty multiset has exactly one parent obtained by dropping its last part. I also compared the full count histogram at every $(N,c)$ before filtering with coefficients of
$$
\prod_{j=2}^{h(d)-1}\left(1-x^j y^{\binom j2}\right)^{-1}.
$$
The coefficient recurrence adds one size at a time in increasing total degree, allowing repetitions. The tree uses the edge count. The separate coefficient test uses the nonedge budget. “Small” counts nonempty partitions with $N\le d+1$. Maxwell rejects exclude those already removed as small.

| $d$ | $h(d)$ | All below $h$ | Small | Maxwell rejects | Window | Rigid | Flexible | Flexible with $k\ge3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 10 | 2 | 6 | 2 | 2 | 0 | 0 |
| 3 | 10 | 29 | 4 | 16 | 9 | 9 | 0 | 0 |
| 4 | 15 | 134 | 6 | 50 | 78 | 75 | 3 | 0 |
| 5 | 21 | 626 | 10 | 113 | 503 | 491 | 12 | 0 |
| 6 | 28 | 3,009 | 14 | 251 | 2,744 | 2,708 | 36 | 2 |
| 7 | 36 | 14,882 | 21 | 475 | 14,386 | 14,299 | 87 | 12 |
| 8 | 45 | 75,174 | 29 | 890 | 74,255 | 74,064 | 191 | 45 |
| **2–8** | | **93,864** | **86** | **1,801** | **91,977** | **91,648** | **329** | **59** |
| 9 | 55 | 386,154 | 41 | 1,538 | 384,575 | 384,192 | 383 | 127 |

### Independent induction

The order is increasing $(d,N,k)$. I first tested pair failure using the largest pair sum, since the threshold minus the sum increases with that sum for active pairs. I checked each such failure directly and also obtained positive two-part O excess. I then checked whether the split stress count beats the edge surplus. A product with given sum is bounded by the square of half that sum, so the preliminary product cutoff cannot hide a rejection.

For other tuples I tried deleting a vertex from each distinct size. Deleting from size 2 leaves a cone over the tuple with that part removed. Its base is decided by the dimension-1 rule, the previous dimension's rigid set or an explicit large bipartition. Other deletions use smaller $N$. If no deletion works, a merge uses smaller $k$ at fixed $N$. A table lookup can certify rigidity only by membership in the already proved rigid set. Each remaining base requires full primal rank modulo **both** primes at integer sample 100. The literal formula, testing every pair, is compared only after the independent decision. This avoids using the formula to choose witness signs.

| $d$ | Delete from 2 and cone | Other deletion | Merge | Bases | P | Tight Q | Other split |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 0 | 0 | 1 | 0 | 0 | 0 |
| 3 | 4 | 4 | 0 | 1 | 0 | 0 | 0 |
| 4 | 47 | 26 | 0 | 2 | 3 | 0 | 0 |
| 5 | 305 | 181 | 0 | 5 | 12 | 0 | 0 |
| 6 | 1,787 | 910 | 0 | 11 | 36 | 0 | 0 |
| 7 | 9,775 | 4,504 | 0 | 20 | 87 | 0 | 0 |
| 8 | 52,485 | 21,542 | 1 | 36 | 190 | 1 | 0 |
| **2–8** | **64,404** | **27,167** | **1** | **76** | **328** | **1** | **0** |
| 9 | 280,302 | 103,830 | 3 | 57 | 379 | 1 | 3 |

There are 91,572 predecessor proofs through 8. Exactly one needs merging after exhausting deletions, $(8,7,2,2)\leftarrow(8,7,4)$. The full lists of bases and flexible tuples are in the checker output. Reordering these lists by the submitted convention and recording first-attempt indices of zero yields the same digest as the verifier. The digest covers the per-dimension counts, flexible tuples and indexed bases. It does not encode a parent for each predecessor proof.

I tested 20 additional deterministically sampled rigid tuples through dimension 8, three more at 9, and both sharp boundaries and the exceptional merge directly. For $2\le d\le8$, 270 small cases agreed with completeness, 1,229 two-part tests agreed with Jung–Lew through $N=h+2$, and all 63,966 Maxwell-admissible no-singleton tuples at $N=h,h+1,h+2$ admitted the explicit greedy split.

| Rigid witness | Direct result |
|---|---|
| $K_{d+1,\binom{d+1}{2}}$, $d=2,\ldots,8$ | Rational ranks $9,24,50,90,147,224,324$, exactly the edge counts. At $d=9$, $K_{10,45}$ attains 450 over both fields. |
| $K_{2,2,2}$, $d=2,3$ | Rational ranks 9 and 12, with 3 and 0 stresses respectively. |
| $K_{8,7,2,2}$, $d=8$ | 120 edges, rank 116, right nullity 36, left nullity 4. |
| $K_{8,7,4}$, $d=8$ | 116 edges, rank 116, right nullity 36, left nullity 0. |

### All dimension-9 exceptions after singleton reduction

The extra window calculation certifies every tuple at $d'=9$. Exactly four pass Maxwell and pairs yet fail rigidity. All admit a split at the largest part. Each has a positive triple excess in O equal to the indicated deficit.

| Parts | $N$ | Edges | Target | Surplus | $F$ | Rational rank | Right / left nullities | Deficit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 12,6,5 | 23 | 162 | 162 | 0 | 2 | 160 | 47 / 2 | 2 |
| 13,6,5 | 24 | 173 | 171 | 2 | 3 | 170 | 46 / 3 | 1 |
| 14,7,4 | 25 | 182 | 180 | 2 | 4 | 178 | 47 / 4 | 2 |
| 15,7,4 | 26 | 193 | 189 | 4 | 5 | 188 | 46 / 5 | 1 |

The first is unique among the tight reduced examples. The other three are outside Q's tightness hypothesis. For the raw dimension-9 question, **$K_{10,6,4,1}$ on 21 vertices** is smaller. Its pair tests pass and its exact rank is 143 against 144. Coning preserves the dimension-8 failure and Theorem B already excludes this graph after reduction. With two or more singleton removals the reduced dimension is at most 7, so there is no further inherited exception under the size and Maxwell guards.

## 5. An additional limit of the proposed obstructions

**P, O and Q as written are jointly insufficient.** This answers a question the submission leaves open. It does not conflict with Theorems A or B.

Take $d=13$ and $t=(17,7,4,4)$. Then $N=32<105=h(13)$, $m=18$, $c=169<171$, $|E|=327$ and $B=325$. The pair $(17,7)$ has $\delta=5$ and sum $24\ge21$. Each $(17,4)$ has $\delta=2$ and sum $21\ge6$. The other pairs are inactive. Q requires tightness and does not apply.

For O the largest row count minus the bound for subsets of sizes 1, 2 and 3 is respectively $-4,-3,-1$. In detail, for triples $(17,7,4)$, $(17,4,4)$ and $(7,4,4)$ the excesses are $-1,-13,-15$. For example $(17,7,4)$ gives $136+21+6=163$ rows and upper bound $153+28+10-21-6=164$. No permitted subset certifies dependence.

The $17+15$ split yields at least $(17-14)(15-14)=3$ independent stresses by Section 3, exceeding the surplus 2. Thus the rank is at most 324. The [supplemental computation](review/receipts/supplement.plain.out) attains 324 over $\mathbb Q$ and both fields, giving right nullity 92 and left nullity 3. The generic deficit is exactly one. An immediate strengthening of Q would reject whenever the product $F$ for **any** whole-part split with both sides at least $d+2$ exceeds the surplus. I make no claim of sufficiency for that strengthened test.

## 6. Prior art and Law-4 assessment

I checked the nine supplied text files. I also checked the two missing 1984 articles against their original publications and the stated prime-test bound against its source. The novelty assessment is limited to this comparison. I did not use any competing submission or unpublished issue argument and cannot certify priority or its publication status.

| Source and local lines | Finding |
|---|---|
| `jung_lew.txt` 179–186, 1835–1848, 1907–1911 | Theorem 1.3 gives the inclusive iff for sides at least 2, credits Whiteley and independently Raymond following Bolker–Roth. The authors qualify the open question about $k\ge3$ by their knowledge. Their quantitative Conjecture 7.1 is a separate problem. |
| `bolker_roth_1980.txt` 112–162, 400–424, 501–507, 639–676 | **Theorem 1 already supplies the split stress.** A complete bipartite subgraph on the two unions supports it and adding within-union edges extends it by zero. Theorem 10's $Q(C)$ consists of quadrics on the affine span of the relevant original points. Prop. 1 uses bilinear conditions on distinct Gale rows. In general even the vanishing of the corresponding form on each individual Gale vector is not required. Report line 252 conflates these spaces. |
| `arxiv_1011.3208.txt` 65–69, 178–191, 364–394, 431–432 | Sun–Ye supports the rank and local coning uses within the stated hypotheses. Their balanced-join criterion, Prop. 5.3, also directly detects Q by row count. With sides $A,B_0\ge d+1$ their quadric rigidity matrix has $N+\lvert E\rvert-AB_0$ rows versus $\binom{d+2}2$ columns. The difference of columns minus rows equals $F-s$. For $K_{10,6,4}$ that is **45 columns and 44 rows**. Thus the mechanism and the flexibility of this graph are immediate applications of older results. The Maxwell-plus-pairs comparison and uniqueness still require work. |
| `arxiv_2105.01389.txt` 12–13, 240–247 | Connelly–Gortler–Theran prove global sufficiency with the extra vertex. Their Theorem 4.1 uses the two separate side Gale duals and a lifted Veronese configuration under full span on both sides. This is different from a single joint Gale configuration with off-diagonal equations. |
| `jordan_egresqp_22_02.txt` 26–41 | Jordán gives the global iff on at least three vertices, explicitly excluding the $K_{1,1}$ issue. Theorem 1.2 separately restates the local iff. |
| `arxiv_0909.3802.txt` 808ff., 882–919 | Carlini–Catalisano–Geramita give the generic degree-two dimension, with Theorem 3.2 for disjoint spaces and 4.2 in the intersecting regime. The annihilator of the sum of full symmetric squares is the quadratic ideal of the union by polarization. O bounds that sum and tests a smaller off-diagonal span. Generic independent vectors in one part of size $a\le m$ yield $\binom a2$ independent off-diagonal rows versus $D(a)$ dimensions. For the dimension-8 example the projective weights are $(9,5,3)$ in $\mathbb P^{10}$, and 4.2(iii) gives $66-86+15+6=1$ quadric. This supports the obstruction. It alone does not furnish the off-diagonal classification. |
| `arxiv_2311.14451.txt` 101, 196–211 | Krivelevich–Lew–Michaeli give a sufficient rigid-partition theorem. They also state the full bipartite threshold and prove sufficiency via Corollary 1.5 and Proposition 1.6. No competing multipartite classification found. |
| `arxiv_2511.00298.txt` 222–246, 599–605 | Garamvölgyi–Jackson–Jordán–Villányi explicitly relate ordinary $d$-rigidity to $(d+1)$-completability after adding all loops. They discuss $K_{m,m,d-2}$ and $K_{m,m,d-1}$ as tripartite examples for other matroids using coning. This refutes the blanket “only Jung–Lew” inventory statement. The examples do not give a competing bar-joint classification. |
| `whiteley_1984.txt` 1–10, 570–576 and PDF metadata | The 15-page PDF is Subhashis Nag's article with issue contents. The Whiteley entry on the contents page is the only relevant line. No Raymond text or original coning article is in the snapshot. |

[Raymond, Structural Topology 10, Theorem 5](https://www-iri.upc.es/people/ros/StructuralTopology/WholeIssues/st10-ocr.pdf#page=61) explicitly gives the sufficient whole-part bipartition and its spanning-subgraph proof. It is a one-way result. [Whiteley, Pacific Journal of Mathematics 110, Theorem 1](https://msp.org/pjm/1984/110-1/pjm-v110-n1-p22-s.pdf#page=5) gives geometric infinitesimal-motion criteria for sides at least 2 and $d>1$. The generic numerical iff is directly available in Jung–Lew. Use that attribution for the iff and avoid assigning the full general-dimensional result solely to Bolker–Roth.

**Recommended tags.** Keep N0 for Prop. 1, G, R0–R3, Raymond's merging and the underlying stress in Q. The R4 threshold argument and P are elementary consequences. Allow at most provisional, narrowly scoped credit for the multipartite formulations of P, O and Q, the explicit cutoff and finite reduction, the exceptional lists with the pair comparison, Theorem B and Prop. S. The external originals confirm the old ingredients. Nothing checked here establishes global novelty. The exact assertion that the claimant's argument is unpublished cannot be inferred from this corpus.

## 7. Code review and reproduction receipts

### Reading the submitted implementations

- **Verifier.** Lines 48–99 implement the primality test and modular elimination. The first 13 prime bases have smallest simultaneous strong pseudoprime $3317044064679887385961981$ by [Sorenson–Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2). The stated strict cutoff is safe. My checker additionally verifies both Mersenne primes by Lucas–Lehmer. Lines 102–156, 174–226 use Fraction arithmetic and the correct diagonal and off-diagonal coefficient conventions. I confirmed all eight exact identity comparisons, with ranks $12,9,16,15,21,26,27,22$ in printed order.
- **Verifier coverage.** Lines 230–262 initialize the overlap penalty to zero and include both pair and triple intersections. Lines 266–345 generate all nonincreasing partitions, guard small cases before Maxwell, and use the separate formula. Lines 375–426 process smaller total and then fewer parts first, try predecessors, O, then up to three modular witnesses. Failure flags persist to a nonzero exit even though a tentative status is stored. The full singleton-inclusive comparison spans 568,623 cases within the stated cutoffs. Lines 428–453 include the bipartite boundaries and four larger triples. The supplied default and mutant baseline paths use 8 and 6. See N8 for the optional lower limit.
- **Recheck.** Lines 60–137 use a separate ascending partition recursion and primal pivot elimination. Lines 140–186 handle the formula and lookups. Lines 189–280 test the bilinear identity on auxiliary vectors and enumerate splits at minimum size 2. Lines 298–335 test 2,702 candidate pairs for the implication from bipartite rigidity to Maxwell, five sharp primal boundaries and the split list. Lines 337–387 use the formula to select the proof route. Each negative still requires P or Q, each positive an earlier proved status or a full-rank minor. The two submitted scripts have different implementations and no cross-imports. Historical authorship independence is not established by inspection.
- **Mutation harness.** Lines 21–52 define 19 verifier and 11 recheck mutations. Lines 55–98 check a unique textual hit, use a private temporary directory, and require return code 1 plus an explicit failure marker for a kill. The two baselines each pass at 6 and 8. The outer harness runs under all requested modes. It always invokes its children with `-I -B`. Some mutations are killed by regression counts or digests. Mutation coverage alone is no proof of completeness.

### Fresh 3× R4 receipts

CPython 3.14.8 on CPU, with `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, and `TMPDIR` under this audit. Order in all triples is **`-I -B`, `-I -O -B`, `-I -B -W error`**. The submitted processes ran with the read-only snapshot as their current directory. All three outputs per program were compared as raw bytes. AST counts are for `ast.Assert` nodes and float constants respectively. All true divisions in the four requested files have Fraction operands, at verifier lines 120 and 141, recheck line 208 and referee line 190.

| Program and detailed receipt | RC | Stderr bytes | Stdout bytes each | Identical | AST counts | Wall ms |
|---|---|---|---:|---|---|---|
| [verify_jung_lew_3657.py](review/receipts/verify_jung_lew_3657.json) | 0/0/0 | 0/0/0 | 3,774 | yes | 0/0 | 20977 / 20845 / 21664 |
| [independent_recheck.py](review/receipts/independent_recheck.json) | 0/0/0 | 0/0/0 | 1,293 | yes | 0/0 | 11621 / 11810 / 16119 |
| [mutate_jung_lew_3657.py](review/receipts/mutate_jung_lew_3657.json) | 0/0/0 | 0/0/0 | 1,341 | yes | 0/0 | 87724 / 86779 / 87621 |
| [referee_recheck.py](review/receipts/referee_recheck.json) | 0/0/0 | 0/0/0 | 18,874 | yes | 0/0 | 126288 / 126926 / 127323 |
| [supplement.py, additional](review/receipts/supplement.json) | 0/0/0 | 0/0/0 | 56,717 | yes | 0/0 | 13905 / 13817 / 13820 |

| Program | Source SHA-256 measured | Stdout SHA-256 in each mode |
|---|---|---|
| Verifier | `b3f590ddd925ac404a1ea31457bac0f89646d7984d04d857398b88b93095a425` | `f207f083f0d79c87bc5698f4c8443ac6d094b4febed33625c79da6db103b70b4` |
| Recheck | `fa5ca696d3642cff2fa6a870f5067e2766ade22fd97765b688c4913eb6f033af` | `edf48501cc2b00307853ef7817498a2dc663f8d43bebe88de3ef30f8981c64bf` |
| Mutation | `95f26bd914ab71c83d5193e8ce7f8732f89903d7e9d62c96e5a7b9ac99550422` | `5a2ba6f9eb39c391c6697e2a6653d914962116f348ce057233d92d37c8afa6e2` |
| Referee | `a8d92c5f3f23bb64e1555a7db0c17351c41d5b818643b051db3b72007e8b9af6` | `d23f3fd62d3062c320eabbfd3e2629fe4b3a9e15de1f87032a7c3dbebb3e62c2` |
| Supplement | `334ab3e6593246089146c7663a0e93b12a089e76879c164dc5bef89d84e39482` | `1d244f3d0b1da3c2ba8581a4021dbbbec83e011f9e6529de81ad3978fb9168a0` |

The reported verifier source hash is `2639d3ce25a3f38fe3988ffceeee01009f0e8fe3bab3e5781561835823f05e42`. All three submitted stdout hashes and the other two source hashes match the prior record.

- [Verifier stdout](review/receipts/verify_jung_lew_3657.plain.out) gives 1,347 checks, zero failures, RESULT PASS. The classification digest is `29d85b318fe870486abf336b8829177c7d3967f50f12c9dea004d4602fd83703`.
- [Recheck stdout](review/receipts/independent_recheck.plain.out) gives 3,803 checks, zero problems, 76 window witnesses, RECHECK PASS.
- [Mutation stdout](review/receipts/mutate_jung_lew_3657.plain.out) gives 30/30 killed, zero survivors, zero crashes, MUTATION PASS.
- [Referee stdout](review/receipts/referee_recheck.plain.out) gives REFEREE PASS for the required windows, the additional dimension-9 window and the rank checks. [Supplement stdout](review/receipts/supplement.plain.out) reproduces the classification digest and contains 12 explicit frameworks.

From the audit directory the [parity runner](review/run_parity.py) reproduces the four requested programs. It preserves all streams and JSON details under `review/receipts/`. The supplement reads the resulting plain referee output.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$PWD/review/tmp"
mkdir -p "$TMPDIR"
python3 -I -B review/run_parity.py
python3 -I -B review/supplement.py > review/receipts/supplement.plain.out
```

**Final recommendation.** Accept the partial classification after the corrections above. The independent rank and coverage arguments survive the source-hash discrepancy. Do not certify the original manifest or broad novelty language on this evidence.

