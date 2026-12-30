# Door 5 · Axiomatic shtuka-first constructions
**LPI-425 · 29 December 2026 · Finite models over exact rationals**

The compact, left-constant dilation condition with prescribed modifications is equivalent to a finite path of flags. Its possible **types** are governed by integer matching. Across the nine requested cases, 31,334 of 24,418,543 tuples with entries from −2 through 2 work. Another 4,392 meet even the positive-prefix Hermitian Horn conditions and still fail.

For metric recovery, the effective ingredient is a rational linear system for the inverse optimal metric. In 20 determinant-one scrambles the volume-calibrated Gram error was zero. Independent tensor actions preserved the optimum. Paired actions and a nonsemisimple example expose two ways tensor compatibility can fail. In 1,024 steps the reversible model used 3,840 scalar operations with zero prefix drift. Its matched gauge control used the same count and reached a peak Gram error of 2,136.

| Claim | Verdict | Scope |
|---|---|---|
| Dilation condition ↔ actual finite flag paths | **PASS** | All ranks, finite ordered legs, given dense subgroup |
| Sharp feasibility and rational witnesses | **PASS** | Any integer sizes, explicit two-, three- and four-leg tests |
| One convex polytope or Horn sufficiency | **COUNTEREXAMPLE** | Already rank 2, three legs |
| Typed 2D crossings force flatness or a braid law | **COUNTEREXAMPLE** | Extra transport relations suffice |
| Polynomial exact LogDet minimization | **PASS** | Rational isometric-generator model with rational positive prior |
| Uniqueness alone forces tensor compatibility or polarity | **COUNTEREXAMPLE** | Preservation of admissibility is necessary |
| Recovery of a hidden frame | **PASS** up to gauge under stated calibration | **COUNTEREXAMPLE** without identifiability |
| Zero drift for all products of the certified gates | **PASS** | Isometries in a common metric, exact arithmetic |
| Implication between the two source theories, or AI performance from the axioms | **LAW5_NO_FORCED_BRIDGE** | The joint layer is a design choice |

## Provenance and minimal interface

I use the [PI transcription](../PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md), the [source and scope report](../SHTUKACONDITION_AND_SCHOLZE_MO_REPORT.md), the raw definitions below, and the completed [Door 4 report](../door4_extremal_rigidity/DOOR4_EXTREMAL_RIGIDITY_REPORT.md). Door 4 already gives the integer-walk criterion, the incidence strata, the two-dimensional spectral obstruction and the preservation principle. Here the new checks include an independent two-sided matching algorithm, a full small-rank Horn comparison, orbit testing, 2D crossings, the linear inverse-metric solver, literal lattice tests, deployment arithmetic and a proof of constancy from small dilations in Lean.

The two inputs live in different namespaces. [`ShtukaCondition`](../raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean#L221) concerns one map on positive scales. [`ShtukaOf`](../raw_shtuka_src/Motives_Statement_RepresentationHasShtuka.lean#L30) quantifies over indexed families. Its `short` concerns bounded **vectors** in an algebra, and `unique` gives **generic sameness at admissible truncations**. The `frobenius` and `algebra` fields contain additional requirements. The [internal definitions](../raw_shtuka_src/Motives_Shtuka_Defs.lean) also have separate conditions for transport and operations. No arithmetic theorem, transfer from generic to local equality, or identification with another proposed shtuka is assumed here.

The finite replacement takes an observable space \(X\), predicates \(L,S\) for low and short, and a witness \(z\) such that
\[
L(z)\land S(z),\qquad L(x)\land S(x)\Rightarrow x=z.
\]
One can take \(X\) to be a quotient if the predicates and operations descend. In a minimization model \(S\) means feasible, \(L\) means height at most the optimal value. Computing this threshold or a certificate is separate work. In the metric model I replace vector shortness by operator shortness. The passage to this finite problem is a definition.

For a map \(f:X\to X'\), the sharp condition is
\[
 f(z)=z'\ \Longleftrightarrow\ L'(f(z))\land S'(f(z)).
\]
It follows by substitution in both directions. Preservation on the feasible low set implies equivariance, fixedness under an automorphism, or self-duality under a polarity. Substitute \(f(z)=z_1\otimes z_2\) in the target criterion for the tensor statement. Neither a runtime nor preservation follows from uniqueness. The extra structure below makes each positive result effective.

## 5A · Classification, moduli and exact obstructions

[`verify_shtukacondition_moduli.py`](verify_shtukacondition_moduli.py) · [census output](evidence/5A.plain.txt) · [catalogue](evidence/leg_catalog.jsonl)

### From dilation windows to a bijection

Start at [`Defs.lean` lines 221–235](../raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean#L221). The structure ends at line 230. Fix \(\mathcal T\), \(a_1<\cdots<a_m\), and the prescribed nontrivial multisets. Write
\[
 b(x)=\#\{i:a_i<x\}.
\]
The strict inequality is essential. At the leg itself one sees the old state. For all sufficiently small allowed \(t>1\), the unchanged case of `modification` says \(T(x/t)=T(x)\) whenever \(b(x/t)=b(x)\). Each hit has the prescribed position.

**Constancy.** Suppose \(x>y\) and \(b(x)=b(y)\). Choose \(v<y\) in the interval of left constancy at \(y\) with \(v\) above all legs strictly below \(y\). Density gives \(1<t<\min(1+\varepsilon,y/v)\) in the subgroup. Take the first \(k\) with \(x/t^k\le y\). Then \(v<y/t<x/t^k\le y\). Every step remains in the band, so unchanged propagation and left constancy give \(T(x)=T(x/t^k)=T(y)\). If there are no legs the argument gives global constancy. Compactness makes the two exterior states zero.

**Edges.** Shrink the allowed dilation range further so \(t a_i<a_{i+1}\) for every adjacent pair. Test the hit at \(x=t a_i\). Its preimage is the leg itself. Hence the states \(P_k\) on bands \(b=k\) satisfy
\[
 P_0=P_m=0,\qquad \operatorname{pos}(P_{i-1},P_i)=\lambda_i.
\]
Conversely define \(T(x)=P_{b(x)}\). It is left constant, zero off the compact span of the legs, and the same gap bound ensures that the half-open step \([x/t,x)\) contains either no leg or exactly the stated leg. This proves every required window equality for every permitted small dilation. The two assignments are inverse on **actual flags**, before quotienting by a common change of basis. For \(m=0\) there is one zero map, and \(m=1\) cannot have a nontrivial type.

Only an accumulation of admissible dilations at 1 from above is used. If they are absent the window quantifier may be vacuous. Left regularity matters. For \(\mathcal T=\mathbb Q_{>0}\) take a rank-two line bar on \((1,2]\), choosing one line on rational scales and a different line on irrational scales. Rational dilation preserves the choice away from the two windows and both choices have identical boundary types. This is not constant on the band. Without compactness the two exterior states need not be zero. Nonzero types remove silent subdivisions.

### The exact feasibility set

Use the [jet and intersection definitions](../raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean#L14), including `c` and [`d,m,pos`](../raw_shtuka_src/Results_Clauses_Shtukas_Defs.lean#L60). Put \(V_{ij}=P^i\cap Q^j\). The diamond difference \(m_{ij}\) equals the dimension of
\[
 V_{ij}/(V_{i+1,j}+V_{i,j+1})
\]
because the two summands intersect in \(V_{i+1,j+1}\). Choose lifts of bases of these quotients. Descending induction shows that the lifts at all indices \((k,l)\ge(i,j)\) span \(V_{ij}\). Their count telescopes to \(\dim V_{ij}\), so they form a basis. The row and column marginals are the numbers of basis vectors of each respective depth. In particular `toNat` loses nothing, the position has cardinality \(n\), and a zero position forces equal filtrations.

Writing \(c(P)=\sum_{j\ge1}\dim P^j\) and \(\mathrm{wt}(\lambda)=\sum_{u\in\lambda}u\), one obtains
\[
 \mathrm{wt}(\operatorname{pos}(P,Q))=\sum_{ij}(j-i)m_{ij}=c(Q)-c(P).
\]
This weight is the source's `typeDeg`, distinct from the integrated `BandFunction.wt`. All prefix sums are nonnegative, and the final sum is zero.

**Sharp matching theorem.** Sort each nonzero row \(\lambda_r\) increasingly. The necessary and sufficient condition is a choice of permutations \(\sigma_r\in S_n\), with \(\sigma_1=1\), for which
\[
 d_{kj}=\sum_{r=1}^k\lambda_{r,\sigma_r(j)}\ge0\quad(k<m),\qquad
 d_{mj}=0\quad(1\le j\le n).
\]
Necessity follows by tracking depth labels. The simultaneous basis for each adjacent pair gives a matching of old depths to new ones. At a shared vertex match the two copies of its depth multiset by any depth-preserving bijection. This glues the numerical labels without demanding a common basis for the original flags. Conversely the coordinate flags \(P_k^s=\operatorname{span}\{e_j:d_{kj}\ge s\}\) realize every such matching over \(\mathbb Q\). Thus no larger field can repair a failed matching.

This is an explicit **union of rational polyhedral cones** intersected with the sorted integer chamber, deleting zero rows. With a box cutoff the closed pieces are polytopes before those deletions. For a given \((n,m)\) there are at most \((n!)^{m-1}\) labelled pieces, including repeats. The following smaller tests specify membership without a cutoff. Define \(-A\) to include re-sorting and let
\[
 D(A,B)=\{\operatorname{sort}(A+\sigma B):\sigma\in S_n,\ A+\sigma B\ge0\}.
\]
First require \(A=\lambda_1\ge0,\ E=-\lambda_m\ge0\) and total weight zero.

| Legs | Exact remaining test | Maximum permutations per half at ranks 2, 3, 4 |
|---|---|---|
| 2 | \(A=E\) | 1, 1, 1 |
| 3 | \(E\in D(A,\lambda_2)\) | 2, 6, 24 |
| 4 | \(D(A,\lambda_2)\cap D(E,-\lambda_3)\ne\varnothing\) | 2, 6, 24 |

Store each half's start reordered alongside the sorted target. Equal middle profiles then splice into a labelled witness even with ties. For more legs `meet` has a labelled exhaustive fallback. No polynomial claim in unbounded rank or leg count is used.

### Moduli beyond a yes/no decision

The full space on fixed \(D\) is the finite disjoint union over compatible sequences of joint tables, with the endpoint profiles concentrated at depth zero. The possible depths at each step are bounded by the prefix weight. For a chosen table impose exactly its intersection ranks on the two flags. Such rank equalities are locally closed conditions. Each successive fiber for a fixed old flag is \(G_P/(G_P\cap G_Q)\) with \(G_P\) the stabilizer of \(P\). Transitivity follows by carrying one simultaneous basis to another. This construction retains nonsplit chains.

For a common basis quotient, `same_orbit` decides equivalence of two supplied rational chains. Check dimensions and solve \(x X y^{\mathsf T}=0\) for rows \(x\) in each source level and \(y\) annihilating the corresponding target level. For a basis \(X_i\) of the solution space, expand \(\det(\sum z_iX_i)\) by exact coefficients. It is nonzero as a polynomial iff some rational choice is invertible, since \(\mathbb Q\) is infinite. Equal dimensions then give equality of the transported flags. This small-rank algorithm need not be cheap in growing rank.

For labels \((0,1),(-1,1),(-1,1),(-1,0)\) the coordinate witness revisits its first line. The chain of lines spanned by \((1,0),(0,1),(1,2/3)\) has the same labels and three distinct lines. The orbit test separates them and accepts cyclic reordering of the three distinct lines. The direct rank calculation also checks the dilation clauses at all walls and one sample in each open cell for three rational dilations, 51 probes in all.

### Exact Horn comparison and census

Use descending spectra within this paragraph. For \(A+B=C\) Hermitian, impose trace equality and
\[
 \sum_{k\in K} C_k\le\sum_{i\in I} A_i+\sum_{j\in J}B_j .
\]
The indices in `horn_indices` implement the recursive Horn sets of [William Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, section 1, Theorem 1](https://arxiv.org/pdf/math/9908012#page=5). With zero-based indices and \(|I|=|J|=|K|=r<n\), require \(\sum I+\sum J-\sum K=r(r-1)/2\), and for every recursively admitted triple \((F,G,H)\) of size \(p<r\) in rank \(r\), require \(\sum I_F+\sum J_G-\sum K_H\le p(p-1)/2\). Counts by subset size are \(3\), \(6+6\), \(10+21+10\) at ranks 2, 3, 4. This theorem is used for the Hermitian comparator only. The flag theorem follows from the diamond argument.

Use the stronger relaxation requiring all partial sums to be positive semidefinite. With two legs use the exact endpoint test. With three, apply Horn to \((A,\lambda_2,E)\). With four, find a decreasing nonnegative spectrum \(d\) satisfying both triples \((A,\lambda_2,d)\) and \((E,-\lambda_3,d)\). The two Hermitian partial sums can be identified by unitary conjugation since they have the same spectrum. Reversing and negating the second half then closes the polygon, with the third partial sum having spectrum \(E\). The rational feasibility problem in \(d\) is solved by integer Fourier–Motzkin elimination and rational back-substitution. When an exact path is already available, its sorted middle depths are checked against every row directly. A feasible real Hermitian spectrum test makes no claim about rational entries of Hermitian realizations.

Every matching gives diagonal Hermitian steps, so a Horn violation certifies impossibility. The reverse implication fails. With \((0,2),(-1,1),(-2,0)\), the only legal middle profile after step two is \((1,1)\), while closure demands \((0,2)\). The three-leg Horn check accepts. For a direct certificate take the first Hermitian step to be diagonal with entries 2 and 0 and the second to have diagonal entries −1/2 and 1/2 with off-diagonal squared magnitude 3/4. The second has trace 0 and determinant −1. The sum has trace 2 and determinant 0, so it is positive semidefinite with the required spectrum. Negate the sum to close. More strongly, fix the ends \((0,4)\) and \((-5,-1)\). The middle rows \((1,1)\) and \((-3,5)\) work, but their integer midpoint \((-1,3)\) fails. The depth 4 cannot become 1 or 5. To lift this example to rank 3 or 4, add zeros to the first leg, ones to the middle and negative ones to the last. For four legs insert the all-ones row before the last and subtract one from every entry of the last row. These preserve the two witnesses and the failure. All six midpoints pass the Horn test. Thus even the integer points of a single convex region cannot classify these cases.

**Catalogue definition.** Each row is a nonzero multiset of length \(n\) with entries in \([-2,2]\), including repeated entries. There are \(\binom{n+4}{4}-1\) choices. Ordered tuples are counted once, including impossible ones. The four outcome columns partition the total from left to right.

| \(n\) | \(m\) | Total | Wrong endpoint sign or trace | Further Horn rejection | Horn passes, jet impossible | Jet possible |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 196 | 189 | 2 | 0 | 5 |
| 2 | 3 | 2,744 | 2,696 | 18 | 1 | 29 |
| 2 | 4 | 38,416 | 37,876 | 189 | 22 | 329 |
| 3 | 2 | 1,156 | 1,141 | 6 | 0 | 9 |
| 3 | 3 | 39,304 | 39,010 | 150 | 8 | 136 |
| 3 | 4 | 1,336,336 | 1,328,394 | 3,742 | 426 | 3,774 |
| 4 | 2 | 4,761 | 4,733 | 14 | 0 | 14 |
| 4 | 3 | 328,509 | 327,335 | 694 | 37 | 443 |
| 4 | 4 | 22,667,121 | 22,602,641 | 33,987 | 3,898 | 26,595 |
| **All** | | **24,418,543** | **24,344,015** | **38,802** | **4,392** | **31,334** |

Sign and trace failures are counted by complement using a bucket for the required final weight. The [JSONL catalogue](evidence/leg_catalog.jsonl) lists every one of the 74,528 remaining tuples as `[legs, status, path]`. `YES` includes a full coordinate witness. `GAP` and `HORN_NO` are impossible, respectively after passing or failing the spectral comparator. Within the box, any valid tuple absent after sorting its rows fails sign or trace. An independent oracle enumerates scalar nonnegative closed walks in the box and takes unordered collections of \(n\) walks. Its entire row-sorted image agrees with the set of `YES` tuples in every cell. Every stored path also passes direct increment and endpoint checks.

### Two positive scales

Use a finite rectangular grid of cuts, separately left constant values, compact support, and the same small dilation law along each axis with labels allowed to depend on the transverse band. Allow zero change on absent segments. Applying the one-axis proof on horizontal and vertical slices makes the map constant on each half-open rectangle. Conversely such a grid with the stated edge types and zero exterior bands gives a compact solution. Nonzero full infinite vertical or horizontal walls with types fixed along the entire wall would contradict compact support.

For deterministic updates \(X_{ij},Y_{ij}\) out of cell \((i,j)\), equality of the two transports
\[
 Y_{i+1,j}X_{ij}=X_{i,j+1}Y_{ij}
\]
on the reachable states is necessary and sufficient for independence of monotone paths. Any two words in right and up steps of given counts differ by adjacent interchanges. For invertible maps with full operator equality this also handles backtracking on a rectangular grid. In a split basis the corresponding test for additive depth increments is equality of vector sums around each square, with nonnegative integrated depths and the required boundary data. For proposed multiset labels in the split model one can enumerate the finite permutations on each edge and apply this test. It need not classify nonsplit grids.

* **PASS.** The 5-by-5 cell example has zero exterior. In the inner three-by-three box the depths are \((1_{i=2},1_{j=2})\). All 16 squares commute, including six with both outgoing changes active. The code verifies the edge positions by intersection ranks.
* **COUNTEREXAMPLE.** From zero take initial labels \((0,2)\) and \((1,1)\), then \((-1,1)\) on either continuation. Both routes have total weight 2. One demands profile \((1,1)\), the other \((0,2)\). No terminal flag works.
* **COUNTEREXAMPLE.** Apply the two shears \(A=I+E_{12},B=I+E_{21}\) in opposite orders to the line \((1,1)\). Every edge has position \((-1,1)\), but \(AB\) and \(BA\) give distinct lines \((3,2)\) and \((2,3)\). Even all edge types together do not force equality of actual transports.
* **PASS with an added rule.** For invertible transport labels choose \(R(a,b)=(aba^{-1},a)\). It preserves the word product. Both braid words \(R_{12}R_{23}R_{12}\) and \(R_{23}R_{12}R_{23}\) give \((abcb^{-1}a^{-1},aba^{-1},a)\). The implementation checks all 125 triples from \(I,A,B,A^{-1},B^{-1}\). The replacement \((ab,a)\) fails the braid test on \((A,B,A)\). The product convention here is a left-to-right word. With column actions one writes the latest step on the left. The braid rule relabels transports and requires a new check of any prescribed filtration types.

## 5B · Effective low, short and unique

[`verify_axiomatic_shtuka_algo.py`](verify_axiomatic_shtuka_algo.py) · [exact results](evidence/5B.plain.txt) · [shared rational kernel](exact.py)

### A polynomial algorithm for rational isometry data

Let \(F_1,\ldots,F_s\) be rational invertible matrices and \(R\succ0\) a rational symmetric prior. Use the short constraints \(F_i^{\mathsf T} H F_i=H\) on \(H\succ0\). These express bidirectional norm bounds by 1. For finite-order generators even the one-sided bound implies equality, by iterating it around a period. Minimize the LogDet divergence
\[
 h_R(H)=\operatorname{tr}(RH)-\log\det(RH)-n.
\]
It is the divergence from \(R^{-1}\). Neither logarithms nor square roots enter the optimizer computation. The following proof covers any common isometry metric, including infinite groups with this property.

1. Solve the homogeneous linear fixed-form equations on symmetric matrices. Call the solution space \(V\). Its basis supplies all invariant quadratic forms. On \(V\cap\{H\succ0\}\), \(h_R\) has positive second derivative \(\operatorname{tr}(H^{-1}XH^{-1}X)\) along nonzero symmetric \(X\). Its sublevels stay away from the singular boundary and infinity, by applying \(u-\log u-1\) to the eigenvalues of \(R^{1/2}HR^{1/2}\). Thus a nonempty domain has a unique optimum.
2. Put \(M=H^{-1}\). Stationarity and invariance become **linear** equations
\[
 F_i M F_i^{\mathsf T}=M,\qquad
 \operatorname{tr}(XM)=\operatorname{tr}(XR)\quad(X\text{ in a basis of }V).
\]
For uniqueness of this linear solution let \(D\) be the difference of two solutions and \(H_0\) any feasible positive form. Then \(H_0 D H_0\in V\), so \(\operatorname{tr}(H_0 D H_0 D)=0\). This is a squared Frobenius norm after conjugation by the positive square root, forcing \(D=0\).
3. Solve, check positive LDL pivots, invert and verify all generator equalities. Failure of the linear or positivity tests precludes a feasible positive metric by the preceding argument. Success proves optimality by stationarity and strict convexity. The input, solution and residuals are rational. With \(N=n(n+1)/2\) unknowns the two solves use \(O((s+1)N)\) equations each. Standard rational elimination has polynomial bit complexity by clearing denominators and bounding minors. A dense arithmetic upper bound for the two reductions is \(O((s+1)N^3)\). This bound excludes full group enumeration, used only as a small-instance cross-check.

For a finite group an independent formula is \(M=|G|^{-1}\sum_{g\in G}gRg^{\mathsf T}\). It satisfies both displayed equations. Under \(F'_i=gF_i g^{-1}\), transporting \(R'=gRg^{\mathsf T}\) gives \(H'=g^{-\mathsf T}H g^{-1}\) by substitution. A fixed identity prior in arbitrary new coordinates need not transform this way. The experiments separate transported-prior equivariance from blind recovery.

### Tensor compatibility and its failure modes

For the **external** actions \(F_i\otimes I,I\otimes G_j\) and prior \(R_1\otimes R_2\), \(M_1\otimes M_2\) is dual invariant. To see the trace equations, hold a jointly invariant symmetric test \(X\) fixed. Contract its second factor against \(R_2\). The resulting symmetric first-factor test is invariant, so the pairing is unchanged on replacing \(R_1\) by \(M_1\). Now contract the first factor against \(M_1\) and replace \(R_2\) by \(M_2\). Hence every joint trace equation holds, even for a joint fixed space larger than the product of the symmetric fixed spaces. Inversion proves
\[
 H^*_{12}=H^*_1\otimes H^*_2 .
\]
The verifier solves the full joint problem independently on scrambled factors using identity priors.

| Pair | Product rank | Dimension of fixed symmetric forms | Max entrywise error |
|---|---:|---:|---:|
| \(S_3,A_4\) | 6 | 1 | 0 |
| \(S_4,S_3\) | 6 | 1 | 0 |
| \(Q_8,\mathrm{SL}_2(\mathbb F_3)\) | 16 | 10 | 0 |

**A literal lattice model.** Fix the seed \(\mathbb Z^n\). Require a full rational lattice \(Y\) containing the seed and stable under the generators. Minimize the enlargement index \([Y:\mathbb Z^n]\). For a finite action the unique optimum is \(Y^*=\sum_{g\in G}g\mathbb Z^n\), since every competitor contains it and proper enlargement increases the index. Starting with the seed, adjoin generator images and reduce by integral Euclidean operations after clearing denominators. Ascending iteration terminates inside the finite-index optimum. For independent actions the orbit sum of the tensor seed is the tensor product of the orbit sums by bilinearity. On scrambled \(S_3\) and \(\mathrm{SL}_2(\mathbb F_3)\) the factor indices are 2 and 2, and the rank-eight index is \(2^4 2^2=64\). Both basis conversions were integral, certifying equality of lattices. The polynomial bound above concerns the metric algorithm.

**COUNTEREXAMPLE with paired actions.** Take \(F=\left(\begin{smallmatrix}1&2\\0&-1\end{smallmatrix}\right)\), an involution. With identity prior and the single joint generator \(F\otimes F\), the joint optimal entry \(H_{11}\) is \(1/3\), versus \(1/4\) for \(H_F^*\otimes H_F^*\). The latter is short but misses the optimal height. Averaging the paired group correlates the two factors. This distinction persists for finite semisimple actions and a strictly convex height.

**COUNTEREXAMPLE with a nonsemisimple algebra and genuine external generators.** Let \(N=2E_{12}\), \(N^2=0\), generating the dual-number algebra with the identity. Use one-sided shortness \(N^{\mathsf T}HN\preceq H\), and the same strictly convex height in both dimensions,
\[
 \|H-I\|_F^2+(\operatorname{tr}(H-I))^2 .
\]
In the product impose both \(N\otimes I\) and \(I\otimes N\). Independent sign flips preserve feasibility and height. Averaging them removes all off-diagonal entries, so it suffices to minimize on positive diagonals. In rank two the constraint is \(x_2\ge4x_1\). In rank four it is \(x_2,x_3\ge4x_1,\ x_4\ge4x_2,4x_3\). Exact optima are
\[
 x^*=\tfrac5{14}(1,4),\qquad y^*=\tfrac{125}{914}(1,4,4,16).
\]
For a certificate let half the gradient have entries \(x_i-1+\sum_j(x_j-1)\). At the factor solution it is \((-4v,v)\) with \(v>0\). At the product solution it is \((u,v,v,z)\) with \(z>0,\ v+2z>0,\ u=-8(v+2z)\). These are nonnegative combinations of the active constraint gradients, with product multipliers \(v+2z,v+2z,z/2,z/2\). Strict convexity proves uniqueness. The feasible tensor starts at \(25/196\) and loses exactly \(680625/8778056\) in height. This example changes shortness and height explicitly. It isolates the failure of a deduction from the three abstract predicates.

The unipotent \(I+E_{12}\) gives another boundary. Invariance forces \(H_{11}=0\), so the bidirectional model has no positive witness. For the involution \(F\) above, ordinary inversion of its optimal form is not even invariant. Thus raw polarity is not automatic.

### Canonicalization and invariant discovery

Let \(B\) be the reference Gram matrix and \(F'_i=gF_i g^{-1}\) the input. The solver takes only the scrambled operators and the identity prior. If the symmetric fixed space is a positive ray, its answer is proportional to \(g^{-\mathsf T}B g^{-1}\). To recover the scale we supply the reference determinant and take \(|\det g|=1\) in this experiment. Multiply the raw answer by \((\det B/\det H)^{1/n}\). This is a separate volume calibration of the unique LogDet solution, equivalent to scaling the prior inversely. The code checks exact rational roots by integer powers. A general determinant calibration can require algebraic numbers.

Write the calibrated matrix as \(H_c=U^{\mathsf T}DU\) by rational LDL elimination with unit upper triangular \(U\). In real Euclidean coordinates a whitening frame is \(W=\sqrt{D}U\), retained symbolically. Then \((Wg)^{\mathsf T}Wg=B\), so \(Wg B^{-1/2}\) is orthogonal. The output operators therefore agree with those in a reference orthonormal frame up to a single orthogonal change. In the triangular tests \(D=B\) and the rational \(U\) alone undoes the scramble exactly. The dense tests verify the corresponding congruence without evaluating square roots. The rational pair \((D,U)\) is an exact frame description. A rational Euclidean whitening matrix need not exist, as \(\det B=3\) in the \(S_3\) example illustrates.

**Test data.** In dimension two take \(S_3\) generated by the order-three matrix \(\frac12\left(\begin{smallmatrix}-1&-3\\1&-1\end{smallmatrix}\right)\) and \(\operatorname{diag}(1,-1)\), with \(B=\operatorname{diag}(1,3)\). In dimension three use cyclic permutation and an even sign flip for \(A_4\), adjoining a transposition for \(S_4\). They permute the four sign vectors of coordinate product \(+1\) faithfully. In dimension four use left quaternion multiplication by \(i,j\) for \(Q_8\) and adjoin \((1+i+j+k)/2\) for \(\mathrm{SL}_2(\mathbb F_3)\). These last four models have \(B=I\). The closure sizes are 6, 24, 12, 8 and 24 in table order. The last identification is verified by mapping the quaternion units to anticommuting square roots of \(-I\) over \(\mathbb F_3\), checking determinants, distinct images and all 576 products. All metric calculations stay over \(\mathbb Q\).

Three deterministic unit upper triangular shears per group and one product of upper and lower shears give 20 trials. The upper entries at zero-based \(i<j\) are \(((s+2i+3j)\bmod5)-2\) for \(s=1,2,3\). The fourth scramble is \(g_1g_2^{\mathsf T}\). All five fixed symmetric spaces have dimension one. Each triangular test compares linear recovery to explicit group averaging, tests prior transport, and uses coordinate reversal of \(H_c\) as an incorrect metric of identical condition number. Another negative control conjugates one generator independently. In all five groups the first tested independent scramble, generator 0 with seed 0, loses the common positive metric.

Define \(\kappa_\infty(C)=\|C\|_\infty\|C^{-1}\|_\infty\) using maximum absolute row sums. Errors are maximum absolute entries. The final column is the range of the null invariance defect \(\max_i\|(F'_i)^{\mathsf T}H_{\rm null}F'_i-H_{\rm null}\|_{\max}\) over triangular trials. Full per-trial errors are in [the output](evidence/5B.plain.txt).

| Group | Triangular \(\kappa_\infty(H_c)\) for seeds 1, 2, 3 | Dense \(\kappa_\infty(g)\) | Dense \(\kappa_\infty(H_c)\) | Worst calibrated error | Null defect |
|---|---|---:|---:|---:|---:|
| \(S_3\) | 27, 27, 25/3 | 25 | 867 | 0 | 15–96 |
| \(S_4\) | 315, 275, 44 | 80 | 6,426 | 0 | 44–1,280 |
| \(A_4\) | 315, 275, 44 | 80 | 6,426 | 0 | 20–1,280 |
| \(Q_8\) | 1,921, 1,280, 308 | 343 | 84,535 | 0 | 392–12,968 |
| \(\mathrm{SL}_2(\mathbb F_3)\) | 1,921, 1,280, 308 | 343 | 84,535 | 0 | 392–12,968 |

**Identifiability boundary.** A scalar multiple of \(g\) produces identical conjugated input. Even after fixing volume, the representation generated by \(\operatorname{diag}(1,-1)\) cannot distinguish \(g=I\) from \(\operatorname{diag}(2,1/2)\). They differ by a nonorthogonal commutant element. The identity-prior optimum remains unique. Thus the algorithm discovers invariant forms and, under the ray and scale hypotheses, a canonical orthogonal orbit of operators. It does not recover arbitrary hidden bases, make a metric alone a complete isomorphism invariant, or provide a general optimizer for abstract low predicates.

## 5C · A reversible scale-leg layer

[`verify_shtuka_rollout.py`](verify_shtuka_rollout.py) · [all prefix maxima and endpoint errors](evidence/5C.plain.txt)

### State, scheduling and duality

The state is a pointer to a prevalidated jet \(P\) and a payload \(x\in\mathbb Q^3\). The jet describes which dual directions are available at each precision. At a leg the controller takes the next prescribed type, checks its stored transition, replaces the flag pointer, and applies a type-indexed matrix to the payload. A readout at depth \(r\) can evaluate the forms in \(P^r\) on \(x\). The experiment preserves the full payload when precision decreases. Destructive projection would lose information, making exact reversal impossible in general.

Between events the identical state object is reused. An ordered event cursor has constant control cost per sampled silent step and **zero payload arithmetic**. A scheduler that only needs the final state can jump to the next leg. With \(K\) events and dimension \(d\) the dense gate cost is \(K(2d^2-d)\) scalar operations, plus scheduling, dictionary access, and any requested readouts. The verifier compiles all flags and gates before the counted rollout. Storing every sample, setup, auditing and integer bit lengths are outside this arithmetic count. No all-pairs attention or dense intermediate layer is invoked.

The split depth cycle in rows of the LDL frame is
\[
 (0,0,0)\to(1,0,0)\to(2,1,0)\to(1,1,0)\to(0,0,0).
\]
Its sorted types are \((0,0,1),(0,1,1),(-1,0,0),(-1,-1,0)\). Each coordinate change has magnitude at most one and the signed weights \(1,2,-1,-2\) sum to zero. The cuts are \(1,5,9,\ldots,1021\), sampled immediately to the right, for example at step number plus \(1/2\). The 256-leg schedule is tested at dilation \(1+1/1024\) on 1,025 wall and open-cell probes.

For the scrambled \(S_4\) representation with seed 1, assign cycle, flip, swap, cycle to the four types. The unique ray with determinant calibration gives
\[
 H=\begin{pmatrix}1&-2&4\\-2&5&-10\\4&-10&21\end{pmatrix}.
\]
For any matrix \(X\) define \(X^\#=H^{-1}X^{\mathsf T}H\). This involution reverses products. Every allowed gate satisfies \(F^\#F=I\), hence so do all finite words and powers. Thus \(x^{\mathsf T}Hx\) is preserved for every input. The filtration constraint alone does not enforce this identity.

There is also actual trace self-duality on the endomorphism block. Give it the Hilbert norm from \(\langle X,Y\rangle=\operatorname{tr}(X^\#Y)\). The functional \(Z\mapsto\operatorname{tr}(ZX)\) is represented by \(X^\#\), of the same norm as \(X\). In row-major coordinates the Gram matrix is \(G=H\otimes H^{-1}\), and the trace-pairing matrix \(B_{\rm tr}\) swaps matrix indices. The code verifies \(B_{\rm tr}^{\mathsf T}G^{-1}B_{\rm tr}=G\). This is self-duality of the operator space in a specified pairing. It does not require \(H=H^{-1}\) in the input coordinates. Products of arbitrary algebra elements are not isometries. Here \(\#\) denotes an adjoint, whereas the source trace is a linear functional.

### Exact rollout

**A** uses the metric and leg schedule above. **B** applies the unconstrained residual \(I+E_{12}\) at every step. **C** has the same events, word and matrix dimensions as A, but its gates are \(P^{\mathsf T}F P\) in a wrong frame, leaving the readout metric fixed. The seeded signed permutation (425) has rows \((0,0,-1),(1,0,0),(0,-1,0)\). It preserves coefficient magnitudes and \(\kappa_\infty(P^{\mathsf T}HP)=\kappa_\infty(H)=315\). The control is exactly isometric in its own transported metric. It tests a mismatched gauge. **B sparse** applies the same residual as B on the event schedule of A and C.

Let \(U_t\) be the forward product up to step \(t\). Report prefix maxima for
\[
 \|U_t^{\mathsf T}HU_t-H\|_{\max},\qquad
 |x_t^{\mathsf T}H x_t-x_0^{\mathsf T}H x_0|,\qquad
 \|U_t^\# U_t-I\|_{\max}
\]
with \(x_0=(2,-1,3)^{\mathsf T}\). The last metric tests reversal using the same adjoint rule for all models. Independently, reversing with the **true inverses** has error zero at every prefix in all four arms. In exact arithmetic a nonsingular residual has no roundoff. Errors below concern its norm and its use with the tied adjoint.

| Arm | \(L\) | Active | Forward ops | Peak Gram | Final Gram | Peak energy | Peak adjoint reversal | Final adjoint reversal |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 16 | 4 | 60 | 0 | 0 | 0 | 0 | 0 |
| A | 64 | 16 | 240 | 0 | 0 | 0 | 0 | 0 |
| A | 256 | 64 | 960 | 0 | 0 | 0 | 0 | 0 |
| A | 1,024 | 256 | 3,840 | 0 | 0 | 0 | 0 | 0 |
| B | 16 | 16 | 240 | 192 | 192 | 256 | 1,120 | 1,120 |
| B | 64 | 64 | 960 | 3,840 | 3,840 | 2,048 | 19,840 | 19,840 |
| B | 256 | 256 | 3,840 | 64,512 | 64,512 | 57,344 | 325,120 | 325,120 |
| B | 1,024 | 1,024 | 15,360 | 1,044,480 | 1,044,480 | 1,015,808 | 5,232,640 | 5,232,640 |
| C | 16 | 4 | 60 | 1,480 | 1,480 | 516 | 9,696 | 9,696 |
| C | 64 | 16 | 240 | 2,136 | 0 | 556 | 13,432 | 0 |
| C | 256 | 64 | 960 | 2,136 | 0 | 556 | 13,432 | 0 |
| C | 1,024 | 256 | 3,840 | 2,136 | 0 | 556 | 13,432 | 0 |
| B sparse | 16 | 4 | 60 | 16 | 16 | 112 | 80 | 80 |
| B sparse | 64 | 16 | 240 | 192 | 192 | 256 | 1,120 | 1,120 |
| B sparse | 256 | 64 | 960 | 3,840 | 3,840 | 2,048 | 19,840 | 19,840 |
| B sparse | 1,024 | 256 | 3,840 | 64,512 | 64,512 | 57,344 | 325,120 | 325,120 |

The kernel actually executes nine multiplications and six additions per active step, including zero coefficients, for every arm. With precomputed reverse gates a reverse payload pass costs the same again. The fourfold arithmetic reduction against B comes entirely from the selected event density. A specialized shear can be implemented more cheaply than this common dense kernel. C has bounded drift because it still represents a finite group. Its final scores at longer lengths would hide substantial prefix errors. B sparse shows that reducing activity alone does not give reversibility by adjoints. These are exact mechanism tests, with no training, accuracy, throughput or floating-point stability claim.

## 5D · Lean 4 proof boundary

[`AxiomaticShtukaCore.lean`](AxiomaticShtukaCore.lean) · [compiler receipt and axiom audit](evidence/lean.txt)

**Compiled PASS.** The idle check read 0% GPU and no compute PID. Standalone Lean 4.33.1 checked the source with `-j1 -DwarningAsError=true` and only `import Init`. No Lake build or upstream dependency was used. The source has no proof placeholders or added axioms.

* `AxiomaticExtremalLattice` defines low, short, the chosen object, its two certificates and uniqueness. `transport`, `automorphism`, `selfDual`, `tensorCompatibility` and `tensorCriterion` prove the preservation implications. `noUnconditionalTensor` supplies a Boolean countermodel to arbitrary tensor operations. All six audited declarations have empty axiom lists.
* `Scale` abstracts order and near-identity contractions. For positive reals use \(f(x)=x/t\) for the small allowed \(t\). The two density properties follow by choosing \(t\) close enough to 1 from above, and `arch` follows since \(t^k\) tends to infinity. The extra cut \(a_m\) in the zero-based Lean indexing is any finite sentinel above every real leg. It carries no type. `JetData` takes the diagonal and **two-state** moment identities as input. They are proved for actual jet filtrations in 5A above.
* `AxiomaticShtukaCondition` includes compactness, left constancy, sorted cuts, nontrivial types, and the off-window and hit implications. It does not assume band constancy. `descend` chooses a small contraction staying in the left-constant interval. A hit there would have trivial position, contradicting the prescribed type. Iterating down from the larger scale now proves `piecewise`. `pathEdge` constructs each actual modification by a small dilation. `tails` uses compactness, `prefixDegree` proves the finite telescoping formula, and `conservation` concludes that the sum over `List.range m` is zero.
* The five audited scale theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Instantiating the abstract scale with a real field and the abstract jet interface with submodules, the converse construction, Horn theory and the optimization proofs remain mathematical arguments in this report. R4 checks the finite implementations separately.

## Reproduction and evidence

Run in this directory. The supplied scripts set `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. The Lean check is separate and skips a busy or unverifiable GPU.

```bash
./replay.sh
./check_lean.sh
(cd evidence && sha256sum -c R4.sha256)

export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_shtukacondition_moduli.py --solve '[[0,2],[-1,1],[-2,0]]'
python3 -I -B verify_shtukacondition_moduli.py --solve '[[0,1],[-1,1],[-1,1],[-1,0]]'
```

The first query returns `IMPOSSIBLE` with Horn spectrum \([2,0]\). The second returns `YES` with depths \((0,0),(1,0),(0,1),(1,0),(0,0)\). The query interface expects at least two nonzero integer rows of equal length. It accepts entries outside the census box. The full catalogue can be regenerated with `--catalog FILE`.

**R4 PASS 3/3.** [`replay.sh`](replay.sh) ran Python 3.14.8 under `-I -B`, `-I -O -B` and `-I -B -W error`. All nine engine invocations exited zero. The AST guard included the shared kernel and rejected bare assertions and inexact numeric types or literals. Arithmetic uses integers and `Fraction`. Output bytes were equal across modes for each engine, including the catalogue. See the [replay receipt](evidence/replay.txt), [input hashes](evidence/inputs.txt) and [full output manifest](evidence/R4.sha256).

| Compared output | SHA-256 |
|---|---|
| 5A | `b42f1d864986d22b54c1a17ae8107ff59bb9d5b699f79bba1aabceba58709900` |
| 5B | `100f67e17a3c67bac9c83396eefd2090d94a42e67752399cbcc38649e084acce` |
| 5C | `caca0610f596ec306992a618c91d09563c25e62ffd4f4e802e4cb1c3512803a7` |
| Catalogue | `85c77418da77329442064b566987405f3e40dcfb972df3c9eb7ec1b5af68c39f` |

The usable combination is a type feasibility check, an invariant-form solver and a sparse reversible controller. They solve separate problems. A conserved degree does not determine a metric, and metric uniqueness does not choose legs. The finite joint design supplies the coupling explicitly.

# VERDICT: DOOR5_AXIOMATIC_FORWARD_COMPLETE
