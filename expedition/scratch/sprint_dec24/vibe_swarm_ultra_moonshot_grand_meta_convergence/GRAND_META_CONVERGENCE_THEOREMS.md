# How many target directions escape a finite test?

**Main result.** Give a decoder fixed observations, a rank budget and two fixed blocks that already consume part of its energy budget. The least possible rank of its error is the larger of two integers. One counts independent violations of a quadratic inequality. The other counts the shortage of decoder rank. These obstructions can be paid for on the **same** discarded subspace. At a closed cap the result includes singular blocks and exact contacts.

A second result counts how many singular values of an entire product can exceed a threshold when **both** discounted path tests have exceptional directions. The sum of the two counts is sharp even in dimension two.

[Exact checks](verify_grand_meta_convergence.py) · [Independent checks](verify_grand_meta_convergence_independent.py) · [T1–T4 review](RECURSIVE_WHY_PEEL_META_CONVERGENCE.md) · [Audit](GRAND_META_CONVERGENCE_AUDIT.md) · [Receipt](META_CONVERGENCE_RECEIPT.md)

## Stage A · The finite operator theorem

### 1. Data and answer

Use finite-dimensional real inner-product spaces. Everything in §§1–2 also works over rational spaces with positive rational metrics, or over complex spaces with Hermitian metrics. Stars denote metric adjoints. Fix
$$
P:U\to X,\qquad R:U\to Y,\qquad A:X\to X',\qquad D:Y'\to Y,
$$
where $A,D$ are contractions. The local data are $Pu$, the required answer is $Ru$, and one map $B:X\to Y$ must serve every input. Put
$$
E=I-A^*A,\quad F=I-DD^*,\quad
L_B=\begin{pmatrix}A&0\\B&D\end{pmatrix},\qquad
H=\begin{pmatrix}P^*EP&R^*\\R&F\end{pmatrix}.
$$
Write $\nu_-(H)$ for the largest dimension on which the form is negative definite. For every integer $r\ge0$,
$$
\boxed{\quad
\min_{\|L_B\|\le1,\ \operatorname{rank}B\le r}
      \operatorname{rank}(R-BP)
=\max\{\nu_-(H),\ \operatorname{rank}R-r\}.\quad} \tag{1}
$$

Equivalently, this is the smallest codimension of a linear domain on which one legal decoder can be exact. In particular all inputs are forced precisely when $H\succeq0$ and $r\ge\operatorname{rank}R$, in the sense that an exact decoder exists. Other legal decoders need not be correct. The dual witness for the first obstruction is **one negative subspace**, with all its linear combinations. Counting individually negative vectors without checking their span would fail. All statements transport by isomorphisms carrying the maps and metrics.

### 2. Proof and constructive duality

**Eliminate the auxiliary variable.** The contraction inequality is equivalent to nonnegativity, for all $x,v,y$, of
$$
\langle Ex,x\rangle+\|v\|^2+2\operatorname{Re}\langle Bx+Dv,y\rangle+\|y\|^2.
$$
Minimizing in $y$ recovers the original inequality. Minimizing in $v$ instead gives the form with diagonal $E,F$ and lower-left block $B$. The form $F$ is nonnegative because $\|D^*y\|=\sup_{\|v\|\le1}|\langle Dv,y\rangle|\le\|y\|$ after real or complex scalar extension. No inverse of a defect was used. This explains the placement of $DD^*$ even for non-normal $D$.

**Exact extension on a subspace.** For $W\le U$, a contraction of this form with $BP|_W=R|_W$ exists iff $H$ is nonnegative on $W\oplus Y$. Necessity is substitution. For sufficiency, if $Pw\in\ker E$ the cross term against every $y$ must vanish, by scaling $w$ with either sign and, over the complex numbers, by phases. Thus $Rw=0$. Give $X/\ker E$ the positive form induced by $E$. On the image of $P(W)$ define $[Pw]\mapsto Rw$. Extend by zero on its orthogonal complement and precompose with the quotient. For any $x$, the projected part equals $[Pw]$ for some $w$. The full form differs from the tested one at $(w,y)$ by the nonnegative squared length of the discarded component. This constructs $B$ of rank **exactly** $\dim R(W)$.

**Maximum nonnegative extension with prescribed vectors.** Split a form $H$ by congruence into positive, negative and radical spaces $V_+,V_-,V_0$. For completeness, split off any line of nonzero square by subtracting its orthogonal projection and recurse. If every square is zero, polarization gives the zero form. Projection onto $V_-$ is injective on every negative definite subspace, so $\nu_-=\dim V_-$. Every nonnegative subspace has dimension at most $\dim V_++\dim V_0$ by projection away from $V_-$. For a given nonnegative subspace $S$, adjoin $V_0$. Its projection onto $V_+$ now has kernel exactly $V_0$, since a nonzero negative component alone would give negative square. Adjoin the positive orthogonal complement of that projection within $V_+$. This is orthogonal to $S+V_0$ and fills the upper bound. All these operations admit rational bases for rational data.

**Budget and attainment.** Any legal $B$ gives $W=\ker(R-BP)$, so $W\oplus Y$ is nonnegative and $\operatorname{codim}W\ge\nu_-(H)$. Rank subadditivity gives the second lower bound. Conversely start the extension above with $S=\ker R\oplus Y$, nonnegative because $E,F\succeq0$. The result contains all of $Y$, hence equals $W_0\oplus Y$ with $\operatorname{codim}W_0=\nu_-(H)$ and $\ker R\subseteq W_0$. Keep $\ker R$ and at most $r$ further basis vectors of a complement in $W_0$, taking as many as possible. The resulting $W$ has exactly the codimension in (1) and $\dim R(W)\le r$. The previous construction attains it. This proves (1), including $r=0$, zero data and degenerate defects.

**Two useful specializations.**

* With no metric constraint, the first obstruction is $\dim R(\ker P)=\operatorname{rank}\binom P R-\operatorname{rank}P$. Indeed every residual agrees with $R$ on $\ker P$. Split $\ker P=(\ker P\cap\ker R)\oplus K$. Since $K\cap\ker R=0$, extend a basis of $\ker R$ to a complement of $K$ in $U$. Its intersection with $\ker P$ is precisely $\ker P\cap\ker R$. On this complement the decoder $Pu\mapsto Ru$ is well-defined and the codimension is $\dim R(\ker P)$. Trim modulo $\ker R$ as above and extend linearly. Thus (1) with this substitution holds over **any field**. The zero-loss criterion is $\ker P\subseteq\ker R$ and sufficient decoder rank.
* With $A=D=0$, completing the square in $y$ gives $\nu_-(H)=\nu_-(P^*P-R^*R)$. For $r\ge\operatorname{rank}R$ this is also the minimum number of extra scalar measurements of arbitrary strength needed for exact contractive decoding. Appending $J$ adds $J^*J$. A smaller number of rows leaves a negative vector in $\ker J$. In diagonal congruence coordinates add one sufficiently large multiple of the coordinate functional for each negative entry. Integer multiples suffice over the rationals. No number of extra observations removes a decoder rank shortage. Example $P=I_2,R=\operatorname{diag}(2,1)$ needs one row. $(2,0)$ works, $(1,0)$ and $(0,2)$ fail.

**Contact checks.** At $P=I_2$, $A=D=\operatorname{diag}(1,0)$, $r=2$, the errors for $R=I_2,\operatorname{diag}(0,1)$ have optimal ranks one and zero. At $A=D=I_2,R=I_2$ both diagonal defects vanish and the cross term alone gives loss two. For $A=0,D=E_{12}$, the demand $R=\operatorname{diag}(1,0)$ fails at $P=I_2$ and succeeds for $D^*$. Here $E_{ij}$ denotes a matrix unit. The verifier constructs the optimizing maps, then checks the original full defect and the residual by elimination.

### 3. A sharp two-sided count for products

Take a compatible word $T_1,\dots,T_n$, product $T=T_n\cdots T_1$, prefix $U_j=T_j\cdots T_1$ and suffix $V_i=T_n\cdots T_{n-i+1}$, with empty products identities. For $0<q<1$, $C>0$, put
$$
G_+=(1-q)\sum_{j=0}^n q^jU_j^*U_j,\qquad
G_-=(1-q)\sum_{i=0}^n q^iV_iV_i^*,\quad
d_\pm=\nu_-(CI-G_\pm).
$$
Each $d$ is literally (1) with no diagonal charge, sufficient rank, observation the identity with metric $CI$ on its codomain, target the stack of prefixes or adjoint suffixes with direct-sum metric $(1-q)q^j I$ on slot $j$. Adjoint suffixes act on the output space. This uses rational forms for rational weights.

**Claim.** The number of singular values of $T$ strictly above
$$
K=\frac{C}{(n+1)(1-q)q^{n/2}}
$$
is at most $d_++d_-$. Equivalently $\nu_-(K^2I-T^*T)\le d_++d_-$.

Take good subspaces $W_\pm$ of codimensions $d_\pm$ where the corresponding form is nonnegative. Restrict to $W_+\cap T^{-1}W_-$, losing at most the sum of the two codimensions by mapping to the two quotients. For $x$ there and $y=Tx$, every $\langle U_jx,V_{n-j}^*y\rangle$ equals $\|Tx\|^2$. Weight the two vectors by $q^{j/2}$ and $q^{(n-j)/2}$ and sum. Cauchy–Schwarz gives
$$
(n+1)q^{n/2}\|Tx\|^2
 \le \frac{\sqrt{\langle G_+x,x\rangle\langle G_-y,y\rangle}}{1-q}
 \le \frac{C\|x\|\|Tx\|}{1-q}.
$$
Cancel when nonzero. This proves the inertia bound by intersection. The singular-value wording follows by diagonalizing $T^*T$ over the reals or complex numbers. Maximizing its quadratic form on the unit sphere gives an eigenvector by perpendicular variation, and its orthogonal complement is invariant, so induction suffices.

**Sharp count.** Let $n=2,q=1/2,C=1$, $T_1=\operatorname{diag}(3,1/2)$, $T_2=\operatorname{diag}(1/2,3)$. The diagonals of $G_+,G_-$ are $(97,27)/32$ and $(27,97)/32$. Each count is one. Both singular values of $3I/2$ exceed $4/3$. Replacing both maps by $I/2$ gives zero on both sides. Taking the maximum of the two counts would be wrong.

**Uniform corollary.** In a family closed under contiguous subwords, bounded product norms imply both $G_\pm\preceq CI$ for one $C$ by geometric summation, including identities. Conversely take $q=n/(n+1)$ for $n\ge1$. Then $K\le2C$ since $(1+1/n)^n\le\sum_{j=0}^n1/j!<4$ by the binomial formula and a geometric tail. Thus bounds at even this one **length-dependent** discount per word suffice. At a fixed discount the displayed bound grows exponentially with length.

For a frozen square map $T$ use $P_q=I+qT^*P_qT$, $Q_q=I+qTQ_qT^*$. Uniformly bounded powers give positive solutions by convergent geometric series. Iterating the equations on the difference of two solutions proves uniqueness in that case. Conversely positive solutions with $(1-q)P_q,(1-q)Q_q\preceq CI$ dominate the two finite sums by iteration. One $C$ for every stack and rational $0<q<1$ gives the same uniform conclusion. This is the precise specialization of the two-sided Stein criterion. Finite samples certify individual decisions only.

## Stage B · Exact substitutions and limits

The shared object is the map from inputs to observations **together with** a specified target. In the linear case the invisible target space is canonically
$$
\ker P/(\ker P\cap\ker R)\ \simeq\ R(\ker P),\qquad [u]\mapsto Ru.
$$
The map is well-defined, onto by definition and injective by the displayed quotient. With a cap, (1) replaces that dimension by a negative index. Below each application specifies its inputs and what is held fixed. A restriction to an image, a choice of factor or a choice of word always precedes the test.

| Local source | Exact input to the theorem | What can still escape |
|---|---|---|
| [Curve, §§1.2, 2.2](refs/curve389_frontier/CURVE389_FRONTIER_THEOREMS.md) | Concatenate encoded slices, or use the marked moment matrix | Varying the encoder, or losing a marked direction |
| [Flags, §§1.1–1.3, 4](refs/shtuka_bedrock/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md) | Restrict pairing to the image, or compose partial shifts for fixed label assignments | Enlarging the target or ignoring prefix constraints |
| [DimensionTenPair, §1](refs/comparator_w1/COMPARATOR_FRONTIER_THEOREMS.md) | Fix one factor and test the other by linear rows | A different factor, or a matrix outside the product locus |
| [FiniteCongruenceGraph, §3](refs/comparator_w2/COMPARATOR_WAVE2_SOLVES.md) | Incidence rows for all admissible seed images | A missing connection with the right color join |
| [Unified inference, §§3.1, 6–7](refs/unified_inference/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md) | $P=I$, $R$ the prescribed incoming coupling | Joint energy cost, or an unprotected readout |
| [Depth, §§1, 3–4](refs/inference_depth/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md) | Prefix and adjoint suffix stacks, or the conditional observation map | A transient or a change of noise law |

### 4. The same quotient in four different calculations

**Common output map.** Fix a right factor $J$ and copy count $x$. For a tuple of compatible slices set
$$
P=[(S_i\otimes I_x)J]_i,\qquad R=[T_i\otimes g]_i
$$
by horizontal concatenation, on the direct sum of the input spaces. Restriction to each summand and linear extension are inverse operations. Thus $BP=R$ exactly encodes one shared left factor. The scalar case $P=(1,1)$ with $R=(1,0)$ loses one direction, despite separate solvability. $R=(1,1)$ works even at unit cap.

The encoder remains existential in the original problem. In the curve example $S_i=\operatorname{diag}(E_{ii},1)$ for $i=1,2$ and targets $\alpha_i I_2$, blocking the factors gives $U_i+W=\alpha_i I_2$ with all three ranks at most $x$. Conversely factor these blocks through $x$ coordinates and stack them. With $\alpha=(1,-1)$ over $\mathbb Q$, $x=1$ would require three nonzero eigenspaces of $W$ at $0,1,-1$. They form a direct sum by applying the other two linear factors to any relation. Two copies suffice with $W=0$. For $(1,1)$ take $W=\operatorname{diag}(1,0)$, $U_i=I-W$ at one copy.

Even the amplified rank tests allow one copy in the first case. For rectangular $C_1,C_2$, put $C_0=-C_1-C_2$. Factor each through its rank, concatenate the left factors horizontally into $M$ and the right factors vertically into $N$. Then $MN=0$ and $C_1-C_2$ factors through both with a block scalar in between. Thus
$$
2\operatorname{rank}(C_1-C_2)\le\operatorname{rank}M+\operatorname{rank}N
 \le\sum_{i=0}^2\operatorname{rank}C_i.
$$
The right side is the source rank. This proof handles all sizes. The verifier also runs all $3^8$ pairs of two-square coefficient matrices with entries $0,\pm1$. **NO_FORCED_LINK** from rank inequalities alone to a jointly chosen encoder and decoder.

**Pairings and marked moments.** With a realization $f:U\to Z$ and tests $D_0$ on its image, take $P=D_0 f,R=f$. The quotient is exactly $\ker D_0$ by $[u]\mapsto f(u)$. For $f=I_2$, the row $(1,0)$ misses one coordinate and the identity misses none. The separate cokernel $Z/\operatorname{im}f$ can change by enlarging $Z$ with a silent summand.

For a skew action $J$, positive form and mark $v$, the flag calculation $(-1)^k\langle v,J^{2k}v\rangle=\|J^kv\|^2$ equals the curve moment $\sum_\beta \beta^k c_\beta$ by orthogonal decomposition of $-J^2$, with $c_\beta$ the squared projected lengths. For known distinct squared speeds use the Vandermonde rows $(\beta^k)_\beta$ as $P$ and $R=I$ on mass differences. The first $m$ rows at $m$ speeds invert by polynomial interpolation. At $(0,1)$ take $Jx=u\times x$, $v=e_1$, axes $u=e_3$ and $(3/5,0,4/5)$. Since $I+J^2=uu^*$ the masses are $(0,1)$ and $(9/25,16/25)$. The common total loses one direction and the next moment separates them. These are actual nonnegative masses. **NO_FORCED_LINK** to a global height comparison or unknown spectrum.

**Graph closure.** On scalar functions on the carrier, let $P$ have rows $f\mapsto f(gx)-f(gy)$ for every seed $xy$ and every color-nonincreasing placement $g$. Let $R$ have rows for all pairs below the seed color join. Each generated edge stays below the join. A path produces its endpoint row by signed addition. Conversely if a required pair lies in different components, the indicator of one component is in $\ker P$ and separates that pair. Hence the last connectivity clause for this seed set is equivalent to zero unrestricted loss. This is a bidirectional reduction, with an integral decoder whenever it succeeds.

For the Boolean lattice use $01$ of color $a$, $12$ of color $b$, $02$ top, and the two atom edges as seeds. Identity supplies a path. With only those two oriented measurements the squared cost for $02$ is exactly two by Cauchy–Schwarz and equal increments. On four vertices color $01$ by $a$, $23$ by $b$, cross pairs by top, and take the two atom edges as seeds. Every admissible image of either seed stays inside a block or collapses. The join is top but $(1,1,0,0)$ separates $02$. The verifier enumerates all placements. The unrestricted losses are zero and one.

**Product exclusion.** In the first comparator the supplied complex rows $q_j^t$ have the property that **every ten** are independent. This is an imported algebraic certificate [from the twenty-point proof](refs/comparator_w1/COMPARATOR_FRONTIER_THEOREMS.md#a-set-of-20-points-and-a-small-galois-certificate). For each fixed nonzero $u$, use
$$
P_uv=((q_j^tu)(q_j^tv))_j,\qquad Rv=v .
$$
The transpose in these rows is bilinear. A product survives iff some slice has positive unrestricted loss. At most nine rows vanish on either factor, so 19 suffice. At 18 the complementary nine-sets determine unique factor lines and give exactly $\binom{18}{9}=48\,620$ ordered products. Alternating matrices still pass every test. The reduction is on all slices, never an ambient injectivity assertion.

For an independent integer model take $q_j=(1,j,\ldots,j^9)^t$. The coefficient vectors of the monic polynomials with roots $1,\ldots,9$ and $10,\ldots,18$ give zero through 18 and product $18!$ at 19. Repeating node 18 loses detection. This model tests the independence hypothesis only. Its products span polynomials of degree at most 18, so it cannot certify 20 independent matrix tests. Separately, the script uses the four original integer arrays of [the comparator appendix](refs/comparator_w1/COMPARATOR_FRONTIER_THEOREMS.md#appendix--verbatim-source-statements-and-all-definitions), expands two-row minors and checks the flattened Kraus numerators $X_i^t H X_j$ modulo five. The ranks are 80 for the complementary-pair form and 100 for identity. The rational lower bound 80 follows from a surviving minor. The matching upper bound uses the **source's** 20 independent annihilators.

### 5. What the prefix calculation does and does not identify

Fix $n\ge1$ and ordered nonzero row multisets of cardinality $n$, with trivial initial and final flags. For adjacent flags the spaces $P^i\cap Q^j$ modulo the sum of their two successors have dimensions given by rectangular second differences. The successors intersect in the diagonal successor, proving the formula. Summing along rows and columns gives the two graded inventories. Thus labels at each incoming height can be distributed to outgoing heights in exactly the indicated numbers. Starting and ending with trivial flags gives nonnegative prefix heights and zero final heights in every column. Conversely, for such columns take the span at level $i$ of basis labels of current height at least $i$. The rectangle counts recover the assigned increments. This proves equivalence for adjacent types without a simultaneous basis for the original chain.

For a fixed row permutation sequence $b_s$, let $M=\sum_s\max(0,\max_c b_{sc})$. On the finite box $\{0,\ldots,M\}^n$ send the basis vector at $h$ to the one at $h+b_s$ if present, and to zero otherwise. No valid trajectory from the origin exceeds $M$. The origin-to-origin coefficient of the ordered product is one precisely for a feasible array, by induction on prefixes. Sum over distinct permutations at each step to count arrays.

There is a reduction retaining **all starting states**. Write $S_s$ for the partial shifts and $\pi_0$ for the origin row. Use $P=\pi_0 S_m\cdots S_1$ and $R=\pi_0$ in (1) with zero diagonal charges. Each shift is injective on its surviving basis labels, so $P$ is zero or a single coordinate row. For a valid assignment it equals $R$. Otherwise it kills the origin and has loss one, even if another state reaches the origin. For example $(-1),(1),(-1)$ gives $P=(0,1)$ and $R=(1,0)$. The direct sum over assignments with sufficient decoder rank has loss **exactly the number of invalid arrays**, since the Gram differences are diagonal and each failure contributes one negative entry. Thus existence means loss strictly below the number of assignments. The search over assignments remains integral. Rows $(0,2),(-1,1),(-2,0)$ have zero total yet parity forbids zero column sums. Last row $(-1,-1)$ gives two labeled returns. In rank one $(-1),(1)$ fails while its reversal passes.

**NO_FORCED_LINK** to [borrowed graph scratch](refs/unified_inference/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md#reversible-prefix-evaluation). A downward partial shift kills the origin. The validated scratch operation instead uses invertible modular sweeps and $F(x+d)-F(x)=Fd$, with separate overflow flags and restoration. An invertible conjugacy cannot turn a noninjective shift into a permutation. Degree balance alone certifies neither procedure.

### 6. A capped inverse and a distinct statistical test

For noiseless signal variations take $P=H_{\rm obs}$ and $R$ the target. For invertible $H_{\rm obs}$ and $R=I$, using $\Gamma P$ in the zero-charge theorem is equivalent to bounding the inverse norm by $\Gamma>0$. With $H_{\rm obs}=\left(\begin{smallmatrix}1&0\\3/2&1\end{smallmatrix}\right)$ the inverse Gramian has trace $17/4$ and determinant one, hence eigenvalues $4,1/4$. Cap two passes, $199/100$ fails. Unrestricted recovery is exact in both cases.

In the [conditional isotropic model, §§3.1–3.3](refs/inference_depth/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md), condition on the graph record $g$. Centered signal and noise are uncorrelated with covariances $\theta I,I$. The graph-only estimate $\mathbb E[x\mid g]$ uses $K=0$ on the centered observation. Expanding the squared error of $K$ gives $\theta\|KH_{\rm obs}-I\|_F^2+\|K\|_F^2$. Raw, inverse and graph-only risks are $2+9\theta/4,17/4,2\theta$. At $\theta=2$ inversion beats raw but loses to the graph-only estimate. At $9/4$ it beats both, with ties at $1$ and $17/8$ respectively. **NO_FORCED_LINK** from deterministic gain to statistical optimality.

## Five assumptions worth reopening

The ranking favors explicit failures, cheap independent checks and downstream decisions that a failure would change. These are bounded claims and candidate premises. The ledger’s [damping premise](refs/PI_IDEAS_LEDGER.md#L5846), [exact-certificate direction](refs/PI_IDEAS_LEDGER.md#L5848) and [capacity entry](refs/PI_IDEAS_LEDGER.md#L5132) describe research directions. The five entries distinguish a documented bound from the stronger inference being tested. No valid sealed theorem is withdrawn.

### 1. A stable spectrum and strict neighbors should control depth

**Evidence and failure.** [Depth §§1.1–1.3](refs/inference_depth/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md) gives $T_L=I/2+bN_L$, where $N_Le_j=e_{j+1}$ with zero at the end. At $b=2/3$, every adjacent pair passes $4/9<9/16$, and all eigenvalues are $1/2$. At depth three $(1,1,0)$ goes to $(1/2,7/6,2/3)$ with energy $74/36>2$. At dwell $L-1$ the first column is the full binomial expansion, hence its norm is at least $(7/6)^{L-1}/\sqrt L$. At $b=1/2$ the triangle inequality gives a unit ceiling, and the same input gives $3/2$.

**Reopen.** Use §3 on the actual stack or switching word. At depth three both normalized Stein tests at unit cap pass for $q=2/3$ and fail for $q=1/3$ in the bad case. This illustrates why a single discount can miss a violation.

**Stage-1 kill gate.** For $L=2,\ldots,8$, both links and both discounts, solve the two Stein systems by separate rational eliminations. Reject on any of 56 nonzero equation residuals, any failure of positive definiteness, a good-link unit breach, or failure to reproduce the depth-three split. Passing the grid cannot prove uniformity.

### 2. Active growth must either disturb old outputs or remain dormant

**Evidence and failure.** [Unified §§3.1, 6–7](refs/unified_inference/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md) gives
$$
L=\begin{pmatrix}\lambda&0&0\\c&1/2&0\\e&0&1/2\end{pmatrix},
\qquad \lambda=1023/1024.
$$
Drop the last coordinate by $\pi$. Then $\pi L=L_{\rm old}\pi$ at the **same** $c$, even for $e=1/64$. With $P=I$ on the first lane, $A=\lambda,D=I_2/2,R=(c,e)^t$, the form in (1) requires
$$
c^2+e^2\le(1-\lambda^2)3/4
$$
by completing the square against $3I_2/4$. Strict inequality gives strict contraction since both diagonal blocks are strict. In units of $1/1024^2$, $c=e=1/64$ costs $512<3\cdot2047/4$. At $1/32$ each alone passes, both cost $2048$ and $(48,1,1)$ gains energy. The latter still projects to its own matched old system. A shared mean changes from $-1/2$ to $-1/3$ on appending zero to $(128,-129)$, and appending two reverses the sum's sign.

**Reopen.** Protect the whole old transition and readout, including routing, thresholds, rounding, faults and vetoes. Commutation and equal outputs on every reachable step imply identical projected traces by induction. Any extra guard must accept every legal old step. These are additional requirements for a hybrid transaction.

The distinction has a sharp radius [in Depth §4.3](refs/inference_depth/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md). Freeze the old row $(a,0)$ at $a=3/4$, put $c_0=1-a^2$, $z=(c_0,a)$, and center the new row at $z-(1,a)/16=(3/8,45/64)$. The unit boundary is $x^2+c_0 y^2=c_0$ from the two-square defect. For another boundary row $z+h$, subtract its equation at $z$ to get $2c_0(h_1+ah_2)=-h_1^2-c_0h_2^2$. Hence squared distance to the center is
$$
(5/64)^2+(1-1/(16c_0))h_1^2+(1-1/16)h_2^2.
$$
The center is interior and $z$ is nearest. Moving along $(4,3)/5$ a distance $5/64$ makes contact. Allowing any upper-right leak destroys exact projection at arbitrarily small scale even while strict contraction persists.

**Stage-1 kill gate.** Compare matched old traces before and after enabling growth on all 63 boundaries, including tile 22. Require zero changed old bytes, detection of the joint clash and the shared-mean control, and strict/contact/failure at $5/64$ displaced by $-2^{-40},0,2^{-40}$. A single mismatch stops integration.

### 3. The damping schedule should leave the same gain threshold

**Evidence and failure.** [Unified §3.3](refs/unified_inference/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md) separates the schedules. [Depth §2](refs/inference_depth/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md) gives the ascending two-pass bound. Let $0<p<q$, $U=I+sE_{12}$, $D(t)=\operatorname{diag}(e^{-pt},e^{-qt})$ and $R=U^{-1}D(t)U$. At $p=1,q=3,s=2,e^{-t}=3/4$, $R(3,2)^t=(57/16,27/32)^t$. Energy grows from $13$ to $13725/1024$. The extra right pass $RD(t)$ passes for **every** dwell. At $s=1$ both schedules pass.

**Reopen.** Here is a direct derivation of both constants. The generator of $R$ is $G=\left(\begin{smallmatrix}-p&s(q-p)\\0&-q\end{smallmatrix}\right)$. Differentiating squared length at zero gives necessity of $G+G^*\preceq0$ and along the orbit gives sufficiency. Its determinant gives the one-pass criterion $s^2(q-p)^2\le4pq$. For two passes the derivative at zero has doubled diagonal rates and the same shear, giving necessity of $s^2(q-p)^2\le16pq$. For sufficiency write $u=e^{-pt},v=e^{-qt}$. The actual upper triangle has diagonal $u^2,v^2$ and shear $sv(u-v)$. Reversing coordinates gives the scalar append test from (1), namely $s^2v^2(u-v)^2\le(1-u^4)(1-v^4)$. For $t>0$ put $\delta=q-p$. The right side divided by $v^2(u-v)^2$ is
$$
e^{\delta t}\frac{\sinh(2pt)\sinh(2qt)}{\sinh^2(\delta t/2)}
\ \ge\ \frac{16pq}{\delta^2},
$$
since $\sinh x\ge x$ and $\sinh x\le xe^x$ for $x\ge0$ by integrating $\cosh$. At zero both maps are identities. The prefactor changes from 16 to 4 on removing the second pass. This calculation uses continuous dwell $t\ge0$, ascending rates and this shear order.

**Stage-1 kill gate.** For both schedules use $p=1,\ldots,4$, $q-p=1,\ldots,4$, $s=0,\ldots,8$, $e^{-t}=j/16$ with $1\le j\le15$. Reject any disagreement between full defect and scalar determinant in 4,320 decisions, any gain inside the relevant all-time bound or a missed separation at the stated vector. A safe sample outside the all-time bound is allowed. **NO_FORCED_LINK** to a PDE without a justified mode restriction or a remainder bound.

### 4. The dimension-four entropy proof should mark the true endpoint

**Evidence and failure.** [GaussianFiniteEntropy §1](refs/comparator_w2/COMPARATOR_WAVE2_SOLVES.md) gives the precise regularization statement for probabilities of finite relative entropy absolutely continuous with respect to the uniform law on a cell. The coarse bound $b=n\log(2)/4\ge\log 2$ stops at four. The optimal endpoint is three. The obstruction at two even violates the original allowance $2/e$.

**Reopen.** Write $L=\log 2$. At a live node use residual mass $p$, heavy mass $q=1-p$, increments $h$ and conditional heavy probabilities $t>2^{-nh/2}$. The density multiplier on a heavy cell is $2^{-nh}/t$. Integrating its logarithm shows that parent divergence minus expected child divergence and depth charge is
$$
F+p\log p,\qquad F=\sum t(\log t+3bh),\qquad t(\log t+3bh)>bht.
$$
A stop at $p\ge1/2$ costs at most $Lp$. Otherwise $-p\log p\le Lq$ by monotonicity of $-p\log p/(1-p)$. At $n=3$ put $a^2=1/8$, $a>0$, and let $k_j$ count selected cells of increment $j$. There are at most two at level one.

| Retry case | Lower estimate paying the residual |
|---|---|
| $k_1=0$ | $F\ge2bq>Lq$ |
| $k_1=2$ | $p<3/10<1/e$, so $-p\log p\le(3/10)\log(10/3)<2ba<F$ |
| $k_1=1,k_2\ge2$ | $F>b(a+4a^2)>1/e$ |
| $k_1=1,k_2\le1$ | $F-Lq\ge(3b-L)q-1/e-b/8\ge(17/32)L-1/e>0$ |

For the last row subtract $3bt$ on each branch. The first level costs at most $1/e$, the second at most $b/8$ since $t(\log t+3b)$ increases from $-b/8$ at $1/8$, and later contributions are nonnegative. Summing the stop charge costs at most $L$. The countable partition, bounded-fuel passage, regularity and integrability are proved in the cited source. These are analytic inputs beyond the rational inequalities.

For dimension two let $r=33/64$, $s=31/64$, $u=3/5$, and use six independent four-way draws with weights $(r,sr,s^2u,s^2(1-u))$, uniform within the final cells. At each retry the first remaining conditional mass exceeds $1/2$. Every other mass is at most $2/5$, with $(2/5)r^{h-1}\le2^{-h}$ for $1\le h\le6$ and uniform refinement thereafter. Thus no deeper competing branch intervenes. All $4^6=4096$ terminal cells have depth six and zero terminal divergence. For binary entropy $H_2$ in natural units the initial divergence is
$$
6\{2L-(1+s)H_2(r)-s^2H_2(u)\}<5/4<4/3<3L-2/e.
$$
The required left side is $3L$. Changing $u$ to $r$ breaks the tree proof since $sr^2>1/8$ in the two-child retry. This is a control on the branching justification.

All strict constants above follow by bounding $\log x$ for $x\ge1$ with $y=(x-1)/(x+1)$, summing $2y^i/i$ for odd $i\le23$, adding at most $2y^{25}/(25(1-y^2))$ by geometric summation, and bounding $e$ by its series through $8!$ with remainder at most $10/(9\cdot9!)$. The verifier checks the four cases and reconstructs every leaf probability. **NO_FORCED_LINK** to (1), Gaussian disclosure, or the product-probe cutoff. Conditional entropy has its own nonlinear budget.

**Stage-1 kill gate.** Require four positive dimension-three margins, total leaf mass one, depth six, the strict contradiction with $2/e$, and detection of the altered split. Reject a formalization that changes strict heaviness, the residual equality branch or any clause of the quoted statement.

### 5. Finite local data should certify a height pole

**Evidence and failure.** [Curve Part XX §§3.1, 3.3, 3.6](refs/curve389_frontier/CURVE389_FRONTIER_THEOREMS.md) constructs two quartic graphs for any finite prime list and integral cutoff $R\ge1$. Their embedded reductions at those primes, all unmarked extension-field counts and positive integral points through height $R$ agree. Only one has the shifted simple pole at $3/4$. This concerns the polynomial template with unrestricted coefficients. It leaves the special cuspidal construction intact.

**Reopen.** Use the source's §3.6 list of quadratic constraints in
$$
w=1-\sum Q_\ell^2-\sum_{i=1}^{22}(u_i+v_i-m-1)^2
 +(t-1)(t-\textstyle\sum_{j=1}^{65}x_j^3).
$$
Put $M=2R+1$ and take $\lambda=0$ or the product of the selected primes. Only $-(\lambda e)^2$ changes, where $e$ is written as the positive coordinate $1+e$. The constraint $h-1-e(m-M)$ has value at least $M-R$ below the cutoff when $e>0$, forcing $w\le1-(M-R)^2+R(R-1)<1$. At $e=0$ the equations agree. Projection off $w$ gives affine space with 66 free coordinates over every finite field.

At $t=1$ every square must vanish. Besides the supplementary $m^{22}$ choices the shared tags contribute $m^4+[m\ge2]$. The extra tag forces $\lambda=0$, $h=m-M+1$, one free pair and three independent positive $n_j$ with $n_j^4\le m$. Thus the extra count divided by $m^{24}$ is
$$
[m\ge M]\lfloor m^{1/4}\rfloor^3/m
=[m\ge M]\big(m^{-1/4}+O(m^{-1/2})\big).
$$
The bound follows by differencing cubes. The shifted difference therefore has a $\zeta(s+1/4)$ term with residue one. The error series converges absolutely for $\Re s>1/2$. For $t\ge2$, positivity forces every $x_j^3\le t$, and a dyadic height block up to $H$ has at most $H^{1+65/3}$ choices. Weighting by the shifted exponent gives convergence for $\Re s>-4/3$. The shared $t=1$ series is $\zeta(s-2)+\sum_{m\ge2}m^{-2-s}$. The elementary continuation needed here is given in §3.6 of the source.

At $R=8$, primes $2,3,5$, the graphs agree modulo 30. The first extra normalized coefficient is $8/17$. Adding prime 7 distinguishes the coefficient since $30^2\equiv4\bmod7$. Unmarked counts still agree. **NO_FORCED_LINK** from this collision to a linear kernel unless a linear parameter space and observation map are supplied. In particular no finite Dirichlet polynomial can itself exhibit the pole.

**Stage-1 kill gate.** Vary $R=1,\ldots,32$ and use prime lists $(2,3,5)$ and $(2,3,5,7)$. For all 64 pairs require embedded agreement at prescribed primes, prefix exclusion and the first extra term at $2R+1$ with the displayed value. Require coefficient separation at 7 and 11 respectively. Reject any proposed finite-data criterion that gives a unique pole answer on the paired data.

## Ranked post-blitz execution queue

These are proposed verification targets. The ranking prioritizes reproducible checks before expensive training or infinite-dimensional claims. The primary verifier already runs the rational physics, depth and graph grids. The queue calls for independent implementations and formal checks. All Lean work here is **uncompiled_source**. No device or training measurements are claimed.

| Rank and workstream | First executable target | Release or stop decision |
|---|---|---|
| 1 · Pure mathematics and Lean 4 | Formalize the nonnegative extension lemma, the restricted decoder, (1) and the word count. Compile the four statements in isolation. Include singular and sharp two-step examples, then port the four entropy margins and the depth-six counterexample. | Require zero holes, zero added axioms and zero errors. Inspect proof dependencies. Keep the full regularization theorem open until all seven clauses and the limit argument compile. |
| 2 · RTX 4060 integer kernel | Replay the [proposed transaction](refs/unified_inference/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md#81-one-stream-transaction) over 16 masks and 63 boundaries. Compare $16\cdot63\cdot(96+16)=112\,896$ bytes. Match 640 single corrections, 204,480 double rejections, 441 publication vetoes, 42 swaps on the full run, tile-22 projection and 1,056 restored shell rows against the [sealed CPU receipt](refs/unified_inference/UNIFIED_INFERENCE_RECEIPT.md). | Stop on one differing byte, wrong branch, unauthorized write, or missed null. After parity use 20 warmups and 100 paired runs per arm, fixed clocks and identical buffers. Report both device and end-to-end medians, including coding and commit in the latter. |
| 3 · Mathematical physics, `continuum` and `definition` | Exchange one rational table of $(p,q,s,z,\text{passes})$ between independent generator and step implementations. Require the 4,320 decisions of reopen 3 and all 56 depth residual checks of reopen 1. | Zero sign disagreements. Before a PDE claim exhibit an invariant subspace or bound the operator remainder $\epsilon$ with $2\lVert T\rVert\epsilon+\epsilon^2$ strictly below the claimed squared-gain margin. At zero margin require an exact argument. |
| 4 · EGHA training | After kernel parity, pair five fixed seeds across dormant, active one-way and active-without-shear arms. Use the same allocated width, data order, masks, optimizer and $2^{20}$ training tokens per arm per seed. Lock a disjoint $2^{16}$-token evaluation set. | Require zero protected-prefix changes. Compare held-out total negative log likelihood on the same positions. Advance the active arm only if it improves on both controls in at least four paired seeds and aggregate loss falls against each. Report all 15 runs and timing. This is a screening rule, with no statistical significance claim. |
| 5 · Arithmetic and finite combinatorics | Run the 64 graph pairs of reopen 5, then formalize the two graph implications of §4 and the factor-slice implication conditional on ten-row independence. | Require all 64 separations at their declared extra observations, Boolean losses $0,1$, and product counts $48\,620,0$ at 18,19. Stop any transfer to unrestricted matrices or to global arithmetic without an additional theorem. |

**Scope rule.** Every other proposed cross-dossier transfer is `NO_FORCED_LINK`. This includes a common cutoff for nonlinear probes, an inference from a quadratic form to an integral permutation witness, and any implication to learned quality, GPU speed or continuum stability from the finite data alone.

