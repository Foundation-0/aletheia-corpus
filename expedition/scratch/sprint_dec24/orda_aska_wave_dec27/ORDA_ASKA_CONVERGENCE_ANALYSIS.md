# Which operations preserve the claim?

**27 December 2026 | orda-aska | Five open pull requests | CPU audit**

The strongest connection is an alternating sum on a Boolean cube. It detects loss of exact rounding in [math0#378](https://github.com/Foundation-0/math0/pull/378), rules out low-order scores in [interp#39](https://github.com/Moissanite-Labs/interp/pull/39) and bounds the size of a minimal edit failure in [weft#565](https://github.com/Moissanite-Labs/weft/pull/565). Its sign, integer scale and support matter differently in each use.

**New result for review.** Two order-five circuit rays have the same 44 positive points, below 48. Orders six and seven give 93 and 186, below 96 and 192. Section 2 gives the examples and a proposed proof of the sharp one-ray threshold in arbitrary dimension. The finite checks run here. The general argument has no formal replay.

**Two limits affect the hardware work.** Freeness in [kernels#64](https://github.com/Moissanite-Labs/kernels/pull/64) means that different words can be distinguished. Reordering can therefore change a result. In [holosphere#36](https://github.com/Moissanite-Labs/holosphere/pull/36), only the derivative of a closed gate is being raised to a power. Even exact cancellation there leaves higher-order errors.

## Evidence and scope

Stage A below fixes the domain, map and observable after removing application names. Stage B gives the property that survives a change of representation, its proof or witness, and a test that would break a proposed transfer. Counts of bits, coordinates, samples or devices travel only with their stated normalisation.

The [digest](ORDA_ASKA_WAVE_FULL_DIGEST.md) and five complete [raw records](pr_raw/) are the inputs. The study table links to the pinned proof texts. [Local copies](work/src/) include the parts used for checks, with each study file matched to its head manifest. [The replay log](work/replay.txt) records full commit IDs and hashes. All five heads still matched on read-back. The other twelve PRs were also open. Their local `FINDINGS.md` files matched their remote heads byte for byte, as did the sampler CSV.

| Study at head | CI success / other | Reported Lean scope | Reported independent replay | Planted faults rejected | Files covered by author manifest / files rehashed here |
|---|---:|---|---|---:|---:|
| [Walsh](work/src/math0_THEOREM_AND_PROOFS.md) `9bc6ce92` | 3 / 0 | 39 files, 1,928 theorems | 5,023 of 5,314 declarations | 241/241 | 68 / 4 |
| [Interaction order](work/src/interp_THEOREM_AND_PROOFS.md) `94108462` | 10 / 0 | 13 modules plus root, 436 theorems | 4,518 declarations | 168/168 | 51 / 4 |
| [Splice](work/src/weft_THEOREM_AND_PROOFS.md) `7badf359` | 12 / 1 cancelled | 16 core modules, 444 public declarations | 3,414 declarations | 225/225 | 48 / 4 |
| [Serial addition](work/src/kernels_THEOREM_AND_PROOFS.md) `9069d296` | 25 / 0 | 24 modules, 260 theorems | 3,894 declarations | 278/278 | 58 / 8 |
| [Commutator](work/src/holosphere_THEOREM_AND_PROOFS.md) `124fde89` | 16 / 0 | 31 modules, 371 theorems | 3,056 declarations | 58/58 | 61 / 4 |

The five PR records report Lean 4.36.0 with Init, three fresh checks per study, zero errors in the independent replay, four harness gates passed and a clean cold run. Those remain author receipts. This audit ran independent stdlib checks. It did not rebuild Lean, rerun the native harnesses, load model weights or access a GPU. The [cancelled macOS job](https://github.com/Moissanite-Labs/weft/actions/runs/52126193915/job/161182193366) corrects the digest's all-green description.

## 1. Walsh rounding and the two Steiner constructions

### Stage A. Integer points in a fibre

For $H_{sx}=(-1)^{s\cdot x}$ on $\mathbb F_2^m$, choose rows $S$. Given integral $w,d$, $H_Sd=0$ and positive integer $q$, seek an integral $z$ between the coordinate floors and ceilings of $w+d/q$ with $H_Sz=H_Sw$. Integer coordinates are fixed. Absolute determinants of **nonzero maximal minors** must all agree. The original Walsh matrix need not have all square minors in $\{0,\pm1\}$.

### Stage B. Where exact rounding fails

On a minimally dependent column set, take a primitive integer null vector $g$. If $|g_i|=a>1$, any admissible rounding of $g/a$ is supported there and is an integer multiple of $g$. Coordinate $i$ must equal $\pm1$. This is impossible. Conversely equal nonzero basis volumes allow normalisation by a column basis. The resulting matrix is totally unimodular, so a feasible integer-bounded fibre has an integer vertex.

[Main.lean](work/src/math0_Main.lean) proves safety iff construction iff no forbidden projection minor. The moves are affine equivalence, complement, embedding in a hyperplane, taking a projection preimage and union of complementary linear subspaces. Minors use complements and quotient projections along nonzero directions. The excluded family $O_m$ exchanges one point of a hyperplane with one outside for $m\ge3$. The other types have sizes 6, 10, 8 in dimension four and 15, 17 in dimension five. The proof reduces large dimensions to a codimension-two flat obstruction, with finite orbits through five. Lemma 1.1 connecting safety, unimodularity and regularity is a paper proof.

**Derived corollary.** For the rows of all weights at most $k$, $k\ge1$, the cut is safe exactly when $m\le k+1$. Below that boundary the matrix is full. At $m=k+1$ the nullspace is the parity line with primitive entries $\pm1$. For $m\ge k+2$ use the following circuit on a face and fix all other bits.

- At $k=1$, rows `0,1,2,4` on three bits form $O_3$. Their 70 maximal minors have absolute values 0, 8 and 16 with frequencies 12, 56 and 2. The vector $(2,-1,-1,0,-1,0,0,1)$ has five nonzero entries, restricted rank four and no admissible rounding after halving.
- At $k\ge2$, take $g(x)=(-1)^{|x|}(x_1+x_2+x_3-1)$ on $k+2$ bits. Low-degree monomials and low-weight Walsh rows span the same space over the rationals by $(-1)^{x_i}=1-2x_i$. A null vector is parity times an affine function. Vanishing on the zero layer kills the unused coefficients and forces the first three equal. Thus this primitive vector spans the dependence on its support. It contains 2 in absolute value. Restricting the ambient rows to the chosen face leaves the same row span.
- For $k=0$, only the total is fixed. The fractional parts sum to an integer. Round that many nonintegral entries up and the rest down.

[Exact checks](work/rays.py) cover the three-bit obstruction and the second family through $k=7$. This separates unique proportionality from integer rounding. The latter can fail even when the former holds. A full signed, normalised 64-wide transform preserves real inner products. Its quantiser can still change every projected value.

### Translation, gluing and the obstruction to a rigidity transfer

Theorem 2 concerns labelled regular matroids invariant under all translations of a finite abelian 2-group. The character row set is unique up to translation. The general proof uses Seymour, Whitney and representation uniqueness. The authors report 1,671 regular labelled cases over 11 nontrivial groups through order 16. In a cyclic group one parity class is complete or absent and the other recurses. For exclusion, the occupied and doubly occupied classes modulo the half-order must both pass one level down while the set itself fails.

[The independent count](work/hubs.py) gives 12, 44, 172 good sets and 4, 144, 10,880 excluded labelled sets at orders 4, 8, 16. The reported cyclic affine-orbit counts 1, 10, 119 leave 57 noncyclic orbits out of 187. The parity rule uses the cyclic subgroup chain. Extending it to multiple order-two subgroups would require testing every quotient.

Write the oriented edges of each Steiner triangle as $t_1+t_2+t_3=0$. In a private plane take $x_1+x_2+x_3=0$ and replace the old triangle by $x_j,y_j=x_j+t_j$. The nine columns before deletion represent the dual of the cycle matroid of $K_{3,3}$. Gluing along the triangle and deleting it is a regular 3-sum. The pair differences recover all old edges and each block contributes two private dimensions.

| Rebuilt from [signed columns](work/src/math0_m1_steiner_hubs.json) | Lines | Elements | Rank $n-1+2L$ | Supplied symmetries | Edge orbit / orbit with swaps | Whole-triple assignments / with connectivity 2 |
|---|---:|---:|---:|---:|---:|---:|
| Fano, $K_7$ | 7 | 42 | 20 | 168 | 21 / 42 | 2,185 / 28 |
| Affine plane, $K_9$ | 12 | 72 | 32 | 432 | 36 / 72 | 531,439 / 48 |

Every signed column matched. Ranks over $\mathbb Q$ and $\mathbb F_2$ agree. Contracting all private triples gives the clique, with a noncographic $K_5$ minor. The other listed contractions recovered all 512 subset ranks of the nine-element nongraphic dual in **each** hub. Swapping the three pairs on one line is a binary linear shear. Point permutations alone have two orbits.

For assignments keeping each triple intact, let $A,B$ be whole lines on opposite sides and $C$ the split lines. The rank excess is $2|C|+r(A)+r(B)-(n-1)$. The enumeration counts each split line once regardless of orientation. Minimum 2 in both systems. Two split triples give independent common vectors. With just one, move the singleton to its partners. Rank excess cannot rise. If a side shrinks to one element, the original side had size two, impossible with only one split triple and all others whole. These steps supply the argument beyond the enumerated assignments. Regularity uses 3-sum closure. Theorem 3 is paper and Python work.

**Failed identification.** [Definition#55](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/55) uses the derivative of squared edge lengths. With the first three points noncollinear, a $K_{3,3}$ stress exists iff all six points lie on a conic. For $(i,i^2)$, $0\le i<6$, the rigidity rank is 8. Raising the last ordinate by $1/1000$ gives 9. The cographic rank stays 4. Incidence survives the perturbation, while the derivative changes. A useful next certificate is the circuit corollary above, with an explicit fixed-face lift and a test deleting the coefficient-2 point.

## 2. Signed arrays, winner tables and a sharp threshold for review

### Stage A. The array annihilates an entire score space

An order-$k$ array $L$ has zero inner product with every square-free monomial of degree at most $k$, including 1. Its positive count $p$ counts corners, irrespective of weight. Work on the union of the finitely many relevant coordinates and extend by zero at unobserved corners. Repeated or complemented coordinate patterns do not increase the degree. Write $B=2^k$, $T=5B/4$, $U=11B/8$.

By splitting on any varying coordinate, both nonempty slices have order $k-1$, hence $p\ge B$. A smallest nonvanishing marginal alternates along each selected bit. For $k\ge2$ and $p<T$ this forces one parity cube on $k+1$ pivots with constant, copied or complemented remaining bits. For $k\ge4$ and $p<U$ there are only the following forms up to scale and symmetry.

| Array with $\chi=(-1)^{|x|}$ | Bits | Positive / negative counts |
|---|---:|---:|
| $\chi$ | $k+1$ | $B/B$ |
| $\chi(x_1+x_2+x_3-1)$ | $k+2$ | $T/T$ |
| $\chi(x_1+x_2+x_3+x_4-2)$ | $k+2$ | $T/T$ |

The product of parity and the five-bit sum less 2 attains $U$. The bounds are strict. For $k=2,3$ set $C_k=T$, and for $k\ge4$ set $C_k=U$. Below $C_k$ containment of one listed positive set detects a non-face. The categorical version uses indicators, with a third observed level already costing $3B/2$ positive points across slices.

### Stage B. A contradiction needs positive balance

Each observed point has one winner. Each token's array must be nonnegative on its wins and nonpositive elsewhere. The arrays annihilate scores separately and sum to zero at each corner. Pairing them with strictly winning scores would give a strictly positive total and zero simultaneously. Gordan's alternative supplies the converse. The passage to real weights and continuity for breaking ties are external to Lean.

Below the cap on **each** winning class, sign-compatible arrays are proportional. Draw an edge from a negative token to the positive one at each covered corner. A core group is closed under those edges, strongly connected, and admits strictly positive ray multipliers giving pointwise zero. Strong connectivity alone cannot certify balance. Restricting a solution to a closed component preserves balance. Subtracting the largest common positive multiple proves uniqueness there. For unit rays, one positive and one negative tile each covered point.

Disjoint core groups give equal repair and disjoint packing numbers, one per group. Minimum deletion cost is the sum of the cheapest point in each core. Beyond the cap, the lifted two-label example with $2B$ wins each needs two repairs but packs only one obstruction. The [study](work/src/interp_THEOREM_AND_PROOFS.md) also reports 126 pairwise-passing failures among 4,140 three-switch tables. A two-label diagnostic misses some multilateral contradictions.

A separate count needs no small-class assumption. Every active token consumes at least $B$ **disjoint** wins, so at most $2^{m-k}$ can be active on $2^m$ corners. Reflected Gray cycles attain it, and deleting any corner restores explainability. At $(m,k)=(4,2)$ the replay found four active rays with four wins each, 16 point balances and rank three. The winner cap and the active-token bound have different quantifiers.

### New exact pairs

On $m=k+2$ bits take $s=|x|$, $t=\lfloor m/2\rfloor$ and
$$
L_j(x)=(-1)^{s+t}(s-j),\qquad j=t,t+1.
$$
The two middle layers are either zero or negative. Elsewhere both signs agree. Each array has order $k$ because multiplication by parity complements the Walsh indices of an affine factor. Its zero layer forces all affine slopes equal by single-bit exchanges and fixes the intercept. Each support therefore has nullity one. The two supports differ, so the arrays generate different circuit rays.

| $k$ | $m$ | Positive layers | Shared wins | $3B/2$ | Support sizes | Moments checked per array |
|---:|---:|---|---:|---:|---|---:|
| 5 | 7 | 0, 2, 5, 7 | 44 | 48 | 93, 93 | 120 |
| 6 | 8 | 1, 3, 6, 8 | 93 | 96 | 186, 200 | 247 |
| 7 | 9 | 1, 3, 6, 8 | 186 | 192 | 386, 386 | 502 |
| 8 | 10 | 0, 2, 4, 7, 9 | 386 | 384 | 772, 814 | 1,013 |

Moving the two adjacent zero layers with the dimension keeps the positive sets identical. At order five the example meets $U$ exactly. At six and seven the examples lie above $U$. None contradicts the published strict bound. [The check](work/rays.py) evaluates every moment by summing over supersets, verifies the zero-layer ranks, checks independence and sweeps adjacent internal thresholds through $k=11$.

### Proposed paper proof in arbitrary dimension

**Claim.** For $k\ge2$, put
$$
D_k=\min\left\{3\cdot 2^{k-1},\; 2^{k+1}-\binom{k+1}{\lfloor(k+1)/2\rfloor}\right\}.
$$
If $0<p(L)<D_k$, every order-$k$ array supported on $\operatorname{supp}L$ is proportional to $L$. Hence two nonproportional arrays compatible with the same winner set require at least $D_k$ wins. This extends the one-ray step only. Provided one finds the rays by solving the signed linear system, the balance and repair proof then applies under the larger strict bound. It supplies no larger list of forms. It is an independent derivation for review.

**Reduction.** Suppose a two-dimensional space $E$ of order-$k$ arrays is supported on $\operatorname{supp}L$ and contains $L$. A sufficiently small generic perturbation inside $E$ keeps every nonzero sign of $L$. For any finite list of linear evaluations it can avoid all zeros that are not forced on $E$. Call this perturbation $F$. Summing out coordinates cannot increase the number of positive points. Conditioning on $c$ bits lowers the guaranteed order by at most $c$, since the indicator of that slice has degree $c$.

**A bound on $k+2$ bits.** Every projected array there is parity times an affine function. If all slopes are nonzero, flip bits to make them positive, keeping an overall sign. Pair along the smallest slope $a$. For a pair to have no positive endpoint, the parity on the other bits must have one fixed sign, and the affine value at the lower endpoint must lie in $[-a,0]$. Two comparable distinct subsets of that parity differ by at least two bits, changing the value by at least $2a$. The bad pairs form an antichain.

A random ordering of the $k+1$ other bits visits a fixed subset of size $j$ as a prefix with probability $1/\binom{k+1}{j}$. At most one bad subset can occur on that chain. There are at most $\binom{k+1}{\lfloor(k+1)/2\rfloor}$ bad pairs, yielding the second term of $D_k$. If some slope vanishes, flipping that bit exactly exchanges positive and negative values. Thus their counts agree, including for the zero array.

**The degree-$(k+1)$ moments separate $E$.** Otherwise take a nonzero $G\in E$ with all those moments zero too. Choose a smallest coordinate set $J$ with nonzero Walsh coefficient of $G$, so $|J|\ge k+2$. Its marginal on $J$ is pure parity times a nonzero constant. The generic marginal of $F$ on $J$ therefore has full support. Sum further to any $k+2$ of these bits. With all slopes nonzero the antichain bound suffices. With a zero slope, at least half the cells are nonnegative, and **every zero cell also needs a positive summand** because the previous marginal has full support. This costs at least $2^{k+1}$ positive points. Both outcomes contradict $p(F)<D_k$.

**Choose two independent moment functionals** on $E$ on sets $S,T$ of size $k+1$ minimising $d=|S\setminus T|$. Write $C=S\cap T$, $X=S\setminus T$, $Y=T\setminus S$.

1. If $d=1$, projection onto their union gives two independent affine factors after stripping parity. A generic factor vanishes only at common zeros. Two independent affine equations either have no common solution or determine two pivot bits given the rest. There are at most $2^k$ common zeros. Nonzero slopes give the antichain bound. With any missing slope at least $(2^{k+2}-2^k)/2=3B/2$ entries are positive.
2. If $d\ge2$, every moment replacing one bit of $X$ in $S$ by one of $Y$ vanishes on $E$. Its set is closer than $d$ to both $S$ and $T$, so a nonzero functional would have to be proportional to both. Sum to the union and fix any values of $C$. The $X$ and $Y$ marginals are each nonzero multiples of parity on their $d$ bits. Only the full moments on $S$ and $T$ survive in them. Each has $q=2^{d-1}$ positive positions.

In the second case fix $j\in Y$. The signed sum over columns with $y_j=1$, viewed as a function of $x$, is a constant multiple of the $X$ marginal. Indeed, all its moments on at most $d-2$ bits vanish by order, and those on $d-1$ bits vanish by the replacement argument. Denote the ratio by $p_j$, which need not be a probability.

A row with positive sum and exactly one positive entry must put that entry on side 1 if $p_j\ge1$ or side 0 if $p_j\le0$. For $0<p_j<1$ both sides require a positive entry. Consequently all such singleton rows use the **same column**. If the slice contains $q+e$ positive entries, at most $e$ positive-sum rows are nonsingletons. After reserving the singleton entries, at most $2e$ positive entries remain. The $q$ positive-sum columns require $q\le1+2e$. Since $q$ is even, $e\ge q/2$. Multiplying by the $2^{k+1-d}$ slices gives at least $3B/2$ positives. This exhausts the cases.

**Sharpness and interpretation.** For two sign-compatible arrays, their sum has the union of their supports and at most the prescribed number of wins. Apply the claim to that sum. The adjacent middle-layer pair attains the binomial expression by the alternating partial-binomial identity. The ratio of the central binomial coefficient to $2^{k+1}$ is nonincreasing and first falls below $1/4$ here at $k=8$. Thus $D_k$ is 5, 10, 22, 44, 93, 186 for $k=2,\dots,7$, then $3B/2$.

At the latter boundary, $\chi(x)(x_1+x_2)$ and $\chi(x)(x_1+2x_2)$ on $k+2$ bits give independent arrays with exactly the same $3B/2$ wins. This establishes sharpness for proportionality. These two need not be extreme rays. No conclusion about the first gap between repair and packing follows.

**Falsifiers.** A lower positive count with support nullity at least two would refute the proof. The ten-bit check covered 42,040 nonzero affine forms with sorted slopes in 0 through 4, both orientations and integral intercept cuts between the extrema. Exactly 96 had a missing slope and fewer than 384 positives. Each had more than 256 zeros. Among forms using every slope, 126 attained 386 and none fell below. The useful formal targets are the full-support projection lemma and the singleton-row count, separately from the array classification.

## 3. Frozen ReLU edits

### Stage A. Equality at each anchor

Fix a finite nonempty set of distinct anchors and a linear readout $C$ without zero columns. For edit indicators $z_i$ the observable is
$$
F_a(z)=C\left[\operatorname{ReLU}\left(Wa+\sum_i z_iD_i a\right)-\operatorname{ReLU}(Wa)\right].
$$
Safety means zero at every anchor. Equivalently the activation change lies in $\ker C$. Repeats count as separate edits. The index is the least positive order through which checking **all** subfamilies suffices for every family. It is governed by the largest minimal failure, or infinity if unbounded.

For one nonzero anchor write $P,Z$ for the positive and zero rows of $Wa$, and $R=\{y\in\ker C:y_Z\ge0\}$. A negative preactivation, a direction in $R$ falling on $P$, or a nonzero nonnegative kernel vector supported on $Z$ gives infinite order. Otherwise the order is 1 for $R=0$ and 2 in the remaining case. Independent anchors allow independent preactivation choices. A bias appends 1 to each input, converting affine independence to linear independence.

| Setting | Attainable values and evidence |
|---|---|
| Independent anchors, or affine independence with bias | 1, 2, infinity by the single-anchor alternatives |
| Affine dependence with bias | All positive integers and infinity. General construction and rank bounds on paper |
| Antipodes without bias | Every finite $h=N+1$ by the explicit integer family |
| Rank two in a closed half-plane containing both boundary rays | All positive integers and infinity. The general extension is on paper |

For antipodes the paired rows start at $2-j$ and $j-2$, $0\le j<2N+5$. Move them by $+2,-2$. Pair differences fix the slope, three-point second differences force linear segments, and the last output fixes the ends. Safe weights have an integer displacement tag in $[0,N]$. Adding $N+1$ unit tags crosses the limit. There are $4h+6$ rows and $3h+4$ outputs.

### Stage B. The degree of the selection function

Each row touched by at most $b$ edits depends on at most $b$ Boolean variables, even when the activation crosses zero. Every higher mixed difference vanishes, since some switch is missing. This is exactly `alternating_ignores` in [definition#58](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/58), used there to annihilate payments missing one report. Fixed linear combinations preserve the bound. Inverting the subset sums recovers all coefficients from subsets of size at most $b$. This is also the order-$b$ score space of Section 2.

On an index-$h$ host the upper bound is $\min(b,h)$. When $h$ copies of one edit realise a minimal failure, partition those copies into $\min(b,h)$ nonempty blocks. Every proper choice uses at most $h-1$ copies. This proves sharpness **on those hosts**. The allocator's reported shortfalls 0, 4 and 2 concern placement feasibility. They cannot be inferred from the degree.

[Independent checks](work/operators.py) evaluated 12 antipodal hosts ($h=1$ through 12) and the six other [fixtures](work/src/weft_d1_certified_hosts.json). First failures were 3 for the biased line, 2 and 3 for the half-plane, 2 each for the positive triangle, square and interior point. With $b-1$ singletons and one remaining block for each $1\le b\le h$, 16,408 subset checks including empty and full passed. This checks the lower witnesses. The upper claims use the proof or certificate trees.

**Controls and next experiment.** A disjoint pair of edits reducing a score of 6 by 2 each preserves a win over 3 singly and loses jointly. Exact output equality was absent. A tolerance $\epsilon>0$ also allows $p$ steps of $\epsilon/(p-1)$ to pass every proper check and fail together. For a row cap of one, put the steps on separate active rows and sum them. Joint changes to $C,W$ invalidate the frozen readout argument.

[Weft-loom#74](https://github.com/Moissanite-Labs/weft-loom/pull/74) preserves two lateral readouts by mirror cancellation at matched gains. Writing $C_\perp$ for those rows, $C_\perp\Delta=0$ implies safety for another linear readout only if it kills the allowed residual directions too. Ridge tied on drift and won task loss on 16/16 seeds. Mirror smoothing beat independent rounding on drift on 16/16 but lost on task loss on 9. With unequal scales every mirror cut leaked. A full-output test must retain the task row.

Conjecture D asks for the independent/dependent dichotomy on distinct nonzero rays **without bias**. The positive triangle $e_1,e_2,-e_1-e_2$ at $h=3$ is a specific gap. Search rational weights and an edit with two safe copies and a failing third. Then require a certificate for every safe activation pattern giving an additive tag bounded by 2 or another universal upper proof. A fourth-order minimal failure defeats that candidate. A failed search does not refute the conjecture.

## 4. Serial ties-to-even, sign splitting and lookup tables

### Stage A. Equality of transfer maps

Centre the spacing change at zero in units of the finer spacing. Legal offsets are nonpositive integers and positive even integers. $R(y)=y$ on legal offsets. For positive odd $y$, round to $y-1$ in residue 1 modulo 4 and $y+1$ in residue 3. A letter acts by $T_a(x)=R(x+a)$, a word by ordered composition.

**The opening of the PR and the digest reverse the definition.** The [theorem text](work/src/kernels_THEOREM_AND_PROOFS.md) and [Lean statement](work/src/kernels_Complete.lean) use $w\ne v\Rightarrow\exists x:T_w(x)\ne T_v(x)$. Identical results from all starts constitute a collision. Starting at 2, $(3,5)$ and $(5,3)$ give 8 and 12. The alphabet is free. Order independence would require a different test.

For two words let $N$ bound both sums of $|a|+1$ over letters. Equality on legal starts in $[-N,N+3]$ tests equality everywhere in this one-boundary model. A real format needs room, for example $4N\le B$ and $2N+3<B$ in the quoted bridge. Crossing a second boundary can split an equal pair.

### Stage B. Injectivity, followed by a row count

Zero equals the identity letter. Mixed signs admit distinct zero-sum anagrams with one map. With a single sign one can reconstruct the word from changes of the transfer function or the multiplicities of negative outputs, except for the classes below. Residues $z,u,e,d$ mean 0, 1, 2, 3 modulo 4 on **positive magnitudes**. Literal 1, 2 and 3 mean the actual magnitudes. Repeated letters described as distinct have different values.

| Positive set | Forbidden configuration | Negative set | Forbidden magnitudes |
|---|---|---|---|
| F1 | Two distinct $z$ | N1 | Two distinct evens |
| F2 | A $z$ and two distinct nonmultiples of four congruent modulo $z$ | N2 | An even $m$ and two distinct odds congruent modulo $m$ |
| F3 | A $z$, an odd, and a different nonzero residue class | N3 | 3, a $z$ and a $u$ |
| F4 | Two distinct odds in one class and a letter of another nonzero class | N4 | 3 and an $e$ |
| F5 | Odd $a$ and $2a$ | N5 | 1 and 2 |
| F6 | $u,d,e$ with $e\equiv2u$ or $2d\bmod(u+d)$ | N6 | 3 and two distinct $u$ |
| F7 | $u,d$ and two distinct $e$ congruent modulo $u+d$ | N7 | 3, a $u$ and two distinct $d$ congruent modulo $u+3$, possibly including 3 |
| F8 | A $d$ and either 1 or 2 | | |
| F9 | 1 and two distinct $e$ | | |
| F10 | 2, a $u$ and an $e$ other than 2 | | |

[Integer enumeration](work/rounding.py) rebuilt minimal forbidden subsets and propagated them through all $2^{20}$ masks per sign. It independently compared the two supplied words of every minimal obstruction on the sufficient window. Upward there are 25 pairs, 523 triples and 1 quartet. Downward there are 51, 122 and 2. Free totals including the empty set are **611 and 2,749**.

- $6,5,7,5$ and $18,5$ coincide on the single-boundary model. All proper subsets of $\{5,6,7,18\}$ pass. At $2^{25}-16$ the FP32 words differ, `4c000002` against `4c000001`.
- $-3,-5,-3,-7$ and $-3,-15$ coincide. The negative quartet with magnitudes 3, 5, 7, 15 is minimal, as is 3, 7, 9, 19. The pair $\{1,3\}$ and the set $\{5,7,9,13\}$ pass downward only.
- For fixed length the zero singleton is exceptional. For mixed magnitudes 1 through 32 the recomputed drift signs were 376 negative, 272 zero, 376 positive. At offset 2, $(3,-3)$ gives 0 and $(-3,3)$ gives 2. Yet $(-3,-3,3,3)$ and $(-3,3,-3,3)$ agree for every legal start. Collision and order sensitivity coexist.

**The zero-error interface.** Send a summary of $n$ letters before the receiver supplies the starting offset. The communication matrix has words as rows and offsets as columns. Distinct rows require distinct messages, exactly the interface operator in [definition#53](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/53). For a finite free alphabet the number of rows is $|A|^n$, hence a fixed-width message or the longest prefix-free message needs at least $\lceil n\log_2|A|\rceil$ bits. Enumeration attains it. A known starting value, externally delimited variable-length messages or a permitted error changes the problem.

For $\{a,2a\}$ with $a$ positive odd, normal-form substitution gives fibres of size $\binom{s}{j}$ with $0\le j\le s$ and $1+3s\le n+j$. Every allowed size occurs. At $n=10$, for $a=1,3,5,7$ and the dual $-1,-2$ the counts at sizes 1, 2, 3, 4 were 724, 103, 30, 1. That makes 858 maps on 1,024 words. The duality preserves multiplicities, not membership. The restricted 757 rows still require 10 fixed bits. Eleven rows require four. The duality, explicit mixed construction and coding step have paper components.

### Exact sign-split test

The Gaussian table in [the local decoder](../dory2_4b_lut4_rtx3080/dory_lut4.py) is symmetric with **no zero**. Reading its decimal literals as fractions gives primitive common denominator 4,096. Its positive numerators are
$$
526,\ 1589,\ 2690,\ 3860,\ 5144,\ 6628,\ 8472,\ 11192.
$$
This test fixes the fine spacing to $1/4096$ and uses unit multipliers. The nonzero product alphabet in an actual dot product also depends on activations, group scales, product precision and exponent. Changing the unit changes the arithmetic question.

| Magnitudes offered | Free positive subsets | Free negative subsets | Subsets free in each separate sign | Largest common size |
|---|---:|---:|---:|---:|
| 1 through 7, sign-magnitude nibble after removing zero | 24 | 29 | 21 | 3, only $\{5,6,7\}$ |
| 1 through 8 | 34 | 39 | 28 | 3 |
| 1 through 15, separate sign bit | 210 | 541 | 136 | 4 |
| Eight Gaussian integers above | 33 | 16 | 16 | 2 |

Every count includes the empty set. For the Gaussian integers, the only odd is 1589. Downward, at most one even may accompany it. All seven odd-even pairs pass upwards too. In particular 3860 and 5144 commute for either sign, confirmed on the full comparison window. They trigger F1 and N1. A signed nibble with a zero code also fails the identity-letter test. Zero padding for fixed execution length is harmless when the padding is outside the logical word.

**Engineering implication.** A design demanding free subalphabets must separate signs or otherwise recode them and remove zero from the alphabet. Each subalphabet still needs its own pattern test. Serial IEEE addition itself requires no such split. Splitting loses interleaving information even when both halves are free. To reproduce the original serial answer one must keep the ordering or prove equality on the actual input domain. The proposed split is an experimental alternative with a measured error, never a certificate of serial parity.

### Replay and peer handoff

The [recording](work/src/kernels_k2_m1max_fp32_witness.json) has 16 paired cases with left, right and pre-summed controls, giving 1,200 outputs per arm. Seven panels contain 1,024 words each over 239 seed positions summed across panels, giving 244,736 more. The integer replay rounds each positive integer intermediate to the current FP32 spacing, including the second boundary, then encodes the bits directly.

| Letters | Starts | Distinct length-ten rows |
|---|---:|---:|
| $(-5,-7),(-3,-5),(-3,-7)$ | 43, 33, 43 | 1,024 each |
| $(-1,-2)$ | 18 | 858, falling to 757 on multiples of four |
| $(-2,-4)$ | 28 | 11 |
| $(1,2),(3,5)$ | 22, 52 | 858, 1,024 |

All 245,936 expected outputs per arm matched the evidence available. All four arms provide raw pair outputs. Only scalar ARM64 and Metal add store raw panel rows. Metal FMA by one and Metal matrix multiply store panel digests and counts. All 28 panel digests matched the independently concatenated lowercase hex rows. The [runner](work/src/kernels_k2_m1max_runner.mm) checks the matrix tile's repeated rows. The [shader](work/src/kernels_serial.metal) performs five ordered $8\times8$ block updates for an $8\times40$ by $40\times8$ product. Output agreement does not identify the internal reduction order or a speed.

[serial.cu](work/src/kernels_serial.cu) supplies two kernels, no host launcher. For the future RTX 3080 `sm_86` run after the CPU and Lean work drains, generate 11,333 tiles per arm in runner order. Use 32 lanes, right-pad terms with zero, repeat the last seed on unused lanes and discard those lanes. Keep FTZ and implicit contraction off. Compare raw add and explicit FMA-by-one outputs separately. A mismatch record needs the case, seed, term prefix and both bit patterns. CUDA, NEON vector addition and AMX remain unexecuted here.

## 5. Commutator closure, contraction and finite refresh

### Stage A. The same perturbation enters twice

For $g\ne I$ in $SU(n)$ let $a=PgP^{-1}$, $b=QgQ^{-1}$, with $aba^{-1}b^{-1}=g$. Set $W=PQ^{-1}$ and $T_x=I-\operatorname{Ad}(x^{-1})$. On the real tangent space the repeated-input derivative is
$$
S=U+V=\operatorname{Ad}(ba)(T_a\operatorname{Ad}Q-T_b\operatorname{Ad}P),\qquad
\operatorname{rank}S=\operatorname{rank}(T_a-T_b\operatorname{Ad}W).
$$
Closure lets the same derivative recur. The outer and right invertible factors preserve rank. Dropping them in a power or eigenvalue test is unjustified. Independent input errors would instead give $Ue_1+Ve_2$. A common error gives $Se$. Contraction asks for $\rho(S)<1$. Finite first-order refresh asks for $S^k=0$ with $S^{k-1}\ne0$.

### Stage B. What is actually small?

For $SU(2)$, $c=\cos\theta$, axis dot product $d$, and gauge phases $t,u$, closure requires $2(1-c)(1+c)^2(1-d^2)=1$. The determinant is $8c\sin\theta\sin(t-u)/(1+c)$. At nonzero $c$ the nilpotent condition further fixes $u=t+\pi$ and one of four real admissible roots of $N_9$. At zero there are eight gauges. Thus 12 rotation pairs, each with four lifts, have index three.

[Independent arithmetic](work/gates.py) checks irreducibility of $N_9$ modulo 7 and isolates the four stated roots near $-0.270759,-0.183214,0.252321,0.608500$. It checks the two [degree-37 polynomials](work/src/holosphere_h2_deg37_polys.json) modulo 227 and 47. Each bracket $(j-1,j+1)/32768$ has a sign change and a derivative of constant sign by a rational Taylor bound.

| Axis branch | Left endpoint, triple root $-1$ | Right endpoint, triple root $+1$ | Grid centres |
|---|---:|---:|---|
| positive | $-0.382754379193\ldots$ | $0.844740811832\ldots$ | $-12542,27680$ |
| negative | $-0.354737618450\ldots$ | $0.617381814558\ldots$ | $-11624,20230$ |

These are **open** intervals of existence of a contracting gauge. Identifying the entire interiors uses the authors' phase cover, 1,972 plus 18,470 cells and zero unresolved. Polynomial root checks alone do not supply that cover.

The two operator norms equal the spectral diameter of $g$. On a short containing arc of length $\phi$, bounding the commutator after subtracting the chord midpoint gives $4x(1-x^2)\ge1$, $x=\sin(\phi/4)$. A wide arc gives diameter at least $\sqrt3$. The upper closure endpoint $c_+=\cos\theta_+$ yields
$$
\|U\|=\|V\|\ge\sqrt{2/(1+c_+)}=\sec(\theta_+/2)>1038449/1000000.
$$
Substituting $2/(1038449/1000000)^2-1$ into $2(1-c)(1+c)^2-1$ gives a negative value on the decreasing branch. This checks the strict decimal bound. Equality in the secant bound is excluded for irreducible gates above dimension two.

The pointwise statement is weaker in $SU(3)$. For the transported unit vector $Z=\operatorname{Ad}(ba)H$ at $c=1/8$, each squared transposed response is $12c^2(1-c^2)=189/1024$. The sum of the two norms is $\sqrt{189}/16<1$. The raw vector gives a different test, with one square $8085/16384$. Operator maxima, a fixed direction and the radius of the sum cannot substitute for one another.

**Reported finite scans.** No contraction on all of $\mathfrak{su}(3)$ in $A_5$ (7,080 gates), $\mathrm{PSL}(2,7)$ (27,552) or $3.A_6$ (31,356 at one representative per contributing class, five of 16 nonidentity classes). The last count is $4608+2(4374)+2(9000)$. Radius one is a failure under strict contraction. Other subgroups remain outside this scan.

**Reported depth certificates.** Half-turns attain minimum index 4 with ranks $5,3,1,0$ for successive powers. A nearby irreducible gate at $c=1/1000$ has $\|S^{32}\|_F<10^{-14}$. This is a contraction certificate only. Irreducible swap gates ($W^2$ central) have rank four and minimum index 5. Four vanishing power traces force nilpotence on the image, so $S^5=0$. Excluding earlier extinction also requires a nonzero fourth power.

The [record](work/src/holosphere_h2_exact_receipts.json) gives a five-variable Krawczyk inclusion with box radius $10^{-45}$, contraction below $10^{-36}$ and a fourth-power entry of magnitude at least 3.552. The five equations impose trace closure in that family and the first four power sums. Outward rounding uses denominator $2^{320}$. This proves uniqueness within the certified box, with a separate lower-bound argument for the whole swap family. We did not rerun the interval solver or finite groups. Lean checks algebraic reductions. The geometry, unitary realisation and some group arguments remain paper steps.

### Independent rank control and next exclusion

For the $60^\circ$ rotation around $(1,1,1)$ choose
$$
W=\frac13\begin{pmatrix}2&-1&2\\2&2&-1\\-1&2&2\end{pmatrix},\qquad
a=\operatorname{diag}(u,u^{-1},1),\qquad 4u^4+2u^3-3u^2+2u+4=0 .
$$
Here $(8\cos\theta+1)^2=45$. Both cosine values are in $(-1,1)$. They give a real quadratic field and adjoining the nonreal $u$ doubles its degree. The replay verifies trace closure in that field. For $SU(3)$ trace determines the characteristic polynomial, since the second coefficient is the conjugate trace. Closure here means the commutator is conjugate to $a$.

Left multiplication of the rank test by $\operatorname{Ad}W$ gives $\operatorname{Ad}W\,T_a-T_a\operatorname{Ad}(W^2)$. Expanding on $u^j E_{rs}$ for $0\le j<4$ yields rational rank 20 out of 36, hence rank 5 over the field. The scalar line is killed, and complexification gives rank 5 on the eight real error directions. **$W^2$ is a three-cycle.** This is a control inside the solved permutation subcase.

For a nilpotent map in dimension eight, the number of Jordan blocks is $8-r$, hence $k(8-r)\ge8$. The two-eigenvalue nonswap bound $r\ge6$ requires at least four steps. The nonscalar eigenline-permuting bound $r\ge5$ requires at least three. Rank four alone permits indices 2 through 5. No rank calculation certifies contraction.

**Open test.** Restrict to closed irreducible gates with three distinct eigenvalues of $W$, $W^2$ noncentral and not permuting the eigenlines of $a$. Enforce unitary and determinant constraints, actual commutator closure and scalar common commutant. Exclude $S^2=0$ first. Any certified nonzero $5\times5$ minor excludes it. Where rank may be at most four, test entries of the actual $S^2$ on outward-rounded boxes. Preserve unresolved boxes. Recover the rotation as a rejected control and the swap certificate as a positive control before interpreting a search. Only a lower bound of 2 is supplied in the open family. Eight bounds the index **if** a nilpotent exists. Existence there remains unsettled.

## 6. Cross-checks against the other twelve studies

Every row below names the transported operation or the specific missing hypothesis. Links point to the pinned findings. The [evidence log](work/replay.txt) maps them to local paths.

| Source | Exact operation or obstruction | Consequence here |
|---|---|---|
| [definition 51](work/src/pr51_FINDINGS.md) | Two switching matrices give $(BA)^TH(BA)=9H/16$ for $H=((3,1),(1,1))$. The replay recovers $BA=((3/4,1/2),(-3/2,-1/4))$. | $BA$ is invertible. Periodic contraction gives no finite refresh. A commutator of the *group elements* does not turn the repeated-input derivative into a product. |
| [definition 52](work/src/pr52_FINDINGS.md) | Clean reversible path reach is $2^{s-1}$ nodes with $s$ pebbles. With $s\ge2$ minimum clean erasures are $\max(0,\lceil n/2^{s-2}\rceil-2)$. | A pebble stores a reachable intermediate under specified moves. A one-way transfer message answers every start. Equating these would require a simulator counting bits, recomputations and erasures. No energy floor follows from map count alone. |
| [definition 53](work/src/pr53_FINDINGS.md) | Exact interfaces need at least one message per distinct response row. A strictly mixing channel contracts TV by $\alpha^L$. | Apply the row bound to word maps. A strict contraction can remain invertible and preserve no exact label internally. A product with an untouched component changes the channel. |
| [definition 54](work/src/pr54_FINDINGS.md) | A bridge has outage share one, and a feasible post-cut divergence needs balanced components. Thomson slack is the energy of the deviation. | For graph incidence, deleting a bridge lowers column rank. Contracting the private planes recovers that representation on the clique. The two hubs have no global graphic realisation. Rank alone supplies no conductance, thermal limit or outage factor. |
| [definition 55](work/src/pr55_FINDINGS.md) | The stress criterion is conic dependence. Mirror-equivariant cuts preserve the centre under the stated balance assumptions, even when width doubles. | Kernel equality depends on the selected readout and coordinates. The rank-8 to rank-9 test in Section 1 separates the rigidity map from cographic incidence. |
| [definition 56](work/src/pr56_FINDINGS.md) | A nonnegative propagation matrix decays under a positive strict weighting. The fidelity ceiling is the largest $L$ with $q^L>a/A$. | A nonnegative nilpotent matrix has acyclic positive support, since a positive cycle survives powers. The signed derivative can cancel even on cycles. A finite threshold crossing cannot certify $S^k=0$. |
| [definition 57](work/src/pr57_FINDINGS.md) | Flow balances at every node, gradients have zero cycle sums, and optimal assignments admit no cost-reducing cyclic reassignment. The continuous short-time precision product has floor 2. | The Gray comparison reduces to impossible strictly increasing numbers along a cycle. In a weighted ray system pointwise balance is still needed. Short-time jump variance and long-run state variance have different definitions. |
| [definition 58](work/src/pr58_FINDINGS.md) | `Groves.lean` lines 296–367 and 462–466 use the full alternating difference. Each term missing one switch vanishes. The all-on indicator contributes one. | This is the same linear functional as the parity test and the highest edit interaction, up to sign. The voting, matching and quorum conclusions require extra hypotheses absent from the score table. |
| [weft-loom 73](work/src/pr73_FINDINGS.md) | For deterministic and private-random zero-error protocols, 0/432 narrow configurations and 144/144 full ones passed per protocol. Public random fingerprints had false matches. | Exact response rows explain the width result. A digest checks agreement on the recorded panel. It supplies no universal zero-error summary. |
| [weft-loom 74](work/src/pr74_FINDINGS.md) | Matched gains annihilate lateral drift. The task component can survive. Sixteen exact conics all lost the defect on a $1/1000$ perturbation. | Check the full readout or specify its projection. Distinguish a fixed anchor from all possible inputs. |
| [weft-loom 75](work/src/pr75_FINDINGS.md) | Recomputed $10q^L>1$ gives 44 at $19/20$ and 229 at $99/100$. False-positive reward reduced the first ceiling to 37 in the study. Both 229 and 230 lost all exact traces on 15/16 paired batches. | Decay under repeated positive multiplication is distinct from an exact zero power. A finite trace count cannot resolve either side near the ceiling. |
| [weft-loom 76](work/src/pr76_FINDINGS.md) | Fixed traffic and target give a skew perturbation of stationary flux. Scalar lag one is unchanged, while powers and the Poisson inverse change. | Test the requested observable separately. Reversal on mixing time is compatible with variance reduction. |

### Independent replay of the transport comparison

From all 128 rows of [samplers.csv](work/src/pr76_samplers.csv), [the rational check](work/operators.py) verified nonnegativity, row sums, $\pi P=\pi$, equal traffic and equal lag. It validated the supplied centred Poisson solution $(I-P)g=f$, $\pi g=0$, for state index minus its stationary mean. It recomputed $2\langle f,g\rangle_\pi/\langle f,f\rangle_\pi-1$ and every TV step up to the first worst-row distance at most $1/4$.

A fixed-traffic perturbation has $\Delta F^T=-\Delta F$ for $F=\operatorname{diag}(\pi)P$, hence $f^T\Delta Ff=0$. There is no analogous cancellation of all terms in $P^t$. At seed 101 the square has lag $4727/7280$ in both arms. Normalised variance drops from $19601/3367$ to $659857/131313$ and mixing moves from 4 to 5 steps.

Across 48 cyclic pairs variance fell **48/48**. Mixing took longer in **23**, tied in **24**, and improved in **1**. All 16 tree kernels were unchanged. Averaging the three cyclic graphs per seed gives 13 slower, 2 tied and 1 faster. The reported adjusted sign-test value $45/4096$ uses seeds. A separate routing control had every pair swap raise cost on 16 designed instances while a length-three rotation saved 1 through 7. That local-search failure does not refute the splice bound, which assumes bounded overlap and exact equality.

## 7. Paired hardware runs and the evidence to bring back

Use **[Moissanite-Labs/kernels#52](https://github.com/Moissanite-Labs/kernels/issues/52)**. The requested open lists for [kernels](work/kernels.issues.txt), [weft-loom](work/weft-loom.issues.txt) and [weft](work/weft.issues.txt) identify it as the cross-silicon directive thread. An expanded check also found weft#76, a separate paper baseline. The [snapshot](work/thread.json) has 43 replies. The [existing Metal v5.1 result](https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8104410594), [four-pass LUT4 result](https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8113911522) and [66-word gather result](https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8115613358) are the starting points.

The [directive](posts/directive_m1_max_next_wave.md) gives the five runs. The names and revisions below disambiguate the input artefacts privately. The estimated memory budgets still need measurement on the peer machine. The thread describes a 64 GiB host. A 32 GiB cap there is an emulation and must be labelled. Force materialisation before stopping timers because [MLX uses lazy evaluation](https://ml-explore.github.io/mlx/build/html/usage/lazy_evaluation.html). Its [shared memory model](https://github.com/ml-explore/mlx) does not eliminate working sets, page traffic or synchronisation.

1. **Serial FP32.** The M1 Max side adds NEON and AMX to the original four controls. Keep the same 32-term packing and bit oracle. Request raw outputs even for the matrix path. If the AMX backend cannot be confirmed, mark that arm unverified. A differing word falsifies parity on that input. On our side the corresponding future test uses the add and FMA kernels in Section 4. No job was launched or scheduled.

2. **Signed LUT4.** The [SphereMap-v3 four-pass record](../dory2_4b_lut4_rtx3080/FINDINGS.md) is Dory-2.0-4B, weights `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`. Apply the same sign diagonal then normalised $H_{64}$ to matched vectors. The Gaussian encoder uses group RMS then three least-squares refits and FP16 levels/scales. W8 protects down projections 1, 10, 38, 43, 45 and 51. The 590-window reference has 301,616 targets, PPL 16.0958 against BF16 15.5919, KL 0.055419 and top-1 agreement 88.32%.

   For an unambiguous ablation, round each product to FP32 once. Baseline is left-to-right addition. In the split path start two accumulators at zero, accumulate each sign in its original order, then add once. Compare the mixed-sign control starting at $2^{24}+2$ separately. Capture the first differing pass and downstream score deltas. The [second architecture](../gemma4_e4b_lut4_rtx3080/FINDINGS.md) already separates metrics. Plain Gaussian lowered PPL to 82.17 but KL rose to 0.4251 against IH-4 at 0.3028. With selective W8 the figures were 86.39 and 0.05948. A PPL gain alone cannot validate operation order.

3. **WD-CSD gather.** The [local v5.1 measurements](../wd_csd_triton_decode/v5_1_gqa_union/V5_1_FINDINGS.md) show 178.4 versus 1,517.8 microseconds for synthetic 128K Mode B and 75.8 versus 123.8 for the real 8K layer-five fixture. All 42 arms had zero recorded violations. Eager stage sums of 204.7 and 139.2 include launch gaps. Comparing them directly to captured end-to-end time would misattribute the gain. The existing peer run already reports 28 suites and 3,889,184 head-clusters. The 66-word microbenchmark measures a different access pattern.

   Replay matched query, key and value bytes, masks and scale. Separate the screen using the minimum anchor or the guarded mean, compact the union, apply the exact per-head mask, gather split-half INT4 values, then reduce. A layout permutation with inverse addressing must preserve each loaded word. Keep order fixed for that comparison. A different reduction tree requires its own error audit. The bound used by the [local oracle](work/src/verify_v5_1_exact_bound.py) is
   $$
   \|\Delta o\|_\infty\le \operatorname{diam}_\infty(V)\min(1,\mathrm{TV}_K+p_{\rm drop}+\mathrm{TV}_{\rm dot})+\sum_i\tilde q_i\delta_{V,i}+\epsilon_{\rm accum}.
   $$
   The TV term controls weighted values by their range, a direct finite-measure dual bound related to definition#57. A zero certificate violation permits nonzero drift. The [CPU rerun](work/wd_exact.txt) matched `b413d4000852`, five suites, eight counterexamples, 16 rejected faults and 256 exact bound instances. Require zero load differences and zero bound violations before timing the whole path.

4. **Bidirectional scoring.** [Nemotron-3.5-Decision-8B-BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16/tree/cb83b363e8cbef0b2345a5f656eee0c5fc820146) has 34 layers, width 4,096 and 32 query / eight KV heads. The [local inventory](../POST_DORY_FRONTIER_BLUEPRINT.md) counts 8,489,553,920 parameters, 15.8130 GiB BF16 and about 4.7007 GiB planned packed weights. Load the two paths separately on a 32 GiB budget. Preserve both state/question masks, designated readouts, noncausal attention and disabled cache. Score requests per second or time per request. An edit to a disconnected question must leave other readouts fixed if the mask excludes all paths. Check masks before attributing leakage to precision. The Boolean order test applies only to an explicitly constructed winner table.

5. **Expert residency.** [Qwen4-35B-A3B](https://huggingface.co/Qwen/Qwen4-35B-A3B/tree/c93e56b88723044caa5fb44d752795e41f7a0cc8) routes to eight of 256 experts. The [architecture inventory](../new_models_v7/NEW_MODELS_PIPELINE_PLAN.md) describes 40 layers and width 2,048. The more complete [tensor inventory](../POST_DORY_FRONTIER_BLUEPRINT.md) counts 56,823,261,808 BF16 scalars including extra embedding and prediction tensors, 105.8416 GiB. Its specific mixed-precision plan includes at least ten million embedding rows of width 2,048 at W8 and gives a lower bound of 36.5839 GiB. This rules out full residency on 32 GiB under that plan. It does not promise a fit on 64 GiB.

   Freeze expert IDs, weights, routing coefficients and token order. Page the same packed tables under the smaller cap. Compare resident and paged execution under the larger cap where possible. Record exact gathered bytes, output deviation, working set including scratch, faults and traffic per token. A changed route invalidates the paired timing. A pruned three-billion-parameter core is a separate system.

## Reproduction and staging boundary

From this scratch directory, `bash work/replay.sh` sets `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""` and invokes each check with `python3 -I -B`. The scripts use only the standard library. They read the pinned copies and local findings by relative path. [Replay output](work/replay.txt) and [prose checks](work/gate.txt) are retained separately. The PR records, digest and repositories were left untouched.

Five peer comments and one issue reply are staged in [posts](posts/). All six source threads already carry the disclosure in their opening bodies. Each staged file ends with the single footer explicitly requested for this handoff. Posting the drafts verbatim would repeat the disclosure on those pages. No reply, issue or GPU job was submitted.
