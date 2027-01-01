# LPI-485 · Phase 1 · Foundation-0/math0#625

**ESCALATE_TO_PROVER for A–D and Q. HOLD_NO_PR.** No structural gap or counterexample found within scope. Both routes to Q survive. U-2 is my proposed extension, pending independent review. No priority claim, formalization, draft or post.

## T0 · What the claim actually says

Sources include README, MANUSCRIPT (lines below), raw_625.json and [@ahrazzle](https://github.com/Foundation-0/math0/pull/625#issuecomment-8273051420). For generic real frameworks let d≥1, n₁≥…≥nₖ≥1, N=Σnᵢ, m=N−d−1, F=dN−C(d+1,2), H=ΣC(nᵢ,2), |E|=C(N,2)−H. T(x)=x(x+1)/2 for x>0 and zero otherwise, z_ij=n_i+n_j−m, t_abc=n_a+n_b+n_c−2m.

- μ = H−T(m).
- σ_c = Σ_{j≠c} max(0,T(z_cj)−n_j)−n_c.
- θ_abc = T(z_ab)+T(z_ac)+T(z_bc)−T(t_abc)−n_a−n_b−n_c for distinct indices.

**A, B and C (20–80).** If N ≥ d+2 and n₁ ≤ m, rank = F−δ with δ = max(0,μ,all σ,all θ) = max(0,μ,σ₁,θ₁₂₃). Omit the triangle for k < 3. Rigidity means δ = 0. Stress dimension is δ−μ. For N ≥ d+2 and n₁ > m, rank = |E| and rigidity requires exactly d singleton parts outside part 1, which suffices. For N ≤ d+1, rank = |E| and rigidity means complete. Q, D and S use free ambient m ≥ 1, independent of d.

[#518](https://github.com/Foundation-0/math0/pull/518) supplied Gale machinery and low-dimensional results. [#520](https://github.com/Foundation-0/math0/pull/520) gives small-complement independence, rank F−max(0,σ₁) when n₁,N−n₁≥d+1, necessity and classification through 16. Its Conjecture C assumes d≥17, N≥d+2, 2≤nᵢ≤d. [#541](https://github.com/Foundation-0/math0/pull/541) gives the subset maximum and settles k≤3, leaving k≥4. Here Maxwell forces n₁≤m since C(m+1,2) consumes the budget and another part costs ≥1. Thus G + (S + Q ⇒ D) ⇒ A ⇒ B, compressed by C, settles the implication without induction on d. This answers [Jung–Lew §7](https://arxiv.org/pdf/2504.01181#page=24) for k≥3, d≥2. No quantitative spectral conjecture follows.

## T1 · Audit of the two reductions

**90–110, G.** Stresses correspond bijectively to symmetric Ω with nonedge zeros and ΩP̂=0. The ones column fixes the diagonal. For full affine span, X spans ker P̂ᵀ and a left inverse Y gives S=YΩYᵀ, Ω=XSXᵀ. Nonedges test S against xᵤ⊙xᵥ. For product rank r, stress dimension is T(m)−r and F−rank R=H−r. On the full-rank open, eᵤ∈im X is closed and avoidable since m<N. Intersect the complementary opens with a maximal-minor open. Over an infinite field choose c∈ker Xᵀ avoiding all coordinate hyperplanes. Scaling rows by c preserves product rank, gives zero sum and permits completion to P̂. This realizes the lower bound.

**112–145, Lemmas 4.1 and S.** Within a part, independence uses nᵢ ≤ m, including equality. For its span Lᵢ, products including squares form a basis of Sym² Lᵢ. Write W_J for the kernel of summing these spaces on J, w(J) for its generic dimension and a(J) = Σ_{i∈J} nᵢ. Evaluating each component at dual basis vectors reads precisely the diagonal coefficients. One further evaluation at i changes the surviving supported dimensions u(J), for J containing i, to max(u(J)−1,u(J minus i)). Indeed a nonzero projection contains a nonzero polynomial, and one point avoids finitely many proper common zero loci. Splitting subsets by membership proves the recurrence for arbitrary counts cᵢ starting at zero. Generic evaluation tuples intersect the basis open, and finitely many minimal w(J) opens meet on the irreducible product of Grassmannians. Dualizing these bases gives the matching witness. Hence Dep has dimension max_J f(J), f(J) = w(J)−a(J), including f(∅)=0.

**147–171.** In a common adapted basis the intersection of symmetric squares is the square of the intersection. Generic pair and triple dimensions are positive parts of z and t, including zero. Star relations inject by their leaf components. The triangle boundary map has kernel (X,−X,X) on the triple intersection, costing exactly T(t) once. Thus w ≥ max(0,Mx,St,Tr), where Mx = Σ T(nᵢ)−T(m), St sums T(z) at the largest centre, Tr sums T(z) within the top triple less T(t). By annihilator duality w = Mx+q where q counts independent quadrics through the union. Specialization can increase w. A single configuration with small enough w therefore proves the generic upper bound. No rank-preserving specialization is assumed.

## T2 · Audit of Q and why four parts stop contributing

**173–215.** Polarization forces a spanning pair's intersection into the radical. In 6.2 the first two planes kill the diagonal blocks, the third forces a skew cross block, the fourth forces it to commute with a simple-spectrum diagonal, hence to vanish. Block congruence in 6.3 splits off 2b pivots and leaves the restriction to ker B. For 6.4, rank ρ forces max(0,ρ−m+a) ≤ b ≤ min(a,m−a,⌊ρ/2⌋), feasible iff a ≤ m−⌈ρ/2⌉. The rectangular block contributes b(m−b) parameters. Restriction of the symmetric block is surjective and leaves codimension T(m−a+b−ρ) there. Subtracting from T(m)−T(m−ρ) gives (6.2). With u=a−b, c=ρ−2b, g=⌈c/2⌉, T(u)−T(u−g) ≤ gu ≤ cu even across truncation. This yields γ_h(a)=T(a)−T(a−h), h=⌈ρ/2⌉.

**6.5 equality.** Over ℂ the rank stratum is one orbit. Equivariance gives constant fibre dimensions for both projections of each single incidence. Plane choices over fixed Q form a product. Projectivizing gives dim incidence ≤ dim 𝒢 + dim Σ_ρ − 1 − Σγ ≤ dim 𝒢−1. Even reducibility cannot give dense image. Intersect opens over finitely many ranks.

**219–250.** In 7.1 assume a₁+a₂≤m, ΣT(aᵢ)≥T(m), a₁≤m−h. For Φ(h)=Σγ_h(aᵢ)−T(m)+T(m−2h), ρ ≤ 2h gives the required direction even for odd ρ. For H₀=min(a₁,m−a₁), Φ(0)=0 and Φ(H₀)≥0 by saturation or cancellation of T(2a₁−m). On 0…H₀−1 the decrement of T(m−2h) is 2m−4h−1. Second differences are 4−#{aᵢ≥h+1} through H₀−2. If a₄≥H₀−1 use concavity. Otherwise the increasing tail of differences ends at most at m−2a₁ ≤ 0 when H₀=m−a₁, or 4a₁−2m < 0 otherwise. The tail descends to a nonnegative endpoint and the initial concave segment stays nonnegative. Missing summands count zero, H₀=1 needs no second difference, and beyond H₀ all terms saturate if that range exists. In 7.2 adding exactly the missing number of lines preserves pairwise disjointness generically and gives a square surjection. Restriction is injective.

**252–327.** For sorted sizes a in Q the full-space and disjoint cases include s=1. Otherwise b=m−a₁>0, τ counts sizes > b, v=Σ_{2…τ}(aᵢ−b), h=a₁−v.

- B1, h ≤ 0. Intersections of prescribed sizes can span L₁. The radical contains L₁ and the second plane surjects onto the quotient, so q=0.
- B2, h ≥ b. Strip direct intersections of total dimension v. Remaining dimensions h,b,…,b and tails ≤ b in h+b meet 7.2 exactly. Expanding T(x+y) cancels bv against Σ b(aᵢ−b) over overlapping leaves, leaving q=max(0,St−Mx) on this witness.
- B3, 0<h<b. Two parts alone cannot reach this interval. After removing v, the next two b-planes can share an extra b−h radical and span the quotient. In residual dimension 2h a fourth h-plane kills every quadric by 6.2, whether τ≥4 or τ=3 and a₄≥h. Equality belongs here. Generic complementarity and the four-plane condition hold jointly on intersecting opens.
- Otherwise τ=3 and the fourth is absent or smaller. Now h=−t₁₂₃, b−h=z₂₃. Three h-planes and the tails meet 7.2. The residual budget T(2h)−3T(h)=C(h,2) equals Tr−Mx before tail costs. This proves the upper bound including h=1.

**Why no K₄ term?** The cokernel dual is the degree-two part of the union’s ideal. Radical quotients reduce to disjoint interpolation or three pairwise complementary h-planes. Identifying halves by the third graph leaves alternating forms. A general fourth graph forces its operator to be self-adjoint for that form, making distinct eigenlines orthogonal and the form zero. Smaller tails interpolate up to exhaustion. This bounds all relations without assuming Čech exactness.

[CCG 4.3 and the expansion of (15)](https://arxiv.org/pdf/0909.3802#page=19) agree under n=m−1, mᵢ=aᵢ−1. The preprint's ambiguous sum in (ii)(c) means unordered distinct pairs, as the expansion shows. Its (b)/(c) overlap at Σ₁⁴ aᵢ=2m is harmless since T(h) already exceeds C(h,2). I used the preprint, without comparing the journal edition.

## T3 · Closing the maximum and testing its boundaries

**329–365.** Subtract a(J) inside Q. The zero branch needs only ∅, Maxwell takes all parts since T(n)−n=C(n,2)≥0, a fixed star takes precisely profitable leaves (zeros optional), a triangle discards all extras. Lemma 5.2 on those supports proves attainment. For a centre upgrade by t≥0, any profitable external leaf gains tz+T(t)≥t. A profitable edge to the new centre gains exactly t on reversal. Either pays the centre cost, or the old score was negative. Relabel any nonoverlapping pair first in a triple. Its score is bounded by the opposite star since t_abc≤z_ab. Otherwise replacing a by a larger part costs t, covered by the first overlap increment. Convexity of truncated T and t_abc≤z_ac pay the triple increment from the second. Equal sizes allow zero-cost swaps. Only maxima matter, including ties. This argument also preserves strict negativity of all scores when the leading tests are strict.

**345–351.** For n₁>m the complement size q≤d makes incident directions independent at each first-part vertex. The residual simplex supports no stress. With x=d−q the deficit is n₁x−T(x) plus missing edges inside the complement. Since n₁≥x+2 this vanishes exactly as B.2 states. At n₁=m there are d+1 neighbours and the argument stops. Here σ₁=μ=Σ_{j>1} C(nⱼ,2)−m and θ₁₂₃≤μ directly. Singletons cost no Maxwell budget and yield no positive leaf profit. A part of size two costs one and can profit when z=2. Neither requires a base case.

**Law 2 (33,56,359,367–412).** Clear 1/2 and use minor charts for inverses. The integer-polynomial wording is too literal. Work in characteristic zero, with no characteristic-two claim. Explicitly relabel a nonoverlapping pair ab. Keep N≥d+2 on the README's above-m clause and both guards on the PR iff. K(2,1,1) at d=2 has rank 5 but extrapolated σ₁=2. The manuscript handles it. Whole-graph ranks do not tabulate arbitrary edge subsets. I used recorded ranges for targeting without rerunning peer code.

## T4 · Independent exact controls

Run `python3 -I -B oracle_math0_625_astra.py`. Python builds temporary C kernels with cc on Linux. No repo code or data. Final run used 6.35 CPU seconds including compilation, exit 0. All 3009 comparisons per field passed, including repeated controls. Each prime 67108859 and 67108837 must match via forward elimination on edge rows and descending insertion of Gale products from separately drawn free vectors. Deletion adds a Gale constraint. N≤d+1 uses the empty dual kernel.

Nonzero modular minors lift. For originals Lemmas G and 5.2 or edge counts give matching upper bounds. For a surviving maximal minor, Schwartz–Zippel miss bounds per uniform draw are ≤1246/p primal and ≤930/p Gale by printed degree caps. Multiply across independent draws assuming survival at both primes. Seeds are fixed for replay. This cannot exclude bad primes or prove universality. S is sampled form rank tested against U-2, never an upper certificate.

43 focused originals and 3 deletions passed. The 180-case grid crosses d=17…28, k=4…8, n₁−m=−1,0,1 with balanced complement. All partitions N=3…10, d=1…N−2 gave 831 originals, 407 full stresses and 1952 deletions by part-size pair, 890 losing rank. At m=19 full squares on (13,12,10,i), i=1…4 gave w=(37,37,40,44), q=(2,0,0,0) across a₄=h=3.

| d | parts | μ,σ₁,θ₁₂₃ | edges | rank | S |
|---|---|---|---:|---:|---:|
|17|12,12,9,3|0,−3,0|459|459|0|
|17|13,12,7,4|0,3,0|459|456|10|
|17|13,12,10,2|0,−4,2|476|474|4|
|20|7,7,7,7,7|0,−7,−21|490|490|0|
|25|16,9,8,3,3,2,2,2|3,3,3|797|797|0|
|27|13,13,13,2|144,144,143|585|585|0|
|28|17,10,9,4,3,3,2,2|0,0,0|994|994|0|
|28|14,14,14,2,2,2,2,2|2,−12,3|1048|1047|8|
|28|15,14,14,13|−13,−15,−36|1175|1162|27|
|28|30 and 28 ones|outside|1218|1218|0|
|28|16 and 14 twos|outside|812|812|0|

## Forward unlocks · Separate audit deductions

### U-1 · Exact deletion rule, ready for review

Merge parts i,j to obtain B. For any edge e between them,
**r(G−e)=r(G)−[r(G)−r(B)=nᵢnⱼ]**.
The deleted block is transitive under within-part permutations. If one edge is a coloop, all are and their joint removal costs the block size. Conversely that full drop forces every single drop. Theorem A thus also decides redundant rigidity. At d=7, K(9,6,3) has 99 edges and rank 98. Deleting a 6–3 edge gives rank 97, deleting either other type gives 98. Simply clipping rank at the new edge count fails.

### U-2 · RE_ENTER_PORTAL_STRESS · proposed depth-two extension

For N≥d+2 I obtain **generic global rigidity iff n₁≤m and μ,σ₁,θ₁₂₃ are strictly negative**, omitting absent terms. For N≤d+1 use completeness.

Assume N≥d+2, n₁≤m and δ−μ>0. Otherwise maximum stress rank is zero. Take J the largest maximizer of f. It exists since w is modular minus a submodular span rank, so maximizers are union-closed. For J nonempty, §9 forces a maximizing star including all zero-profit leaves or an exact triple, since Maxwell loses. Thus one can enumerate centres and triples. J is empty exactly for strict tests.

On J, diagonal evaluation of W_J is onto since its kernel dimension is δ by the subset formula restricted to J and w(J)=a(J)+δ. Hence every stress form vanishes on all Lᵢ in J by pairing with these relations. Outside J, removing one diagonal evaluation in 4.1 cannot raise δ since every support containing that part was strictly below δ. The resulting relation space is unchanged, so no relation can have that single diagonal coefficient nonzero with all others zero. Equivalently its square lies outside the off-diagonal span. A generic stress therefore has every outside diagonal nonzero.

Fix generic J spaces and let Q_J be their vanishing quadrics. Put D=Σ_{i outside J} C(nᵢ,2). The stress fibre over generic outside vectors has dimension dim Q_J−D=δ−μ. For fixed form in Q_J the outside vectors with orthogonal rows within parts and nonzero norms cost exactly D conditions if feasible. Each next row enters the orthogonal complement of previous nonisotropic orthogonal rows, whose covectors are independent. Thus any proper closed subset of Q_J costs at least one extra dimension in this incidence and cannot contain generic stress fibres. Maximum rank equals that in Q_J. In particular empty J gives m. Nonempty J forces an overlapping spanning pair, hence a nonzero common radical.

Rank transfers to Ω by full column rank. On the constant constraint-rank open, existence of a stress of rank ≥r is open by kernel charts and minors. Lemma G's row scaling preserves form rank and realizes a maximal witness on the maximal rigidity-rank locus, and generic placements give admissible X there. Real and complex maxima agree by the same charts. Now apply [Connelly and Gortler–Healy–Thurston, Theorems 1.13–1.14](https://arxiv.org/pdf/0710.0926#page=3) requiring rank m. This proves the proposed strict test.

For nonempty J use §8 parameters **on J only**, R the sum of centre intersections. Positive q excludes 0, B1 and B3a, and w>0 excludes the disjoint case with q>0. In B2 all leaves overlap since an unprofitable leaf would contradict maximal value. After quotienting by the direct intersections the h-plane and complementary b-planes are generic in that chart. Indeed fix L₁ and the intersections. Each leaf modulo its intersection is independently a graph from a common complement into L₁ modulo that intersection, projecting freely onto maps into L₁/R. In B3b only the triple remains. Two b-planes now meet in dimension b−h disjoint from the first h-plane, and stripping it leaves three complementary h-planes. Thus B3b gives rank **4⌊h/2⌋** by the alternating block. So does B2 with h=b and three parts.

Otherwise B2 gives **2b**. Set l=|J|−2. Using the first two planes as axes leaves a cross matrix B of size h by b, with BᵀA alternating for each of l independent graph maps A. The solution dimension is hb−lT(b)>0 by 7.2. Rank b−j costs j(h−b+j) in B and saves lT(j) conditions on the maps, since symmetrization misses exactly the block on ker B. For j>0 cost exceeds savings. Divide by j and minimize h−b+j−l(j+1)/2 at 1 for l≤1 or b otherwise, excluding the skew case above. Hence lower ranks cannot fill generic fibres. The oracle tests this stronger prediction too, including d=12, (13,8,8), h=b=3 giving rank 4.

### U-3 · RE_ENTER_PORTAL_CUBICS · obstruction

Replacing T by dim Sym³ in Q fails. Four generic 3-spaces in dimension 5 give 40 products in dimension 35. Maxwell predicts 5 relations, star and triangle 3 each. All six pair lines give independent relations since at each vertex three distinct line cubes are independent (separate by linear factors). Both primes give rank 34, proving exactly six. Mixed cubic slots defeat polarization's radical step. This refutes only the Q analogue, leaving cofactor rigidity untouched.

**Disposition.** U-1 and the CCG indexing clarification merit review beyond the existing comment. Review both U-2 incidence counts separately. Minimal combinatorial target with Q supplied is the evaluation recurrence plus §9's support optimization and exchanges.
