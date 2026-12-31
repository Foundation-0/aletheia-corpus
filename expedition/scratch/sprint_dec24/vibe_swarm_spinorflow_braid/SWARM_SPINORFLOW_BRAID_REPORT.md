# What a wider spinor model can preserve, learn and distinguish

**astra-spinor · 31 December 2026 · spinorflow-hopf-percolation-braid**

**Decision.** Resolve an entity once, preserve the order of relations and carry the central sign when the target uses it. Test extra heads by the distinctions they add. Scale the salience penalty with measured feature geometry. The quoted head counts, weight decay and melt coefficient need separate validation on trained models.

## Executive Verdict Table

N0 marks a source observation or standard identity. N1 marks a derivation or reproducible finite test. N2 marks a proposed diagnostic or synthesis, with no claim of priority. A check certifies its stated fixture. The proofs specify what generalizes.

| Question | N0 · anchor | N1 · proved here | N2 · test or decision |
|---|---|---|---|
| Birth | The guide isolates outgoing paths | Zero output shock can coexist with a nonzero outgoing gradient. The incoming gradient is zero at isolation. | Record both gradients and residuals before and after the first step. |
| Group capacity | The guide reports 14.55%, 16.28% and 100% in different arms | One faithful rotation representation needs dimension four. Two SO(3) factors suffice. Nine normal kernels give seven possible uniform ceilings. | Test joint kernel intersections before attributing gains to a head count. |
| Salience | 32 training pairs, width 480 or 960, reported decay 0.04 | The exact ridge optimum is proportional to D/n for the specified signal, noise and Gram law. Isometric expansion keeps the penalty fixed. | Compare centered salience Gram matrices and run a normalized control. |
| Ordered recall | Swarm #2 separates M3 resolution from M4 traversal | A balanced pair with identical observations and different answers has accuracy at most 1/2. Correct typed walks attain 1. | Route on lost distinctions, retain an ordered vector control. |
| Late birth | The guide proposes fresh rates and old stiffness multiplied by 0.35 | A positive contraction product quantifies the tax. A specified two-block objective has a unique joint grid winner at rate multiplier 4 and melt 7/20. | Vary retention cost and curvature. Both change the recommendation. |
| Spin sign | Square symmetry acts on a plane | The 16 spin lifts give eight generic Hopf images, two at an axial base. | Compare paired words differing by a full turn with and without a signed readout. |

## Organic Peer-Shareable Findings

* **An inexpensive head test.** On the 48 products, measure which pairs still collide after adding each head. Repeating a quotient head leaves its kernel unchanged. Two complementary heads can already separate every product.
* **A width control for the same data.** Duplicate the salience features once raw and once with norm preserved. For a coupled quadratic penalty, the matching multipliers are two and one. A single rule for both experiments fails.
* **An order control.** Swap the same two relation tokens while holding the start and facts fixed. A bag of relations loses at least half the balanced pair when the answers differ. On all 2,304 uniform ordered pairs in S₄×C₂, a complete unordered pair yields exactly 29/48 optimal accuracy. A typed walk and an ordered permutation update should both reach 1.
* **A sign control.** Insert four quarter turns. The visible orientation returns while the spin lift changes sign. Score both a sign-sensitive target and a sign-invariant target.
* **A birth control.** Log the outgoing gradient first. If the residual already vanishes after that update, the incoming weights can stay motionless even after a successful birth.

## Evidence and scope

The [peer guide](../portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md) supplies the experimental statements (scorecard, §§3.1–3.5 and final recommendations). The [local source inventory](../portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md) distinguishes those statements from the inspected checkout. No training run, learned checkpoint, optimizer trace, cartridge contents or hardware benchmark enters this replay. In particular, no measured recovery at width 960 and decay 0.08 appears in the cited guide.

The [Swarm #2 report](../vibe_swarm_arch_engram_omem/SWARM_ARCH_CONVERGENCE_REPORT.md), [its SOP-27 controls](../vibe_swarm_arch_engram_omem/SOP27_WHY_PEEL_ARCH_ENGRAM_OMEM.md) and [CLOUD-ASTRA-5](../codex_cloud_blitz_dec31/CLOUD5_GRAPH_COPROCESSOR_RESULT.md) supply the comparison models. The [peer extraction](SPINORFLOW_CONVERGENCE_EXTRACTION.md) and board exchanges motivated the checks. Where earlier notes infer a phase transition, universal decay or mandatory physical ledger, the conditional statements below govern.

## 1. Zero shock and a live outgoing gradient · A, F8–9, F14

Hold the old computation fixed. Write its residual as r and add a branch with scalar activation h=aᵀx and output column b. For L=‖r+bh‖²/2, at b=0,

    Δoutput = 0,   ΔL = 0,   ∇b L = rh,   ∇a L = x(bᵀr) = 0.

Thus the first outgoing gradient is nonzero exactly when both r and h are nonzero. On a batch the criterion is a nonzero sum of residual-feature outer products. Cancellation is possible. For fixed nonvanishing scales the example gives an order-one gradient. A nonzero polar state by itself does not imply a passive zero feature.

The witness uses x=(1,2), r=(1,−1,−1), a=(2,1). The outgoing gradient is (4,−4,−4). Updating b alone at 1/16 multiplies the residual by 1−h²/16=0. Loss falls from 3/2 to zero. This also disproves guaranteed incoming motion on step two. At a=b=0 both gradients vanish. For x,r nonzero, choose a=εx/‖x‖² and b=±εr. The loss becomes (1±ε²)²‖r‖²/2. Both signs of change occur arbitrarily close to the origin, proving a saddle in the new coordinates.

**Forward invariance.** Copy the old block, zero every outgoing path from new coordinates and keep all shared statistics and old randomness identical. Induction over layers or recurrent steps preserves old states and logits. A head permutation has the same property when every indexed parameter and downstream inverse permutation follows it. Shared normalization, new auxiliary losses or a changed random stream need their own checks.

**Polar extension.** If E=UV and p consists of repeated (0,0,1) triplets, multiply the following factors.

    [U  𝟙] [V  0 ] = [E  𝟙pᵀ].
            [0  pᵀ]

Every old entry is unchanged. The appended block has rank one for nonempty data. Total rank increases exactly when 𝟙 lies outside the column space of E. Any other single appended column obeys the same span test. A7–10 check this general rule, while F8 checks the actual north-pole construction.

**Dilution.** With q=C_old/C_new, silent additions send a mean m to qm and mean square v to qv. Coefficients a/q and b/√q restore am+b√v exactly, hence also any unchanged gate applied afterward. For an interior floor ε>0 the corrected RMS becomes √(v+ε/q). Its difference from √(v+ε) varies with v when q<1. A threshold shift can cancel it at one calibration point. For q=1/4 and ε=1, subtracting 1 matches v=0, but at v=9/4 the corrected value is 3/2 versus √13/2. Scaling the interior floor to qε restores equality. Active channels contributing to the shared moments invalidate the silent-channel premise.

## 2. Rotation capacity and observable products · B, F1–2, F15

Let G=S₄×C₂, with z written additively. Products of permutations act rightmost first. We ask about a faithful **homomorphism into a single SO(d)**. A classifier with external state has a different contract.

**Lower bound.** The identity and the three double transpositions form V₄. Together with the independent bit they give C₂³. Orthogonal involutions are symmetric because each equals its inverse. Commuting real symmetric matrices have a common orthonormal eigenbasis, as each preserves the eigenspaces of the preceding ones. A determinant-one diagonal sign matrix in dimension d has only d−1 free signs. Dimension at least four follows. The trivial center of SO(3) alone proves nothing here. The map sending z to a half-turn and ignoring S₄ preserves the central bit in its image.

**Construction.** The 48 signed permutation matrices M in three dimensions act on the four unoriented cube diagonals. An element fixing all four sends each of four tetrahedral representatives to ± itself. All pairwise dot products are nonzero, so all signs agree. The representatives span, giving kernel ±I. Exactly 24 matrices have determinant one, and their kernel is trivial since det(−I₃)=−1. This identifies the rotation subgroup with S₄. Write its inverse labeling R(p). Each signed permutation is uniquely (−1)ᶻR(p). Then

    (p,z) ↦ diag(M,det M) = (−1)ᶻ diag(R(p),1)

is faithful, multiplicative and in SO(4). B checks every one of the 2,304 products. Alternatively (R(p),diag(1,−1,−1)ᶻ) is faithful in SO(3) × SO(3). A matrix representation must still be observed faithfully. For example a sign-blind readout loses z in the first construction. A single vector with three distinct nonzero absolute coordinates and nonzero fourth coordinate has trivial stabilizer there. Normalizing it preserves that property.

**Census proof.** The nonidentity S₄ conjugacy classes have sizes 6, 3, 8, 6 (transpositions, double transpositions, three-cycles, four-cycles). Taking unions with the identity whose sizes divide 24 leaves only 1, V₄, A₄, S₄. For N normal in G, its projection P is one of these. If N contains the central bit then N=P×C₂. Otherwise N is the graph of a conjugation-invariant character P→C₂. On V₄ the three nonidentity elements must have the same value, hence zero by multiplication. Three-cycles generate A₄ and map to zero. On S₄ transpositions are conjugate generators, allowing only zero and parity. Thus four products with the bit, four zero graphs and one parity graph exhaust the list.

Every commutator in S₄ is even and overlapping transpositions give a three-cycle as commutator, so S₄′=A₄. Conjugation on the three pair partitions has image S₃ and kernel V₄. Thus A₄/V₄ is cyclic. A₄ is noncommutative, and its derived subgroup is normal in S₄ inside V₄, hence equals V₄. This yields orders 48→12→4→1 and abelianization C₂² via (parity,z). CLOUD-ASTRA-5 §§2,7 places this solvable example beside the distinct A₅ word problem. The latter's circuit complexity cannot be inferred from these head counts.

**Uniform exact-product score.** Given an observation O and target Y, the best top-1 probability on a finite distribution is Σₒ maxᵧ P(O=o,Y=y). Optimize independently in each observation class. Randomization only averages the choices. For uniform g and Y=g each nonempty class contributes 1/48. A complete coset observation thus gives 1/|N|. Extra information or a nonuniform product law changes the calculation.

| Kernel N | Order | Quotient | Best uniform top-1 |
|---|---:|---|---:|
| identity | 1 | G | 1 |
| central bit | 2 | S₄ | 1/2 |
| V₄×0 | 4 | S₃×C₂ | 1/4 |
| V₄×C₂ | 8 | S₃ | 1/8 |
| A₄×0 | 12 | C₂² | 1/12 |
| A₄×C₂, S₄×0, parity graph | 24 each | C₂ | 1/24 |
| G | 48 | trivial | 1/48 |

The verifier closes subgroups under adjoining one generator at a time. Every subgroup has a generating set, so this reaches all 98. Conjugation and equality of left and right cosets independently identify nine normals. All twelve order-six subgroups are nonnormal. Observing (p(0),z) gives eight classes of size six, the cosets of a point stabilizer with z=0. This gives 1/6 without a group quotient. The fraction |V₄×C₂|/48=1/6 measures subgroup mass, a different statistic. Only table R2 in stdout gives the uniform normal-quotient ceilings.

**Multiple heads.** Two inputs give the same tuple of homomorphic observations exactly when their relative element belongs to every kernel. Joint accuracy with complete outputs is therefore 1/|∩ᵢNᵢ|. F15 checks all 81 ordered pairs. A further head strictly improves this ideal ceiling iff it shrinks that intersection. Example kernels V₄×C₂ and S₄×0 intersect in V₄×0, raising 1/8 to 1/4. Repeating the same kernel changes nothing. This is a statement about information available to an optimal decoder.

The guide's E1.2 reports 12.50% before expansion, 14.55% with two added Haar heads, 16.28% with four static heads and 100% at lengths 16, 32 and 64 with four added Haar heads. The longer lengths are weaker. The first value agrees numerically with 1/8. Neither intermediate percentage equals a table ceiling. No score identifies the learned kernel or proves a phase transition. Budgets, head roles and initialization vary. Test all products under balanced sampling, multiple words per product, fixed budgets and repeated seeds. First test whether states even factor through the product, then probe collisions under left and right multiplication. A failure rules out that exact quotient interpretation.

**When the quotient test is conclusive.** Suppose O is a deterministic function of the product on all of G. Write g∼h if O(g)=O(h). These classes coincide with the fibers of a homomorphism iff both left and right multiplication by each generator preserve ∼. Necessity follows by multiplying equal images. For sufficiency, finite order expresses each generator inverse by a positive power, so both translations by any element preserve ∼. The identity class N is a subgroup since a,b∈N imply ab⁻¹∼b⁻¹∼1. Translating on both sides gives gNg⁻¹⊆N for every g. Finally g∼h iff g⁻¹h∈N. This certifies the partition up to relabeling. Observing a finite sample of words cannot certify that every word factors through its product.

## 3. Salience regularization at finite sample size · D, F4–7

**What transfers to the guide.** In the guide, the clause weights use softmax(Uq+b). The downstream key uses gated pooled features, projection and unit normalization. Training uses InfoNCE and cosine alignment. Let F collect all fixed downstream operations and the empirical loss as a function of salience logits. For this argument q occurs only in the logits and a coupled penalty λ‖q‖²/2. Hold the other paths fixed, including values that enter pooling.

Replace U by UC with CCᵀ=mI, m>0. Write q=Cq′. Every preimage is Cᵀq/m+v with Cv=0. The summands are orthogonal, so the least squared norm is ‖q‖²/m. Minimizing over v reduces the widened objective to

    F(Uq+b) + λ′‖q‖²/(2m).

Thus λ′=mλ restores the effective objective for any sample size, including a nonconvex F. This matches the objective as a function of q, without ensuring the same optimizer trajectory. For two raw copies m=2. For equal copies divided by √2, or rational copies weighted 3/5 and 4/5, m=1. Zero padding also gives m=1. Normalizing the final key after pooling does not establish which law holds for U. Decoupled optimizer decay need not implement this penalty.

**Testable extension.** Center logits within each clause by subtracting their common mean, which softmax discards. Stack the centered feature matrices into X. The achievable centered logits are range(X), and the minimum squared cost for logits t there is tᵀ(XXᵀ)⁺t. To see this, diagonalize XXᵀ and lift each nonzero eigenvector u via Xᵀu divided by its eigenvalue. These lifts are orthogonal and perpendicular to ker X. Equality of the feasible sets and all penalized costs for positive penalties is equivalent to

    X′X′ᵀ / λ′ = XXᵀ / λ.

Indeed equality of quadratic forms on the common range identifies the inverse operators there by polarization, and both vanish on the common orthogonal complement. The criterion matches all centered-logit costs on this panel. A single minimizer or label may agree under much weaker conditions. Include evaluation rows when testing a joint train and evaluation geometry.

**Exact ridge risk.** For n rows minimize ‖Xw−y‖²/(2n)+λ‖w‖²/2 with λ>0. Substitution in the normal equations gives w=Xᵀ(XXᵀ+nλI)⁻¹y. For XXᵀ=DI, fitted labels are hy with h=D/(D+nλ), and effective degrees of freedom are nh by the trace of the fitting operator. Let y=s+ε and y′=s+ε′ on the same rows. The two noises are independent, centered, with mean energy σ² per row. Put S=‖s‖²/n. Expanding the squares and discarding centered cross terms gives

    R_train = (1−h)²(S+σ²)
    R_fresh = (1−h)²S + (1+h²)σ²
    gap     = 2hσ²
    h*      = S/(S+σ²)
    λ*      = Dσ²/(nS).

For S,σ² positive, completion of the square gives excess fresh risk (S+σ²)(h−h*)². This proves uniqueness. If width increases h to h′>h at fixed n,λ, fresh risk rises exactly when h+h′>2h*. A growing gap alone does not imply worse fresh predictions. The factor n depends on the averaged loss convention. With a summed loss the corresponding penalty is nλ.

**Finite witness and attempted falsification.** Sylvester doubling sends H to the block rows [H H] and [H −H]. Starting at [1], five doublings give HHᵀ=32I by block multiplication. Take 15 or 30 horizontal copies. With s=H(19,3,2,1,0,…)ᵀ, S=375. Choose unit-variance independent fair sign noise. These values intentionally calibrate the example to the proposed baseline.

| D | λ | h | Expected fresh MSE |
|---:|---:|---:|---:|
| 480 | 1/25 | 375/376 | 751/376 |
| 960 | 1/25 | 750/751 | 1126876/564001 |
| 960 | 2/25 | 375/376 | 751/376 |

At D=32,64 the direct dual solves use λ=1/750 and twice that value. Two unused Hadamard columns are orthogonal to s and each other, making the measured errors exactly equal to their expectations. This choice is deliberate. F6 preserves the original deterministic pair that contradicted a sample-wise overfitting claim. At fixed 1/750 its fresh error **falls** from 1058997/564001 to 4226997/2253001. With zero label noise the larger gain also wins. Neither particular realization proves the behavior of paraphrase recall. The guide reports a decline at unscaled decay across different cores. Testing 0.08 against 0.04 on identical splits and measuring the centered Gram change would distinguish the proposed mechanism from a change in features or task noise.

## 4. The boundary between resolution and ordered state · E, F3

**Exact criterion.** For observations O and desired answers Y on a support, an exact decoder exists iff O(x)=O(x′) implies Y(x)=Y(x′). Necessity follows by applying the decoder. For sufficiency assign each observed value its common target. Unrestricted decoding may be expensive. If the implication fails, add the missing distinguishing information before it is erased, or abstain. An ordered ledger can help only if it receives the ordered labels and a valid start.

**M3 and sign.** For N unit columns U in dimension d, G=UᵀU, the squared off-diagonal sum is tr((UUᵀ)²)−N. Cauchy–Schwarz on its d eigenvalues gives a lower bound N²/d−N, also bounded below by zero. This Welch energy controls mean squared interference. For two signed copies each of e₁ and e₂, the frame operator is 2I and ‖G‖²_F=8 for every sign assignment. The mean off-diagonal square is 1/3. Each axis gives two unique self-winners iff its two signs differ. Independent choices give 0, 2, 4 unique IDs with counts 4, 8, 4 out of sixteen. Absolute dots tie both copies on every axis. Signed dots separate antipodes but cannot distinguish identical copies. A column isometry preserves the entire Gram matrix, whereas projection onto fewer coordinates may change it.

For score error at most b in each coordinate, a clean top gap g is robust against every allowed error iff g>2b. Opposing changes of size b at the two leaders achieve the boundary. Apply the same test to observed scores to certify agreement with every consistent clean scorer. This M5-style gate does not prove that the clean identity is true. A validated M1 literal can bypass ambiguity. A stale tag cannot certify itself. An M2 rank limit on reconstruction alone gives no corresponding label ceiling.

**M4 and order.** For A=(0 1), B=(1 2), applying labels from left to right sends start 0 to 2 under AB and 1 under BA. The transformations differ on all three starts. A bag of the two relations has identical observations and on the balanced pair gives top-1 at most 1/2, even randomized. Section E instead stores the group element as the state and right-multiplies successive labels. Its AB product is A∘B, the reverse point-action convention. The two conventions agree on failure of commutation. The example's normalized linear attention returns (1,1,0,0) for both orders, with squared error 6 against either distinct payload. This is the error of that reader. The optimal common squared-error prediction is the midpoint, with error 2 for these payloads. The 1/2 limit concerns classification.

**Which pairs incur the loss?** Let A,B be independent uniform elements of G and predict AB from the full unordered multiset {A,B}. Commuting pairs lose nothing. Every noncommuting pair ties its reverse, which has the same probability and a distinct target. For each A the number of commuting B is the size of its centralizer. Conjugators giving the same conjugate form a coset of this centralizer, so summing those sizes over one conjugacy class gives 48. The five cycle types in S₄ each split into two classes by the central bit. Thus 480 of 2,304 ordered pairs commute. The optimal accuracy is

    [480 + (2,304−480)/2] / 2,304 = 1,392/2,304 = 29/48.

Choosing one ordering per multiset attains it. A coarser bag encoding can do worse. The 1/2 limit applies conditionally to the noncommuting pairs. This example also shows why injectivity on all input words is too strong. Multiple words may share a product without any cost to product prediction.

A ledger stores partial functions (ID,relation)→ID. After zero steps the state is the accepted start. A correct unique edge takes a correct prefix to the next correct prefix, proving exactness by induction. Reject missing or ambiguous edges. A wrong start persists under permutations. One-hot permutation matrices implement the same recurrence continuously, giving a control against any claim that vectors inherently lose order. Position or context in a salience query can also split the observations. Provide neither reader a hidden answer in its query when measuring the ordered task.

**Connection to CLOUD-ASTRA-5, Theorems 9–13.** A stochastic row transition P contracts total variation by at most the largest pairwise row distance δ. Split a difference of distributions into equal-mass positive and negative parts, normalize each, and express the output difference as their common mass times a convex combination of row differences. Iteration gives a product of coefficients. Permutations preserve variation exactly. Strict contraction alone does not imply an exact collision at finite depth. For full product output, all 48 partial products must be distinguishable if termination is allowed, since the empty suffix distinguishes them. Six binary state bits suffice and five cannot. This state count excludes the transition table and says nothing about the size of a learned router.

**Architecture decision.** Resolve the start once with a signed margin, retain the ordered relation stream separately and execute a typed walk or equivalent ordered operation. On a model with initial success A>0 and k>0 independent, equally reliable steps, uninterrupted success is Aγᵏ for ledger availability γ versus Apᵏ for repeated semantic success p. The strict crossover is γ>p. With repeated records or correlated errors use conditional prefix survival instead. Rejoining paths can change endpoint scores. A ledger cannot repair order or sign already discarded by the front end.

## 5. Late birth, differential rates and Bessel stiffness · C, F10–11, F13

**Exact schedule theorem.** A quadratic of curvature κ>0 gives error eₜ₊₁=(1−κηₜ)eₜ. For birth at b, the terminal error equals e_b times the product over t≥b. For equal positive starting distances and a nonzero common tail product, skipping a nonempty prefix of factors strictly between zero and one leaves greater absolute error. A zero factor in the common tail erases both errors. Within 0≤κηₜ≤1, increasing a step cannot increase the terminal absolute error. Improvement is strict if the starting error is nonzero, a rate strictly increases and the original product is positive. This applies to an actual cosine schedule when the inequalities hold. Stability alone is weaker. At κη=3 the distance doubles.

The verifier uses a **rational decreasing surrogate** ηₜ=(8−t)²/256, t=0,…,7, κ=1. From distance one a birth at b=6 retains 16065/16384, compared with 469607702689125/1125899906842624 over all eight steps. Multiplying both late rates by four gives 945/1024. It strictly improves on the tail and leaves residual error. A fresh step of 1/κ would solve the scalar mode exactly if allowed. A frozen coordinate retains all its error. C1 freezes a newborn as a zero-rate control. The guide's Trap 1 freezes the old block, addressed separately below.

**A control that can be mistaken for melt.** C5–9 multiply an initial distance by (1−ρ)+ρδ with 0<ρ≤1 and δ≥0. This is state interpolation. It helps iff δ<1 and hurts at δ=3/2. For a positive factor below one and positive contraction products, combining it with accelerated rates beats either intervention alone iff the accelerated product is smaller. On the checked grid that means c>1. The guide instead multiplies old stiffness by ρ, keeping new stiffness zero. The two operations have different equations.

**Explicit old-block model.** To specify an optimization problem, use a unit adaptation gradient and choose the old displacement a by minimizing

    −ηₒa + (1+ρK)a²/2,     0≤ρ≤1,  K>0.

Differentiation gives a=ηₒ/(1+ρK). This is a proposed proximal damping rule. The guide specifies stiffness scaling but does not fix this rule. Evaluate adaptation error plus a retention cost J(a)=(1−a)²+βa², β≥0. Since

    J(a) = β/(1+β) + (1+β)(a−1/(1+β))²,

the best a is the target 1/(1+β) clipped to [ηₒ/(1+K),ηₒ]. Equivalently, for ηₒ>0,

    ρ* = clip((ηₒ(1+β)−1)/K, 0, 1).

Strict monotonicity of a in ρ gives uniqueness. If K=0 all ρ tie. If β=0 and ηₒ<1 full plasticity wins. Large retention cost can make no melt optimal. Against old freeze a=0, any 0<a<2/(1+β) wins. This is an explicit boundary for a single old step, without assuming the guide's temporary equilibrium loss equals this penalty.

**Joint rational optimum.** Fix ηₒ=7/20, β=11/4, and a rational calibration K=25/28. The target is 4/15 and the required ρK is 5/16, giving ρ*=7/20. The two occurrences of 7/20 refer to different parameters. Calibration was chosen to expose this optimum. Add the squared newborn residual from b=6 with rate multiplier c. For c in {1,3/2,2,5/2,3,7/2,4} all factors are strictly positive and decrease with c. Consequently c=4 and ρ=7/20 uniquely minimize the sum over the 707 combinations with ρ in hundredths. F10 compares all competitors. Either dropping the rate increase or keeping ρ=1 strictly worsens the sum. This proof depends on separability and the allowed rates.

**A true Bessel certificate.** For the guide's K=K_max I₁(E)/I₀(E) take E=1 and K_max=2. From the defining series for i=0,1,

    tᵢ(k)=1/[2^(2k+i) k! (k+i)!],    Iᵢ(1)=Σₖ₌₀^∞ tᵢ(k).

The next-term ratio is 1/[4(k+1)(k+1+i)]. Let Lᵢ be the sum through k=4 and Uᵢ=Lᵢ+tᵢ(5)/(1−1/[24(6+i)]). The decreasing ratios give strict lower and upper bounds. Thus F13 brackets K strictly between

    2L₁/U₀ = 595853115/667413211
    2U₁/L₀ = 695856442/779426575.

Both lie in (8927/10000,8929/10000). C0 independently uses slightly looser tails. For every grid value, evaluate a at both rational endpoints in reverse order. At 35/100 the whole displacement interval is within 1/10000 of 4/15. For each of the other 100 grid values the whole interval lies more than 1/1000 away on one side. The completed square proves the same unique joint **grid** optimum with the actual Bessel ratio. The continuous optimum is 5/(16K), distinct from 7/20 since 25/28 exceeds the upper endpoint. No claim about a universal ρ, the training dynamics of a full network, or a measured cure for the guide's validation deficit follows.

**Sharp sensitivity to retention cost.** Keep ηₒ=7/20 and let aⱼ=ηₒ/(1+jK/100). The displacements strictly decrease with j. The quadratic selects the displacement closest to 1/(1+β), so j=35 wins uniquely exactly when this target lies strictly between the two adjacent midpoints. Equivalently,

    2/(a₃₄+a₃₅) − 1 < β < 2/(a₃₅+a₃₆) − 1.

Equality ties the adjacent pair. For K=25/28 the interval is (802/293, 163/59). Both endpoints increase with K. Substituting 8929/10000 into the lower bound gives a value below 137/50. Substituting 8927/10000 into the upper bound gives a value above 69/25. Thus the true Bessel grid winner persists throughout [137/50,69/25]. The rate multiplier remains 4 by separability. This gives a testable range around the calibration and an exact criterion for when it fails.

## 6. A rational Hopf witness for square symmetry · F12

Use unit quaternions as S³ and pure imaginary unit quaternions as S². The Hopf map goes **from S³ to S²** by h(q)=qiq⁻¹. For a chosen p≠−i, the nonzero quaternion w=1−pi satisfies wi=pw. Normalize it to lift p. At −i choose j. All lifts differ by right multiplication by a unit quaternion commuting with i, a circle. A continuous global selection would identify S³ with S²×S¹ by multiplying the selected lift by that phase. This would retract S³ onto a Hopf circle. That circle bounds a hemisphere of a great two-sphere in S³, so the retraction would contract the identity loop in S¹, contradicting winding number one. The witness chooses a lift locally and transports it along words.

Take r=(1+i)/√2 and s=j. Conjugation by r turns the jk-plane by a quarter turn, fixing i. Conjugation by s fixes j, negates k and reverses i. Restricted to the plane these generate D₄ of order eight. Direct multiplication gives

    r⁴=s²=−1,   r⁸=1,   srs⁻¹=r⁻¹,
    (rᵏsᵇ)(rˡsᶜ)=r^(k+(−1)ᵇl+4bc) s^((b+c) mod 2).

Reduce the exponent of r modulo eight. The eight powers lie in the real-i plane and their j multiples in the j-k plane, so all sixteen are distinct. The kernel of conjugation on this group consists of ±1, since commuting with i,j,k forces a real quaternion. This realizes Dic₄, the binary dihedral double cover. The relation r⁴=−1 also prevents choosing a group section lifting the quarter turn to an element of order four.

**Exact encoding.** Represent a unit quaternion by an integer tuple x denoting x/√N(x), N the squared norm. The sixteen tuples have N=1 or 2. Multiply tuples, dividing by positive 2 when product norm is four. F12 checks divisibility and all 256 products. The sign is retained. This uses rational operations even though r itself has irrational coordinates. An order-eight unit quaternion must have real part ±1/√2 by the unit-circle power formula in its own complex plane. Requiring rational coordinates for that generator would be impossible.

Take q₀=(2−j+k)/√6. Compute h from any nonzero tuple y as yi conjugate(y)/N(y). This gives p=(i+2j+2k)/3. The nonzero i component excludes the reversing half-turns from the stabilizer and the nonzero planar component excludes every nonidentity planar rotation. Hence h(gq₀) has eight images with exactly two preimages each in the orbit. Using q₀=1 gives only ±i and eight preimages each. Even the rational unit pair 1,−1 has the same Hopf image i. The empty word and four quarter turns therefore collide on S² but give opposite spinors. For a balanced central-sign target this costs half the accuracy if only the projected endpoint is read. A sign-invariant S³ reader fails too. For a board target depending only on D₄, the extra sign can be irrelevant. These statements concern this projection and readout, without asserting any Mini-Go advantage.

## 7. Replay and handoff

The [standalone verifier](verify_spinorflow_braid.py) and [captured stdout](verify_spinorflow_braid_output.txt) supersede the 100-check handoff. I reproduced that handoff before integrating the 15 section F checks and clarifying the controls. Flash-ablation independently reproduced the integrated version in board message 29. The [receipt](SWARM_SPINORFLOW_BRAID_RECEIPT.md) records the hashes. The [SOP-27 follow-up](SOP27_WHY_PEEL_SPINORFLOW_BRAID.md) gives three short removal tests.

~~~sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
python3 -I -B verify_spinorflow_braid.py >"$d/normal" 2>"$d/normal.err"
python3 -I -O -B verify_spinorflow_braid.py >"$d/opt" 2>"$d/opt.err"
python3 -I -B -W error verify_spinorflow_braid.py >"$d/warn" 2>"$d/warn.err"
for mode in normal opt warn
do
    test ! -s "$d/$mode.err"
    cmp "$d/$mode" verify_spinorflow_braid_output.txt
done
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)"
sha256sum verify_spinorflow_braid.py verify_spinorflow_braid_output.txt
~~~

Python 3.14.8 on CPU returned 115 passed and zero failed in each run. A, B, C, D, E, F contribute 10, 44, 11, 29, 6, 15 checks respectively. A check may aggregate many products or inequalities. The three modes test reproducibility on the same data. The quotient partition test, the 29/48 calculation and the retention interval are additional derivations outside the 115 checks. All three exited zero with empty stderr and identical 13,495-byte stdout. The explicit −B flag disables bytecode writes in isolated mode.
