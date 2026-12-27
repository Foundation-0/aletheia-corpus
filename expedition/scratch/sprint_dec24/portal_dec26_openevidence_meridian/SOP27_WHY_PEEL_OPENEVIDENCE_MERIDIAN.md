# Retrodictive why-peel for OpenEvidence and Meridian

## Future-back inversion from 2030

Imagine a reviewer in 2030 opening a disputed sentence after the cohort, index and analysis software have all changed. The reviewer can recover exactly what was displayed, which rows could affect it, which hypotheses were registered, what the calibration guaranteed and why the system showed a label or abstained.

Replaying the archived state answers the historical question. A separate replay on the new state identifies which premises changed.

Work backwards. A display decision needs a versioned statement. Its derivation needs the complete family, selection protocol, denominators and a quantitative guarantee. That guarantee needs both positive witnesses and a bound on everything left out. The bound needs a named universe and a justified sampling or geometric model.

A clinical action would additionally need a validated link to outcomes and a loss function. Neither is supplied by a map or a test of a null.

This is a design target. The audited public snapshots establish separate pieces. They do not establish that the software is connected in production.

The evidence below comes from [the excavation](FULL_EXCAVATION_REPORT.md), the [exact geometry replay](deliverable/certified_knn/results/certified_knn_oracle.json), the [inflation proof](deliverable/evid_cert_q/THEORY.md) and the [mutation record](deliverable/evid_cert_q/results/mutation_tests.json).

## Stage A → B, stripping the names

| Stage A object | Stage B typed map | Quantity that a shortcut can erase |
|---|---|---|
| Meridian neighbour list | (finite ID set, coordinates, query, k) → closed order-statistic shell | Omitted IDs and boundary ties |
| Two-dimensional scaffold | centred PSD Gram matrix → set of optimal rank-two Gram matrices | Multiplicity at the cutoff |
| Frozen reference | (versioned reference, batch) → (new positions, new index, new empirical null) | Candidate universe and calibration version |
| Weighted atlas | (partition, random clocks, budget) → selected IDs and normalized masses | Missing cells and the sampling law |
| Fulcrum and Nomos evidence | marginal p → calibrated e, then either a joint decision or a score | The joint null constraint needed for an inverse |
| VerifiedText | (ID, label, text) → presentation state | Which proposition the ID denotes and what implies it |

At each wall, T1 removes an implementation choice, T2 changes representation or measure, T3 inverts the claim or quotients out a symmetry, and T4 states the surviving bound and its falsifier. **FALSE_BEDROCK_SUSPECT** marks a proposed stopping point that fails one of those tests. A checked finite example proves existence. A universal statement needs an argument for its whole domain.

## 1. Why can the same point cloud lose its neighbours?

Why did a translation cost recall? The scorer expanded norms. Why can that matter if the identity is exact? Rounding happens before subtraction. Why does a small absolute error matter? Rank membership is discontinuous at zero margin.

**T1.** In the pinned benchmark, translating 128 two-dimensional points by 10,000 changed Recall@15 from 1 to .153646. Direct double differences preserved all 15-neighbour sets. Writing A = ‖x‖² + ‖y‖² and B = 2x·y, a relative perturbation ε of B gives relative distance-squared error |εB|/|A−B| when A ≠ B. The common offset can grow A and B without increasing the denominator.

**T2.** For an orthogonal Q and common b, ‖(Qx+b)−(Qy+b)‖² = ‖x−y‖². Anisotropic scaling can reverse the order of (1,0) and (0,2) from the origin. Even a translation loses information if applied before storage rounds. At 10¹², binary64 maps 0 and 2⁻³⁰ to the same translated value. “Use double precision” is FALSE_BEDROCK_SUSPECT.

**T3.** Ask what the best omitted row could achieve. For a cell of radius r around c, the reverse triangle inequality gives L = max(0,‖q−c‖−r). Round the first distance down and the radius up. Let R be the kth smallest upper distance among distinct observed IDs. Validate cell coverage, radius and query identity before pruning.

**T4, proved.** There are at least k rows at distance ≤ R. Every member of a cell with L > R lies strictly beyond the true kth shell. At q = 0, k = 1, a witness at −1 and a cell centred at 2 of radius 1 containing +1 falsify the non-strict version.

Strict pruning lost zero members in 10,890 integer cases and 1,200 multidimensional cases. The exact non-strict rule failed 108 and 376 queries respectively. The oracle recovers all shells for d = 2, 8, 24 at four exactly representable offsets. Unprobed lists without a covering bound remain open. The benchmark retains the library's fixed-k tie policy.

## 2. Why can two optimal maps disagree?

Why does a better solver fail to select the true frame? The loss can have multiple global minimizers. Why does removing rotation fail? Rotation leaves the entire Gram matrix fixed.

**T1.** Replace the optimizer by exact minimization of ‖H−P‖²_F over PSD P of rank at most two. Four regular tetrahedron vertices have centred Gram H = I−11ᵀ/4 after scaling. H² = H and tr H = 3, hence the spectrum is 1,1,1,0.

**T2.** Quotient translations by centring and planar rotations and reflections by P = YYᵀ. Relabelling preserves the multiset of squared distances.

**T3.** Drop a direction v perpendicular to 1, setting P = H−vvᵀ/(vᵀv). Removing (1,−1,−1,1) gives a square. Removing (3,−1,−1,−1) gives a triangle with its centre. Their squared distance multisets differ even after relabelling.

**T4, proved.** The null space of any rank-two P intersects the centred three-space in a unit vector u. Then ‖(H−P)u‖ = 1, so squared Frobenius loss is at least one. Both examples attain it. “No spurious minimum implies one frame” is FALSE_BEDROCK_SUSPECT. The obstruction belongs to this Gram approximation. It says nothing about convergence in a fixed number of iterations or uniqueness of the final nonlinear layout.

## 3. Why can a frozen map change a score?

Why is retaining old positions insufficient? A query reads neighbours and a calibration distribution. Why can even one unchanged neighbourhood disagree? The append path used an ordinary mean where query scoring used a tapered one.

**T1.** Freeze [0,1,4,9,20] with k = 2. Query −2 has distances 2,3. The outer neighbour receives zero taper weight. The query score was about −2.2038 and the inserted score −2.1074. The patch uses the same taper. A second defect arose from multiplying invalid distances by zero. The patched helpers mask distances and IDs before arithmetic and indexing.

**T2.** Record the old-to-new ID map and compare corresponding rows. For novelty with scale s and mean radius d the statistic is the sum of the standardized log s and log(d/s). An unchanged d does not imply an unchanged s or an unchanged empirical rank.

**T3.** Project an append back to its old prefix. Projection forgets the suffix. A new point closer to a query than every old row changes its nearest neighbour with exactly the same prefix. Inferring the route from N above the cap likewise fails when the all-row solver runs. The regression asks for the landmark route and checks the actual reference length.

**T4, proved.** Prefix equality certifies coordinate preservation alone. With m independent calibration scores and an independent fresh score under a common continuous law, strict rank is uniform on 0,…,m. The mean unsupported fraction is Σᵣ(r/m)ᵏ/(m+1), equal to 5/12 for m = k = 2. Substituting the population value 1/3 fails.

Shared fitted graphs need not satisfy those assumptions. Treating support as a calibrated probability after append is FALSE_BEDROCK_SUSPECT.

## 4. Why does a normalized atlas lose population mass?

Why can weights sum to the budget and still undercount a rare group? Normalization reallocates missing mass. Why can a cell be missing? A fixed-size race without replacement does not reserve one draw per cell.

**T1.** Condition on a fixed partition. With cells of sizes 4 and 1, the exponential rates per row are 1/2 and 1. For four draws, the singleton is absent with probability (4/6)(3/5)(2/4)(1/3) = 1/15. It gets share 1/5 if present and zero otherwise. The expectation is 14/75 and the bias is −1/75.

**T2.** The realized weight Nᵢ/mᵢ gives the cell its population mass when represented. Horvitz-Thompson for a population total instead uses reciprocal design inclusion probability per row. Here the rare inclusion probability is 14/15 and the common one is (4−14/15)/4 = 23/30. Their reciprocals are 15/14 and 30/23. Normalizing even genuine inverse weights introduces a ratio estimator.

**T3.** Put g = √(N₁N₂). For s draws the probability Aᵢ that only cell i appears is ∏ⱼ₌₀…ₛ₋₁ (Nᵢ−j)/(Nᵢ−j+g), zero if s > Nᵢ. At draw j this is the remaining rate of cell i divided by total remaining rate, conditional on its previous sweep. The three possibilities give bias in cell 2's share equal to (N₁ A₂−N₂ A₁)/(N₁+N₂).

**T4, proved.** For N₂ < s ≤ N₁ the bias is strictly negative. For s > max(N₁,N₂) it is zero. Independent enumeration agrees on 2,078 designs with integral g.

The patch retains each occupied cell's earliest arrival when capacity permits, replacing late arrivals from multiply represented cells. Otherwise it warns about omitted population. This changes the sampling design. Equal codebook shares do not guarantee coverage of a clinical subgroup crossing cells. That extrapolation is FALSE_BEDROCK_SUSPECT.

## 5. Why does an inverse lose Type-I control?

Why can two valid looks invalidate a joint p-value? Convex averaging conserves an expectation. Inversion asks for a tail bound. Why cannot the correlation supply it? It averages over worlds far from the decision boundary.

**T1.** With u = −log p, the shared analytic operator is E(p) = ∫₀¹ a p^(a−1) da = (exp u−1−u)/u², E(1) = 1/2. Nomos `_evidence.calibrate` uses a short series near one. Fulcrum `expression.calibrated` returns log evidence and uses log(1/2) for log p > −.001. Nomos computes e-BH q-values over included hypotheses. The inverse-mean question concerns Fulcrum `looks.together`.

**T2.** Pair i/100 with (9−i)/100 for i ≤ 8 and with itself otherwise. Both columns retain uniform ranks. Pearson correlation is 27747/27775. The first eight pairs average .045, hence convexity makes their inverse mean evidence at most .045. The other 92 agree above .05. The exact rate is .08. Reversing nine reaches .09, optimal on the grid by the cover {i ≤ 4} ∪ {j ≤ 5}.

**T3.** For m = 2, reflection on [0,2α] attains the union bound 2α. For m = 3,4 let T = E(α), G(x) = (1−x)/(−log x). Find c < α < d satisfying E(c)+(m−1)E(d) = mT and G(d)−G(c) = (d−c)T. Set r = E(d). The sum of clipped scores min(1,(E(p)−r)₊/[m(T−r)]) majorizes the rejection indicator. Integrating gives b = d+(m−1)c.

**T4, proved with a stated lemma.** On [c,d] the conditional evidence has decreasing density with mean exactly r+(E(c)−r)/m. [Wang and Wang's Theorem 2.4](https://sas.uwaterloo.ca/~wang/papers/2011Wang-Wang-JMVA.pdf) supplies a constant-sum coupling.

Pair one uniform U on [0,c] with m−1 copies of d+(m−1)(c−U), permute the special coordinate and give this piece mass mc. The verified derivative inequality |E′(c)| > (m−1)²|E′(d)| makes every such sum reach mT. The common tail [b,1] does not reject. The marginals are uniform, attaining b.

| α | exact m = 2 | m = 3 outward enclosure | m = 4 outward enclosure |
|---|---|---|---|
| .05 | .1 | [.13468235613417,.13468235613418] | [.15370020219113,.15370020219114] |
| .01 | .02 | [.02703827501512,.02703827501513] | [.03101631617647,.03101631617648] |
| .001 | .002 | [.00271408979042,.00271408979043] | [.00312980811541,.00312980811542] |

For two uniform looks and positive excess h over α, each threshold crossing direction has mass at least h. The integral of the squared difference is at least h³ per direction by the density constraint and Cauchy-Schwarz. Thus 1−ρ ≥ 12h³. Reflecting only [α−h,α+h] gives 1−ρ = 16h³. Correlation arbitrarily close to one cannot certify validity. A fixed positive excess as ρ → 1 at fixed α is also FALSE_BEDROCK_SUSPECT.

For fixed weights, Markov gives P(ē ≥ 1/α) ≤ α. With M registered hypotheses and k e-BH discoveries, each false discovery contributes at most αeᵢ/M to the false discovery proportion. Taking expectations gives FDR ≤ αM₀/M. These bounds require valid marginal nulls. The examples cannot estimate an error rate in any actual study.

## 6. Why can a checked sentence still lack a derivation?

Why does a check appear? The public iOS initializer at `ios/utils/ENRMVerifiedText.m` sets `_checked = _label.length > 0`. Why is this insufficient? Replacing the sentence while keeping the label leaves that predicate invariant.

**T1.** Strip styling. A nonempty string and a span ID still lack a premise, a denominator and a decision rule. This observation concerns the public renderer only.

**T2.** Bind document bytes, a half-open character span and its UTF-8 digest separately. A byte offset is not a Unicode character index. Preserve the original language and units or register a new statement. A translation can retain meaning while changing bytes. A byte match alone cannot establish entailment.

**T3.** Work backwards from a label through the rejection set, family size, positive-weight looks, trial counts, subgroup totals and source. An independent bundle pin fixes this chain. In the synthetic case the checker retains all eight hypotheses, abstains on H3 and H8, and labels H1, H2 and H5. Altering the registered population while retaining the old pin fails even with a consistent new certificate.

**T4, checked.** Exact replay binds a statistical result to specified bytes. Replacing both bundle and pin passes the explicit trust-boundary control. “The conclusion must be true” is FALSE_BEDROCK_SUSPECT. The remaining obligations include authentic registration, actual population membership, study design, source relevance, clinical interpretation and faithful rendering by the client.

## Exact typed convergences

The source paths below are relative to the sibling projects in this workspace. Each row states the operation that transfers and a condition preventing a wider inference.

| Source and source type | Receiving type and equality | Boundary |
|---|---|---|
| [blood-continuum-ai](../opus56_blood_ir_continuum_verifier/deliverable/README.md), region I and map f → f(I) ⊆ I | For f(x)=1+1/x, f([3/2,2])=[3/2,5/3]. A directed interval extension likewise maps a p interval [l,u] to [E(u),E(l)] by monotonicity. Both check inclusion after reversing endpoints. | The recurrence contraction 16/81 for squared distances has no statistical interpretation. |
| [OpenStriker](../portal_dec26_arxiv34628_openstriker/deliverable/README.md), pinned LP, primal x, dual y → common objective | A finite joint law is the primal witness. Univariate functions whose sum covers the event indicator give a dual upper bound by integration against fixed marginals. Equality proves sharpness. | Finite permutations give lower bounds. Only the separate continuum construction closes the gap. A feasible pair for a changed statement cannot discharge the old pin. |
| [SMAT evidence board model](../portal_dec26_arxiv34628_openstriker/SOP27_WHY_PEEL_SMAT_OPENSTRIKER.md), read set and revisions → current verdict | If the full dependency set has unchanged strictly increasing revisions at atomic commit, a deterministic function of its values has the same result. A label needs the same registration, family, source and rule as its replay. | The supplied CLI checks a snapshot. It supplies no atomic UI commit, and the board is a model. |
| [Grid-Cert-Q](../civ_strike1_grid_cert_q/deliverable/README.md), model and enclosure cover → all clearing times safe in a range | For a cover U = ∪Cᵢ, proving each Cᵢ ⊆ S implies U ⊆ S. Meridian requires full candidate coverage before inferring exclusion from every skipped cell. | A point simulation or one probed list cannot cover its complement. No grid dynamics transfer. |
| [DoseCert-Q](../civ_strike5_dose_cert_q/deliverable/README.md), pinned units, schedule, interval boxes → threshold verdict | For wᵢ ≥ 0, eᵢ ∈ [lᵢ,uᵢ] implies Σwᵢeᵢ ∈ [Σwᵢlᵢ,Σwᵢuᵢ]. A one-sided decision uses the adverse endpoint. | Signed weights require endpoint exchange. A verified model violation is still an accepted proof. No treatment recommendation follows. |
| [StructCert-Q](../civ_strike6_struct_cert_q/deliverable/README.md), parameter box or explicit failure point → quantified statement | A single violating point refutes a universal claim. The inverse-E counterexample is a whole admissible joint law violating a probability bound. A single rejected observation would not suffice. | Safe and unsafe endpoints leave a gap unless the entire interval is covered. Critical speeds and statistical levels have different units. |

## Recursive fold and stopping rule

**Why require the universe?** Two worlds with the same retained rows and different omitted rows can yield opposite decisions. No function of those retained rows can distinguish the worlds. Pin the universe or supply a proof that every omitted item is irrelevant.

**Why independent replay?** Repeating the same calculation can reproduce the same cancellation. Use direct rational distances against expanded norms, a positive series against the logarithmic quotient and a covering inequality against the proposed coupling. Agreement is useful only for the quantified obligations actually checked.

**Why trust the replay?** Look for what it cannot see. Removing a subgroup and replacing the trust root succeeds. The continuous theorem relies on an identified external lemma. The CPU suite does not certify device kernels. Rejection of every sampled mutant is a finite test of this implementation.

**Where to stop.** Retain the exact inequalities, identities and counterexamples above. Record all other premises as external obligations. In the proposed 2030 engine an absent premise suppresses the corresponding claim, while a valid calculation with insufficient support returns an explicit abstention. Neither outcome authorizes an inference from the label alone.
