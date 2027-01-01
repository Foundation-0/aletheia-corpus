# Recursive why-peel · where the operator argument stops

Read alongside the [theorems and five gates](GRAND_META_CONVERGENCE_THEOREMS.md). **T1** states the quantified claim on a legal input. **T2** changes representation and checks the decisive identity. **T3** holds the relevant data fixed and tries to break the inference. **T4** records the strongest surviving conclusion and the missing hypothesis. A successful finite run witnesses an instance. The proofs carry the universal quantifiers.

## Why does a single index solve the constrained interpolation problem?

**T1 · Prototype.** A common linear decoder receives $Pu$ and owes $Ru$. Its rank is at most $r$, and the full block with fixed diagonal contractions must be nonexpansive. For $P=R=I_2$ with both diagonals $\operatorname{diag}(1,0)$, only the second coordinate remains available. This has a nonempty feasible set even at $r=0$, since zero coupling always works.

**T2 · Representation.** Introducing a dual vector for the output square and eliminating the new input gives $I-DD^*$ on that vector. On an agreement space $W$ the resulting form must be nonnegative on $W\oplus Y$. Why is this sufficient? Vanishing observation energy implies zero target by the cross term, so projection in $X/\ker E$ extends the map without increasing either cost or rank. Why do the obstructions combine by maximum? Start with $\ker R\oplus Y$. Adding the radical and unused positive directions fills a maximal nonnegative space. Removing directions only modulo $\ker R$ then charges exactly the missing decoder rank. Diagonalization by congruence preserves the certificate in rational coordinates.

**T3 · Attempts to break it.** With $P=R=I_2$, $A=D=I_2$, every diagonal entry of $H$ is zero yet two negative directions remain. With $D=E_{12}$ the blocked output direction is $e_1$, reversed for $D^*$. With $A=D=0$, $R=\operatorname{diag}(2,1)$ and $P=I_2$, an extra row $(0,2)$ has the correct rank and wrong direction. The row $(2,0)$ repairs the cap but cannot repair a rank-one decoder. The constructive checker also substitutes each optimizer into the original block inequality.

**T4 · Closure.** The optimum is residual rank, equivalently the minimum codimension of an exact linear domain. It is neither a least-squares error nor a count of mislabeled examples. Exact decoding means existence. Strict contraction, sparse coefficients, a prescribed extension outside the observations or a jointly optimized nonlinear encoder would add constraints.

## Why do seemingly different finite tests have the same failure space?

**T1 · Prototype.** For a shared decoder, a restricted pairing, an admissible-edge closure or a fixed product factor, ask whether two inputs with equal observations must have equal targets. All four have legal zero and nonzero instances.

**T2 · Representation.** Taking differences yields the canonical map $\ker P\to R(\ker P)$ with kernel $\ker P\cap\ker R$. In the four cases the actual maps are the encoded slice sum, $D_0f$, the list of image-edge differences and $v\mapsto((q_j^tu)(q_j^tv))_j$. Direct-sum restriction, passage to $\operatorname{im}f$, telescoping along paths, and fixing $u$ give the inverse interpretations. For the unrestricted extension choose a complement to the lost directions **containing** $\ker R$. An arbitrary complement to $\ker P$ can lose this property.

**T3 · Attempts to break it.** Two equal source slices with different answers work separately. Even all matrix amplifications allow one copy when the three eigenspaces require two. The same scalar tests allow a larger codomain with a silent summand. In the Boolean graph the two disconnected atom edges still join to top. At 18 independent-position probes complementary nines survive. A repeated nineteenth probe leaves them undetected. A nonzero alternating matrix passes every bilinear diagonal probe, so the product restriction matters.

**T4 · Closure.** The graph argument requires all admissible images and all specified seed sets for the global clause. The product argument quantifies over every nonzero first factor and uses actual ten-row independence. Integer Vandermonde rows supply a check of that hypothesis pattern. The comparator's own matrices and annihilators supply its Choi dimension. **NO_FORCED_LINK** from that dimension to the product cutoff alone, or from the pairing quotient to surjectivity onto an enlarged target.

## Why do moments and legs require different extra data?

**T1 · Prototype.** In a positive metric the skew action on a mark supplies squared masses at known speeds. In a chain of trivial-tail flags, ordered jumps specify inventories of integer heights. Either problem can lose information on passing to a sum.

**T2 · Representation.** Move the skew operator across the pairing twice to recover evaluation at squared speeds. The first two rows at speeds $0,1$ separate the two masses by subtraction. For flags, the rectangular quotient counts transitions and each label has a height at every prefix. On a fixed assignment the ordered product of partial shifts has at most one preimage of the origin. The full observation row pulled back from that origin therefore differs from the desired origin row by one negative direction exactly on failure. Direct sums retain the assignment labels.

**T3 · Attempts to break it.** The two unit axes have the same spectrum and different stationary mass $0,9/25$. The flag parity example has total zero with nonnegative aggregate prefixes. Even zero column totals alone can fail. In $(0,1),(-2,2),(-1,1),(-1,0)$ the second row cannot be paid, though columns can be balanced at the end. In $(-1),(1),(-1)$ the final origin is reachable only from height one. Merely observing a nonzero return row would accept an invalid input.

**T4 · Closure.** Known squared speeds and positive metric are essential to this mass reconstruction. Nonnegative-prefix **integer permutations** decide adjacent types. A valid assignment constructs a split realization and says nothing about nonadjacent intersections in every realization. **NO_FORCED_LINK** between killing an illegal path and reversing a borrowed modular register.

## Why can the two exceptional counts add?

**T1 · Prototype.** A product transmits an input through every intermediate cut. Either the forward or adjoint suffix test can spend the gain budget on that transmitted direction.

**T2 · Representation.** Each normalized Gramian is the pullback of a weighted direct-sum metric. Use the good forward subspace and the inverse image of the good output subspace. Mapping to both quotients costs at most the sum of codimensions. Each cut pairs to the same final energy against $Tx$. Weighted Cauchy–Schwarz then bounds the entire product on that intersection.

**T3 · Attempts to break it.** The two diagonal steps with reversed entries $3,1/2$ put their large eigenvalues $97/32$ on opposite coordinates. Each loss is one and the product exceeds $4/3$ on both directions. Replacing both maps by $I/2$ removes both losses. At depth three changing $b$ from $1/2$ to $2/3$ preserves every diagonal eigenvalue and every strict adjacent decision. The bad matrix passes at $q=2/3$ and fails at $1/3$.

**T4 · Closure.** A uniform conclusion needs a common constant for the full family. The finite-word argument can choose a discount depending on length. The time-homogeneous Stein formulation uses both positive solutions with uniform bounds. The 56 residual tests do not address every depth. A bounded homogeneous transient does not certify forced response or uniform settling.

## Why do the physics and growth gates differ?

**T1 · Prototype.** A triangular step can preserve an old projection or contract the entire state. These are separately measurable properties. A planar damping experiment has a further choice of one or two diagonal passes.

**T2 · Representation.** Eliminating the new variable prices both incoming edges against the same remaining defect. The exact old trace instead follows from commuting the transition with projection and preserving each readout. Freezing that row leaves an ellipse for the new coefficients. In the physics problem the one-pass symmetric generator has diagonal rates $-2p,-2q$. The second pass doubles those diagonal entries while retaining the off-diagonal derivative. Its sufficiency requires the finite-time inequality too.

**T3 · Attempts to break it.** At $c=e=1/32$ separate costs fit and the joint one fails, while the matched projection still commutes. A shared mean changes even with a zero appended coordinate. An upper-right leak of $2^{-40}$ keeps contraction but violates projection. Frozen-row perturbations on the prescribed ray at $5/64\pm2^{-40}$ lie on opposite sides. At rates $1,3$, damping factor $e^{-t}=3/4$ and shear $2$, the input $(3,2)$ has energy $13$. The output energy is $13725/1024$ after one pass and $21599541/4194304$ after two. Reducing the shear to one removes the one-pass gain.

**T4 · Closure.** The sharp radius is for this frozen row and center. Equal old outputs in a hybrid system require unchanged guards and old arithmetic. The damping constants are for ascending rates and the stated order. **NO_FORCED_LINK** to infinite-dimensional evolution, GPU performance or learned robustness.

## Why do three other proposed shortcuts fail?

| T1 · Hypothesis | T2 · Reduction | T3 · Matched control | T4 · Limit |
|---|---|---|---|
| A capped exact inverse must improve the estimator | Expand conditional quadratic risk into residual and noise terms | At variance ratio $2$ the inverse loses to the graph-only conditional mean ($K=0$). At $9/4$ it wins, with the same cap | The comparison depends on the true conditional law and fixed competitors |
| The coarse entropy condition $b\ge\log 2$ is necessary | Count first-heavy cells at levels one and two, pay a stopped residual only once | Four positive margins at three. At two the depth-six law fails the bound, and changing the last split to $33/64$ exposes a competing deeper branch | Strict thresholds and countable conditioning matter. The source supplies the limit theorem. **NO_FORCED_LINK** to linear rank |
| Finite reductions and a long prefix fix the shifted pole | Keep the tag invisible below $M$ and count the remaining fourth-power choices | The pair agrees modulo 30, splits in the coefficient at 7 and first differs by $8/17$ in normalized tagged counts. Abstract counts stay equal | For each finite test there exists a pair. No single distinct pair is asserted to agree at every embedded prime. **NO_FORCED_LINK** to the specially compiled graph |

## Decision record

* **T4_CERTIFIED_BEDROCK** applies to the finite operator proof, the two-sided count and the stated conditional substitutions. The numeric checks are reproducible witnesses.
* **FALSE_BEDROCK_SUSPECT** applies to any proposed shortcut defeated by a matched control above, including replacing a rank budget by an energy budget, inferring uniform safety from a grid, or treating an analytic pole as an observation of a finite series.
* **OPEN_BOUNDARY** includes the formal compilation, independent cross-repository physics comparison, device parity and paired training tests in the [execution queue](GRAND_META_CONVERGENCE_THEOREMS.md#ranked-post-blitz-execution-queue). A future empirical claim requires its own measurements.

