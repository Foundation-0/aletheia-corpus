# Lean proof of the joint cycle laws

[Theorem](../../lean/Conjectures/JointWordFreeGroup.lean) · [From arbitrary words to circuits](#from-arbitrary-words-to-circuits) · [Scope and reproduction](#scope-and-reproduction)

The theorem `FerayNonpower.Joint.joint_cycles` takes any finite family of nonidentity free-group words on a finite alphabet. In degree `N+1` every word uses the same tuple of uniform permutations. The theorem constructs the root data once, before quantifying over the tests, cutoff, degree, labels and modulus. It permits inverses, powers, overlapping generators, repeated words and the empty family.

The [three conclusions](JOINT-CYCLES.md) describe the joint limit of ranked cycle lengths, its separation from counts of short cycles, and the limiting cycle length at a prescribed label in each word. For example, a word and its square use the same limiting partition. The square splits each part marked even into two equal pieces.

The first step of the [joint proof](JOINT-CYCLES.md#1-a-joint-law-for-the-phases) concerns a single random row. Even far apart, its entries can be dependent because all the words use the same permutations. The [phase limit](../../lean/Conjectures/JointWordPhase.lean) controls that dependence in probability, even if one chooses the colorings after seeing the permutations. The [verification issue](https://github.com/1337isnot1337/solved-conjectures/issues/2433) tracks this formalization.

## What the estimate says

Fix a finite disjoint union of cyclically reduced circuits, a finite nonempty palette and a palette permutation at each oriented incidence. Read one representative of each root up to rotation and inversion. Each representative must have no smaller rotational period. A row gives one color at every position. For any probability law on rows, compare the following quantities.

* Pair the sources and targets of each generator in occurrence order, applying the prescribed color permutations. Compare the probabilities of each corresponding partial pattern in both orientations.
* Sum the entropies of the target lists, using just one orientation per generator. Subtract the entropy of the whole row.

[The stability theorem](../../lean/Conjectures/JointWordRoots.lean) says that for every positive tolerance, a single positive threshold works for every row law. If the absolute discrepancies of all the pattern probabilities and the entropy excess above are at most that threshold, the law is within the tolerance in total variation of the product of its individual marginals. Zero probabilities are allowed.

## Proof map

1. [Submodularity](../../lean/Conjectures/JointWordEntropy.lean) uses the existing cylinder probabilities. A compatible pair of prescriptions fixes a single pattern on the union. Its normalized weight is at most one, even for a zero-mass cell.
2. Every phase has [two distinct incidences](../../lean/Conjectures/JointWordCircuits.lean), including a loop. In the [entropy bound](../../lean/Conjectures/JointWordCover.lean), remove one list. All phases still occur once, and its complement still occurs twice. This bounds the independence deficit for that particular list by the total entropy gap.
3. [Transport](../../lean/Conjectures/JointWordTransport.lean) pulls a splitting of a target list back along the signed edge bijection. Two positions no splitting can distinguish must [read the same periodic string](../../lean/Conjectures/JointWordSeparation.lean) going forward or backward. The [finite root tests](../../lean/Conjectures/JointWordRoots.lean) rule this out. A reflection of the same circuit would either reverse a letter into itself or force adjacent inverse letters.
4. [Compactness](../../lean/Conjectures/JointWordStability.lean) turns this equality argument into the uniform estimate. The comparison product uses each position's own marginal, so different circuits need not have the same color proportions.

## From signed words to random rows

For a fixed finite common palette, choose a palette permutation at each circuit start. Allow its coloring to disagree with the prescribed change under the entire word at a bounded number of labels. At a position, read the starting color through the inverse of the prefix leading to it. Use the **same uniform label** at all positions on all circuits.

The theorem `Roots.phase_limit` in [JointWordPhase.lean](../../lean/Conjectures/JointWordPhase.lean) proves that for any fixed positive tolerance, the fraction of generator tuples admitting even one such family of colorings whose row law differs from product by at least that tolerance tends to zero. The fraction counts independent uniform input permutations, one per generator. The lemma `row_marginal` identifies each factor as the empirical color law at its circuit start.

* [Edge tests](../../lean/Conjectures/JointWordEdges.lean) allow both directions of an edge to constrain the same permutation. Only one direction contributes a factor in the probability bound.
* [Counting](../../lean/Conjectures/JointWordCounting.lean) sums over all arrays of each type and then over histograms. For any fixed number of generators this bound tends to zero at every fixed positive entropy threshold. [The array limit](../../lean/Conjectures/JointWordArrayLimit.lean) combines it with deterministic stability.
* [Signed traversal](../../lean/Conjectures/JointWordOriented.lean) transports the exceptional set of labels along a reversed edge and inverts the palette map. The [offset calculation](../../lean/Conjectures/JointWordOffsets.lean) locates the wrap at which the full-word coloring constraint is needed. The [prefix calculation](../../lean/Conjectures/JointWordPhase.lean) then applies the result to all allowed colorings together.

## One switch across all the words

[The switch identity](../../lean/Conjectures/JointWordSwitch.lean) is exact. Changing one generator by a right transposition preserves the joint input law, and therefore the sum of the changes of any joint observable is zero. At a positive occurrence pull the endpoints back through the preceding prefix. At a negative occurrence use the prefix through the letter itself. If this is the last letter, the latter prefix is the full word. Coincident endpoints are allowed.

[The source map](../../lean/Conjectures/JointWordSources.lean) is injective on all occurrences of the selected generator, across all circuits and both signs. At a phase following a negative occurrence, read the color through the incoming edge. This shifts the twist and at most doubles the per-step error budget. It gives exactly the color at the required endpoint, including at a negative wrap.

[The joint endpoint theorem](../../lean/Conjectures/JointWordEndpoints.lean) compares the two lists of colors obtained from a single pair of uniform labels to those obtained from fresh independent labels at every occurrence. For every fixed positive tolerance, the probability that some allowed coloring and some test bounded in absolute value by one distinguish these laws by at least the tolerance tends to zero. The test may use the entire pair of lists. [The ordered formula](../../lean/Conjectures/JointWordOrdered.lean) connects the actual endpoints to the same transposition operator as in the original proof.

## What the switches imply for an individual circuit

Fix one circuit and one generator. Let the number of cuts be the total number of times that generator occurs, counting both signs. Start at the permutation produced by the word. Independently for each cut, multiply on the right by a transposition with two fresh uniform labels, sampled with replacement. Use the identity at coincident labels.

The [two stationarity estimates](../../lean/Conjectures/JointWordRanked.lean) say that the expected change tends to zero for the following statistics.

* The total number of cycles, without any normalization. The argument only bounds its change.
* Any continuous real test of the decreasing normalized cycle lengths in the product topology.

[Restriction to a circuit](../../lean/Conjectures/JointWordRestrict.lean) completes the source map to a permutation of its positions. This supplies extra labels at positions the selected generator never uses. [The comparison](../../lean/Conjectures/JointWordComparison.lean) controls observables on pairs of cut lists by their variation at matching colors and by collisions in the independent colors. [The drift bound](../../lean/Conjectures/JointWordDrift.lean) then uses exact stationarity of the true update. Colorings, cycle geometry and finite-sample approximation are reused from the positive-word proof.

## The limit for one signed root

Choose one circuit in a finite family satisfying the [root tests](../../lean/Conjectures/JointWordRoots.lean), with its designated start and exact positive length. Use independent uniform permutations for the generators and their inverses for reverse letters. Normalize each cycle length by the degree of the permutations, put the lengths in decreasing order and pad with zeros.

The theorem `Roots.l1_limit` in [JointWordMarginal.lean](../../lean/Conjectures/JointWordMarginal.lean) gives convergence in law to the ranked uniform stick partition, also called Poisson–Dirichlet with parameter one. It covers every bounded real test that is continuous for the sum of the absolute coordinate differences. The finite expectation in this statement is the average over the generator tuples themselves.

1. [Control of small cycles](../../lean/Conjectures/JointWordTight.lean) uses any generator appearing in the circuit. If it occurs a total of $`r`$ times, the expected fraction of labels in cycles of normalized length at most $`t`$ is eventually at most $`16rt + \varepsilon`$ for every fixed positive threshold and tolerance. This gives a fixed number of leading ranks whose expected mass is arbitrarily close to one.
2. [Subsequence laws](../../lean/Conjectures/JointWordLaws.lean) live first on the compact set of decreasing nonnegative sequences of mass at most one. The preceding estimate forces the missing mass, a nonnegative quantity, to have expectation zero. Every limiting law is therefore supported on unit partitions. The discrete kernel estimate also shows invariance under the corresponding power of the split–merge kernel.
3. [Uniqueness for every positive power](../../lean/Conjectures/NonpowerWordConclusions.lean) identifies every subsequential law. On unit partitions, coordinate convergence implies convergence in the [sum norm](../../lean/Conjectures/NonpowerWordNormLimit.lean).

The proof allows any finite number of generators and both signs. It identifies the distribution of one ranked list at a time. To treat several lists we use the following argument.

## Separate root classes on the same permutations

The theorem `Roots.unmarked_limit` in [JointWordUnmarked.lean](../../lean/Conjectures/JointWordUnmarked.lean) treats any finite set of designated starts in the root family above. For each start, choose a bounded real test continuous in the product topology on real sequences. Evaluate all tests on their ranked lists using the same generators. The expected product converges to the product of their expectations on the ranked uniform stick law. Different tests are allowed at different starts. This is the product-test formulation for the unmarked roots.

### Comparing all the cuts

* [One palette](../../lean/Conjectures/JointWordPalette.lean) suffices for the chosen accuracy. [The vector of cut labels](../../lean/Conjectures/JointWordVector.lean) uses disjoint positions for different circuits. Refreshing one [block of labels](../../lean/Conjectures/JointWordBlocks.lean) shows that the independent average factors exactly.
* [Maximizing over each color class](../../lean/Conjectures/JointWordFiber.lean) allows the [collision cost](../../lean/Conjectures/JointWordCost.lean) to be evaluated under the independent law. Only collisions within a circuit count. [The product comparison](../../lean/Conjectures/JointWordBlockComparison.lean) then applies to every circuit together.
* [The simultaneous switch](../../lean/Conjectures/JointWordSimultaneous.lean) compares the actual update of one generator with the prescribed independent transpositions. Averaging and [bounding the exceptional fraction](../../lean/Conjectures/JointWordControl.lean) give vanishing error on every subfamily. The [kernel approximation](../../lean/Conjectures/JointWordReduction.lean) sends the independent switches to powers of the split–merge kernel.

### Why stationarity gives independence

The Lean proof uses a two-step difference directly. It needs no rate of mixing. All expectations in the next two steps use the stick law.

1. Right multiplication of a uniform permutation by a transposition is an involution. Passing this identity to the limit gives [reversibility and contraction](../../lean/Conjectures/JointWordReversible.lean).
2. For a bounded continuous test, the mean square of its iterates is nonincreasing. The squared norm of the difference between iterates two steps apart is the second difference of that sequence. It tends to zero, and so does the [mean absolute difference](../../lean/Conjectures/JointWordDissipation.lean).
3. Choose one circuit and a generator it uses. Stationarity advances the test on that circuit arbitrarily far while keeping the tests on the others [uniformly bounded on unit partitions](../../lean/Conjectures/JointWordBounds.lean). Thus [weighting by those other tests](../../lean/Conjectures/JointWordFactor.lean) leaves the chosen coordinate invariant under two steps. For a nonnegative weight of positive mean, the [normalized weighted law](../../lean/Conjectures/JointWordTilt.lean) is a probability supported on unit partitions. Uniqueness for two steps identifies it with the original stick law. Zero weights and signed tests follow by integration and adding a constant.
4. [Induction](../../lean/Conjectures/JointWordProducts.lean) separates one factor at a time. [Compactness](../../lean/Conjectures/JointWordCriterion.lean) passes from this identity for every subsequential law to convergence of the product expectations.

## Joint convergence in the sum norm

Fix any finite list of distinct designated roots, including the empty list. On each list of cycle lengths take the sum of absolute differences, then add those distances across roots. The theorem `Roots.joint_l1` in [JointWordUnitFamily.lean](../../lean/Conjectures/JointWordUnitFamily.lean) allows any bounded real function continuous in this distance. Its expectation tends to the expectation under the product of independent ranked uniform stick laws. The test can depend on the whole family at once.

[Product tests on compact subpartitions](../../lean/Conjectures/JointWordStone.lean) determine weak convergence by Stone–Weierstrass. The coordinate functions separate points. Every sampled vector and the limiting product law live on the subspace of unit partitions. Intersecting closed sets of the ambient space with this subspace transfers weak convergence there. On this subspace, coordinate convergence forces convergence in the sum norm.

For each individual root, [the cycle containing a specified label](../../lean/Conjectures/JointWordFixedLabel.lean) has normalized length converging in distribution to the uniform law on the unit interval. The label may vary with the degree. Simultaneous conjugation preserves the generator law and works for inverse letters as well.

## How often a switch changes short counts

The theorem `Roots.robust_short` in [JointWordShortBins.lean](../../lean/Conjectures/JointWordShortBins.lean) allows a finite list of root powers. The same root may appear with several fixed positive exponents. Fix a cutoff and any event determined by the counts up to that length for all these powers. Even if the event varies with the degree, the probability that changing one generator by a uniform pair of labels changes the event tends to zero. The profile in Lean counts labels in each bin. A cycle of length five contributes five to bin five.

1. [The period at a label](../../lean/Conjectures/JointWordPeriod.lean) after a positive power is the old length divided by its greatest common divisor with the exponent. For a short cycle of the power the old length is at most the cutoff times the exponent.
2. [Count the switch endpoints](../../lean/Conjectures/JointWordHits.lean) on these old cycles. Each endpoint separately is uniform given the generators. No independence between endpoints is needed. The expected fraction of labels on cycles below any fixed length bound tends to zero by the specified-label limit.
3. [Sum the bounds and reverse the switch](../../lean/Conjectures/JointWordExposure.lean). The switched tuple and endpoints have the same joint law as before the switch. Untouched short cycles survive. Applying this in both directions accounts for any newly created short cycles too.

## Independence from short counts

The theorem `Roots.separate_short` in [JointWordSeparationLimit.lean](../../lean/Conjectures/JointWordSeparationLimit.lean) treats a bounded continuous test of the whole family of unmarked ranked roots, in the sum norm. Multiply this test by the indicator of any event on the short profiles of fixed powers, as above. The difference between its expectation and the probability of the event times the limiting independent stick expectation tends to zero. The list of roots in the test and the list in the event need not coincide. All starts must belong to the same fixed family.

The proof handles any event that a switch of each generator changes with probability tending to zero.

* [Give one extra copy](../../lean/Conjectures/JointWordCopies.lean) to every tuple in the event. The new uniform sample has density at most two relative to the original. This avoids division by the event probability and includes events of probability zero.
* [The change of the indicator](../../lean/Conjectures/JointWordBiasedMove.lean) controls the error in stationarity under the enlarged sample. Bounding the absolute cut comparison error before averaging allows [all product identities](../../lean/Conjectures/JointWordWeightedCuts.lean) to transfer to this sample.
* The bound on the density controls the expected missing mass beyond any fixed number of ranks. Each [limiting marginal](../../lean/Conjectures/JointWordBiasedLaw.lean) has unit mass and a positive power of the kernel preserves it. The earlier uniqueness and product argument therefore give [the same joint law](../../lean/Conjectures/JointWordBiasedJoint.lean) as in the original sample. Subtracting the original expectation removes the extra copies.

### Uniformity over the events

[The covariance formulation](../../lean/Conjectures/JointWordCovariance.lean) subtracts the product of the two actual finite expectations. The difference from using the limiting stick expectation is bounded by the error in the unweighted convergence, uniformly over the event. For every fixed bounded continuous test of the unmarked roots, `Roots.short_covariance` proves convergence to zero of the supremum of the absolute covariance over all events on the short profiles of the fixed powers.

## A conditional comparison for residues

[The residue test](../../lean/Conjectures/JointWordResidueTest.lean) concerns **one** family of parts undergoing marked splits and mergers. The marks take values in a finite abelian group, which can be the residues modulo a positive integer. The countable set of slots has a chosen bijection with itself plus a fresh slot. Each part has a nonnegative mass and the total is one. A pair of slots is drawn independently by mass. If they coincide, split the mass at a uniform fraction and give one child a fresh uniform mark. The other child takes the difference from the parent. Otherwise merge by adding both masses and marks, leaving the vacated slot at mass zero.

Choose a finite list of distinct slots by their masses and a spare outside the list. Require a measurable common lower bound on their masses that is strictly positive almost surely, and a fixed initial slot with positive mass almost surely. The bounded test may use the whole mass sequence and the marks on the chosen slots. Its centered version subtracts the test averaged over independent uniform marks at those slots and must be measurable.

**Stationarity hypothesis.** Fix any positive period. For each sign and each positive cutoff, take the signed centered test and subtract twice the test bound when the common lower bound is below the cutoff. Form the sums of its expected values over any finite number of rounds, each round consisting of the specified number of moves. The hypothesis `PreservesRewards` requires the integral of each such sum under the initial law to be unchanged by one more round. This is a hypothesis about these particular tests only. The labels of the slots themselves need no stationary law.

Under those assumptions, `Window.uniform` proves that the centered test has expectation zero. This is the comparison with independent uniform marks. For several circuits the proof establishes [stationarity on finite marked samples](#stationarity-on-products-of-finite-marked-samples) and [iterates the sample identities](#iterating-the-sample-identities) to account for the other circuits.

### Proof by tracking one growing group of parts

1. Fix the unmarked moves. [Exchange invariance](../../lean/Conjectures/JointWordExchanges.lean) means that adding a group element at one slot and subtracting it at another preserves the law of the marks. [Mergers and splits](../../lean/Conjectures/JointWordCarry.lean) carry these symmetries forward. Start with the initial slot. Keep both children at a split of a member and the combined part at a merger with a member. [Every pair of members](../../lean/Conjectures/JointWordCluster.lean) admits an exchange. If the chosen slots and the spare belong to this group, the spare absorbs any translation on the chosen slots. Averaging translations gives the independent uniform law.
2. [The tracked mass](../../lean/Conjectures/JointWordClusterGrowth.lean) never decreases. Suppose its initial mass and a part outside it are both at least $`t`$. Hitting the tracked group first and this part second already gives [an expected gain](../../lean/Conjectures/JointWordExposureCost.lean) of at least $`t^3`$. [The conditional error](../../lean/Conjectures/JointWordObserve.lean) is therefore bounded by twice the test bound times the sum of three terms. The first two are indicators of a small initial slot and a small lower bound. The third is the next expected gain divided by $`t^3`$.
3. [History states](../../lean/Conjectures/JointWordTrace.lean) keep the finite uniform sample of fresh marks separate from the masses. [One move](../../lean/Conjectures/JointWordPlay.lean) and [averaging the moves](../../lean/Conjectures/JointWordSlotKernel.lean) turn the gain into a decrease of the remaining untracked mass. [Bounded measurable tests](../../lean/Conjectures/JointWordSlotRegular.lean) remain admissible under the transition.
4. [Iteration](../../lean/Conjectures/JointWordPeriods.lean) can charge the gain at the first move of each round. The total available mass is one. [Stationarity](../../lean/Conjectures/JointWordBudget.lean) makes the integrated sum grow linearly with the number of rounds. Dividing by that number removes the term paid for by mass gains. Finally [the two small-mass costs](../../lean/Conjectures/JointWordWindow.lean) tend to zero by dominated convergence. Both signs give equality.

## Marked transitions from actual permutations

The theorem `marked_steps` in [JointWordActualSteps.lean](../../lean/Conjectures/JointWordActualSteps.lean) starts with a sequence of permutations of growing degree. Sort the normalized cycle lengths and attach each original integer length modulo a fixed positive integer. Assume the masses converge coordinatewise to a unit partition and the marks eventually agree at every slot of positive limiting mass. Then, after any fixed number of independent uniform transpositions, expectations of bounded measurable tests which respect relabelling and are continuous under this matching converge to those of the marked transition above.

This is a transition limit with specified starting states. The comparison below treats switches of generators shared across words, for tests of a finite sample.

### The two choices at a split

[Moving a directed distance forward by one](../../lean/Conjectures/JointWordMesh.lean) changes its scaled position by one mesh step and translates its residue by one. For each continuous test the error tends to zero, including the two boundary terms. Iterating gives every residue translation. [Averaging all translations](../../lean/Conjectures/JointWordUniformGrid.lean) leaves an ordinary Riemann sum. Thus the limiting split fraction and residue are independent uniforms.

### Passing to several moves

* [Matching slots](../../lean/Conjectures/JointWordMatches.lean) survives each split and merger with positive limiting hit masses. [Compactness of the fraction interval](../../lean/Conjectures/JointWordTestLimit.lean) gives uniform comparison of the tests along any convergent sequence of starting states. This includes tests that vary with the degree.
* For [one ordered pair](../../lean/Conjectures/JointWordOffsetPlay.lean) of positive limiting mass the integer length tends to infinity. Pairs of vanishing weight contribute zero in the limit. To [sum over all pairs](../../lean/Conjectures/JointWordWeightLimits.lean), add or subtract a constant times their probabilities and use finite subsums of nonnegative terms. The probabilities on each side sum to one. [The resulting estimate](../../lean/Conjectures/JointWordMeshKernel.lean) iterates for every fixed number of moves.

### Checking the discrete rule

[Relabelling the slots](../../lean/Conjectures/JointWordReindex.lean) respects the transition, with the new split slot matched to the new split slot. [Sorting](../../lean/Conjectures/JointWordSort.lean) permutes a finite list padded with zeros, even with repeated masses. [The sorted updates](../../lean/Conjectures/JointWordSortMoves.lean) coincide with the ranked operations. [Integer arithmetic](../../lean/Conjectures/JointWordGridTags.lean) identifies both marks after a split and the combined mark after a merger. [The finite average](../../lean/Conjectures/JointWordInputMove.lean) includes directed distance zero, so it agrees with sampling two labels with replacement.

## Shared switches and finite marked samples

For each selected root, sample a fixed finite number of labels with replacement. Record which labels lie on the same cycle and each sampled cycle length modulo a fixed positive integer. Apply a bounded test on each circuit and multiply the results.

* [The absolute comparison](../../lean/Conjectures/JointWordMarkedTransfer.lean) holds in the finite root model. Compare one uniform transposition of a shared generator with independent transpositions at each occurrence in the words. In both cases take the conditional expectation of the product given the input permutations. The mean absolute difference tends to zero.
* [The uniform comparison](../../lean/Conjectures/JointWordMarkedUniform.lean) gives approximate stationarity under the independent moves. Add a copy of each input in any event on the bounded-length counts of fixed positive powers. The error in the expectation tends to zero uniformly over the events. The empty event gives the ordinary law.
* These are statements for finite samples. The next section describes how to pass to a limiting law for these tests.

### What moving an endpoint preserves

Consider a block of vertices visited by a cycle. Keep a probe outside the block. Move one endpoint of a transposition within the block, holding the other endpoint fixed outside.

* In [a union of whole cycles](../../lean/Conjectures/JointWordClosedResidue.lean), the external probe either keeps its original length or sees the addition of one cycle. Record the residue of each original cycle.
* On a proper arc, [use the negative distance to an outside point](../../lean/Conjectures/JointWordTracks.lean) as phase. The [cycle count comparison](../../lean/Conjectures/JointWordMovingProbe.lean) preserves the membership of each external vertex in the new probe cycle. It also handles the edge from the other endpoint back into the arc.
* [Add a telescoping phase difference](../../lean/Conjectures/JointWordTelescope.lean) to the unit length of each edge in the probe cycle. The sum is unchanged modulo the chosen integer. Every internal edge now contributes zero. For endpoints of equal phase the [remaining contributions](../../lean/Conjectures/JointWordArcResidue.lean), including both correction terms from the swap, agree.
* Move [both endpoints](../../lean/Conjectures/JointWordMovePair.lean), then [all the pairs](../../lean/Conjectures/JointWordMovingRows.lean) in the word. Distinct touched blocks ensure that each new comparison retains the original edges on the relevant blocks.

### Which colors to compare

[Attach one bit and a residue](../../lean/Conjectures/JointWordDyed.lean) to each block color. The bit selects the update rule. The residue advances by one on an arc and stays fixed on a union of cycles. The same permutation of the refined palette works everywhere except at the block boundaries. [Probe errors](../../lean/Conjectures/JointWordMarkedSample.lean) are bounded by the chance a sample hits a touched block.

[One palette](../../lean/Conjectures/JointWordMarkedCover.lean) works for the whole family at each accuracy. Match the refined colors in the [joint comparison](../../lean/Conjectures/JointWordMarkedMany.lean), but count collisions on the original blocks. [The exceptional probability](../../lean/Conjectures/JointWordMarkedCost.lean) uses the existing phase estimate for the fixed twist.

## Stationarity on products of finite marked samples

[The subsequence theorem](../../lean/Conjectures/JointWordArraySubsequence.lean) now applies to the signed roots themselves, including the sample enlarged by a robust event. From every sequence of degrees tending to infinity one can extract a limit of the ranked masses together with their residue marks. Its projection onto masses is the product of the ranked stick laws.

For every generator, run the limiting marked transition independently on the selected circuits. Each circuit makes as many moves as there are occurrences of that generator in either orientation. The limit preserves the expectation of every product of bounded tests of the finite marked samples. For every circuit there is such an update with at least one move there. This leaves the identification of the joint law of the marks from these stationarity identities.

### Matching a finite sample with the slot process

* [Product weights](../../lean/Conjectures/JointWordChance.lean) on all tuples of sampled slots sum to one. [Sampling from the array](../../lean/Conjectures/JointWordDraw.lean) is invariant under relabelling. [Continuity](../../lean/Conjectures/JointWordDrawLimit.lean) only needs eventual agreement of marks on positive limiting slots. A tuple including any zero limiting mass has probability tending to zero.
* [Assign the cycles to the sorted slots](../../lean/Conjectures/JointWordCycleSlots.lean) by matching the counts at each mass. This keeps different cycles distinct even at a tie. [The resulting slot index](../../lean/Conjectures/JointWordIndexCycles.lean) has the correct probabilities, equality relation and marks. [Independent sampling with replacement](../../lean/Conjectures/JointWordSampleSlots.lean) consequently gives exactly the same observations at each finite degree.

### Passing to the limit

1. Record [subpartitions and discrete marks](../../lean/Conjectures/JointWordArrays.lean) in a compact space. [The projection](../../lean/Conjectures/JointWordArrayLaw.lean) onto the masses converges by the unmarked result, so [all the mass is present](../../lean/Conjectures/JointWordStickProjection.lean) almost surely in every subsequential limit.
2. For a closed target set, take the [closures of all inputs](../../lean/Conjectures/JointWordLateInputs.lean) from degree indices beyond each cutoff whose observations lie in the set. At a point of their intersection that satisfies the sequential convergence criterion, the limiting observation belongs to that closed set. The closed-set bound for weak convergence then applies even though the observations vary with the degree. [Clipping at the common bound](../../lean/Conjectures/JointWordSampleExpectation.lean) gives convergence of expectations.
3. Apply this to [products after fixed numbers of moves](../../lean/Conjectures/JointWordArrayDraw.lean). [Both expectations](../../lean/Conjectures/JointWordArrayAverage.lean) converge on the same subsequence. Their difference tends to zero by the finite sample comparison, giving [exact stationarity for these tests](../../lean/Conjectures/JointWordArrayStationary.lean).

## Iterating the sample identities

[The repeated-round comparison](../../lean/Conjectures/JointWordSampleRounds.lean) holds for the product of sample tests after any fixed number of rounds, even when the numbers of moves differ among the circuits. The proof needs no stationarity for names of individual slots.

### What two more labels reveal

An observation on $`k`$ probes after one move can be evaluated on $`k+2`$ probes before it. The first two probes are the independent hits used for the move.

1. [A map on individual samples](../../lean/Conjectures/JointWordDrawMap.lean) transports every finite sample. For [independent pairs](../../lean/Conjectures/JointWordPairDraw.lean), sample the two coordinates separately.
2. At a split, [toss a coin for each probe](../../lean/Conjectures/JointWordCoinIndex.lean) with success probability equal to the split fraction. [Use this choice](../../lean/Conjectures/JointWordRoute.lean) only for probes on the split part. At a merger identify both hit indices. [The original equality relation and marks](../../lean/Conjectures/JointWordNextRecord.lean) determine the new ones given those choices and the new split residue.
3. [Average the new observation](../../lean/Conjectures/JointWordPullSample.lean) over the independent choices and integrate the fraction. [Interchanging the countable sum and integral](../../lean/Conjectures/JointWordKernelDraw.lean) is justified by the original bound. The resulting identity is exact.
4. [Pad by ignored probes](../../lean/Conjectures/JointWordRepresented.lean) so the separate circuits use a common sample size. This allows another application of the stationary identity.

### A bound for products

[Linearity on unit partitions](../../lean/Conjectures/JointWordSlotLinear.lean) permits a separate sign at each time in the [mass gain argument](../../lean/Conjectures/JointWordSignedRewards.lean). After choosing those signs at the starting state, one obtains a bound for the sum of absolute errors. [Testing one circuit](../../lean/Conjectures/JointWordOneCircuit.lean) gives the stationary expectation of any cost represented by a bounded finite sample. [Keep that circuit](../../lean/Conjectures/JointWordFocus.lean) and bound the remaining factors by their common bound. The [integrated estimate](../../lean/Conjectures/JointWordFocusBound.lean) then controls the product by the expected cost and the initial small-mass term whenever the stated conditional error bound holds.

## Identifying the finite marked samples

The [finite-sample limit](../../lean/Conjectures/JointWordSampleLimit.lean) uses the original shared random permutations. On each selected circuit, draw a fixed number of independent uniform labels with replacement. Observe which pairs lie on the same cycle, and the length of each label's cycle modulo a fixed positive integer. The limiting expectation of a product of bounded functions of these observations has the following description.

* Use independent ranked stick partitions for the different root classes. Draw each probe from its partition by mass.
* Give every **distinct** part hit in a sample an independent uniform residue. [Use the same residue](../../lean/Conjectures/JointWordRecolor.lean) for each repeated hit. One representative of each equivalence class of probes suffices.
* Take the product of the single-circuit expectations. This holds also after adding one copy of each input in a robust event. [Removing those extra copies](../../lean/Conjectures/JointWordSampleSeparation.lean) proves separation from events on the fixed short counts of powers, including events depending on the degree.

### When does centering work?

Subtract from one test its average over fresh residues, keeping the equality pattern fixed. Take $`k`$ probes for the test from a larger sample of $`n`$ probes. If the larger sample hits at least $`k+1`$ distinct slots in the cluster and all the tested probes are in it, [a spare slot exists](../../lean/Conjectures/JointWordSpareSlot.lean). It can absorb the constraint on the total residue. The conditional mean of the centered test then vanishes.

The [bound for an arbitrary tuple](../../lean/Conjectures/JointWordProbeCharge.lean) uses three other cases. Charge a small seed separately. If the seed is large and some large slot is outside the cluster, charge the expected mass gain. Otherwise the only costs left are too few distinct slots or a probe on a small slot. For a test bounded by $`M`$, a partition $`x`$ and a further sample of size $`L`$, the [averaged cost](../../lean/Conjectures/JointWordTraceCharge.lean) for these last two exceptions is bounded by

```math
2M\,\mathbb P_x(\text{at most }k\text{ slots in }n\text{ probes})
+4Mn\sum_i x_i(1-x_i)^L .
```

[Linearity](../../lean/Conjectures/JointWordWeightLinear.lean) and [padding with ignored probes](../../lean/Conjectures/JointWordPenalty.lean) make this cost a bounded sample observation, so the stationary estimate applies.

1. A slot of mass less than $`1/(2L+1)`$ has [missing probability at least one half](../../lean/Conjectures/JointWordTinyProbe.lean) in the further sample. The series is the probability that [the first probe is missed by all the others](../../lean/Conjectures/JointWordMissSlot.lean). [Summing over the larger sample](../../lean/Conjectures/JointWordRareSlot.lean) supplies the factor $`n`$.
2. Seeing too few slots means that at least one of the first $`k+1`$ slots [was missed](../../lean/Conjectures/JointWordFewSlots.lean). Each has [positive mass almost surely](../../lean/Conjectures/JointWordPositiveRanks.lean) because the minimum of the corresponding unsorted stick pieces is positive.
3. Send $`L`$ to infinity first at fixed $`n`$. Each summand of the series tends to zero and is bounded by $`x_i`$. The seed cost also vanishes. Then send $`n`$ to infinity, using the finite union bound in step 2. [The pointwise limits](../../lean/Conjectures/JointWordCostLimits.lean) give the [corresponding integral limits](../../lean/Conjectures/JointWordExpectedCost.lean) by domination.

This [annihilates the centered product](../../lean/Conjectures/JointWordCenterZero.lean). [Replace one factor](../../lean/Conjectures/JointWordReplaceOne.lean) and then [all the factors](../../lean/Conjectures/JointWordResample.lean). The refreshed tests depend only on the masses, so the unmarked projection gives [the product law](../../lean/Conjectures/JointWordSampleProduct.lean). Every subsequence admits a further subsequence with this same limit.

## What powers share

For example, take three output words obtained from two distinct roots. Use the first root itself, its square and the cube of the second root. The square keeps every odd cycle of the first root and splits each even cycle into two equal pieces. The cube uses a separate random partition in the limit, even if the two roots contain the same generator.

### Three conclusions for powers

The [joint power theorem](../../lean/Conjectures/JointWordPowerLimit.lean) assumes distinct cyclically reduced signed root circuits as above. The finite list of outputs selects a root for each positive exponent. The selection may repeat a root. Choose any common positive multiple of the exponents for the modulus.

1. `Roots.powers_l1` gives convergence of the joint ranked lists for bounded tests continuous in the sum norm. Use [one marked partition per root](../../lean/Conjectures/JointWordRootLaw.lean), [subdivide by the greatest common divisor](../../lean/Conjectures/JointWordSubdivide.lean) for each selected exponent and sort the children. The same mark stays with its parent across all outputs.
2. `Roots.powers_short` bounds the absolute covariance of each such test with indicators of short-count events. For any fixed cutoff and positive tolerance, one degree threshold suffices for every event.
3. [`Roots.power_fixed_limit`](../../lean/Conjectures/JointWordPowerCDF.lean) gives the limiting distribution function for the normalized length at a prescribed label. The label may vary with the degree. At every real $`t`$ and positive exponent $`d`$ it is

```math
\frac{1}{d}\sum_{a=0}^{d-1}
\min\{1,\max\{0,t\gcd(a,d)\}\}.
```

This is the distribution function of $`U/\gcd(A,d)`$ for independent uniforms on the unit interval and the residues modulo $`d`$. For a square the limit is an equal mixture of $`U`$ and $`U/2`$.

### Recovering the rankings from samples

The argument goes directly from the finite readings to the output laws. [Independent marks on all slots](../../lean/Conjectures/JointWordMarkLaw.lean) give [exactly the fresh averages](../../lean/Conjectures/JointWordMarkIntegral.lean) for finite probes, even if some probes coincide.

* [Concatenating samples](../../lean/Conjectures/JointWordSampleAlgebra.lean) represents the product of two tests on a fixed marked partition. Apply this to [observations common to the finite and ideal rankings](../../lean/Conjectures/JointWordOutputs.lean). All parts of the observation read the same marks. [Linear combinations](../../lean/Conjectures/JointWordObservationSpan.lean) then give the algebra generated by these tests.
* The [power sums of orders at least two](../../lean/Conjectures/JointWordMassMoment.lean) are continuous on compact ranked subpartitions. They [separate rankings](../../lean/Conjectures/JointWordMomentGap.lean). At the first unequal entry, a sufficiently high power of the larger entry exceeds the entire remaining power sum for the other list.
* Each such sum is [a same-part observation](../../lean/Conjectures/JointWordMomentReading.lean) with a residue coefficient. If a parent splits into $`g`$ equal children, its contribution to the sum of powers of order $`p`$ is multiplied by $`g^{1-p}`$. The [moment criterion](../../lean/Conjectures/JointWordMomentRule.lean) thus reduces the proof to checking this identity in both models.
* For a [finite permutation](../../lean/Conjectures/JointWordPowerMoment.lean), average over the starting label and use the exact period of the powered cycle. For the limit, [assign different ranks to tied positive masses](../../lean/Conjectures/JointWordPlace.lean), [preserve the sums](../../lean/Conjectures/JointWordRankSum.lean) and [check measurability](../../lean/Conjectures/JointWordRankOrder.lean). The [enumerated children](../../lean/Conjectures/JointWordChildren.lean) have mass one in total. [Summing their powers](../../lean/Conjectures/JointWordChildMoments.lean) produces the same coefficient.
* [Apply the criterion](../../lean/Conjectures/JointWordPowerOutputs.lean) and the [compact approximation argument](../../lean/Conjectures/JointWordStone.lean) to obtain [weak convergence](../../lean/Conjectures/JointWordOutputLimit.lean). [Return to mass-one rankings](../../lean/Conjectures/JointWordUnitFamily.lean) to get [the sum-norm statement](../../lean/Conjectures/JointWordOutputNorm.lean). Subtracting the finite-degree mean gives [the actual covariance](../../lean/Conjectures/JointWordOutputCovariance.lean). Choosing offending events degree by degree gives the [uniform bound](../../lean/Conjectures/JointWordUniformOutput.lean).

### Following one label

[Refresh the coefficient](../../lean/Conjectures/JointWordFreshSame.lean) on the event that all probes lie on one part. The [centered sample limit](../../lean/Conjectures/JointWordOneCentered.lean) and an [exact identity on finite permutations](../../lean/Conjectures/JointWordPowerProbe.lean) allow replacing the divisor in a moment of the observed mass by one from an independent uniform residue. [Relabelling](../../lean/Conjectures/JointWordPowerLabel.lean) lets us prescribe the label. Extend the comparison to [polynomials](../../lean/Conjectures/JointWordPowerPolynomial.lean) and [continuous functions](../../lean/Conjectures/JointWordPowerComparison.lean) on the unit interval. The original fixed-label limit for the root gives the displayed average. Bound the indicator from above and below by continuous ramps to conclude at every threshold.

## From arbitrary words to circuits

1. [Choose the blocks](../../lean/Conjectures/JointWordBlockChoice.lean) by minimizing length over cyclically reduced lists whose positive powers represent each word up to conjugacy and inversion. Quotient the input indices by equivalence of their blocks. [Conjugacy of cyclically reduced lists](../../lean/Conjectures/JointWordRotation.lean) is rotation, and inversion reverses the order and flips every sign. The [least-period argument](../../lean/Conjectures/JointWordBlockPeriod.lean) rules out a shorter repetition. [Uniqueness](../../lean/Conjectures/JointWordRootUnique.lean) gives the same exponent and root class for any choice. In particular, [two outputs share a class](../../lean/Conjectures/JointWordCircular.lean) exactly when some positive powers are conjugate up to inversion.
2. [Index each phase](../../lean/Conjectures/JointWordCircuitPhases.lean) by a block and a position in it. Cyclic reduction prevents cancellation at the wrap. [Reading from any phase](../../lean/Conjectures/JointWordCircuitTrace.lean) recovers a rotation in the forward direction or its inverse in the backward direction. These facts discharge [all circuit hypotheses](../../lean/Conjectures/JointWordCircuitRoots.lean).
3. [Rename the input tuple](../../lean/Conjectures/JointWordEvaluation.lean) once. A positive letter traverses its permutation backwards. Since each new step multiplies on the left, the walk is the inverse of the free-group evaluation. [Conjugacy and inversion](../../lean/Conjectures/JointWordInvariance.lean) preserve rankings and label histograms. For each positive length, [dividing the histogram by the length](../../lean/Conjectures/JointWordCycleCounts.lean) counts distinct orbits, including fixed points.
4. A conjugator may depend on the sampled generators and move the prescribed label. [Simultaneously conjugate the inputs](../../lean/Conjectures/JointWordFreeLabel.lean) to replace that label by an average over labels. The [finite identities](../../lean/Conjectures/JointWordRealization.lean) now transfer the [three limits](../../lean/Conjectures/JointWordFreeLimit.lean) to the actual word maps. The [residue calculation](../../lean/Conjectures/JointWordResidueLaw.lean) identifies the CDF with the independent uniform experiment. For the square of a non-power, `square_word_tail` gives limiting probability 1/8 above 3/4.

## Scope and reproduction

The [joint theorem](../../lean/Conjectures/JointWordFreeGroup.lean) gives convergence for every bounded test continuous in the sum norm, for any common positive multiple of the exponents. The short-cycle statement gives one degree threshold for all events on the counts through a fixed cutoff. Each prescribed-label CDF holds at every real threshold, with the label allowed to vary with degree. This is a marginal statement for each word. No independence among short counts or among prescribed labels is asserted.

The proof reuses the original [phase definitions](../../lean/Conjectures/NonpowerWordPhases.lean), [entropy equality](../../lean/Conjectures/NonpowerWordEntropy.lean) and [continuity lemmas](../../lean/Conjectures/NonpowerWordStability.lean). See also the [verification of the positive-word theorem](FORMALIZATION.md).

From the repository root with the pinned toolchain and Mathlib cache, run

```sh
python3 scripts/verify_feray_joint_candidate.py
```

On 15 December 2026, the [scoped checker](../../scripts/verify_feray_joint_candidate.py) passed on the homelab with Lean 4.35.0. It checked all 331 project modules in the import closure of [`JointWordFreeGroup`](../../lean/Conjectures/JointWordFreeGroup.lean) with warnings treated as errors, verified 712 required theorems and replayed all 331 modules in the kernel. The axiom audit covered 3,409 declarations, including 2,575 theorems and 301 private declarations. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.

The 338 inputs match the verification manifest with SHA-256 `25aaf21de6afee2418b6baeccfde7a550e05f37d13c95c7cc3e91240c3aa9e2b`. To reconstruct it, take the paths from `source_hashes(MODULES)` in the [verification helper](../../scripts/verify_lean_candidate.py) for the joint checker’s module list and add the four scripts `audit_lean_all_owned.py`, `replay_lean.py`, `verify_feray_joint_candidate.py` and `verify_lean_candidate.py` under `scripts/`. Sort by repository-relative path. Write one line per file with its lowercase SHA-256, one space, the path and a line feed. The scripts have changed since, so use the versions of the four from commits [`743e0b324`](https://github.com/1337isnot1337/solved-conjectures/blob/743e0b324/scripts/audit_lean_all_owned.py), [`3527a3194`](https://github.com/1337isnot1337/solved-conjectures/blob/3527a3194/scripts/replay_lean.py), [`7afeac4f7`](https://github.com/1337isnot1337/solved-conjectures/blob/7afeac4f7/scripts/verify_feray_joint_candidate.py) and [`5d36b03a2`](https://github.com/1337isnot1337/solved-conjectures/blob/5d36b03a2/scripts/verify_lean_candidate.py), in that order.

This record covers the joint theorem’s import closure only. Whole-library and hosted checks are separate. There has been no independent mathematical review or external refereeing.
