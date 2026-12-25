# Shared Lean verification of existing results

These checks cover existing entries in the catalogue. A complete check applies to the
stated result. Parts of the published work that remain written are named in each section.

## Reproducing the checks

Use the pinned Lean 4.35.0 and Mathlib [manifest](../../lean/lake-manifest.json).
The checks below ran on the project server. They are automated checks and
a source comparison by the authoring agent. No independent review of this
integration is claimed. See the [temporary review instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/156).

From the repository root prepare the dependencies and a fresh directory for
the reports, then run any command below in that shell.

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
```

The [target verifier](../../scripts/verify_lean_target.py) compiles the root and its
local imports with warnings treated as errors, checks every owned declaration
and replays the compiled proofs with the pinned kernel checker. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed. Each source
digest below is SHA-256 of the report’s `source_sha256` object encoded
as compact JSON with sorted keys. For example, to reproduce a digest
after checking that target, run the following command.

```bash
python3 - "$out/PostageMain/receipt.json" <<'PY'
import hashlib
import json
import sys

with open(sys.argv[1]) as report:
    sources = json.load(report)["source_sha256"]
data = json.dumps(sources, sort_keys=True, separators=(",", ":")).encode()
print(hashlib.sha256(data).hexdigest())
PY
```

For the combined package use `scripts/verify_lean.sh`. The [hosted workflow](https://github.com/1337isnot1337/solved-conjectures/actions/workflows/lean.yml)
checks the full build separately. Target reports do not establish that result.

## Authors and sources

Each result below links its mathematical argument, original sources and project
record. The [earlier source audit](prior-art-audit-20261214/lean-credit.md)
explains overlapping work and publication dates.

If you use this material, please credit the authors of the result and the
formal proof, and cite [Cinna Davis’s project](https://itsdavis.com/) and
the [specific source](https://github.com/1337isnot1337/solved-conjectures) you used.

## Erdos176Simultaneous

**[Erdős–Graham’s proportional discrepancy question (Erdős 176)](../../results/erdos-176-proportional/) · Complete** · [Source](../../lean/Conjectures/Erdos176Simultaneous.lean) · [Record #1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498)

For every positive discrepancy proportion, one signing of all integers works for every sufficiently large length, all starting points and all positive steps up to the stated exponential bound. At each fixed interior proportion the forcing length eventually exceeds every fixed exponential.

Original formalization of the [paired scales proof](../../results/erdos-176-proportional/PAIRED-SCALES.md) by OpenAI Codex for Cinna Davis. The proof counts threshold patterns by shattering and uses the unnormalized coordinate difference to detect a repeated label. The [source audit](../../results/erdos-176-proportional/AUDIT.md) records the earlier van der Waerden construction and the distinction between thresholds.

The [one-coloring argument](../../results/erdos-176-proportional/ONE-COLORING.md) uses rounded grids. Lean takes integral block lengths `M j 4^j` and dimensions `16 · 2^j`. Nine Gram coefficients per observation account for the quotient carries. Counting assignments after deleting a word’s support gives the required local lemma, and an ultrafilter on finite word families yields one signing. The block estimate charges each crossing to an increase of the grid quotient.

Checked 32 project modules with source digest `9589bd02c8eee340a13bd29a42d683ba4cedfea41fd138c0666d7c68a04e7fbe`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos176Simultaneous --out "$out/Erdos176Simultaneous" --require E176.fixed_length --require E176.superexponential --require E176.simultaneous
```

## FastJLMain

**[Unrestricted fast Johnson–Lindenstrauss embeddings](../../results/fast-johnson-lindenstrauss/) · Complete** · [Source](../../lean/Conjectures/FastJLMain.lean) · [Record #1726](https://github.com/1337isnot1337/solved-conjectures/issues/1726)

A finite distribution chosen before the data preserves every pair of distances and squared distances with probability at least 5/6. Lean checks the dimension and arithmetic cost, the submatrix bound and restricted isometry at every sparsity.

[FastJLEmbeddings](../../lean/Conjectures/FastJLEmbeddings.lean) proves the [pairwise statement](../../lean/Conjectures/FastJLTransfer.lean) and the [uniform sparse-vector statement](../../lean/Conjectures/FastJLRIP.lean). Each [draw](../../lean/Conjectures/FastJLDraw.lean) is uniform on a nonempty finite space. The [circuit rules](../../lean/Conjectures/FastJLCircuit.lean) charge for additions and scalar multiplications, with wiring free. The bound holds for every outcome. It excludes finding the rotations or sampling the map.

The proof adapts the [written construction](../../results/fast-johnson-lindenstrauss/power.md). It removes the exceptional sparse part at the [midpoint](../../lean/Conjectures/FastJLMidpoint.lean) of two chains of Walsh layers. The [induction](../../lean/Conjectures/FastJLInduct.lean) supplies one rotation that works for every support size. Taking copies handles every power of two, with the submatrix estimate raised to the 128th power. The same arithmetic bound holds for the transpose. Six improvements of the exponent suffice on this grid. Fresh block signs give the [probability bound](../../lean/Conjectures/FastJLSubgaussian.lean). This establishes the existence claims without having to reproduce the success probability of the particular mixer distribution in the written proof.

Checked 67 project modules with source digest `b7dbf6a97d51e0af1d1142887692fbb51851cd0bb0eb0404221fa81a31570a8a`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.FastJLMain --out "$out/FastJLMain" --require FastJL.fast_johnson_lindenstrauss --require FastJL.restricted_isometry --require FastJL.small_submatrices
```

## CostelloMain

**[Costello–Elvin’s interval limit question](../../results/costello-elvin-interval-limit/) · Complete** · [Source](../../lean/Conjectures/CostelloMain.lean) · [Record #1850](https://github.com/1337isnot1337/solved-conjectures/issues/1850)

For every homogeneous integer equation, the minimum monochromatic proportion for two colors converges. The template formula and the result on joint distributions for systems remain written proofs.

The [minimum](../../lean/Conjectures/CostelloInterval.lean) runs over all red-blue colorings of the first n positive integers. Solutions are ordered and may have equal coordinates. An empty solution set contributes zero.

The proof uses a finite cyclic group large enough to [preserve the integer equation](../../lean/Conjectures/CostelloEmbedding.lean). With at least three nonzero coefficients, a [Fourier estimate](../../lean/Conjectures/CostelloChange.lean) controls the error of smoothing the coloring. A [transfer argument](../../lean/Conjectures/CostelloTransfer.lean) copies the weights and the interval to all large lengths in an arithmetic progression by preserving a finite set of frequency relations. The [rounding step](../../lean/Conjectures/CostelloRounding.lean) fixes one color at a time and charges the loss to tuples with repeated coordinates.

Both the minimum count and the total count can only increase with the length. This [fills the gaps](../../lean/Conjectures/CostelloInterpolation.lean) between terms of the progression. If a positive solution exists, [perturbing a multiple of it](../../lean/Conjectures/CostelloScatter.lean) gives a positive limiting denominator after normalization. With fewer than three nonzero coefficients, the [remaining cases](../../lean/Conjectures/CostelloSparse.lean) use alternating colors on chains or a balanced split of the interval.

Checked 54 project modules with source digest `cd1f75dfc45edb530132570eb6efac36cc847af015da1051f3ab550db54315d4`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CostelloMain --out "$out/CostelloMain" --require Costello.interval_limit --require Costello.rich_limit --require Costello.transfer --require Costello.total_limit --require Costello.least_limit --require Costello.flat_limit --require Costello.Two.limit
```

## OddEquationMain

**[Dong–Mani–Pham–Tidor’s odd-length conjecture](../../results/odd-linear-equations/) · Complete** · [Source](../../lean/Conjectures/OddEquationMain.lean) · [Record #1862](https://github.com/1337isnot1337/solved-conjectures/issues/1862)

One balanced coloring beats the random benchmark for every equation on a finite list. The proof covers every odd length from three upward, every fixed number of colors from two upward and the exact two-color perturbation formula.

The [equations](../../lean/Conjectures/OddEquationLaw.lean) have nonzero integer coefficients of both signs. The [count](../../lean/Conjectures/OddEquationCore.lean) includes ordered solutions with repeated coordinates. The [step function](../../lean/Conjectures/OddEquationSteps.lean) is a finite sum of rational jumps. Its integral is the sum of their heights times the lengths of their right tails.

The proof uses [finite differences](../../lean/Conjectures/OddEquationTransform.lean) to count solutions on the integer grid. The [two-color identity](../../lean/Conjectures/OddEquationPolynomial.lean) has a positive rational coefficient and an error at most a constant divided by the interval length, uniformly for perturbations of magnitude at most one. For a [finite family](../../lean/Conjectures/OddEquationFamily.lean), the proof first makes a saving with probabilities arbitrarily close to uniform. It then [chooses colors one integer at a time](../../lean/Conjectures/OddEquationObjective.lean) and [balances the classes](../../lean/Conjectures/OddEquationRepair.lean). For two colors and one equation the upper bound loses at most a constant divided by the square root of the interval length.

Checked 65 project modules with source digest `ac1598888d94eeb31bc679e60018b8a2552868b0c26febf3b3be597bfae9d533`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.OddEquationMain --out "$out/OddEquationMain" --require OddEquation.perturbation_formula --require OddEquation.weighted --require OddEquation.simultaneous --require OddEquation.uncommon --require OddEquation.balanced_formula
```

## SaxtonMain

**[Saxton–Yu’s permanent conjecture](../../results/saxton-yu/) · Complete** · [Source](../../lean/Conjectures/SaxtonMain.lean) · [Record #1935](https://github.com/1337isnot1337/solved-conjectures/issues/1935)

The weighted squarefree coefficient, nonzero permanent and exact essential-cover bound hold over every field of characteristic zero. Lean also proves the block and doubling results and the sharp term-rank bound.

[Saxton.matrix](../../lean/Conjectures/SaxtonMain.lean) selects distinct columns and computes the permanent of the submatrix with all rows retained. The [row-power theorem](../../lean/Conjectures/SaxtonSquarefree.lean) identifies the squarefree coefficient with a column coefficient multiplied by a product of factorials. [Saxton.quotient](../../lean/Conjectures/SaxtonQuotient.lean) states nonvanishing modulo the squares of the variables.

The proof works directly in the given field. After the [tight-set reduction](../../lean/Conjectures/SaxtonInduction.lean), the [support inequalities](../../lean/Conjectures/SaxtonMatrixOrder.lean) control the order of a polynomial differential form at each span of column and coordinate vectors. A [deletion and restriction argument](../../lean/Conjectures/SaxtonHorizontal.lean) and [contraction](../../lean/Conjectures/SaxtonCartan.lean) give a [decomposition](../../lean/Conjectures/SaxtonLogarithmic.lean) into selected products and an exact form. One [coefficient](../../lean/Conjectures/SaxtonPeriod.lean) equals one on the starting form and zero on the exact term. If all the proposed column coefficients vanished, [every selected product](../../lean/Conjectures/SaxtonSelected.lean) would contribute zero. This contradiction proves [weighted selection](../../lean/Conjectures/SaxtonExistence.lean). The analytic and geometric lemmas used in the written proof are outside the formal argument.

The [block and doubling theorems](../../lean/Conjectures/SaxtonBlocks.lean) use matchings of nonzero entries. [Shader’s bound](../../lean/Conjectures/SaxtonRank.lean) applies to each matching, including a maximum one. [Two-by-two sign blocks](../../lean/Conjectures/SaxtonOptimal.lean) attain equality. The [cover bound](../../lean/Conjectures/SaxtonCover.lean) uses the permanent theorem on the remaining coordinates after fixing a subfamily. The [Linial–Radhakrishnan construction](../../lean/Conjectures/SaxtonConstruction.lean) gives equality in every positive dimension.

Checked 103 project modules with source digest `223f736b15a27a93e34824ff693a3a524de313b5c46ac77103cb2ba759c868c8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SaxtonMain --out "$out/SaxtonMain" --require Saxton.Log.logarithmic --require Saxton.Log.selection --require Saxton.squarefree_eq --require Saxton.squarefree --require Saxton.quotient --require Saxton.permanent --require Saxton.matrix --require Saxton.two_blocks --require Saxton.doubled --require Saxton.half --require Saxton.Sharp.optimal --require Saxton.essential_lower --require Saxton.Sharp.upper
```

## PostageMain

**[Faust–Tait’s fixed-order postage stamp limit](../../results/faust-tait-postage-limit/) · Complete** · [Source](../../lean/Conjectures/PostageMain.lean) · [Record #1642](https://github.com/1337isnot1337/solved-conjectures/issues/1642)

Lean proves Conjecture 1.5 for every fixed order at least two with integer or nonnegative denominations. The formulas for the constants, the iterated limit and the restricted problem remain in the written proof.

The [definitions](../../lean/Conjectures/PostageCore.lean) require every integer from one through the range endpoint. Padding a sum with zeros allows up to the prescribed number of terms and retains repeated summands. [Postage.fixed_order](../../lean/Conjectures/PostageMain.lean) gives a finite real limit and `Postage.liminf_eq_limsup` gives the equality asked in [Conjecture 1.5, p. 5](https://arxiv.org/pdf/2507.23627v1#page=5). The proof uses no estimates from the withdrawn preprint.

The starting point is an optimal basis for a large finite interval. Choose a representation for each target below the endpoint and [discard those with repeated labels](../../lean/Conjectures/PostageSeed.lean). Copy the labels, attach [low](../../lean/Conjectures/PostageTiles.lean) and [high digits](../../lean/Conjectures/PostageJoint.lean) and average over translations. [One deletion](../../lean/Conjectures/PostageFirstDeletion.lean) separates the labels within each bucket of nearby sums. [A second](../../lean/Conjectures/PostageSecondDeletion.lean) rules out an edge whose vertices all appear in a different bucket. The [collision bound](../../lean/Conjectures/PostageCollision.lean) and the [count of surviving edges](../../lean/Conjectures/PostageMass.lean) give a [choice of translations](../../lean/Conjectures/PostageChoose.lean) with few deficient sums.

The [placement](../../lean/Conjectures/PostagePlaces.lean) now supplies the slots needed for an [exact lift](../../lean/Conjectures/PostageLifting.lean). After [repairing the gaps](../../lean/Conjectures/PostageRepair.lean), the [comparison of scales](../../lean/Conjectures/PostageConvergence.lean) rules out two distinct limiting values. This direct argument avoids the optimization over measures in the written proof.

Checked 128 project modules with source digest `5a2f8edcbaa8d7e4b132f68715a9c945fbcdfef40b625c7a5edb35225be394c7`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PostageMain --out "$out/PostageMain" --require Postage.fixed_order --require Postage.signed --require Postage.nonnegative --require Postage.liminf_eq_limsup --require Postage.Lift.lifting --require Postage.Joint.joint --require Postage.Place.places --require Postage.primes_in_progressions
```

## PerturbedSquaresSharp

**[Erdős’s additive irreducibility conjecture for perturbed squares](../../results/erdos-perturbed-squares/) · Complete** · [Source](../../lean/Conjectures/PerturbedSquaresSharp.lean) · [Record #428](https://github.com/1337isnot1337/solved-conjectures/issues/428)

Lean proves the sharp lower limit 1, the attaining example, the sparse subsequence estimate for two infinite summands, and total primitivity with either convention for zero.

The [sharp distance proof](../../results/erdos-perturbed-squares/PROOF.md) is due to OpenAI Codex and Cinna Davis. For the natural-number table the Lean argument [counts crossed pairs](../../lean/Conjectures/PerturbedSquaresEnergy.lean), [discards low-weight vertices](../../lean/Conjectures/PerturbedSquaresPrune.lean) and proves the [tenth-power inequality](../../lean/Conjectures/PerturbedSquaresFinite.lean). A [single coordinate partition](../../lean/Conjectures/PerturbedSquaresGroups.lean) controls all cross sums. The [limit theorems](../../lean/Conjectures/PerturbedSquaresLimits.lean) allow real cutoffs and an infinite lower limit. The nonnegative summands cover the positive convention of [Yip’s Conjecture 1.1](https://arxiv.org/html/2501.16620v3#S1). The extra abstract-group version of the finite estimate is outside this check.

Checked 13 project modules with source digest `e5edfffc07d5b5e2326a19498d7bdb01720a7a1b8d64b2d38c364f08b392ebd8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PerturbedSquaresSharp --out "$out/PerturbedSquaresSharp" --require PerturbedSquares.table_bound --require PerturbedSquares.sparse_subsequences --require PerturbedSquares.sharp_lower --require PerturbedSquares.sharpness --require PerturbedSquares.total_primitivity --require PerturbedSquares.yip_conjecture_1_1
```

## CoverProductMain

**[Chung–Erdős–Graham’s covering product problem](../../results/ceg-covering-extrema/) · Complete** · [Theorem](../../lean/Conjectures/CoverProductMain.lean) · [Record #1255](https://github.com/1337isnot1337/solved-conjectures/issues/1255)

Lean proves both extrema and the tests for equality at all orders n ≥ r ≥ 3, including ties. The additional large-order classification and count remain written.

For a finite vertex set and a family of r-sets without isolates, the [formula](../../lean/Conjectures/CoverProductFormula.lean) lists candidate pairs of cover numbers. [Every listed pair occurs](../../lean/Conjectures/CoverProductAttainment.lean). At n = 15 and r = 8 only a vertex cover number of 7 gives the maximum 21. At n = 16 and r = 9 both 4 and 5 give 20. The [test for equality](../../lean/Conjectures/CoverProductTest.lean) uses the family itself and the retained entries in the list.

The [nine-point exclusion](../../lean/Conjectures/CoverProductNine.lean) reduces the existence of the design to a Boolean formula. Lean [checks the encoding](../../lean/Conjectures/CoverProductNineCheck.lean) and [replays the LRAT proof](../../lean/Conjectures/CoverProductNineReplay.lean). A [separate argument](../../lean/Conjectures/CoverProductEleven.lean) excludes the eleven-point case. The [block checker](../../lean/Conjectures/CoverProductBitsSound.lean) verifies the constructions at orders 7, 11, 13 and 15.

Checked 96 project modules with source digest `7f3da0239e3da9fd9c26fdcacb22150045ab8325b4799778d9b43b3ac72254d8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CoverProductMain --out "$out/CoverProductMain" --require CoverProduct.minimum_product --require CoverProduct.attain_minimum --require CoverProduct.bounds --require CoverProduct.interior_exact --require CoverProduct.Bad.critical --require CoverProduct.Blocks.nine --require CoverProduct.Bad.eleven --require CoverProduct.attain_divisible --require CoverProduct.Design.attain --require CoverProduct.attain_special --require CoverProduct.listed --require CoverProduct.attain_maximum --require CoverProduct.maximum_product --require CoverProduct.forbidden_iff --require CoverProduct.extremal_test --require CoverProduct.covering_product --require CoverProduct.examples
```

## RohrbachBrackets

**[Rohrbach’s two-stamp problem (Erdős 791)](../../results/rohrbach-finite-bases/) · Complete** · [Theorem](../../lean/Conjectures/RohrbachMain.lean) · [Brackets](../../lean/Conjectures/RohrbachBrackets.lean) · [Record #1625](https://github.com/1337isnot1337/solved-conjectures/issues/1625)

Lean proves both limits, the maximum over probability measures, the bound above 0.40316 and the contradiction to the proposed value π/8. It also proves the finite brackets and the rounding error for every positive denominator.

The [basis size](../../lean/Conjectures/RohrbachBasis.lean) counts zero. Its square divided by the target has limit `2/β`. The [inverse relation](../../lean/Conjectures/RohrbachInverse.lean) gives the limit `β/2` for the range divided by the square of the size. The [optimization](../../lean/Conjectures/RohrbachMeasure.lean) allows atoms. A [weak limit of counting measures](../../lean/Conjectures/RohrbachMeasureAttain.lean) attains the bound. For the converse, [smooth the bin weights](../../lean/Conjectures/RohrbachMeasureBand.lean) and give every occupied mark [enough copies](../../lean/Conjectures/RohrbachCounts.lean) to pay for discarding diagonal pairs. This reduces the covering step to the [fixed-order construction](../../lean/Conjectures/PostageLifting.lean).

[The table](../../lean/Conjectures/RohrbachTable.lean) contains the 648 integer heights. The [digit estimate](../../lean/Conjectures/RohrbachDigits.lean) bounds the coefficient read from the square of a single integer because the total mass squared is smaller than the base. Checking [both ends of each affine piece](../../lean/Conjectures/RohrbachCertify.lean) yields a range ratio of at least `35999939169432/89293673918089`. [The comparison](../../lean/Conjectures/RohrbachNumeric.lean) with π/8 uses Mathlib’s upper bound on π.

Checked 177 project modules with source digest `5304ac8c3c16e4841346b7e09fe69249ba42ab78fa7d46c3f7ad7457a9b1fd2e`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RohrbachBrackets --out "$out/RohrbachBrackets" --require Rohrbach.zero_counted --require Rohrbach.inverse --require Rohrbach.Limit.counted --require Rohrbach.Limit.range_limit --require Rohrbach.Weights.enough --require Rohrbach.Limit.recovery --require Rohrbach.Recovery.upper --require Rohrbach.Limit.attain --require Rohrbach.Majorizes.bands --require Rohrbach.Bands.bound --require Rohrbach.Limit.greatest --require Rohrbach.Witness.all_cells --require Rohrbach.Witness.digit_lower --require Rohrbach.Witness.certified --require Rohrbach.numeric --require Rohrbach.rohrbach --require Rohrbach.ford --require Rohrbach.peak_max --require Rohrbach.discrete_max --require Rohrbach.probability_vectors --require Rohrbach.brackets
```

## SumCurveMain

**[Erdős–Freud sumsets and quasi-Sidon sets](../../results/erdos-819-quasi-sidon/) · Complete** · [Theorems](../../lean/Conjectures/SumCurveMain.lean) · [Record #1366](https://github.com/1337isnot1337/solved-conjectures/issues/1366)

Lean verifies the leading coefficient in Erdős 819, the sharp quasi-Sidon coefficient in 840 and the entire sumset curve in Pikhurko’s Problem 11. The numerical value of the autoconvolution constant is open.

[The proof of 819](#erdos819final) counts only sums up to N. The other two questions count all distinct sums of two elements, including doubles.

For 840 the [quasi-Sidon condition](../../lean/Conjectures/SumCurveSequence.lean) requires the set size to grow and the number of distinct sums divided by the square of that size to tend to one half. Lean proves the upper bound for every such family and constructs one attaining the bound as N runs through all positive integers. The [constant](../../lean/Conjectures/SumCurveMeasureConstant.lean) is the infimum of the essential suprema of the convolution squares of probability densities supported on the unit interval.

For Problem 11 the [maximum](../../lean/Conjectures/SumCurveMaximum.lean) uses exactly k elements of the integer interval from 1 to N. The limit holds whenever k divided by √N tends to any positive c. The [formula](../../lean/Conjectures/SumCurveMeasureIntegral.lean) takes the supremum of integrals after scaling the convolution square by c²/2 and capping it at one.

The lower bound uses a [finite construction](../../lean/Conjectures/SumCurveRealize.lean) and [refinement](../../lean/Conjectures/SumCurveImprove.lean). The [measure argument](../../lean/Conjectures/SumCurveMeasureCurve.lean) identifies the discrete optimum with the supremum over densities. The [convolution identity](../../lean/Conjectures/SumCurveMeasureConvolution.lean) connects the two formulations.

Checked 210 project modules with source digest `0e402ab7921686cb6bf11d7ace91c095a059cc0639863580cfaf1dec9d23c484`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SumCurveMain --out "$out/SumCurveMain" --require SumCurve.Profile.construction --require SumCurve.Profile.score_fine --require SumCurve.Density.without_slack --require SumCurve.Inside.score --require SumCurve.pikhurko_discrete --require SumCurve.saturation --require SumCurve.construct --require SumCurve.QuasiSidon.upper --require SumCurve.sharp_discrete --require SumCurve.ContinuousLaw.height_le --require SumCurve.Law.bound --require SumCurve.Portion.le_curve --require SumCurve.curve_measures --require SumCurve.PDF.convolution --require SumCurve.best_eq --require SumCurve.PDF.value_finite --require SumCurve.integral_formula --require SumCurve.continuity --require SumCurve.erdos840 --require SumCurve.pikhurko
```

## Erdos819Final

**[Erdős–Freud sumsets and quasi-Sidon sets](../../results/erdos-819-quasi-sidon/) · Erdős 819** · [Source](../../lean/Conjectures/Erdos819Final.lean) · [Record #1366](https://github.com/1337isnot1337/solved-conjectures/issues/1366)

The maximal number of sums up to N divided by N tends to one half for exactly floor(√N) positive summands in the set, with repetition allowed in each pair. [SumCurveMain](#sumcurvemain) covers the other two questions.

[Discovery Lab with Codex](https://github.com/yukari-C-byte/erdos-problem-819/tree/df4fa1527bdb4d3989f414476bf090aad1dd6de7), including [GPT Astra’s earlier restricted-basis library](https://github.com/yukari-C-byte/restricted-additive-2-bases/tree/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca). The later proof uses a different argument. See [Davis’s earlier solution](https://github.com/1337isnot1337/solved-conjectures/issues/1366#issuecomment-7639013117) and the [source history](https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/CREDITS.md).

Checked 43 project modules with source digest `312f36f1f7b1a236e679acc90a6ebacce5570fb790a90dac2eb58718c10f40c4`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos819Final --out "$out/Erdos819Final" --require E819.limit_f
```

## LogBasisOneSided

**[Erdős’s logarithmic representation problem](../../results/erdos-66-logarithmic-bases/) · Complete** · [Source](../../lean/Conjectures/LogBasisOneSided.lean) · [Record #1382](https://github.com/1337isnot1337/solved-conjectures/issues/1382)

For every prescribed positive constant, a single positive-integer set realizes that logarithmic limit along all integers, with the ordered and unordered conventions checked. The ordered ratio can approach from either prescribed side, using a separate infinite set for each direction.

[Chengyi Fang’s MathLab proof](https://github.com/F1Justin/MathLab/tree/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean) uses the same Lean and Mathlib pins. All 198 source digests match the [reproduction archive](https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/SHA256SUMS) before import-path and attribution edits. See the [chronology and alternative statements](prior-art-audit-20261214/lean-credit.md). The additional proof uses [finite probability comparisons](../../lean/Conjectures/LogBasisMass.lean) to [choose nested samples](../../lean/Conjectures/LogBasisChain.lean) at constants approaching the target from one side. A common [finite experiment](../../lean/Conjectures/LogBasisFinite.lean), [ultrafilter](../../lean/Conjectures/LogBasisNested.lean) and [diagonal cutoff](../../lean/Conjectures/LogBasisDiagonal.lean) give the two tail inequalities.

Checked 204 project modules with source digest `5b4c83d71d18a522cca4ad100c0c427d6334230c388c2c5620b3e2c3b490a380`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.LogBasisOneSided --out "$out/LogBasisOneSided" --require Erdos66.prescribed_ordered --require Erdos66.prescribed_ncard --require Erdos66.prescribed_unordered --require Erdos66.prescribed_strict --require Erdos66.erdos_66_positive --require Erdos66.erdos_66_expanded --require LogBasis.nested --require LogBasis.one_sided
```

## Erdos611AllCliques

**[Bollobás–Erdős–Tuza conjecture (Erdős 611)](../../results/erdos-611-clique-transversals/) · Complete** · [Source](../../lean/Conjectures/Erdos611AllCliques.lean) · [Record #830](https://github.com/1337isnot1337/solved-conjectures/issues/830)

For every fixed c strictly between zero and one some graphs require a linear number of vertices to meet their maximal cliques even when each such clique has size at least c times the graph order. The construction works for every sufficiently large order. The threshold has linear order, with its leading constant open. The earlier bounds for special graph classes remain separate.

Port of [dumbjack’s proof](https://github.com/dumbjack/erdos-611-lean/tree/353c9246c6dadfcf88c4e6b4f741c89c5c19cef6) of the [two published questions](../../results/erdos-611-clique-transversals/LINEAR-REVIEW.md). The [targets](../../lean/Conjectures/Erdos611Targets.lean) use the [Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/ErdosProblems/611.lean). The port includes the original supporting code from [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). See [Apache-2.0](../../lean/LICENSE-erdos-611) and the upstream credits to Davis, 21ybv and Fischer et al.

Checked 36 project modules with source digest `9e8924a4fa13424942346e0763b3a6aa439dd75d180b425b0443ae4a2d9bea52`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos611AllCliques --out "$out/Erdos611AllCliques" --require JSP496.R01_strong --require JSP496.R01_neg --require JSP496.R02_theta --require JSP496.erdos_611_all_targets --require JSP496.O04_linear_all_c --require JSP496.linear_transversals --require JSP496.all_threshold_order
```

## Erdos917Critical

**[Erdős’s nine-color critical graph conjecture](../../results/erdos-917-critical-graphs/) · Complete** · [Source](../../lean/Conjectures/Erdos917Critical.lean) · [Record #1372](https://github.com/1337isnot1337/solved-conjectures/issues/1372)

For every k at least seven, all sufficiently large orders admit edge-critical graphs with the stated quadratic lower coefficient and an explicit error of order three halves. At nine colors this gives 2/5 and disproves the predicted limit 1/3. A separate sequence realizes the coefficient with every proper subgraph colorable in fewer colors. The optimum and the six-color problem remain open.

The [written proof](../../results/erdos-917-critical-graphs/PROOF.md) uses odd cycles. The [formal construction](../../lean/Conjectures/Erdos917Grids.lean) uses two paths with incompatible endpoint colors, so either parity works. Every cross edge survives [critical extraction](../../lean/Conjectures/Erdos917Edges.lean). For grid count t equal to the number of colors minus four, the [explicit error constant](../../lean/Conjectures/Erdos917Bounds.lean) is 10t + 5.

Checked 6 project modules with source digest `f8d04a8dff6cc18c5a18e3f8c8ffea80d4175dc076cb4cf7aa3ce8e43f986644`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos917Critical --out "$out/Erdos917Critical" --require Erdos917.exists_dense --require Erdos917.lower_bound --require Erdos917.nine_colors --require Erdos917.nine_disproof --require Erdos917.critical_sequence
```

## Liang03123

**[Liang’s 0.3123 slice problem](../../results/liang-03123-slice/) · Complete** · [Source](../../lean/Conjectures/Liang03123.lean) · [Record #941](https://github.com/1337isnot1337/solved-conjectures/issues/941)

For 0.3123 the reduction modulo seven gives an exact outcome table and the bulk rule for [1, 2, x, y] from smaller heap 13. It also rules out a residues-only rule with a large-gap cutoff.

The finite normalization adapts the method in [Jaaaayden’s implementation for a different game](../../lean/Conjectures/LiangSlicePeriod.lean). See also [@ichxorya’s normalization](https://prove2.me/submissions/68e5edea-ac9f-4c37-ba5d-75d8177539cf) and [@mrfancypants’s bulk rule](https://prove2.me/submissions/947109e4-4940-45a5-afdf-277cb2253f7b).

Checked 1 project module with source digest `ba67af74e7a3be9076167cef595279659188c7b2ef823e8ac9607c07fa06f46a`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Liang03123 --out "$out/Liang03123" --require Prove2MeLiang03123.exact_normalization --require Prove2MeLiang03123.bulk_outcome --require Prove2MeLiang03123.no_cutoff
```

## TengelyUlasZygadlo

**[Tengely–Ulas–Zygadło’s fixed-term multiplicity conjecture](../../results/tengely-ulas-zygadlo/) · Complete** · [Source](../../lean/Conjectures/TengelyUlasZygadlo.lean) · [Record #1124](https://github.com/1337isnot1337/solved-conjectures/issues/1124)

For every prescribed residue class modulo a positive integer, arbitrarily large parameters admit arbitrarily many distinct solutions. This proves Conjecture 3.3. Quantitative refinements are separate.

Checked 1 project module with source digest `b5acdbc306b5903b9e7d2ff7e4129028241620c27e693a1d4e7e1daacb9193e4`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.TengelyUlasZygadlo --out "$out/TengelyUlasZygadlo" --require TengelyUlasZygadlo.progression --require TengelyUlasZygadlo.conjecture_3_3
```

## NHLocalPlanar

**[Larsson–Saha–Yokoo’s periodicity and Gurvich–Vyalyi’s semilinearity conjectures](../../results/planar-subtraction-games/) · Complete** · [Source](../../lean/Conjectures/NHLocalPlanar.lean) · [Record #997](https://github.com/1337isnot1337/solved-conjectures/issues/997)

All 15 moves are distinct and valid. The ray has the exact power-of-two pattern, has no eventual period, and neither outcome class is semilinear.

Lean 4.35 port of [NHLOCAL’s Lean 4.19 contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602), developed with OpenAI ChatGPT (GPT-6.2).

Checked 1 project module with source digest `04e96f1d21d29e5c5aa4c26567d88df5459db8773cbe82cdddefb2991081761c`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.NHLocalPlanar --out "$out/NHLocalPlanar" --require NHLocal.CompactGame.moves_count --require NHLocal.CompactGame.moves_ok --require NHLocal.CompactGame.ray_power --require NHLocal.CompactGame.no_horizontal_period --require NHLocal.CompactGame.nonperiodic_ray --require NHLocal.CompactGame.nonsemilinear
```

## NHLocalStamps

**[van Doorn–Monticone–Nathanson’s signed three-stamp problem](../../results/signed-three-stamp-exceptional-class/) · Complete** · [Source](../../lean/Conjectures/NHLocalStamps.lean) · [Record #997](https://github.com/1337isnot1337/solved-conjectures/issues/997)

At every positive k the optimum range for h = 60k − 1 and all extremal signed three-element sets are verified. Other classes of h remain outside this theorem.

Lean 4.35 port of [NHLOCAL’s Lean 4.19 contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602), developed with OpenAI ChatGPT (GPT-6.2).

Checked 1 project module with source digest `b03339c4ad3c25455b0e11a763f5bb4bb5af799e52fbdb50688270d0ce39cec7`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.NHLocalStamps --out "$out/NHLocalStamps" --require NHLocal.Stamp.exceptional_exact_finset --require NHLocal.Stamp.exceptional_extremal_sets
```

## NHLocalSteiner511

**[Buratti–Galici–Montinaro–Nakić–Wassermann’s cyclic additive (511, 7, 1)-design question](../../results/cyclic-additive-steiner-511/) · Complete** · [Source](../../lean/Conjectures/NHLocalSteiner511.lean) · [Record #997](https://github.com/1337isnot1337/solved-conjectures/issues/997)

The cyclic design on 511 points has blocks of size seven, unique pair coverage, translation symmetry and a bijective nonzero binary labeling with zero sum in every block.

Lean 4.35 port of [NHLOCAL’s Lean 4.19 contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602), developed with OpenAI ChatGPT (GPT-6.2).

Checked 1 project module with source digest `5e1615119c6d080acaf4a7635829bbd7ef1688645c97b3f5e21bb5b8bea39bfb`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.NHLocalSteiner511 --out "$out/NHLocalSteiner511" --require NHLocal.Steiner511.exists_cyclic_additive_Steiner_511
```

## NHLocalIMark

**[Friman–Nivasch’s Grundy-value-three gap question for i-Mark](../../results/imark-grundy-three-gap/) · Complete** · [Source](../../lean/Conjectures/NHLocalIMark.lean) · [Record #997](https://github.com/1337isnot1337/solved-conjectures/issues/997)

The recurrence defines the Grundy values of the stated game. Every interval of 240 subsequent integers contains a value three, and no smaller uniform bound works.

Lean 4.35 port of [NHLOCAL’s Lean 4.19 contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602), developed with OpenAI ChatGPT (GPT-6.2).

Checked 18 project modules with source digest `72490f369154db7e50e46c790bbe080802baac2c357caed34aefeed577036846`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.NHLocalIMark --out "$out/NHLocalIMark" --require NHLocal.IMark.grundy_spec --require NHLocal.IMark.upper_240 --require NHLocal.IMark.sharp_gap
```

## CardinalBipartization

**[Erdős’s arbitrary-cardinal bipartization conjecture](../../results/erdos-arbitrary-cardinal-bipartization/) · Complete** · [Source](../../lean/Conjectures/CardinalBipartization.lean) · [Record #1015](https://github.com/1337isnot1337/solved-conjectures/issues/1015)

The finite bipartization bound holds for the stated arbitrary infinite cardinal and every positive tolerance. The additional question about exact size ℵ₁ is separate. Sharpness for a fixed shift order is also outside this check.

Port of [@Louis’s Lean proof](https://prove2.me/submissions/a0a11583-d923-4c5f-ae13-92ac24602fd8).

Checked 1 project module with source digest `aa6f6313dc70c58558f8405fb356f3ee7778ff420c2e2acf905197e5f30ae021`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CardinalBipartization --out "$out/CardinalBipartization" --require Prove2MeCardinalBipartization.small_finite_bipartization
```

## TypeBInterlacing

**[Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture](../../results/ferroni-pagaria-vecchi-type-b/) · Complete** · [Source](../../lean/Conjectures/TypeBInterlacing.lean) · [Record #776](https://github.com/1337isnot1337/solved-conjectures/issues/776)

At every positive rank the type B polynomials have the prescribed number of simple negative roots, with strict interlacing between consecutive ranks.

Port of [@Louis’s Lean proof](https://prove2.me/submissions/625ebfdd-3f41-4b87-89da-3a813a6ff723).

Checked 1 project module with source digest `483c4b51d1eca008d1810a07a649ff92a06c7085fcbd2cc84cd214d2576305e0`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.TypeBInterlacing --out "$out/TypeBInterlacing" --require Prove2MeTypeB.negative_simple_roots
```

## TwoKTwoPathPerfect

**[Cameron–Clow’s 2K₂-free path-perfect conjecture](../../results/cameron-clow-twok2-free-path-perfect/) · Complete** · [Source](../../lean/Conjectures/TwoKTwoPathPerfect.lean) · [Record #1007](https://github.com/1337isnot1337/solved-conjectures/issues/1007)

Arbitrarily large vertex-critical graphs free of induced 2K₂ and P₅ have chromatic number one above their path span. This refutes both path-perfectness claims. The separate fixed-chromatic-number construction is outside this check.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/aab0b1ce-c8e3-4b01-9635-66bc4c7040d7). The additional deletion colorings cover both cliques and every transversal.

Checked 1 project module with source digest `66776e8a5a82db82ac1eeac151d8cabee7a4aebea4d26aa84d02f1b9dec207f7`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.TwoKTwoPathPerfect --out "$out/TwoKTwoPathPerfect" --require Prove2MeTwoKTwoPathPerfect.counterfamily --require TKTSol.vertex_critical
```

## RainbowBlocks

**[Blázsik–Lemons one-intersection conjecture](../../results/blazsik-lemons-one-intersection/) · Partial** · [Source](../../lean/Conjectures/RainbowBlocks.lean) · [Record #842](https://github.com/1337isnot1337/solved-conjectures/issues/842)

The single-type rainbow-block theorem covers every common block size at least two. The other sufficient conditions for multiple types remain written.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/e59e273b-7429-4929-ae9c-756a37f61699).

Checked 1 project module with source digest `362f5a52be189f07cbe7084fe4c9d400d347c9ea05665b381af69533f09e4747`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RainbowBlocks --out "$out/RainbowBlocks" --require Prove2MeBlazsikLemonsRainbowBlocks.rainbow_blocks
```

## SpreadPlane

**[Erdős’s bounded blocking-set problem](../../results/erdos-bounded-blocking-set/) · Complete** · [Source](../../lean/Conjectures/SpreadPlane.lean) · [Record #803](https://github.com/1337isnot1337/solved-conjectures/issues/803)

For the spread model over a finite field, the blocking set meets every line including the line at infinity within the stated bound. This covers the translation-plane result only.

Port of [Jaaaayden’s Lean development with Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeErdosBlockingTranslationPlanes/spread_plane_bound.lean).

Checked 1 project module with source digest `5f4d74a3f6c8cf8cdb54b2b8d4d99925b91e72b5367f19a4f36e5f8262d4e1e2`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SpreadPlane --out "$out/SpreadPlane" --require Prove2MeErdosBlockingTranslationPlanes.spread_plane_bound
```

## NormalGraphCoverOrder

**[Gajser–Mohar’s polynomial normal-cover conjecture](../../results/gajser-mohar-polynomial-normal-cover/) · Complete** · [Source](../../lean/Conjectures/NormalGraphCoverOrder.lean) · [Record #989](https://github.com/1337isnot1337/solved-conjectures/issues/989)

The finite upper and matching lower growth bounds give the sharp polynomial degree for normal graph covers with fixed clique bound.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/5fd56c2f-8ba4-4d86-a19a-d40e33ba8450).

Checked 1 project module with source digest `2f5784fd15055ec05547edf36025fd01a127c35271657ed3aaefea9c8049a9a1`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.NormalGraphCoverOrder --out "$out/NormalGraphCoverOrder" --require Prove2MeNormalGraphCoverOrder.sharp_polynomial_degree
```

## OrientedGPSpectrum

**[Oriented general position spectrum nonconstancy conjecture](../../results/oriented-general-position-spectrum-nonconstancy/) · Complete** · [Source](../../lean/Conjectures/OrientedGPSpectrum.lean) · [Record #903](https://github.com/1337isnot1337/solved-conjectures/issues/903)

All orientations of a finite simple graph have the same general position number exactly when every vertex has at most one neighbor. This includes the connected case.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/69df0f32-a1c4-406d-b20a-377a2d2cca60).

Checked 1 project module with source digest `12cb427c4011ab4df1006c65cee19ffcbec444d2b2bc91ece6e6a723f359133c`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.OrientedGPSpectrum --out "$out/OrientedGPSpectrum" --require Prove2MeOrientedGPSpectrum.singleton_iff_max_degree_one
```

## KomjathObstruction

**[Komjáth’s property B problem](../../results/komjath-property-b/) · Complete** · [Source](../../lean/Conjectures/KomjathObstruction.lean) · [Record #846](https://github.com/1337isnot1337/solved-conjectures/issues/846)

Property B is equivalent to Property B of the surviving family at every ordinal stage. All discarded edges have pairwise disjoint cofinite tails. A separate closed example admits a proper coloring but forbids two occurrences of each color per edge. The minimal transversal supplement remains written.

Port of [@mrfancypants’s Lean proof](https://prove2.me/submissions/2a5f239e-1d71-4f91-8da3-e1ceed7d954e). The [stable-core proof](../../lean/Conjectures/KomjathPeelCore.lean) formalizes [Cinna Davis’s reduction](../../results/komjath-property-b/LOW-CODEGREE-PEELING.md). [Countable closures](../../lean/Conjectures/KomjathPeelClosure.lean) replace elementary submodels. [Ordering](../../lean/Conjectures/KomjathPeelOrder.lean) and [repair](../../lean/Conjectures/KomjathPeelRepair.lean) apply at arbitrary cardinality. The Prove2Me source is for the separate closed obstruction. The two catalogue results are covered here. The later external resolution of the ordinary question and the additional discussion of minimal transversals are outside this verification.

Checked 5 project modules with source digest `6b2b4990b930f01f18313e73cce0c1b8400eccdcaf634153a6935c707b8d911c`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.KomjathObstruction --out "$out/KomjathObstruction" --require Prove2MeKomjathTwoOccurrenceObstruction.closed_counterexample --require KomjathPeel.initial --require KomjathPeel.successor --require KomjathPeel.limit --require KomjathPeel.stabilizes --require KomjathPeel.discarded_essential --require KomjathPeel.propertyB_iff --require KomjathPeel.ordered --require KomjathPeel.repair
```

## PurdyAbelian

**[Erdős–Purdy block-size multiplicity](../../results/erdos-block-size-multiplicity/) · Partial** · [Source](../../lean/Conjectures/PurdyAbelian.lean) · [Record #780](https://github.com/1337isnot1337/solved-conjectures/issues/780)

A point-transitive abelian action gives a block size of multiplicity at least the number of points. The projective-plane and other design estimates remain written.

Port of [@kaiyue’s Lean proof](https://prove2.me/submissions/9afefaa8-54c5-4913-a3ba-7487328c4911).

Checked 1 project module with source digest `fa003a863d56bdf993543e26d14ba06538dfda24c143e1285538bd786b871228`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PurdyAbelian --out "$out/PurdyAbelian" --require Prove2MeErdosPurdyAbelianDesign.abelian_multiplicity
```

## SoukupMatching

**[Soukup’s complementary graph product problem](../../results/soukup-complementary-graph-product/) · Partial** · [Source](../../lean/Conjectures/SoukupMatching.lean) · [Record #1067](https://github.com/1337isnot1337/solved-conjectures/issues/1067)

The matching-component equivalence and leaf obstruction are formalized. The set-theoretic construction and consistency results remain written.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/583184db-cf30-479d-8686-7894fac8fa52) and [@ichxorya’s Lean proof](https://prove2.me/submissions/e8f956d8-ef96-47ee-af69-390ebe4fafba).

Checked 1 project module with source digest `d320bfc0ca61389dbaef81abfbd13429ac002d10a93b79b54909cf30d6620f48`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SoukupMatching --out "$out/SoukupMatching" --require Prove2MeSoukupMatchingComponents.matching_components --require Prove2MeSoukupMatchingComponents.leaf_obstruction
```

## PermutationDigraphGP

**[Permutation digraph general position conjecture](../../results/permutation-digraph-general-position/) · Complete** · [Source](../../lean/Conjectures/PermutationDigraphGP.lean) · [Record #920](https://github.com/1337isnot1337/solved-conjectures/issues/920)

The three-marker bound strictly improves the proposed value for every k ≥ 3 and d ≥ 2k. The uniform upper and lower density bounds are also verified.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/21807974-a0c0-4a69-9319-4e0d149bf069) and [@ichxorya’s Lean proof](https://prove2.me/submissions/a41c4acf-ef8d-48c4-a7eb-d7749dfc6e4d).

Checked 1 project module with source digest `df069d12cf403472cfc1760acb992cd910cc1babddaccb149d7a9ea5e29d70e1`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PermutationDigraphGP --out "$out/PermutationDigraphGP" --require Prove2MePermutationDigraphGP.strict_improvement --require Prove2MePermutationDigraphGP.density_bounds
```

## PlambeckSiegel03312

**[Plambeck–Siegel infinite quotient conjecture for 0.3312](../../results/plambeck-siegel-03312/) · Complete** · [Source](../../lean/Conjectures/PlambeckSiegel03312.lean) · [Record #937](https://github.com/1337isnot1337/solved-conjectures/issues/937)

In 0.3312 the heaps of sizes 22 + 6i are pairwise inequivalent. Explicit two-heap contexts distinguish each pair, giving an infinite misère quotient. The four-heap supplement remains written.

Port of [@mrfancypants’s Lean proof](https://prove2.me/submissions/1552ede1-6110-430c-94e7-3f9c40e04b8d).

Checked 1 project module with source digest `da852576b9ab9304be82197ba42245cc50fea60585e0049b3cd2fb41bcdf80c5`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PlambeckSiegel03312 --out "$out/PlambeckSiegel03312" --require Prove2MePlambeckSiegel03312.infinite_quotient
```

## RainbowStarGirth

**[Erdős–Galvin–Hajnal’s rainbow-star girth problem](../../results/erdos-galvin-hajnal-rainbow-star-girth/) · Complete** · [Source](../../lean/Conjectures/RainbowStarGirth.lean) · [Record #1020](https://github.com/1337isnot1337/solved-conjectures/issues/1020)

A countable witness must contain a four-cycle. A triangle-free witness exists even when infinite bicliques are forbidden.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/110cf003-22d8-4a11-9275-f2e7a7b4a9c7) and [@ichxorya’s Lean proof](https://prove2.me/submissions/68d46f55-14c9-440a-a234-91ae317daeac).

Checked 1 project module with source digest `a35940313b94ec20aef7c2c814ed717092cec5ae32f19d613dbabf1cd6ecc65f`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RainbowStarGirth --out "$out/RainbowStarGirth" --require Prove2MeRainbowStarGirth.four_cycle_required --require Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique
```

## StableDominationThreshold

**[de Berg–Sadhukhan–Spieksma’s stable domination threshold](../../results/de-berg-sadhukhan-spieksma-stable-domination-threshold/) · Partial** · [Source](../../lean/Conjectures/StableDominationThreshold.lean) · [Record #996](https://github.com/1337isnot1337/solved-conjectures/issues/996)

Every positive tolerance admits a bounded-recourse approximation scheme at maximum degree two. The degree-three obstruction remains written.

Port of [Jaaaayden’s Lean development with Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeStableDominationThreshold/degree_two_scheme.lean).

Checked 1 project module with source digest `e0cd79cc44c21bfad224b83c3006932da9c6c9b8de7f4e4fc5c83b70707764dd`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.StableDominationThreshold --out "$out/StableDominationThreshold" --require Prove2MeStableDominationThreshold.degree_two_scheme
```

## MulticolorSteinerSails

**[Multicolor Steiner triple system sail problem](../../results/multicolor-steiner-sail/) · Partial** · [Source](../../lean/Conjectures/MulticolorSteinerSails.lean) · [Record #852](https://github.com/1337isnot1337/solved-conjectures/issues/852)

The deterministic independence-number bound for a sail-free coloring of a linear triple system holds for each positive number of colors. The random-system density theorem and packing results remain written.

Port of [Jaaaayden’s Lean development with Claude Opus 5.5](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeMulticolorSteinerSails/linear_threshold.lean).

Checked 1 project module with source digest `e1d8eb13a08509e87b23e32a633eeedbc9e1fdacfc52b39b4e4e96b10756def8`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.MulticolorSteinerSails --out "$out/MulticolorSteinerSails" --require Prove2MeMulticolorSteinerSails.linear_threshold
```

## OrientedTreeChains

**[General position number of oriented trees](../../results/general-position-oriented-trees/) · Complete** · [Source](../../lean/Conjectures/OrientedTreeChains.lean) · [Record #918](https://github.com/1337isnot1337/solved-conjectures/issues/918)

For every orientation of a finite tree, the general position number equals the least sum of chain sizes truncated at two. The weighted edge-label identity is also verified. The runtime and reconstruction claims for the separate recurrence remain written.

Port of [@ichxorya’s Lean proof](https://prove2.me/submissions/b38c11b8-cc08-4879-8459-1daad1227170). The chain formula follows from an integral assignment argument using finite Hall. A permutation splits at non-ascending steps, and tight diagonal entries give a general position set of matching size.

Checked 2 project modules with source digest `eba1799183835fd0858588c4a55e5be9284400582cb1802d267df9c52d62360c`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.OrientedTreeChains --out "$out/OrientedTreeChains" --require Prove2MeOrientedTreeGP.weighted_edge_labels --require Prove2MeOrientedTreeGP.minimum_chain_partition
```

## CoDiamondPathPerfect

**[Cameron–Clow’s co-diamond path-perfect conjecture](../../results/cameron-clow-co-diamond-path-perfect/) · Complete** · [Source](../../lean/Conjectures/CoDiamondPathPerfect.lean) · [Record #1002](https://github.com/1337isnot1337/solved-conjectures/issues/1002)

Every induced subgraph of a finite co-diamond-free graph has path span equal to its chromatic number. The Hamiltonian strengthening remains written.

Checked 1 project module with source digest `86da8246ad3f040d6246fe98d92f7ccb155c7d11ecb6730f866f439ce487edb1`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.CoDiamondPathPerfect --out "$out/CoDiamondPathPerfect" --require Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect
```

## RamseyGapFour

**[Erdős–Sós on gaps between triangle Ramsey numbers](../../results/erdos-544-ramsey-gaps/) · Complete** · [Source](../../lean/Conjectures/RamseyGapFour.lean) · [Record #1486](https://github.com/1337isnot1337/solved-conjectures/issues/1486)

The four-vertex construction proves R(3, k + 1) − R(3, k) ≥ 4 for every k ≥ 4. This is the published lower bound. Unbounded gaps remain open here.

The two cases use the four-cycle replacement from the written proof and a separated-neighborhood construction. See also the [related Open Math Agents proof](https://github.com/lefttosolve2/open-math-agents/blob/62d8b7544649e3f637e1d869b1c4a46bed2f9795/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean).

Checked 1 project module with source digest `f41861db5de9e1f4ba3909f848899683edb77ab8049518b4d51311b03ddca1ac`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RamseyGapFour --out "$out/RamseyGapFour" --require RamseyGapFour.four_more --require RamseyGapFour.ramsey_iff --require RamseyGapFour.gap_four
```

## GyarfasRamsey

**[Gyárfás–Riasanovsky–Sherman-Bennett’s one-intersection question](../../results/gyarfas-one-intersection/) · Complete** · [Source](../../lean/Conjectures/GyarfasRamsey.lean) · [Record #1720](https://github.com/1337isnot1337/solved-conjectures/issues/1720)

For every odd k ≥ 3 and s ≥ 2 the constructed 2s-uniform hypergraph has weak chromatic number k + 1 and one-intersection chromatic number k. The chromatic Ramsey number for a two-edge star is exactly k + 2. The wider star classification remains written.

The proof treats all odd values of k and proves both lower and upper bounds for each coloring parameter. The [greedy upper bound and vertex deletion argument](../../results/gyarfas-one-intersection/PROOF.md#chromatic-ramsey-consequence) include a construction of hosts at each required chromatic number.

Checked 2 project modules with source digest `b7d2c3470bc6f5570c2eec5de27d25406d69f651abd9c9b710f48c078bab77ad`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.GyarfasRamsey --out "$out/GyarfasRamsey" --require GyarfasOneIntersection.sharp_gap --require GyarfasOneIntersection.greedy --require GyarfasOneIntersection.chromatic_ramsey
```

## OneStableDomination

**[de Berg–Sadhukhan–Spieksma’s one-stable domination conjecture](../../results/de-berg-sadhukhan-spieksma-one-stable-domination/) · Complete** · [Source](../../lean/Conjectures/OneStableDomination.lean) · [Record #995](https://github.com/1337isnot1337/solved-conjectures/issues/995)

One strategy for every finite vertex-arrival sequence dominates at each step, adds at most one vertex without removing any, and satisfies the stated approximation ratio in terms of arrival degree. The outlier and model extensions remain written.

Checked 1 project module with source digest `95fdaa765eaec124791a3c32b7494ecd6cee9897fa77ef797e3d22a8af4a62f0`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.OneStableDomination --out "$out/OneStableDomination" --require Prove2MeOneStableDomination.one_stable_approximation
```

## ClawPathPerfect

**[Cameron–Clow’s claw-free path-perfect conjecture](../../results/cameron-clow-claw-free-path-perfect/) · Complete** · [Source](../../lean/Conjectures/ClawPathPerfect.lean) · [Record #1005](https://github.com/1337isnot1337/solved-conjectures/issues/1005)

A finite claw-free graph has chromatic number four and path span three, disproving the conjecture.

Checked 1 project module with source digest `4e4f2adf98b3f7e983ebeaaab015ee068f61425f12bfe47fefa0abf2fe30984c`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ClawPathPerfect --out "$out/ClawPathPerfect" --require Prove2MeClawPathPerfect.claw_counterexample
```

## LassalleComplete

**[Defant–Engen–Miller’s Lassalle refinement conjecture](../../results/defant-engen-miller-lassalle/) · Complete** · [Source](../../lean/Conjectures/LassalleComplete.lean) · [Record #466](https://github.com/1337isnot1337/solved-conjectures/issues/466)

The stack-sorting counts agree with the coefficient recurrence. The uniform estimate and the checked finite ranges prove the original log-concavity conjecture and strict inequality at every interior index.

Adapted from [pmaster’s proof](https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean), using Davis’s original bounds, 53 base rows and 205 interval boxes. The [word comparison](../../lean/Conjectures/LassalleWordBridge.lean) identifies the two stack-sorting definitions. The inverse-series estimate avoids a Bessel product assumption. See the [detailed argument](../../results/defant-engen-miller-lassalle/FORMALIZATION.md).

Checked 72 project modules with source digest `e0392f4b2fdb2261024f2ce8ecaca347f9178189d4bdbbf00c86d01519717ad2`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.LassalleComplete --out "$out/LassalleComplete" --require LassalleRefinement.refinement_eq_combA --require LassalleRefinement.refined_coefficient_bridge --require LassalleRefinement.uniform_estimate_unconditional --require LassalleRefinement.exact_lassalle --require LassalleRefinement.strict_refinement
```

## VincularPermutation

**[Babson–Steingrímsson’s higher-degree integrality question](../../results/babson-steingrimsson-integrality/) · Partial** · [Source](../../lean/Conjectures/VincularPermutation.lean) · [Record #1268](https://github.com/1337isnot1337/solved-conjectures/pull/1268)

Lean proves that an integer-valued statistic bounded by 2(n + 1)⁴ has a nonnegative half-integral expression using length-26 vincular patterns. No expression with nonnegative integer coefficients and patterns of length at most 26 gives the same statistic. The exact mean and higher-degree family remain written.

Port of [NSXSHINOBI’s work with Codex](https://github.com/1337isnot1337/solved-conjectures/tree/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality). Six comparisons determine all four offsets. The twenty decreasing entries constrain the possible fillers without enumerating every sublist. The finite checks use kernel reduction.

Checked 9 project modules with source digest `af7682bb75a0b399b5ee24ddbe510c4035fdf104ad1b5b3f767fd8b69043611f`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.VincularPermutation --out "$out/VincularPermutation" --require VincularIntegrality.permutation_counterexample
```

## Erdos1095Ranges

**[Erdős–Selfridge least-common-multiple exceptions](../../results/erdos-1095-uniform-lcm/) · Partial** · [Source](../../lean/Conjectures/Erdos1095Ranges.lean) · [Record #1254](https://github.com/1337isnot1337/solved-conjectures/issues/1254)

For 2 ≤ k ≤ 5566 the only exceptions are 2, 3 and 6. For k ≥ 104000000 the sieve proves existence assuming an explicit Chebyshev estimate. The intervening range and the estimate remain outside this shared Lean check.

Uses rows 1–160 of [the 448 witness certificates](https://github.com/1337isnot1337/solved-conjectures/tree/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm), [@bhiaibogf’s sieve](https://prove2.me/submissions/51518a5a-13fa-4eca-9351-ff99d532d57f) and [Ethan Yang’s construction](https://github.com/ethn-y/erdos-1095-lean). The required upper and lower analytic bounds were missing from the public export. The large-index theorem explicitly assumes the estimate for the Chebyshev function ψ.

Checked 17 project modules with source digest `3127644054a31a792452bdaad8ae8e83f344ce2c9fe8730c6a9915458b836fbb`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos1095Ranges --out "$out/Erdos1095Ranges" --require Prove2MeErdos1095.through_5566 --require Prove2MeErdos1095.large_of_psi_bound
```

## HartRowleyOdd

**[Hart–Rowley’s involution length profile conjectures](../../results/hart-rowley-involution-lengths/) · Partial** · [Source](../../lean/Conjectures/HartRowleyOdd.lean) · [Record #1683](https://github.com/1337isnot1337/solved-conjectures/issues/1683)

In the order-96 Coxeter system with one edge labeled six and three isolated vertices the first five odd counts are 5, 9, 8, 9, 1. This refutes Conjecture 6.2(ii). Part (i) and the classification remain written.

A finite action separates 96 normal forms for the Mathlib Coxeter presentation. The length bound for each generator and explicit words show these are shortest. The count is taken on elements squaring to the identity.

Checked 1 project module with source digest `a460dca2b33c33a5e9e2f1140634cff9b3a8faa622fac038ea7c56b4a4c87d40`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.HartRowleyOdd --out "$out/HartRowleyOdd" --require HartRowleyOdd.counterexample --require HartRowleyOdd.odd_counts
```

## SearlesCertificate

**[Searles’ Fibonacci conjecture](../../results/searles-counterexample/) · Complete** · [Source](../../lean/Conjectures/SearlesCertificate.lean) · [Record #1312](https://github.com/1337isnot1337/solved-conjectures/pull/1312)

The eight-atom certificate has 35 distinct flippable pairs, exceeding Fibonacci number 34. Each flip has a positive representation and a checked wall witness. The identification with simplex facets was later proved in [`SearlesFacets`](../../lean/Conjectures/SearlesFacets.lean); see the [scope](../../results/searles-counterexample/FORMALIZATION.md).

The [original Lean proof and certificate by @farilyaz](https://github.com/farilyaz/MathProofs/blob/61082fc8258430363ce9f41dd2bdd6e5c6b07da9/conjectures/searles-counterexample/SearlesCertificate.lean) use eight-bit subset masks. All 35 rows match the [published integers](../../results/searles-counterexample/witnesses.csv). The additional finite-set argument checks distinctness and the Fibonacci comparison.

Checked 1 project module with source digest `d8ee9e77599be389b2f7701173545f0b1ba7aa9e9c813adbcd5390be42338061`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.SearlesCertificate --out "$out/SearlesCertificate" --require Searles.exceeds_prediction --require Searles.distinct_flipped_orders --require Searles.no_boundary_pair
```

## Erdos1035Spanning

**[Erdős’s spanning hypercube problem](../../results/erdos-1035-spanning-hypercube/) · Complete** · [Source](../../lean/Conjectures/Erdos1035Spanning.lean) · [Record #1151](https://github.com/1337isnot1337/solved-conjectures/issues/1151)

The Hall criterion on unused vertices is equivalent to a spanning cube. A uniform bound in all large dimensions suffices for every dimension and finite vertex type. This module takes the large-dimension construction as a hypothesis. The later [SpanningCube modules](../../results/erdos-1035-spanning-hypercube/FORMALIZATION.md) prove it and complete the result.

The module works with an explicit bijection and a unique changed coordinate. The [external proof by Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-1035/tree/a02763479f438d594f013702d746c251490cf29b) is separate.

Checked 1 project module with source digest `bce72440ca8a96d96efa166643f250d386d05c87752f2d9d09c8ee902e3b9e7a`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos1035Spanning --out "$out/Erdos1035Spanning" --require Erdos1035Spanning.all_dimensions --require Erdos1035Spanning.hall_iff
```

### Separate check of the complete spanning theorem

I also checked the entire [Howe–Huffman–Kohlmeyer–Kruer proof](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Erdos1035.lean)
unchanged, together with a [conversion to arbitrary finite vertex types](https://github.com/1337isnot1337/solved-conjectures/blob/cfe75381db78361a599c9a55083de0d4b41ce8cc/research/erdos-1035-spanning-hypercube/ExternalSpanning.lean).
This includes their construction of a uniform positive constant and gives
an explicit bijection preserving all one-bit changes. The audit checked
all 781 declarations in the two modules, including 239 private ones.
This external proof is distributed separately under
the [authors’ terms](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/NOTICE.md).

To repeat the separate check, run this in a fresh checkout after the setup above.

```bash
(
  set -eu
  file=lean/Conjectures/ExternalErdos1035.lean
  bridge=lean/Conjectures/ExternalSpanning.lean
  test ! -e "$file"
  test ! -e "$bridge"
  trap 'rm -f "$file" "$bridge"' EXIT
  rev=a02763479f438d594f013702d746c251490cf29b
  curl -fsSL "https://raw.githubusercontent.com/Ghuffy1/erdos-1035/$rev/Erdos1035.lean" -o "$file"
  echo "f6ad222e757289283e6b9b9419c6ead271d644443ad5685f7e0fb4872e02cd85  $file" | sha256sum -c -
  curl -fsSL "https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/cfe75381db78361a599c9a55083de0d4b41ce8cc/research/erdos-1035-spanning-hypercube/ExternalSpanning.lean" -o "$bridge"
  echo "ed82c85ba44be59a51f180492b8f9abb57a65b0e1f806dce1ea57b9e67933ff5  $bridge" | sha256sum -c -
  python3 scripts/verify_lean_target.py --root Conjectures.ExternalSpanning \
    --out "$out/ExternalSpanning" --require Audit1035.spanning \
    --require Erdos1035.erdos_1035 --require Erdos1035.uniform_cube
)
```

## MalekSlice

**[Malek's conjecture](../../results/malek-subpermanent/) · Partial** · [Source](../../lean/Conjectures/MalekSlice.lean) · [Record #953](https://github.com/1337isnot1337/solved-conjectures/issues/953)

The scalar bounds in the slice argument and the strict comparison from the two estimates are checked. Their matrix hypotheses and the full equality classification remain written.

Port of the [research reduction](https://github.com/1337isnot1337/solved-conjectures/pull/593) for equations (13)–(18) and (23)–(24) in the [written proof](../../results/malek-subpermanent/proof.md).

Checked 1 project module with source digest `36a507915c89bce34c3f1673703ca9244104d0553779d73f3572ad2280f165e7`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.MalekSlice --out "$out/MalekSlice" --require MalekSubpermanent.normalized_slice_bound --require MalekSubpermanent.upper_gap --require MalekSubpermanent.initial_gaps --require MalekSubpermanent.transform_strict_of_estimates
```

## FerreiraSimonOrder

**[Ferreira–Simon's stochastic-order conjecture](../../results/ferreira-simon-stochastic/) · Complete** · [Source](../../lean/Conjectures/FerreiraSimonOrder.lean) · [Record #170](https://github.com/1337isnot1337/solved-conjectures/issues/170)

For arbitrary positive stable laws given by their Laplace transforms, all real tail probabilities of the normalized inverse variables are nonincreasing on the open unit interval. The stronger simultaneous coupling and endpoint limits remain written.

The [discrete approximation](../../lean/Conjectures/FerreiraSimonGrid.lean) counts truncated grid points against the exponential density. Each product below the comparison threshold contributes zero to a continuous ramp. The [finite comparison](../../lean/Conjectures/FerreiraSimonProducts.lean) passes to the given laws by [polynomial approximation](../../lean/Conjectures/FerreiraSimonTests.lean) and dominated convergence. This proves the [exact tail inequality in Remark 7(b)](https://arxiv.org/pdf/2512.04940v1#page=18) with no regularity assumption on the distributions. A [separate strict sequence comparison](../../lean/Conjectures/FerreiraSimonStochastic.lean) ports the [research proof](https://github.com/1337isnot1337/solved-conjectures/pull/582) for real powers.

Checked 5 project modules with source digest `0bc10dbf6782a8f91c60939ede4f87381b51c8639a2f15a870e7bb1fffe3af83`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.FerreiraSimonOrder --out "$out/FerreiraSimonOrder" --require Conjectures.FerreiraSimonStochastic.strict_parameter_order --require Conjectures.FerreiraSimonStochastic.grid_limit --require Conjectures.FerreiraSimonStochastic.compare_grid --require Conjectures.FerreiraSimonStochastic.test_comparison --require Conjectures.FerreiraSimonStochastic.stochastic_order --require Conjectures.FerreiraSimonStochastic.inverse_stable_antitone
```

## PomeranceSarkozyDensityOneSet

**[Pomerance–Sárközy’s fluctuation conjecture](../../results/pomerance-sarkozy-fluctuations/) · Complete** · [Source](../../lean/Conjectures/PomeranceSarkozyDensityOneSet.lean) · [Record #897](https://github.com/1337isnot1337/solved-conjectures/issues/897)

The actual count has square-root little-o error on one set of natural density one. This proves the named conjecture and complements the quarter-root Gaussian law. The separate second-moment asymptotic remains written. The process and rare-deviation supplements have partial Lean proofs.

This [research proof](https://github.com/1337isnot1337/solved-conjectures/commit/2a11191a2) uses the [published quarter-root limit](../../lean/Conjectures/PomeranceSarkozySourceFluctuations.lean). Tightness gives an explicit set cut out by the three-eighths power of the iterated logarithm.

Checked 101 project modules with source digest `6408436f9e407536df717c69cff2e10324bc3d7b042c565c2ea577659de8b9fd`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PomeranceSarkozyDensityOneSet --out "$out/PomeranceSarkozyDensityOneSet" --require PomeranceSarkozy.source_density_one_fluctuations --require PomeranceSarkozy.source_moving_cutoff_zero_density
```

## HegyvariFloorDoublingEquivalence

**[Hegyvári’s conjecture](../../results/hegyvari-floor-doubling/) · Partial** · [Source](../../lean/Conjectures/HegyvariFloorDoublingEquivalence.lean) · [Record #581](https://github.com/1337isnot1337/solved-conjectures/issues/581)

Both obstructions to strong completeness are proved for the actual values. For an admissible pair of positive parameters the distinct-value assertion after finite deletions is equivalent to indexed completeness on every common tail. The positive indexed theorem remains a hypothesis.

The [original reductions](https://github.com/1337isnot1337/solved-conjectures/pull/584) and [obstruction argument](https://github.com/1337isnot1337/solved-conjectures/commit/a720769c64eb2202c964759afbc39003f5a0720f) are joined by a converse using one index per selected value. The tower criteria are explicit inputs in the [alignment proof](../../lean/Conjectures/HegyvariFloorDoublingAlignment.lean).

Checked 6 project modules with source digest `75b4f39ea56927dd27b83efbeaa0b63ae0e09f8253247e56fbc87ac7dcc201a5`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.HegyvariFloorDoublingEquivalence --out "$out/HegyvariFloorDoublingEquivalence" --require HegyvariFloorDoubling.strong_complete_iff --require HegyvariFloorDoubling.not_strongComplete_two_dyadics --require HegyvariFloorDoubling.not_strongComplete_power_ratio --require HegyvariFloorDoubling.disjoint_of_two_transport_criteria --require HegyvariFloorDoubling.disjoint_of_oddMultiplier_criteria
```

## ZengUnscaledInterlacing

**[Zeng’s unscaled interlacing question](../../results/zeng-unscaled-interlacing/) · Complete** · [Source](../../lean/Conjectures/ZengUnscaledInterlacing.lean) · [Record #792](https://github.com/1337isnot1337/solved-conjectures/issues/792)

All unscaled consecutive Narayana rows have strictly interlacing negative roots on the full parameter interval. The proof gives the stronger factor q² and accounts for every root in the ordered lists.

The proof uses the [original coefficients](../../lean/Conjectures/ZengUnscaledCoefficients.lean) from [equation (1.3) and closing question 1](https://arxiv.org/pdf/2610.28691v2#page=37). [Continuity of strict brackets](../../lean/Conjectures/ZengUnscaledRoots.lean) at zero permits [finitely many parameter shifts](../../lean/Conjectures/ZengUnscaledSeparation.lean). Removing the constant term gives the upper inequality through forward dilation. Removing the leading term gives the lower inequality through backward dilation.

Checked 6 project modules with source digest `65cbff6cbfa33ecd0b8c8fcf7a04e1b205105f06a9bad8aa6ef0c27d4d62dbff`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ZengUnscaledInterlacing --out "$out/ZengUnscaledInterlacing" --require ZengUnscaled.Brackets.realize --require ZengUnscaled.separated --require ZengUnscaled.unscaled_interlacing --per-module-replay
```

## HHPGapSpectrum

**[Hegyvári–Hennecart–Plagne’s restricted-gap conjecture](../../results/hhp-gap-monotonicity/) · Complete** · [Source](../../lean/Conjectures/HHPGapSpectrum.lean) · [Record #1359](https://github.com/1337isnot1337/solved-conjectures/issues/1359)

For every h at least 27 the constructed infinite set of positive integers has cofinite exact restricted sums precisely at order h and at all orders from h + 2 onward. The two consecutive limsup gaps are one and two.

The proof follows the [smaller certificate](../../results/hhp-gap-monotonicity/SPECTRUM.md). The [five-label test](../../lean/Conjectures/HHPGapTable.lean) verifies the equality forced on each digit, and the [coverage check](../../lean/Conjectures/HHPGapPatterns.lean) decodes one witness per residue for each of four tables. The three-word exclusion uses the unused residue 51. The limsup is taken over members of the sumset, with steps to the next member.

Checked 12 project modules with source digest `290b30519996fa5f9ff3b35c670fff47d20f2ba89dfca4a94e3c5648b9a6ec44`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.HHPGapSpectrum --out "$out/HHPGapSpectrum" --require HHPGap.exact_spectrum --require HHPGap.conjecture_six_false --require HHPGap.five_cert --require HHPGap.available
```

## PropertySUniform

**[Keszegh–Pálvölgyi’s Property S conjecture](../../results/keszegh-palvolgyi-property-s/) · Complete** · [Source](../../lean/Conjectures/PropertySUniform.lean) · [Record #1750](https://github.com/1337isnot1337/solved-conjectures/issues/1750)

There is a 481-vertex directed hypergraph with Property S and no proper two-coloring. There are also uniform counterexamples at every size from 26,569 onward. All heads and tails are nonempty.

The [row certificate](../../lean/Conjectures/PropertySRows.lean) and [Hall argument](../../lean/Conjectures/PropertySRanks.lean) implement the [published construction](../../results/keszegh-palvolgyi-property-s/PROOF.md). The uniform extension takes 328r + 1 copies to simplify counting. A choice of one tail assignment per underlying set removes repeated edges.

Checked 6 project modules with source digest `e69c044065539f742f24308b56b48555178b3e17557d1d4fe78a57502feaaf6d`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.PropertySUniform --out "$out/PropertySUniform" --require PropertyS.counterexample --require PropertyS.conjecture_five_false --require PropertyS.uniform
```

## EventualComplementLimit

**[Van Doorn–Liu–Tang’s eventual uniqueness question](../../results/eventual-additive-complements/) · Complete** · [Source](../../lean/Conjectures/EventualComplementLimit.lean) · [Record #1490](https://github.com/1337isnot1337/solved-conjectures/issues/1490)

For any two infinite sets of nonnegative integers with unique representations on a tail, the liminf of the excess of the product of their counts over the argument is finite. Both infinite endpoints are excluded. There is no independent review of the written or formal proof.

The [proof of Question 5.1](../../results/eventual-additive-complements/PROOF.md) is due to OpenAI Codex and Cinna Davis. The [basic counts](../../lean/Conjectures/EventualComplementBasic.lean) allow arbitrary initial exceptions. An [injection across a gap](../../lean/Conjectures/EventualComplementGap.lean) yields [uniform clusters](../../lean/Conjectures/EventualComplementWindow.lean) and a [forbidden interior](../../lean/Conjectures/EventualComplementInterior.lean). The [record step](../../lean/Conjectures/EventualComplementRecords.lean) chooses the first gap above a threshold fixed by a large member of the first set. It does not require translating the second set to contain zero. This gives the [stated liminf](https://arxiv.org/pdf/2610.35027#page=11).

Checked 6 project modules with source digest `a110c0ab8a6904aa57866823b36c068fa2c23c1b452d67e4574b6a83ecd0fc56`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.EventualComplementLimit --out "$out/EventualComplementLimit" --require EventualComplement.interior --require EventualComplement.bounded_excess --require EventualComplement.question_5_1 --per-module-replay
```

## DukesRevstackFiniteInterlacing

**[Dukes’s revstack interlacing conjecture](../../results/dukes-revstack/) · Partial** · [Source](../../lean/Conjectures/DukesRevstackFiniteInterlacing.lean) · [Record #445](https://github.com/1337isnot1337/solved-conjectures/issues/445#issuecomment-7837575357)

Lean proves the enumeration for all orders from three on and the 125 consecutive strict interlacings from 3→4 through 127→128. The uniform analytic estimate for larger orders remains in the written proof.

The [original finite proof](https://github.com/1337isnot1337/solved-conjectures/commit/a9899dfa9a3cdfdcfaeac0a5d0aa33dd5a193218) was available on research. We checked it in the current package. The theorem `DukesRevstack.finite_interlacing` concludes `literalInterlaces n` for each starting order from 3 to 127. The kernel checks all the rational sign certificates.

Checked 47 project modules with source digest `beaf7571b95722d6761ca8f2a6c010b7c3f154c26dafd0155633fcd991e36314`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.DukesRevstackFiniteInterlacing --out "$out/DukesRevstackFiniteInterlacing" --require DukesRevstack.finite_interlacing
```

## Erdos866PositiveFive

**[Erlbacher’s five-positive-summand conjecture](../../results/erdos-866-positive-five/) · Partial** · [Source](../../lean/Conjectures/Erdos866PositiveFive.lean) · [Record #1384](https://github.com/1337isnot1337/solved-conjectures/issues/1384)

Lean checks the exact Fibonacci maximum and all extremizers for all sufficiently large n, the construction at every n, and failure at 12. Proving the entire range starting at 13 still requires the finite reduction and checks in the written proof.

Original formalization of the [computation-free classification](../../results/erdos-866-positive-five/proof.md#structure-without-computation) and the boundary example. The uniform short-interval estimate uses four intersections, each avoiding earlier shifts. A finite recursion checks the example at 12 in the kernel. The Fibonacci construction is due to [John Erlbacher](../../results/erdos-866-positive-five/prior-art.md).

Checked 8 project modules with source digest `f4898756f5b1f310848281055edb89f9ebb2016fc868d4be9c4c9fdf9f75bf3a`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.Erdos866PositiveFive --out "$out/Erdos866PositiveFive" --require E866.structure_theorem --require E866.lower --require E866.classification --require E866.eventual_formula --require E866.failure_at_twelve
```

## ContinuumStarProblemSix

**[Erdős–Galvin–Hajnal’s continuum rainbow-star problem](../../results/erdos-galvin-hajnal-continuum-rainbow-star/) · Partial** · [Source](../../lean/Conjectures/ContinuumStarProblemSix.lean) · [Record #1021](https://github.com/1337isnot1337/solved-conjectures/issues/1021)

Lean proves Problem 6, including continuum many same-color neighbors for each label and exclusion of all short odd closed walks. The construction works for every infinite color type with palette and vertex count two raised to its cardinal. The exact chromatic number, biclique and connected Cayley refinements remain written.

The [fiber construction](../../results/erdos-galvin-hajnal-continuum-rainbow-star/PROOF.md) is due to OpenAI Codex and Cinna Davis. This formalization supplies its own interlacing template on functions ordered by eventual domination over finite subsets of the color type. Diagonalization gives a large monochromatic fiber without any regularity hypothesis on the continuum.

Checked 4 project modules with source digest `cd2cec2d244e2927658e8529a1b27b695db5cf070278d7d1088f43de27a3c6ad`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ContinuumStarProblemSix --out "$out/ContinuumStarProblemSix" --require ContinuumStar.monochrome --require ContinuumStar.no_odd_walk --require ContinuumStar.all_labels --require ContinuumStar.arbitrary_infinite --require ContinuumStar.problem_six
```

## ZhangRainbowArities

**[Zhang’s uncountable triple rainbow problem](../../results/zhang-uncountable-triple-rainbow/) · Complete** · [Source](../../lean/Conjectures/ZhangRainbowArities.lean) · [Record #1087](https://github.com/1337isnot1337/solved-conjectures/issues/1087)

Lean proves the prescribed pair collision on the first uncountable ordinal, the two-element fiber bound, and no uncountable rainbow for every finite arity at least three. Question 5.4 is separate.

The [matching construction](../../lean/Conjectures/ZhangRainbow.lean) follows [Cinna Davis’s proof](../../results/zhang-uncountable-triple-rainbow/PROOF.md) of [Zhang’s Question 5.5](https://arxiv.org/pdf/1809.00649#page=15). The [strong coloring](../../lean/Conjectures/SquareBracketStrong.lean) is also proved here. It uses the square conclusion of [Rinot and Todorčević, Theorem 2.6](https://www.impan.pl/shop/publication/transaction/download/product/89041#page=3) with [explicit closure functions](../../lean/Conjectures/SquareBracketReflect.lean), [minimal steps](../../lean/Conjectures/SquareBracketSteps.lean) and the 2-adic order of the number of runs of equal ranks. Increasing enumerations represent finite subsets. The proof does not need PFA.

Checked 14 project modules with source digest `b1f494397731e51c20028352a7e28f4e1bd44c10b43c116e1439ca9d27a88fcd`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.ZhangRainbowArities --out "$out/ZhangRainbowArities" --require SquareBracket.successor_regular --require ZhangRainbow.prescribed_pair_collision --require ZhangRainbow.no_uncountable_rainbow --require ZhangRainbow.higher_arities
```

## EGHHalfOverlap

**[Erdős–Galvin–Hajnal’s half-overlap hypergraph problem](../../results/erdos-galvin-hajnal-half-overlap-hypergraphs/) · Partial** · [Source](../../lean/Conjectures/EGHHalfOverlap.lean) · [Record #1040](https://github.com/1337isnot1337/solved-conjectures/issues/1040)

Lean resolves Problem 11 for every width at least two. The entire existence range, including odd uniformities, holds at every successor of an infinite regular cardinal. The separate consistency and nonexistence results in the threshold table remain outside this check.

[Cinna Davis’s construction](../../results/erdos-galvin-hajnal-half-overlap-hypergraphs/PROOF.md) answers [Erdős–Galvin–Hajnal Problem 11](https://www.renyi.hu/~p_erdos/1975-24.pdf). The [pair coloring](../../lean/Conjectures/SquareBracketStrong.lean) follows [Rinot and Todorčević, Theorem 2.6](https://www.impan.pl/shop/publication/transaction/download/product/89041#page=3). A [single instruction per row pair](../../lean/Conjectures/EGHHalfOverlapRows.lean) works for all widths. For the [uniform construction](../../lean/Conjectures/EGHHalfOverlapUniform.lean), arbitrary trimmings retain both rows and a proper column coloring. The [threshold table](../../results/erdos-galvin-hajnal-half-overlap-hypergraphs/THRESHOLD.md) attributes the remaining rows to the original authors.

Checked 15 project modules with source digest `bc13383c926e150e6707b5a827c55c145d1bc2f0573ab0cec3fe9f7ba9a75c60`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.EGHHalfOverlap --out "$out/EGHHalfOverlap" --require EGHHalfOverlap.common_color --require EGHHalfOverlap.regular_successor --require EGHHalfOverlap.uniform_half_overlap
```

## RectangularKneser

**[Kneser’s theorem for rectangular lower density](../../results/rectangular-kneser/) · Complete** · [Source](../../lean/Conjectures/RectangularKneser.lean) · [Record #1419](https://github.com/1337isnot1337/solved-conjectures/issues/1419)

A single set in the positive quadrant has the stated lower-density gap, full upper sumset density and arbitrarily large filled squares. Both conclusions of Question 16.4 fail, even allowing errors of zero upper rectangular density.

Lean uses a block version of [the antidiagonal construction](../../results/rectangular-kneser/PROOF.md). Each removed column pair sends its point one block to the right. At most one scale can lose points at a rectangle boundary. Moving a block of missing sums back by multiples of both periods gives a quantitative obstruction to a union of translates. The two side lengths tend to infinity independently.

Checked 7 project modules with source digest `f675f9841d7f06f3d89befe4e575eee264ac4e14cb8f4dbdb62f6e580961dff5`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.RectangularKneser --out "$out/RectangularKneser" --require RectangularKneser.numerical_conclusions --require RectangularKneser.thick --require RectangularKneser.rectangular_counterexample
```

## DoubleAngleDisproof

**[Bonfioli’s double-angle tiling conjecture](../../results/erdos-634-double-angle/) · Complete** · [Source](../../lean/Conjectures/DoubleAngleDisproof.lean) · [Record #1557](https://github.com/1337isnot1337/solved-conjectures/issues/1557)

The parameterized dissection gives actual Euclidean tiles with the required sides, exact counts, full coverage and disjoint interiors. It includes both examples and the limiting scale ratio 7/4, disproving the double-angle exclusion. The general Erdős 634 problem remains open.

Lean formalizes [the ten-piece construction](../../results/erdos-634-double-angle/) for [Bonfioli’s third v6 conjecture](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L596-L600). [Oriented ray counts and the centroid limit](../../lean/Conjectures/DoubleAngleFaces.lean) turn boundary identities into geometric tilings. The individual pieces use integer subdivisions and the two orientations of the grid credited to Bryce Herdt in the [source review](../../results/erdos-634-double-angle/REVIEW.md).

Checked 12 project modules with source digest `31fb5f162bc0452faf0e4b654337bb4b8115b893afd1a48c7f1434a75f724888`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.DoubleAngleDisproof --out "$out/DoubleAngleDisproof" --require DoubleAngle.geometric --require DoubleAngle.family --require DoubleAngle.strict_counterexample --require DoubleAngle.threshold_example --require DoubleAngle.infinite_family --require DoubleAngle.Param.angle_laws --require DoubleAngle.scale_limit
```

## LowerOrientedReduction

**[The lower oriented general position NP-hardness conjecture](../../results/lower-oriented-general-position-np-hardness/) · Partial** · [Source](../../lean/Conjectures/LowerOrientedReduction.lean) · [Record #874](https://github.com/1337isnot1337/solved-conjectures/issues/874)

In every finite graph with two distinct leaves, the orientations of general position number two are in bijection with the ordered Hamilton paths. This proves the identity reduction. The complexity results and running times remain written.

This [graph equivalence](../../results/lower-oriented-general-position-np-hardness/PROOF.md#equivalence-on-graphs-with-two-leaves) reuses [the spectrum definitions and path lemma](../../lean/Conjectures/OrientedGPSpectrum.lean) from the Lean contribution by [@ichxorya](https://prove2.me/submissions/69df0f32-a1c4-406d-b20a-377a2d2cca60). The converse uses the [strict ordering by distances from a source](../../lean/Conjectures/LowerOrientedSource.lean).

Checked 4 project modules with source digest `3bab9a065f2ad9e107e53fdffa970fcd98d7d7985f42fd9c3cba42753ee240f1`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.LowerOrientedReduction --out "$out/LowerOrientedReduction" --require LowerOriented.distances --require LowerOriented.path_iff --require LowerOriented.from_leaves --require LowerOriented.identity_reduction --require LowerOriented.path_orientation_bijection
```

## BinomialSidonWeighted

**[The binomial equation conjecture of Deng, Tidor and Zhao](../../results/binomial-sidon/) · Complete** · [Source](../../lean/Conjectures/BinomialSidonWeighted.lean) · [Record #1447](https://github.com/1337isnot1337/solved-conjectures/issues/1447)

The six- and ten-term exponents are exactly three and five, using cancellation at each value. The quantitative single-set construction and counting bound hold for signed forms of arity at least two under the strict suffix gcd condition. The eight-term conjecture remains open.

This formalizes [the recursive construction](../../results/binomial-sidon/proof.md) by OpenAI Codex and Cinna Davis. Lean uses the whole gcd quotient and swaps the two tuples at negative coefficients. The [binomial equations](../../lean/Conjectures/BinomialSidonEquation.lean) and [sharp exponents](../../lean/Conjectures/BinomialSidonExponents.lean) use the positive parameter of [Deng, Tidor and Zhao, Definition 3.4](https://arxiv.org/pdf/2307.06914v2#page=7). For the error bound, if the set has size 2 raised to n to the power h − 1, the excess of the binary logarithm of N over h times the logarithm of that size is at most a constant times n to the power h − 2.

Checked 12 project modules with source digest `c8d22272624796bc077d64369218201014e3233d887a813d00893d8b26b67659`.

```bash
python3 scripts/verify_lean_target.py --root Conjectures.BinomialSidonWeighted --out "$out/BinomialSidonWeighted" --require BinomialSidon.lift_code --require BinomialSidon.beta_six --require BinomialSidon.beta_ten --require BinomialSidon.efficient_of_increasing --require BinomialSidon.weighted_lower --require BinomialSidon.weighted_upper --require BinomialSidon.weighted_quantitative
```
