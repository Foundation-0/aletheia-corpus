# Rational abc in the published proof

[Statement](Edition/Statements/AbcInequalityRationals.lean) · [Final theorem](Edition/Statements/AbcInequalityRationalsProved.lean#L21-L22) · [Import tree](data/rational-abc-imports.tsv) · [MIT project 11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved)

Start at [`rational_abc`](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L56). The entire proof there is `PrimeBounds.abc_and_gap.1`. The `.1` picks the first conclusion of [a single argument](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L30-L50) that proves both rational abc and a logarithmic gap bound.

The following links follow the calls in that argument. They open the renamed Lean files from the release.

| Call | What it supplies |
| --- | --- |
| [`combine_abc_estimates`](Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean#L30-L37) | Both conclusions use the same threshold. |
| [`uniform_prime_selection_bound`](Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean#L22-L28) | The [local estimate](Edition/P/PrimeSelection/A/AuxiliaryHeightEstimateAssembly.lean#L33) and [family of lifts](Edition/P/Arithmetic/P/PrimeParameterLiftFamily.lean#L70) give uniform selection. The proof supplies both, so selection adds no hypothesis to abc. |
| [`large_case_of_prime_selection`](Edition/P/Abc/R/RadicalBoundChainAssembly.lean#L11) | Above the cutoff, [dyadic balance](Edition/P/Abc/D/DyadicBalanceNumericalEstimates.lean#L64) and [admissibility](Edition/P/Abc/C/CertificateParameterAdmissibility.lean#L24) let the proof construct and use a certificate. |
| [`certificate_of_elimination`](Edition/P/Abc/A/AuxiliaryPolynomialDerivativeCertificates.lean#L46) | The auxiliary polynomial and elimination give a [certificate](Edition/P/PolynomialCriteria/P/PrimeSelectionRelationsAndCriteria.lean#L54-L57) for each prime $p>\max(r,\kappa)$. The form may depend on $p$. |
| [`log_radical_bound_of_second_stage`](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L91) | If the radical were too small, a nonzero field element would vanish. |
| [`abc_of_log_radical_bound`](Edition/P/Abc/R/RadicalThresholdTowerReduction.lean#L26) and [`logGap_of_bounded_cutoffs`](Edition/P/Abc/T/TripleLogarithmGapReduction.lean#L46) | Convert the cutoff into the two final estimates. |

**Lean checked all 2,511 modules in this import tree.** The [comparison](EntryPoints/project-11/AbcInequalityRationals.lean#L21-L33) matches the radical, exponent bound, tower, abc predicate and final type by definitional equality. The published theorem in the renamed library and its entry both use only `propext`, `Classical.choice` and `Quot.sound`.

## 1. One cutoff, two estimates

Let $a,b$ be coprime positive integers, $c=a+b$, and $R=\prod_{p\mid abc} p$ over distinct primes.
Write $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. Unsubscripted logarithms are natural.
For each integer $j\ge 2$ the proof uses a single cutoff $B_j$ satisfying

$$
B_j\le T_2(12j+65),\qquad
\log c\ge B_j\quad\Longrightarrow\quad
(1-1/j)\log c < \log R.
$$

The [size estimate](Edition/P/PrimeSelection/I/IntermediateScaleAndCutoffBounds.lean#L86) and [large-case implication](Edition/P/Abc/R/RadicalBoundChainAssembly.lean#L11)
must refer to the same cutoff. An existence result for an unspecified threshold would lose the explicit constant.

**Fix the desired exponent.** Put $j=n+2$ for $n\ge0$. The reciprocal of $1-1/j$ is $1+1/(n+1)$.
Above the cutoff this gives $c\le R^{1+1/(n+1)}$. Below it, $c<e^{B_j}\le4^{B_j}\le T_3(12j+66)$.
The last step uses $T_2(x+1)=T_2(x)^2$ and $T_2(x)\ge2$.
Both factors are at least one, so [the two cases give](Edition/P/Abc/R/RadicalThresholdTowerReduction.lean#L26)

$$
c\le T_3(12n+90)\,R^{1+1/(n+1)}.
$$

**Fix the triple instead.** For $c\ge4$ and $x=\log_2\log_2\log_2 c>78$, take $j=\lfloor(x-66)/12\rfloor$.
If $j\ge2$, the [change of base estimate](Edition/P/Abc/T/TripleLogarithmGapReduction.lean#L10) gives $T_2(12j+65)\le\log c$.
The floor also gives $x-78<12j$. The result is $\log c-\log R\le12\log c/(x-78)$.
[The proof handles $j<2$ separately](Edition/P/Abc/T/TripleLogarithmGapReduction.lean#L46), since then $x-78\le12$ and $\log R\ge0$.
This is the second estimate in the pair. Only the first is needed for the stated rational abc theorem.

## 2. Which data determine the cutoff?

[The parameter definitions](Edition/P/PolynomialCriteria/E/ExplicitPrimeSelectionAndRadicalBounds.lean#L30-L38) fix the following values. [Admissibility](Edition/P/Abc/C/CertificateParameterAdmissibility.lean#L24) checks the inequalities needed for these choices.

| Quantity | Value |
| --- | --- |
| Depth exponent and depth | $h=4j-\lfloor j/11\rfloor-2$, $m=2^h$ |
| Number of power factors per entry | $r=600j$ |
| Scale and degrees | $t=40(m+1)^2$, $D=10t(2h+5)$, $N=2D+77t$ |
| Certificate degree bound | $\kappa=(2(m+1)+2)N(2m)!(N+1)^{2m}$ |
| Size parameter | $k=(r+2)^3(N+1)+4\kappa+2$ |

Let $H$ denote `enlargeGrowth explicitGrowth`. The formula is $B_j=H(3r+5,2,m+1,k)+2$.
There are $3r+5$ variables, three relations and $3r+2$ factor indices. Their common cardinality bound is $3r+5$.
The second argument counts two stages. The third counts Witt coordinates from level zero through $m$.

[Uniform selection](Edition/P/Abc/R/RadicalBoundChainAssembly.lean#L22-L31) first takes $J_0=Q=H(3r+5,2,m+1,k)$.
These parameters play different roles. The [input conditions](Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L98-L105)
require $J\ge J_0$ and $Q h(u)\le J$ for each coefficient $u$ of a relation or factor polynomial,
where $h(u)=\log\max(1,|u|)$. At fixed $J$, increasing $Q$ **tightens** the bound on $h(u)$.
Thus every input allowed after raising both parameters to $B_j$ also met the original conditions.
This is the [monotonicity argument](Edition/P/Arithmetic/U/UniformArithmeticVanishingBounds.lean#L22-L28).
Adding two ensures that $\log c\ge B_j$ implies $\log c\ge2$.
In particular $c\ge4$, which the [point construction](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L34-L47) requires.

To see the linear dependence on $j$, [the height estimate](Edition/P/PrimeSelection/E/ExplicitPowerOfTwoBounds.lean#L69) and the
[explicit growth calculation](Edition/P/PrimeSelection/I/IntermediateScaleAndCutoffBounds.lean#L86) give

$$
\log_2 B_j \le 2^{54}j^2(j+300)(m+1)^3
\le 2^{54+15+3\lfloor j/11\rfloor+1+3h}\le 2^{12j+65}.
$$

Here $j^2(j+300)\le2^{15+3\lfloor j/11\rfloor}$ and $(m+1)^3\le2^{1+3h}$. The floor terms cancel. The displayed exponent actually simplifies to $12j+64$, so the final bound has one unit of slack.
The [size bound](Edition/P/Abc/C/CertificateSizeExponentialBound.lean#L59) supplies the last input to this calculation.

## 3. Where the contradiction occurs

Suppose $\log c\ge B_j$ but $\log R\le(1-1/j)\log c$. [Swap $a$ and $b$ if needed](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L91-L100) so that $a\le b$.
The aim is to find one polynomial whose value must be both zero and nonzero.

### What are the two stages?

The [recursive definition](Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L89-L96) called `null` starts with the zero space.
Each stage keeps the preceding space and adds polynomials that pass two weight bounds and a test for **every** factor index.
For a given index the polynomial must be a sum of products. Each product has a multiplier of weight at most $k$.
The other factor comes from the span of the prescribed factor power, the relation space, or the preceding stage.
The decomposition can change with the index.

In the [specialization to abc](Edition/P/PolynomialCriteria/P/PrimeSelectionRelationsAndCriteria.lean#L49-L51),
the [factor powers](Edition/P/PolynomialCriteria/P/PrimeSelectionRelationsAndCriteria.lean#L27-L34) come from the valuation coordinates in the first stage.
In the second stage the two relevant factors are $Y$ and $X+Y$, each raised to $3\kappa+2$ after Frobenius substitution.
This is why the proof needs two decompositions of the same target.

### How the certificate enters

[Elimination](Edition/P/Abc/A/AuxiliaryPolynomialDerivativeCertificates.lean#L46-L55) produces a nonzero homogeneous binary form.
The certificate uses derivatives of the auxiliary polynomial indexed by $I$ with $\operatorname{wt}(I)\le4m+3$.
[Differentiation](Edition/P/CoordinateModels/L/LocalJetsAndAuxiliaryPolynomialSpaces.lean#L108-L110)
lowers a vanishing threshold $g$ to $g-(e+m+1)\operatorname{wt}(I)$.
The [weight bound on $I$](Edition/P/Abc/A/AuxiliaryPolynomialDerivativeCertificates.lean#L25-L44) keeps this threshold high enough for the certificate space.

#### The $p$-th power of a Witt derivative is the next level

The derivative $D_I$ is an operator on polynomials, the coefficient of $\eta^I$ in $Q(x+\eta)$, so $D_I^p$ means composing the operator $p$ times. It does not mean raising the output polynomial $D_I Q$ to the $p$-th power. At $p$ compositions, the operator at level $i$ becomes the operator one level up:

$$
D^{p}_{\mathrm{single}((l,i),s)} = D_{\mathrm{single}((l,i+1),s)}.
$$

The source theorem is [`deriv_single_pow_p_eq_next`](Edition/P/CoordinateModels/W/WittExponentialCoefficientIdentities.lean#L110-L118). Its proof reduces the statement at one polynomial $Q$ to a finite truncated space, then to the universal realization of the derivative algebra by an exponential Witt polynomial $T$ over a ring $A$ in which $p=0$. For such $T$ the coefficient identity [`coeff_single_pow_p_eq_next`](Edition/P/CoordinateModels/W/WittExponentialCoefficientIdentities.lean#L46-L54) is the statement that $T.\mathrm{coeff}(I)^p = T.\mathrm{coeff}(J)$ when $J$ is $I$ shifted one level up, and it follows from the multiplicative law of $T$ together with the $p$-th power identity in characteristic $p$.

This is why elimination has to descend to level zero. Once one iteration from level zero is fixed, every level is a power of it, as in [`first_derivative_level_power`](RationalAbc/Elimination/LevelZeroStrict.lean#L27-L33):

$$
\left(D_{\mathrm{single}((l,0),1)}\right)^{p^i} = D_{\mathrm{single}((l,i),1)}.
$$

[`eliminate_slot_partials`](RationalAbc/Elimination/LevelZeroStrict.lean#L39-L77) then uses the shift twice. If a polynomial omits the top coordinate $y$ of a slot, its $p^{y}$-fold iterate at level zero vanishes, because the first derivative at the top coordinate is zero. The last nonzero iterate therefore has vanishing next step, and shifting that iterate down from level $j$ to level zero by the identity above turns every first derivative in the slot into zero. Vanishing ordinary partials then follow, and a perfect field would make the polynomial a $p$-th power, contradicting irreducibility. That is the argument of [`nonzero_level_zero_derivative`](RationalAbc/Elimination/LevelZeroStrict.lean#L90-L107), the level-zero input 17 of the elimination.

### Why the value must vanish

The [nested calls](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean#L37-L47) supply the following steps.

1. [Factor the integers by valuations](Edition/P/Abc/C/CoprimePowerDecompositionByValuations.lean#L53) and [form the point and its weights](Edition/P/Abc/R/RadicalAndLogarithmicPointWeights.lean#L48). The [bounds on the relations and factors](Edition/P/Abc/T/TripleAndRelationPolynomialBounds.lean#L83) control their sizes.
2. [Substitute the Witt coordinates](Edition/P/Abc/W/WittCoordinateSubstitutionConstruction.lean#L44) and [track their weights](Edition/P/Abc/L/LocalJetAndRelationSubstitutionWeights.lean#L82). These two results establish [membership for each factor](Edition/P/Abc/S/SingleCoordinateWittFactorMembership.lean#L67).
3. [Select a prime](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L68-L77) at height $4\log c$. It satisfies $p>k$ and $p\nmid bc$. Every polynomial in the second-stage space vanishes at the chosen Witt point.
4. [Take the certificate for this prime](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L37-L47). It gives a nonzero homogeneous binary form of degree $\delta\le\kappa$. Its Frobenius lift belongs to the product of the certificate space and a space of weight at most $\delta$. The [first stage](Edition/P/PolynomialCriteria/P/PrimeSelectionRelationsAndCriteria.lean#L91-L93) puts the embedded certificate space into the first-stage space.
5. [Decompose with $Y$ and with $X+Y$](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L109-L118). These two decompositions put the Frobenius lift of $(Y(X+Y))^{2\kappa+1}$ in the [second-stage space](Edition/P/PolynomialCriteria/P/PrimeSelectionRelationsAndCriteria.lean#L95-L98). Both the [first](Edition/P/Abc/F/FirstStageCertificateWeightBounds.lean#L38) and [second](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L37) stages use the same [weight transfer](Edition/P/Abc/T/TwoVariableWittEmbeddingTransfer.lean#L48).

Step 4 supplies a binary certificate $h_p$ (`h` in [Lean](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L44)). Step 5 uses the [weight bound on its lift](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L81-L89) and the [identity](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L67)

$$
(Y(X+Y))^{2\kappa+1}=h_p q_1+\ell^{3\kappa+2}q_2.
$$

Each choice of $\ell$ gives its own $q_1,q_2$. The left side stays the same.

The contradiction evaluates the [Frobenius lift $T$](Edition/P/Abc/S/SecondStageWeightProductReduction.lean#L46-L47) of that left side. In Lean, `hK` puts $T$ in the second-stage space by step 5. Applying the vanishing result `hF` from step 3 to this membership [gives `h0`](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L76-L77), which says that $T$ vanishes at the Witt point.

It remains to [evaluate this lift](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L15-L26).
The two coordinates become $a^{p^m}$ and $b^{p^m}$. In characteristic $p$ we obtain

$$
\bigl(b^{p^m}(a^{p^m}+b^{p^m})\bigr)^{2\kappa+1}
=\bigl(b^{p^m}c^{p^m}\bigr)^{2\kappa+1}\ne0.
$$

Frobenius gives the equality because $a+b=c$. The [nonvanishing](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean#L78-L89) uses exactly $p\nmid bc$.
This contradicts step 3 and proves the strict lower bound on $\log R$.

## 4. How the family of lifts is constructed

The top-level table cites [`provide_lifts`](Edition/P/Arithmetic/P/PrimeParameterLiftFamily.lean#L70-L98) (`P.M98521`), which supplies the [`LiftFamily`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L22-L24) (`P.M54950`) argument of `uniform_prime_selection_bound`.
Given a degree theory satisfying `DegreeEstimates 2000`, $n>0$, and scales $J,t$ with

$$
10^6\bigl(\operatorname{orderCutoff}(2000,n)+1\bigr)^3\le t,\qquad
t^{530\,g(n)}\le J,\qquad
5(2\log J+4)^n\le\sqrt t,
$$

where $g(n)=84n+94+\operatorname{orderCutoff}(2000,n)$ ([`growthParameter`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L20)), `LiftFamily` asks for prime-combination lifts ([`hasPrimeCombinationLifts`](Edition/P/Arithmetic/M/MonotoneLiftBoundsAndCombinations.lean#L51-L70)) across all $n$ levels. For a permitted window family, the primes range from $J^{10}$ to $2J^{10}$ and the box law has logarithmic radius $530\,g(n)t\le z\le 2J$.
[`assemble_lifts`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L166-L172) combines two nested inductions to reach that radius.

### Preliminary triangular induction at small radius

Fix a paired system ([`PairedLevelSystems`](Edition/P/Arithmetic/P/PreliminaryLevelApproximationFramework.lean#L37-L41), `P.M78262`) of ordered level families at window width $\eta=t^{-2}$ (`low`) and slightly enlarged width [`enlargedWidth`](Edition/P/Arithmetic/P/PreliminaryLevelApproximationFramework.lean#L26) (`high`), linked to the target tower by `link`.
The invariant [`levelApproxInvariant`](Edition/P/Arithmetic/P/PreliminaryLevelApproximationFramework.lean#L48-L55) $(k,j)$ chooses a family $y$ that is equivariant for every prime in the system. For most good primes, two `ApproxLe` bounds put $y$ between the scaled `low` level $j$ and the scaled `high` model with $j-k$ prepended digits. Its fixed-point projection is small on uniform inputs. The invariant also gives rational lifts of controlled height for inputs satisfying `SizeParams` and the budget at depth $2n+50-k$.

1. **Initial column ($k=0$).** Each [`energy_step`](Edition/P/Arithmetic/B/BoxEnergyStepByFiberAveraging.lean#L257) (`P.M46881`) applies [`box_average_estimate`](Edition/P/Arithmetic/B/BoxAverageEstimateAssembly.lean#L35) (`P.M10175`) to lower $\lVert u\rVert^2$ by $\Psi$ (up to an error $23\lambda t^2$) while bounding the box-group displacement for most good primes by $3\sqrt\Psi+2e+5$. Iterating this gives [`find_approximate_fixed_point`](Edition/P/Arithmetic/A/ApproximateFixedPointIteration.lean#L120) (`P.M09101`). Combining that fixed point with [`rational_approximation`](Edition/P/Arithmetic/R/RationalApproximationByLevelReduction.lean#L26) (`P.M01936`) proves [`initial_column`](Edition/P/Arithmetic/I/InitialColumnConstruction.lean#L99) (`P.M41983`), giving `levelApproxInvariant` $(0,j)$ for every $j\le n$.
2. **Successor column ($k\to k+1$).** [`successor_column`](Edition/P/Arithmetic/S/SuccessorColumnConstruction.lean#L238) (`P.M79209`) takes adjacent entries $(k,j)$ and $(k,j+1)$ and produces $(k+1,j+1)$ using three-point cuts at six ([`combine_adjacent_models`](Edition/P/Arithmetic/B/BoxCutApproximationAtSix.lean#L196), `P.M71915`) and iterated digit-prepending bounds ([`iterate_pre`](Edition/P/Arithmetic/I/IteratedDigitLevelComparison.lean#L58), `P.M93595`, built from [`single_pre_step`](Edition/P/Arithmetic/P/PrependDigitLevelComparison.lean#L144), `P.M11478`).
3. **Diagonal collapse ($k=j$).** [`good_approx_of_preliminary_induction`](Edition/P/Arithmetic/I/InitialRadiusFromPreliminaryInduction.lean#L21-L43) (`P.M90697`) runs the induction on $k\le j\le n$ to reach $(j,j)$ at accuracy $a=6$. Inside [`approximation_on_diagonal`](Edition/P/Arithmetic/D/DiagonalApproximationFromVariance.lean#L23) (`P.M56764`), `j - j = 0` collapses the upper comparison to `(T.high p).G j` ([lines 79–80](Edition/P/Arithmetic/D/DiagonalApproximationFromVariance.lean#L79-L80)). Because the enlarged window width is close to $\eta$, the two-sided sandwich and variance distance bound force $y$ within $\tfrac35 t^{-a}\lambda$ of $\lambda\cdot(T.\mathrm{low}\,p).G\,j$. Rescaling by $\lambda^{-1}$ ([lines 122–133](Edition/P/Arithmetic/D/DiagonalApproximationFromVariance.lean#L122-L133)) yields `GoodApprox` at accuracy $t^{-6}$ and degree bound $\lambda^{256}$. [`small_size_lifts`](Edition/P/Arithmetic/I/InitialRadiusFromPreliminaryInduction.lean#L47-L70) converts this into [`initialRadiusApproximation`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L143-L146) on logarithmic radii $z\in[\Delta,30\Delta]$, where $\Delta$ is `logSizeBound n 10`.

### Radius doubling and the factor $(2\log J+4)^n$

For $30\Delta\le z\le 2J$, [`extend_to_larger_size`](Edition/P/Arithmetic/R/RadiusDoublingFromLineFibers.lean#L26) (`P.M19989`) proves [`radiusDoublingStep`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L134-L141): lifts at level $j+1$ up to half-radius $z/2+\Delta$ (error $\varepsilon_1$, degree $D_1$) and at level $j$ up to $z-\log\lfloor e^{z/2}\rfloor$ (error $\varepsilon_2$, degree $D_2$) combine into lifts at level $j+1$ up to radius $z$ with error $\varepsilon_1+\varepsilon_2+4u$ and degree $D_1+D_2+\rho\cdot\log\lfloor e^{z/2}\rfloor+\lambda^{219}$, where $\rho$ is [the degree slope](Edition/P/PrimeCoordinates/R/RationalApproximationHypotheses.lean#L35-L37) and $u=t^{-5}/\sqrt t$ ([`inductionError`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L32)).
Inside `assemble_lifts`, this doubling step receives a [`lineFiberApproximation`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L126-L132) ([`approximate_fibre`](Edition/P/Arithmetic/L/LineFiberFromWeightedAverage.lean#L51), `P.M97899`) built from two parallel branches: a rational weighted-combination model ([`approximate_weighted_sum`](Edition/P/Arithmetic/W/WeightedCombinationRationalModel.lean#L82), `P.M27142`) and a harmonic-balance average estimate (both using the metric-cone [`half_scale_distance`](Edition/P/Arithmetic/H/HalfScaleDistanceEstimate.lean#L44) bound, `P.M75696`).

Set $R=2\log J+4$, $N=\lfloor 2\log J+3\rfloor\le R-1$, and $L=\lambda^{256}$. [`induct_on_size`](Edition/P/Arithmetic/L/LevelApproximationByRadiusGrowth.lean#L101-L226) (`P.M92557`) proves [`allLevelsApproximation`](Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L148-L153) on $z\in[10\Delta,2J]$ by an outer induction on $j\le n$ paired with an inner halving induction of at most $N$ steps. The degree bound is $\rho j z+(2R^j-1)L$. The recurrence below bounds the excess over the linear term $\rho j z$.

- At $j=0$, `graded_approximation_zero` ([lines 158–164](Edition/P/Arithmetic/L/LevelApproximationByRadiusGrowth.lean#L158-L164)) covers the entire range $10\Delta\le z\le 2J$ directly.
- At level $j+1$, `small_size_lifts` supplies the small-radius base $[10\Delta,30\Delta]$ with error $2t^{-6}\le u$ and degree $L$ ([lines 180–187](Edition/P/Arithmetic/L/LevelApproximationByRadiusGrowth.lean#L180-L187)). Each of the $r\le N$ halving steps ([lines 188–225](Edition/P/Arithmetic/L/LevelApproximationByRadiusGrowth.lean#L188-L225)) adds the level-$j$ error plus $4u$ and the level-$j$ degree excess plus $L$. The proof uses the bounds

$$
2t^{-6}+r\bigl((5R^j-4)u+4u\bigr)\le(5R^{j+1}-4)u
$$

$$
L+r\bigl((2R^j-1)L+L\bigr)\le(2R^{j+1}-1)L
$$

([lines 172–179](Edition/P/Arithmetic/L/LevelApproximationByRadiusGrowth.lean#L172-L179)).

Finally, [`conclude_lift_family`](Edition/P/Arithmetic/D/DensityApproximationFromLevelBounds.lean#L43-L118) (`P.M28597`) invokes `allLevelsApproximation` at each level $j+1\le n$. The third hypothesis of `LiftFamily`, $5(2\log J+4)^n\le\sqrt t$, bounds the growth in the numerator. Substituting $u=t^{-5}/\sqrt t$ gives $(5R^{j+1}-4)u\le t^{-5}$ ([lines 99–104](Edition/P/Arithmetic/D/DensityApproximationFromLevelBounds.lean#L99-L104)), completing `provide_lifts`.

## How the grid argument bounds its error

The [grid restriction argument](Edition/P/Auxiliary/G/GridExpansionToAsymptoticRestriction.lean#L93-L103) needs an error at most $e^{-Cn}$. Its [truncation step](Edition/P/Auxiliary/G/GridExpansionToAsymptoticRestriction.lean#L118-L126) applies the following estimate with $u,n\ge1$, $C\ge1$ and $N\ge400Cn$. Write $q=\lfloor N/100\rfloor$ and $A=q+1$. The [two error terms](Edition/P/Auxiliary/G/GridExpansionNumericalEstimates.lean#L14-L24) are

$$
2^{-A}+3^N\,2^{-1100uA}\,2^{8u(N-A)}.
$$

The first use of the block size is to control the second term. Since $N\le100A$ and $u\ge1$, the [exponent calculation](Edition/P/Auxiliary/G/GridExpansionNumericalEstimates.lean#L24-L41) gives $2N+8uN+A\le1100uA$. Replacing $3^N$ by $2^{2N}$ and $N-A$ by $N$ therefore bounds the second term by $2^{-A}$ as well.

The second use is to [convert the sum to exponential decay](Edition/P/Auxiliary/G/GridExpansionNumericalEstimates.lean#L42-L48). The sum is at most $2^{-q}$. We have $q\ge4Cn-1\ge3Cn$, so $q\log 2\ge Cn$. This is where the factor $400$ in the hypothesis enters.

## A separate scale estimate in the imported library

The [large-scale lemma](Edition/P/ExplicitBounds/E/ExplicitLargeScaleThreshold.lean#L20-L34) is useful for reading the constants. It is imported with the proof. Its variable $J$ is local to the lemma and should be distinguished from the final cutoff for $c$ in section 1.

Write $K$ for `combinedExponent M n` and $R$ for the remaining terms in `thresholdExponent M n`. The one hypothesis $J\ge3^{K^2+R}$ serves two purposes. Since $\log 3\ge1$, it gives $t=\log J\ge R$ for the required lower bounds, including $t\ge10^{30}$. It also gives $t\ge K^2$, which controls [every power $t^a$ with $a\le K$](Edition/P/ExplicitBounds/E/ExplicitLargeScaleThreshold.lean#L35-L57).

Indeed, for $K>0$ put $x=t/K$. Then $x\ge K$, so $t=Kx\le x^2\le e^x$. Raising to the power $K$ gives $t^K\le e^t=J$. The [power lemma](Edition/P/ExplicitBounds/E/ExponentialPowerBounds.lean#L17-L31) handles $K=0$ separately, and $t\ge1$ lets the same bound cover smaller natural exponents.

## Source commentary

[555tery](https://github.com/555tery) has contributed detailed notes on
[the two inputs to the homogeneous certificate](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/2#issuecomment-7718235876)
and [the contradiction in characteristic $p$](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/3#issuecomment-7718176488).
The corresponding source passages are P.M58921 lines 41–50 and P.M03901 lines 62–83.
P.M03901 lines 85–92 handle either ordering of the two summands.
