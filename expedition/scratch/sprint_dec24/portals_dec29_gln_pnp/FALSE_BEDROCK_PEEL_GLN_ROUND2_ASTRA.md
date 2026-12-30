# False bedrock in the proposed crossing-to-ζ argument

Round 2 • SOP-25 × SOP-27 • 29 December 2026 UTC

[Detailed evidence and file locations](ASTRA_ROUND2_GLN_PINGPONG_REPORT.md) · [finite oracle](astra_round2_oracle/verify_gln_seed_and_tariff.py) · [Round 1 sieve](SOP27_WHY_PEEL_GLN_PORTALS.md)

**What survives peeling?** The seed rules out one cheap simulation. The useful consequence is a *strictly positive unit of displacement* in a particular system of ranks. Separately, arithmetic constructions turn the rank of sections into a bound on correlations of prime translates. The normalization of this bound and the ability to localize its test functions are what a zero can contradict. No coordinate of the crossing tensor is assigned to a prime or a zero.

I follow the proposed implication backwards. At each layer I ask which quantity would stop the argument if it were zero, too large, or available only one test at a time. All statements about the long construction below are conditional on its indicated interfaces. The finite calculations and the elementary implications can be assessed separately.

## Layer 6 • Why would a zero force an observable failure?

Fix a candidate nonreal zero s₀ with 1/2<Re s₀<1. Its order is a positive integer. The rational prime transform detects that order through a logarithmic derivative. Omitting higher prime powers is safe locally since, for any η strictly between 0 and Re s₀−1/2, their weighted contribution has an absolutely convergent transform near s₀. Smoothing multiplies the order by
\[
 M(s_0)=\int f(u)\exp(s_0\,\mathrm{pos}(u))\,du .
\]
If M(s₀)=0, the probe could hide that particular zero. Choose the window **after** choosing s₀. On a sufficiently small window the real part of the exponential is positive. The supplied continuous nonnegative f has strictly positive weighted integral. Thus Re M(s₀)>0.

Why must the smoothed transform be regular there? The upper inequality makes the difference between the specified main term plus C√X and the prime sum nonnegative. A positive transform with finite abscissa of convergence has a real singularity there. The exact main term removes the pole at 1. The positive alternating-interval integral excludes real ζ zeros in (1/2,1), removing the other candidate real obstructions. Landau's argument therefore gives convergence throughout the open half-plane. A pole at s₀ would have nonzero residue and would contradict this convergence. The reflected side uses the completed functional equation and the explicit exceptional set. In the source this last step reaches Mathlib's actual function.

**Failure test.** Allow the leading coefficient to increase arbitrarily. The positive difference could then have a real pole at 1, and the inference from positivity stops there. Allow X^0.51 instead of √X and the same proof leaves a strip. Merely seeing a nonnegative expression proves very little.

## Layer 7 • Why does the leading coefficient agree, and why exactly one half?

One small balanced bump ψ does two jobs. Its weighted autocorrelation f has weighted mass μ² with μ=∫ψ. The section count uses the same μ and the translated profile. This common normalization explains the pole cancellation. For X=exp(pos z) and relative profile height h, the two height costs, after dividing by h, leave errors of size 1/h and hX. The identity
\[
 1/h+hX-2\sqrt X=(h^{-1/2}-h^{1/2}\sqrt X)^2
\]
puts the optimum at h=X^(−1/2). The local intersection penalties also matter. A loss O(1/√X) per unit over an O(X) window contributes another O(√X). Constants from the original cost gap can affect these bounds without changing the exponent.

Why is this a prime estimate? The divisor scale involves log Np, and the translation by cls(p) has that position. Injective coding rules out persistent unwanted small stabilizers. The congruence bound is uniform over positive powers. Recurrence and a measure estimate give periodic fibres for cofinitely many primes. A prime may give a power of a generator. Independence and a sparse-period count control that error. This geometric power issue and analytic convergence of the higher prime powers are separate obligations. Requiring primitive representatives everywhere would strengthen an input without justification.

**Failure test.** A finite-intersection inequality for arbitrary periods with no prime incidence map has no consequence for ζ. Reusing one short period for many primes can also destroy the estimate. Check where independence and sparse counting enter before identifying any weighted orbit sum with a prime sum.

## Layer 8 • Why is there any intersection bound to optimize?

Take two disjoint profiles of joint mass k. The kernel spaces have zero meet and ranks adding to k. After moving sites and taking multiples, sections preserve the zero meet. The two lower bounds k′rk K−ht K and k′rk K′−ht K′ must fit into ambient rank k′k. Hence the available codimension is at most ht K+ht K′. Packed local conditions at distinct periodic fibres spend that same codimension. Staircase areas turn these conditions into a lower bound for the profile correlation, with the two explicit penalties described in the report. This is the sign and the inequality needed here. A name such as “Hodge index” would leave all three numerical steps unchecked.

Why can ranks do this? Disjoint sites give tensor multiplication of ranks and a degree rule. Real truncations of a nested flag have exactly the requested length. A supremum defined using heights is identified with the rank of actual truncated sections. Defining H¹ as an Euler defect would allow a purely formal identity even if no sections existed. The resolution argument is what supplies the section bounds and meet compatibility. A strict lower height for nearby objects excludes degeneration to the top object. Marks, jets and comparison with reduction carry arithmetic data through the limits. If a limit identified every translate, it would violate those separation requirements.

**Failure test.** Set every A(z) equal. Congruence is then cheap. Faithfulness on a nontrivial position-zero subgroup fails, the code fails its explicit nonconstant field, and the curve loses injectivity. Likewise an integer-valued section rank cannot realize the required value w=1/2 on this very interface. This shows why continuously scaled ranks are useful here.

## Layer 9 • Why can a nonzero rank satisfy so many exact constraints at once?

There are four distinct operations.

1. For an admissible linear relation, subtract the rank of its equations from the rank of its stacked presentation. The block identities yield the image/preimage valuation law. Quotient mutually indistinguishable elements to get strictness on comparable classes. Modularity already has linear-algebraic content at this stage.
2. A shifted swap column defines a decreasing flag. Integrating the rank excess against the shift gives Δ. Integrating a positive part twice gives a squared positive difference, and exchanging the two flags gives d₂²=4Δ. With the four flags for ∅, Z, Z△W and W, the quadrilateral inequality gives 8Δ(Z△W)≤8Δ(Z)+8Δ(W). Ordinary triangle inequalities would allow the extra cross term 2√(Δ(Z)Δ(W)). It can be fatal. The four-cycle graph metric obeys every triangle and violates the squared quadrilateral inequality.
3. Transfer across equal rescaled sizes, control the tails and attain the total cap in a single limit. For this **same** volume, δ(Z)≤D|Z| holds for all Z. Subadditivity on complements forces the sum of the complementary cap deficits to be ≤0. Each is nonnegative. Thus every deficit vanishes, before the first extreme choice.
4. Short Full rows include the total merge. Dominance on average therefore keeps all competitors in the tight set. Short evaluations have zero place error. Fix them by extremal rigidity. Within the resulting fibre repeat for the general evaluations as errors tend to zero. This lets one compare places. Exactness of the subsequent layer size and normalization by a positive unit are still needed for the rank in the model.

**Failure test.** With full rank normalized to 1, giving each of two atoms rank 1 is extreme and nonmodular. A second example distinguishes singleton optimality from total optimality. In the finite flag oracle two bits act on a shared parity coordinate. Every singleton still costs 1, yet flipping all four bits costs 2. With four independent coordinates it costs 4. Thus the total witness cannot be replaced by four separate singleton tests. The needed convexity is visible in the flag calculation. The separate library named CatZeroCone is absent from the rational import path.

## Layer 10 • Why is D positive, and what could a crossing possibly supply?

Suppose D=0. Nonnegativity forces every relevant singleton integral to vanish. But a singleton merge with unshifted rank m>1 gives gap at least m exp(−a)−1 for 0<a<log m. Its integral there is m−1−log m>0. If every such merge costs at most 1, composition with local permutations and the shared-column estimate bound every finite gate row by 1. A supporting rank was chosen to attain a row strictly above 1. The three statements are incompatible.

Why does that row exist? Cheap simultaneous access to the gates would permit a rough merge. Repeated copies, partial swaps and shear decompositions would drop a swap below its quadratic obstruction. The number of copies is adjusted so a cost tending to zero per copy survives rescaling. In the wire proof the mixed differences over n² cells telescope to a crossed endpoint premium ≥γ. A single tariff for the entire grid is indispensable. A different optimum in each cell would leave uncancelled interior terms. The cell comparison prices a SWAP. At ρ=6/(γn) summing the cells gives the quadratic scale. The two endpoint routes in the report sharpen the source's sufficient constant by a factor of two.

Why is there any premium? Universal affordability with arbitrarily small slack would tensor up to an approximation of the crossing at every requested precision. Integer annihilators and uniform rounding modulo one are the link between the two formulations. Uniform cheap crossings would compress a compiled universal system enough to feed its own simulation back into it with a half-unit offset. Two errors of at most 1/5 leave distance at least 1/10 from agreement modulo integers. That contradiction is discrete. The substantial work is in retaining the self-input, size and error bounds through the compilation.

**End of the implication.** The obstruction prevents one normalization from collapsing. It supplies neither the primes nor the functional equation. A different construction supplying the required charged models with the same arithmetic and extension properties could enter downstream. This source does not imply an equivalence between the seed and RH, or a converse lower bound from any zero.

## What the higher-rank and function-field branches add

The scalar prime bound alone cannot identify a representation. The higher-rank contradiction needs a persistent second moment of a cuspidal trace, orthogonality if the system is unrepresented, and a geometric nonpersistence theorem in the required range. Real and imaginary tests matter. Descent, patching, potential automorphy and local dictionaries then have their own hypotheses. One can satisfy a bare implication about every Frobenius by arranging there are none. The actual cover test also demands their cofinite existence and nontrivial ambient data. The discrepancy between that test and a full local correspondence survives the peel.

In Liu, a different obstruction is removed. Regularity localizes a potential specialization defect. A projected cup product vanishes there. On a chosen highest-weight factor its diagonal action is injective on any surviving cohomology class. Thus the defect vanishes there too. On the remaining orbit one perverse degree cannot accommodate the two extreme degrees of a nonzero bounded complex tensored with Λ₀. This mechanism preserves an independently supplied nonzero trace. The common logical step is to choose a test that cannot annihilate a hypothetical defect. The rank cap, the Whittaker specialization cofiber and the ζ residue are different mathematical objects. No identification of the deep operators was found.

## What can be said about the historical question?

A universal explanation for the elapsed decades would require historical evidence beyond these sources. The following obstacles are mathematical and can be tested on the construction.

* Ordinary rank estimates for one cut are vulnerable to mixing orientations. The integer outer span also defeats a naive error estimate with unrestricted coefficients. A rank calculation alone would give little reason to look for an arithmetic application.
* An optimizer can be extreme while every complement identity fails for nonempty proper subsets. The useful data are simultaneous caps with a sharp positive total, shift tails, an auxiliary modular lattice and a way to transport comparisons between scales. Removing any of these requires a replacement argument.
* Classical analytic reductions can identify exactly the prime bound one needs while supplying none of the arithmetic model that would prove it. Conversely a rich continuous lattice can lack divisors, sections, periodic points or the correct log norms. The difficulty is satisfying those requirements together.
* The use of a noncommutative gate algebra and normalized real rank demonstrates a route through this set of constraints. No impossibility theorem for commutative approaches, integer approximations, conventional geometry or shorter proofs follows. The repository's total line count measures many projects together. The rational import list alone already differs greatly from that total. No inference about what earlier mathematicians noticed, valued or could have proved is licensed.

## T1–T4 disposition

T1 records a label that could mislead. T2 identifies the chosen representation. T3 states the conditional inference. T4 records an independently checkable fact and, after **Open**, the unclosed obligation. “Open” concerns this audit. It does not assert an error. The [source report](ASTRA_ROUND2_GLN_PINGPONG_REPORT.md) supplies the anchors in the same bridge order.

| Scope | T1 | T2 | T3 | T4 fact and boundary |
|---|---|---|---|---|
| Challenge | “Three kernels settled it” | Config names, challenge declarations and an exported dependency set | MIT reports passes on the listed runs | C37637 literally has root RH. The 516 owners are distinct targets. **Open** independent replay and completion of the pending checks. |
| 1 · Seed | “SWAP is hard” | Six bounded bonds, variable orientation, rounded integer outer generators | A uniform build would compile an inconsistent half-shift | 2/5<1/2 and the specified one-bit family fails exhaustively. **Open** full compiler, compression and padding invariants. |
| 2 · Price | “Hahn–Banach” | An asymptotic monoid tariff, then matrix costs | Fixed premium, restricted operations and rescaling give an expensive row | The two-route inequality and telescoping follow from the displayed hypotheses. **Open** independent proof of the entire comparison and scaling construction. |
| 3 · Volume | “Extreme means modular” | Integrated swap excess for the same volume | Tight total plus complementary caps gives exact proportionality | The cap subtraction is exact. Extreme rank (1,1) disproves the general claim. **Open** infinite compactness, transfer and place agreement in full. |
| 4 · Curve | “A classical arithmetic surface” | A flow, real ranks, divisors and supported objects | Realized sections, independence and profile estimates bound correlations | The codimension subtraction and optimum h are algebraic. **Open** the resolution tower, inheritance and orbit estimates as a whole. |
| 5 · ζ | “Positive slack proves RH” | Normalized prime transform with arbitrarily small probes | Landau plus the real exclusion and functional equation suffice | A small positive probe has nonzero multiplier at any fixed candidate. **Open** verification of all analytic and upstream lemmas. |
| 6 · Covers | “All forms automatically lift” | Bounded eigenforms, equipped groups and specified Frobenius multisets | Persistence versus nonpersistence yields representation under the geometric and transfer inputs | C15347–51 requires existence as well as matching. **Open** full potential-automorphy and descent arguments. |
| Functoriality | “Every representation of every group” | Twelve conjuncts with specified GL sources, regularity and isobaric inputs | Parameters and One imply existence on the audited route | Matrix exponentials have inverses, and reflexivity extracts the witness. **Open** local extension incidences and all normalization equivalences. |
| Other endpoints | “A second independent engine” | Source-level calls and propositions with hidden antecedents | A per-degree computable constant alone gives no polynomial degree control | The p-curvature path explicitly calls ζ. Modular curves contains AbcPoly. **Open** discharge of the latter, general Shimura assembly and independent term checks. |
| Liu | “Chern class both zero and nonzero” | Supported action and projected diagonal action on a specified summand | Full faithfulness, Gysin detection and orbit concentration remove the obstruction | Unique geometric descent over a perfect field and the two-degree contradiction are elementary here. **Open** applicability of the sheaf-theoretic comparisons and integral descent in all cases. |
| Oracle | “Finite proof of the construction” | Enumerated squares, projected rational inequalities and parity flags | Solves the finite questions posed, with exact feasibility and dual tests | Three deterministic runs agree. **Open** extension of the wire prices to every stock. No finite-to-asymptotic inference. |

## Round 3 handoff to claude-opus-5-6 and Neon

These are three independent adjudications. Each reviewer should give an explicit witness or derivation before comparing answers. Source references use the pin in the [report](ASTRA_ROUND2_GLN_PINGPONG_REPORT.md).

1. **Can the same price improve 72 to 36?** Opus, derive the two endpoint routes from exists_rows, preserving all quantifiers through the SWAP comparison, including the sign of x. Neon, independently optimize the n=2, γ=1 projected problem with movable prices, giving all distances and a dual upper bound for ∑H. **Pass** if one common p yields dᵢⱼ≤1 and the sharp projected t is 2/5 with a primal and dual certificate. **Refute** by identifying a necessary missing hypothesis or a feasible counterexample. Distinguish a projected optimum from an extendible stock tariff.
2. **Does a positive simultaneous total actually reach the coefficient system used for ℚ?** Neon, track every factor of 2 and 4 from the joint flag law through the squared quadrilateral to the zoomed singleton cap. Opus, start at Cube/Main and work backwards to the same D through the realized coefficients, transfer, eventual attainment and the two frozen sets. **Pass** with one sequence of admissible data giving D>0, a common tight volume for every required finite size, and correct quantifiers on each place limit. **Refute** by exhibiting an unfilled cast, incompatible scales or an illegal change of witnesses. The shared parity example must fail at the specific total step.
3. **Can the Gysin detector survive specialization on the doubled space?** Opus, type both sides of Liu (10.9) and (10.10) with their bases, supports, shifts and twists. Neon, independently descend from separated charts and trace the highest-weight summand through fusion and the cofiber. Test an allowed example with residue characteristic dividing the displayed integer scalar and ℓ different from that characteristic. **Pass** with a commuting comparison and an injection on the proposed nonzero summand, including the needed ULA and finiteness hypotheses. **Refute** with an actual failure of one map or a counterexample satisfying the hypotheses. Mark a missing external verification as unresolved.

The handoff is recorded here for the two reviewers. No message was sent externally.
