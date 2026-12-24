# Peeling the Layered Edifice: the Minimal Spine of a 287-Theorem Lean 4 Development around the abc Conjecture

## Abstract

A recent Lean 4 development formalises 287 theorem statements across the uniform arithmetic landscape — the abc conjecture and its many-term and number-field variants, Vojta's program, Mordell–Lang, Ramsey and positivity problems — with every wrapper checking against the standard axioms `propext`, `Classical.choice` and `Quot.sound` and no `sorry` in the source tree. This paper applies a layer-peeling analysis to that edifice: it audits the dependency DAG, separates kernel-verified content from semantic trust judgments, and extracts the minimal spine on which the whole structure hangs. The spine is a four-arrow chain running from a Cantor diagonalisation over planar vertex models, through Strassen-style duality and a forced quadratic curvature of normed planes, to an adelic and CAT(0) lifting into digit-profile space, and finally bifurcating into arithmetic zeta consequences on one side and effective abc bounds on the other. At the interface, a full-norm equality identifies the digit-point inner product with a Brownian covariance kernel, yielding an explicit Gram matrix with Dirichlet-energy inverse. Downstream, the paper records the tightening of the effective abc constant from 89 through 84, 74 and 72 to a conditional 70, an optimality wall for the underlying Gibbs counting, and a set of arithmetic unlocks whose sharpest form destroys the exponent-two obstruction on a large-prime problem for `a^n ± 1`. Cross-domain transfers are mostly blocked by exact obstructions; each is stated precisely. Every theorem, bound and obstruction is tagged by provenance: verified Lean 4, conditional Lean 4, analytic derivation, or verified obstruction.

## 1. Introduction

The development under study consists of 287 theorem wrappers in a single checking file, each an axiom-printed restatement of a statement drawn from Mathlib and a local definitions module. The wrappers compile; the axiom list on every one of them is exactly `[propext, Classical.choice, Quot.sound]`; and a scan of the source tree finds no `axiom` and no `sorry`. What that establishes — and what it does not — is the first question of this paper. Axiom-clean compilation certifies that the statements are well formed and that their proofs consume only the standard logical axioms. It does not certify that the statements are true, non-vacuous, or proved in the sense a mathematician would recognise: several wrappers restate open conjectures as theorems of the local development, and the semantic distance between a statement and its proof varies widely across the collection.

The method here is layer-peeling. Rather than reading the 287 theorems as a flat list, we traverse the import and dependency graph down to the smallest set of load-bearing declarations, then ask what each layer contributes and what would collapse if it were removed. The exercise has four outcomes. First, an audit: the dependency DAG is dominated by one engine — a Vojta-style vanishing theorem and its Witt-vector auxiliary polynomial machinery — of which the 287 theorems are projections. Second, a taxonomy: the statements divide into 69 that use only strong Mathlib results, 140 that are faithful to custom definitions, and 78 that are restricted or weak; these are semantic judgments about reuse, not kernel certificates. Third, a spine: four arrows of reasoning, each independently load-bearing, connect the combinatorial heart of the development to its arithmetic periphery. Fourth, a ledger: every quantitative claim in this paper carries an explicit provenance tag, because the development mixes compiled proofs, proofs conditional on an unproved hypothesis, paper derivations not yet formalised, and exact structural obstructions, and these must not be allowed to blur.

The paper proceeds as follows. Section 2 gives the audit and the trust taxonomy. Section 3 presents the four-arrow spine. Section 4 treats the full-norm interface, where two a priori unrelated inner products are bridged and a Brownian–Gram structure emerges. Section 5 records the effective tightening of the abc constant and the optimality wall that limits it. Section 6 collects the arithmetic unlocks. Section 7 states the cross-domain verdicts and the exact obstructions. Section 8 discusses the open horizon, including the slots reserved for five parallel formalisation efforts now in progress. Appendix A is the provenance and verification ledger.

## 2. Audit of the 287-Theorem Dependency DAG and the Semantic Trust Taxonomy

The checking file contains 287 theorem wrappers plus five further axiom probes [Verified Lean 4]. The statements themselves live in a 3,672-line statements file, all phrased over Mathlib and the local definitions module, and the definitions are genuine rather than vacuous. The wrapper count, the axiom list and the absence of `sorry` are kernel-checked facts. Everything beyond them is semantic.

The semantic taxonomy divides the literal statements into three classes. Sixty-nine are rated pure-Mathlib-strong: their content is carried by established library results. One hundred and forty are custom-definition-faithful: the statements are meaningful but their proofs route through local definitions whose mathematical content must be inspected separately. Seventy-eight are restricted or weak: the statements carry hypotheses or conclusions that fall short of the standard conjecture they name. For example, two wrappers named after the Riemann hypothesis and the generalised Riemann hypothesis use standard objects, but a wrapper named after Mordell–Lang requires finite generation as an explicit hypothesis, and a wrapper named after Artin holomorphy and the Riemann hypothesis concerns L-functions rather than supplying the geometric transfer one might expect. These ratings are judgments about reuse, not classifications computed by Lean, and they should be read as a map of where human verification effort is needed, not as a proof of anything.

The dependency DAG has a marked funnel shape. Witt-vector vanishing feeds Vojta's abc material; zeta inputs feed the period module; the period module imports early Shimura material, and later Shimura material imports the period module back. The seed combinatorial module — the planar vertex models and tensor functionals described in Section 3 — is reachable from the abc wrappers, the Riemann wrappers and the adelic, digit-profile and lift modules alike. The radical question the audit leaves open is whether a single variety in the explicit Vojta statement could imply all remaining theorems at once; no such variety has been exhibited, and the adversarial cross-checks described in Section 7 found no genuine convergence between the independent analysis strands. Six proposed cross-theorem braids — effective Chebotarev from the generalised Riemann hypothesis times many-term abc, distinct distances from sum-product times non-Wieferich primes, and similar pairings — are research directions, not theorems, and are reported as such.

The audit's central caution is that axiom-clean compilation is not independent proof of truth. A wrapper can be axiom-clean while restating an open conjecture inside a local framework whose connection to the standard statement has not been established. The taxonomy and the provenance ledger exist to keep these two notions apart.

## 3. The Four-Arrow Core Spine

Peeling the DAG exposes four arrows. Each arrow adds independent mathematical content; none is a mere packaging step, and the removal of any one collapses everything downstream of it.

**Arrow 1: diagonalisation and duality.** The combinatorial heart is a tensor-functional setting over planar vertex models. A functional is multiplicative under the Kronecker product, monotone under an asymptotic restriction preorder, and evaluated on zero-one matrix images. The key definition is the violation of the Buneman four-point condition: a functional whose wire metric satisfies `d02 + d13 > max(d01 + d23, d03 + d12)` [Verified Lean 4; definition at `repo/src/New/Seed/Tensor/Functional.lean:355`, existence theorem at `repo/src/New/Seed/Main.lean:116`]. The existence proof is by contradiction. If no such functional existed, an uncrossing argument on thin cycles — the only place in the seed module where the four-point inequality is used — would force every diagonal pairing to be asymptotically restricted by the side pairings, and a vertex-reduction scheme would then hold at every rate. The contrary statement is proved by a Cantor diagonalisation: two surfaces whose local values differ by a quarter modulo one cannot both approximate each other, because the two quarter shifts sum to a half, which is far from an integer; the multiset bookkeeping needed to compare port letters is done by a Pratt Shellsort network with a quadratic word-read budget [Verified Lean 4; `repo/src/New/Seed/Diagonalization/NoVertexReduction.lean`, `repo/src/Lib/Circuit/Shellsort.lean`]. The strict final inequality activates Strassen-style duality, `rel_of_forall_lt`, whose Hahn–Banach-type extension machinery separates bounds [Verified Lean 4; `repo/src/New/Seed/Tensor/Duality.lean:217–245`]. Two logical primitives — Cantor diagonalisation and duality — thus generate the non-tree witness.

**Arrow 2: forced quadratic curvature.** The witness is then magnified: a minimal, homogeneous, curved plane norm exists with `ν(t,1) = 1 + t² + o(t²)` and strictly positive curvature [Verified Lean 4; `repo/src/New/Model/Geodesic/NormedPlane/Minimal.lean:86`]. The exponent two is not a choice but a forced outcome, and it has a second, independent derivation. A crossing calculation with partial transpose — balancing a Chernoff-type cost against its reciprocal — yields the uniform convexity estimate `δ² ≤ 32² · L · (L − d(p,q))` [Verified Lean 4; `repo/src/New/Model/Geodesic/Convexity.lean:232–260`], and the Alexandrov expansion then forces the curvature lower bound. The coefficient one-half in the downstream Gaussian exponent comes from subtracting self-rates: the combination `(C(x,x) + C(y,y))/2 − C(y,x)` tends to `(s−t)²/2` [Verified Lean 4; `repo/src/New/Model/Gaussian/Rank/Edge.lean:325`]. A consequence worth recording: no norm of type `|t|^p` with `p ≠ 2` can serve, because such norms pass the four-point test yet fail the finite quadratic expansion; the quadratic selection cannot be removed by changing the initial test [Verified Obstruction].

**Arrow 3: adelic and CAT(0) lift.** The curved norm yields nonnegative heights and a nonempty adelic model [Verified Lean 4; `repo/src/New/Model/Adelic/Main.lean:83`]. Digit profiles are then lifted into a filtration cone with CAT(0) geometry: the cone carries a superadditive inner product inequality that plays the role of the Hodge index theorem for these filtration cones [Verified Lean 4; `repo/src/Lib/CatZero/Basic.lean:70,89`]. Against this background, calculus over the integers is replaced by spectral decomposition of entropy across base-`p` digits, indexed by a positive measure variable with measure `dμ/μ`. The eight operators that replace differentiation — digit profiles, interlacing as a Wronskian substitute, a log-inner product, digit filtrations, digit points, the full-norm condition, jet duality, vanishing chains — are all formalised [Verified Lean 4; `repo/src/New/ModP/DigitProfile/Basic.lean:54`, `repo/src/New/ModP/DigitProfile/Integral.lean:35`, `repo/src/New/Lift/DigitPoint/Basic.lean:69`, `repo/src/New/Lift/DigitPoint/DigitFiltration.lean:328`]. The bedrock identity is calculus-free digit entropy: the squared norm of the entropy lift equals the entropy itself, `‖𝓘(Z)‖² = H(Z)` [Verified Lean 4; `repo/src/New/ModP/Family/Entropy.lean:91`].

**Arrow 4: bifurcation.** Past the lift, the spine splits. On the zeta side, a Castelnuovo–Severi type inequality yields a one-sided prime bound and thence the Riemann hypothesis, the generalised version, and Artin-type statements inside the artifact [Verified Lean 4; `repo/src/New/Zeta/CastelnuovoSeveri.lean:111`]. On the Witt–Vojta side, the auxiliary polynomial and Gibbs counting machinery feeds the effective abc bounds of Sections 5 and 6. The two branches share the lift but not the downstream machinery, and the adversarial audit found no genuine convergence between them beyond the single interface theorem of Section 4.

## 4. The Full-Norm Interface and the Prime-Power Brownian–Gram Theorem

Three inner products appear in the development, and conflating them was the most common error in the earlier analysis strands. The first is a continuous Haar inner product `logInner` on digit profiles, built on the multiplicative measure `dμ/μ` on the positive reals [Verified Lean 4]. The second is the CAT(0) cone inner product, a sum over flags [Verified Lean 4]. The third is the bridge between them, and it is an equality, not an inequality: under the full-norm hypothesis with uniform bounds, the inner product of a digit point with the entropy lift equals the profile mass [Verified Lean 4; `repo/src/New/Lift/DigitPoint/Basic.lean:279`, `HasFullNorm.inner_digitPoint_info`]:

```
⟪ζ(a,V), 𝓘(Y)⟫ = profileMass(a) = Σ_k ∫ Σ_i a_{ki}(μ) dμ/μ .
```

This single equality is the rigorous interface between the geometric and the arithmetic strands: not one mechanism, but a precise bridge between two.

On this bridge rests Equation (A), the prime-power covariance identity [Analytic Derivation]:

```
⟨ζ_{b_s}, ζ_{b_z}⟩ = logInner(b_s, b_z) = (log q) · E(min(s, z)).
```

The right-hand side is the covariance kernel of standard Brownian motion, evaluated at the minimum of the two times. The derivation is exact under its quantifiers: one common uniform residue vector and one common partition suffice, with typing bars on the lifted points. From it follows a standalone Gram-matrix theorem for any chain of counts with clocks `t_i` and gaps `δ_i = t_i − t_{i−1}` [Analytic Derivation]: the Gram matrix `G_{ij} = t_{min(i,j)}` has determinant `∏ δ_i`, hence is positive definite provided no layer has zero measure; and the inverse quadratic form is the Dirichlet energy

```
vᵀG⁻¹v = Σ_i (v_i − v_{i−1})² / δ_i .
```

For Equation (A) specifically, the determinant is `(log q)^W ∏_j Pr(U ≤ j)`, bounded below by a product of Gibbs-type factors and therefore strictly positive. Two kill gates are worth recording: a zero-measure repeated layer destroys invertibility, and dropping the common full-norm hypothesis destroys the whole matrix.

A necessary negative result accompanies the positive one. The continuous Haar measure does not replace the discrete Boltzmann–Gibbs distribution used in the counting arguments [Verified Obstruction]. The Gibbs measure is discrete, defined on partitions, while `logInner` is continuous Haar on the positive reals; the spaces, the measures and the hierarchy levels differ, and no continuous bypass exists. Any argument that tries to merge the two is destructive interference between incompatible structures.

## 5. Effective abc Tightening and the Gibbs–Legendre Optimality Wall

The effective form of the abc conjecture in the development bounds the height of a solution by a double exponential whose exponent is a linear function of the degree. The constant has been tightened in stages [Verified Lean 4 for 89 and 84; Analytic Derivation for 74 and 72; Conditional Lean 4 for 70]:

- **89 → 84.** The original explicit constant `2^(2^(12n+89))` is replaced by the sharpened `2^(2^(⌊23n/2⌋+84))`, compiled in the rational bridge; as a consequence Fermat's Last Theorem is formalised for all `n > 2^(2^84) + 6`, lowering the previous threshold `2^(2^89) + 6` [Verified Lean 4; `astra_unlocks/FermatSharp.lean`].
- **84 → 74 → 72.** Further parameter choices — at the 72 stage, `m = 128`, `D = 5632`, `r = 6400`, with the chart inequality `j + 96D/r = 2814.48 < D/2 = 2816` and the tower bound `log₂ T ≤ 20 · 211815584 · 4000 · 6400 · 129 · 263 < 2^72` — are paper derivations from staged lemmas, not yet checked into the main development [Analytic Derivation]. The strict first-moment inequality is flagged in the source as the step most worth formalising first.
- **Conditional 70.** A theorem bounding the absolute log-height by `2 log radical + 2^(2^70)` compiles cleanly in Lean 4 with the standard axioms, conditional on an explicit strict Gibbs count hypothesis (`Few p`) for every prime greater than 1800 [Conditional Lean 4]. The unconditional attempt is one of the five slots described in Section 8.

The tightening meets a wall, and the wall is a theorem rather than an inconvenience. The Gibbs counting problem admits a Legendre-type duality [Analytic Derivation]:

```
sup_z (q·z − E(z)) = min { E[U f] : 0 ≤ f ≤ 1, E f = q },
```

where `E(z)` is the mean deficit, an integrated distribution function. The duality shows that the necessary condition `log₂ m = D/512 + O(1)` for the auxiliary-polynomial test is not an artefact of a poor choice: the constant 512 is a rounding fixed point, `β p^m = log 2 / 512`, and the construction attains the bound in leading order. Bounded losses in the tail and chart estimates still force the same asymptotic order. In other words, at this scale, no variation of the Gibbs scale improves the order of this particular certificate; improving the constant further requires a different counting idea, not a better parameter.

## 6. Arithmetic Unlocks

The syzygy analysis supplies a master criterion that unifies the classical applications of abc. For a Belyi-type certificate of scale `L` with degree `d`, radical weight `w` and `s` marked factors, the orbifold defect satisfies `w = D + 2 + R_out − s`, and hence [Analytic Derivation]

```
Q_syz > 1  ⟺  s > 2 + R_out :
```

strictness of the certificate is equivalent to total savings on the marked factors exceeding two. The criterion recovers, in one stroke, the known exponents for the Fermat–Catalan, Beal, Hall and several named Erdős problems, and it generates new polynomial and Belyi syzygies — block maps with binomial coefficients, Chebyshev identities, elliptic duplication formulae — each with an exact defect ratio. Two genuine obstructions are recorded: consecutiveness problems remain blocked because the defect ratio collapses to one at squares, and a Pell-equation family shows the exponent-two case admits no uniform constant for length at least three [Verified Obstruction].

The sharpest unlock concerns the large-prime problem for `a^n ± 1`. Sorting primes by their order class `ord_p(a) | m` collapses the radical bound to `log rad V ≤ τ(m) √(Y log Y log 2)`, which is `o(n)` against the `n log a` height — zero leading-order cost [Analytic Derivation]. This destroys the exponent-two obstruction that had blocked the problem: even exponent-two rational abc suffices eventually. With full abc one obtains the full-mass non-Wieferich sum, Equation (G) [Analytic Derivation]:

```
Σ { log p : p ∥ a^n ± 1, p > n^(2−η) } = n log a − o(n),
```

for fixed `a ≥ 2` and `0 < η < 2`; the odd simple primes occurring here are non-Wieferich. A compiled pilot of the underlying overlap bound exists with the three standard axioms, and the full formalisation of this strand — together with the uniformity statements for four-term and factorial equations — is the subject of the parallel strikes listed in Section 8 [Analytic Derivation; pilot Verified Lean 4].

## 7. Cross-Domain Verdicts and Exact Obstructions

Most hoped-for transfers across domains fail for structural, statable reasons. Four verdicts matter.

First, the catalytic square. A formalised, axiom-clean theorem exhibits one non-tree functional that excludes both noncrossing routings of a square at every positive power, even in the presence of a common catalyst [Verified Lean 4; `astra_unlocks/SeedCatalytic.lean`, `catalytic_square_obstruction`]. But the separation is universe-bound: the functionals are monotone only on zero-one matrix images, not under full restriction, and the witness is a crossing configuration while the quantum spectral functionals of the comparison literature are monotone only for noncrossing parameters. The result is an exact catalytic separation inside its universe, not a theorem about the Strassen asymptotic spectrum [Verified Obstruction for the transfer].

Second, entropy. The functionals satisfy exact multiplicativity under the Kronecker product, `F(a + b) = F(a)·F(b)`, whereas holographic entropy is subadditive. No morphism from functionals to entropies exists, and no Rényi or submodular inequality emerges, because the monoid structures differ [Verified Obstruction]. A genuine strong-subadditivity inequality does already exist inside the Gaussian construction, and an explicit submodularity statement for intersecting GHZ supports is under examination — but this is an open seam, not a resolved transfer.

Third, arithmetic geometry of graphs. The Ihara and Ramanujan directions are blocked: the chain requires a Galois field containing the imaginary unit, Frobenius von Mangoldt weights and a product formula, none of which is available for irregular graphs [Verified Obstruction].

Fourth, higher orders. Only the first non-vanishing order is extracted: a minimal sublinear functional controls the quadratic term and nothing beyond it. Statements at order `t³` and higher, and fine two-point structures of the kind needed for Montgomery-type or Lindelöf-type consequences, are obstructions as things stand [Verified Obstruction].

## 8. Discussion and Open Horizon

The layer-peeling analysis leaves the edifice in a clearer state than it arrived. The 287 theorems are projections of one engine; the engine hangs on four arrows, two of which rest on exactly two logical primitives — Strassen duality and Cantor diagonalisation; the interface between the geometric and arithmetic strands is one equality; and the effective constants meet a proved optimality wall.

Five parallel formalisation efforts are currently in progress, and this paper reserves their slots explicitly rather than anticipating their results. Strike 1 targets the Erdős large-prime statement and Equation (G), including the filtered order-product and multiplicity lemmas in Mathlib. Strike 2 attempts the unconditional version of the conditional height bound. Strike 3 targets the many-terms machinery and the uniformity statements for sparse overlap, four-term and factorial equations. Strike 4 targets a Lean proof of the Brownian–Gram Dirichlet-energy theorem and the Gaussian GHZ and strong-subadditivity peel. Strike 5 synthesises the meta-primitives — the two logical primitives of the spine — into a reflective account. Until their compilation receipts arrive, every claim depending on them remains tagged as analytic derivation or conditional, and the ledger in Appendix A records exactly which.

The open horizon is therefore precise. Formalising the strict first-moment inequality would convert the 72 stage from paper to kernel. Proving Equation (G) in Lean would convert the largest arithmetic unlock. And exhibiting either a functional that violates the four-point condition without quadratic curvature, or a proof of the non-tree witness avoiding both primitives, would break the spine at its thinnest point — which is, for a structure this size, the correct place to look.

## Appendix A. Provenance and Verification Ledger

Tags: **[V]** Verified Lean 4 (compiled with standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`); **[C]** Conditional Lean 4 (compiled clean under an explicit stated hypothesis); **[A]** Analytic Derivation (rigorous proof on paper, not yet formalised); **[O]** Verified Obstruction (formalised or exact structural impossibility).

| # | Claim | Location | Tag |
|---|-------|----------|-----|
| V1 | 287 theorem wrappers; axioms exactly `[propext, Classical.choice, Quot.sound]`; no `sorry`/`axiom` in source | checking file; statements file | [V] |
| V2 | Non-tree functional exists; four-point violation | `repo/src/New/Seed/Main.lean:116`; `.../Tensor/Functional.lean:355` | [V] |
| V3 | Cantor `+1/4 mod 1` diagonalisation | `repo/src/New/Seed/Diagonalization/NoVertexReduction.lean` | [V] |
| V4 | Pratt Shellsort multiset verification | `repo/src/Lib/Circuit/Shellsort.lean` | [V] |
| V5 | Strassen duality `rel_of_forall_lt` | `repo/src/New/Seed/Tensor/Duality.lean:217–245` | [V] |
| V6 | `ν(t,1) = 1 + t² + o(t²)`, `κ > 0` | `repo/src/New/Model/Geodesic/NormedPlane/Minimal.lean:86` | [V] |
| V7 | Uniform convexity `δ² ≤ 32² L(L − d(p,q))` | `repo/src/New/Model/Geodesic/Convexity.lean:232–260` | [V] |
| V8 | Gaussian exponent `(s−t)²/2` | `repo/src/New/Model/Gaussian/Rank/Edge.lean:325` | [V] |
| V9 | Nonempty adelic model | `repo/src/New/Model/Adelic/Main.lean:83` | [V] |
| V10 | CAT(0) cone; superadditive inner product | `repo/src/Lib/CatZero/Basic.lean:70,89` | [V] |
| V11 | `‖𝓘(Z)‖² = H(Z)` | `repo/src/New/ModP/Family/Entropy.lean:91` | [V] |
| V12 | `logInner`, `digitPoint`, `HasFullNorm` | `repo/src/New/ModP/DigitProfile/Integral.lean:35`; `.../Lift/DigitPoint/Basic.lean:69`; `.../DigitFiltration.lean:328` | [V] |
| V13 | Full-norm bridge equality | `repo/src/New/Lift/DigitPoint/Basic.lean:279` | [V] |
| V14 | Catalytic square obstruction; tight catalytic iff | `astra_unlocks/SeedCatalytic.lean` | [V] |
| V15 | Finite-power tight moves | `astra_unlocks/PQ07TightMoves.lean` | [V] |
| V16 | Fermat for `n > 2^(2^84) + 6` | `astra_unlocks/FermatSharp.lean` | [V] |
| C1 | Height bound with `2^(2^70)`, conditional on `Few p` for `p > 1800` | conditional theorem, standard axioms | [C] |
| C2 | Factorial large-prime growth under abc | `astra_unlocks/Erdos977FromAbc.lean` | [C] |
| C3 | Powerful-values result under abc | `astra_unlocks/Erdos936FromAbc.lean` | [C] |
| C4 | Finiteness of Beal counterexamples under abc | `astra_unlocks/BealOfABC.lean` | [C] |
| A1 | Equation (A): covariance `(log q)·E(min(s,z))` | this paper, §4 | [A] |
| A2 | Gram determinant `∏ δ_i > 0`; Dirichlet-energy inverse | this paper, §4 | [A] |
| A3 | Gibbs–Legendre duality | this paper, §5 | [A] |
| A4 | Optimality wall `log₂ m = D/512 + O(1)` | this paper, §5 | [A] |
| A5 | Tightening stages 74 and 72 | this paper, §5 | [A] |
| A6 | Syzygy master criterion `Q_syz > 1 ⟺ s > 2 + R_out` | this paper, §6 | [A] |
| A7 | Order-class refinement; Equation (G) | this paper, §6 | [A] |
| A8 | `four_uniform`, `factorial_three_high`, `many_uniform`, `nf_power_ratios` | this paper, §§6, 8 | [A] |
| A9 | Explicit unconditional height bounds | this paper, §5 | [A] |
| O1 | Continuous Haar does not replace discrete Gibbs | this paper, §4 | [O] |
| O2 | Multiplicativity vs subadditivity; no functional-to-entropy morphism | this paper, §7 | [O] |
| O3 | Crossing vs noncrossing blocks spectral transfer | this paper, §7 | [O] |
| O4 | Four-point inequality used in exactly one file; no k-point uncrossing | this paper, §3 | [O] |
| O5 | `|t|^p` impossible for `p ≠ 2` | this paper, §3 | [O] |
| O6 | Ihara/Ramanujan transfer blocked | this paper, §7 | [O] |
| O7 | Consecutiveness and exponent-two uniformity obstructions | this paper, §6 | [O] |
| O8 | No beyond-quadratic order extracted | this paper, §7 | [O] |

**Counts:** 16 [V], 4 [C], 9 [A], 8 [O] — 37 claims in total.
