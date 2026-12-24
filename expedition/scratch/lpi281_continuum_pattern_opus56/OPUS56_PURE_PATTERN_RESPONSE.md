# Guiding a Multi-Scale Medium Beyond Pairwise Jamming

## 0. Reading the Fingerprint Before Proposing Moves

The four behaviors are not four independent facts. They form a single numerical fingerprint, and the fingerprint carries more information than the prose around it.

Three numbers recur. First, a **three**: collective relief first appears at depth 3, and the viable space first expands exponentially at `m >= 3`. Second, a **four**: the collective rescue ceiling is exactly one quarter of the per-stratum budget. Third, a **threshold grain**: resonant modes survive strictly inside the intrinsic discretization and die exactly one step outside it.

Note that at the threshold depth `m = 3` the medium has exactly four strata (`0, 1, 2, 3`). So the ceiling `1/4` is numerically indistinguishable from `1/(m+1)` evaluated at the first depth where collective relief exists. This is the single most diagnostic ambiguity in the whole specification, and every move below is designed to be tested against it. If the ceiling is `1/(m+1)`, the relief mechanism is a *global redistribution* across the entire stack, and the apparent block structure is an illusion of looking at the smallest case. If the ceiling stays pinned at `1/4` as `m` grows to 4, 5, 6, then the relief is *block-local*, the block has intrinsic width, and the medium has a native period that the imposed slicing does not respect.

I will call this the **pinning test**. It costs one measurement at `m = 4` and it discriminates between roughly half the moves below. Nothing else in this document is as cheap.

A second cross-cutting observation. Behavior 2 says pairwise gluing succeeds under one observer and jams under the family. That is the exact signature of a cochain that is locally a coboundary and globally not: a cancellation that exists per observer but whose observer-to-observer comparison fails to close. Behavior 2 is therefore a statement about a *cocycle*, not about a budget. Any move that treats it as a budget problem will reproduce it.

---

## Move 1: Commutator Re-Stratification (Let the Medium Declare Its Own Levels)

**(a) Hidden assumption dropped.**
That the `m + 1` imposed strata are the medium's actual levels. Every one of Behaviors 1 through 4 is stated relative to a slicing that arrived from outside. The budget is enforced "stratum-by-stratum," the gluing is "two-stratum" and then "three-stratum," the spillover is "coarse-to-fine" in the imposed index. The slicing is treated as given geometry when it is in fact a chart.

**(b) New guiding medium or invariant.**
Replace the imposed index with the **commutation defect spectrum**. Form the defect operator `D = C ∘ E - E ∘ C`, where `C` is coarse-graining and `E` is the system's own evolution. `D` is not a scalar; it has a spectral decomposition, and its near-kernel is a distinguished subspace. Define the emergent strata as the spectral bands of `D`, ordered by defect magnitude. A real level of organization is a band where `||D||` is small; the gaps between bands are the medium's own grain.

Concretely: one does not pick levels and then measure defect. One measures defect first, finds its band structure, and *defines* levels as bands. The imposed index becomes a coordinate on the emergent band, not a label of it.

The hypothesis this move makes falsifiable is that the emergent band width is 3 imposed strata. Three distinct behaviors point at three: the depth at which collective compensation appears, the depth at which exponential room opens, and the arity of the compensation itself. A native block of width 3 would explain all three at once, and would reclassify "three-stratum collective compensation" as the *identity relation within a single native level*, which is why it is the first arity that works.

**(c) How it escapes the jamming anatomy.**
Behavior 1 is reindexed: if the native block is width `b`, then per-stratum clipping across `m + 1` imposed strata is overconstraining the system by roughly a factor of `b`, and the margin shrinks with depth because `b - 1` of every `b` constraints are redundant artifacts of chart choice. Behavior 2 dissolves: pairwise two-stratum gluing jams under the observer family because two imposed strata are a *fragment* of one native level, and a fragment has no invariant content to glue with. You cannot glue half a thing to half a thing equivariantly. Behavior 4 becomes an expected consequence rather than a surprise: releasing the fine-stratum constraint releases the redundant two thirds of the clipping, and the room that opens is exponential because the redundancy is multiplicative in depth.

**(d) Sharp falsifier.**
Run the pinning test. If the native block has width 3, the collective relief ceiling must remain exactly `1/4` at `m = 4, 5, 6`, and exponential expansion in Behavior 4 must appear in steps at `m >= 3`, `m >= 6`, `m >= 9`, not continuously. If instead the ceiling slides to `1/5` at `m = 4`, there is no native block, the relief is a global redistribution, and this move is dead on the first measurement. Second falsifier: compute the band structure of `D` directly. If the defect spectrum is gapless, or if its gaps fall at imposed-stratum boundaries, then the imposed slicing was already the right one and there is nothing to re-stratify.

---

## Move 2: Anchor Asymmetry, Free Generation, and Subtractive Closure

**(a) Hidden assumption dropped.**
That Anchor A and Anchor B are two constraints of the same type, to be satisfied simultaneously by intersection. The medium itself is explicitly directed: spillover runs coarse to fine, A to B, with asymmetric cascade. Treating the endpoints symmetrically imports a symmetry the dynamics does not have, and simultaneous intersection of two conditions in a space whose dimension is clipped per stratum is precisely the arithmetic that makes margin shrink with depth.

**(b) New guiding medium or invariant.**
Replace intersection with an **adjunction**. Let `F` be a left adjoint that freely generates configurations from Anchor A into a deliberately *overcomplete* ambient medium, with no per-stratum budget at all. Let `G` be the right adjoint that restricts to configurations compatible with Anchor B. The solution set is not `A ∩ B`; it is the set of objects on which the counit `FG → id` is an isomorphism, that is, the coalgebras of the induced comonad `FG`.

This changes the order of operations in a way that matters. Generation is additive and unconstrained; it builds a medium wider than the answer. Anchor B then acts **subtractively**: it is not a wall to be met but a selection principle that annihilates everything not stationary under the round trip. The directed spillover is not an obstacle in this picture; it is the comonad's comultiplication, the very structure that makes the cofree construction coherent across strata.

**(c) How it escapes the jamming anatomy.**
Behavior 1 is attacked at its root: the margin shrinks because two constraints are being satisfied inside a budget that is clipped before generation. Here nothing is clipped before generation, and the budget reappears only as the rank of the counit, which is a single global quantity rather than `m + 1` local ones. Behavior 4 is the evidence that this is viable: the medium demonstrably has exponential room once the fine-stratum constraint is lifted, which is exactly the statement that `F` has large image. The move takes that room seriously rather than treating it as a curiosity. Behavior 2's pairwise jam is bypassed rather than solved: there is no gluing step, because global configurations are never assembled from local ones.

**(d) Sharp falsifier.**
Check idempotence of the round trip. Compute `||FGFG - FG||` as a function of depth. If the comonad is idempotent-up-to-bounded-defect, the fixed points form a genuine medium and the move holds. If the counit defect grows with `m` at the *same geometric ratio* as the pairwise grouping envelope in Behavior 2, then the adjunction has merely re-encoded the jam in dual clothing and bought nothing. Second falsifier, sharper and cheaper: verify that `G` is genuinely right adjoint and not merely a projection. If Anchor B fails to preserve limits, there is no adjunction, the "subtractive selection" is an uncontrolled projection, and the carved set can be empty for reasons invisible to the construction.

---

## Move 3: Equivariant Sections Instead of Invariant Points

**(a) Hidden assumption dropped.**
That compatibility with the observer family `M_obs` means producing one configuration fixed by all of `M_obs`. This is the assumption that converts a rich orbit problem into a thin intersection problem, and it is the direct cause of Behavior 2's jam: the second perspective breaks the first's cancellation precisely because a single object is being asked to be simultaneously fixed.

**(b) New guiding medium or invariant.**
Work in the **descent category** over `M_obs` rather than in the invariant subspace. Do not seek a point fixed by the family; seek a *section* of the bundle whose fiber over each observer is that observer's own locally valid configuration, together with transition data between observers. Require only that the Anchor-A-to-Anchor-B relation be equivariant, not that the configuration be invariant.

The payoff is that the failure becomes a computable class instead of a dead end. Pairwise cancellation that works per observer is a 1-cochain `c` on `M_obs` valued in the gauge groupoid of the stratum pair. Its failure to extend across the family is `δc`, a 2-cocycle. The three-stratum collective compensation is then recognizable as a trivialization of `δc` at the next level, which is to say the fix is **gerbe-level, not bundle-level**: it cannot be achieved by adjusting one configuration, only by adjusting the comparison between comparisons. That is structurally why arity 2 fails and arity 3 succeeds, and it predicts the ceiling is an index of the trivializing lattice rather than a resource limit.

**(c) How it escapes the jamming anatomy.**
Behavior 2 stops being a wall and becomes a measurement: the quantity to compute is `[δc] ∈ H^2(M_obs, Gauge)`, and the `1/4` ceiling should equal the reciprocal of the index of the sublattice this class generates. Behavior 3 is reframed as the statement that restricting to a window narrower than the grain restricts to a subgroup over which the class is *trivial*, so clean modes exist there; expanding by one step admits a generator on which the class is nonzero, and the modes do not fail gradually, they fail by failing to descend.

**(d) Sharp falsifier.**
The move predicts a discontinuity, not a decay. Measure resonant mode amplitude as the observation window crosses the grain. If amplitude goes to zero *continuously*, the failure is analytic, not cohomological, and this move is the wrong description. If it jumps, compute the index of the trivializing sublattice and compare to 4. If the index is not 4, the identification is wrong even if the cohomological framing is right.

---

## Move 4: Deform the Grain, Not the Configuration

**(a) Hidden assumption dropped.**
That the medium's intrinsic discretization grain is a fixed property and the observation window is the free variable. Behavior 3 is always stated as "the window expands past the grain." The inverse reading is available and untried: hold the window at whatever width the problem requires and treat the grain as a **modulus of the medium**.

**(b) New guiding medium or invariant.**
Introduce the grain as an explicit deformation parameter and move the medium to a regime where window and grain are **incommensurate**. Clean resonant modes are exact eigen-objects, which is why they are brittle: exactness requires a rational commensuration between window and grain, and crossing the threshold breaks that rationality. Replace exact modes with **quasi-modes** controlled by a Diophantine condition on the window-to-grain ratio. The surviving objects are quasi-periodic across strata rather than periodic, with amplitude controlled by small-denominator bounds instead of by exact cancellation.

This is a change of the notion of solution, not of the solution. "A configuration that resonates exactly" is replaced by "a configuration whose residual is bounded by a known function of the irrationality measure." The medium then supports a continuum of near-modes where it supported a finite set of exact ones.

**(c) How it escapes the jamming anatomy.**
Behavior 3 is the only one this targets, and it targets it completely: the vanishing of modes one step past the grain is a resonance event, and resonance events are removable by detuning. Behavior 2's geometric decay across higher strata also becomes legible, since geometric envelopes under pairwise grouping are exactly what small-denominator accumulation produces, which means the decay rate should be predictable from the irrationality measure rather than being a brute fact.

**(d) Sharp falsifier.**
This move and Move 3 make **opposite predictions about the same observable**, which is what makes the pair worth running together. Measure the approach to the grain threshold at fine resolution. Move 4 requires the amplitude to be continuous and tunable: a smooth decay whose rate tracks the window-to-grain ratio. If the amplitude instead jumps discontinuously, or if it is invariant under small perturbations of the grain (indicating a parity or index invariant rather than a small divisor), Move 4 is refuted outright and Move 3 gains. Second falsifier: if the grain cannot be deformed at all, because it is pinned by the cascade structure rather than free, this move has no parameter to turn and is vacuous.

---

## Move 5: Certify the Obstruction, Then Export It

**(a) Hidden assumption dropped.**
That the deadlock is something to be dissolved. The three-way junction named in Behavior 4 is suspiciously well-posed: two separated anchors, a directed nonlinear cascade, and global invariance past the grain. That is the shape of a genuine index obstruction, not an artifact. The habit being dropped is the reflex that a structural obstruction is a failure rather than an object.

**(b) New guiding medium or invariant.**
Construct the **dual pairing** explicitly: pair the cascade's directed transport operator against the character lattice of `M_obs`, restricted past the grain. Call the result `κ`. The claim to be tested is that `κ` is integral and nonzero, that the collective relief ceiling equals `1/κ` with `κ = 4`, and that the geometric decay across higher strata is the determinant of the transfer matrix of the pairwise grouping envelope.

If `κ` is integral and nonzero, no reparametrization removes it. It is stable under the entire observer quotient by construction, which is exactly what Behavior 2's observer-family jam reports. The deadlock is then certified, and certification is a positive result in two ways. First, by duality a nonzero obstruction is a *certificate*: it is a short, checkable proof that an entire family of attempted constructions must fail, which converts an open-ended search into a closed theorem. Second, a ceiling that is *attained* defines a nonempty extremal set: the configurations achieving exactly `1/4` relief form a moduli space whose existence is guaranteed by the obstruction, and that moduli space is the thing to build. The obstruction becomes a conserved charge and a classification, exported to wherever extremal rigidity is useful.

**(c) How it reframes the jamming anatomy.**
It does not escape anything. It explains Behaviors 1, 2 and 3 as three faces of one integer and uses Behavior 4 to locate that integer's support precisely. Behavior 4 is essential here, because it rules out triviality: a medium that is empty has no interesting obstruction, and a medium with exponential room that is nonetheless blocked has exactly one.

**(d) Sharp falsifier.**
Two, both decisive. First: exhibit a single configuration exceeding `1/4` relief under the full observer family. One such example destroys the integrality claim completely. Second: compute `κ` on a specific three-block. If `κ` vanishes on a block where the `1/4` ceiling is still observed, the pairing is not the certificate and the obstruction is not of index type. The move is also killed softly by the pinning test from Move 1: if the ceiling slides to `1/5` at `m = 4`, then `κ` is depth-dependent, hence not an index, hence not an obstruction in this sense.

---

## Synthesis Comparison Table

| Move | Dropped assumption | Posture | Sharpest first falsifier |
|---|---|---|---|
| 1. Commutator re-stratification | The imposed `m + 1` strata are the medium's real levels | Bypass | Pinning test: ceiling stays `1/4` at `m = 4` (block-local, move lives) vs slides to `1/5` (move dies) |
| 2. Anchor asymmetry and subtractive closure | Anchors A and B are symmetric constraints to be met by intersection | Absorb into richer medium | Counit defect `||FGFG - FG||` grows with `m` at the same geometric ratio as Behavior 2's envelope |
| 3. Equivariant sections over `M_obs` | Observer compatibility means one invariant point | Absorb into richer medium | Mode amplitude at the grain threshold is continuous rather than discontinuous |
| 4. Deform the grain, not the configuration | The intrinsic grain is fixed and the window is the variable | Bypass | Mode amplitude jumps at threshold, or is insensitive to small grain perturbations |
| 5. Certify and export the obstruction | A deadlock must be dissolved rather than dualized | Certify as irreducible obstruction | One configuration exceeding `1/4` relief under the full family |

**Recommended order of execution.** Run the pinning test first: it is one measurement at `m = 4` and it adjudicates Moves 1 and 5 simultaneously. Run the threshold continuity measurement second: it is one measurement and it adjudicates Moves 3 and 4 against each other, since they predict opposite signatures on the same observable. Move 2 is independent of both and can run in parallel, since its falsifier (counit idempotence) touches none of the shared observables.
