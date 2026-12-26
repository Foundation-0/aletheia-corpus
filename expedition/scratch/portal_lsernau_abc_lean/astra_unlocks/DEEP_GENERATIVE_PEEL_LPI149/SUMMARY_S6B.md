# SUMMARY S6B — Adversarial Five-Path Convergence Audit

**4 seams checked against exact `repo/` Lean source. 0 genuine convergences. 3 surviving theorems.**

## Seam verdicts
| Seam | Claim | Verdict |
|---|---|---|
| S2×S4 Haar/CAT(0) | "Same inner product" | **FALSE** — `logInner` (`ModP/DigitProfile/Integral.lean:35`, `Real.mulHaar`=`volume.map exp`) and CAT(0) `⟪·,·⟫` (`Lib/CatZero/Basic.lean:89`, `∑aᵢbᵢ` on flags) are two independent inner products on different spaces, bridged by `HasFullNorm` inequality (`DigitFiltration.lean:328`) becoming equality at full norm (`HasFullNorm.inner_digitPoint_info`, `Basic.lean:279`) |
| S4×S3 Mellin/Gibbs | "Continuous replaces discrete" | **FALSE** — exact obstruction: Gibbs is discrete Boltzmann on partitions (`Gibbs.lean:5-45`); `logInner` is continuous Haar on ℝ₊. Different spaces, measures, hierarchy levels. SOP-22b destructive interference. |
| S2×S3 Crossing/Noncrossing | "Separation in Strassen spectrum" | **OVERSTATED** — `catalytic_square_obstruction` (`SeedCatalytic.lean`) is a real formalized separation but universe-bound (0–1 images vs full restriction; crossing vs CVZ noncrossing θ). Not a Strassen-spectrum theorem. |
| S1×S3×S5 Pure-Mathlib | "Breakthrough convergence" | **OVERSTATED** — S5's "ALREADY PROVED" conflates statement-existence with proof; S1's Law-3 ratings are semantic, not proof-verified; S3's `84→74`, `#977`, `four_uniform` are paper derivations/placeholders, not compiled Lean. |

## 3 sharpest surviving emergent theorems
1. **`catalytic_square_obstruction`** (`astra_unlocks/SeedCatalytic.lean`) — axiom-clean catalytic separation: one non-tree functional excludes both noncrossing routings at every power, even with catalyst. Universe-bound but exact.
2. **`HasFullNorm.inner_digitPoint_info`** (`Lift/DigitPoint/Basic.lean:279`) — exact equality `⟪ζ a V, 𝓘(Y)⟫ = profileMass a = ∑∫a dμ/μ` at full norm. The rigorous S2×S4 interface: not one mechanism, but a precise bridge between two.
3. **Legendre duality for Gibbs counts** (S3 §4.2, mathematical) — `sup_z(qz−E(z)) = min E[Uf]` with `log₂m = D/512+O(1)` necessary and attainable. Strongest non-formalized result; S3 flags strict first-moment inequality as top formalization target.

## Key false convergences flagged (SOP-22b)
- S5 "CHM/Fueter–Pólya ALREADY PROVED" → statements exist, not proofs of standard conjectures
- S3 `84→74` → paper derivation, not in PR #1, not replayed
- S5 "6 braids" → speculative directions, not theorems
- "287 axioms clean" → axiom-clean ≠ true/non-vacuous (S2's own caveat)

Full audit: `S6B_ADVERSARIAL_CONVERGENCE_MISTRAL5.md`
