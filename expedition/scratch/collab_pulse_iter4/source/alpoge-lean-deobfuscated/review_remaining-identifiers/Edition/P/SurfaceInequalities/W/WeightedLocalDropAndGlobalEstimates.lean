/- Reading edition
Defines local bounds using a drop in norms and penalties at selected model points, then
formulates global averaging and refined estimates with multiplicity weights.
-/

import P.SurfaceInequalities.B.BranchTracePairingsAndLocalEstimates

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def constrainedQuadraticSections {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ gaussSupNorm X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.CoordPolynomial β, ∃ a' ∈ M.CoordPolynomial β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.other4 β) * a'}

variable (L) in
def HasLocalDropBound {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S)
  (P : Finset S.ComponentPlace) (w : Ω), FreeSplitConfiguration X b M P ∧ (∀ β ∈ P, M.IsAdmissibleScale b β w) ∧
    (2 * genus2 Ω F - 2) * drop (spanGauge b (constrainedQuadraticSections X b M P w))
      (spanGauge b (constrainedQuadraticSections X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, size2 (b w) ^ 2 / M.branchLength β ≤ y + ε

end

def GlobalBoundOfLocalDrop : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ExtendsDerivation d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → derivationResidueSum C.X a η = 0) →
    ∀ φ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction φ → (∀ b, HasLocalDropBound L C.X b.1 ξ (φ b)) → C.twelveLambdaSubMeanDelta ≤ mean2 φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def CoordinateConditions {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure ValuationSeparation2 {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, CoordinateConditions v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → CoordinateConditions v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def LocalDropMinorBound : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) →
    HasLocalDropBound L X β ξ ((2 * genus2 Ω F - 2) * logSupDividedDifferenceDet (fun a => β a) b u r)

def WeightedLocalDropBound : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => genus2 Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) →
    ApproximationCondition (fun a => β a) X b n₀ n₁ G q ν u δ θ → ValuationSeparation2 (fun a => β a) X n₀ n₁ G q ν m δ →
      HasLocalDropBound L X β ξ ((2 * g - 2) * (max θ (logSupDividedDifferenceDet (fun a => β a) b u 1 - α * localContribution2 (fun a => β a) q) +
        logSupDividedDifferenceDet (fun a => β a) b u r - logSupDividedDifferenceDet (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * localContribution2 (fun a => β a) q + A * δ)

def WeightedLocalEstimates : Prop := TracePairingAndDerivation ∧ BranchNormAgreement ∧ LocalDropMinorBound ∧ WeightedLocalDropBound

end ArithmeticCore.BogomolovMiyaokaYauTheory
