/- Reading edition
Defines versions of model existence, generator normalization, derivation discriminant
bounds and small-valuation elements where the polynomial exponent is controlled by an
explicit tower bound in a parameter.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.A.AlgebraicHeightBoundHypotheses
set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open MvPolynomial

def ExplicitModelExistence : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : integralClosureSubring T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ImportedModel S X (X ^ C) T ξ ev N
def ExplicitModelWithGenerator : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : integralClosureSubring T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ImportedModel S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, HasPermutationExpansion Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def ExplicitDerivationDiscriminantBound : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → diagonalEqualizer T u X (2 ^ X) → indexWeight T u ≤ X →
    HasPermutationExpansion q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    diagonalEqualizer T (biquadratic_eval_difference_bounds T u ^ (2 * Λ.card) * productOperator δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def ExplicitSmallValuationElement : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (rangeSubfield2 : IntermediateField (baseKernel T) L) (B : Finset (rangeSubfield2 →ₐ[baseKernel T] L)),
    rangeSubfield2 = IntermediateField.adjoin (baseKernel T) (Set.range x) → Module.finrank (baseKernel T) rangeSubfield2 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, diagonalEqualizer T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    SeparatedByPoints T rangeSubfield2 (T 0 * aeval T J) → Over (intPolyEval T) (X 0) O → IsSaturated2 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : rangeSubfield2, ψ ≠ 0 ∧ diagonalEqualizer T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end Siegel2.FrobeniusProjectiveFiltration
