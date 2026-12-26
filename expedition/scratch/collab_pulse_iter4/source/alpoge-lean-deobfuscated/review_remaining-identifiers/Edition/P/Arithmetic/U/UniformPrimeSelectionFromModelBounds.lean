/- Reading edition
Combines a general existence hypothesis for admissible models with a bounded construction
hypothesis to obtain uniform prime selection thresholds.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open ArithmeticCore

def ExistsSelectionBound : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, PrimeSelectionBound ι κ φ n s k J₀ Q

theorem uniform_prime_selection_of_models {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) : ExistsSelectionBound := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 hSixth
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 hSixth
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end ArithmeticCore.UniformSelection.Core
