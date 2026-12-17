/- Reading edition
Shows that a weighted approximation for the conjugate lifts of every nondegenerate family
yields the uniform approximation property with the same bound and error.
-/

module
public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.W.WeightedApproximationTransport

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.DigitLifting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem hasUniformApprox_of_weighted {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) (hω : w.Support2 ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a (scaledComponent w X) B e) : HasUniformApprox w ω S n a q B e := by
  intro X' hX'
  have hXFlipNondegenerate : Uniform2 fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := Uniform2.conj hX hXFlipNondegenerate
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (scaledComponent w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lift2 (w.galoisConjugateBasis 1) (X α.1 o) = α.2 • lift2 (w.galoisConjugateBasis 1) (X α.1 o')
      rw [h']⟩
  have key := Setup2.HasWeightedApprox.move hst hω hV h g
  have e : scaledComponent w X' = fun α => rename2 g (scaledComponent w X α) := by
    funext α
    have hx : X' α.1 = fun o => (rename2 g fun o α => X α o) o α.1 := by rw [hg]
    unfold scaledComponent
    rw [hx]
    rfl
  rw [e]
  convert key

end ZetaTheory.GridApproximation.DigitLifting
