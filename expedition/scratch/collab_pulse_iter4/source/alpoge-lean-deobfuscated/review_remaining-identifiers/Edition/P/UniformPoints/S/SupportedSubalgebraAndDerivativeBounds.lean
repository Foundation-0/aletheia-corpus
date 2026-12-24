/- Reading edition
Constructs the subalgebra of elements supported on a finite set, proves closure under
integral elements, and derives valuation conditions for scaled logarithmic derivatives.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationBoundAssembly.W
open IntermediateField Set UniformPoints2.W
open UniformBounds2 (TranscendenceBasisWithDualDerivations IsValuationAdaptedBasis PreservesValuationRingOn)
open BoundContext (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def supportedSubalgebra (A : Finset K) : Subalgebra k K where
  carrier := {a | IntegralOverPlaces k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem supported_on_of_mem {A : Finset K} {b : K} (h : b ∈ A) : IntegralOverPlaces k A b := fun _ _ m => m b h
theorem supported_on_of_integral {A : Finset K} {x : K} (h : IsIntegral (supportedSubalgebra k A) x) : IntegralOverPlaces k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (supportedSubalgebra k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem adjoin_supported_subalgebra_eq_top {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (supportedSubalgebra k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, hbNeZero, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := supportedSubalgebra k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => supported_on_of_mem (m i)))).exists_integral_multiple
  have hbValNe : (b : K) ≠ 0 := fun e => hbNeZero (Subtype.ext e)
  have := div_mem (subset_adjoin k (supportedSubalgebra k A : Set K) (supported_on_of_integral hb)) (subset_adjoin k (supportedSubalgebra k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ hbValNe] at this
theorem over_of_adapted_basis {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : IsValuationAdaptedBasis k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem supported_log_derivative_bounds (supportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.W.LocalApproximationEstimates := by
  intro k K _ _ _ _ fg σ _ _ h D coordForm T A β ⟨⟨m1, hBaseLeft, hBaseRight⟩, un, D', hExtendedInput, de⟩
  obtain rfl : D = D' := (hDualDerivations k K fg σ h coordForm.tb).1.unique coordForm hExtendedInput
  have hOverK : ∀ O, HasAdaptedValuationBasis k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => over_of_adapted_basis d
  have hScaledDerivMem : ∀ O, HasAdaptedValuationBasis k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (hValuationCancellation k K fg σ A O (h i • D i) pa).1 (supportedSubalgebra k A) (fun b => supported_on_of_mem) (adjoin_supported_subalgebra_eq_top coordForm.tb hBaseRight) (fun a ha => ⟨ha O (hOverK O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have hValDerivLe : ∀ O, HasAdaptedValuationBasis k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (hValuationCancellation k K fg σ A O (h i • D i) pa).2 β hBaseLeft l (fun b hb => hScaledDerivMem O pa i b (pa.1 b hb)) ((de i).1 O (hOverK O pa) pa.1)
  refine ⟨fun i τ hτ => supportFromAdaptedValuations k K fg σ h D coordForm A ⟨fun x => (coordForm.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (hBaseRight i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (hBaseRight i), D, coordForm, fun i a _ ha => ?_⟩, hValDerivLe O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (hOverK O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (hScaledDerivMem O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact hValDerivLe O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (hScaledDerivMem O pa i a ha)
    rwa [map_mul, un O (hOverK O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end UniformPoints2.ValuationBoundAssembly.W
