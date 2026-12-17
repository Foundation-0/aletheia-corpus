/- Reading edition
Uses the Taylor expansion of the coordinates to construct
a box in V. The hypothesis places a nonzero multiple of
the prescribed power of the coordinate span inside V.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.P.PowerSeriesBoxBoundAssembly

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ProductDescentAssembly.C
open Set MvPowerSeries UniformBounds2
theorem box_of_scaled_span_powers (taylorExpansionProperties : UniformBounds2.TaylorExpansionProperties) : UniformPoints2.C.BoxOfScaledSpanPowers := by
  intro k K _ _ _ _ fg σ _ _ f D coordForm N V θ hThetaSpec h
  obtain ⟨⟨τ, ty⟩, e⟩ := taylorExpansionProperties.1 k K fg σ f D coordForm
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ filteredSeriesSet τ (U : Set K) := fun i => by
    have := GeneralTypeDescentAndProducts.filteredWindow_mem_coefficientSpace (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [filteredWindow, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ filteredSeriesSet τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact GeneralTypeDescentAndProducts.pow_mem_coefficientSpace (GeneralTypeDescentAndProducts.C_mem_coefficientSpace U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact GeneralTypeDescentAndProducts.mul_mem_coefficientSpace4 ih (x i)
  have q := GeneralTypeDescentAndProducts.pow_mem_coefficientSpace (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : filteredWindow τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [filteredWindow, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, filteredWindow τ (fun j => θ * u j) c, GeneralTypeDescentAndProducts.filteredWindow_mem_coefficientSpace (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end UniformPoints2.ProductDescentAssembly.C
