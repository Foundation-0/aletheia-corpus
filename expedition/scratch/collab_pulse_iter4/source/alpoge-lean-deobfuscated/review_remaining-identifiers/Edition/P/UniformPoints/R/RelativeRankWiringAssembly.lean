/- Reading edition
Proves algebraicity of functions integral in the specified
charts using adapted valuation estimates, chart Wronskians
and the properties of derivation spaces and adapted bases.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.UniformPoints.U.UniformValuationDenominator

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationDerivation.W
open MvPolynomial Set
open UniformBounds2 (inWidth HasLogJacobianValuationBound mem_weightedDerivationSpace_iff)
open UniformPoints2.ValuationHeights

theorem integral_functions_algebraic_of_valuation_estimates (relfinrank_bounds_of_orbit_card : UniformPoints2.W.AdaptedValuationEstimates) (hChartWronskian2 : UniformPoints2.chartWronskianProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) : UniformPoints2.W.integralFunctionsAlgebraic := by
  intro s k K _ _ _ _ fg σ _ _ z D hDProp _ _ _ M _ x l u x1 top hTopBound rel hRel _ j f hf
  have lv := derivation_space_properties_proof k K fg σ z D hDProp
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => Invariant2.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
  have hStep : ∀ O m t γ, HasLogJacobianValuationBound D O m t γ → O.valuation f * γ ≤ 1 → HasLogJacobianValuationBound D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ inWidth D l := mem_weightedDerivationSpace_iff.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := hRel.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ inWidth D (l * n) := fun n => by
    induction n with
    | zero => exact mem_weightedDerivationSpace_iff.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (inWidth D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ hRel.2.1 h1
  refine hTopBound _ _ fun O b J go => ?_
  obtain ⟨w, i, hWMem, -⟩ := go.1.2.2
  obtain ⟨hValOver, -, ⟨π, hπ⟩, -⟩ := dvr_of_transcendence_center k K fg σ O w i hWMem
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with hDone | ⟨r, i', d⟩
      · exact ⟨hDone.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((hChartWronskian2 k K fg σ z D hDProp O _ hValOver.2 hDone).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((relfinrank_bounds_of_orbit_card k K fg σ z D hDProp _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O hValOver.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact hStep O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact hStep O _ t _ (mem_weightedDerivationSpace_iff.1 ht O hValOver) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end UniformPoints2.ValuationDerivation.W
