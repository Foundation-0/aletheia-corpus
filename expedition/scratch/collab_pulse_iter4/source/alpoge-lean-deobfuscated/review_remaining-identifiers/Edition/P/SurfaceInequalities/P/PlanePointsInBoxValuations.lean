/- Reading edition
Shows that units of a component valuation subring have value one and residue order zero,
computes values of quotients q/g, and assembles the plane-points-in-box statement.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace OrderSumBound

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}

theorem unit_has_value_one_order_zero (hC : FunctionFieldInputs) (hM : IsPreModel b M) {γ : S.ComponentPlace}
    (hR : ∀ f, f ∈ componentPlaceValuationSubring M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.OrderAtLeast3 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ componentPlaceValuationSubring M γ) (hu' : u⁻¹ ∈ componentPlaceValuationSubring M γ) :
    M.v γ.1 u = 1 ∧ γ.2.order3 (M.red γ.1 u) = 0 := by
  obtain ⟨h1, hRight⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have hvOne : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero h1).mp hvOne
  refine ⟨hvOne, ?_⟩
  rw [hM.toIsReductionModel.red_inv hvOne] at h2'
  have a1 := (γ.2.upperTail_iff_of_ne_zero hr).mp hRight
  have a2 := (γ.2.upperTail_iff_of_ne_zero (inv_ne_zero hr)).mp h2'
  rw [γ.2.valuation_order_inv hC.existence3 hr] at a2
  omega

theorem value_one_order_of_valuation_eq (hC : FunctionFieldInputs) (hM : IsPreModel b M) {γ : S.ComponentPlace}
    (hR : ∀ f, f ∈ componentPlaceValuationSubring M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.OrderAtLeast3 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (hValEq50 : (componentPlaceValuationSubring M γ).valuation q = (componentPlaceValuationSubring M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.order3 (M.red γ.1 (q / g)) = k := by
  obtain ⟨hParMem, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, Place5.valuation_order_zero] at hpo
    exact zero_ne_one hpo
  have hParVal : M.v γ.1 (M.par γ) = 1 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero hParMem.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at hParVal
    exact zero_ne_one hParVal
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ componentPlaceValuationSubring M γ := (valuation_le_iff_div_mem5 _ hgp).mp hValEq50.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ componentPlaceValuationSubring M γ := by
    rw [inv_div]
    exact (valuation_le_iff_div_mem5 _ hq).mp hValEq50.ge
  obtain ⟨huv, huo⟩ := unit_has_value_one_order_zero hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, hParVal, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.toIsReductionModel.addLe γ.1 _ _ hpk.le huv.le, hM.toIsReductionModel.red_pow hParMem.2.1,
    hC.existence3 _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero huv.le).mp huv),
    γ.2.order_pow18 hC.existence3 hpr, hpo, huo]
  ring

end OrderSumBound

open OrderSumBound in
theorem plane_points_in_box_proof : AuxiliaryConclusionReduction := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ hGDef hG
  have hC := hK.saturated_of_lift_base
  have hRings := hLK.rings L Ω F t hB X b S M hM
  set D : Divisor2 Ω F := principalDivisor Ω q + n • X.K with hD
  have hSumOrder : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.order3 (q / G β) = 2 * k := by
    intro β hβ
    have hSwapMem : S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P := Or.inr (by rwa [S.mapEq])
    obtain ⟨hBetaData, hGPos, -, hValEq50⟩ := hG β (Or.inl hβ)
    obtain ⟨hGAux, hImageSpec3, -, hEvalApply⟩ := hG (S.other4 β) hSwapMem
    obtain ⟨hv1, hVal3⟩ := value_one_order_of_valuation_eq hC hM (hRings.2 β).1 hGDef hBetaData hValEq50
    obtain ⟨hValOne, hValSwap⟩ := value_one_order_of_valuation_eq hC hM (hRings.2 (S.other4 β)).1 hGDef hGAux hEvalApply
    have hw : G (S.other4 β) / G β ∈ componentPlaceValuationSubring M (S.other4 β) :=
      ((hRings.2 (S.other4 β)).2.2.2 _ (by rw [M.local_ring_swap_eq]; exact hGPos)).1
    have hw' : (G (S.other4 β) / G β)⁻¹ ∈ componentPlaceValuationSubring M (S.other4 β) := by
      rw [inv_div]
      have := hImageSpec3
      rw [S.mapEq] at this
      exact ((hRings.2 (S.other4 β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := unit_has_value_one_order_zero hC hM (hRings.2 (S.other4 β)).1 (div_ne_zero hGAux hBetaData) hw hw'
    have e : q / G β = q / G (S.other4 β) * (G (S.other4 β) / G β) := by
      field_simp
    have hSwapValOne : M.v (S.other4 β).1 (q / G β) = 1 := by rw [e, map_mul, hValOne, hwv, mul_one]
    have hSlope := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact hSwapValOne)
    rw [one_smul, hVal3] at hSlope
    simp only [hP hβ, ↓reduceIte] at hSlope
    unfold GaussianRayAgreement.Over at hSlope ⊢
    rw [hSlope, e, hM.toIsReductionModel.addLe _ _ _ hValOne.le hwv.le,
      hC.existence3 _ _ _ _ _ ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero hValOne.le).mp hValOne) ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero hwv.le).mp hwv),
      hValSwap, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨hBetaData, -, hGSpec, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← hSumOrder β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply2 hC.finiteSupport2 hGDef,
          y.order_div9 hC.existence3 hGDef hBetaData, hGSpec y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold weightedDivisorSum
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.branchLength β / 2
      = ∑ β ∈ P, M.branchLength β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.branchLength β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.branchLength β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
