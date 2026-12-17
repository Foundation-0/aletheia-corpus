/- Reading edition
Combines several imported height, relation, and bound statements to deduce the main result
of this part.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DeterminantValuationEstimates
set_option autoImplicit false
namespace UniformPoints2.TranscendenceHeights.W
open UniformPoints2.W UniformBounds2 Set
open DerivationHeights.Frame2.J (map_log_jacobian_det)

theorem transcendence_heights_main (hSupportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) (hAdaptedValuations : UniformPoints2.W.AdaptedValuationEstimates) (log : UniformPoints2.W.JacobianOrPowerRatioBasis) (hJacobianOrBasis3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobianBound3 : UniformBounds2.localJacobianBoundProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.W.RestrictedValuationCriterion := by
  intro k K _ _ _ _ fg σ _ _ z D hCoordForm ι _ ξ top s m g one rel hLocalData H
  refine mem_weightedDerivationSpace_iff.2 fun O hO => ?_
  have s0 : s ≠ 0 := degree_bound_ne_zero_of_relation_at_one (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have hSquareNe : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, hExistsRep, hSetMem, hLocalSpec⟩ := hLocalData O hO.2
  obtain ⟨hBetaMem, hBetaSpec, hA⟩ := hLocalSpec.mem
  obtain ⟨dualDerivs, hBasisSpec, -⟩ := hLocalSpec.shiftDerivation
  obtain ⟨hDenomNe, hChangeFormula⟩ := (hDualDerivations k K fg σ h hBasisSpec.tb).2 z D hCoordForm
  have h0 : ∀ j, h j ≠ 0 := hBasisSpec.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', HasAdaptedValuationBasis k σ A O' → (g * ((∏ j, h j) / map_log_jacobian_det D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (supported_log_derivative_bounds k K fg σ h dualDerivs hBasisSpec ∅ A β hLocalSpec).2 O' pa
    obtain ⟨a1, u, i, du, hPlaceSpec⟩ := pa
    obtain ⟨hPlaceData, huMem, ⟨π, un⟩, hPlaceBound, -⟩ := hAdaptedBasisProps k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β hBetaMem)).eq_or_lt with e | e
    · obtain ⟨w, hwMem22, hw⟩ := H O' u h i du (.inl ⟨fun j n => hExistsRep (hPlaceSpec j n), range_subset_iff.2 fun j => hExistsRep (hA j), c1 e⟩)
      obtain ⟨-, D', f', hTransform⟩ := c1 e
      rw [hChangeFormula D' f' w] at hw
      refine ⟨scaled_power_mem_of_valuation_le_pow (t := 1) hDenomNe hBetaSpec hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((det_valuation_le_prod O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (hTransform a _ trivial (hwMem22 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [div_mem_iff_valuation_le_of_ne_zero (h0 j), map_pow, e, one_pow, hLocalSpec.unit O' hPlaceData.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have hUpdatedCoords : IsValuationAdaptedBasis k O' (Function.update u i β) i := update_transcendence_coordinate hPlaceData.2 du.1 huMem du.2.2 hBetaSpec e
      have hUpdateMemRange : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact hExistsRep hBetaMem
        · rw [Function.update_of_ne q]
          exact hExistsRep (hPlaceSpec j q)
      have hValLower : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := hExistsRep m
        exact ((hAdaptedValuations k K fg σ z D hCoordForm ι ξ top s _ i one rel (range_subset_iff.2 hUpdateMemRange)).2 O' π hUpdatedCoords un).2.1 l a0
      have hLocalBound := H O' _ h i hUpdatedCoords (.inr fun j => by
        obtain ⟨a, hAEq12⟩ := hUpdateMemRange j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, hAEq12]⟩)
      have hw := ((hLocalJacobianBound3 k K fg σ z D hCoordForm O' hPlaceData).2.1 _ i m g 1 (hPlaceBound π un) (by rwa [Function.update_self])).1 hLocalBound
      rw [hChangeFormula dualDerivs hBasisSpec] at hw
      refine ⟨scaled_power_mem_of_valuation_le_pow hDenomNe hBetaSpec hw ((scaled_det_valuation_le O' _ h _ i (hAdaptedBasisProps k K fg σ O' _ i (hPlaceBound π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (hValLower β hBetaMem hBetaSpec), fun j => ?_⟩
      rw [div_mem_iff_valuation_le_of_ne_zero (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (hValLower _ (hA j) (h0 j))
  have hGlobalMem := hSupportFromAdaptedValuations k K fg σ z D hCoordForm A (isAlgebraic_adjoin_of_isTranscendenceBasis hBasisSpec.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 hSetMem
  have hGlobalCoord := fun j => (div_mem_iff_valuation_le_of_ne_zero (h0 j)).1 (hSupportFromAdaptedValuations k K fg σ z D hCoordForm A (isAlgebraic_adjoin_of_isTranscendenceBasis hBasisSpec.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 hSetMem)
  have hValBetaLeOne := (O.valuation_le_one_iff β).2 (hSetMem β hBetaMem)
  rcases hJacobianOrBasis3 k K fg σ z D hCoordForm O hO with a | ⟨v, i, hvSpec9, un⟩
  · obtain ⟨w, hwMem22, hw⟩ := a (map_log_jacobian_det D h / ∏ j, h j)
    refine ⟨w, hwMem22, valuation_le_pow_of_scaled_power_mem (t := 1) hDenomNe P0 hBetaSpec hSquareNe hGlobalMem (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (map_log_jacobian_det D h))] at hw
  obtain ⟨-, hvMem, -, -, hvSpec, -⟩ := hAdaptedBasisProps k K fg σ O v i hvSpec9
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨dualDerivsV, hDualDerivsV, -⟩, r⟩ := hDualDerivations k K fg σ v hvSpec9.1
    refine ⟨v, hvMem, valuation_le_pow_of_scaled_power_mem hDenomNe P0 hBetaSpec hSquareNe hGlobalMem q ?_⟩
    rw [(r z D hCoordForm).2 dualDerivsV hDualDerivsV h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (hvSpec dualDerivsV hDualDerivsV h).1 _
  rcases log k K fg σ z D hCoordForm O v h i (s ^ 4) hvSpec9 un (fun j => ⟨hSetMem _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (hGlobalCoord j))⟩) with a | ⟨i₀, y, hUpdatedCoords, e, r⟩
  · exact ⟨v, hvMem, valuation_le_pow_of_scaled_power_mem (t := 1) hDenomNe P0 hBetaSpec hSquareNe hGlobalMem (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ hUpdatedCoords (.inr fun j => ?_)
  obtain ⟨a, hAEq12⟩ := hExistsRep (hA j)
  obtain ⟨b, hb⟩ := hExistsRep (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, hb, c, e]⟩
  · exact ⟨a, b, by rw [hAEq12, hb]; exact r j c⟩

end UniformPoints2.TranscendenceHeights.W
