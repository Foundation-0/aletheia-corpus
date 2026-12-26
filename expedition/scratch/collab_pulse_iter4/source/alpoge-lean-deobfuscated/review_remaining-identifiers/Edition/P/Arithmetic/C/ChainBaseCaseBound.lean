/- Reading edition
Proves the base case of the chain bound, showing that scaled products from the difference
chart and bounded span pull back into the starting germ ideal plus relations, times a
weight space.
-/

import P.Arithmetic.L.LocalizedWittNumeratorWeightBound
import P.Arithmetic.L.LocalizedWittFiltrationLaws
import P.Arithmetic.F.ForwardChainFieldEvaluation

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem exists_cleared_relation_mul {r w : D.Field} (hr : r ∈ D.differenceChartEquations)
    (hw : w ∈ D.localizedEvalSpace D.globalWeightBound) :
    ∃ Q : UniformCoordPolynomial (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * (r * w) ∧
      D.pullLeft Q ∈ (D.scaledGermValuation 0 ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.globalWeightBound ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.globalWeightBound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound := by
      calc (D.n * D.N + 1) * D.globalWeightBound = 1 * ((D.n * D.N + 1) * D.globalWeightBound) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.globalWeightBound) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.transfer_bound_le_c)
  have hKLeK : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.globalWeightBound := by
      have hw : D.k ≤ D.baseWeight := by
        unfold baseWeight
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold globalWeightBound
      calc D.k ≤ D.baseWeight := hw
        _ ≤ 2 * D.baseWeight := by omega
        _ ≤ 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.globalWeightBound ≤ (D.n * D.N + 1) * D.globalWeightBound := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.cubeLe)))
  obtain ⟨Z, -, hZMem, hZBound⟩ := D.exists_lift_of_mem_differenceChart hr hKLeK
  obtain ⟨O, hO, hOSpec⟩ := D.exists_bounded_numerator hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hZMem, hOSpec, denominatorExponent3]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right hZBound) ?_
  have hMem : D.pullLeft O ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.globalWeightBound : ℕ) :=
    ((D.split_gadget_property_all_levels (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine ArithmeticCore.V.QuotientClosure.WeightedChartLifting.mem_weight_at_most_of_le15 hMem ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem forward_chain_vanishing_zero (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) : D.CoverStage 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.localizedEvalSpace (D.spanLevel 0) ≤ D.localizedEvalSpace D.globalWeightBound :=
    D.shift_span_mono (by
      exact_mod_cast Nat.le_of_add_right_le (D.stage_bound_add_power_cost_le_global (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : UniformCoordPolynomial (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y ∧
      D.pullLeft Q' ∈ (D.scaledGermValuation 0 ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.exists_cleared_relation_mul hr (hle hw)) ?_
    rintro x z ⟨xPre, hx, hQx⟩ ⟨zPre, hz, hQz⟩
    exact ⟨xPre + zPre, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
