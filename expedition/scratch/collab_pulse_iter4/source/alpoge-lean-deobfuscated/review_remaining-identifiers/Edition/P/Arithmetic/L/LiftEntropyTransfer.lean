/- Reading edition
Proves component entropy is monotone in its bound parameter and that a lift between
families transfers a size bound, assuming the listed place facts and hypotheses.
-/

module
public import P.Arithmetic.V.ValuationWitnessInAlgebraicClosure
public import P.Arithmetic.F.FactorialScalingOfGradedFamilies
public import P.Arithmetic.F.FactorialScalingAtPlaces
public import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.AbcCriteria
open ArithmeticCore.Complete2.ValuationTransferReduction

namespace ValuationTransferReduction

theorem val_ratCast2 {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : RationalPoint2 K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.val_eq_phi_of_mem23 z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.val_eq_phi_of_mem23 z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.val_mul_of_mem z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem componentEntropy_mono {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    archimedeanFactor2 v M ≤ archimedeanFactor2 v M' := by
  unfold archimedeanFactor2
  split_ifs <;> first | exact le_rfl | exact h

end ValuationTransferReduction

theorem lift_transfers_bound : ValuationTransferReduction := by
  intro _ G G' hLift hEstimates hWeightEq E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := hLift.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.iterate_mono_in_count hG hi g).trans (hLift.2 g)
  set c : ℚ := factorialScale g w with hcDef
  have hc0 : c ≠ 0 := by
    rcases scale_eq_factorial_or_inv g w with h | h <;> rw [hcDef, h] <;> positivity
  obtain ⟨polyQBasis, hSizeBound⟩ := graded_family_factorial_scale hG hEstimates.1 E g a ha c (scale_eq_factorial_or_inv g w)
  have hg₁ : g ≤ G^[4] g := ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.iterate_mono_in_count hG (Nat.zero_le 4) g
  have hb₁ : E.StructuralData (G^[4] g) b := gradedFamily_mono3 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : ContainsAlgebraicElementsOfSize (G (G^[4] g)) E.y z := contains_bounded_elements_antitone (h5 ▸ hle 5 (by norm_num)) hz
  have hcMem : (c : E.K) ∈ z.A := hz _ (alg_of_size_mono2 (hle 4 (by norm_num)) hSizeBound)
  have haMem : ∀ i, a i ∈ z.A := fun i => hz _ (alg_of_size_mono2 ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have hValLe : ∀ i, placeAbsoluteValue2 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds.val_mul_of_mem z (haMem i) hcMem, val_ratCast2 z c hcMem]
    exact abs_scaled_le_one_of_norm_bound w g _ (hw i)
  obtain ⟨N, hN, hNSpec, k, hk⟩ := hWeightEq E (G^[4] g) α β (fun i => a i * c) b polyQBasis hb₁
    (fun O hOMem ha' => exists_valuation_ge_one_of_scaled a b c hc0 hO O hOMem ha') F z (placeAbsoluteValue2 w) hz₁
    hValLe
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, one_le_factorial_bound_mul_norm w hNSpec (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (componentEntropy_mono _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end ArithmeticCore.Complete2
