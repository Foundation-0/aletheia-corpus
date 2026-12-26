/- Reading edition
Gives a lower bound on the relation between mapped saturated subspaces through growth
rates, and shows that local map defect drops by a p-adic valuation times a dimension
difference.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.F.FrobeniusLiftDimensionStepRelationBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace ValuationDescent3

theorem rel_map_ge_of_kernel {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.isIntegralSaturated X) (hY : T.isIntegralSaturated Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ SubmoduleModel.Sub.comap2 t ⊥ ≤ Y ⊔ T.scale2 q X) :
    ENNReal.ofReal (q * (T.growthRate X - T.growthRate Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [MeasuredSystem.rel_map_map_of_le T.toMeasuredSystem t hYX]
  refine le_trans ?_ (MeasuredSystem.rel_anti_right T.toMeasuredSystem X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.growthRate X) ≤ T.rel X (Y ⊔ T.scale2 q X) + ENNReal.ofReal (q * T.growthRate Y) := by
    rw [← EvaluationDefects.rel_add_rel_eq_mul_growth_rate hX hYX hq, ← T.toMeasuredSystem.rel_refl Y (T.scale2 q (T.o.pow ι)), hY.2.2 q hq, hY.rel_tensor_self hq]
  have hrk : 0 ≤ q * T.growthRate Y := mul_nonneg hq (by unfold Closed2.growthRate; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem padic_drop_le {A : ArithmeticModel} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (hSLe10 : S ≤ S') (hCommutantTop : ArithmeticModel.mapIntMatrix ev S = ArithmeticModel.mapIntMatrix ev S')
    (hKernelEq : ArithmeticModel.infKer ev S' = ArithmeticModel.mapIntMatrix (l - u • l') K) (hl : ArithmeticModel.mapIntMatrix l K ≤ S) (hl' : ArithmeticModel.mapIntMatrix l' K ≤ S') :
    A.localMapDefect ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S' - FiniteRankModel.size2 S) ≤ A.localMapDefect ℓ ev S := by
  have hX := A.pure2 ℓ S'
  have hY := A.pure2 ℓ S
  have hK0 := (A.pure2 ℓ K).1
  have hYX : A.placeImage ℓ S ≤ A.placeImage ℓ S' := (A.placeImage ℓ).monotone hSLe10
  have hInfComapEqMap : A.placeImage ℓ S' ⊓ SubmoduleModel.Sub.comap2 ev ⊥ = (A.placeImage ℓ K).map (l - u • l') := by
    rw [← ArithmeticModel.lift_kernel, hKernelEq, ArithmeticModel.lift_map_of_left_inverse ℓ hs]
  have h1 : (A.placeImage ℓ K).map l ≤ A.placeImage ℓ S := (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone hl)
  have h2 : (A.placeImage ℓ K).map l' ≤ A.placeImage ℓ S' := (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone hl')
  have hMapMemC : (A.placeImage ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.mapMem _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have hPadicValNeg : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.placeImage ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.scale2 (padicValInt ℓ u) (A.placeImage ℓ S') := by
    have hNegSmulMatrixEq : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hNegSmulMatrixEq, ← SubmoduleModel.Sub.map_map2, A.shiftOverlap ℓ _ hMapMemC _ hu0, hPadicValNeg]
    exact (Closed2.shift_le_shift_iff _ hMapMemC hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.placeImage ℓ S' ⊓ SubmoduleModel.Sub.comap2 ev ⊥ ≤ A.placeImage ℓ S ⊔ (A.pl ℓ).T.scale2 (padicValInt ℓ u) (A.placeImage ℓ S') := by
    rw [hInfComapEqMap, hsplit]
    exact (EvaluationDefects.map_add_le_sup _ _ _).trans (sup_le_sup h1 h2')
  have hEvalBound := rel_map_ge_of_kernel hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at hEvalBound
  have hB : (A.placeImage ℓ S').map ev ≤ A.placeImage ℓ (S.map (intMatrixCast ℚ ev)) := by
    have := A.map_frobenius_lift2 ℓ ev S'
    have e : S.map (intMatrixCast ℚ ev) = S'.map (intMatrixCast ℚ ev) := hCommutantTop
    rw [e]; exact this
  have hm : (A.placeImage ℓ S).map ev ≤ (A.placeImage ℓ S').map ev := SubmoduleModel.Sub.map_mono2 ev hYX
  unfold ArithmeticModel.localMapDefect
  have hS : S'.map (intMatrixCast ℚ ev) = S.map (intMatrixCast ℚ ev) := hCommutantTop.symm
  rw [hS]
  have hch := MeasuredSystem.rel_eq_rel_sup_add_rel_inf (A.pl ℓ).T.toMeasuredSystem (hm.trans hB) ((A.placeImage ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (FiniteRankModel.size2 S' - FiniteRankModel.size2 S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S' - FiniteRankModel.size2 S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right hEvalBound _

end ValuationDescent3
end ZeroEstimates.Field
