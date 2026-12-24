/- Reading edition
Bounds the relative weight of mapped submodules from a kernel containment, decomposes a
shift matrix along a unimodular basis, and deduces a p-adic valuation step bound for
mapped Frobenius lifts of form spans.
-/

module
public import P.ZeroEstimates.S.ShiftedSpansAlongLinearFormProducts
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.T.TwistedRelativeRankIdentities
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.R.RelativeRankModularIdentity
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

theorem mul_growthRate_sub_le_rel_map {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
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

theorem shiftMatrix_eq_linear_comb_of_det_one {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    shiftMatrix p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • shiftMatrix (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • shiftMatrix (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [shiftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem padicVal_mul_dim_step_le_rel_evalRow {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.IsAdapted (intPairToRat p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (FiniteRankModel.size2 (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) -
        FiniteRankModel.size2 (formSpan2 E.toData2 (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))).map (evalRow p (d + 1)))
        ((A.placeImage ℓ (formSpan2 E.toData2 (d + 1) m (d + 1))).map (evalRow p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have hNegMem : E.toData2.IsAdapted (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [LocalModels.Data2.ratio_scalar_descends, intPairToRat] at h ⊢
      linear_combination -h
  have hBc : (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)).comap2 (shiftMatrix (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      formSpan2 E.toData2 (d + 1) (v ::ₘ m) d :=
    comap_shiftMatrix_formSpan E.toData2 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) hNegMem hcard
  have hInfEq : ArithmeticModel.infKer (evalRow p (d + 1)) (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) =
      ArithmeticModel.mapIntMatrix (shiftMatrix p.2 (-p.1) d) (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d) := by
    simp only [ArithmeticModel.infKer, ArithmeticModel.mapIntMatrix]
    rw [IntegralEvaluation.cast_evalRow_rat, comap_evalRow_bot_eq_map_shiftMatrix hoff.1 d, IntegralEvaluation.cast_shiftMatrix_rat, Int.cast_neg, ← hBc,
      SubmoduleModel.Sub.map_comap_eq2, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := IntegralEvaluation.exists_left_inverse_shiftMatrix hp.symm.neg_right d
  have hFrobInf : A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓ SubmoduleModel.Sub.comap2 (evalRow p (d + 1)) ⊥ =
      (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).map (shiftMatrix p.2 (-p.1) d) := by
    rw [← ArithmeticModel.lift_kernel, hInfEq, ArithmeticModel.lift_map_of_left_inverse ℓ hs]
  have hShiftEq5 : shiftMatrix p.2 (-p.1) d = (p.2 * E.mappedLift v 1 1 + p.1 * E.mappedLift v 1 0) • shiftMatrix (E.mappedLift v 0 0) (E.mappedLift v 0 1) d +
      (-E.u v p) • shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d := shiftMatrix_eq_linear_comb_of_det_one (E.one v) p d
  have hFrobSpec := (A.pure2 ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).1
  have hX := A.pure2 ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.pure2 ℓ (formSpan2 E.toData2 (d + 1) m (d + 1))
  have h1 : (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).map (shiftMatrix (E.mappedLift v 0 0) (E.mappedLift v 0 1) d) ≤
      A.placeImage ℓ (formSpan2 E.toData2 (d + 1) m (d + 1)) := by
    refine (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone ?_)
    have hLift00 : ((E.mappedLift v 0 0 : ℤ) : ℚ) = E.toData2.g v 0 0 := by rw [E.cast v]; rfl
    have hLift01 : ((E.mappedLift v 0 1 : ℤ) : ℚ) = E.toData2.g v 0 1 := by rw [E.cast v]; rfl
    rw [IntegralEvaluation.cast_shiftMatrix_rat, formSpan_cons E.toData2 (d + 1) v m d, hLift00, hLift01]
    exact SubmoduleModel.Sub.map_comap_le2 _ _
  have h2 : (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).map (shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d) ≤
      A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone ?_)
    rw [IntegralEvaluation.cast_shiftMatrix_rat]
    exact map_shiftMatrix_formSpan_le E.toData2 hcard _ _
  have hMapMem : (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).map (shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.mapMem _ _ hFrobSpec.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (IntegralEvaluation.u_ne_zero_of_adapted E hoff v)
  have hValNeg : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d) ≤
      (A.pl ℓ).T.scale2 (padicValInt ℓ (E.u v p)) (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) := by
    have hSmulEq : (-E.u v p) • shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * shiftMatrix (E.mappedLift v 1 0) (E.mappedLift v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hSmulEq, ← SubmoduleModel.Sub.map_map2, A.shiftOverlap ℓ _ hMapMem _ hu0, hValNeg]
    exact (Closed2.shift_le_shift_iff _ hMapMem hX.1.1).2 h2
  have hK : A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓ SubmoduleModel.Sub.comap2 (evalRow p (d + 1)) ⊥ ≤
      A.placeImage ℓ (formSpan2 E.toData2 (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.scale2 (padicValInt ℓ (E.u v p)) (A.placeImage ℓ (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [hFrobInf, hShiftEq5]
    exact (EvaluationDefects.map_add_le_sup _ _ _).trans (sup_le_sup ((SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans h1) h2')
  have hMono := mul_growthRate_sub_le_rel_map hX.1 hY.1
    ((A.placeImage ℓ).monotone (formSpan_le_cons E.toData2 (by omega) v)) (evalRow p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at hMono

end ZeroEstimates
