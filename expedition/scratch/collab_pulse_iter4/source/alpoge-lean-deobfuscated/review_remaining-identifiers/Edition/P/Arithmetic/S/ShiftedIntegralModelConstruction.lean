/- Reading edition
Constructs a bounded absolutely irreducible integral model after a small integer
translation that keeps every complex embedding of the translated parameter away from zero.
-/

import P.Arithmetic.T.TaylorShearModelInvariance
import P.Arithmetic.I.InfinitePlaceShiftAndRootHeightBound
import P.Arithmetic.I.IntegralLiftsAndHouseBounds
import P.NumberFields.C.CommonDenominatorWithHeightBounds
import P.NumberFields.C.CurveInputHeightNonnegativity

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial ArithmeticCore.EffectiveDiophantineBounds.ImportedModel ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.ImportedModel
open HeightElimination (logHouse)
open NumberFields (fieldConstant2)

theorem twice_shift_succ_le_exp_field {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * fieldConstant2 F) := by
  have hOneLeRank : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hjLeRank : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have hLogNonneg := Real.log_nonneg hOneLeRank
  have hr := NumberFields.log_root_discriminant_nonneg F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hFourLeExpTwo : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right hFourLeExpTwo (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * fieldConstant2 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold fieldConstant2
        linarith

theorem shifted_integral_model_exists : ImportedModel := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have hDeg2 := hD.shape.deg
  have hN2 := hD.N2
  have haPos := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : MonicRelationDegreeConditions a N 0 (taylorShear (l : F) G) := data_shear_zero hD
  have hEvalZero2 : D.evalBivariate8 (taylorShear (l : F) G) t (s + l * t) = 0 := by rw [eval_shear_shift]; exact hat
  have hIrrMap := irreducible_map_shear (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, hjBound, -, hw⟩ := ArithmeticCore.D.ReductionOrSmallHeightStatement.exists_shift_weighted_dist_le t (1 : F[X]) one_ne_zero
  have hjLeRank2 : j ≤ Module.finrank ℚ F := by simpa using hjBound
  obtain ⟨m, y, hm0, hlm, hy⟩ := NumberFields.exists_bounded_common_denominator5 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), StatementData.ht ((G.coeff p.1).coeff p.2) =
      coefficientHeightSum2 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := NumberFields.one_le_field_constant2 (F := F)
  have hSourceNonneg : ∀ f : F[X], 0 ≤ ArithmeticCore.D.univariateCoeffHeightSum f := fun f => Finset.sum_nonneg fun _ _ => ArithmeticCore.D.TranscendenceBasisAlgSize.height_nonneg4 _
  have hHeightSumNonneg : 0 ≤ coefficientHeightSum2 G := Finset.sum_nonneg fun i _ => hSourceNonneg _
  set heightBound : ℝ := coefficientHeightSum2 G + 2 * fieldConstant2 F with hConstDef10
  have hB0 : 0 ≤ heightBound := by rw [hConstDef10]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with hcEq
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have hcMem : c ∈ S := ⟨m, rfl⟩
  have hHouseC : house c ≤ Real.exp heightBound := (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house m).trans (Real.exp_le_exp.2 hlm)
  have hCoeffMem : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp heightBound := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have hyEq : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← hyEq]
      exact ⟨⟨y _, rfl⟩, (ArithmeticCore.D.IntegralRootLifting.house_le_exp_log_house _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have hScaledDegreeLe2 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans hDeg2.le
  have hShearCoeff : ∀ i k, c * ((taylorShear (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((taylorShear (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp heightBound) := by
    intro i k
    have h := shear_coeff_mem_and_house_le (l := l) S hScaledDegreeLe2 (Real.exp_pos heightBound).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hCoeffMem i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hCoeffMem i k).2) i k
    rwa [shear_mul, shear_C, coeff_C_mul, coeff_C_mul] at h
  set shiftedPoly := taylorShear (l : F) G with hGOne
  have hDeg := hD1.shape.deg
  have hShapeMonic := hD1.shape.monic
  set r : F := -(j : F) with hr
  set scaledPoly : F[X][X] := (shiftedPoly.map (shift r)).scaleRoots (C c) with hGf
  have hDf : MonicRelationDegreeConditions a N 0 scaledPoly := data_zero_scale_roots (data_map_shift hD1 r) hc
  have hCoeffEq2 : ∀ i k, (scaledPoly.coeff i).coeff k = (taylor r (shiftedPoly.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (shift_injective3 r), hDeg, ← C_pow,
      coeff_mul_C, shift_apply]
  have hfac : ∀ i k, i < N → (scaledPoly.coeff i).coeff k = (taylor r (C c * shiftedPoly.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hCoeffEq2, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (scaledPoly.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (coeff_taylor_mem_subring S hrS (fun n => ?_) k) (S.pow_mem hcMem _)
      rw [coeff_C_mul]
      exact (hShearCoeff i n).1
    · have h1 : shiftedPoly.coeff i = 1 := by rw [hi, ← hDeg]; exact hShapeMonic.coeff_natDegree
      rw [hCoeffEq2, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [hCoeffEq2, coeff_eq_zero_of_natDegree_lt (p := shiftedPoly) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set coeffBound : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp heightBound) with hB1
  have hCoeffBoundNonneg : 0 ≤ coeffBound := by positivity
  have hHouseCoeff : ∀ i k, i < N → house ((scaledPoly.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * coeffBound) * Real.exp heightBound ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine house_coeff_taylor_neg_nat_le ?_ hCoeffBoundNonneg (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (hShearCoeff i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) hHouseC _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := coefficientHeightSum2 G + Real.log (l + 1) + fieldConstant2 F with hX
  have hLogNonneg2 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : base_proof a N 1 = 30 * a * N ^ 2 * 1 := by unfold base_proof; push_cast; ring
  have hOneLeA : (1 : ℝ) ≤ a := by exact_mod_cast haPos
  have hTwoLeN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have hNLeAN : (N : ℝ) ≤ a * N := by nlinarith
  have hNineLe : 9 * ((a : ℝ) * N) ≤ base_proof a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ base_proof a N 1 := by rw [hbase]; nlinarith
    have hOneLeBase : (1 : ℝ) ≤ base_proof a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ hOneLeBase (by norm_num))
  set E : ℝ := a * N + a * N * (2 * fieldConstant2 F) + N + N * (1 + Real.log (l + 1)) + N * heightBound with hE
  have hELe : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : fieldConstant2 F ≤ X := by rw [hX]; linarith
    have hLogLeX : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have hHeightLeX : coefficientHeightSum2 G ≤ X := by rw [hX]; linarith
    have hANLeX : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have hANFieldLe : (a : ℝ) * N * fieldConstant2 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have hNXLe : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right hNLeAN (by linarith)
    have hNLeNX : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have hNLogLe : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left hLogLeX (by linarith)
    have hNHeightLe : (N : ℝ) * coefficientHeightSum2 G ≤ N * X := mul_le_mul_of_nonneg_left hHeightLeX (by linarith)
    have hNFieldLe : (N : ℝ) * fieldConstant2 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, hConstDef10]
    nlinarith
  have hBoundLe : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * coeffBound) * Real.exp heightBound ^ (N - 1) ≤
      Real.exp (base_proof a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * fieldConstant2 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (twice_shift_succ_le_exp_field hjLeRank2) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have hSuccLeExp : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have hPowLeExp : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have hExpMul : Real.exp heightBound * Real.exp heightBound ^ (N - 1) = Real.exp (N * heightBound) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * coeffBound) * Real.exp heightBound ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp heightBound * Real.exp heightBound ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * fieldConstant2 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * heightBound) := by
          rw [hExpMul]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (base_proof a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (hELe.trans ?_)
          exact mul_le_mul_of_nonneg_right hNineLe (by linarith)
  have hCubeMulNonneg2 : 0 ≤ base_proof a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ base_proof a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have hHouseExp : ∀ i k, house ((scaledPoly.coeff i).coeff k) ≤ Real.exp (base_proof a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (hHouseCoeff i k hi).trans hBoundLe
    · have h1 : house ((scaledPoly.coeff i).coeff k) ≤ 1 := by
        rw [hCoeffEq2]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : shiftedPoly.coeff i = 1 := by rw [← hi, ← hDeg]; exact hShapeMonic.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), ArithmeticCore.D.house_natCast, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := shiftedPoly) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp hCubeMulNonneg2)
  have hlift : scaledPoly ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts scaledPoly).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (scaledPoly.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨liftPoly, hLiftEq⟩ := (mem_lifts scaledPoly).1 hlift
  have hUpEq : up liftPoly = scaledPoly := hLiftEq
  have hMapInj : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have hLiftShape : RectangleRepresentation a N liftPoly := by
    have hs := hDf.shape
    rw [← hLiftEq] at hs
    refine ⟨monic_of_injective hMapInj hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective hMapInj liftPoly]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, shift_apply, map_taylor]
  have hMapEq : scaledPoly.map (mapRingHom ι) = ((shiftedPoly.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (shiftedPoly.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(hShapeMonic.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have hIrred : Irreducible (scaledPoly.map (mapRingHom ι)) := by
    rw [hMapEq]
    exact irreducible_scaleRoots (irreducible_map_shift hIrrMap _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have hEvalZero : D.evalBivariate8 scaledPoly (t + j) (c * (s + l * t)) = 0 := by
    have hShiftC : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have hEvalZero3 : (shiftedPoly.eval (C (s + l * t))).eval t = 0 := hEvalZero2
    show (scaledPoly.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← hShiftC, eval₂_at_apply, eval_mul, shift_apply, taylor_eval, hr,
      add_neg_cancel_right, hEvalZero3, mul_zero]
  refine ⟨liftPoly, j, c * (s + l * t), hLiftShape, hUpEq ▸ hDf, hUpEq ▸ hIrred, fun i k => ?_, hUpEq ▸ hEvalZero, hjLeRank2, fun φ => ?_⟩
  · have hCoeffEq : (((liftPoly.coeff i).coeff k : 𝓞 F) : F) = (scaledPoly.coeff i).coeff k := by
      rw [← hUpEq]
      simp only [up, coeff_map, coe_mapRingHom]
    refine ArithmeticCore.D.IntegralRootLifting.log_house_le_of_house_le_exp3 _ hCubeMulNonneg2 ?_
    rw [hCoeffEq]
    exact hHouseExp i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
