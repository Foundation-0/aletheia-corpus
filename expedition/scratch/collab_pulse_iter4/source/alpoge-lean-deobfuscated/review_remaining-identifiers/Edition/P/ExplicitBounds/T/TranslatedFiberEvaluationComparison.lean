/- Reading edition
For 2 ≤ k and adapted (s, 1), bounds sectionSpace via symPowMatrix fibers. For s
≠ 0, u ∣ s, and adapted (0, 1), bounds shifted T.rel by localMapDefect of ev 0.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.P.PadicEvaluationAndTruncationBounds
import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels MetricCone
    AuxiliaryTheory.SubmoduleModel.Sub AuxiliaryTheory.Closed2

theorem sections_le_translated_fiber_tensor {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.IsAdapted ((s : ℚ), 1)) :
    E.sectionSpace (j + 1) ≤ integerMatrixImage (LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1))
      (LocalModels.productSub fun i : Fin (j + 1) => (E.eval2 ((s : ℚ),
        1)).step ((E.totalRadius : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := intMatrixCast ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, intMatrixCast, Matrix.det_fin_two]
  have pt : firstRowKernelVector g = ((s : ℚ), 1) := by simp [hg, intMatrixCast, firstRowKernelVector]
  have idx : E.stepIndex ((E.totalRadius : ℝ) - j) = j + 1 := by
    rw [Data2.stepIndex, show ((E.totalRadius : ℝ) - j : ℝ) = ((E.totalRadius - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have jets := PolynomialAction.jets_step_le_kernel E.toData2 hk det (pt ▸ hs) ((E.totalRadius : ℝ) - j) (j + 1)
  rw [pt, E.supportFiltration_eval_of_adapted hs,
    show E.supportFiltration.step ((E.totalRadius : ℝ) - j) = E.generatedFamily (j + 1) from congrArg E.generatedFamily idx] at jets
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1)) ≤ (E.generatedFamily (j + 1)).jets g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, SubmoduleModel.Sub.map_one2]; exact comap_mono2 _ (E.sections_le_saturatedFamily le_rfl))
  have unit := (det_symPowMatrix_ne_zero det (j + 1)).isUnit
  rw [integerMatrixImage, IntegralEvaluation.cast_symPowMatrix_rat, ← hg]
  have back : E.sectionSpace (j + 1) =
      ((E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1))).map (symPowMatrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      comap_comap2, Matrix.mul_nonsing_inv _ unit, comap_one]
  refine back.le.trans (map_mono2 _ ((low.trans jets).trans (productSub_mono fun i => Filtration2.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem shifted_rel_le_evaluation_bound {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.IsAdapted (0, 1))
      (hs' : E.IsAdapted ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.placeImage ℓ ((E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j)))
        ((A.pl ℓ).T.joinShiftedUnit ((G : ℝ) * padicValInt ℓ u)
          (A.placeImage ℓ ((E.eval2 ((s : ℚ), 1)).step ((E.totalRadius : ℝ) - j - G * k)))) ≤
      A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.eval2 ((s : ℚ), 1)).step ((E.totalRadius : ℝ) - j - (i : ℕ) * k)
  set Z := T.joinShiftedUnit ((G : ℝ) * padicValInt ℓ u)
    (A.placeImage ℓ ((E.eval2 ((s : ℚ), 1)).step ((E.totalRadius : ℝ) - j - G * k)))
  have e0 : integerMatrixImage (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1)) =
      (E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j) := by
    have q : intPairToRat ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [intPairToRat]
    have := IntegralEvaluation.eval_image_eq_step E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hValULeValS : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale2 ((i : ℕ) * padicValInt ℓ s) (A.placeImage ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.pure2 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale2 ((i : ℕ) * padicValInt ℓ s) (A.placeImage ℓ (V i)) ≤ A.placeImage ℓ (V i) := by
        have := shift_antitone (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [shift_zero hC.1] at this
      refine h1.trans ((A.placeImage ℓ).mono (Filtration2.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((scale_le_scale_iff _ hC.1 base_pow_mem_closed).2 hC.2.1).trans (shift_antitone ?_ base_pow_mem_closed)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1)) ≤ Z := by
    have split := IntegralEvaluation.symPowMatrix_adjugate_mul (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (map_mono2 _ ((A.placeImage ℓ).mono (sections_le_translated_fiber_tensor E s j hk hs'))).trans ?_
    rw [lift_map_of_left_inverse ℓ split, SubmoduleModel.Sub.map_map2, EvaluationDefects.ev, evalRow_mul_symPowMatrix]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← EvaluationDefects.ev, lift_sigmaTensor]
    refine EvaluationDefects.map_inf_comap_le_of_column_maps_le _ _ fun i => ?_
    rw [EvaluationDefects.ev_apply, A.place_map_smul_eq_scale ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      EvaluationDefects.padic_val_int_pow_real ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.placeImage ℓ ((E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j))) Z
      ≤ T.rel (A.placeImage ℓ (integerMatrixImage (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1))))
          ((A.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) +
        T.rel ((A.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MeasuredSystem.rel_triangle _ _ _ _
    _ = A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl

end ArithBounds.LocalDegreeBounds
