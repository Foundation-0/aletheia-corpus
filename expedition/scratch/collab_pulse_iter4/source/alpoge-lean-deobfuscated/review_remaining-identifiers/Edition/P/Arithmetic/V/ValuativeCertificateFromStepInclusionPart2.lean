/- Reading edition
Derives the valuative certificate for local shifted relations from the inclusion of
sections in translated filtration steps.
-/

import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancyPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels MetricCone AuxiliaryTheory.SubmoduleModel.Sub AuxiliaryTheory.Closed2

theorem valuative_certificate_of_step_inclusion : LocalRelationBoundOfStepInclusion := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.eval2 ((s : ℚ), 1)).step ((E.degree2 : ℝ) - j - (i : ℕ) * k)
  set Z := T.joinShiftedUnit ((G : ℝ) * padicValInt ℓ u) (A.placeImage ℓ ((E.eval2 ((s : ℚ), 1)).step ((E.degree2 : ℝ) - j - G * k)))
  have e0 : mapIntMatrix (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) = (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j) := by
    have q : intPairToRat ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [intPairToRat]
    have := IntegralEvaluation.eval_image_eq_step E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hValULeValS : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale2 ((i : ℕ) * padicValInt ℓ s) (A.placeImage ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.pure2 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale2 ((i : ℕ) * padicValInt ℓ s) (A.placeImage ℓ (V i)) ≤ A.placeImage ℓ (V i) := by
        have := shift_antitone (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ)) (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [shift_zero hC.1] at this
      refine h1.trans ((A.placeImage ℓ).mono (Filtration2.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((shift_le_shift_iff _ hC.1 base_pow_mem_closed).2 hC.2.1).trans (shift_antitone ?_ base_pow_mem_closed)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1)) ≤ Z := by
    have split := IntegralEvaluation.symPowMatrix_adjugate_mul (g := !![1, -s; 0, 1]) (by simp [Matrix.det_fin_two]) (j + 1)
    refine (map_mono2 _ ((A.placeImage ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [lift_map_of_left_inverse ℓ split, SubmoduleModel.Sub.map_map2, EvaluationDefects.ev, evalRow_mul_symPowMatrix]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← EvaluationDefects.ev, lift_sigmaTensor]
    refine EvaluationDefects.map_inf_comap_le_of_column_maps_le _ _ fun i => ?_
    rw [EvaluationDefects.ev_apply, A.shiftOverlap ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      EvaluationDefects.padic_val_int_pow_real ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j))) Z
      ≤ T.rel (A.placeImage ℓ (mapIntMatrix (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1))))
          ((A.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) +
        T.rel ((A.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MeasuredSystem.rel_triangle _ _ _ _
    _ = A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl

end ArithmeticCore.E.IsAdmissibleZeta
