/- Reading edition
Expands evaluation into coordinate maps and uses sheared section containment to control
the relation between shifted Frobenius lifts by the evaluation defect at zero.
-/

import P.NumberFields.S.ShearedSectionsAndShiftedFiberDefectsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ShiftedFiberRelDefectBound

theorem unit_matrix_mul_eq_smul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem unit_matrix_mul_factorization {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem evalRow_eq_sum_pow_smul_coord {R : Type} [CommRing R] (a : R) (e : ℕ) :
    LocalModels.evalRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • LocalModels.coord2 R e i := by
  ext x c
  simp [LocalModels.evalRow, LocalModels.coord2, Matrix.sum_apply, Fin.val_inj]

theorem map_coord_sigmaTensor_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (LocalModels.productSub V).map (LocalModels.coord2 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (LocalModels.mem_sigmaTensor_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticAction_apply, LocalModels.coord2, Fin.val_inj]

variable (A : LocalExpansionData) (ℓ : Nat.Primes)

theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial) {S S' : (A.bracket2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem op_frobenius_lift_le_origin {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoordPolynomial) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.placeImage ℓ S) ≤ (A.bracket2 ℓ).T.o := by
  refine (A.B.op_sub ℓ t S).trans ?_
  rw [← (A.bracket2 ℓ).lift_top2, ← A.B.embeddingEq]
  exact (A.B.placeImage ℓ).mono le_top

theorem map_unit_scalar_le (a : A.CoordPolynomial) (V : A.M.Sub Unit) : V.map (toFieldMatrix (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act2 A.M.W (toFieldMatrix (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arithmeticAction_apply]
  rw [e]
  exact V.1.smul_mem _ hx

end ShiftedFiberRelDefectBound

open ShiftedFiberRelDefectBound in
theorem fiber_rel_bound_of_sheared_sections : ∀ (h : SectionsLeShearedFiberSteps), ShiftedFiberRelDefectBound := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.eval2 ((s : A.F), 1)).step ((E.degree2 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.placeImage ℓ ((E.eval2 ((s : A.F), 1)).step ((E.degree2 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.bracket2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.CoordPolynomial := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.CoordPolynomial := fun i => LocalModels.coord2 A.CoordPolynomial (j + 1) i * LocalModels.symPowMatrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.placeImage ℓ (E.sectionSubmodule (j + 1))) ≤ A.B.placeImage ℓ (V i) := by
    intro i
    refine (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono ((SubmoduleModel.Sub.map_mono2 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.CoordPolynomial A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (LocalModels.coord2 A.CoordPolynomial (j + 1) i).map (algebraMap A.CoordPolynomial A.F) = LocalModels.coord2 A.F (j + 1) i := by
      ext x c
      simp [LocalModels.coord2, apply_ite (algebraMap A.CoordPolynomial A.F)]
    have ht : toFieldMatrix (C i) * LocalModels.symPowMatrix !![1, -(s : A.F); 0, 1] (j + 1) = LocalModels.coord2 A.F (j + 1) i := by
      rw [toFieldMatrix, Matrix.map_mul, hc, LocalModels.map_symPowMatrix, Matrix.mul_assoc, ← LocalModels.symPowMatrix_mul, hg, LocalModels.symPowMatrix_one,
        Matrix.mul_one]
    rw [SubmoduleModel.Sub.map_map2, ht]
    exact map_coord_sigmaTensor_le _ i
  have hEvSum : intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1) * LocalModels.symPowMatrix g (j + 1) = 1 := by
      rw [← LocalModels.symPowMatrix_mul]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, LocalModels.symPowMatrix_one]
    have h0 : intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1)) = LocalModels.evalRow ((0 : A.CoordPolynomial), 1) (j + 1) := by
      simpa [intMatrixCast] using LocalModels.map_evalRow (Int.castRingHom A.CoordPolynomial) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1))
        = LocalModels.evalRow ((0 : A.CoordPolynomial), 1) (j + 1) * LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1) * LocalModels.symPowMatrix g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = LocalModels.evalRow (-s, 1) (j + 1) * LocalModels.symPowMatrix g (j + 1) := by
          rw [LocalModels.evalRow_mul_symPowMatrix]
          simp
      _ = _ := by
          rw [evalRow_eq_sum_pow_smul_coord, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, unit_matrix_mul_eq_smul]
  have key : (A.B.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.op_intMatrix, hEvSum]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.placeImage ℓ (E.sectionSubmodule (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.CoordPolynomial)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (op_mono A ℓ _ (op_frobenius_lift_le_origin A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((op_mono A ℓ _ (coef i)).trans ((A.B.op_sub ℓ _ _).trans
        ((A.B.placeImage ℓ).mono ((map_unit_scalar_le A _ _).trans (Filtration2.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, unit_matrix_mul_factorization, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (op_mono A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact op_frobenius_lift_le_origin A ℓ _ _
  have e0 : (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j) = (E.sectionSubmodule (j + 1)).map (intMatrixCast A.F (EvaluationDefects.ev 0 (j + 1))) := by
    rw [SupportReduction.eval_step_eq_map_evalRow E.toData2 h₀ j]
    congr 1
    simpa [intMatrixCast] using (LocalModels.map_evalRow (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j))) Y
      ≤ (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j)))
          ((A.B.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) +
        (A.bracket2 ℓ).T.rel ((A.B.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) Y :=
        MeasuredSystem.rel_triangle _ _ _ _
    _ = A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) := by
        rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
