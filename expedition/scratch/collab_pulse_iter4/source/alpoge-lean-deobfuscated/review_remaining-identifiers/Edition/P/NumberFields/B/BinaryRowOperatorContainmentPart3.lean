/- Reading edition
Proves scalar matrix identities and that unit-type scalar operators preserve lifted
submodules, with equality for multipliers prime to ℓ. Uses this to bound binomial row
images inside power towers.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

private theorem const_unit_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem const_unit_matrix_mul_const {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem evalRow_eq_sum {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    LocalModels.evalRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • LocalModels.coord2 R e i := by
  ext x c
  simp [LocalModels.evalRow, LocalModels.coord2, Matrix.sum_apply, Fin.val_inj]

private theorem sigmaTensor_map_coord_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (LocalModels.productSub V).map (LocalModels.coord2 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (LocalModels.mem_sigmaTensor_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticAction_apply, LocalModels.coord2, Fin.val_inj]

variable (A : LocalExpansionData) (ℓ : Nat.Primes)

private theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial) {S S' : (A.bracket2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_frobeniusLift_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoordPolynomial) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.placeImage ℓ S) ≤ (A.bracket2 ℓ).T.o := by
  refine (A.B.op_sub ℓ t S).trans ?_
  rw [← (A.bracket2 ℓ).lift_top2, ← A.B.embeddingEq]
  exact (A.B.placeImage ℓ).mono le_top

private theorem map_scalar_le (c : A.CoordPolynomial) (V : A.M.Sub Unit) : V.map (toFieldMatrix (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act2 A.M.W (toFieldMatrix (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arithmeticAction_apply]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem scalar_op_frobenius_lift_le (c : A.CoordPolynomial) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V) ≤ A.B.placeImage ℓ V :=
  (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono (map_scalar_le A _ _))

private theorem nat_scalar_op_eq_of_not_dvd {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) (A.B.placeImage ℓ V) = A.B.placeImage ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) = intMatrixCast A.CoordPolynomial ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hValZero : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.op_intMatrix, A.B.shiftOverlap ℓ _ (A.B.pure2 ℓ V).1.1 _ hm0, hValZero, Nat.cast_zero,
    Closed2.shift_zero (A.B.pure2 ℓ V).1.1]

private theorem scalar_op_eq_of_unit_multiple (c d : A.CoordPolynomial) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (h : (m : A.CoordPolynomial) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.placeImage ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.placeImage ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) (A.B.placeImage ℓ V)) := by rw [nat_scalar_op_eq_of_not_dvd A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.CoordPolynomial)) (A.B.placeImage ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.placeImage ℓ V) := by rw [← const_unit_matrix_mul_const, mul_comm, h]

theorem eval_lift_le_weighted_sup : EvalLiftLeWeightedSup := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.CoordPolynomial := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hDataZ
  set g : Matrix (Fin 2) (Fin 2) A.CoordPolynomial := !![1, (N v : A.CoordPolynomial); 0, 1] with hg
  set coeffRow : Fin e → Matrix Unit (Fin e) A.CoordPolynomial := fun i => LocalModels.coord2 A.CoordPolynomial e i * LocalModels.symPowMatrix g e with hCf
  have hG : C.E.sectionSubmodule e ≤ (LocalModels.productSub fun j : Fin e => Z j).map (LocalModels.symPowMatrix (intMatrixCast A.F (ClassWordReduction.branchSpace (N v))) e) := by
    have h0 : C.E.sectionSubmodule e ≤ (LocalModels.productSub fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map (LocalModels.symPowMatrix (C.E.g v) e) :=
      iInf_le (fun w => (LocalModels.productSub fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map (LocalModels.symPowMatrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.mappedLift v, C.component2 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (coeffRow i) (A.B.placeImage ℓ (C.E.sectionSubmodule e)) ≤ A.B.placeImage ℓ (Z i) := by
    intro i
    refine (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono ((SubmoduleModel.Sub.map_mono2 _ hG).trans ?_))
    have hgn : intMatrixCast A.F (ClassWordReduction.branchSpace (N v)) * g.map (algebraMap A.CoordPolynomial A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, intMatrixCast, ClassWordReduction.branchSpace, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (LocalModels.coord2 A.CoordPolynomial e i).map (algebraMap A.CoordPolynomial A.F) = LocalModels.coord2 A.F e i := by
      ext x c
      simp [LocalModels.coord2, apply_ite (algebraMap A.CoordPolynomial A.F)]
    have ht : toFieldMatrix (coeffRow i) * LocalModels.symPowMatrix (intMatrixCast A.F (ClassWordReduction.branchSpace (N v))) e = LocalModels.coord2 A.F e i := by
      rw [toFieldMatrix, Matrix.map_mul, hc, LocalModels.map_symPowMatrix, Matrix.mul_assoc, ← LocalModels.symPowMatrix_mul, hgn, LocalModels.symPowMatrix_one,
        Matrix.mul_one]
    rw [SubmoduleModel.Sub.map_map2, ht]
    exact sigmaTensor_map_coord_le _ i
  have hExpand : LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.CoordPolynomial) ^ (e - 1 - i)) * coeffRow i := by
    have h1 : LocalModels.symPowMatrix !![1, -(N v : A.CoordPolynomial); 0, 1] e * LocalModels.symPowMatrix g e = 1 := by
      rw [← LocalModels.symPowMatrix_mul]
      have : g * !![1, -(N v : A.CoordPolynomial); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, LocalModels.symPowMatrix_one]
    calc LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e
        = LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e * LocalModels.symPowMatrix !![1, -(N v : A.CoordPolynomial); 0, 1] e * LocalModels.symPowMatrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = LocalModels.evalRow (u, (Q : A.CoordPolynomial)) e * LocalModels.symPowMatrix g e := by
          rw [LocalModels.evalRow_mul_symPowMatrix]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [evalRow_eq_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, const_unit_matrix_mul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hScaleTerm : ∀ i : ℕ, ((m ^ i : ℕ) : A.CoordPolynomial) * (u ^ i * (Q : A.CoordPolynomial) ^ (e - 1 - i)) = a ^ i * (b ^ i * (Q : A.CoordPolynomial) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [hExpand]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.placeImage ℓ (C.E.sectionSubmodule e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.CoordPolynomial)) (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_frobeniusLift_le A ℓ _ _))
  rw [A.B.op_mul]
  refine (op_mono A ℓ _ (coef i)).trans ?_
  rw [scalar_op_eq_of_unit_multiple A ℓ _ _ (hm' i) (hScaleTerm i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [const_unit_matrix_mul_const, A.B.op_mul]
    refine le_sup_of_le_left ((op_mono A ℓ _ (scalar_op_frobenius_lift_le A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j) (A.B.placeImage ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.CoordPolynomial) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, const_unit_matrix_mul_const, A.B.op_mul]
    exact le_sup_of_le_right (op_mono A ℓ _ (op_frobeniusLift_le A ℓ _ _))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
