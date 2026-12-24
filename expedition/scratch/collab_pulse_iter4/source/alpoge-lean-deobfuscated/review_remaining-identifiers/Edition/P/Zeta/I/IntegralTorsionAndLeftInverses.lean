/- Reading edition
Relates torsion for integral matrices to a nonnegative valuation sum and proves vanishing
results for left inverses on subspaces and compatible block maps.
-/

module

public import P.Zeta.T.TorsionAndSuccessiveBlockVolumes
public import P.Auxiliary.L.LocalDefectsAndMatrixVolumeIdentities

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix

variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem tor_mul {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ SubmoduleModel.Sub.comap2 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have hDimCompAux := d.rationalVolume_mul_add_kernel hS t' t
  have hc : SubmoduleModel.Sub.comap2 (t' * t) (⊥ : A.M.Sub μ) = SubmoduleModel.Sub.comap2 t (SubmoduleModel.Sub.comap2 t' ⊥) :=
    (SubmoduleModel.Sub.comap_comap2 t' t ⊥).symm
  have hle : SubmoduleModel.Sub.comap2 t (⊥ : A.M.Sub κ) ≤ SubmoduleModel.Sub.comap2 (t' * t) ⊥ := by
    rw [hc]; exact SubmoduleModel.Sub.comap_mono2 t bot_le
  have hInfKerCompKerEq : S ⊓ SubmoduleModel.Sub.comap2 (t' * t) ⊥ ⊓ SubmoduleModel.Sub.comap2 t ⊥ = S ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have hMapInfKerCompEq : (S ⊓ SubmoduleModel.Sub.comap2 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ SubmoduleModel.Sub.comap2 t' ⊥ := by
    rw [hc, SubmoduleModel.Sub.map_inf_comap]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (SubmoduleModel.Sub.map_map2 t' t S).symm
  simp only [tor, hInfKerCompKerEq, hMapInfKerCompEq, hmm]
  linarith

theorem tor_intMatrixCast_eq_tau {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    tor d S (intMatrixCast ℚ t) = A.tau2 t S := by
  simp only [tor, d.rationalVolume_intMatrixCast hS, DegreeTheory.volume3, ArithmeticModel.infKer, ArithmeticModel.mapIntMatrix]
  ring

theorem IntMatrix2.weighted_torsion_nonneg (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tau2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem tor_intMatrixCast_nonneg {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (intMatrixCast ℚ t) := by
  rw [tor_intMatrixCast_eq_tau d hS]
  exact IntMatrix2.weighted_torsion_nonneg t S

theorem IntMatrix2.int_matrix_cast_sub (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast]

theorem IntMatrix2.castMatrix_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem IntMatrix2.castMatrix_mul (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast ℚ (u * t) = intMatrixCast ℚ u * intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem IntMatrix2.action_left_inverse_on_subspace [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ u) (AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ t) x) = x := by
  have h2 := SubmoduleModel.Sub.mem_comap2.mp ((SubmoduleModel.Sub.le_iff_pointwise.mp h) hx)
  rw [IntMatrix2.int_matrix_cast_sub, IntMatrix2.castMatrix_one, AuxiliaryTheory.arithmeticAction_sub_apply, AuxiliaryTheory.arithmeticAction_one_apply, IntMatrix2.castMatrix_mul, AuxiliaryTheory.arithmeticAction_mul_apply] at h2
  simp only [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem IntMatrix2.kernel_mul_eq_bot_of_left_inverse [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (u * t - 1)) ⊥) :
    ArithmeticModel.infKer (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf] at hx
  have h1 := SubmoduleModel.Sub.mem_comap2.mp hx.2
  rw [IntMatrix2.castMatrix_mul, AuxiliaryTheory.arithmeticAction_mul_apply, IntMatrix2.action_left_inverse_on_subspace t u h hx.1] at h1
  simpa only [SubmoduleModel.Sub.val_bot2] using h1

theorem IntMatrix2.kernel_on_image_eq_bot [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (u * t - 1)) ⊥) :
    ArithmeticModel.infKer u (ArithmeticModel.mapIntMatrix t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy.1
  have h1 := SubmoduleModel.Sub.mem_comap2.mp hy.2
  rw [IntMatrix2.action_left_inverse_on_subspace t u h hx] at h1
  simp only [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem tau_eq_zero_of_left_inverse [DecidableEq ι] {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (u * t - 1)) ⊥) :
    A.tau2 t S = 0 ∧ A.tau2 u (ArithmeticModel.mapIntMatrix t S) = 0 := by
  have hl : ∀ ℓ, A.localMapDefect ℓ u (ArithmeticModel.mapIntMatrix t S) = 0 ∧ A.localMapDefect ℓ t S = 0 := by
    intro ℓ
    have hm := ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ u t S
    rw [MatrixAndDegreeTheory.localTau_eq_of_agree_on ℓ (t' := 1) (by rw [← IntMatrix2.int_matrix_cast_sub]; exact h),
      ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S, IntMatrix2.kernel_mul_eq_bot_of_left_inverse t u h,
      IntMatrix2.kernel_on_image_eq_bot t u h, ArithmeticModel.lift_bot,
      (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨MatrixAndDegreeTheory.tau_zero_of_localTau_zero fun ℓ => (hl ℓ).2, MatrixAndDegreeTheory.tau_zero_of_localTau_zero fun ℓ => (hl ℓ).1⟩

theorem tau_fromCols_eq_zero [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.Generated S)
    (hS' : A.Generated S') (t' : Matrix ι κ ℤ) (h : ArithmeticModel.mapIntMatrix t' S' ≤ S) :
    A.tau2 (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (blockSum2 S S') = 0 := by
  classical
  have hOneMatrixActsId : ArithmeticModel.mapIntMatrix (1 : Matrix ι ι ℤ) S = S := by
    simp only [ArithmeticModel.mapIntMatrix, IntMatrix2.castMatrix_one, SubmoduleModel.Sub.map_one2]
  apply MatrixAndDegreeTheory.tau_zero_of_localTau_zero
  intro ℓ
  have hp := MatrixAndDegreeTheory.localTau_eq_fromCols_add_kernel ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [hOneMatrixActsId]; exact h)
  rw [ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end ZetaTheory.Probabilistic
