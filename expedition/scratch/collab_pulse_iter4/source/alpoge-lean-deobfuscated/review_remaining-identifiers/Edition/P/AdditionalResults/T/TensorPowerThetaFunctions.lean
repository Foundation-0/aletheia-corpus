/- Reading edition
Shows that block-diagonal extensions of the symplectic form and complex structure split
column by column, so tensor powers of theta functions remain theta functions with product
bounds and compatible Galois actions.
-/

import P.AdditionalResults.M.MatrixCastsAndTensorPairingBounds

set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev valClosure {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem rowSchedule_mulVec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : valClosure (rowSchedule A *ᵥ x) j = A *ᵥ valClosure x j := by
  ext i
  simp [rowSchedule, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem pairing_rowSchedule_sum (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : logDeriv2 (rowSchedule E) x y = ∑ j, logDeriv2 E (valClosure x j) (valClosure y j) := by
  have : (rowSchedule E).map (Int.cast : ℤ → ℝ) = rowSchedule (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [logDeriv2, this, ← rowSchedule_mulVec_apply, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem quadForm_blockDiagonal_sum (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    normSq2 (rowSchedule E) (rowSchedule J) x = ∑ j, normSq2 E J (valClosure x j) := by simp only [normSq2, pairing_rowSchedule_sum, rowSchedule_mulVec_apply]

theorem expTwoPiI_blockPairing_prod (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    hIdem4 (logDeriv2 (rowSchedule E) x y / 2) = ∏ j, hIdem4 (logDeriv2 E (valClosure x j) (valClosure y j) / 2) := by
  simp only [hIdem4, pairing_rowSchedule_sum, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem shift_tensorPow_eq_prod (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    twistedTranslate (rowSchedule E) y (scale2 θ) p = ∏ j, twistedTranslate E (valClosure y j) θ (valClosure p j) := by
  simp only [twistedTranslate, expTwoPiI_blockPairing_prod, Finset.prod_mul_distrib]
  rfl

theorem rowSchedule_mul_self_eq_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : rowSchedule A * rowSchedule A = -1 := by
  rw [rowSchedule, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem rowSchedule_compat {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : ArithmeticCompatibleForms E J) : ArithmeticCompatibleForms (rowSchedule E) (rowSchedule J) where
  fiberPerm := by
    rw [rowSchedule, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.fiberPerm)
  wittVariables := by
    rw [rowSchedule, det_blockDiagonal, Finset.prod_const]
    exact h.wittVariables.pow _
  sq := rowSchedule_mul_self_eq_neg_one h.sq
  sym x y := by simp only [pairing_rowSchedule_sum, rowSchedule_mulVec_apply, h.sym (valClosure x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [quadForm_blockDiagonal_sum]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (valClosure x l) 0
    exacts [by simp [e, normSq2, logDeriv2], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem norm_prod_le_exp_card_mul {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem thetaChar_tensorPow {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : thetaChar E J θ) : thetaChar (rowSchedule E) (rowSchedule J) (scale2 θ) := by
  refine ⟨rowSchedule_compat T.right_base_of_compatible_forms, ⟨continuous_finset_prod _ fun j _ => T.holomorphic.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (valClosure x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.holomorphic.partitionEntropy (valClosure q j) (valClosure w j) using 2 with t
    rw [shift_tensorPow_eq_prod, quadForm_blockDiagonal_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [degreeBlock, ← rowSchedule_mulVec_apply]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ twistedTranslate E (valClosure (augmentedCoords a) j) θ = s • θ := fun j =>
      (T.remaining_condition (valClosure a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : twistedTranslate (rowSchedule E) (augmentedCoords a) (scale2 θ) = (∏ j, s j) • scale2 θ := funext fun p => by
      simp only [shift_tensorPow_eq_prod, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem thetaTensorPowerProperties_holds : ThetaTensorPowerProperties := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, blockDiagonal_mulVec_flatten x y⟩, rowSchedule_compat, fun h => ⟨rowSchedule_mul_self_eq_neg_one h.1, fun p q => ?_⟩, thetaChar_tensorPow,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a hPos13 => .prod _ fun j _ => D.int N (valClosure a j) hPos13,
      fun σ N a hPos13 => ?_, fun x => norm_prod_le_exp_card_mul fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (valClosure a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [pairing_rowSchedule_sum, Matrix.mul_assoc]
    simp [logDeriv2, Matrix.trace, mul_apply, dotProduct, mulVec, flattenMatrix, realMatrix, queryKey]
  · rw [rowSchedule, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [scale2, map_prod]
    exact norm_prod_le_exp_card_mul fun j => D.conj σ N (valClosure a j) hPos13
  · rw [scale2, map_prod, shift_tensorPow_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (valClosure a j)).trans (by rw [← rowSchedule_mulVec_apply]; rfl)
  · rw [expTwoPiI_blockPairing_prod, expTwoPiI_blockPairing_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (valClosure a j) (valClosure b j)).trans (by rw [← rowSchedule_mulVec_apply, ← rowSchedule_mulVec_apply]; rfl)

end ThetaMatrixArithmetic
