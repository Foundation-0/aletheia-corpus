import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Casts

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev cl {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem cl_bd {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : cl (bd A *ᵥ x) j = A *ᵥ cl x j := by
  ext i
  simp [bd, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem om_bd_eq_sum (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : om (bd E) x y = ∑ j, om E (cl x j) (cl y j) := by
  have : (bd E).map (Int.cast : ℤ → ℝ) = bd (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [om, this, ← cl_bd, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem nsq_bd_eq_sum (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    nsq (bd E) (bd J) x = ∑ j, nsq E J (cl x j) := by simp only [nsq, om_bd_eq_sum, cl_bd]

theorem expChar_om_bd_eq_prod_columns (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    ee (om (bd E) x y / 2) = ∏ j, ee (om E (cl x j) (cl y j) / 2) := by
  simp only [ee, om_bd_eq_sum, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem tr_bd (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    Tr (bd E) y (pw θ) p = ∏ j, Tr E (cl y j) θ (cl p j) := by
  simp only [Tr, expChar_om_bd_eq_prod_columns, Finset.prod_mul_distrib]
  rfl

theorem bd_sq {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : bd A * bd A = -1 := by
  rw [bd, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem pol_bd {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : Pol E J) : Pol (bd E) (bd J) where
  skew := by
    rw [bd, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.skew)
  uni := by
    rw [bd, det_blockDiagonal, Finset.prod_const]
    exact h.uni.pow _
  sq := bd_sq h.sq
  sym x y := by simp only [om_bd_eq_sum, cl_bd, h.sym (cl x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [nsq_bd_eq_sum]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (cl x l) 0
    exacts [by simp [e, nsq, om], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem prod_le_exp {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem th_bd {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : IsNormalThetaFunction E J θ) : IsNormalThetaFunction (bd E) (bd J) (pw θ) := by
  refine ⟨pol_bd T.pol, ⟨continuous_finset_prod _ fun j _ => T.hol.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (cl x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.hol.ent (cl q j) (cl w j) using 2 with t
    rw [tr_bd, nsq_bd_eq_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [cs, ← cl_bd]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ Tr E (cl (zv a) j) θ = s • θ := fun j =>
      (T.per (cl a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : Tr (bd E) (zv a) (pw θ) = (∏ j, s j) • pw θ := funext fun p => by
      simp only [tr_bd, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem d5 : D5 := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, bd_vc x y⟩, pol_bd, fun h => ⟨bd_sq h.1, fun p q => ?_⟩, th_bd,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a N0 => .prod _ fun j _ => D.int N (cl a j) N0,
      fun σ N a N0 => ?_, fun x => prod_le_exp fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (cl a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [om_bd_eq_sum, Matrix.mul_assoc]
    simp [om, Matrix.trace, mul_apply, dotProduct, mulVec, vc, qr, zq]
  · rw [bd, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [pw, map_prod]
    exact prod_le_exp fun j => D.conj σ N (cl a j) N0
  · rw [pw, map_prod, tr_bd, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (cl a j)).trans (by rw [← cl_bd]; rfl)
  · rw [expChar_om_bd_eq_prod_columns, expChar_om_bd_eq_prod_columns, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (cl a j) (cl b j)).trans (by rw [← cl_bd, ← cl_bd]; rfl)

end MumfordTateComplexity
