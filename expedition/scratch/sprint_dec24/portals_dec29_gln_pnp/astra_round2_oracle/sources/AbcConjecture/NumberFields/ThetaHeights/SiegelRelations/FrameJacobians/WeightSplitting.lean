module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ModularTransformation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private lemma eval_pow_weight_mul {σ : Type*} [Fintype σ] (w : σ → ℕ) {φ : MvPolynomial σ ℂ}
    {m : ℕ} (hφ : IsWeightedHomogeneous w φ m) (κ : ℂ) (x : σ → ℂ) :
    eval (fun i => κ ^ w i * x i) φ = κ ^ m * eval x φ := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : ∑ i, w i * d i = m := by
    rw [← hφ (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [mul_comm]
    · simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

private lemma det_single_mul_add_one {g : ℕ} (i : Fin g) (c : ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : (single i i c * τ + 1).det = 1 + c * τ i i := by
  have h : single i i c * τ = replicateCol Unit (Pi.single i c) * replicateRow Unit (τ i) := by
    ext j k
    by_cases hj : j = i
    · subst hj
      simp [Matrix.mul_apply, Matrix.single_apply, replicateCol, replicateRow]
    · simp [Matrix.mul_apply, replicateCol, replicateRow, hj, Ne.symm hj]
  rw [h, add_comm, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_comm]

private lemma infinite_range_of_sq_eq (a : ℂ) (ha : 0 < a.im) (L : ℕ) (hL : 0 < L) (κ : ℕ → ℂ)
    (hκ : ∀ t : ℕ, κ t ^ 2 = 1 + ((L : ℂ) * t) * a) : (Set.range κ).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image norm).bddAbove
  have hb : ∀ t : ℕ, ((L : ℝ) * t) * a.im ≤ B ^ 2 := by
    intro t
    have h1 : ‖κ t‖ ≤ B := hB ⟨κ t, ⟨t, rfl⟩, rfl⟩
    have h2 : ‖κ t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ((L : ℝ) * t) * a.im ≤ ‖κ t ^ 2‖ := by
      rw [hκ t]
      calc ((L : ℝ) * t) * a.im = (1 + ((L : ℂ) * t) * a).im := by simp
        _ ≤ |(1 + ((L : ℂ) * t) * a).im| := le_abs_self _
        _ ≤ ‖1 + ((L : ℂ) * t) * a‖ := Complex.abs_im_le_norm _
    rw [norm_pow] at h3
    linarith
  have hLa : 0 < (L : ℝ) * a.im := mul_pos (by exact_mod_cast hL) ha
  obtain ⟨t, ht⟩ := exists_nat_gt (B ^ 2 / ((L : ℝ) * a.im))
  rw [div_lt_iff₀ hLa] at ht
  have := hb t
  nlinarith

private lemma eq_zero_of_infinite_roots (S : Finset ℕ) (v : ℕ → ℂ) (K : Set ℂ) (hK : K.Infinite)
    (h : ∀ κ ∈ K, ∑ n ∈ S, κ ^ n * v n = 0) {m : ℕ} (hm : m ∈ S) : v m = 0 := by
  classical
  set P : Polynomial ℂ := ∑ n ∈ S, Polynomial.C (v n) * Polynomial.X ^ n with hPdef
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hK.mono fun κ hκ => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hPdef, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h κ hκ]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have := congrArg (fun p => Polynomial.coeff p m) hP
  simpa [hPdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm] using this

theorem weightSplittingOf_holds : WeightSplittingOf := by
  intro hJC g M hg hM2 hM0 G hG m τ hτ
  classical
  obtain ⟨L, hL, hC⟩ := hJC g M hM2 hM0
  set i0 : Fin g := ⟨0, hg⟩
  set w := thetaFrameWeight g M with hwdef
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  set S := hfin.toFinset with hSdef
  have hsum : G = ∑ n ∈ S, weightedHomogeneousComponent w n G := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w G]
    exact finsum_eq_sum _ hfin
  set v : ℕ → ℂ := fun n => aeval (thetaFrameValue M τ) (weightedHomogeneousComponent w n G)
    with hvdef
  have key : ∀ t : ℕ, ∃ κ : ℂ, κ ^ 2 = 1 + ((L : ℂ) * t) * τ i0 i0 ∧
      ∑ n ∈ S, κ ^ n * v n = 0 := by
    intro t
    set Ct : Matrix (Fin g) (Fin g) ℤ := single i0 i0 ((L : ℤ) * t) with hCt
    have hsymm : Ct.IsSymm := by simp [hCt, Matrix.IsSymm, Matrix.transpose_single]
    have hdvd : ∀ i j, (L : ℤ) ∣ Ct i j := by
      intro i j
      simp only [hCt, Matrix.single_apply]
      split_ifs <;> simp
    obtain ⟨-, hsieg, κ, hκ, hθ, hW⟩ := hC Ct hsymm hdvd τ hτ
    have hmap : Ct.map (Int.cast : ℤ → ℂ) = single i0 i0 ((L : ℂ) * t) := by
      ext i j
      simp only [hCt, Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    refine ⟨κ, ?_, ?_⟩
    · rw [hκ, hmap, det_single_mul_add_one]
    · have hval : thetaFrameValue M (τ * (Ct.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) =
          fun s => κ ^ w s * thetaFrameValue M τ s := by
        funext s
        rcases s with c | f
        · simp [thetaFrameValue, hwdef, thetaFrameWeight, hθ]
        · simp [thetaFrameValue, hwdef, thetaFrameWeight, hW]
      have h0 := hG _ hsieg
      rw [hval, hsum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hvdef, aeval_eq_eval]
      rw [eval_pow_weight_mul w (weightedHomogeneousComponent_isWeightedHomogeneous n G)]
  choose κ hκ hzero using key
  have him : 0 < (τ i0 i0).im := by
    have := hτ.2.diag_pos (i := i0)
    simpa using this
  have hinf := infinite_range_of_sq_eq (τ i0 i0) him L hL κ hκ
  by_cases hm : m ∈ S
  · exact eq_zero_of_infinite_roots S v _ hinf (by rintro _ ⟨t, rfl⟩; exact hzero t) hm
  · have hcomp : weightedHomogeneousComponent w m G = 0 := by
      by_contra hne
      exact hm ((Set.Finite.mem_toFinset hfin).2 hne)
    simp [hcomp]

end AbcNumberFields.ThetaHeights
