import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem height_zero_eq_zero : AbcVojtaHyperbolicity.ht (0 : F) = 0 := by
  simp [AbcVojtaHyperbolicity.ht]

private theorem height_one_eq_zero : AbcVojtaHyperbolicity.ht (1 : F) = 0 := by
  simp [AbcVojtaHyperbolicity.ht]

private theorem ht_neg_one : AbcVojtaHyperbolicity.ht (-1 : F) = 0 := by
  simp [AbcVojtaHyperbolicity.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem ne_zero_one_neg_one_of_five_le_height (X : F) (h : 5 ≤ AbcVojtaHyperbolicity.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [height_zero_eq_zero] at h; norm_num at h
  · rw [height_one_eq_zero] at h; norm_num at h
  · rw [ht_neg_one] at h; norm_num at h

private theorem map_psi_eq_complexPsi (φ : F →+* ℂ) (X : F) : φ (psi X) = complexPsi (φ X) := by
  simp only [psi, complexPsi, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem emb_iter (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (psi^[k] X) = complexPsi^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_psi_eq_complexPsi, ih]

private theorem card_infinitePlace_le_finrank₂ : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem exists_iterate_complexPsi_norm_le (x : F) (hC : PsiComplex) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖complexPsi^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra hne
  push_neg at hne
  choose g hg using fun i : Fin (finrank ℚ F + 1) => hne (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have hv : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := card_infinitePlace_le_finrank₂ (F := F)
  omega

end

private theorem two_mul_sixteen_pow_le_exp (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have e3 : (16 : ℝ) ≤ Real.exp 3 := by
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem height_sub_radical_le_iterate_psi (hH : PsiHeight) (hN : PsiRadical) (x : F) (hx : 5 ≤ AbcVojtaHyperbolicity.ht x) (k : ℕ) :
    5 ≤ AbcVojtaHyperbolicity.ht (psi^[k] x) ∧ AbcVojtaHyperbolicity.ht x ≤ AbcVojtaHyperbolicity.ht (psi^[k] x) ∧
    AbcVojtaHyperbolicity.ht (psi^[k] x) + 5 ≤ 2 ^ k * (AbcVojtaHyperbolicity.ht x + 5) ∧
    AbcVojtaHyperbolicity.ht x - AbcVojtaHyperbolicity.normalizedLogRadical x - 7 * k ≤ AbcVojtaHyperbolicity.ht (psi^[k] x) - AbcVojtaHyperbolicity.normalizedLogRadical (psi^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, hup, hdef⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_one_neg_one_of_five_le_height _ h5
    have hH' := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [hH'.1], by linarith [hH'.1], ?_, by linarith [hH'.1, hN']⟩
    rw [pow_succ]
    linarith [hH'.2]

end

theorem boundedOf : BoundedOf := by
  unfold BoundedOf Bounded
  intro hH hN hC F _ _ x δ hδ0 hδ1 hrad hx
  obtain ⟨k, hk, hw⟩ := exists_iterate_complexPsi_norm_le x hC
  obtain ⟨h5, hle, hup, hdef⟩ := height_sub_radical_le_iterate_psi hH hN x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_one_neg_one_of_five_le_height _ h5
  refine ⟨psi^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (psi^[k] x), emb_iter]
    exact (hw w).trans (two_mul_sixteen_pow_le_exp _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcVojtaHyperbolicity.ht x + 5 := by linarith
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcVojtaHyperbolicity.ht (psi^[k] x) ≤ 2 ^ finrank ℚ F * (AbcVojtaHyperbolicity.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right h2k hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcVojtaHyperbolicity.ht (psi^[k] x) ≤ δ * (AbcVojtaHyperbolicity.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcVojtaHyperbolicity.ht (psi^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcVojtaHyperbolicity.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcVojtaHyperbolicity.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcVojtaHyperbolicity.ht x := mul_nonneg hδ0 (by linarith)
    nlinarith

end AbcNumberFields.F
