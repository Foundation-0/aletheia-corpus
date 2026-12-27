/-- Two-way chain of `M + 1` oscillators with edge phases `psi`: a common frequency exists
iff every cumulative detuning stays within `K`. -/
theorem bidirectional_lock_iff {M : ℕ} {K Ω : ℝ} (hK : 0 < K) (ω : ℕ → ℝ) :
    (∃ ψ : ℕ → ℝ, ∀ i ≤ M, ω i + (if i < M then K * Real.sin (ψ i) else 0)
        - (if 0 < i then K * Real.sin (ψ (i - 1)) else 0) = Ω)
      ↔ ∑ j ∈ Finset.range (M + 1), (ω j - Ω) = 0 ∧
        ∀ i < M, |∑ j ∈ Finset.range (i + 1), (ω j - Ω)| ≤ K := by
  constructor
  · rintro ⟨ψ, h⟩
    have key : ∀ i < M, ∑ j ∈ Finset.range (i + 1), (ω j - Ω) = -(K * Real.sin (ψ i)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := h 0 (by omega)
        simp only [hi, ite_true, lt_irrefl, ite_false, sub_zero] at this
        simp; linarith
      | succ i ih =>
        intro hi
        have h1 := h (i + 1) (by omega)
        simp only [hi, ite_true, Nat.succ_pos, Nat.add_sub_cancel] at h1
        rw [Finset.sum_range_succ, ih (by omega)]; linarith
    refine ⟨?_, fun i hi => ?_⟩
    · have h1 := h M le_rfl
      simp only [lt_irrefl, ite_false, add_zero] at h1
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp at h1 ⊢; linarith
      · have h2 := key (M - 1) (by omega)
        rw [Nat.sub_add_cancel hM] at h2
        simp only [hM, ite_true] at h1
        rw [h2]; linarith
    · rw [key i hi, abs_neg, abs_mul, abs_of_pos hK]
      exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one _)
  · rintro ⟨h0, h⟩
    set S : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (i + 1), (ω j - Ω) with hS
    have hsin : ∀ i < M, K * Real.sin (Real.arcsin (-S i / K)) = -S i := by
      intro i hi
      have := abs_le.1 (h i hi)
      rw [Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith [this.2])
        (by rw [div_le_iff₀ hK]; linarith [this.1])]
      field_simp
    refine ⟨fun i => Real.arcsin (-S i / K), fun i hi => ?_⟩
    have hstep : ∀ i, S (i + 1) = S i + (ω (i + 1) - Ω) := fun i => Finset.sum_range_succ _ _
    have hS0 : S 0 = ω 0 - Ω := by simp [hS]
    have hSM : S M = 0 := h0
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · subst h1
      by_cases hM : 0 < M
      · simp only [hM, ite_true, lt_irrefl, ite_false]; rw [hsin 0 hM]; linarith
      · have : M = 0 := by omega
        subst this
        simp only [lt_irrefl, ite_false]; linarith
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have h2 := hsin l (by omega)
      have h3 := hstep l
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel]
      rw [h2]
      by_cases hM : l + 1 < M
      · simp only [hM, ite_true]; rw [hsin _ hM]; linarith
      · have : l + 1 = M := by omega
        rw [this] at h3 ⊢
        simp only [lt_irrefl, ite_false]; linarith
