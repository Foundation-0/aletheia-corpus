import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open NumberField Module AbcNumberFields.UniformInequality

variable {F : Type} [Field F] [NumberField F]

private theorem logRootDisc_nonneg' : 0 ≤ logRootDisc F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_basisLoss_le : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ fieldLoss F := by
  have := logRootDisc_nonneg' (F := F)
  unfold fieldLoss
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem fieldLoss_nonneg' : 0 ≤ fieldLoss F :=
  le_trans (by positivity) (log_basisLoss_le (F := F))

private theorem two_pow_clog_le (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_embedding_none {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem logHouse_one₂ : lh (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [lh, h]

private theorem logHouse_zero : lh (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [lh, h]

private theorem house_le_exp_logHouse₂ (x : 𝓞 F) : house (x : F) ≤ Real.exp (lh x) := by
  rw [lh, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem logHouse_goodBasis_le_fieldLoss {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : IsGoodBasis F ω)
    (j : Fin (finrank ℚ F)) : lh (ω j) ≤ fieldLoss F := by
  have hS : 1 ≤ basisLoss F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp logRootDisc_nonneg'
  calc lh (ω j) ≤ Real.log (basisLoss F * Real.exp (logRootDisc F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.house_le j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDisc F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, basisLoss, Real.log_exp]
    _ ≤ fieldLoss F := by
        unfold fieldLoss
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem existsSpanningOf : ExistsSpanningOf := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hd0 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_embedding_none (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), two_pow_clog_le _ hd0, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact logHouse_one₂.trans_le fieldLoss_nonneg'
      | some j => exact logHouse_goodBasis_le_fieldLoss hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, logHouse_zero]
      exact fieldLoss_nonneg'
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (fieldLoss F + lh x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : basisLoss F ≤ Real.exp (fieldLoss F) :=
            Real.exp_le_exp.2 log_basisLoss_le
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ basisLoss F * house (x : F) := hω.repr_le x j
            _ ≤ Real.exp (fieldLoss F) * Real.exp (lh x) :=
              mul_le_mul hS (house_le_exp_logHouse₂ x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (fieldLoss F + lh x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end AbcNumberFields.DegreeFree.Layer.Bounded
