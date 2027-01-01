import Ising.Shared.Analyticity.Polymers.PolymerDefs

/-!
# Dobrushin's criterion for abstract polymer models

If `Σ_{γ ∋ x} ‖w γ‖ · exp (α (|N[γ]| - 1)) ≤ 1 - exp (-α)` for every site `x` of `Λ`
(`ottPolymer_crit`), then for every region `R ⊆ Λ` and every `x ∈ R` the partition function
`Ξ(R)` does not vanish and `‖Ξ(R) / Ξ(R \ {x}) - 1‖ ≤ 1 - exp (-α)`.

This generalises `gasZ_ne_zero_of_polymer_bound` (`DobrushinZeroFree.lean`) from the
even-subgraph gas to arbitrary polymer models, and adds the ratio bound.
-/

namespace Ising3D

variable {V : Type*}

/-- **Dobrushin's condition** on the region `Λ` with parameter `α`: for every site `x ∈ Λ`,
`Σ_{γ ∋ x, γ ⊆ Λ} ‖w γ‖ · exp (α (|N[γ]| - 1)) ≤ 1 - exp (-α)`, where `N[γ]` is the closed
neighbourhood of `γ` in `Λ`. -/
def ottPolymer_crit [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ) (Λ : Finset V)
    (α : ℝ) : Prop :=
  ∀ x ∈ Λ, ∑ γ ∈ Λ.powerset.filter (x ∈ ·),
    ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) ≤ 1 - Real.exp (-α)

/-- Removing a set `T` of sites from `R` changes `‖Z R‖` by at most a factor `e^{α |T|}`,
provided removing one site from any subregion of `R` costs at most a factor `e^α`. -/
theorem ottPolymer_norm_sdiff_le [DecidableEq V] (Z : Finset V → ℂ) {α : ℝ} (hα : 0 ≤ α)
    {R : Finset V} (H : ∀ S ⊆ R, ∀ y ∈ S, ‖Z (S.erase y)‖ ≤ Real.exp α * ‖Z S‖)
    (T : Finset V) : ‖Z (R \ T)‖ ≤ Real.exp (α * T.card) * ‖Z R‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [Finset.card_insert_of_notMem hy, Nat.cast_succ, mul_add, mul_one, Real.exp_add,
      Finset.sdiff_insert]
    by_cases hyR : y ∈ R \ T
    · calc ‖Z ((R \ T).erase y)‖ ≤ Real.exp α * ‖Z (R \ T)‖ := H _ Finset.sdiff_subset y hyR
        _ ≤ Real.exp α * (Real.exp (α * T.card) * ‖Z R‖) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos α).le
        _ = Real.exp (α * T.card) * Real.exp α * ‖Z R‖ := by ring
    · rw [Finset.erase_eq_of_notMem hyR]
      have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα
      calc ‖Z (R \ T)‖ ≤ Real.exp (α * T.card) * 1 * ‖Z R‖ := by
            rw [mul_one]; exact ih
        _ ≤ Real.exp (α * T.card) * Real.exp α * ‖Z R‖ := by gcongr

/-- If `‖a - b‖ ≤ (1 - e^{-α}) ‖b‖` then `‖b‖ ≤ e^α ‖a‖`. -/
theorem ottPolymer_norm_le_exp_mul {a b : ℂ} {α : ℝ}
    (h : ‖a - b‖ ≤ (1 - Real.exp (-α)) * ‖b‖) : ‖b‖ ≤ Real.exp α * ‖a‖ := by
  have htri := norm_sub_norm_le b a
  rw [norm_sub_rev] at htri
  have h1 : Real.exp (-α) * ‖b‖ ≤ ‖a‖ := by linarith
  calc ‖b‖ = Real.exp α * (Real.exp (-α) * ‖b‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp α * ‖a‖ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos α).le

/-- **Dobrushin's criterion**, inductive form: under `ottPolymer_crit`, for every region
`R ⊆ Λ` the partition function does not vanish and removing a site changes it by a relative
amount at most `1 - e^{-α}`. -/
theorem ottPolymer_dobrushin [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) (R : Finset V) :
    R ⊆ Λ → ottPolymer_Xi G w R ≠ 0 ∧ ∀ x ∈ R,
      ‖ottPolymer_Xi G w R - ottPolymer_Xi G w (R.erase x)‖ ≤
        (1 - Real.exp (-α)) * ‖ottPolymer_Xi G w (R.erase x)‖ := by
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hRΛ
    have hdiff : ∀ x ∈ R, ‖ottPolymer_Xi G w R - ottPolymer_Xi G w (R.erase x)‖ ≤
        (1 - Real.exp (-α)) * ‖ottPolymer_Xi G w (R.erase x)‖ := by
      intro x hx
      have hsub : R.erase x ⊂ R := Finset.erase_ssubset hx
      have hrem := ottPolymer_norm_sdiff_le (ottPolymer_Xi G w) hα.le (R := R.erase x)
        (fun S hS y hy ↦ ottPolymer_norm_le_exp_mul
          ((ih S (hS.trans_ssubset hsub) ((hS.trans hsub.subset).trans hRΛ)).2 y hy))
      have hpoly : ∀ γ ∈ R.powerset.filter (x ∈ ·),
          ‖w γ * ottPolymer_Xi G w (ottPolymer_far G R γ)‖ ≤
            ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) *
              ‖ottPolymer_Xi G w (R.erase x)‖ := by
        intro γ hγ
        have hxγ : x ∈ γ := (Finset.mem_filter.1 hγ).2
        have hxN : x ∈ ottPolymer_nbhd G Λ γ :=
          ottPolymer_mem_nbhd.2 ⟨hRΛ hx, x, hxγ, Or.inl rfl⟩
        have h1 : ottPolymer_far G R γ = R.erase x \ (ottPolymer_nbhd G Λ γ).erase x := by
          ext y
          simp only [ottPolymer_mem_far, Finset.mem_sdiff, Finset.mem_erase, ottPolymer_mem_nbhd]
          constructor
          · rintro ⟨hyR, hy⟩
            refine ⟨⟨fun h ↦ (hy x hxγ).1 h.symm, hyR⟩, ?_⟩
            rintro ⟨-, -, u, hu, h | h⟩
            · exact (hy u hu).1 h
            · exact (hy u hu).2 h
          · rintro ⟨⟨hyx, hyR⟩, hy⟩
            exact ⟨hyR, fun u hu ↦ ⟨fun h ↦ hy ⟨hyx, hRΛ hyR, u, hu, Or.inl h⟩,
              fun h ↦ hy ⟨hyx, hRΛ hyR, u, hu, Or.inr h⟩⟩⟩
        have h2 : (((ottPolymer_nbhd G Λ γ).erase x).card : ℝ) =
            (ottPolymer_nbhd G Λ γ).card - 1 := by
          rw [Finset.card_erase_of_mem hxN, Nat.cast_sub (Finset.card_pos.2 ⟨x, hxN⟩),
            Nat.cast_one]
        rw [norm_mul, h1, mul_assoc]
        gcongr
        rw [← h2]
        exact hrem _
      have hmono : ∑ γ ∈ R.powerset.filter (x ∈ ·),
          ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) ≤
          ∑ γ ∈ Λ.powerset.filter (x ∈ ·),
            ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.powerset_mono.2 hRΛ))
          fun γ _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      rw [ottPolymer_Xi_eq_erase_add_sum G w R x, add_sub_cancel_left]
      calc _ ≤ ∑ γ ∈ R.powerset.filter (x ∈ ·),
              ‖w γ * ottPolymer_Xi G w (ottPolymer_far G R γ)‖ := norm_sum_le _ _
        _ ≤ ∑ γ ∈ R.powerset.filter (x ∈ ·), ‖w γ‖ *
              Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) *
                ‖ottPolymer_Xi G w (R.erase x)‖ := Finset.sum_le_sum hpoly
        _ = (∑ γ ∈ R.powerset.filter (x ∈ ·), ‖w γ‖ *
              Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1))) *
                ‖ottPolymer_Xi G w (R.erase x)‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmono.trans (hcrit x (hRΛ hx))) (norm_nonneg _)
    refine ⟨?_, hdiff⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [ottPolymer_Xi_empty]
    · intro h0
      have hsub : R.erase x ⊂ R := Finset.erase_ssubset hx
      have hne := (ih _ hsub (hsub.subset.trans hRΛ)).1
      have h := ottPolymer_norm_le_exp_mul (hdiff x hx)
      rw [h0, norm_zero, mul_zero] at h
      exact hne (norm_le_zero_iff.1 h)

/-- **Dobrushin's criterion, zero-freeness**: `Ξ(R) ≠ 0` for every region `R ⊆ Λ`. -/
theorem ottPolymer_Xi_ne_zero [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) {R : Finset V}
    (hR : R ⊆ Λ) : ottPolymer_Xi G w R ≠ 0 :=
  (ottPolymer_dobrushin G w hα hcrit R hR).1

/-- **Dobrushin's criterion, ratio bound**: `‖Ξ(R) / Ξ(R \ {x}) - 1‖ ≤ 1 - e^{-α}` for every
region `R ⊆ Λ` and every site `x ∈ R`. -/
theorem ottPolymer_norm_ratio_sub_one_le [DecidableEq V] (G : SimpleGraph V) (w : Finset V → ℂ)
    {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α) {R : Finset V}
    (hR : R ⊆ Λ) {x : V} (hx : x ∈ R) :
    ‖ottPolymer_Xi G w R / ottPolymer_Xi G w (R.erase x) - 1‖ ≤ 1 - Real.exp (-α) := by
  have hne : ottPolymer_Xi G w (R.erase x) ≠ 0 :=
    ottPolymer_Xi_ne_zero G w hα hcrit ((Finset.erase_subset x R).trans hR)
  rw [div_sub_one hne, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
  exact (ottPolymer_dobrushin G w hα hcrit R hR).2 x hx

/-- The ratio bound of Dobrushin's criterion for adding a site `x ∉ S`:
`‖Ξ(S ∪ {x}) / Ξ(S) - 1‖ ≤ 1 - e^{-α}`. -/
theorem ottPolymer_norm_ratio_insert_sub_one_le [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℂ) {Λ : Finset V} {α : ℝ} (hα : 0 < α) (hcrit : ottPolymer_crit G w Λ α)
    {S : Finset V} {x : V} (hx : x ∉ S) (hS : insert x S ⊆ Λ) :
    ‖ottPolymer_Xi G w (insert x S) / ottPolymer_Xi G w S - 1‖ ≤ 1 - Real.exp (-α) := by
  have h := ottPolymer_norm_ratio_sub_one_le G w hα hcrit hS (Finset.mem_insert_self x S)
  rwa [Finset.erase_insert hx] at h

end Ising3D
