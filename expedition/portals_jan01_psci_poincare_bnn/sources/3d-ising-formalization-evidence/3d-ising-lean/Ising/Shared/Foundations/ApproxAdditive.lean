import Ising.Shared.Foundations.Prelude

/-!
# Approximately additive sequences

If `|u (m + n) - u m - u n| ≤ c` for all `m, n`, then `u n / n` converges to some `l` and
`|u n - n l| ≤ c` for all `n` (Fekete's lemma with a bounded defect).
-/

open Filter Topology

namespace Ising3D

/-- One-sided Fekete bound: for an approximately additive sequence, `u n / n` converges to
some `l` with `n * l - c ≤ u n` for every `n ≠ 0`. -/
theorem exists_tendsto_div_and_le_of_approxAdditive (u : ℕ → ℝ) (c : ℝ)
    (h : ∀ m n : ℕ, |u (m + n) - u m - u n| ≤ c) :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 l) ∧
      ∀ n : ℕ, n ≠ 0 → n * l - c ≤ u n := by
  set v : ℕ → ℝ := fun n ↦ u n + c
  have hsub : Subadditive v := by
    intro m n
    have := (abs_le.mp (h m n)).2
    simp only [v]
    linarith
  have hlow : ∀ n : ℕ, (n : ℝ) * (u 1 - c) ≤ v n := by
    intro n
    induction n with
    | zero =>
      have := (abs_le.mp (h 0 0)).2
      simp only [v, Nat.cast_zero, zero_mul, add_zero] at this ⊢
      linarith
    | succ n ih =>
      have := (abs_le.mp (h n 1)).1
      simp only [v, Nat.cast_succ] at ih this ⊢
      linarith
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ v n / n) := by
    refine ⟨min 0 (u 1 - c), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine (min_le_right _ _).trans ((le_div_iff₀ hn').mpr ?_)
      linarith [hlow n]
  refine ⟨hsub.lim, ?_, fun n hn ↦ ?_⟩
  · have := (hsub.tendsto_lim hbdd).sub (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [v]
    rw [add_div, add_sub_cancel_right]
  · have := hsub.lim_le_div hbdd hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [le_div_iff₀ hn'] at this
    simp only [v] at this
    linarith

/-- Fekete's lemma with a bounded additive defect. -/
theorem exists_tendsto_div_of_approxAdditive (u : ℕ → ℝ) (c : ℝ)
    (h : ∀ m n : ℕ, |u (m + n) - u m - u n| ≤ c) :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 l) ∧ ∀ n : ℕ, |u n - n * l| ≤ c := by
  obtain ⟨l, hl, hle⟩ := exists_tendsto_div_and_le_of_approxAdditive u c h
  obtain ⟨l', hl', hle'⟩ := exists_tendsto_div_and_le_of_approxAdditive (fun n ↦ -u n) c
    fun m n ↦ by
      rw [← abs_neg]
      convert h m n using 2
      ring
  have hneg : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (-l')) := by
    simpa only [neg_div, neg_neg] using hl'.neg
  have heq : l = -l' := tendsto_nhds_unique hl hneg
  subst heq
  refine ⟨-l', hl, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using h 0 0
  · have h1 := hle n hn
    have h2 := hle' n hn
    rw [abs_le]
    constructor <;> linarith

end Ising3D
