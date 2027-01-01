import Ising.Shared.Foundations.Prelude

/-!
# Bubble divergence, stage S10b (L9): a real-analysis decay lemma

`bubble_decay_tendsto` (referee L9, proved): if `g : ℕ → ℝ` is antitone and nonnegative with
`Σ_k k² g(k)² < ∞`, and `χ_m² ≤ (2m + 1)³ B`, then the right side of the averaged inequality
(*'), divided by `N + 1`, tends to `0`.

Steps: `bubble_decay_block` (a dyadic block of the series dominates `(m + 1)³ g(2m + 1)²`),
`bubble_decay_cube` (`(k + 1)³ g(k)² → 0`), `bubble_decay_sum_bound` (Cauchy–Schwarz for the
near sum), `bubble_decay_of_sq` (a nonnegative sequence with null squares is null).
-/

open Filter Topology

namespace Ising3D

/-- Dyadic block bound: the block `[m + 1, 2 m + 2)` of the series `∑ k² g(k)²` dominates
`(m + 1)³ g(2 m + 1)²` when `g` is nonnegative and antitone. -/
theorem bubble_decay_block (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hga : Antitone g) (m : ℕ) :
    ((m : ℝ) + 1) ^ 3 * g (2 * m + 1) ^ 2 ≤
      ∑ k ∈ Finset.range (2 * m + 2), (k : ℝ) ^ 2 * g k ^ 2 -
        ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2 * g k ^ 2 := by
  rw [← Finset.sum_Ico_eq_sub _ (by omega : m + 1 ≤ 2 * m + 2)]
  have hcard : 2 * m + 2 - (m + 1) = m + 1 := by omega
  calc ((m : ℝ) + 1) ^ 3 * g (2 * m + 1) ^ 2
      = ∑ _k ∈ Finset.Ico (m + 1) (2 * m + 2), ((m : ℝ) + 1) ^ 2 * g (2 * m + 1) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, hcard, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), (k : ℝ) ^ 2 * g k ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have h1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
        have h2 : g (2 * m + 1) ≤ g k := hga (by omega)
        have h3 := hg0 (2 * m + 1)
        gcongr

/-- If `g` is nonnegative, antitone and `∑ k² g(k)²` converges, then `(k + 1)³ g(k)² → 0`. -/
theorem bubble_decay_cube (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hga : Antitone g)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * g k ^ 2) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 3 * g k ^ 2) atTop (𝓝 0) := by
  have hP := hsum.hasSum.tendsto_sum_nat
  have h1 := hP.comp (tendsto_atTop_atTop.2 fun b ↦
    (⟨b, fun a ha ↦ by omega⟩ : ∃ i, ∀ a, i ≤ a → b ≤ 2 * (a / 2) + 2))
  have h2 := hP.comp (tendsto_atTop_atTop.2 fun b ↦
    (⟨2 * b, fun a ha ↦ by omega⟩ : ∃ i, ∀ a, i ≤ a → b ≤ a / 2 + 1))
  have h3 : Tendsto (fun k : ℕ ↦ 27 *
      (∑ i ∈ Finset.range (2 * (k / 2) + 2), (i : ℝ) ^ 2 * g i ^ 2 -
        ∑ i ∈ Finset.range (k / 2 + 1), (i : ℝ) ^ 2 * g i ^ 2)) atTop (𝓝 0) := by
    simpa using (h1.sub h2).const_mul 27
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h3
  have hb := bubble_decay_block g hg0 hga (k / 2)
  have hk1 : g (k + 1) ≤ g (2 * (k / 2) + 1) := hga (by omega)
  have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * (((k / 2 : ℕ) : ℝ) + 1) := by
    have : k + 1 + 1 ≤ 3 * (k / 2 + 1) := by omega
    exact_mod_cast this
  have hk3 := hg0 (k + 1)
  calc (((k + 1 : ℕ) : ℝ) + 1) ^ 3 * g (k + 1) ^ 2
      ≤ (3 * (((k / 2 : ℕ) : ℝ) + 1)) ^ 3 * g (2 * (k / 2) + 1) ^ 2 := by gcongr
    _ = 27 * ((((k / 2 : ℕ) : ℝ) + 1) ^ 3 * g (2 * (k / 2) + 1) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- A nonnegative real sequence whose square is dominated by a null sequence is null. -/
theorem bubble_decay_of_sq (x y : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hxy : ∀ n, x n ^ 2 ≤ y n)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have hs : Tendsto (fun n ↦ Real.sqrt (y n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hy
    rwa [Real.sqrt_zero] at h
  exact squeeze_zero hx (fun n ↦ (le_abs_self _).trans (Real.abs_le_sqrt (hxy n))) hs

/-- Cauchy–Schwarz bound for the near sum: `(∑_{j < n} j g(2 j - 2))² ≤ n C` with `C`
independent of `n`. -/
theorem bubble_decay_sum_bound (g : ℕ → ℝ)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * g k ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (j : ℝ) * g (2 * j - 2)) ^ 2 ≤ (n : ℝ) * C := by
  have hs : Summable fun j : ℕ ↦ ((j : ℝ) * g (2 * j - 2)) ^ 2 := by
    refine (summable_nat_add_iff 2).1 ?_
    have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 2 := fun a b h ↦ by
      simp only at h
      omega
    refine Summable.of_nonneg_of_le (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
      (hsum.comp_injective hinj)
    have e : 2 * (j + 2) - 2 = 2 * j + 2 := by omega
    simp only [Function.comp, e]
    push_cast
    rw [mul_pow]
    gcongr
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine ⟨∑' j : ℕ, ((j : ℝ) * g (2 * j - 2)) ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _,
    fun n ↦ ?_⟩
  calc (∑ j ∈ Finset.range n, (j : ℝ) * g (2 * j - 2)) ^ 2
      ≤ ((Finset.range n).card : ℝ) *
          ∑ j ∈ Finset.range n, ((j : ℝ) * g (2 * j - 2)) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (n : ℝ) * ∑' j : ℕ, ((j : ℝ) * g (2 * j - 2)) ^ 2 := by
        rw [Finset.card_range]
        gcongr
        exact hs.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

/-- **The decay lemma** (referee L9): for `g` antitone, nonnegative, with `Σ_k k² g(k)² < ∞`,
and `0 ≤ χ_m`, `χ_m² ≤ (2m + 1)³ B`,
`(6 (N + 1) χ_{2N} g(N - 1) + 12 (4N + 1)² g(⌈N/2⌉) Σ_{j ≤ 2N} j g(2j - 2)) / (N + 1) → 0`. -/
theorem bubble_decay_tendsto (g : ℕ → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hga : Antitone g)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * g k ^ 2) (χ : ℕ → ℝ) (B : ℝ)
    (hχ0 : ∀ m, 0 ≤ χ m) (hχ : ∀ m, χ m ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 3 * B) :
    Tendsto (fun N : ℕ ↦
        (6 * ((N : ℝ) + 1) * χ (2 * N) * g (N - 1) +
          12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) *
            ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2)) / ((N : ℝ) + 1))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := bubble_decay_sum_bound g hsum
  have hw := bubble_decay_cube g hg0 hga hsum
  have hB : 0 ≤ B := by
    have h := hχ 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul] at h
    exact (sq_nonneg _).trans h
  -- the far term
  have hA : Tendsto (fun N : ℕ ↦ 6 * χ (2 * N) * g (N - 1)) atTop (𝓝 0) := by
    have hy : Tendsto (fun N : ℕ ↦ 4500 * B * ((((N - 1 : ℕ) : ℝ) + 1) ^ 3 * g (N - 1) ^ 2))
        atTop (𝓝 0) := by
      simpa using (hw.comp (tendsto_sub_atTop_nat 1)).const_mul (4500 * B)
    refine bubble_decay_of_sq _ _
      (fun N ↦ mul_nonneg (mul_nonneg (by norm_num) (hχ0 _)) (hg0 _)) (fun N ↦ ?_) hy
    have h1 := hχ (2 * N)
    push_cast at h1
    have h2 : 4 * (N : ℝ) + 1 ≤ 5 * (((N - 1 : ℕ) : ℝ) + 1) := by
      have : 4 * N + 1 ≤ 5 * ((N - 1) + 1) := by omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ 4 * (N : ℝ) + 1 := by positivity
    calc (6 * χ (2 * N) * g (N - 1)) ^ 2
        = 36 * χ (2 * N) ^ 2 * g (N - 1) ^ 2 := by ring
      _ ≤ 36 * ((2 * (2 * (N : ℝ)) + 1) ^ 3 * B) * g (N - 1) ^ 2 := by gcongr
      _ = 36 * B * ((4 * (N : ℝ) + 1) ^ 3 * g (N - 1) ^ 2) := by ring
      _ ≤ 36 * B * ((5 * (((N - 1 : ℕ) : ℝ) + 1)) ^ 3 * g (N - 1) ^ 2) := by gcongr
      _ = 4500 * B * ((((N - 1 : ℕ) : ℝ) + 1) ^ 3 * g (N - 1) ^ 2) := by ring
  -- the near term
  have hR : Tendsto (fun N : ℕ ↦ 12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) *
      (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2)) / ((N : ℝ) + 1))
      atTop (𝓝 0) := by
    have hy : Tendsto (fun N : ℕ ↦ 589824 * C *
        (((((N + 1) / 2 : ℕ) : ℝ) + 1) ^ 3 * g ((N + 1) / 2) ^ 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (N + 1) / 2) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun a ha ↦ by omega⟩
      simpa using (hw.comp hdiv).const_mul (589824 * C)
    have hQ0 : ∀ N : ℕ, 0 ≤ ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2) :=
      fun N ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (hg0 _)
    refine bubble_decay_of_sq _ _ (fun N ↦ ?_) (fun N ↦ ?_) hy
    · have := hQ0 N
      have := hg0 ((N + 1) / 2)
      positivity
    · set Q := ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2) with hQ
      have hQ1 : 0 ≤ Q := hQ0 N
      have hQ2 : Q ^ 2 ≤ (2 * (N : ℝ) + 1) * C := by
        have := hC (2 * N + 1)
        push_cast at this
        exact this
      have hg1 := hg0 ((N + 1) / 2)
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hk : (N : ℝ) + 1 ≤ 2 * ((((N + 1) / 2 : ℕ) : ℝ) + 1) := by
        have : N + 1 ≤ 2 * ((N + 1) / 2 + 1) := by omega
        exact_mod_cast this
      have hx : 12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) * Q / ((N : ℝ) + 1) ≤
          192 * ((N : ℝ) + 1) * (g ((N + 1) / 2) * Q) := by
        rw [div_le_iff₀ (by positivity)]
        have h4 : 12 * (4 * (N : ℝ) + 1) ^ 2 ≤ 192 * ((N : ℝ) + 1) * ((N : ℝ) + 1) := by
          nlinarith
        calc 12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) * Q
            = 12 * (4 * (N : ℝ) + 1) ^ 2 * (g ((N + 1) / 2) * Q) := by ring
          _ ≤ 192 * ((N : ℝ) + 1) * ((N : ℝ) + 1) * (g ((N + 1) / 2) * Q) := by gcongr
          _ = _ := by ring
      have hx0 : 0 ≤ 12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) * Q / ((N : ℝ) + 1) := by
        positivity
      calc (12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) * Q / ((N : ℝ) + 1)) ^ 2
          ≤ (192 * ((N : ℝ) + 1) * (g ((N + 1) / 2) * Q)) ^ 2 := by gcongr
        _ = 36864 * ((N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) ^ 2 * Q ^ 2 := by ring
        _ ≤ 36864 * ((N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) ^ 2 * ((2 * (N : ℝ) + 1) * C) := by
            gcongr
        _ ≤ 36864 * ((N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) ^ 2 *
              ((2 * ((N : ℝ) + 1)) * C) := by
            gcongr
            linarith
        _ = 73728 * C * (((N : ℝ) + 1) ^ 3 * g ((N + 1) / 2) ^ 2) := by ring
        _ ≤ 73728 * C * ((2 * ((((N + 1) / 2 : ℕ) : ℝ) + 1)) ^ 3 * g ((N + 1) / 2) ^ 2) := by
            gcongr
        _ = 589824 * C * (((((N + 1) / 2 : ℕ) : ℝ) + 1) ^ 3 * g ((N + 1) / 2) ^ 2) := by ring
  have hfun : (fun N : ℕ ↦
      (6 * ((N : ℝ) + 1) * χ (2 * N) * g (N - 1) +
        12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) *
          ∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2)) / ((N : ℝ) + 1)) =
      fun N : ℕ ↦ 6 * χ (2 * N) * g (N - 1) +
        12 * (4 * (N : ℝ) + 1) ^ 2 * g ((N + 1) / 2) *
          (∑ j ∈ Finset.range (2 * N + 1), (j : ℝ) * g (2 * j - 2)) / ((N : ℝ) + 1) := by
    funext N
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hfun]
  simpa using hA.add hR

end Ising3D
