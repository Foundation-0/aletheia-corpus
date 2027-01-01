import Ising.Shared.Lattice.GibbsStates.GibbsInfLimit
import Ising.Shared.Foundations.EnergyShells

/-!
# Doubling radii and doubling shells: structural facts
-/

namespace Ising3D

/-- If the bubble mass stays below `2 ^ j₀`, the doubling shells are empty from `j₀` on. -/
theorem doublingShell_eq_empty (β : ℝ) (j₀ : ℕ) (h : ∀ n, bubble β n < (2 : ℝ) ^ j₀) (j : ℕ)
    (hj : j₀ ≤ j) : doublingShell β j = ∅ := by
  have hR : doublingRadius β (j + 1) = 0 := by
    have hs : {n : ℕ | (2 : ℝ) ^ (j + 1) ≤ bubble β n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun n hn ↦
        not_le.2 ((h n).trans_le (pow_le_pow_right₀ one_le_two (by omega))) hn
    rw [doublingRadius, hs, Nat.sInf_empty]
  rw [doublingShell, hR, Finset.sdiff_eq_empty_iff_subset]
  exact cube_subset_cube (Nat.zero_le _)

/-- At the doubling radius the bubble mass has reached `2 ^ j`. -/
theorem le_bubble_doublingRadius (β : ℝ) (j : ℕ) (h : ∃ n, (2 : ℝ) ^ j ≤ bubble β n) :
    (2 : ℝ) ^ j ≤ bubble β (doublingRadius β j) := by
  exact Nat.sInf_mem (s := {n : ℕ | (2 : ℝ) ^ j ≤ bubble β n}) h

/-- Below the doubling radius the bubble mass is less than `2 ^ j`. -/
theorem bubble_lt_of_lt_doublingRadius (β : ℝ) (j n : ℕ) (h : n < doublingRadius β j) :
    bubble β n < (2 : ℝ) ^ j := by
  exact not_le.1 (Nat.notMem_of_lt_sInf h)

/-- The doubling radii are nondecreasing when the bubble mass is unbounded. -/
theorem doublingRadius_mono (β : ℝ) (hunb : ∀ j : ℕ, ∃ n, (2 : ℝ) ^ j ≤ bubble β n) :
    Monotone (doublingRadius β) := by
  refine monotone_nat_of_le_succ fun j ↦ Nat.sInf_le ?_
  exact (pow_le_pow_right₀ one_le_two (Nat.le_succ j)).trans
    (le_bubble_doublingRadius β (j + 1) (hunb (j + 1)))

/-- The doubling radii tend to infinity when the bubble mass is unbounded. -/
theorem exists_forall_le_doublingRadius (β : ℝ)
    (hunb : ∀ j : ℕ, ∃ n, (2 : ℝ) ^ j ≤ bubble β n) (N : ℕ) :
    ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → N ≤ doublingRadius β j := by
  obtain ⟨j₁, hj₁⟩ := pow_unbounded_of_one_lt (∑ n ∈ Finset.range N, |bubble β n|) one_lt_two
  refine ⟨j₁, fun j hj ↦ ?_⟩
  by_contra hlt
  have h1 := le_bubble_doublingRadius β j (hunb j)
  have h2 : bubble β (doublingRadius β j) ≤ ∑ n ∈ Finset.range N, |bubble β n| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun n _ ↦ abs_nonneg (bubble β n))
      (Finset.mem_range.2 (not_le.1 hlt)))
  have h3 : (2 : ℝ) ^ j₁ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
  linarith

/-- Distinct doubling shells are disjoint. -/
theorem disjoint_doublingShell (β : ℝ) (hunb : ∀ j : ℕ, ∃ n, (2 : ℝ) ^ j ≤ bubble β n)
    {j k : ℕ} (h : j ≠ k) : Disjoint (doublingShell β j) (doublingShell β k) := by
  have key : ∀ {j k : ℕ}, j < k → Disjoint (doublingShell β j) (doublingShell β k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    rw [doublingShell, Finset.mem_sdiff] at hxj hxk
    exact hxk.2 (cube_subset_cube (doublingRadius_mono β hunb (Nat.succ_le_of_lt hjk)) hxj.1)
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact key hlt
  · exact (key hgt).symm

/-- A sum over a doubling shell is a difference of sums over cubes. -/
theorem sum_doublingShell (β : ℝ) (hunb : ∀ j : ℕ, ∃ n, (2 : ℝ) ^ j ≤ bubble β n) (j : ℕ)
    (f : Site → ℝ) :
    ∑ x ∈ doublingShell β j, f x =
      ∑ x ∈ cube (doublingRadius β (j + 1)), f x - ∑ x ∈ cube (doublingRadius β j), f x := by
  rw [doublingShell]
  exact eq_sub_of_add_eq
    (Finset.sum_sdiff (cube_subset_cube (doublingRadius_mono β hunb (Nat.le_succ j))))

end Ising3D
