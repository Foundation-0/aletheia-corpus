import Ising.Shared.Lattice.Graphs.LatticeReflection
import Ising.Shared.Consequences.Correlations.GKSComparison

/-!
# The infinite-volume two-point function: positivity, symmetry and monotonicity along the axes
-/

open Filter Topology

namespace Ising3D

/-- Correlations converge to the infinite-volume value along any sequence of regions sandwiched
between cubes. -/
theorem tendsto_gibbs_of_sandwich (β : ℝ) (hβ : 0 ≤ β) (A : Finset Site) (Λ : ℕ → Finset Site)
    (k : ℕ) (h₁ : ∀ n, cube n ⊆ Λ n) (h₂ : ∀ n, Λ n ⊆ cube (n + k)) :
    Tendsto (fun n : ℕ ↦ gibbs (Λ n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x)) atTop
      (𝓝 (gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x))) := by
  obtain ⟨n₀, hA⟩ := exists_subset_cube A
  have hg := tendsto_gibbs_cube β hβ A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg (hg.comp (tendsto_add_atTop_nat k)) ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact gibbs_mono_region β hβ (h₁ n) A (hA.trans (cube_subset_cube hn))
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact gibbs_mono_region β hβ (h₂ n) A ((hA.trans (cube_subset_cube hn)).trans (h₁ n))

/-- A product of two spins is a spin product over a finite set of sites (the pair if the sites
are distinct, the empty set otherwise). -/
theorem exists_spin_mul_eq_prod (p q : Site) :
    ∃ A : Finset Site,
      (fun S : Finset Site ↦ spin S p * spin S q) = fun S ↦ ∏ y ∈ A, spin S y := by
  by_cases hpq : p = q
  · subst hpq
    refine ⟨∅, funext fun S ↦ ?_⟩
    simp only [spin, Finset.prod_empty]
    split_ifs <;> norm_num
  · exact ⟨_, spin_pair_eq_prod hpq⟩

/-- The finite-volume two-point correlations converge to `twoPoint` along any sequence of regions
sandwiched between cubes. -/
theorem tendsto_twoPoint_of_sandwich (β : ℝ) (hβ : 0 ≤ β) (x : Site) (Λ : ℕ → Finset Site)
    (k : ℕ) (h₁ : ∀ n, cube n ⊆ Λ n) (h₂ : ∀ n, Λ n ⊆ cube (n + k)) :
    Tendsto (fun n : ℕ ↦ gibbs (Λ n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)) atTop
      (𝓝 (twoPoint β x)) := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod 0 x
  unfold twoPoint
  rw [hA]
  exact tendsto_gibbs_of_sandwich β hβ A Λ k h₁ h₂

/-- The two-point function is nonnegative. -/
theorem twoPoint_nonneg (β : ℝ) (hβ : 0 ≤ β) (x : Site) : 0 ≤ twoPoint β x := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod 0 x
  obtain ⟨n₀, hA₀⟩ := exists_subset_cube A
  unfold twoPoint
  rw [hA]
  refine ge_of_tendsto (tendsto_gibbs_cube β hβ A) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [gibbs_eq_graphGibbs]
  exact graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid _) (fun _ _ ↦ hβ) A
    (hA₀.trans (cube_subset_cube hn))

/-- The two-point function is at most `1`. -/
theorem twoPoint_le_one (β : ℝ) (hβ : 0 ≤ β) (x : Site) : twoPoint β x ≤ 1 := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod 0 x
  unfold twoPoint
  rw [hA]
  refine le_of_tendsto' (tendsto_gibbs_cube β hβ A) fun n ↦ ?_
  rw [gibbs_eq_graphGibbs]
  exact (abs_le.1 (abs_graphGibbs_prod_spin_le_one _ _ _ A)).2

/-- The two-point function is even. -/
theorem twoPoint_neg (β : ℝ) (hβ : 0 ≤ β) (x : Site) : twoPoint β (-x) = twoPoint β x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  unfold twoPoint
  rw [spin_pair_eq_prod (neg_ne_zero.mpr hx).symm, spin_pair_eq_prod (Ne.symm hx),
    ← gibbsInf_image_add β hβ {0, -x} x]
  have himg : ({0, -x} : Finset Site).image (· + x) = {0, x} := by
    rw [Finset.image_insert, Finset.image_singleton, zero_add, neg_add_cancel, Finset.pair_comm]
  rw [himg]

/-- The two-point function decreases when a nonnegative coordinate increases. -/
theorem twoPoint_add_unitVec_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (x : Site) (hx : 0 ≤ x i) :
    twoPoint β (x + unitVec i) ≤ twoPoint β x := by
  set θ : Site → Site := reflectSite i (x i) with hθ
  set Λ : ℕ → Finset Site := fun n ↦ cube n ∪ (cube n).image θ with hΛ
  set k : ℕ := (2 * x i + 1).natAbs with hk
  have hinv : ∀ n, ∀ y ∈ Λ n, θ y ∈ Λ n := by
    intro n y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem θ hy)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [hθ, reflectSite_involutive i (x i) z]
      exact Finset.mem_union_left _ hz
  have h₁ : ∀ n, cube n ⊆ Λ n := fun n ↦ Finset.subset_union_left
  have h₂ : ∀ n, Λ n ⊆ cube (n + k) := by
    intro n
    refine Finset.union_subset (cube_subset_cube (Nat.le_add_right n k))
      (Finset.image_subset_iff.2 fun y hy ↦ ?_)
    rw [mem_cube_iff_abs_le] at hy ⊢
    intro d
    push_cast
    by_cases hd : d = i
    · subst hd
      rw [hθ, reflectSite, Function.update_self, hk, Int.natCast_natAbs]
      have := abs_sub (2 * x d + 1) (y d)
      linarith [hy d]
    · rw [hθ, reflectSite, Function.update_of_ne hd]
      have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      linarith [hy d]
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube {0, x}
  refine le_of_tendsto_of_tendsto (tendsto_twoPoint_of_sandwich β hβ _ Λ k h₁ h₂)
    (tendsto_twoPoint_of_sandwich β hβ x Λ k h₁ h₂) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h0 : (0 : Site) ∈ Λ n := h₁ n (cube_subset_cube hn (hn₀ (by simp)))
  have hxΛ : x ∈ Λ n := h₁ n (cube_subset_cube hn (hn₀ (by simp)))
  have := gibbs_reflect_le β hβ i (x i) (Λ n) (hinv n) 0 x h0 hxΛ (by simpa using hx) le_rfl
  rwa [reflectSite_self] at this

/-- The two-point function decreases when a nonpositive coordinate decreases. -/
theorem twoPoint_sub_unitVec_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (x : Site) (hx : x i ≤ 0) :
    twoPoint β (x - unitVec i) ≤ twoPoint β x := by
  have h := twoPoint_add_unitVec_le β hβ i (-x) (by simpa using hx)
  have hneg : -(x - unitVec i) = -x + unitVec i := by abel
  rw [← twoPoint_neg β hβ (x - unitVec i), hneg, ← twoPoint_neg β hβ x]
  exact h

end Ising3D
