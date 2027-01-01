import Ising.Shared.Criticality.BubbleDivergence.Surface
import Ising.Shared.Lattice.GibbsStates.EnergyCovBounds
import Ising.Shared.Lattice.GibbsStates.DoublingShells

/-!
# The shell reduction: statement C71 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- A site outside the cube of radius `1` is none of `0`, `e₀`, `-e₀`. -/
theorem ne_of_notMem_cube_one {x : Site} (hx : x ∉ cube 1) :
    x ≠ 0 ∧ x ≠ unitVec 0 ∧ x ≠ -unitVec 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply hx <;> rw [mem_cube_iff_abs_le] <;> intro d <;>
    fin_cases d <;> simp [unitVec]

/-- If the energy correlation is summable, then so is `2 ^ j · p̄_j`. -/
theorem summable_shellAvoidance_of_summable_energyCov (β : ℝ) (hβ : 0 ≤ β)
    (h : Summable fun x : Site ↦ energyCov β 0 x) :
    Summable fun j : ℕ ↦ (2 : ℝ) ^ j * shellAvoidance β j := by
  by_cases hb : ∃ j₀ : ℕ, ∀ n, bubble β n < (2 : ℝ) ^ j₀
  · obtain ⟨j₀, hj₀⟩ := hb
    refine summable_of_ne_finset_zero (s := Finset.range j₀) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [shellAvoidance, doublingShell_eq_empty β j₀ hj₀ j hj]
  push Not at hb
  have hunb : ∀ j : ℕ, ∃ n, (2 : ℝ) ^ j ≤ bubble β n := hb
  obtain ⟨j₁, hj₁⟩ := exists_forall_le_doublingRadius β hunb 23
  set C : ℕ → ℝ := fun j ↦ ∑ x ∈ doublingShell β j, energyCov β 0 x with hC
  have hc0 : ∀ x, 0 ≤ energyCov β 0 x := fun x ↦ energyCov_zero_nonneg β hβ x
  have hM : ∀ j, j₁ ≤ j →
      2 / 3 * (2 : ℝ) ^ j ≤ ∑ x ∈ doublingShell β j, twoPoint β x ^ 2 := by
    intro j hj
    have h23 := hj₁ j hj
    have e1 := bubble_le_four_thirds_mul β hβ (doublingRadius β j) h23
    have e2 := bubble_lt_of_lt_doublingRadius β j (doublingRadius β j - 1) (by omega)
    have e3 := le_bubble_doublingRadius β (j + 1) (hunb (j + 1))
    rw [sum_doublingShell β hunb j (fun x ↦ twoPoint β x ^ 2)]
    change 2 / 3 * (2 : ℝ) ^ j ≤ bubble β _ - bubble β _
    rw [pow_succ] at e3
    linarith
  have hN : ∀ j, j₁ ≤ j →
      ∑ x ∈ doublingShell β j, twoPoint β x ^ 2 * avoidanceProb β x ≤ C j := by
    intro j hj
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx1 : x ∉ cube 1 := fun h1 ↦
      (Finset.mem_sdiff.1 hx).2 (cube_subset_cube (by have := hj₁ j hj; omega) h1)
    obtain ⟨h0, h1, h2⟩ := ne_of_notMem_cube_one hx1
    exact (bondCov_ge_twoPoint_sq_mul_avoidanceProb β hβ x h0 h1 h2).trans
      (bondCov_le_energyCov β hβ x)
  have hN0 : ∀ j, 0 ≤ ∑ x ∈ doublingShell β j, twoPoint β x ^ 2 * avoidanceProb β x :=
    fun j ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (avoidanceProb_nonneg β hβ x)
  have hnonneg : ∀ j, 0 ≤ (2 : ℝ) ^ j * shellAvoidance β j := fun j ↦
    mul_nonneg (by positivity)
      (div_nonneg (hN0 j) (Finset.sum_nonneg fun x _ ↦ sq_nonneg _))
  have hbound : ∀ j, j₁ ≤ j → (2 : ℝ) ^ j * shellAvoidance β j ≤ 3 / 2 * C j := by
    intro j hj
    have hpos : 0 < 2 / 3 * (2 : ℝ) ^ j := by positivity
    calc (2 : ℝ) ^ j * shellAvoidance β j
        ≤ (2 : ℝ) ^ j * ((∑ x ∈ doublingShell β j, twoPoint β x ^ 2 * avoidanceProb β x) /
            (2 / 3 * (2 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hN0 j) hpos (hM j hj))
            (by positivity)
      _ = 3 / 2 * ∑ x ∈ doublingShell β j, twoPoint β x ^ 2 * avoidanceProb β x := by
          field_simp
      _ ≤ 3 / 2 * C j := mul_le_mul_of_nonneg_left (hN j hj) (by norm_num)
  have hCsum : Summable C := by
    refine summable_of_sum_range_le (c := ∑' x, energyCov β 0 x)
      (fun j ↦ Finset.sum_nonneg fun x _ ↦ hc0 x) fun n ↦ ?_
    rw [hC, ← Finset.sum_biUnion fun j _ k _ hjk ↦ disjoint_doublingShell β hunb hjk]
    exact h.sum_le_tsum _ fun x _ ↦ hc0 x
  exact (summable_nat_add_iff j₁).mp <|
    Summable.of_nonneg_of_le (fun j ↦ hnonneg (j + j₁)) (fun j ↦ hbound (j + j₁) (by omega))
      (((summable_nat_add_iff j₁).mpr hCsum).mul_left (3 / 2))

/-- The critical coupling is nonnegative. -/
theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling :=
  Real.sSup_nonneg fun _ hβ ↦ hβ.1

/-- **C71** (HSING-3 reduction): (T-shell) implies `(EE∞)`. -/
theorem energyDivergence_of_tShell (h : TShell) : EnergyDivergence := by
  intro hs
  exact h (summable_shellAvoidance_of_summable_energyCov criticalCoupling
    criticalCoupling_nonneg hs)

end Ising3D
