/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Kakeya Conjecture (Problem 17)

Formalizes `IsKakeyaSet`, `KakeyaConjecture`, and proves (`sorry`-free):
1. `kakeya_one_contains_unit_interval`: any 1-dimensional Kakeya set contains a
   unit interval `[x, x + 1]`.
-/

namespace PostMillenniumProblems.Analysis

/-- A compact set `K ⊆ ℝ^n` is a Kakeya (Besicovitch) set if it contains a unit
line segment in every direction. -/
def IsKakeyaSet (n : ℕ) (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K ∧
  ∀ v : Fin n → ℝ, (∑ i : Fin n, v i ^ 2 = 1) →
    ∃ x : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun i => x i + t * v i) ∈ K

/-- **Kakeya Conjecture** in dimension `n`: every Kakeya set in `ℝ^n` has
Hausdorff dimension `n`. -/
def KakeyaConjecture (n : ℕ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsKakeyaSet n K → dimH K = n

/-- In dimension `1`, any Kakeya set contains a unit interval `[x, x + 1]`. -/
theorem kakeya_one_contains_unit_interval {K : Set (Fin 1 → ℝ)} (hK : IsKakeyaSet 1 K) :
    ∃ x : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (fun _ : Fin 1 => x + t) ∈ K := by
  obtain ⟨x, hx⟩ := hK.2 (fun _ => 1) (by simp)
  refine ⟨x 0, fun t ht0 ht1 => ?_⟩
  have h := hx t ht0 ht1
  convert h using 1
  ext i
  fin_cases i
  simp

open scoped ENNReal

/-- **Kakeya Conjecture in dimension 1:** every 1-dimensional Kakeya set has
Hausdorff dimension `1`. -/
theorem kakeya_conjecture_one : KakeyaConjecture 1 := by
  intro K hK
  obtain ⟨x, hx⟩ := kakeya_one_contains_unit_interval hK
  have hne : (interior K).Nonempty := by
    refine ⟨fun _ => x + 1 / 2,
      mem_interior.mpr ⟨Set.pi Set.univ (fun _ => Set.Ioo x (x + 1)), ?_,
        isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo), ?_⟩⟩
    · intro f hf
      have h0 : x < f 0 := (hf 0 (Set.mem_univ 0)).1
      have h1 : f 0 < x + 1 := (hf 0 (Set.mem_univ 0)).2
      have hmem := hx (f 0 - x) (by linarith) (by linarith)
      convert hmem using 1
      ext i; fin_cases i; simp
    · intro i _; constructor <;> norm_num
  simpa using Real.dimH_of_nonempty_interior hne

/-- Every Kakeya set in `ℝ^n` has Hausdorff dimension at most `n`. -/
theorem dimH_kakeya_le (n : ℕ) (K : Set (Fin n → ℝ)) (hK : IsKakeyaSet n K) :
    dimH K ≤ n := by
  obtain ⟨R, hR⟩ := hK.1.isBounded.subset_ball 0
  have hR' : ∃ r : ℝ, 0 < r ∧ K ⊆ Metric.ball (0 : Fin n → ℝ) r :=
    ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩
  obtain ⟨r, hr, hsub⟩ := hR'
  calc dimH K ≤ dimH (Metric.ball (0 : Fin n → ℝ) r) := dimH_mono hsub
    _ = n := Real.dimH_ball_pi_fin (0 : Fin n → ℝ) hr

/-- Every Kakeya set in `ℝ^n` (`n ≥ 1`) has Hausdorff dimension at least `1`. -/
theorem one_le_dimH_kakeya (n : ℕ) (hn : 1 ≤ n) (K : Set (Fin n → ℝ)) (hK : IsKakeyaSet n K) :
    1 ≤ dimH K := by
  let i₀ : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i₀ 1
  have hv : ∑ i : Fin n, v i ^ 2 = 1 := by
    simp [v, Pi.single_apply]
  obtain ⟨x, hx⟩ := hK.2 v hv
  let proj : (Fin n → ℝ) → ℝ := fun y => y i₀
  have hLip : LipschitzWith 1 proj := by
    intro y z
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (y - z) i₀)
  have h_sub : Set.Ioo (x i₀) (x i₀ + 1) ⊆ proj '' K := by
    intro y hy
    refine ⟨fun i => x i + (y - x i₀) * v i, hx (y - x i₀) (by linarith [hy.1]) (by linarith [hy.2]), ?_⟩
    simp [proj, v]
  have h_int : (interior (proj '' K)).Nonempty :=
    ⟨x i₀ + 1 / 2, mem_interior.mpr ⟨Set.Ioo (x i₀) (x i₀ + 1), h_sub, isOpen_Ioo, by constructor <;> linarith⟩⟩
  have h1 : (1 : ℝ≥0∞) ≤ dimH (proj '' K) := by
    have hdim := Real.dimH_of_nonempty_interior h_int
    simpa using hdim.ge
  exact h1.trans (hLip.dimH_image_le K)

/-- For `n ≥ 1`, any Kakeya set in `ℝ^n` satisfies `1 ≤ dimH K ≤ n`. -/
theorem kakeya_dimH_bounds (n : ℕ) (hn : 1 ≤ n) (K : Set (Fin n → ℝ)) (hK : IsKakeyaSet n K) :
    1 ≤ dimH K ∧ dimH K ≤ n :=
  ⟨one_le_dimH_kakeya n hn K hK, dimH_kakeya_le n K hK⟩

end PostMillenniumProblems.Analysis
