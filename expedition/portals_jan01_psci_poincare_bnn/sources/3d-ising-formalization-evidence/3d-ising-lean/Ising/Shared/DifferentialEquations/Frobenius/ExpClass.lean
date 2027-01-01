import Ising.Shared.DifferentialEquations.Frobenius.Theta

/-!
# Closure properties of the expansion class (stage EXP of the local Frobenius theory)

The class `FrobRatExp` of functions which, on a right neighbourhood of `0`, are finite sums
`Σ s^λ log^k s · h_{λ,k}(s)` (`λ ∈ ℚ`, `h_{λ,k}` analytic at `0`) is closed under addition and
under multiplication by `s^ρ φ(s)` (`ρ ∈ ℚ`, `φ` analytic at `0`), and its members are analytic
on some interval `(0, r)`.

All statements of this file are proved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **E.1 (explicit).** The sum of two expansions is an expansion over the union of the index
sets. -/
theorem frobExpSum_add (I J : Finset (ℚ × ℕ)) (h k : ℚ × ℕ → ℝ → ℝ) (s : ℝ) :
    frobExpSum I h s + frobExpSum J k s =
      frobExpSum (I ∪ J)
        (fun i x ↦ (if i ∈ I then h i x else 0) + (if i ∈ J then k i x else 0)) s := by
  classical
  unfold frobExpSum
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left (fun i hi ↦ ?_)
      (fun i hi ↦ ?_)
    · simp [(Finset.mem_sdiff.mp hi).2]
    · simp [hi]
  · refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right (fun i hi ↦ ?_)
      (fun i hi ↦ ?_)
    · simp [(Finset.mem_sdiff.mp hi).2]
    · simp [hi]

/-- **E.1.** The expansion class is closed under addition. -/
theorem frobRatExp_add {f g : ℝ → ℝ} (hf : FrobRatExp f) (hg : FrobRatExp g) :
    FrobRatExp (fun s ↦ f s + g s) := by
  classical
  obtain ⟨I, h, hh, hI⟩ := hf
  obtain ⟨J, k, hk, hJ⟩ := hg
  refine ⟨I ∪ J, fun i x ↦ (if i ∈ I then h i x else 0) + (if i ∈ J then k i x else 0),
    fun i _ ↦ ?_, ?_⟩
  · refine AnalyticAt.add ?_ ?_
    · by_cases hi : i ∈ I
      · simpa [hi] using hh i hi
      · simpa [hi] using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := (0 : ℝ)))
    · by_cases hi : i ∈ J
      · simpa [hi] using hk i hi
      · simpa [hi] using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := (0 : ℝ)))
  · filter_upwards [hI, hJ] with s h1 h2
    rw [h1, h2, frobExpSum_add]

/-- **E.3.** The expansion class is closed under multiplication by `s^ρ φ(s)` with `ρ`
rational and `φ` analytic at `0`: the index set is shifted by `(λ, k) ↦ (λ + ρ, k)` and the
coefficients are multiplied by `φ`. -/
theorem frobRatExp_rpow_mul (ρ : ℚ) {φ F : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hF : FrobRatExp F) :
    FrobRatExp (fun s ↦ s ^ (ρ : ℝ) * (φ s * F s)) := by
  obtain ⟨I, h, hh, hI⟩ := hF
  have hinj : Function.Injective fun i : ℚ × ℕ ↦ (i.1 + ρ, i.2) := by
    intro i j hij
    simp only [Prod.mk.injEq, add_left_inj] at hij
    exact Prod.ext hij.1 hij.2
  refine ⟨I.map ⟨fun i ↦ (i.1 + ρ, i.2), hinj⟩, fun i x ↦ φ x * h (i.1 - ρ, i.2) x,
    fun i hi ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simp only [Function.Embedding.coeFn_mk, add_sub_cancel_right]
    exact hφ.mul (hh j hj)
  · filter_upwards [hI, self_mem_nhdsWithin] with s hs hpos
    have hs0 : (0 : ℝ) < s := hpos
    rw [hs, frobExpSum, frobExpSum, Finset.sum_map, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, add_sub_cancel_right, Rat.cast_add]
    rw [Real.rpow_add hs0]
    ring

/-- **E.4.** A sum `Σ s^λ log^k s · h_{λ,k}(s)` with coefficients analytic at `0` is analytic
on some interval `(0, r)`. -/
theorem frobExpSum_analyticOnNhd (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ)
    (hh : ∀ i ∈ I, AnalyticAt ℝ (h i) 0) :
    ∃ r > 0, AnalyticOnNhd ℝ (frobExpSum I h) (Set.Ioo 0 r) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ I, AnalyticAt ℝ (h i) s :=
    (Filter.eventually_all_finset I).mpr fun i hi ↦ (hh i hi).eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  have hsr : dist s 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
  have han := hball hsr
  unfold frobExpSum
  exact Finset.analyticAt_fun_sum _ fun i hi ↦
    ((frob_analyticAt_rpow_const hs.1 _).mul ((analyticAt_log hs.1).pow _)).mul (han i hi)

/-- The expansion class is closed under finite sums. -/
theorem frobRatExp_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, FrobRatExp (f i)) : FrobRatExp (fun s ↦ ∑ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using frobRatExp_zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact frobRatExp_add (hf i (Finset.mem_insert_self i I))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Every member of the expansion class is analytic on some interval `(0, r)`. -/
theorem frobRatExp_analyticOnNhd {f : ℝ → ℝ} (hf : FrobRatExp f) :
    ∃ r > 0, AnalyticOnNhd ℝ f (Set.Ioo 0 r) := by
  obtain ⟨I, h, hh, r₁, hr₁, hI⟩ := frobRatExp_iff.mp hf
  obtain ⟨r₂, hr₂, han⟩ := frobExpSum_analyticOnNhd I h hh
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s hs ↦ ?_⟩
  have hs₁ : s ∈ Set.Ioo 0 r₁ := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hs₂ : s ∈ Set.Ioo 0 r₂ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  refine (han s hs₂).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs₁] with x hx
  exact (hI x hx).symm

end Ising3D
