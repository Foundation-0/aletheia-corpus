import Ising.Shared.Strips.LeadingCoefficients.Step

/-!
# Inclusion–exclusion over the four boxes for hop histories

A hop history is a pair `(A, ms)`: an initial state and a hard-core path from it. Its site set
is `hopLead_visited A ms`; it lies in a rectangle iff its site set does.

* `hopLead_mixedDifference`: for objects `i` with site sets `V i ⊆ ℤ²`, the mixed difference
  over the four rectangles `[0, N + 1 - ε₀) × [0, N + 1 - ε₁)` of the sums over the objects
  inside the rectangle is the sum over the objects inside `[0, N]²` whose site set meets both
  far lines `p.1 = N` and `p.2 = N`.
* `hopLead_boxHistories N r n`: the histories with `2r` particles and `n` moves inside `[0, N]²`
  whose site set meets both far lines.
* `hopLead_mixedDifference_bondDirLead` (step B2): the mixed difference of `bondDirLead` over
  the four cross-sections is the sum of the path weights over `hopLead_boxHistories N r n`.

Inside a box the hop operator forbids leaving the box, so the box sums are not counts of plane
paths; the cancellation takes place between histories, which carry their site sets.
-/

open Finset

namespace Ising3D

/-- A point lies in the rectangle `[0, N + 1 - ε₀) × [0, N + 1 - ε₁)`, `ε₀, ε₁ ≤ 1`, iff it lies
in `[0, N]²` and avoids the far lines that are cut off. -/
theorem hopLead_mem_rect_sub_iff {N ε₀ ε₁ : ℕ} (h₀ : ε₀ ≤ 1) (h₁ : ε₁ ≤ 1) {p : ℤ × ℤ} :
    p ∈ hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁) ↔ p ∈ hopLead_rect (N + 1) (N + 1) ∧
      (ε₀ = 1 → p.1 ≠ (N : ℤ)) ∧ (ε₁ = 1 → p.2 ≠ (N : ℤ)) := by
  rw [hopLead_mem_rect, hopLead_mem_rect]
  omega

/-- **Inclusion–exclusion for objects with a site set.** For a finite family of objects `i`
with site sets `V i` and weights `φ i`: the mixed difference over the four rectangles
`[0, N + 1 - ε₀) × [0, N + 1 - ε₁)` of the sums of `φ` over the objects inside the rectangle is
the sum of `φ` over the objects inside `[0, N]²` whose site set meets both far lines. -/
theorem hopLead_mixedDifference {ι M : Type*} [CommRing M] (N : ℕ) (s : Finset ι)
    (V : ι → Finset (ℤ × ℤ)) (φ : ι → M) :
    ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : M) ^ (ε₀ + ε₁) *
        ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁)), φ i =
      ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1) (N + 1) ∧
        (∃ p ∈ V i, p.1 = (N : ℤ)) ∧ ∃ p ∈ V i, p.2 = (N : ℤ)), φ i := by
  classical
  have hL : ∀ ε₀ ∈ Finset.range 2, ∀ ε₁ ∈ Finset.range 2,
      ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁)), φ i =
        ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1) (N + 1)),
          if (ε₀ = 1 → ¬ ∃ p ∈ V i, p.1 = (N : ℤ)) ∧ (ε₁ = 1 → ¬ ∃ p ∈ V i, p.2 = (N : ℤ))
          then φ i else 0 := by
    intro ε₀ h₀ ε₁ h₁
    rw [Finset.mem_range] at h₀ h₁
    have hm := fun p ↦ hopLead_mem_rect_sub_iff (N := N) (p := p) (by omega : ε₀ ≤ 1)
      (by omega : ε₁ ≤ 1)
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
    constructor
    · intro hV
      exact ⟨fun p hp ↦ ((hm p).1 (hV hp)).1,
        fun he ⟨p, hp, hp1⟩ ↦ ((hm p).1 (hV hp)).2.1 he hp1,
        fun he ⟨p, hp, hp2⟩ ↦ ((hm p).1 (hV hp)).2.2 he hp2⟩
    · rintro ⟨hV, hA, hC⟩
      exact fun p hp ↦ (hm p).2
        ⟨hV hp, fun he h ↦ hA he ⟨p, hp, h⟩, fun he h ↦ hC he ⟨p, hp, h⟩⟩
  have hR : ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1) (N + 1) ∧
      (∃ p ∈ V i, p.1 = (N : ℤ)) ∧ ∃ p ∈ V i, p.2 = (N : ℤ)), φ i =
      ∑ i ∈ s.filter (fun i ↦ V i ⊆ hopLead_rect (N + 1) (N + 1)),
        if (∃ p ∈ V i, p.1 = (N : ℤ)) ∧ ∃ p ∈ V i, p.2 = (N : ℤ) then φ i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hR, Finset.sum_congr rfl fun ε₀ h₀ ↦ Finset.sum_congr rfl fun ε₁ h₁ ↦ by
    rw [hL ε₀ h₀ ε₁ h₁]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases hA : ∃ p ∈ V i, p.1 = (N : ℤ) <;> by_cases hC : ∃ p ∈ V i, p.2 = (N : ℤ) <;>
    simp [hA, hC]

/-- The hop histories with `2r` particles and `n` moves that live in the square `[0, N]²` and
meet both far lines: pairs `(A, ms)` of a `2r`-subset `A` of the square and a hard-core path
`ms` of length `n` from `A` whose site set `hopLead_visited A ms` lies in the square and
contains a point with `p.1 = N` and a point with `p.2 = N`. -/
def hopLead_boxHistories (N r n : ℕ) :
    Finset ((_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir)) :=
  (((hopLead_rect (N + 1) (N + 1)).powersetCard (2 * r)).sigma fun A ↦ hopHardPaths n A).filter
    fun x ↦ hopLead_visited x.1 x.2 ⊆ hopLead_rect (N + 1) (N + 1) ∧
      (∃ p ∈ hopLead_visited x.1 x.2, p.1 = (N : ℤ)) ∧
        ∃ p ∈ hopLead_visited x.1 x.2, p.2 = (N : ℤ)

/-- Membership in `hopLead_boxHistories`. -/
theorem hopLead_mem_boxHistories {N r n : ℕ}
    {x : (_ : Finset (ℤ × ℤ)) × List ((ℤ × ℤ) × HopDir)} :
    x ∈ hopLead_boxHistories N r n ↔ x.1.card = 2 * r ∧ x.2 ∈ hopHardPaths n x.1 ∧
      hopLead_visited x.1 x.2 ⊆ hopLead_rect (N + 1) (N + 1) ∧
        (∃ p ∈ hopLead_visited x.1 x.2, p.1 = (N : ℤ)) ∧
          ∃ p ∈ hopLead_visited x.1 x.2, p.2 = (N : ℤ) := by
  rw [hopLead_boxHistories, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨-, hc⟩, hms⟩, hV⟩
    exact ⟨hc, hms, hV⟩
  · rintro ⟨hc, hms, hV⟩
    exact ⟨⟨⟨(hopLead_subset_visited _ _).trans hV.1, hc⟩, hms⟩, hV⟩

/-- The sum over the histories inside a sub-rectangle, as a filtered sum over the histories of
the square `[0, N]²`. -/
theorem hopLead_sum_rect_sub {M : Type*} [AddCommMonoid M] (N r n : ℕ) {ε₀ ε₁ : ℕ}
    (h₀ : ε₀ ≤ 1) (h₁ : ε₁ ≤ 1) (f : Finset (ℤ × ℤ) → List ((ℤ × ℤ) × HopDir) → M) :
    ∑ A ∈ (hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁)).powersetCard (2 * r),
        ∑ ms ∈ (hopHardPaths n A).filter
          (fun ms ↦ hopLead_visited A ms ⊆ hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁)), f A ms =
      ∑ x ∈ (((hopLead_rect (N + 1) (N + 1)).powersetCard (2 * r)).sigma
          fun A ↦ hopHardPaths n A).filter
        (fun x ↦ hopLead_visited x.1 x.2 ⊆ hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁)),
        f x.1 x.2 := by
  have hsub : hopLead_rect (N + 1 - ε₀) (N + 1 - ε₁) ⊆ hopLead_rect (N + 1) (N + 1) :=
    fun p hp ↦ ((hopLead_mem_rect_sub_iff h₀ h₁).mp hp).1
  rw [Finset.sum_sigma']
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨A, ms⟩
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hA, hc⟩, hms, hV⟩
    exact ⟨⟨⟨hA.trans hsub, hc⟩, hms⟩, hV⟩
  · rintro ⟨⟨⟨-, hc⟩, hms⟩, hV⟩
    exact ⟨⟨(hopLead_subset_visited A ms).trans hV, hc⟩, hms, hV⟩

/-- **Step B2: the mixed difference over the four boxes.** For `M = 4r - 2 + n`, the mixed
difference over the four cross-sections `(N + 1 - ε₀) × (N + 1 - ε₁)` of `bondDirLead` is the
sum over the hop histories of the square `[0, N]²` whose site set meets both far lines of the
coefficient of `t^K` in the path weight. -/
theorem hopLead_mixedDifference_bondDirLead (r : ℕ) (z : ℂ) {n M : ℕ}
    (hM : M + 2 = 4 * r + n) (K N : ℕ) :
    ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℂ) ^ (ε₀ + ε₁) *
        bondDirLead (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) r z n M K =
      ∑ x ∈ hopLead_boxHistories N r n, (hopLead_pathPoly z x.1 x.2).coeff K := by
  rw [hopLead_boxHistories]
  refine Eq.trans ?_ (hopLead_mixedDifference N
    (((hopLead_rect (N + 1) (N + 1)).powersetCard (2 * r)).sigma fun A ↦ hopHardPaths n A)
    (fun x ↦ hopLead_visited x.1 x.2) (fun x ↦ (hopLead_pathPoly z x.1 x.2).coeff K))
  refine Finset.sum_congr rfl fun ε₀ h₀ ↦ Finset.sum_congr rfl fun ε₁ h₁ ↦ ?_
  rw [Finset.mem_range] at h₀ h₁
  rw [← hopLead_map_rect, hopLead_bondDirLead_eq_sum_paths _ r z hM K,
    hopLead_sum_rect_sub N r n (by omega) (by omega)]

end Ising3D
