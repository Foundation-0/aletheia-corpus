import Erdos1183.Ideal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Common lower set and upper set of a family of finite ideals.
The family may be supplied by an abstract predicate. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*}

theorem weight_mono (wt : α → ℕ) {X Y : Finset α} (hXY : X ⊆ Y) :
    weight wt X ≤ weight wt Y := sum_le_sum_of_subset hXY

theorem weight_gain (wt : α → ℕ) {X Y : Finset α} {x : α} (hXY : X ⊆ Y)
    (hxX : x ∉ X) (hxY : x ∈ Y) :
    wt x + weight wt X ≤ weight wt Y := by
  have h : insert x X ⊆ Y := insert_subset hxY hXY
  have := weight_mono wt h
  simpa only [weight, sum_insert hxX] using this

theorem weight_strict (wt : α → ℕ) (hwt : ∀ x, 0 < wt x) {X Y : Finset α}
    (hXY : X ⊆ Y) (h : ∃ x ∈ Y, x ∉ X) : weight wt X < weight wt Y := by
  obtain ⟨x, hxY, hxX⟩ := h
  have := weight_gain wt hXY hxX hxY
  have := hwt x
  omega

variable [Fintype α]

noncomputable def core (F : Finset α → Prop) : Finset α :=
  univ.filter fun x => ∀ I, F I → x ∈ I

noncomputable def hull (F : Finset α → Prop) : Finset α :=
  univ.filter fun x => ∃ I, F I ∧ x ∈ I

variable {F : Finset α → Prop} {x : α} {I : Finset α}

@[simp] theorem mem_core : x ∈ core F ↔ ∀ J, F J → x ∈ J := by
  simp [core]

@[simp] theorem mem_hull : x ∈ hull F ↔ ∃ J, F J ∧ x ∈ J := by
  simp [hull]

theorem core_subset (h : F I) : core F ⊆ I := fun _ hx => mem_core.mp hx _ h

theorem subset_hull (h : F I) : I ⊆ hull F :=
  fun _ hx => mem_hull.mpr ⟨_, h, hx⟩

variable [PartialOrder α]

theorem core_ideal (h : ∀ J, F J → IsIdeal J) : IsIdeal (core F) := by
  intro x y hxy hy
  exact mem_core.mpr fun J hJ => h J hJ hxy (mem_core.mp hy _ hJ)

theorem hull_ideal (h : ∀ J, F J → IsIdeal J) : IsIdeal (hull F) := by
  intro x y hxy hy
  obtain ⟨J, hJ, hyJ⟩ := mem_hull.mp hy
  exact mem_hull.mpr ⟨J, hJ, h J hJ hxy hyJ⟩

end Erdos1183.Terminal
