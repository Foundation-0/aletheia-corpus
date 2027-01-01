import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.SupClosed

/-! Finite weighted posets and their lower sets, including the empty ideal. -/
namespace Erdos1183

def IsIdeal {α : Type*} [PartialOrder α] (I : Finset α) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → y ∈ I → x ∈ I

def weight {α : Type*} (wt : α → ℕ) (I : Finset α) : ℕ := ∑ x ∈ I, wt x

open scoped Classical in
noncomputable def ideals (α : Type*) [PartialOrder α] [Fintype α] : Finset (Finset α) :=
  Finset.univ.filter IsIdeal

variable {α : Type*} [PartialOrder α]

@[simp] theorem mem_ideals [Fintype α] {I : Finset α} : I ∈ ideals α ↔ IsIdeal I := by
  classical
  simp [ideals]

theorem IsIdeal.union [DecidableEq α] {I J : Finset α} (hi : IsIdeal I) (hj : IsIdeal J) :
    IsIdeal (I ∪ J) := by
  intro x y h hy
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp (hi h) (hj h))

theorem IsIdeal.inter [DecidableEq α] {I J : Finset α} (hi : IsIdeal I) (hj : IsIdeal J) :
    IsIdeal (I ∩ J) := by
  intro x y h hy
  exact Finset.mem_inter.mpr ⟨hi h (Finset.mem_inter.mp hy).1, hj h (Finset.mem_inter.mp hy).2⟩

theorem ideals_isSublattice [DecidableEq α] [Fintype α] :
    IsSublattice (ideals α : Set (Finset α)) :=
  ⟨fun _ hi _ hj => mem_ideals.mpr ((mem_ideals.mp hi).union (mem_ideals.mp hj)),
   fun _ hi _ hj => mem_ideals.mpr ((mem_ideals.mp hi).inter (mem_ideals.mp hj))⟩

end Erdos1183
