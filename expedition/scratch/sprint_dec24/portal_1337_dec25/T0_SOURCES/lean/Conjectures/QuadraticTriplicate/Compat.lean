import Conjectures.QuadraticTriplicate.Basic

/-!
# Compatible fibres of a triplicate function
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- `u` enumerates a fibre of `F` over a nonzero value: three distinct nonzero points with
a common value. By the fibre size this is the whole fibre. -/
def IsFibre (F : V → W) (u : ZMod 3 → V) : Prop :=
  Function.Injective u ∧ (∀ i, u i ≠ 0) ∧ ∀ i j, F (u i) = F (u j)

/-- Definition 6 of the source for the ordered fibres `u` and `x`: for each shift `j` the three
points `u i + x (i + j)` are distinct, nonzero, and form a fibre. -/
def Compat (F : V → W) (u x : ZMod 3 → V) : Prop :=
  ∀ j : ZMod 3, Function.Injective (fun i => u i + x (i + j)) ∧
    (∀ i, u i + x (i + j) ≠ 0) ∧ ∀ i k, F (u i + x (i + j)) = F (u k + x (k + j))

/-- Two fibres are compatible if some enumerations of them are. -/
def FibresCompat (F : V → W) (A B : Finset V) : Prop :=
  ∃ u x : ZMod 3 → V, IsFibre F u ∧ IsFibre F x ∧ Compat F u x ∧
    (∀ y, y ∈ A ↔ ∃ i, y = u i) ∧ ∀ y, y ∈ B ↔ ∃ i, y = x i

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- The polar value `B (u i, x (i + j))` does not depend on `i`. -/
lemma compat_polar {u x : ZMod 3 → V} (hu : IsFibre F u) (hx : IsFibre F x)
    (h : Compat F u x) (j i k : ZMod 3) :
    polar F (u i) (x (i + j)) = polar F (u k) (x (k + j)) := by
  have e : ∀ i, polar F (u i) (x (i + j)) = F (u i + x (i + j)) + F (u 0) + F (x 0) := by
    intro i
    unfold polar
    rw [hu.2.2 i 0, hx.2.2 (i + j) 0]
  rw [e, e, (h j).2.2 i k]

lemma polar_add_left (a b c : V) : polar F (a + b) c = polar F a c + polar F b c := by
  rw [polar_comm, hF.polar_add_right, polar_comm F c a, polar_comm F c b]

/-- If three pairwise distinct nonzero points have equal polar values against `S`, then `S = 0`. -/
lemma zero_of_polar_eq {u : ZMod 3 → V} (hu : Function.Injective u) (S : V)
    (key : ∀ i k, polar F (u i) S = polar F (u k) S) : S = 0 := by
  have z : ∀ a b : ZMod 3, a ≠ b → S = 0 ∨ S = u a + u b := by
    intro a b hab
    have hne : u a + u b ≠ 0 := fun h => hab (hu (add_eq_zero_iff_eq'.1 h))
    have h0 : polar F (u a + u b) S = 0 := by
      rw [hF.polar_add_left, key a b, add_self]
    exact hF.apn hne h0 |>.elim (fun h => Or.inl h) (fun h => Or.inr h)
  by_contra hS
  have h1 := (z 0 1 (by decide)).resolve_left hS
  have h2 := (z 0 2 (by decide)).resolve_left hS
  have : u 1 = u 2 := add_left_cancel (h1.symm.trans h2)
  exact absurd (hu this) (by decide)

/-- The sum of the points of the second fibre vanishes. -/
theorem compat_sum_right {u x : ZMod 3 → V} (hu : IsFibre F u) (hx : IsFibre F x)
    (h : Compat F u x) : ∑ k, x k = 0 := by
  refine hF.zero_of_polar_eq hu.1 _ fun i k => ?_
  have e : ∀ i, polar F (u i) (∑ k, x k) = ∑ j, polar F (u i) (x (i + j)) := by
    intro i
    have := map_sum (hF.B (u i)) x univ
    change polar F (u i) (∑ k, x k) = ∑ k, polar F (u i) (x k) at this
    rw [this]
    exact (Fintype.sum_equiv (Equiv.addLeft i) (fun j => polar F (u i) (x (i + j)))
      (fun k => polar F (u i) (x k)) (fun _ => rfl)).symm
  rw [e, e]
  exact Finset.sum_congr rfl fun j _ => hF.compat_polar hu hx h j i k

/-- The sum of the points of the first fibre vanishes. -/
theorem compat_sum_left {u x : ZMod 3 → V} (hu : IsFibre F u) (hx : IsFibre F x)
    (h : Compat F u x) : ∑ i, u i = 0 := by
  refine hF.zero_of_polar_eq hx.1 _ fun k l => ?_
  have e : ∀ k, polar F (x k) (∑ i, u i) = ∑ j, polar F (u 0) (x (0 + j)) := by
    intro k
    have := map_sum (hF.B (x k)) u univ
    change polar F (x k) (∑ i, u i) = ∑ i, polar F (x k) (u i) at this
    rw [this]
    refine Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun i => ?_)
    rw [polar_comm]
    have := hF.compat_polar hu hx h (k - i) i 0
    simpa using this
  rw [e, e]

lemma sum_of_fibre {u : ZMod 3 → V} (hu : Function.Injective u) (A : Finset V)
    (hA : ∀ y, y ∈ A ↔ ∃ i, y = u i) : ∑ y ∈ A, y = ∑ i, u i := by
  have : A = univ.image u := by
    ext y; rw [hA, mem_image]; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
    · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  rw [this, sum_image (fun a _ b _ h => hu h)]

/-- Two compatible fibres both have zero sum; a fibre with nonzero sum is compatible with
no other fibre. -/
theorem fibresCompat_sum_zero {A B : Finset V} (h : FibresCompat F A B) :
    ∑ y ∈ A, y = 0 ∧ ∑ y ∈ B, y = 0 := by
  obtain ⟨u, x, hu, hx, hc, hA, hB⟩ := h
  rw [hF.sum_of_fibre hu.1 A hA, hF.sum_of_fibre hx.1 B hB]
  exact ⟨hF.compat_sum_left hu hx hc, hF.compat_sum_right hu hx hc⟩

end Triplicate

end Conjectures.QuadraticTriplicate
