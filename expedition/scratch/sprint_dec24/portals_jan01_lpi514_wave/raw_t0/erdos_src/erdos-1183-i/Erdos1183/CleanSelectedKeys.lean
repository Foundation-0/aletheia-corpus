import Erdos1183.CleanReadTrace

/-!
Read a specified set of entries of every column. The selection may
depend on the observed part of the seed. The observation on a prefix
shows only those selected entries whose columns have been reached.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

abbrev Keys (β : Type*) (κ : ℕ → ℕ → Type*) :=
  β → ∀ g : Slot, Finset (κ g.1 g.2)

variable {α β : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g : Slot} {P L : List Slot} {v : Slot → ℕ}
  {π : α → β} {b : Keys β κ}

def project (π : α → β) (b : Keys β κ) (P : List Slot) (x : Store α κ U) :
    Store β κ U :=
  (π x.1,fun k i => if k.val ∈ P ∧ i ∈ b (π x.1) k.val then x.2 k i else false)

theorem project_read (π : α → β) (b : Keys β κ) (P : List Slot) (g : Slot)
    (x : Store α κ U) : Reads (κ := fun _ => Bool) (b (π x.1) g)
      (fun y => project π b (P ++ [g]) (record g x y)) := by
  intro y y' hy
  refine Prod.ext rfl ?_
  funext k i
  obtain ⟨k,hk⟩ := k
  by_cases he : g = k
  · subst k
    by_cases hi : i ∈ b (π x.1) g
    · simp [project,record,hi,hy i hi]
    · simp [project,record,hi]
  simp [project,record,he]

theorem project_closed {x x' : Store α κ U}
    (hp : project π b P x = project π b P x') (y : Column κ g) :
    project π b (P ++ [g]) (record g x y) =
      project π b (P ++ [g]) (record g x' y) := by
  have hs : π x.1 = π x'.1 := congrArg Prod.fst hp
  apply Prod.ext hs
  funext k i
  have hv := congrFun (congrFun (congrArg Prod.snd hp) k) i
  obtain ⟨k,hk⟩ := k
  by_cases he : g = k
  · subst k
    simp [project,record,hs]
  simpa [project,record,he,Ne.symm he,hs] using hv

theorem project_closure
    (hv : ∀ g ∈ L, ∀ a, (b (π a) g).card ≤ v g) :
    Machine.Closure (U := U) (project π b) v L := by
  intro P g S he
  refine ⟨?_,fun _ _ h y => project_closed h y⟩
  intro x
  exact ⟨_,hv g (by simp [he]) _,project_read π b P g x⟩

theorem project_empty {x x' : Store α κ U} (h : π x.1 = π x'.1) :
    project π b [] x = project π b [] x' := by simp [project,h]

end
end Erdos1183.Near.Schedule
