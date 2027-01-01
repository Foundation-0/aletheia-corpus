import Mathlib.SetTheory.Descriptive.Tree
import Mathlib.Data.List.OfFn

/-! Synchronized trees with visible and ordinal witness coordinates. -/
namespace UniversalDet
open Descriptive
universe u v w
abbrev Play (X : Type*) := ℕ → X
variable {X : Type u} {Y : Type v} {Z : Type w}
def prefixAt (x : Play X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n => x i)
def Branch (T : tree (X × Z)) (x : Play X) (w : Play Z) : Prop :=
  ∀ n, prefixAt (fun k => (x k, w k)) n ∈ T
def pull (f : X → Y) (T : tree (Y × Z)) : tree (X × Z) :=
  ⟨{l | l.map (fun a => (f a.1, a.2)) ∈ T}, by
    intro x a h
    change (x ++ [a]).map (fun b => (f b.1, b.2)) ∈ T at h
    rw [List.map_append, List.map_singleton] at h
    exact T.prop h⟩

theorem branch_pull (f : X → Y) (T : tree (Y × Z)) (x : Play X) (w : Play Z) :
    Branch (pull f T) x w ↔ Branch T (f ∘ x) w := by
  unfold Branch
  apply forall_congr'
  intro n
  change (prefixAt (fun i => (x i, w i)) n).map (fun a => (f a.1, a.2)) ∈ T ↔ _
  simp [prefixAt, List.map_ofFn, Function.comp_def]
end UniversalDet
