import Goldberg.HistoryRule

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

theorem entry_code (ψ : Form (Fin 2)) (x z t : α) :
    Expressible (fun _ v => entryAt ψ (v x) (v z) (v t)) := by
  apply Expressible.conj (Expressible.member x t)
  apply Expressible.conj (Expressible.member z t)
  refine ⟨Limit.relativize t ![x,z] ψ,?_⟩
  intro W h S v i
  have e : v ∘ ![x,z] = ![v x,v z] := by funext j; fin_cases j <;> rfl
  rw [Limit.sat_relativize_pred S (h _ (i t)) _ _ _ _ rfl,e]

def FirstCheck (ψ : Form (Fin 2)) (U X z T I H : Z) :=
  z ∈ X ∧ Succ T I ∧ (∃ A ∈ U, pair T A ∈ H ∧ entryAt ψ X z A) ∧
    ∀ i ∈ T, ∀ A ∈ U, pair i A ∈ H → ¬ entryAt ψ X z A

theorem first_code (ψ : Form (Fin 2)) (x z t i h : α) :
    Expressible (fun W v => FirstCheck ψ W (v x) (v z) (v t) (v i) (v h)) := by
  unfold FirstCheck
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.conj
  · apply Expressible.bound
    apply Expressible.conj (Expressible.link _ _ _)
    apply entry_code
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (Expressible.link _ _ _)
  apply Expressible.neg
  apply entry_code

def CheckOrigin (ψ : Form (Fin 2)) (U w o M X z T I H : Z) :=
  ChartShape U M X I H ∧ ChartRecipe U w o X I H ∧ RootedIn U M I H ∧ FirstCheck ψ U X z T I H

theorem check_origin_code (ψ : Form (Fin 2)) (w o m x z t i h : α) :
    Expressible (fun W v => CheckOrigin ψ W (v w) (v o) (v m) (v x) (v z) (v t) (v i) (v h)) :=
  (shape_code m x i h).conj ((recipe_code w o x i h).conj
    ((rooted_code m i h).conj (first_code ψ x z t i h)))

theorem check_origin_iff (u : TestDomain U) (a : M ∈ U) :
    CheckOrigin φ U omegaZ ∅ M X z T I H ↔ Origin φ M X z T I H := by
  rw [CheckOrigin,shape_iff u.trans a]
  constructor
  · rintro ⟨⟨l,g⟩,r,b,h,e,⟨_,_,p,k⟩,q⟩
    have t : I = insert T T := by
      ext x
      rw [mem_insert_iff]
      exact ⟨fun j => (e.2.2 _ j).symm,fun j => j.elim (fun d => d.symm ▸ e.1) (e.2.1 _)⟩
    refine ⟨(recipe_iff u a l).mp r,h,t,g,b.bare,by rw [ev_eq l.unique p]; exact k,?_⟩
    exact fun _ j => q _ j _ (u.trans _ a (l.old (e.2.1 _ j))) (l.lines _ (e.2.1 _ j))
  intro h
  refine ⟨⟨h.toLedger,h.graph⟩,(recipe_iff u a h.toLedger).mpr h.toChronicle,
    h.bare.rooted_in u.home u.trans a h.trans h.time h.book,h.input,?_,
    ⟨_,u.trans _ a (h.old h.top),h.lines _ h.top,h.success⟩,?_⟩
  · rw [h.index]
    exact ⟨mem_insert _ _,fun _ j => mem_insert_iff.mpr (.inr j),
      fun _ j => (mem_insert_iff.mp j).symm⟩
  intro i j B _ k
  rw [←ev_eq h.unique k]
  exact h.minimal _ j

end
end VerificationMaster.Goldberg
