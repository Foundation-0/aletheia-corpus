import Goldberg.DirectedLevels

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

def Bare (M I H : Z) := ∀ N, N.IsTransitive → I ∈ N → H ∈ N → M ⊆ N

def entryAt (φ : Form (Fin 2)) (X z T : Z) :=
  X ∈ T ∧ z ∈ T ∧ Holds T φ ![X,z]

structure Origin (φ : Form (Fin 2)) (M X z T I H : Z) : Prop extends Chronicle M X I H where
  input : z ∈ X
  index : I = insert T T
  graph : H = graphOn I (ev H)
  bare : Bare M I H
  success : entryAt φ X z (ev H T)
  minimal : ∀ i ∈ T, ¬ entryAt φ X z (ev H i)

variable {φ : Form (Fin 2)} {T' : Z}

theorem Origin.top (u : Origin φ M X z T I H) : T ∈ I := by
  rw [u.index]
  exact mem_insert _ _

theorem Origin.first (u : Origin φ M X z T I H) :
    entryAt φ X z (strata X T) ∧ ∀ j ∈ T, ¬ entryAt φ X z (strata X j) := by
  rw [←u.stages _ u.top]
  refine ⟨u.success,?_⟩
  intro i t
  rw [←u.stages _ (u.ord.mem_trans t u.top)]
  exact u.minimal _ t

theorem Origin.identical (u : Origin φ M X z T I H) (v : Origin φ N X z T' J G) :
    T = T' ∧ I = J ∧ H = G ∧ M = N := by
  have t : T = T' := by
    rcases (u.ord.mem u.top).mem_trichotomous (v.ord.mem v.top) with e|e|e
    · exact (v.first.2 _ e u.first.1).elim
    · exact e
    exact (u.first.2 _ e v.first.1).elim
  subst T'
  have e := u.index.trans v.index.symm
  subst J
  have g : H = G := u.graph.trans ((graph_on_eq fun _ a =>
    (u.stages _ a).trans (v.stages _ a).symm).trans v.graph.symm)
  subst G
  exact ⟨rfl,rfl,rfl,subset_antisymm (u.bare _ v.trans v.time v.book) (v.bare _ u.trans u.time u.book)⟩

theorem Passage.rooted (ps : Passage M N f) (b : Bare M I H) (i : I ∈ M) (h : H ∈ M)
    (l : L.IsTransitive) (r : f I ∈ L) (s : f H ∈ L) (u : x ∈ M) :
    f x ∈ L := by
  let B := M.sep fun a => f a ∈ L
  have t : B.IsTransitive := by
    intro a e y k
    obtain ⟨v,w⟩ := mem_sep.mp e
    have q := ps.source _ v k
    exact mem_sep.mpr ⟨q,l _ w ((ps.elem.mem q v).mp k)⟩
  exact (mem_sep.mp (b B t (mem_sep.mpr ⟨i,r⟩) (mem_sep.mpr ⟨h,s⟩) u)).2

theorem Over.enters (ov : Over M X I H N Y J G f) (i' : i ∈ I) (z' : z ∈ X) :
    entryAt φ X z (ev H i) ↔ entryAt φ Y (f z) (ev G (f i)) := by
  rw [←ov.seed,←ov.read i']
  have e := ov.passage.elem
  have u := ov.ledger
  have h := u.old i'
  unfold entryAt
  rw [←e.mem u.seed h,←e.mem (u.trans _ u.seed z') h]
  apply and_congr_right
  intro t
  apply and_congr_right
  intro g
  have a : InModel (ev H i) ![X,z] := by intro j; fin_cases j; exact t; exact g
  have b : f ∘ ![X,z] = ![f X,f z] := by funext j; fin_cases j <;> rfl
  rw [ov.passage.level φ h a,b]

end
end VerificationMaster.Goldberg
