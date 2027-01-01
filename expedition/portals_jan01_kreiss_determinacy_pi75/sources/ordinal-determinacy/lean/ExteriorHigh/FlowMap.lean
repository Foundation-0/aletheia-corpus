import ExteriorHigh.FlowWalk
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

namespace Walk
variable {s : Frame} (r : Walk M P X s)

def dest (l : List (Letter X)) := (r.c l).s.d.Q
def seed (l : List (Letter X)) := (r.c l).s.p
def push (l : List (Letter X)) : Z → Z :=
  List.reverseRecOn (motive := fun _ => Z → Z) l id
    (fun l y j => (r.t l y).j ∘ j)

theorem empty : r.push [] = id := by simp [push]

theorem append (l : List (Letter X)) (y : Letter X) :
    r.push (l ++ [y]) = (r.t l y).j ∘ r.push l := by
  unfold push
  rw [List.reverseRecOn_concat]

theorem on (l : List (Letter X)) : On M P X l.length (r.c l).s :=
  r.length l ▸ (r.sound l).on

include r in
theorem initial : On M P X 0 s := by
  have z := r.on []
  rw [r.start] at z
  exact z

theorem pre (l : List (Letter X)) (y : Letter X) : Prepared M P X (r.c l) (r.t l y) := by
  obtain ⟨_,_,a,_⟩ := r.next l y
  exact a.pre

theorem model (l : List (Letter X)) : ModelsZF (r.dest l) := (r.on l).model

theorem inside (l : List (Letter X)) : r.dest l ∈ M :=
  r.base.outer.1.trans _ r.base.domain (r.on l).ready.world.mem

theorem position (l : List (Letter X)) : r.seed l ∈ r.dest l := (r.on l).position

theorem elem (l : List (Letter X)) :
    Elementary (fun _ => False) s.d.Q (r.dest l) (r.push l) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [empty,dest,r.start]
    exact ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl⟩
  | append_singleton l y ih =>
    obtain ⟨q,b,h,u⟩ := r.next l y
    rw [append,dest,u]
    have e := h.pre.action.move.step.elem
    exact ⟨fun _ i => e.maps (ih.maps i),fun n p v i =>
      (ih.2 n p v i).trans (e.2 n p _ (fun j => ih.maps (i j)))⟩

theorem params (l : List (Letter X)) :
    (r.c l).s.d.K = r.push l s.d.K ∧ (r.c l).s.a = s.a ∧ r.push l s.a = s.a ∧
    (r.c l).s.B = r.push l s.B ∧ (r.c l).s.F = r.push l s.F := by
  induction l using List.reverseRecOn with
  | nil => rw [empty,r.start]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | append_singleton l y ih =>
    obtain ⟨q,b,h,u⟩ := r.next l y
    have k := h.pre.action.move.step.fixes _ h.pre.chosen.bound
    have t : b = (r.t l y).j (r.c l).s.a := h.lower.2.1
    rw [u,append]
    refine ⟨congrArg (r.t l y).j ih.1,t.trans (k.trans ih.2.1),?_,
      congrArg (r.t l y).j ih.2.2.2.1,congrArg (r.t l y).j ih.2.2.2.2⟩
    exact (congrArg (r.t l y).j (ih.2.2.1.trans ih.2.1.symm)).trans (k.trans ih.2.1)

theorem fixes (l : List (Letter X)) {a : Z} (i : a ∈ s.a) : r.push l a = a := by
  induction l using List.reverseRecOn with
  | nil => rw [empty];rfl
  | append_singleton l y ih =>
    rw [append,Function.comp_apply,ih]
    have p := r.pre l y
    exact p.action.move.step.fixes _ (p.chosen.dom.trans _ p.chosen.bound
      ((r.params l).2.1.symm ▸ i))

theorem seed_step (l : List (Letter X)) (y : Letter X) :
    (r.t l y).j (r.seed l) ⊆ r.seed (l ++ [y]) := by
  obtain ⟨_,_,h,e⟩ := r.next l y
  rw [seed,seed,e]
  exact h.push.2.1

theorem exec {x : Play (Letter X)} (i : playZ x ∈ M) :
    ∃ z, Execution M P (init s) x z (fun n => r.c (prefixAt x n))
      (fun n => r.t (prefixAt x n) (x n)) := by
  obtain ⟨z,h,e⟩ := r.play x i
  refine ⟨z,?_,h,e,fun n => (r.length _).trans (Search.prefix_length x n),?_⟩
  · simpa [prefixAt] using r.start
  intro n
  rw [Search.prefix_succ]
  exact r.next _ _

end Walk

end
end UniversalDet.ExteriorHigh.Flow
