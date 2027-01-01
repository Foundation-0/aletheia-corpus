import ExteriorHigh.FlowSupports

/-! For a fixed input, a failed simultaneous realization can provide a
new descending rank relation. Unlike the original game rank, this
relation need not be chosen before the iteration is run. -/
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

def replace (s : Frame) (F a : Z) : Frame := ⟨s.d,s.B,F,s.p,a⟩

def High (C : Z) (x : Play (Letter X)) (s : Frame) (Z' A : Z) :=
  ∃ S U F G V a, Upper C x (replace s Z' a) S U F G V ∧
    Rung s.d.Q G S V a A ∧ A ∈ C ∧ a ∈ G ∧ a ∈ C ∧ Z' ∈ C ∧ pair s.p a ∈ Z'

structure Descent (c : ℕ → State) (t : ℕ → Round) (f : ℕ → Z) : Prop where
  start : ∃ a, pair (c 0).s.p a ∈ f 0
  ordinal : ∀ i a, pair (c i).s.p a ∈ f i → a.IsOrdinal
  step : ∀ i a, pair (c i).s.p a ∈ f i → ∃ b ∈ (t i).j a, pair (c (i+1)).s.p b ∈ f (i+1)
  move : ∀ i, f (i+1) = (t i).j (f i)

namespace High
variable {s : Frame} {x : Play (Letter X)} (h : High C x s Z' A)
include h

theorem mark (v : Ready M P s.d) : Mark C s.d.Q A := by
  obtain ⟨_,_,_,_,_,_,f,r,i,_⟩ := h
  exact ⟨v.world.model,v.board.model.trans _ f.ladder.top r.member,r.deep,i⟩

theorem contains (i : I ∈ s.d.K) : I ∈ A := by
  obtain ⟨_,_,_,_,_,_,f,r,_⟩ := h
  exact r.deep.model.1.trans _ r.base (f.scale.ladder.deep.model.1.trans _ f.scale.ladder.base i)
end High

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round} {f : ℕ → Z}
variable (h : Execution M P s x r c t) (v : playZ x ∈ M) (k : Supply C) (l : playZ r ∈ C)
include h k l
theorem position (n : ℕ) : (c n).s.p ∈ C := by
  have p := k.eval l (k.nat n) (isFunc_unique (play_isFunc r)) ((at_nat r n).mpr rfl)
  rw [h.trace] at p
  exact (k.parts (k.parts (k.parts (k.parts p).1).2).2).1

include v
theorem high_next (d : Descent c t f) (z : High C x (c n).s (f n) A) :
    ∃ B, High C x (c (n+1)).s (f (n+1)) B ∧ B ∈ (t n).j A := by
  obtain ⟨S,U,F,G,V,a,b,r,_,ia,ac,fc,entry⟩ := z
  have p := h.pre n
  have g := p.action.move
  have w := p.src.on
  have graph := (h.logged k l n).evenGraph
  have u := b.move w.ready g v p.chosen.letter k graph
  have e := g.step.elem
  have i := w.model.trans _ b.ladder.top ia
  have moved := (e.mem i b.ladder.top).mp ia
  have fm := w.model.trans _ b.ladder.top b.small
  have next := k.graph e graph fm fc
  change (t n).j (f n) ∈ C at next
  rw [← d.move] at next
  obtain ⟨a',ca,lt,hit⟩ := k.pick next (h.position k l (n+1)) (k.graph e graph i ac)
    (d.step n a entry)
  have i' := u.ladder.deep.model.1.trans _ moved lt
  obtain ⟨B,y⟩ := u.ladder.select i' (d.ordinal _ _ hit)
  refine ⟨B,⟨(t n).j S,(t n).j U,(t n).j F,(t n).j G,(t n).j V,a',?_,?_,k.mark u.ladder u.table ca y,i',ca,next,hit⟩,
    Race.rung_lt u.ladder (e.entry w.model.trans p.target.model.trans b.ladder.table r.entry)
      moved ?_ lt y⟩
  · obtain ⟨q,o,_,a⟩ := h.next n
    rw [a,d.move]
    exact ⟨u.scale,u.ladder,u.small,u.table⟩
  · obtain ⟨q,o,_,a⟩ := h.next n
    rw [a]
    exact y
  exact (Listing.ordinal_iff.mp (((by unfold Listing.OrdinalTest; firstOrder :
    Expressible (fun _ (v : Fin 1 → Z) => Listing.OrdinalTest (v 0))).transfer e
    w.model.trans p.target.model.trans ![a] (by intro j; fin_cases j; exact i)).mp
      (Listing.ordinal_iff.mpr (d.ordinal _ _ entry))))

end Execution

end
end UniversalDet.ExteriorHigh.Flow
