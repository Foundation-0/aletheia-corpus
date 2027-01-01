import ExteriorHigh.FlowHigh

/-! Adapt the odd marks of RaceSequence and RaceImpossible to the given descending relation. -/
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round map_root search_child stay reply shift query
  length_eq common below init)
variable {M P X Y Z' : Z} {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j k : Z → Z} {Λ Γ : Type 1}

open Foundations.Band
open Foundations.Race (Listed Logged Link Interlace Low Drops Upper)
variable {C Q R S T E K U V G F A B I J L H D a w : Z} {ρ : Z → Z}
variable {f : ℕ → Z}

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem high (v : playZ x ∈ M) (k : Supply C) (l : playZ r ∈ C)
    (d : Descent c t f) (a : ∃ A, High C x (c 0).s (f 0) A) :
    ∃ y : ℕ → Z, (∀ n, High C x (c n).s (f n) (y n)) ∧
      ∀ n, y (n+1) ∈ (t n).j (y n) := by
  let W := fun n => {A // High C x (c n).s (f n) A}
  have g (n) (i : W n) : ∃ o : W (n+1), o.val ∈ (t n).j i.val := by
    obtain ⟨B,z,p⟩ := h.high_next v k l d i.property
    exact ⟨⟨B,z⟩,p⟩
  choose step w using g
  obtain ⟨A,z⟩ := a
  let b : W 0 := ⟨A,z⟩
  let y : ∀ n, W n := Nat.rec (motive := W) b step
  exact ⟨fun n => (y n).val,fun n => (y n).property,fun n => w n (y n)⟩

theorem select (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (u : High C x (c n).s (f n) A) (marks : ∀ l, l < n → Z)
    (p : ∀ l, ∀ e : l < n, Low C x (t l).r.d (t l).r.t (t l).b.i (marks l e)) :
    ∃ B, Low C x (t n).r.d (t n).r.t (t n).b.i B ∧ Drops M x c t n A marks B := by
  have a := h.pre n
  have w := h.logged k g n
  rcases h.branch n with ⟨i,e,o⟩|⟨l,b,j,y⟩
  · obtain ⟨S,U,F,G,V,_,d,r',_⟩ := u
    have m := a.src.on
    have z := w.node
    rw [o] at z
    obtain ⟨B,t',h'⟩ := d.scale.start k m.start m.ready.board.tree z
    refine ⟨B,?_,.inl ⟨congrArg Deck.Q e,r'.deep.model.1.trans _ r'.base h'⟩⟩
    rwa [i,e,o]
  have l' := h.pre l
  obtain ⟨B,z,d⟩ := y.drop l'.landed.ready l'.label l'.landed.node a.landed.node v k w (p l b)
  exact ⟨B,z,.inr ⟨l,b,j,y,d⟩⟩

theorem low {a : ℕ → Z} (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (u : ∀ n, High C x (c n).s (f n) (a n)) :
    ∃ b : ℕ → Z, (∀ n, Low C x (t n).r.d (t n).r.t (t n).b.i (b n)) ∧
      ∀ n, Drops M x c t n (a n) (fun l _ => b l) (b n) := by
  let W := fun n => {B // Low C x (t n).r.d (t n).r.t (t n).b.i B}
  have step (n) (marks : ∀ l, l < n → W l) :
      ∃ z : W n, Drops M x c t n (a n) (fun l e => (marks l e).val) z.val := by
    obtain ⟨B,p,d⟩ := h.select v k g (u n) (fun l e => (marks l e).val)
      (fun l e => (marks l e).property)
    exact ⟨⟨B,p⟩,d⟩
  choose b r' using step
  let w : ∀ n, W n := fun n => Nat.strongRecOn (motive := W) n b
  refine ⟨fun n => (w n).val,fun n => (w n).property,?_⟩
  intro n
  have e : w n = b n (fun l _ => w l) := by
    unfold w
    rw [Nat.strongRecOn_eq]
  change Drops M x c t n (a n) (fun l _ => (w l).val) (w n).val
  rw [e]
  exact r' n (fun l _ => w l)

end Execution

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem interlace (v : playZ x ∈ M) (k : Supply C) (g : playZ r ∈ C)
    (d : Descent c t f) (a : ∃ A, High C x (c 0).s (f 0) A) :
    ∃ f b, Interlace C (fun n => (c n).s.d.Q) (fun n => (t n).r.d.Q)
      (fun n => (t n).left) (fun n => (t n).right) f b := by
  obtain ⟨f,u,e⟩ := h.high v k g d a
  obtain ⟨b,l,m⟩ := h.low v k g u
  have w := h.logged k g
  refine ⟨f,b,fun n => (u n).mark (h.pre n).src.on.ready,
    fun n => (l n).mark (h.pre n).landed.ready,?_,?_,?_,?_,?_⟩
  · intro n
    have p := h.pre n
    exact ⟨(w n).left,(u n).contains p.first.1,(l n).contains p.middle.1,p.first.2.1⟩
  · intro n
    have p := h.pre n
    exact ⟨(w n).next,(l n).contains p.second.1,(u _).contains (h.target n),p.second.2⟩
  · exact fun n => ⟨(h.pre n).middle.2,h.gap n⟩
  · intro n
    rcases m n with d|⟨i,p,j,y,z⟩
    · exact .inl d
    have o := (w n).oddGraph
    rw [y.graph] at o
    have i' := h.pre i
    exact .inr ⟨i,p,_,(w i).reply,(l i).contains i'.ans.1,i'.below,j,o,y.move.shift,z⟩
  intro n
  have p := h.pre n
  obtain ⟨_,_,_,v'⟩ := h.next n
  refine ⟨_,(w n).low,(u n).contains p.chosen.low,p.first.2.2,_,
    (w n).evenGraph,?_,e n⟩
  rw [v']
  exact p.action.move.shift

theorem impossible (m : ModelsZFC M) (v : playZ x ∈ M)
    (q : s.s.d.Q ∈ M) (k : Supply C) (g : playZ r ∈ C) (b : Copy.Sample M C H T ρ)
    (d : Descent c t f) (a : ∃ A, High C x (c 0).s (f 0) A) : False := by
  obtain ⟨_,_,y⟩ := h.interlace v k g d a
  apply y.descent.impossible m b k
  · change (c 0).s.d.Q ∈ M
    rwa [h.start]
  exact (h.pre 0).src.on.ready.world.closed

end Execution

end
end UniversalDet.ExteriorHigh.Flow
