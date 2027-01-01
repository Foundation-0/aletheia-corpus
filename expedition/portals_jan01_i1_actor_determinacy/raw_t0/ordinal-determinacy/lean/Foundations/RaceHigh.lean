import Foundations.RaceMeasure

/-! The rank cut attached to a game position drops at every even
shift. No restriction is imposed on the size of the ordinal drop. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}

theorem rung_lt {b : Z} (h : Ladder Q G S V) (z : pair a A ∈ V) (i : a ∈ G)
    (o : a.IsOrdinal) (v : b ∈ a) (r : Rung Q G S V b B) : B ∈ A := by
  obtain ⟨_,k⟩ := h.select i o
  rw [h.unique z k.entry]
  exact k.lower _ v _ r.member r.entry

namespace High
variable {s : Frame} {x : Play (Letter X)} (h : High C x s A)
include h

theorem mark (v : Ready M P s.d) : Mark C s.d.Q A := by
  obtain ⟨_,_,_,_,_,f,r,i⟩ := h
  exact ⟨v.world.model,v.board.model.trans _ f.ladder.top r.member,r.deep,i⟩

theorem contains (i : I ∈ s.d.K) : I ∈ A := by
  obtain ⟨_,_,_,_,_,f,r,_⟩ := h
  exact r.deep.model.1.trans _ r.base (f.scale.ladder.deep.model.1.trans _ f.scale.ladder.base i)

theorem next {c : State} {t : Round} {y q b : Z} (v : playZ x ∈ M)
    (z : Advance M P X c t y q b) (e : s = c.s) (k : Supply C)
    (l : Logged C c t) (a : b ∈ C) :
    ∃ B, High C x ((t.frame c).push q b) B ∧ B ∈ t.j A := by
  subst s
  obtain ⟨S,U,F,G,V,f,r,_⟩ := h
  have p := z.pre
  have g := p.action.move
  have w := p.src.on
  have u := f.move w.ready g v p.chosen.letter k l.evenGraph
  have m := u.ladder.deep.model.1
  have j := g.step.elem
  have d := f.ladder.deep.model.1.trans
  have i := (j.mem w.rank f.ladder.top).mp (snd_in d (d _ f.small w.ord))
  have t' := u.ladder.deep.model.1.trans _ i z.lower.2.1
  obtain ⟨B,y⟩ := u.ladder.select t' z.on.play.1
  exact ⟨B,⟨_,_,_,_,_,u.push,y,k.mark u.ladder u.table a y⟩,
    rung_lt u.ladder (j.entry w.model.trans p.target.model.trans f.ladder.table r.entry)
      i p.target.play.1 z.lower.2.1 y⟩

end High

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem high (v : playZ x ∈ M) (k : Supply C) (l : playZ r ∈ C)
    (a : ∃ A, High C x s.s A) :
    ∃ f : ℕ → Z, (∀ n, High C x (c n).s (f n)) ∧
      ∀ n, f (n+1) ∈ (t n).j (f n) := by
  let W := fun n => {A // High C x (c n).s A}
  have g (n) (i : W n) : ∃ o : W (n+1), o.val ∈ (t n).j i.val := by
    obtain ⟨q,b,u,e⟩ := h.next n
    have y := (h.listed k l (n+1)).rank
    rw [e] at y
    obtain ⟨B,d,p⟩ := i.property.next v u rfl k (h.logged k l n) y
    exact ⟨⟨B,by rw [e]; exact d⟩,p⟩
  choose step w using g
  obtain ⟨A,z⟩ := a
  let b : W 0 := ⟨A,by rw [h.start]; exact z⟩
  let f : ∀ n, W n := Nat.rec (motive := W) b step
  exact ⟨fun n => (f n).val,fun n => (f n).property,fun n => w n (f n)⟩

end Execution
end
end UniversalDet.Foundations.Race
