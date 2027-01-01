import Foundations.RaceHigh

/-! Section ranks on the tree. Choose each mark inside the sample,
including at the root, using only the assigned rank relation. -/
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

def Low (C : Z) (x : Play (Letter X)) (d : Deck) (t : Z) (i : ℕ) (A : Z) :=
  ∃ S U F a, Scale C x d S U F ∧ a ∈ S ∧ a ∈ C ∧
    Section.Assigned d.Q F (natZ i) t a ∧ Rung d.Q S d.K U a A ∧ A ∈ C

variable {d : Deck} {x : Play (Letter X)} {i : ℕ} {t : Z}

theorem Scale.select (h : Scale C x d S U F) (k : Supply C) (z : t ∈ C) (q : t ∈ d.T)
    (m : d.T ∈ d.Q) (b : B ∈ C) (v : B ⊆ S)
    (p : ∃ a ∈ B, Section.Assigned d.Q F (natZ i) t a) :
    ∃ a ∈ B, a ∈ C ∧ Section.Assigned d.Q F (natZ i) t a ∧ a.IsOrdinal := by
  have u := h.ladder.model
  obtain ⟨a,o,g,r⟩ := k.pick h.ranks (k.pair (k.nat i) z) b (by
    obtain ⟨a,g,_,_,rfl,f⟩ := p
    exact ⟨a,g,f⟩)
  have l : Section.Assigned d.Q F (natZ i) t a :=
    ⟨_,u.ordered (natZ_mem u _) (u.trans _ m q),rfl,r⟩
  exact ⟨a,g,o,l,Listing.ordinal_iff.mp (h.falls.2 _ (natZ_in_omega i) _ q _
    (u.trans _ h.ladder.top (v g)) l).1⟩

theorem Scale.start (h : Scale C x d S U F) (k : Supply C) (q : root ∈ d.T)
    (m : d.T ∈ d.Q) (z : root ∈ C) : ∃ A, Low C x d root 0 A ∧ A ∈ S := by
  obtain ⟨a,i,b,f,l⟩ := h.select (i := 0) k z q m h.cap (fun _ g => g) (by
    obtain ⟨a,_,r⟩ := h.falls.1
    have t := h.ladder.deep.model.1.trans
    exact ⟨a,snd_in t (t _ h.small r.choose_spec.2.2),r⟩)
  obtain ⟨A,v⟩ := h.ladder.select i l
  exact ⟨A,⟨S,U,F,a,h,i,b,f,v,k.mark h.ladder h.table b v⟩,v.member⟩

namespace Low
variable (h : Low C x d t i A)
include h

theorem mark (v : Ready M P d) : Mark C d.Q A := by
  obtain ⟨_,_,_,_,f,_,_,_,r,y⟩ := h
  exact ⟨v.world.model,v.board.model.trans _ f.ladder.top r.member,r.deep,y⟩

theorem contains (l : I ∈ d.K) : I ∈ A := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h
  exact r.deep.model.1.trans _ r.base l

theorem drop {y s : Z} (b : Ready M P d) (m : Band.Move M d.Q R y I J j)
    (v : playZ x ∈ M) (l : X ∈ I) (k : Supply C) (g : graphOn d.Q j ∈ C)
    (z : s ∈ C) (e : t ∈ d.T) (u : s ∈ j d.T) (w : Edge y (j d.E) (j t) (x i).val s) :
    ∃ B, Low C x (d.map y j) s (i+1) B ∧ B ∈ j A := by
  obtain ⟨S,U,F,a,f,lo,ac,p,r,_⟩ := h
  have h' := f.move b m v l k g
  have q := b.board.model
  have t' := m.step
  have d' := t'.elem
  have o := q.trans _ f.ladder.top lo
  have a' := (d'.mem o f.ladder.top).mp lo
  have f' := q.trans _ f.ladder.top f.small
  have t0 := (d'.mem (q.trans _ b.board.tree e) b.board.tree).mp e
  obtain ⟨ord,_,g',_,s'⟩ := Lift.lower_mark t'.model.1 h'.falls t0 u (d'.maps o)
    (t'.mark q m.shift.dom f' p) w
  have sub : j a ⊆ j S := fun _ y => h'.ladder.deep.model.1.trans _ a' y
  obtain ⟨b',c,hc,ass,ob⟩ := h'.select (i := i+1) k z u (d'.maps b.board.tree)
    (k.graph d' g o ac) sub ⟨_,g',s'⟩
  obtain ⟨B,y⟩ := h'.ladder.select (sub c) ob
  exact ⟨B,⟨_,_,_,b',h',sub c,hc,ass,y,k.mark h'.ladder h'.table hc y⟩,
    rung_lt h'.ladder (d'.entry q.trans t'.model.1.trans f.ladder.table r.entry)
      a' ord c y⟩

end Low
end
end UniversalDet.Foundations.Race
