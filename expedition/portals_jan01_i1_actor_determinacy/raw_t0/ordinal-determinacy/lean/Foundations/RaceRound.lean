import Foundations.RaceRoute

/-! Pair the shift that finds the node with the shift that makes
the reply legal in the next even world. -/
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

def stay (s : Frame) (b : Bid) : Landing := ⟨s.d,root,b.I,∅⟩

variable {d : Stream M P Λ} {c : Λ → State} {b : Λ → Bid} {r : Λ → Landing} {a : Λ → Answer}

theorem land (z : State.Read d c) (v : Bid.Read d b) (u : ∀ l, Sound M P X (c l))
    (h : ∀ l, Chosen X (c l).s (b l)) :
    ∃ t : Λ → Landing, Landing.Read d t ∧ ∀ l,
      Landed M P (c l).s (b l) (t l) ∧ Route M P (c l) (b l) (t l) := by
  classical
  let f := fun l => natZ (b l).k
  let g := @Subtype.val Λ (fun l => f l ≠ natZ 0)
  have p (l : {l // f l ≠ natZ 0}) : ∃ i j, Linked (c l.val) (b l.val) i j := by
    rcases (u l.val).split (h l.val) with a|a
    · exact (l.property (congrArg natZ a.2.1)).elim
    exact a
  choose i j q using p
  obtain ⟨t,y,m⟩ := linked_land (State.unpack (z.code.sub g)) (Bid.unpack (v.code.sub g))
    (fun l => u l.val) q
  let k := fun l => if e : f l = natZ 0 then stay (c l).s (b l) else t ⟨l,e⟩
  have x : Landing.Read d (fun l => stay (c l).s (b l)) :=
    ⟨z.frame.deck,d.lit (d.base.inner.1.ordered d.base.inner.1.empty d.base.inner.1.empty),
      v.low,d.lit d.base.inner.1.empty⟩
  refine ⟨k,Landing.unpack (v.parent.glue (d.num 0) ?_ ?_),?_⟩
  · apply (x.code.sub Subtype.val).change
    intro l
    unfold k
    rw [dite_eq_left (show f l.val = natZ 0 from l.property)]
  · apply y.code.change
    intro l
    unfold k
    rw [dite_eq_right l.property]
  intro l
  unfold k
  split
  next e =>
    rcases (u l).split (h l) with ⟨a,s,o⟩|⟨i',j',w⟩
    · exact ⟨⟨(u l).on.ready,(u l).on.start,o,(h l).low,.inl rfl,rfl⟩,
        .inl ⟨a,s,rfl,rfl,rfl⟩⟩
    have ne := natZ_inj.mp e
    rw [w.2.2.2.1] at ne
    contradiction
  next e => exact m ⟨l,e⟩

theorem Landed.request {s : Frame} {b : Bid} {r : Landing} {a : Answer}
    (e : Landed M P s b r) (u : On M P X n s) (v : Chosen X s b) (h : Answered b r a) :
    Request M P s.d.Q r.d b.I b.A a.w := by
  have y := e.ready.board.node_rich (I := b.I) (A := b.A) e.code
  have z := (Lift.rich_iff y.level).mp y
  rw [← e.same] at z
  exact ⟨u.ready.world,e.ready,u.model.trans _ u.ready.board.top v.low,
    (Lift.rich_iff y.level).mpr z,e.same,
    e.ready.board.read _ e.low _ h.2.2.1 h.2.2.2.2.2.1⟩

theorem round (z : State.Read d c) (v : Bid.Read d b) (u : ∀ l, Sound M P X (c l))
    (h : ∀ l, Chosen X (c l).s (b l)) :
    ∃ (r : Λ → Landing) (a : Λ → Answer) (y : Λ → Z) (g : Λ → Z → Z),
      Landing.Read d r ∧ Can d (fun l => (a l).w) ∧ Can d y ∧
      Can d (fun l => graphOn (c l).s.d.Q (g l)) ∧
      ∀ l, Landed M P (c l).s (b l) (r l) ∧ Route M P (c l) (b l) (r l) ∧
        Answered (b l) (r l) (a l) ∧
        Motion M P (c l).s.d.Q (r l).d (b l).I (b l).A (a l).w (y l) (g l) := by
  obtain ⟨r,k,q⟩ := land z v u h
  obtain ⟨a,o,e⟩ := reply k v (fun l => (q l).1)
  obtain ⟨y,g,cy,cg,m⟩ := shift z.frame.deck.model k.deck.top v.low v.arg o
    (fun l => (q l).1.request (u l).on (h l) (e l))
  exact ⟨r,a,y,g,k,o,cy,cg,fun l => ⟨(q l).1,(q l).2,e l,m l⟩⟩

end
end UniversalDet.Foundations.Race
