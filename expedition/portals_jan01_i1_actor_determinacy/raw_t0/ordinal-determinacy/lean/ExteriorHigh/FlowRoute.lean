import ExteriorHigh.FlowHistory

/-! Read prior requests and use the original shift machinery. Adapted from RaceLookup, RaceRoute and RaceRound. -/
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

variable {d : Stream M P Λ} {f : Λ → Deck} {s : Λ → Frame} {c : Λ → State}
  {b : Λ → Bid} {y : Λ → Z} {g : Λ → Z → Z} {p : Λ → Past} {i l : Λ → ℕ}

theorem frame_image {n : Λ → ℕ} (r : Frame.Read d s) (u : ∀ l, On M P X (n l) (s l))
    (a : Can d y) (h : Can d (fun l => graphOn (s l).d.Q (g l))) :
    Frame.Read d (fun l => (s l).map (y l) (g l)) :=
  ⟨r.deck.image (fun l => (u l).ready) a h,h.image r.board (fun l => (u l).board),
    h.image r.ranks (fun l => (u l).ranks),h.image r.pos (fun l => (u l).position),
    h.image r.ord (fun l => (u l).rank)⟩

theorem look (r : State.Read d c) (u : ∀ a, Sound M P X (c a))
    (v : Can d (fun a => natZ (i a))) (k : ∀ a, i a < (c a).n) :
    Past.Read d (fun a => (c a).past (i a)) :=
  Past.unpack (r.cache.read v (fun a => (u a).unique) (fun a => (u a).save _ (k a)))

theorem fetch (r : State.Read d c) (v : Bid.Read d b) (u : ∀ a, Sound M P X (c a))
    (h : ∀ a, Linked (c a) (b a) (i a) (l a)) :
    Past.Read d (fun a => (c a).past (l a)) ∧ Can d (fun a => ((c a).past (i a)).x) := by
  have x : Can d (fun a => natZ (i a + 1)) := v.depth.change fun a => congrArg _ (h a).2.2.1
  have y : Can d (fun a => natZ (l a + 1)) := v.parent.change fun a => congrArg _ (h a).2.2.2.1
  exact ⟨look r u y.prev (fun a => (h a).2.1),
    (look r u x.prev (fun a => (h a).1.trans_lt (h a).2.1)).letter⟩

theorem linked_land (r : State.Read d c) (v : Bid.Read d b) (u : ∀ a, Sound M P X (c a))
    (h : ∀ a, Linked (c a) (b a) (i a) (l a)) :
    ∃ t : Λ → Landing, Landing.Read d t ∧ ∀ a,
      Landed M P (c a).s (b a) (t a) ∧ Route M P (c a) (b a) (t a) := by
  obtain ⟨p,x⟩ := fetch r v u h
  have w := p.ans
  unfold Answer.w at w
  obtain ⟨y,g,cy,cg,e⟩ := shift p.land.deck.model r.frame.deck.top w.left w.right
    (x.pair (v.low.pair v.arg)) (fun a => request (h a) (u a))
  have z := fun a => (u a).valid _ (h a).2.1
  obtain ⟨t,q,j⟩ := search_child (c := c) v p x cy cg z e
  refine ⟨_,q,fun a => ⟨FromParent.land (e a) (z a) (j a),.inr ?_⟩⟩
  exact ⟨_,_,h a,_,_,e a,rfl,(j a).2.1⟩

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

theorem carry {s : Frame} {b : Bid} {r : Landing} {a : Answer}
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
    (fun l => carry (q l).1 (u l).on (h l) (e l))
  exact ⟨r,a,y,g,k,o,cy,cg,fun l => ⟨(q l).1,(q l).2,e l,m l⟩⟩

end
end UniversalDet.ExteriorHigh.Flow
