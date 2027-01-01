import ExteriorHigh.FlowRule

/-! The legal-move selection and elementary transfer specialize RaceState, RaceChoose and RaceTransport to a fixed completeness bound. -/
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

structure Table (M P X : Z) (s : Frame) : Prop where
  ready : Ready M P s.d
  letter : X ∈ s.d.K
  start : root ∈ s.d.T
  board : s.B ∈ s.d.Q
  ranks : s.F ∈ s.d.Q
  rule : Rule s.d.Q omegaZ (natZ 0) s.d.K X s.d.D s.d.R s.B s.F

structure On (M P X : Z) (n : ℕ) (s : Frame) : Prop extends Table M P X s where
  pos : s.p ∈ s.B
  ord : pair (pair s.B s.p) s.a ∈ s.F
  len : IsFunc (natZ n) s.d.K s.p

structure Chosen (X : Z) (s : Frame) (b : Bid) : Prop where
  low : b.I ∈ s.d.K
  arg : b.A ∈ s.d.K
  dom : Level omegaZ b.I
  letter : X ∈ b.I
  cover : s.p ⊆ b.I
  bound : s.a ∈ b.I
  force : Options s.d.Q omegaZ (natZ 0) s.d.K X s.B s.F s.p s.a b.v
  origin : (b.i = 0 ∧ b.k = 0 ∧ AtNode s.d.Q omegaZ s.d.K s.d.D root b.u) ∨
    FollowsEdge s.d.K omegaZ s.d.R s.p (natZ b.i) (natZ b.k) b.u

namespace On
variable {s : Frame} (u : On M P X n s)
include u

theorem model : ModelsZF s.d.Q := u.ready.board.model
theorem cut : ModelsZF s.d.K := u.ready.board.cut
theorem visible : X ∈ s.d.Q := u.model.trans _ u.ready.board.top u.letter
theorem position : s.p ∈ s.d.Q := u.model.trans _ u.board u.pos
theorem rank : s.a ∈ s.d.Q := snd_in u.model.trans (u.model.trans _ u.ranks u.ord)

theorem play : s.a.IsOrdinal ∧ ∃ v ∈ s.d.K, Challenge s.d.Q omegaZ (natZ 0)
    s.d.K X s.d.D s.d.R s.B s.F s.p s.a v := by
  obtain ⟨i,r⟩ := u.rule _ u.pos _ u.rank ⟨_,u.model.ordered u.board u.position,rfl,u.ord⟩
  exact ⟨Listing.ordinal_iff.mp i,r⟩

theorem parse {v : Z} (h : Challenge s.d.Q omegaZ (natZ 0) s.d.K X s.d.D s.d.R
    s.B s.F s.p s.a v) : ∃ b, v = b.v ∧ Chosen X s b := by
  obtain ⟨_,⟨t,_,e,U,a,r,_,i,_,k,I,l,A,c,_,_,rfl,y,o,x,_,p,g⟩,bd,f⟩ := h
  have z : t = root := by simpa [root,natZ] using e
  rw [z] at r
  obtain ⟨j,rfl⟩ := omegaZ_cases i
  obtain ⟨m,rfl⟩ := omegaZ_cases k
  have w := (tag_iff u.cut).mp y
  rw [w] at f
  exact ⟨⟨j,m,I,A⟩,w,l,c,o,x,fun _ h => p _ h,
    bd _ i _ k _ l _ c _ (u.cut.ordered l c) rfl y,f,g.imp_left fun q =>
    ⟨natZ_inj.mp q.1,natZ_inj.mp q.2.1,_,a,r,q.2.2⟩⟩

end On

section
variable {d : Stream M P Λ} {s : Λ → Frame} {m : Λ → ℕ}
def opening : Batch (Fin 10) 1 := fun W v w =>
  Challenge W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (w 0)

theorem opening_code : Block.Code opening := fun i j =>
  challenge_code (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8) (i 9) (j 0)

theorem choose_bid (v : Frame.Read d s) (x : X ∈ P) (h : ∀ l, On M P X (m l) (s l)) :
    ∃ b : Λ → Bid, Bid.Read d b ∧ ∀ l, Chosen X (s l) (b l) := by
  let f := fun l => ![omegaZ,natZ 0,(s l).d.K,X,(s l).d.D,(s l).d.R,
    (s l).B,(s l).F,(s l).p,(s l).a]
  obtain ⟨w,c,t⟩ := query (v := f) v.deck.model (by
    intro i; fin_cases i
    exact d.lit d.base.inner.1.omega_mem; exact d.num 0; exact v.deck.top
    exact d.lit x; exact v.deck.rows; exact v.deck.moves; exact v.board; exact v.ranks
    exact v.pos; exact v.ord) opening_code (fun l => (h l).model.trans) (by
      intro l i
      have a := h l
      fin_cases i
      exact a.model.omega_mem; exact natZ_mem a.model 0; exact a.ready.board.top
      exact a.visible; exact a.ready.board.rows; exact a.ready.board.moves
      exact a.board; exact a.ranks; exact a.position; exact a.rank) (by
        intro l
        obtain ⟨z,i,g⟩ := (h l).play.2
        exact ⟨fun _ => z,fun _ => (h l).model.trans _ (h l).ready.board.top i,g⟩)
  choose b e y using fun l => (h l).parse (v := w l 0) (t l).2
  exact ⟨b,Bid.unpack ((c 0).change e),y⟩
end

section
variable {s : Frame} {b : Bid} {y : Z}
namespace On
variable (h : On M P X n s) (u : World M P y)
    (e : Elementary (fun _ => False) s.d.Q y j)
include h u e

theorem image (a : j X = X) : On M P X n (s.map y j) := by
  have m := h.model
  have q := u.model.1
  have z := h.ready.board
  have l := (e.mem h.visible z.top).mp h.letter
  rw [a] at l
  have i := (e.mem (m.trans _ z.tree h.start) z.tree).mp h.start
  rw [map_root m q.trans e] at i
  refine ⟨⟨h.ready.image u e,l,i,e.maps h.board,e.maps h.ranks,?_⟩,
    (e.mem h.position h.board).mp h.pos,?_,?_⟩
  · have p : Rule y (j omegaZ) (j (natZ 0)) (j s.d.K) (j X)
        (j s.d.D) (j s.d.R) (j s.B) (j s.F) :=
      ((Flow.rule_code (0 : Fin 8) 1 2 3 4 5 6 7).transfer e m.trans q.trans
        ![omegaZ,natZ 0,s.d.K,X,s.d.D,s.d.R,s.B,s.F] (by
          intro k; fin_cases k
          exact m.omega_mem; exact natZ_mem m 0; exact z.top; exact h.visible; exact z.rows
          exact z.moves; exact h.board; exact h.ranks)).mp h.rule
    rw [Copy.omega e m q.trans,Copy.number e m q.trans,a] at p
    exact p
  · have p := e.entry m.trans q.trans h.ranks h.ord
    rw [e.ordered m.trans q.trans h.board h.position (m.ordered h.board h.position)] at p
    exact p
  have p : IsFunc (j (natZ n)) (j s.d.K) (j s.p) :=
    ((Expressible.mapping (0 : Fin 3) 1 2).transfer e m.trans q.trans
      ![natZ n,s.d.K,s.p] (by
        intro k; fin_cases k; exact natZ_mem m _; exact z.top; exact h.position)).mp h.len
  rw [Copy.number e m q.trans] at p
  exact p

theorem options (a : j X = X) (c : Chosen X s b) :
    Options y omegaZ (natZ 0) (j s.d.K) X (j s.B) (j s.F) (j s.p) (j s.a) (j b.v) := by
  have m := h.model
  have t := u.model.1.trans
  have k := h.ready.board.top
  have p : Options y (j omegaZ) (j (natZ 0)) (j s.d.K) (j X)
      (j s.B) (j s.F) (j s.p) (j s.a) (j b.v) :=
    ((options_code (0 : Fin 9) 1 2 3 4 5 6 7 8).transfer e m.trans t
      ![omegaZ,natZ 0,s.d.K,X,s.B,s.F,s.p,s.a,b.v] (by
        intro i; fin_cases i
        exact m.omega_mem; exact natZ_mem m 0; exact k; exact h.visible
        exact h.board; exact h.ranks; exact h.position; exact h.rank
        exact m.trans _ k (proposal_mem h.cut _ _ c.low c.arg))).mp c.force
  rwa [Copy.omega e m t,Copy.number e m t,a] at p

theorem proposal (c : Chosen X s b) :
    j b.v = Stretch.proposal b.i b.k (j b.I) (j b.A) := by
  have m := h.model
  have t := u.model.1.trans
  have k := h.ready.board.top
  have i := m.trans _ k c.low
  have a := m.trans _ k c.arg
  have r := natZ_mem m b.i
  have w := natZ_mem m b.k
  unfold Bid.v Stretch.proposal
  rw [e.ordered m.trans t (m.ordered r w) (m.ordered i a)
        (m.ordered (m.ordered r w) (m.ordered i a)),
      e.ordered m.trans t r w (m.ordered r w),e.ordered m.trans t i a (m.ordered i a),
      Copy.number e m t,Copy.number e m t]

end On
end

end
end UniversalDet.ExteriorHigh.Flow
