import ExteriorHigh.FlowBoard

/-! Recorded requests retain the fixed bound. This is the corresponding part of RaceHistory, RaceChild and RaceSpace. -/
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

structure Sound (M P X : Z) (c : State) : Prop where
  on : On M P X c.n c.s
  unique : UniqueValues c.cache
  short : ∀ i y, pair (natZ i) y ∈ c.cache → i < c.n
  save : ∀ i < c.n, pair (natZ i) (c.past i).pack ∈ c.cache
  valid : ∀ i < c.n, Stored M P c.s i (c.past i)

variable {c : State} {b : Bid} {i l : ℕ} {v w x : Z}

theorem Sound.read (h : Sound M P X c) (e : Entry c.s.d.K c.s.p (natZ i) v w x) :
    i < c.n ∧ v = (c.past i).bid.v ∧ w = (c.past i).ans.w ∧ x = (c.past i).x := by
  obtain ⟨_,_,p,_,_,rfl,rfl⟩ := e
  have t := h.on.len
  have u := natZ_lt.mp (pair_mem_prod.mp (t.1 p)).1
  have y := pair_inj.mp (isFunc_unique t p (h.valid _ u).entry)
  exact ⟨u,y.1,pair_inj.mp y.2⟩

theorem Sound.covers (h : Sound M P X c) (y : Chosen X c.s b) (a : i < c.n) :
    (c.past i).bid.I ∈ b.I ∧ (c.past i).ans.I ∈ b.I := by
  have t := y.dom.trans
  have p := snd_in t (y.cover (h.valid _ a).entry)
  exact ⟨fst_in t (snd_in t (fst_in t p)),fst_in t (fst_in t (snd_in t p))⟩

theorem Sound.split (h : Sound M P X c) (y : Chosen X c.s b) :
    (b.i = 0 ∧ b.k = 0 ∧ AtNode c.s.d.Q omegaZ c.s.d.K c.s.d.D root b.u) ∨
      ∃ i l, Linked c b i l := by
  rcases y.origin with t | e
  · exact .inl t
  obtain ⟨j,r,k,s,a,f,g,v,_,w,p,_,_,e,⟨_,q,_,_,u⟩,_,_,_,_,x,bx,z,_,dz,rfl,m⟩ := e
  obtain ⟨i,rfl⟩ := omegaZ_cases r
  obtain ⟨l,rfl⟩ := omegaZ_cases s
  obtain ⟨n,rfl⟩ := omegaZ_cases q
  obtain ⟨ll,v',w',_⟩ := h.read e
  have x' := (h.read z).2.2.2
  have ml : i ≤ l := g.elim (fun t => (natZ_lt.mp t).le) (fun t => (natZ_inj.mp t).le)
  obtain ⟨_,_,rfl,tag⟩ := u
  rw [tag] at v'
  have depth : (c.past l).bid.i = i :=
    natZ_inj.mp (pair_inj.mp (pair_inj.mp v'.symm).1).1
  refine .inr ⟨i,l,ml,ll,(natZ_inj.mp ((succ_iff _ _).mp a)).symm,
    (natZ_inj.mp ((succ_iff _ _).mp f)).symm,depth,?_⟩
  rw [← w',← x']
  exact h.on.ready.board.read _ p _ dz m

theorem request (h : Linked c b i l) (u : Sound M P X c) :
    Request M P (c.past l).land.d.Q c.s.d (c.past l).ans.I (c.past l).ans.A
      (pair (c.past i).x b.u) := by
  have a := u.valid _ h.2.1
  exact ⟨a.ready.world,u.on.ready,a.ready.board.model.trans _ a.ready.board.top a.low,
    a.rich,a.same,h.2.2.2.2.2⟩

theorem fresh {s : Frame} (d : Base M P) (u : On M P X 0 s) :
    (init s).pack ∈ P ∧ Sound M P X (init s) := by
  have a := u.ready
  have m := d.inner.1
  have w := a.world.mem
  have h := a.board
  have v : s.d.pack ∈ P :=
    m.ordered (m.ordered w (m.ordered (m.trans _ w h.top) (m.trans _ w h.tree)))
      (m.ordered (m.trans _ w h.edges) (m.ordered (m.trans _ w h.rows) (m.trans _ w h.moves)))
  have f : s.pack ∈ P :=
    m.ordered v (m.ordered (m.ordered (m.trans _ w u.board) (m.trans _ w u.ranks))
      (m.ordered (m.trans _ w u.position) (m.trans _ w u.rank)))
  exact ⟨m.ordered f (m.ordered (natZ_mem m 0) m.empty),
    u,fun {_ _ _} e => (notMem_empty _ e).elim,fun _ _ e => (notMem_empty _ e).elim,
    fun _ i => (Nat.not_lt_zero _ i).elim,fun _ i => (Nat.not_lt_zero _ i).elim⟩

end
end UniversalDet.ExteriorHigh.Flow
