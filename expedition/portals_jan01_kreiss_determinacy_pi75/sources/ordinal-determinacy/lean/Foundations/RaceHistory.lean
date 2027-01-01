import Foundations.RaceLand

/-! A history remembers the original odd model and the shifted
proposal. The reply and visible letter stay fixed. Only the power
set of the original reply domain needs to remain unchanged. -/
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

structure Past where
  land : Landing
  ans : Answer
  bid : Bid
  x : Z
  I : Z
  G : Z

def Past.pack (p : Past) := pair (pair p.land.pack p.ans.w)
  (pair (pair p.bid.v p.x) (pair p.I p.G))

def Past.note (p : Past) := record p.bid.v p.ans.w p.x

structure Stored (M P : Z) (s : Frame) (i : ℕ) (p : Past) : Prop where
  ready : Ready M P p.land.d
  node : p.land.t ∈ p.land.d.T
  low : p.ans.I ∈ p.land.d.K
  arg : p.ans.A ∈ p.land.d.K
  rich : Lift.Rich p.land.d.Q p.ans.I
  decode : Decodes p.land.d.Q omegaZ p.land.d.K p.land.d.T p.land.d.E
    p.land.d.D p.land.t p.ans.A
  same : ambient p.land.d.Q p.ans.I = ambient s.d.Q p.ans.I
  entry : pair (natZ i) p.note ∈ s.p

structure State where
  s : Frame
  n : ℕ
  cache : Z
  past : ℕ → Past

def State.pack (c : State) := pair c.s.pack (pair (natZ c.n) c.cache)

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

def Linked (c : State) (b : Bid) (i l : ℕ) :=
  i ≤ l ∧ l < c.n ∧ b.i = i+1 ∧ b.k = l+1 ∧ (c.past l).bid.i = i ∧
    Stretch.Presents c.s.d.K omegaZ (c.past l).ans.w (pair (c.past i).x b.u)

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

end
end UniversalDet.Foundations.Race
