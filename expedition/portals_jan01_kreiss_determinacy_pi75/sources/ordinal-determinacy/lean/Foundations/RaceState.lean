import Foundations.RaceQuery

/-! Data passed between successive game positions. The domains
of strategies are ordinary set codes, independent of proof data. -/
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

structure Deck where
  Q : Z
  K : Z
  T : Z
  E : Z
  D : Z
  R : Z

def Deck.pack (s : Deck) := pair (pair s.Q (pair s.K s.T)) (pair s.E (pair s.D s.R))

def Deck.map (s : Deck) (y : Z) (j : Z → Z) : Deck :=
  ⟨y,j s.K,j s.T,j s.E,j s.D,j s.R⟩

structure Ready (M P : Z) (s : Deck) : Prop where
  world : World M P s.Q
  board : Board s.Q s.K s.T s.E s.D s.R

structure Frame where
  d : Deck
  B : Z
  F : Z
  p : Z
  a : Z

def Frame.pack (s : Frame) := pair s.d.pack (pair (pair s.B s.F) (pair s.p s.a))

def Frame.map (s : Frame) (y : Z) (j : Z → Z) : Frame :=
  ⟨s.d.map y j,j s.B,j s.F,j s.p,j s.a⟩

def Frame.push (s : Frame) (q b : Z) : Frame := ⟨s.d,s.B,s.F,q,b⟩

structure Table (M P X : Z) (s : Frame) : Prop where
  ready : Ready M P s.d
  letter : X ∈ s.d.K
  start : root ∈ s.d.T
  board : s.B ∈ s.d.Q
  ranks : s.F ∈ s.d.Q
  rule : RankedRule s.d.Q omegaZ (natZ 0) s.d.K X s.d.D s.d.R s.B s.F

structure On (M P X : Z) (n : ℕ) (s : Frame) : Prop extends Table M P X s where
  pos : s.p ∈ s.B
  ord : pair (pair s.B s.p) s.a ∈ s.F
  len : IsFunc (natZ n) s.d.K s.p

structure Bid where
  i : ℕ
  k : ℕ
  I : Z
  A : Z

def Bid.v (b : Bid) := proposal b.i b.k b.I b.A
def Bid.u (b : Bid) := pair b.I b.A

structure Chosen (X : Z) (s : Frame) (b : Bid) : Prop where
  low : b.I ∈ s.d.K
  arg : b.A ∈ s.d.K
  dom : Level omegaZ b.I
  letter : X ∈ b.I
  cover : s.p ⊆ b.I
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
  obtain ⟨_,⟨t,_,e,U,a,r,_,i,_,k,I,l,A,c,_,_,rfl,y,o,x,_,p,g⟩,f⟩ := h
  have z : t = root := by simpa [root,natZ] using e
  rw [z] at r
  obtain ⟨j,rfl⟩ := omegaZ_cases i
  obtain ⟨m,rfl⟩ := omegaZ_cases k
  have w := (tag_iff u.cut).mp y
  rw [w] at f
  exact ⟨⟨j,m,I,A⟩,w,l,c,o,x,fun _ h => p _ h,f,g.imp_left fun q =>
    ⟨natZ_inj.mp q.1,natZ_inj.mp q.2.1,_,a,r,q.2.2⟩⟩

end On

end
end UniversalDet.Foundations.Race
