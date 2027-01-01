import Foundations.RaceCeiling

/-! Put the game, both ladders and the witnesses for computing
small maps inside a single large rank. A further rank bounds the
entire domain of the strategy tables. -/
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

theorem space [Fintype ι] (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (z : ModelsZF K) (l : Ladder M S K U) (h : Ladder M G S V)
    {v : ι → Z} (p : InModel M v) :
    ∃ Q P, Base M P ∧ World M P Q ∧ Window M Q K ∧ InModel Q v ∧
      Ladder Q S K U ∧ Ladder Q G S V := by
  obtain ⟨B,b,t⟩ := Tower.bounded_tuple m.1 p
  have e := m.1.power _ h.top
  obtain ⟨C,c,y⟩ := Band.bounds m.1 e
  obtain ⟨δ,s,d⟩ := contain m.1 u (v := ![ambient M G,C,B,U,V]) (by
    intro i; fin_cases i; exact e; exact c; exact b; exact l.table; exact h.table)
  have q := Magidor.zfc m s
  have a := m.1.rank_mem s.2.1.1
  have w : ambient M G ∈ rankIn M δ := d 0
  have r := Tower.lower m.1 h.top h.deep.model.1.trans
  have g := Stretch.small_mem h.top (show G ⊆ G from fun _ i => i)
  have k := h.deep.model.1.trans _ h.base l.base
  have x : ambient M K ⊆ ambient M G := by
    intro i j
    obtain ⟨e',u'⟩ := mem_inter.mp j
    exact Stretch.small_mem u' (fun _ f => h.deep.model.1.trans _ k (mem_powerset.mp e' f))
  obtain ⟨η,o,v'⟩ := u _ (m.1.rankOrdinal a)
  exact ⟨_,_,⟨m,m.1.rank_mem v'.2.1.1,Magidor.zfc m v',(Lift.rich_cut m.1 v').closed⟩,
    ⟨rankIn_iff.mpr ⟨a,o⟩,q,(Lift.rich_cut m.1 s).closed⟩,window m.1 q.1 z y w (d 1) (r k) x,
    fun i => q.1.trans _ (d 2) (t i),
    l.cut q.1 (q.1.trans _ w (r h.base)) (d 3) y w (d 1)
      (fun _ j => r (h.deep.model.1.trans _ h.base j)) (r h.base),
    h.cut q.1 (q.1.trans _ w g) (d 4) y w (d 1) r g⟩

def emptyPast : Past :=
  ⟨⟨⟨∅,∅,∅,∅,∅,∅⟩,∅,∅,∅⟩,⟨∅,∅⟩,⟨0,0,∅,∅⟩,∅,∅,∅⟩

def init (s : Frame) : State := ⟨s,0,∅,fun _ => emptyPast⟩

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
end UniversalDet.Foundations.Race
