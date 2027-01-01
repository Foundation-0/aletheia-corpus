import Foundations.RaceSpace

/-! Resolve the ranked outcome of the open auxiliary game. All
parameters of the strategy are chosen before the visible play.
Only the proof that it wins inspects the section at that play. -/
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
open Descriptive

def firstFrame (M Q K T E F a : Z) : Frame :=
  ⟨⟨Q,K,T,E,derived M K T E,moves K⟩,Positions M K,F,emptyHistory K,a⟩

theorem begin_game (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (d : SupercompactIn M δ) (r : root ∈ T)
    (h : Stretch.System M (rankIn M δ) T E H)
    (g : Game M (rankIn M δ) X (upper M (rankIn M δ) T E root) F)
    (o : pair (pair (Positions M (rankIn M δ)) (emptyHistory (rankIn M δ))) a ∈ F) :
    ∃ P s, Base M P ∧ On M P X 0 s ∧ s.d.Q ∈ M ∧
      ∀ x : Play (Letter X), playZ x ∈ M →
        (∃ W ∈ M, Section.Falls M omegaZ (natZ 0) T X (playZ x) E root W) →
        Failure x s := by
  obtain ⟨B,w,c⟩ := ceiling m.1 h.tree g.visible h.edges
  obtain ⟨S,U,G,V,l,b,i,j⟩ := stairs m u h.large w g.rank
  obtain ⟨Q,P,e,f,y,p,l',b'⟩ := space m u h.cut l b
    (v := ![T,E,derived M (rankIn M δ) T E,moves (rankIn M δ),Positions M (rankIn M δ),F])
    (by
      intro n; fin_cases n
      exact h.tree; exact h.edges; exact h.facts; exact moves_mem m.1 h.cut h.large
      exact g.board; exact g.rank)
  have t : Board Q (rankIn M δ) T E (derived M (rankIn M δ) T E) (moves (rankIn M δ)) :=
    ⟨f.model.1,y.top,(deep_cut m d).restrict y.lo,p 0,p 1,p 2,p 3,access _,live y u d h (p 0)⟩
  have q := f.model.1
  refine ⟨P,firstFrame M Q (rankIn M δ) T E F a,e,⟨⟨⟨f,t⟩,g.alphabet,r,p 4,p 5,
    initial_rule y g (p 4)⟩,position m.1 h.large [],o,posZ_isFunc []⟩,
    m.1.trans _ e.domain f.mem,?_⟩
  intro x v z
  obtain ⟨W,k,a'⟩ := c x v z
  have o' := l'.deep.model.1.trans _ i k
  exact ⟨S,U,W,G,V,l',o',restrict_falls q y.lo (q.trans _ l'.top o') a',b',j⟩

variable {D' : tree (Letter X × Letter Y)}

theorem win (m : ModelsZFC M) (u : UnboundedSupercompacts M) (d : SupercompactIn M δ)
    (y : Y ∈ M) (t : treeZ D' ∈ M) (w : Ranked M (rankIn M δ) D') :
    (worldGames M X).Can .second (Projects D' (Tracks M _)) := by
  obtain ⟨F,g,a,_,o⟩ := w
  obtain ⟨_,h⟩ := tree_system m.1 g.large g.cut g.visible y t
  obtain ⟨P,s,e,v,q,z⟩ := begin_game m u d (root_in D') h g o
  obtain ⟨x,i⟩ := g.ne
  obtain ⟨l,r⟩ := fresh e v
  obtain ⟨f,j,p⟩ := strategy e (e.inner.1.trans _ v.ready.world.mem v.visible) ⟨x,i⟩ l r rfl
  refine ⟨f,j,?_⟩
  intro x a b
  by_contra k
  exact exclude m u a q (p x a b) (z x a (Section.of_failure m g.visible y t a k))

theorem dichotomy (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (d : SupercompactIn M δ) (col : Collapsed M δ E) (x : X ∈ rankIn M δ) (ne : X.Nonempty)
    (y : Y ∈ M) (t : treeZ D' ∈ M) :
    (worldGames M X).Can .second (Projects D' (Tracks M _)) ∨
      (worldGames E X).Can .first (fun x => ¬ Projects D' (Tracks E _) x) :=
  (Auxiliary.split m u d col x ne y t).imp_left (win m u d y t)

end
end UniversalDet.Foundations.Race
