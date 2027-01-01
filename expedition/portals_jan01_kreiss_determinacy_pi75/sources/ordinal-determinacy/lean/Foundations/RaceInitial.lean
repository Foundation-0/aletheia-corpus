import Foundations.RaceRule

/-! The original game gives the ranked rule in every sufficiently
large cut. No assumption about that cut computing the winning region
is needed. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary

theorem shorten (m : ModelsZF Q) (h : Arena.Extend M omegaZ K p x q) :
    Arena.Extend Q omegaZ K p x q := by
  obtain ⟨_,i,f,_,_,s,y⟩ := h
  obtain ⟨n,rfl⟩ := omegaZ_cases i
  obtain rfl := (succ_iff _ _).mp s
  exact ⟨_,natZ_in_omega n,f,_,natZ_mem m _,s,y⟩

theorem send (m : ModelsZF Q) (u : B ∈ Q) (s : P ⊆ B)
    (l : ∀ q ∈ P, Arena.Lower a F (pair B q)) (h : Sends M omegaZ K p v w x P) :
    Down Q omegaZ K B F p a v w x := by
  obtain ⟨z,i,r,q,j,k⟩ := h
  obtain ⟨b,t,e⟩ := l q j
  have y := s j
  exact ⟨q,y,b,t,y,t,⟨_,m.ordered u (m.trans _ u y),rfl,e⟩,z,i,r,shorten m k⟩

theorem initial_options (m : ModelsZF M) (k : K ∈ M) (q : ModelsZF Q)
    (u : Positions M K ∈ Q) (s : P ⊆ Positions M K)
    (l : ∀ q ∈ P, Arena.Lower a F (pair (Positions M K) q)) (ne : X.Nonempty)
    (h : ∀ w ∈ K, Response K v w →
      (p ∈ Arena.owner M K .first → ∀ x ∈ X, Sends M omegaZ K p v w x P) ∧
      (p ∉ Arena.owner M K .first → ∃ x ∈ X, Sends M omegaZ K p v w x P)) :
    Options Q omegaZ (natZ 0) K X (Positions M K) F p a v := by
  intro w i r
  obtain ⟨f,g⟩ := h _ i r
  constructor
  · by_cases t : p ∈ Arena.owner M K .first
    · obtain ⟨x,e⟩ := ne
      exact ⟨_,e,send q u s l (f t x e)⟩
    obtain ⟨x,e,b⟩ := g t
    exact ⟨_,e,send q u s l b⟩
  intro n j y o x e
  obtain ⟨d,rfl⟩ := omegaZ_cases j
  obtain ⟨z,rfl,rfl⟩ := posZ_onto y
  exact send q u s l (f ((Arena.owner_iff m k .first z).mpr ((Weak.own_iff q _).mp o)) _ e)

theorem Window.legal (d : Window M Q K) (u : U ∈ ambient M K)
    (h : Legal M omegaZ (natZ 0) K X R U p v) :
    Legal Q omegaZ (natZ 0) K X R U p v := by
  obtain ⟨_,i,_,k,_,l,_,a,_,b,e,t,y,x,s,r,h⟩ := h
  exact ⟨_,i,_,k,_,l,_,a,_,b,e,t,y,x,s,r,h.imp_left
    (fun g => ⟨g.1,g.2.1,(d.codes u).mp g.2.2⟩)⟩

theorem initial_rule (d : Window M Q K) (r : Game M K X (row K D root) F)
    (b : Positions M K ∈ Q) :
    RankedRule Q omegaZ (natZ 0) K X D (moves K) (Positions M K) F := by
  rintro p i a _ ⟨_,_,rfl,g⟩
  obtain ⟨o,P,s,⟨v,l,k,h⟩,t⟩ := r.inside i g
  have u := small_mem r.label (show row K D root ⊆ K from sep_subset)
  have z : root = pair (natZ 0) (natZ 0) := by simp [root,natZ]
  exact ⟨Listing.ordinal_iff.mpr o,v,l,l,
    ⟨root,d.inner.ordered d.inner.empty d.inner.empty,z,_,d.wide u,row_iff.mpr rfl,
      d.legal u (legal_iff.mp k).2.2⟩,
    initial_options d.outer r.large d.inner b (mem_powerset.mp (mem_inter.mp s).1) t r.ne h⟩

end
end UniversalDet.Foundations.Race
