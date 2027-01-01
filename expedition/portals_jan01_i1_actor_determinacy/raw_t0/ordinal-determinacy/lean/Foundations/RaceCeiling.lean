import Foundations.RaceImpossible

/-! Bound the possible section ranks for all internal plays before
the strategy is built. A rank witness restricts to any transitive
world containing it. -/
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

def rankTest : Block.Predicate (Fin 6) (Fin 1) :=
  fun W v u F => Section.Falls W (v 0) (v 1) (v 2) (v 3) (u 0) (v 4) (v 5) F

theorem rank_code : Block.Described rankTest :=
  fun i j f => Section.falls_code (i 0) (i 1) (i 2) (i 3) (j 0) (i 4) (i 5) f

def CoversRanks (M T X E B : Z) :=
  ∀ x : Play (Letter X), playZ x ∈ M →
    (∃ F ∈ M, Section.Falls M omegaZ (natZ 0) T X (playZ x) E root F) →
    ∃ F ∈ B, Section.Falls M omegaZ (natZ 0) T X (playZ x) E root F

theorem ceiling (m : ModelsZF M) (t : T ∈ M) (x : X ∈ M) (e : E ∈ M) :
    ∃ B ∈ M, CoversRanks M T X E B := by
  obtain ⟨B,i,h⟩ := Block.collection m (book_mem m m.omega_mem x) rank_code
    (v := ![omegaZ,natZ 0,T,X,E,root]) (by
      intro n; fin_cases n; exact m.omega_mem; exact natZ_mem m _; exact t
      exact x; exact e; exact m.ordered m.empty m.empty)
  exact ⟨B,i,fun y a => h (fun _ => playZ y) (fun _ => book_iff.mpr ⟨a,play_isFunc y⟩)⟩

theorem restrict_falls {x : Z} (q : ModelsZF Q) (s : Q ⊆ M) (f : F ∈ Q)
    (h : Section.Falls M omegaZ (natZ 0) T X x E root F) :
    Section.Falls Q omegaZ (natZ 0) T X x E root F := by
  constructor
  · obtain ⟨_,_,_,_,e,i⟩ := h.1
    have j := q.trans _ f i
    exact ⟨_,snd_in q.trans j,_,fst_in q.trans j,e,i⟩
  rintro i j t u a b ⟨_,r,p,l⟩
  have z := h.2 _ j _ u _ (s b) ⟨_,s r,p,l⟩
  refine ⟨z.1,?_⟩
  rintro k v y w g o n t' ⟨_,c,d,e⟩
  obtain ⟨_,a',_,_,r',m⟩ := z.2 _ v y _ g o n t' ⟨_,s c,d,e⟩
  exact ⟨_,a',_,fst_in q.trans (q.trans _ f m),r',m⟩

theorem contain [Fintype ι] (m : ModelsZF M) (u : UnboundedSupercompacts M)
    {v : ι → Z} (h : InModel M v) : ∃ δ, SupercompactIn M δ ∧ InModel (rankIn M δ) v := by
  obtain ⟨B,i,t⟩ := Tower.bounded_tuple m h
  obtain ⟨δ,g,a⟩ := u _ (m.rankOrdinal i)
  exact ⟨δ,a,fun j => (Magidor.cut m a).trans _ (rankIn_iff.mpr ⟨i,g⟩) (t j)⟩

theorem stairs (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (k : K ∈ M) (b : B ∈ M) (f : F ∈ M) :
    ∃ S U G V, Ladder M S K U ∧ Ladder M G S V ∧ B ∈ S ∧ F ∈ G := by
  obtain ⟨δ,d,h⟩ := contain m.1 u (v := ![K,B]) (by intro i; fin_cases i; exact k; exact b)
  have l := Band.ladder m u d (h 0)
  obtain ⟨η,a,z⟩ := contain m.1 u (v := ![rankIn M δ,F]) (by
    intro i; fin_cases i; exact l.top; exact f)
  exact ⟨_,_,_,_,l,Band.ladder m u a (z 0),h 1,z 1⟩

end
end UniversalDet.Foundations.Race
