import Continuum.LongConclusion
namespace CanonicalContinuum.Algebras
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Search.Code.Listing UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Successor UniversalDet.Companion UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Foundations.Construct
open CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {V M B D K X C F S A x z J W I Y : Z} {η α β ρ : UniversalDet.Ord}
variable {ι : Type} {φ : Form (Fin 2)} {w : Form (Fin 1)}
local notation "L" => Expanded.carrier (N V)
local notation "E" => η.toZFSet
local notation "H" => sets V η.toZFSet

/-- Club filter with a supplied domain. The domain can differ from
the ordinal algebra internally computed by the recipient. -/
def club (M C : Z) :=
  ((CountableIn M C).powerset ∩ M).sep (OnClub M C)

def Codes (M C F : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ V ∈ M, ClubCode.Space M w C V ∧
    ∀ A ∈ M, A ∈ F ↔ (∀ x ∈ A, x ∈ V) ∧ ClubCode.Contains M w C A

theorem codes (c f : ι) : Expressible (fun M v => Codes M (v c) (v f)) := by
  unfold Codes
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply ClubCode.contains_code

theorem club_mem (m : ModelsZF M) (h : C ∈ M) : club M C ∈ M := by
  have k := (ClubCode.contains_code (ι := Option (Fin 2)) (some 0) (some 1) none).sep
    m (m.power _ (countable_in m h)) ![omegaZ,C]
    (by intro i; fin_cases i; exact m.omega_mem; exact h)
  unfold club
  rw [show OnClub M C = ClubCode.Contains M omegaZ C from
    funext (fun _ => propext (ClubCode.contains m h).symm)]
  exact k

theorem club_iff : A ∈ club M C ↔ (A ⊆ CountableIn M C ∧ A ∈ M) ∧ OnClub M C A := by
  rw [club,mem_sep,mem_inter,mem_powerset]

theorem codes_iff (m : ModelsZF M) (h : C ∈ M) (hf : F ∈ M) :
    Codes M C F ↔ F = club M C := by
  constructor
  · rintro ⟨w,_,o,V,hv,v,l⟩
    obtain rfl := Seed.omega_iff.mp o
    obtain rfl := ClubCode.unique m hv v
    ext A
    rw [club_iff]
    constructor
    · intro k
      have ha := m.trans _ hf k
      obtain ⟨u,t⟩ := (l _ ha).mp k
      exact ⟨⟨fun {_} => u _,ha⟩,(ClubCode.contains m h).mp t⟩
    exact fun ⟨⟨u,ha⟩,t⟩ => (l _ ha).mpr ⟨fun _ k => u k,(ClubCode.contains m h).mpr t⟩
  rintro rfl
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,countable_in m h,ClubCode.space _ _,?_⟩
  intro A ha
  rw [club_iff,ClubCode.contains m h]
  exact ⟨fun ⟨⟨u,_⟩,t⟩ => ⟨fun _ k => u k,t⟩,fun ⟨u,t⟩ => ⟨⟨fun {_} => u _,ha⟩,t⟩⟩

def Recognizes (V B : Z) (φ : Form (Fin 2)) :=
  ∀ η : UniversalDet.Ord, η.toZFSet ∈ B → ∀ C ∈ B,
    Holds B φ ![η.toZFSet,C] ↔ C = sets V η.toZFSet

def Rebuild (φ : Form (Fin 2)) (B x : Z) :=
  ∃ d ∈ B, OrdinalTest d ∧ ∃ C ∈ B, Holds B φ ![d,C] ∧
    ∃ X ∈ B, Berkeley.Base B C X ∧ ∃ F ∈ B, Codes B C F ∧ RelL B X F x

theorem rebuild_code (a : ι) : Expressible (fun M v => Rebuild φ M (v a)) := by
  unfold Rebuild
  apply Expressible.bound
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · obtain ⟨q,k⟩ := pure_expr φ (β := Option (Option ι)) ![some none,none]
    refine ⟨q,?_⟩
    intro M m P v h
    refine (k M m P v h).trans ?_
    exact Iff.of_eq (congrArg (Holds M φ) (funext fun i => by fin_cases i <;> rfl))
  apply Expressible.bound
  apply Expressible.conj (code_base _ _)
  apply Expressible.bound
  apply Expressible.conj (codes _ _)
  apply rel_code

end
end CanonicalContinuum.Algebras
