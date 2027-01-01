import Continuum.ParameterReals
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

theorem stage_def (m : ModelsZF M) (a : Def M (Params A) T) (k : Δ ∈ M) :
    Def M (Params A) (Construct.stage T ∅ η) := by
  apply Def.by_unique m (Construct.stage_value m a.1 m.empty k).1
    (Construct.layer_code (some (0 : Fin 3)) (some 1) (some 2) none) ![T,∅,Δ]
  · intro i; fin_cases i
    · exact a
    · exact Def.empty m
    exact parameter k (.inl (isOrdinal_toZFSet _))
  exact fun _ i => Construct.layer_iff m a.1 m.empty k i

theorem defined_subset (m : ModelsZF M) (a : Def M π X) (h : ∀ x ∈ X, Def M π x)
    (t : Construct.Definable X ∅ A) : Def M π A := by
  obtain ⟨s,n,φ,v,i,e⟩ := t
  have r := (relativize (m.trans _ a.1) a.members φ).constants (fun j => h _ (i j))
  have q : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) := by
    funext z
    simp
  simp only [q] at e
  apply Class.capture m _ a.1 s
  apply (a.members.conj r).change
  intro w _
  exact ⟨fun ⟨j,l⟩ => (e _ j).mpr l,fun l => ⟨s l,(e _ (s l)).mp l⟩⟩

theorem finite_def (m : ModelsZF M) (a : Def M (Params T) X)
    (h : ∀ x ∈ X, Def M (Params T) x) (k : Δ ∈ M) :
    ∀ x ∈ Construct.stage X ∅ η, Def M (Params T) x := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro x i
    rcases Construct.mem_stage.mp i with l|⟨β,b,w⟩
    · exact h _ l
    have e := m.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr b)
    exact defined_subset m (stage_def m a e) (ih β b e) w

def built (M X : Z) := Construct.sectionL M X ∅

theorem seed (m : ModelsZF M) (i : X ∈ M) : X ∈ built M X := by
  have e : Ordinal.toZFSet (0 : UniversalDet.Ord) ∈ M := by simpa using m.empty
  have k := Construct.stage_mem m i m.empty e
  rwa [Construct.initial] at k

theorem generated (m : ModelsZF M) (i : X ∈ M) (t : X.IsTransitive) :
    ∀ a ∈ built M X, Def (built M X) (Params (insert X X)) a := by
  have d := Construct.model m i m.empty t
  have b := seed m i
  intro a h
  obtain ⟨η,j,l⟩ := (Construct.mem_section m i m.empty).mp h
  exact finite_def d (parameter b (.inr (mem_insert _ _)))
    (fun _ z => parameter (d.trans _ b z) (.inr (mem_insert_of_mem _ z)))
    (Construct.ordinal m i m.empty t j) a l

end
end CanonicalContinuum.Parameters
