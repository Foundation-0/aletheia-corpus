import Continuum.LabelDefined
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

theorem mono (m : ModelsZF M) (s : U ⊆ T) : Parameters.hereditary M U ⊆ I₀ := by
  intro a i
  obtain ⟨_,p,q,r,g⟩ := (Parameters.hereditary_iff m).mp i
  exact (Parameters.hereditary_iff m).mpr ⟨_,p,q,r,fun _ h =>
    (g _ h).enlarge (fun _ j => j.imp_right (fun b => s b))⟩

def Ext (M x : Z) := insert x (Parameters.realSets M)
def Inner (M x : Z) := Parameters.hereditary M (Ext M x)
def Fixed (M x : Z) := Parameters.hereditary M {x}

theorem seed (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) :
    ({x} : Z) ∈ Fixed M x := by
  have d : Def M (Params {x}) x := parameter i (.inr (mem_singleton.mpr rfl))
  have v : x ∈ Fixed M x := Parameters.introduce m (m.sing i) d
    (fun _ h => Parameters.ord_mem m (m.trans _ i h) (o _ h))
  apply Parameters.introduce m (m.sing i) (d.singleton m)
  intro y h
  obtain rfl := mem_singleton.mp h
  exact v

theorem enlarge (m : ModelsZF M) : Fixed M x ⊆ Inner M x := by
  apply mono m
  intro y h
  obtain rfl := mem_singleton.mp h
  exact mem_insert _ _

theorem parameters_in (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) :
    Ext M x ∈ Inner M x := by
  have d := Parameters.real_sets_od m
  have y : Def M (Params (Ext M x)) x := parameter i (.inr (mem_insert _ _))
  have b := (od_iff.mp d).enlarge (U := Params (Ext M x)) (fun _ k => .inl k)
  have q := Parameters.adjoin m y b
  have u := seed m i o
  have j := Parameters.trans m _ u (mem_singleton.mpr rfl)
  apply Parameters.introduce m q.1 q
  intro z h
  rcases mem_insert_iff.mp h with rfl|a
  · exact enlarge m j
  exact mono (T := Ext M x) m (fun _ k => mem_insert_of_mem _ k)
    (Parameters.trans m _ (Parameters.real_sets_in m) a)

theorem inner_model (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) :
    ModelsZF (Inner M x) :=
  Parameters.model m (Parameters.definable m (parameters_in m i o))

theorem fixed_model (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) :
    ModelsZF (Fixed M x) :=
  Parameters.model m (Parameters.definable m (seed m i o))

end
end CanonicalContinuum.Labels
