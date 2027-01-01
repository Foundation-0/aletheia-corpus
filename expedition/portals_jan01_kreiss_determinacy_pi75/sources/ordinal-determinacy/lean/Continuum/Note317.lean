import Continuum.JoinComposition
namespace CanonicalContinuum.Composition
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
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K

def Forever (M V : Z) := ∀ W, Geology.Ground V W →
    GapReal M W ∧ ¬ UniversalOD W ∧
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ W ∧ ∀ κ > α, Omega.Big W κ →
      ∃ A, IsPayoff W κ.toZFSet A ∧ OD W A ∧ ¬ WinnerIn W κ.toZFSet A

theorem note317 (m : ModelsZF M) (a : Star.AD M) :
    let I := Parameters.hereditary M (Parameters.realSets M)
    let D := Parameters.LΓ M
    ModelsZF I ∧ ModelsZF D ∧ Star.AD D ∧
    (∀ P R G, Base I P R → Generic I P R G → ModelsZFC (extension I G) →
      Forever (HOD M) (extension I G)) ∧
    (∀ P R G, Base D P R → Generic D P R G → ModelsZFC (extension D G) →
      Forever (HOD D) (extension D G)) := by
  refine ⟨(Parameters.real_model m).1,Parameters.lc m,Parameters.lc_ad m a,?_,?_⟩
  · intro P R G b g w W h
    obtain ⟨d,k,_⟩ := Parameters.real_sets317 m a b g w
    exact persists ⟨d,k⟩ h
  intro P R G b g w W h
  obtain ⟨d,k,_⟩ := Parameters.constructible317 m a b g w
  exact persists ⟨d,k⟩ h

theorem already (m : ModelsZFC V) (a : Forever M V) :
    GapReal M V ∧ ¬ UniversalOD V ∧
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ ∀ κ > α, Omega.Big V κ →
      ∃ A, IsPayoff V κ.toZFSet A ∧ OD V A ∧ ¬ WinnerIn V κ.toZFSet A :=
  a _ (Validation.self m)

end
end CanonicalContinuum.Composition
