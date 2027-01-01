import Continuum.RefereeMissing
import GoldIntegration.Paper
import V3Main.EveryGround
import V3Invariant.Generic
import V3Reflection.Second
import V3Invariant.Down
import Continuum.Crossing
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

open V3Invariant UniversalDet.Foundations.Berkeley
variable {Ω : Cardinal.{0}}

open UniversalDet.Boundary UniversalDet.Measure CanonicalContinuum.TailGame.ByChoice

theorem no_real_order (m : ModelsZF D) (a : Boundary.AD D) :
    ¬ Wellorderable D (Boundary.Cantor D) := by
  rintro ⟨L,hl,o,F,hf,_,onto⟩
  let E (A : Z) := L.sep fun i => ev F i ∈ A
  let s := graphOn (TA.powers D (Boundary.Cantor D)) fun A => ev F (firstIn (E A))
  have sm : s ∈ D := graph_mem m (m.power _ (cantor_mem m)) (by unfold E firstIn; model)
  have sel : Nonempty (Selection D (space D w₀)) := by
    refine ⟨s, sm, ?_⟩
    intro A ha sub ne
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,e⟩ := onto _ (sub hx)
    have h : E A ∈ D := Rel.sep m hl (by model)
    have d : E A ⊆ L := fun _ b => (mem_sep.mp b).1
    have t : ZFSet.Nonempty (E A) := ⟨i,mem_sep.mpr ⟨hi,e.symm ▸ hx⟩⟩
    obtain ⟨j,hj,hq,_⟩ := (pick m hl o (show L ⊆ L from fun _ b => b)).picks _ h d t
    have u : firstIn (E A) = j := (pair_graphOn.mp hq).2.symm
    refine ⟨_,(mem_sep.mp hj).2,pair_graphOn.mpr ⟨TA.mem_powers.mpr ⟨ha,sub⟩,by rw [u]⟩,?_⟩
    intro z hz
    exact (pair_graphOn.mp hz).2.trans (congrArg _ u)
  obtain ⟨r⟩ := sel
  rcases a _ (TailGame.ByChoice.internal m r) with ⟨_,h,w⟩|⟨_,h,w⟩
  · exact no_first m r h w
  exact no_second m r h w

end
end V3Main
