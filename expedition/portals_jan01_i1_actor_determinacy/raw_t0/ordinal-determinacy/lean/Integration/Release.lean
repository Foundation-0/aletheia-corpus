import Integration.Martin
import Foundations.TowerOrdinary
import UniversalDet.ComparisonDomains
import UniversalDet.ComparisonPreserveChain

/-! An explicit substitution for the earlier conditional conjunction
and a second entry point for future stationary-tower proofs. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}

open Foundations
variable {Ω : Cardinal.{0}}

theorem coexistence (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    OrdinalUA D ∧ ∃ K, OmegaOne D K ∧ Fn D (level D K) ∧
      Fn D (fun i => quasi D (level D K i)) ∧
      (∀ i ∈ D, i.IsOrdinal → graphOn i (fun j => pair (level D K j) (quasi D (level D K j))) ∈ D ∧
        ∀ j ∈ i, towerPair D (level D K j) (level D K i)) ∧
      (∀ X ∈ D, X.IsOrdinal → ∃ i ∈ D, i.IsOrdinal ∧ X ∈ level D K i) :=
  Boundary.coexistence m dc ta ((ordinal_iff m).mp (TA.direct_UA m dc ta))

/-- This variant specifies the actual ground forcing. The residual
structural conditions are in addition to well-foundedness. -/
def ConcreteSupply :=
  ∀ M : Z, ∀ m : ModelsZFC M, ∀ cnt : (M : Set Z).Countable, UnboundedSupercompacts M →
    ∀ κ, ∀ sk : SupercompactIn M κ, ∃ wf : Tower.Precipitous M κ,
      let s := Tower.ordinary m cnt sk wf
      Sealing.Core s ∧ Sealing.Projects s ∧ Sealing.Joins s

theorem concrete_supply (h : ConcreteSupply) : Sealing.Structural := by
  intro M m cnt unb κ sk
  obtain ⟨wf,p⟩ := h M m cnt unb κ sk
  exact ⟨Tower.ordinary m cnt sk wf,p⟩

theorem concrete (v : Vopenka Ω) (s : ConcreteSupply)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, Joint Ω D K W :=
  structural v (concrete_supply s) n

end
end UniversalDet.Integration
