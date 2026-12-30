module

public import AbcConjecture.Foundations.WittJets.Definitions.WittAction
import AbcConjecture.Foundations.WittJets.LevelOperators.WittAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ}

private theorem wAct_map {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → Lvl Ω) (hL : ∀ z, (L z).dn = (L 0).dn)
    {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ)
    (coc : ∀ ξ ε, Near (ofUnit ((mkU L D ε)⁻¹ * (mkU L D ξ)⁻¹ * mkU L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, Near (ofUnit (mkU L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittVectorAction (fun z => (L z).map h) D c) := by
  obtain ⟨co, co', g, g', com, stab⟩ := exists_co (fun z => (L z).map h) D fun z => congrArg (homFiltration h) (hL z)
  refine ⟨⟨mkU _ D, wittUnipotent_zero _ D, co, co', g, g', com, stab, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (near_homFiltration h).2 (coc ξ ε)
    have inv : ∀ η, Units.map (homEnd Φ).toMonoidHom (mkU L D η)⁻¹ = (mkU (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_wittUnipotent L D h η))
    rwa [homFiltration_unit_smul, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_wittUnipotent L D h] at this
  · have := (near_homFiltration h).2 (pt z)
    rwa [homFiltration_unit_smul, map_wittUnipotent L D h] at this

theorem exists_wAct (hp : p ≠ 2) (X : ExactModuleSystem m Ω κ) {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittVectorAction (n := m + 1) (fun z => (X.plane z).map h) D c) := by
  obtain ⟨c₁, coc⟩ := X.unipotent_cocycle_smul_zeta_sim hp
  obtain ⟨c₂, pt⟩ := X.pt_sim hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [coc, pt] with D coc pt
  refine wAct_map X.plane (fun z => (X.plane_dn z).trans (X.plane_dn 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (coc (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end AbcFoundations.WittJets
