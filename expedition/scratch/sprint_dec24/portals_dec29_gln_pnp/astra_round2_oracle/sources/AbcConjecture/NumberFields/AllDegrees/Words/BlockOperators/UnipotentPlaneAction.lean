import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement
import AbcConjecture.Foundations.WittJets.LevelOperators.WittAction

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.WittJets AbcFoundations.JetTheory HCone

variable {p : ℕ} [Fact p.Prime] {Ω M : FiniteLengthSystem.{0} (Kb p)}

private theorem exists_wittAction_eq_unipotentFamily {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → Lvl Ω) (hL : ∀ z, (L z).dn = (L 0).dn)
    {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ)
    (coc : ∀ ξ ε, Near (ofUnit ((mkU L D ε)⁻¹ * (mkU L D ξ)⁻¹ * mkU L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, Near (ofUnit (mkU L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : WittVectorAction (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = mkU (fun z => (L z).map h) D ξ := by
  obtain ⟨co, co', g, g', com, stab⟩ := exists_co (fun z => (L z).map h) D fun z => congrArg (homFiltration h) (hL z)
  refine ⟨⟨mkU _ D, wittUnipotent_zero _ D, co, co', g, g', com, stab, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (near_homFiltration h).2 (coc ξ ε)
    have inv : ∀ η, Units.map (homEnd Φ).toMonoidHom (mkU L D η)⁻¹ = (mkU (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_wittUnipotent L D h η))
    rwa [homFiltration_unit_smul, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_wittUnipotent L D h] at this
  · have := (near_homFiltration h).2 (pt z)
    rwa [homFiltration_unit_smul, map_wittUnipotent L D h] at this

theorem planeActsByMkU : PlaneActsByMkU := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, coc⟩ := X.unipotent_cocycle_smul_zeta_sim hp
  obtain ⟨c₂, pt⟩ := X.pt_sim hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [coc, pt] with D coc pt
  refine exists_wittAction_eq_unipotentFamily X.plane (fun z => (X.plane_dn z).trans (X.plane_dn 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (coc (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
