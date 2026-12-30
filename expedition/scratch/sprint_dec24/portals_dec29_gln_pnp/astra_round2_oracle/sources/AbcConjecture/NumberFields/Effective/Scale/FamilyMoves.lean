import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E.Rep AbcNumberFields.E.Exact

private theorem off_self {σ : Type} [Fintype σ] (Z : σ → IVar) : Off Z Z 0 := by
  simp [Off, JetTheory.pr]

private theorem loc_app {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IVar)
    (hZ : ∀ α, JetTheory.Loc (Z α)) (β : τ) : JetTheory.Loc (app φ Z β) :=
  (JetTheory.Loc.pi hZ).comp fun v => φ v β

theorem moveCompositionOf_holds₂ : MoveCompositionOf := by
  intro kits A q σ _ Z pt hZ
  obtain ⟨-, -, -, -, hMap, -, -, -, -, hOffMv, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLimitIsoSymmetric, hTransferStatement₂,
    -, -, -, -, -⟩ := kits.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact off_self Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : Off (mvF g (mvF g' Z)) (mvF g (app φ' Z)) p' :=
        hOffMv _ _ _ g (fun α => (hZ α).variableMap₅ g') (loc_app φ' Z hZ) hg'
      have h2 : Off (app φ' (mvF g Z)) (app φ' (app φ Z)) p :=
        hMap (mvF g Z) (app φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact hTransferStatement₂ _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith

end AbcNumberFields.E.Scale
