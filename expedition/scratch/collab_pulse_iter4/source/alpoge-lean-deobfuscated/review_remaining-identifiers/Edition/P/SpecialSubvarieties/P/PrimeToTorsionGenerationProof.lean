/- Reading edition
Assembles defining-matrix height facts into a proof of the torsion generation statement,
applying them at both the original and the product level.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.SpecialSubvarieties.P.ProductClosureGenerationFramework

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.PrimeToPTorsionGeneration
open Siegel2

theorem gen_spec_of_exists (f : IsTrivialOn) : GenerationFromBlock := fun params g j M W K l1 hRouting _ _ hW => by
  have m1 := f.bounded8 g M _ l1.1
  have hBaseSpec := f.bounded8 _ M _ hRouting.1
  have n1 := (f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ m1).1).2.2.2.2
  have hStep := (f.hNSucc _ _ _ (f.hFieldInput _ _ _ _ _ hBaseSpec).1).2.2.2
  have H : PointCountHypotheses (siegelProof g) (thetaConstantAtLevel M) (siegelProof (j * g)) (thetaConstantAtLevel M) (F.Subvariety2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)))
      (F.dim (siegelProof g) (F.coordForm (thetaConstantAtLevel M))) (F.Subvariety2 (siegelProof (j * g)) (F.coordForm (thetaConstantAtLevel M)))
      (F.dim (siegelProof (j * g)) (F.coordForm (thetaConstantAtLevel M))) shiftedVertexProduct fun c i => c ∘ Sum.map (certificateBoxes i) (certificateBoxes i) := by
    refine ⟨fun W K a b => ((f.binaryTag _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.hAnticommutators _ _ _ _ _ hBaseSpec).1, fun W W' a => (hStep.2 W a).2 W',
      fun τ h => ⟨((params g j).1 τ h).1, ((params g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, certificateBoxes,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.exists_generic_point2 hW K
  exact ⟨p, h1, h2, h4.trans (hStep.1 _ _ h3)⟩

end GrowthBounds.U.PrimeToPTorsionGeneration
