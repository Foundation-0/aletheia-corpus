/- Reading edition
Proves the existence of a general linear change of coordinates and a coordinate selection
placing a smooth homogeneous ideal in good position relative to a given independent
family.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.H.HomogeneousEvaluationAndNullstellensatz
import P.Varieties.L.LinearProjectionAndTranscendence
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.W
open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E Set

theorem linear_position_holds : DirectionsIncluded → ArithmeticComputability2 → LinearNormalizationExists → NoetherPositionExists := by
  intro _ _ hSetup N n k _ _ I w scaleChain hI li
  obtain ⟨P, pr, hP, l1⟩ := scaleChain.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : Poly2 N k →+* Poly2 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at hP
  have le : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
  obtain ⟨J, aevalAlgClosure, hSum, hCubic, hEstimate⟩ := Siegel6.exists_relation_transfer I w hI fun P h f z m =>
    (HomogeneousEvaluation.comp h one_pos m f).symm.trans (by rw [z, map_zero])
  obtain ⟨l, hl, nz⟩ := hSetup N (n + 1) k J hSum fun l hl => hEstimate l (Siegel6.vanishingLocus2 (P := P) (o := ⟨0, n.succ_pos.trans_le le⟩)
    (fun f m => (hP f).2 fun _ => ⟨0, I.mul_mem_left _ m⟩) (fun f m => (hP f).1 m)
    (fun m => X_ne_zero _ (l1 _ m (isHomogeneous_X _ _)))
    (fun L _ φ x a b => (scaleChain.smooth L φ x a b).imp fun _ h _ q => h.2.ge q) l (hl 0))
  obtain ⟨g, κ, inj, H⟩ := Siegel6.exists_noether_position li l hl fun x m z => nz k (RingHom.id k) x ⟨z, hCubic x m⟩
  refine ⟨g, κ, inj, fun K _ φ x q => ?_, fun v m z => by_contra fun v0 => ?_⟩
  · by_contra! z
    obtain ⟨i, hi⟩ := nz K φ _ ⟨mt (H K φ x).1 q.1, fun f m => by
      refine Eq.trans ?_ (q.2 _ (Ideal.subset_span ⟨f, aevalAlgClosure m, rfl⟩))
      refine Eq.trans ?_ (eval₂Hom_bind₁ φ x _ f).symm
      exact congrArg (eval₂ φ · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])⟩
    exact hi ((H K φ x).2 z i)
  · obtain ⟨i, hi⟩ := nz k (RingHom.id k) _ ⟨mt (H k (RingHom.id k) v).1 v0, hCubic _ m⟩
    exact hi ((H k _ v).2 z i)

end ProjectiveVarieties2.W
