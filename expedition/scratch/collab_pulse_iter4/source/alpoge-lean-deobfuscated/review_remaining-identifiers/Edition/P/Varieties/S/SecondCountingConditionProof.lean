/- Reading edition
Deduces generation by derivations from a model. After choosing homogeneous generators for the saturated
ideal, the proof transports the generating property along the isomorphism between generic points.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.M.ModelGenericPoints
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.B

theorem model_implies_derivationGenerated : CoreFoundations → MainTheorems.ModelImpliesDerivationGenerated := by
  intro o N n d a b K _ _ S I a0 hSpec M g
  refine ⟨((o.additionLawsExistIff N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.additionLawsExistIff N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := ModelGenericPoints.exists_homogeneous_generators_of_saturated M.cut
  obtain ⟨⟨l, hXNotMem⟩, R₀, _, _, x₀, hPointMem, gt⟩ := ModelGenericPoints.point2 o.toDirectionsIncluded o.uniformBound4 o.patchCompatibility a0 hSpec h M
  have hGenericPoint : IsGeneratingGenericPoint G x := ⟨⟨fun z => hXNotMem ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.areaExport N d K R₀ J G x₀ h hPointMem).2.2.1 R x hGenericPoint
  exact ModelGenericPoints.translateWitt o.sub e gt (o.areaExport N d K R J G x h hGenericPoint).2.1
end ProjectiveVarieties2.C
