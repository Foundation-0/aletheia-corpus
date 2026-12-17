/- Reading edition
Proves that elements satisfying valuative bounds relative to coordinate charts at generic
points are realized by homogeneous polynomials of the appropriate degree.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.H.HomogeneousScalingIntegrality
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.E ProjectiveVarieties2.B Set

theorem valuative_homogeneous_lift : CoreFoundations → ValuativeHomogeneousLift := by
  intro o N n d k R J _ _ _ _ _ _ G x y D hDSpec hGenericPoint _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 hGenericPoint.1.1
  have hHomogMemIff : ∀ (f : Poly2 N k) m, homogeneousComponent m f ∈ hom_isSaturated (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => hGenericPoint.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : Poly2 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ hom_isSaturated (gen G) := fun f => (RatFuncGenericPoint.aeval_scaled_eq_zero_iff_components f).trans
    ⟨fun q => (congrArg (· ∈ hom_isSaturated (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (hHomogMemIff f m).2 (q m)),
      fun q m => (hHomogMemIff f m).1 (((o.gen N k J G).2.1 (fun _ => d) hDSpec.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G hDSpec.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (RatFuncGenericPoint.top hGenericPoint.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (RatFuncGenericPoint.int x0 h)
  refine RatFuncGenericPoint.exists_homogeneous_of_rees_mem (H := withJacobianMinors (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (withJacobianMinors (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end ProjectiveVarieties2.C
