/- Reading edition
Uses the core hypotheses and a frame witness to show that
separating sections at the generic point imply general type.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.H.HomogeneousDerivationLemmas
import P.Varieties.H.HomogeneousScalingIntegrality
import P.Varieties.P.PrimalityViaBoundedDegree
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.E ProjectiveVarieties2.B Set

theorem general_type_of_sections : CoreFoundations → HasFrameWitness → SectionsImplyGeneralType := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D hDProp hGenericPoint coordForm m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D hDProp hGenericPoint coordForm
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 hGenericPoint.1.1
  have hHomogMemIff : ∀ (f : Poly2 N k) m, homogeneousComponent m f ∈ hom_isSaturated (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => hGenericPoint.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : Poly2 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ hom_isSaturated (gen G) := fun f => (RatFuncGenericPoint.aeval_scaled_eq_zero_iff_components f).trans
    ⟨fun q => (congrArg (· ∈ hom_isSaturated (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (hHomogMemIff f m).2 (q m)),
      fun q m => (hHomogMemIff f m).1 (((o.gen N k J G).2.1 (fun _ => d) hDProp.1).2.1 f q m)⟩
  have on : On2 (gen G) (algebraMap k R) x := (o.areaExport N d k R J G x hDProp.1 hGenericPoint).1.1
  have va : ∀ f ∈ hom_isSaturated (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := hDProp.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    ThreeTermEstimates.forms2 (M := fun a => aeval x (jacobianMinor G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((LocalCompleteIntersection.mem_saturation_iff_vanishes o hDProp.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [crossMinorDifference, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := ThreeTermEstimates.embed2 (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (ThreeTermEstimates.algebraicIndependent_ratios_of_jacobian o.toDirectionsIncluded hDProp.2.1 (RatFuncGenericPoint.top hGenericPoint.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine ThreeTermEstimates.isGeneralType_of_algebraicIndependent_ratios o.hundred_le_lam coordForm m0 (fun i => (r₃ m (g i)).2 fun O l c hcSpec n1 q => ?_) a b
  rw [ThreeTermEstimates.mul_div_pow_rearrange n1 e, ← hg i (l, c)]
  exact ThreeTermEstimates.mem_hom_iff_intertwines (hh i (l, c)).1 hcSpec q
end ProjectiveVarieties2.C
