/- Reading edition
Uses a valuation and automorphism lifting hypothesis to derive the required algebraicity
statement over an algebraic closure of a rational function field.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.C.ConstantFieldInertiaSpecialization
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem flatFrameDescent_of_imported : InertiaLift → UnramifiedConstantsDescent := by
  intro lift k Ω _ _ _ _ _ _ _ T hT
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k (RatFunc (algebraicClosure k Ω))).injective
  obtain ⟨T', f, h⟩ := ConstantFieldInertiaLifting.exists_inertia_lift_of_constants (algebraicClosure k Ω) (fun elem σ₀ i => by
    have : IsAlgClosure (RatFunc (algebraicClosure k Ω)) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨O, σ, h⟩ := lift ℚ (RatFunc (algebraicClosure k Ω)) Ω elem (.ofRingEquiv (f := σ₀) fun q => RingHom.map_rat_algebraMap σ₀.toRingHom q) i
    exact ⟨O, σ.toRingEquiv, h⟩) hT
  refine ⟨T', f, fun c => ⟨fun u O' m τ i => ?_, ConstantFieldInertiaLifting.indexWeight c⟩⟩
  obtain ⟨O, σ, a, b, e⟩ := h O' τ m i
  exact Subtype.ext ((e c).symm.trans (u O a σ b))
end SmoothHypersurfaces2
