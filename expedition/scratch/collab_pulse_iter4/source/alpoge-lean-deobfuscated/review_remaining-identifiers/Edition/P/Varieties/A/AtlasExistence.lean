/- Reading edition
Proves that a frame of derivations admits an admissible atlas of places, by constructing
finite form specializations of a finitely generated fraction subalgebra.
-/

import P.Varieties.L.LogJacobianValuationBounds
import P.Varieties.V.ValuationIntegralityCriterion
import P.Varieties.D.DerivationsPreserveIntegrality
set_option autoImplicit false

namespace ProjectiveVarieties2.K

theorem LogJacobianValuation.ex (o : ImportedAssumptions) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, LogJacobianValuation.MonomialCertificate A 𝓛 := by
  have hOSpec := o.patchAux k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := hOSpec
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | ProjectiveVarieties2.B.OrbitDistance.IsDiscreteLocalizationOf (integralClosure A E) O}, fun O h => ⟨⟨h.1, (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => ProjectiveVarieties2.B.OrbitDistance.IsDiscreteLocalizationOf.sub2 h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring A δ (o.holomorphicInput k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have hbNe := nonZeroDivisors.ne_zero hb
    refine (ProjectiveVarieties2.B.OrbitDistance.fin (K := E) hbNe).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 hbNe)
  · exact ProjectiveVarieties2.B.OrbitDistance.mem_hom_iff_intertwines (R := A) O (fun r => hO r r.2)
      (ProjectiveVarieties2.DerivationIntegrality3.holomorphic A fg hOSpec q fun _ _ _ => o.mem_range_of_mem_all_dvr (integralClosure A E) E q fun O' hOMem h => hq O' ⟨hOMem, h⟩)

theorem atlas_of_assumptions : ImportedAssumptions → DerivationIntegrality5 → AdmissibleSetExistence2 := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F hF => LogJacobianValuation.exists_finite_form_specialization o (LogJacobianValuation.ex o) y μ F hF

end ProjectiveVarieties2.K
