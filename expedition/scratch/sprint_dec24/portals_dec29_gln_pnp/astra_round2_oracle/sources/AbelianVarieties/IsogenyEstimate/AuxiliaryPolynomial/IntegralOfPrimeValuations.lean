import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Multiplicity.Global

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.IntegralOfPrimeValuations

open Polynomial IntermediateField IsogenyEstimate.M.DerivationValuationBound

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem integral_of_primeVal {kap K : Type} [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    {s : K} (hK : FiniteDimensional kap⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimate.G.IsPrimeVal (κ := kap) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin kap {s}) y := by
  classical
  let A := Algebra.adjoin kap {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton kap s⟩ : A) : kap[X] →ₐ[kap] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin kap {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap kap K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A kap⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension kap⟮s⟯ K
  have hAle : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← toAdd_nonneg_iff]
    refine hy (toAdd (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hAle P (algebraMap kap A c)
      have h2 := hAle P (algebraMap kap A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap kap K c) * P.valuation K (algebraMap kap K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap kap K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [toAdd_apply, additiveValuationOf, this]; simp
    · rw [toAdd_nonneg_iff]
      exact hAle P ⟨s, Algebra.self_mem_adjoin_singleton kap s⟩
    · rw [toAdd_apply, additiveValuationOf, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end IsogenyEstimate.X.IntegralOfPrimeValuations
