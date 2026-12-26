/- Reading edition
Uses bounded polynomial representations to obtain eventual bounds for rational
expressions, annihilating polynomials, and implicit derivatives over finitely generated
fields.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.D.DerivationsOfAlgebraicElements
set_option autoImplicit false

open Filter

namespace SmoothHypersurfaces2.Vojta

theorem eventual_expression_bounds : WordPolynomialBounds → Sized2 := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := AlgebraicElementRelations.exists_aeval_fraction_of_mem_adjoin y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := AlgebraicElementRelations.exists_simple_root_relation_of_algebraic y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (AlgebraicElementRelations.coeff_ne_zero_and_sum_eq_zero_of_simple_root y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (AlgebraicElementRelations.coeff_ne_zero_and_sum_eq_zero_of_simple_root y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := AlgebraicElementRelations.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (AlgebraicElementRelations.aeval_pderiv_add_eq_derivation_aeval y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end SmoothHypersurfaces2.Vojta
