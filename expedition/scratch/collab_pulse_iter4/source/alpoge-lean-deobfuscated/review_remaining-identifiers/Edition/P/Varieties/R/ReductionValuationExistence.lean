/- Reading edition
Proves that discrete valuation reductions of smooth integral models admit a valuation ring
on the function field realizing reduction modulo the uniformizer, using imported order
estimates.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.H.HomogeneousFractionValuationRing

set_option autoImplicit false
namespace ProjectiveVarieties2.B
open MvPolynomial
theorem exists_dvr_reduction_of_foundations : ImportedFoundations → ExistsReductionValuationRing := by
  intro o N n d K R _ _ _ _ O π I x hO ir m hScale hTheta
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I hO m hScale π ir
  obtain ⟨ev, hEv⟩ : ∃ ev : Poly2 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : Poly2 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have hEvX : ∀ i, ev (X i) = x i := fun i => by rw [← hEv, map_X, aeval_X]
  have hEvC : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← hEv, map_C, aeval_C]
    rfl
  have hHomIff : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => hEv f ▸ hTheta.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.additionLawsExistIff N n O _).2 hScale).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, hV⟩ := HomogeneousLocalizationValuation.exists_valuation_of_homogeneous_prime ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((hHomIff f k h).2 z))) (hEvC π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (hHomIff f k h).1 z) h
      have := (hHomIff _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* Poly2 N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, hEvC, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (HomogeneousLocalizationValuation.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [hEvC, hEvC]; exact map_div₀ _ _ _⟩) (by simp only [hEvX]; exact hTheta.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [hEv]; exact hV⟩
  rw [hEv, ← hEvX, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end ProjectiveVarieties2.B
