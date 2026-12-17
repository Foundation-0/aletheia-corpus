/- Reading edition
Proves that for a prime ideal with good integral reduction, every generic point over an
extension field admits a compatible valuation ring attached to the reduced ideal.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.H.HomogeneousFractionValuationRing
import P.Varieties.H.HomogeneousQuotientValuations

set_option autoImplicit false
namespace ProjectiveVarieties2.D
open MvPolynomial
theorem exists_valuation_of_generic_point : GeometricHypotheses → primeReductionContent → centeredValuationExists := by
  intro o hPrimeRed N n d a b K _ _ O I m scaleChain R _ _ x thetaProducts
  obtain ⟨-, p0, hXBound, e, cn⟩ := hPrimeRed N n d a b K O I m scaleChain
  obtain ⟨ev, hEv⟩ : ∃ ev : Poly2 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : Poly2 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have hEvX : ∀ i, ev (X i) = x i := fun i => by rw [← hEv, map_X, aeval_X]
  have hEvC : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← hEv, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : Poly2 N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ specialSaturation (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((thetaProducts.1 _ k (h.map _)).2 ((hEv f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.additionLawsExistIff N n O _).2 scaleChain).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (hXBound l))
  obtain ⟨V, v1, v2, v3⟩ := Projective2.exists_valuation_of_homogeneous_prime ev hEvC p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.HomogeneousLocalizationValuation.exists_homogeneous_localization_subring ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, hKerIff, hValLe, hSubMem⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← hEv]
        exact (thetaProducts.1 _ _ q).1 t)
      have := (thetaProducts.1 _ _ (q.sub ((hKerIff.map _).C_mul c))).1 hSubMem
      rw [map_sub, hEv, map_mul ev, map_pow, map_mul, aeval_C, hEv, sub_eq_zero] at this
      exact ⟨c, f₀, hKerIff, hValLe, this⟩) (B.HomogeneousLocalizationValuation.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [hEvC, hEvC]; exact map_div₀ _ _ _⟩) (by simp only [hEvX]; exact thetaProducts.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [hEv]; exact v3⟩
  rw [hEv, ← hEvX, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => hXBound i (p0.mem_of_pow_mem k c)
end ProjectiveVarieties2.D
