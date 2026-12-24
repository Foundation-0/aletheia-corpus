/- Reading edition
Derives a structural alternative or the existence of an affine shift satisfying the
specified condition when a quadratic algebraic root has half the maximal weight as
multiplicity.
-/

module
public import P.Arithmetic.C.ConjugateFactorNormalForm
public import P.Arithmetic.Q.QuadraticLeadingFormFactorization
public import P.Arithmetic.C.ConjugationOnQuadraticIrrationals

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial ConjugateFactorReduction

theorem quadratic_edge_root_dichotomy : EvenCaseReduction := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := exists_quadratic_power_remainder f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', hTauAlpha, hTauAux, hfix, hsum, hRootProductEq⟩ := exists_quadratic_conjugation a ha
  have hq : map (algebraMap ℚ K) (homogenizedQuadraticMinpoly a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [homogenizedQuadraticMinpoly, map_add, map_mul, map_pow, map_X, map_C, h1, ← hRootProductEq]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases exists_asymmetric_conjugate_normal_form τ α α' hαα' hTauAlpha hTauAux hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, hSuppMap, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with hjInvDef
    have hj : Function.Injective j := j.injective
    have hjAlpha : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans hjAlpha.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, map_factor_substitution, hjAlpha]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact hSuppMap
    · rw [support_map_of_injective _ hj]; exact hlt

end ArithmeticCore.Deduction2.BinaryValues2
