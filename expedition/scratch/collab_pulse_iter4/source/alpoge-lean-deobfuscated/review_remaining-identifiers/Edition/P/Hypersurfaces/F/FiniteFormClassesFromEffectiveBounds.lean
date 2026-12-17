/- Reading edition
Combines computability closure, substitution identities, valuation admissibility, a
Northcott count and an effective coefficient bound to show that S-integral homogeneous
forms of degree at least three fall into finitely many GL-classes.
-/

import P.Hypersurfaces.I.IntegralOrbitCompanionHypotheses
import P.Hypersurfaces.S.SIntegerReductionTools
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces2.Vojta

theorem finite_classes_of_effective_bound : ArithmeticComputability2 → SubstitutionLaws → GoodReductionChangeOfVariablesIntegral → BoundedHeightCounting → SIntegralFormHeightBound → CountIntegralOrbits := by
  classical
  rintro hReplaceComp hCompPair ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((hReplaceComp _ _).2 ((hReplaceComp _ _).2 cG ((hReplaceComp (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ logConductorSize S := SIntegerReduction.one_le_log_norm_discriminant_bound S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * logConductorSize S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, hTCardLe, hTSpec⟩ := SIntegerReduction.exists_finset_representatives_card_le (fun F => F.IsHomogeneous d ∧ IsSmoothForm2 F)
    (fun F => SIntegerReduction.coeffAtDigits d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (SIntegerReduction.pow_monomial_count_le_exp n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at hTCardLe
    exact Nat.cast_le.2 hTCardLe
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := hTSpec F ⟨h1, h2⟩
  have e1 := SIntegerReduction.eq_of_coeffFun_eq ((hCompPair n K _).2.2.1 _ d (h3.map _)) ((hCompPair n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (hCompPair n K _).2.1, e1, (hCompPair n K _).2.1, (g F).mul_inv, (hCompPair n K _).1]
  have hUnit : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), IsSmoothForm2 P →
        GoodReduction3 (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v hWitness P hP => by
    obtain ⟨f, hf⟩ := SIntegerReduction.exists_integer_map_to_valuation_subring _ v hWitness
    exact ⟨map f P, by rw [map_map, hf], ((hCompPair n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v hWitness => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (hUnit v hWitness F₀ h4) (by
    rw [e2]
    exact hUnit v hWitness F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := SIntegerReduction.exists_GL_lift_of_entries_in_range _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨SIntegerReduction.mem_range_of_integral_outside _ _ fun v hWitness => (en v hWitness i j).1, SIntegerReduction.mem_range_of_integral_outside _ _ fun v hWitness => (en v hWitness i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((hCompPair n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end SmoothHypersurfaces2.Vojta
