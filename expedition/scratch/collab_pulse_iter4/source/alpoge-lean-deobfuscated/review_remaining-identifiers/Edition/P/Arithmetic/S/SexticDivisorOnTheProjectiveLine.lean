/- Reading edition
Constructs a level two sextic divisor over the rational function field and verifies the
adapted model conditions using squarefree equations on polynomial charts.
-/

import P.Arithmetic.W.WeightedSystemImportBridge
import P.Arithmetic.S.SexticParameterFiniteness

noncomputable section

open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.DiagonalCubicParameters.SexticParameterModel

namespace ArithmeticCore.PluriformRegularity.SexticExample

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ImportedModel L K} {b : Fin (X.M + 1)}

theorem mem_singleton_span_iff {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ spanOver R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem singleton_span_eq_local_maximal_ideal (q : PrimeSpectrum (X.chart2 b)) (g : X.chart2 b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : spanOver (X.localRing2 b q) ![(g : K)] = localMaximalIdeal X b q := by
  ext w
  rw [mem_singleton_span_iff]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := ne_zero_of_notMem hs
    have h2 := ne_zero_of_notMem ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (localRingSubalgebra q).mul_mem ((localRingSubalgebra q).mul_mem (mem_local_ring_of_mem_chart q c.2)
      (inv_mem_local_ring_of_not_mem_prime hs)) (inv_mem_local_ring_of_not_mem_prime ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem exists_adapted_of_squarefree_equation (Δ : WeightedEquationSystem X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.chart2 b)] (e : X.chart2 b) (he : Squarefree e) (hΔ : ∀ j l, chartEquation2 Δ b j l = e)
    (q : PrimeSpectrum (X.chart2 b)) : ∃ (z : Fin 1 → K) (ι : _), IsNormalCrossingsChart Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.chart2 b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have hhNotMem : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, singleton_span_eq_local_maximal_ideal q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, hhNotMem, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [mem_singleton_span_iff, hΔ]
  · refine ⟨![(P : K)], fun _ => none, singleton_span_eq_local_maximal_ideal q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [mem_singleton_span_iff, mem_singleton_span_iff, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (localRingSubalgebra q).mul_mem hc (mem_local_ring_of_mem_chart q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (localRingSubalgebra q).mul_mem hc (inv_mem_local_ring_of_not_mem_prime hq), by simp [ne_zero_of_notMem hq]⟩

theorem exists_differential_equiv_rat {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem adjoin_range_eq_adjoin_singleton (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def sexticBoundary : WeightedEquationSystem joinedRays :=
  ⟨1, 1, fun _ _ => homogeneousSextic, fun _ => 6, 2, fun _ => 1, two_pos, sexticDivisorData.homogeneous, sexticDivisorData.proper⟩

theorem exists_chart_generator_sextic_equation (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ joinedRays.chart2 b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, chartEquation2 sexticBoundary b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, chartEquation2 sexticBoundary b j l = sexticDenominator / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← aeval_homogeneous_sextic]; rfl
  have hc : joinedRays.chart2 b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, adjoin_range_eq_adjoin_singleton _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [sexticDenominator]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      adjoin_range_eq_adjoin_singleton _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [sexticDenominator]
      field_simp

theorem sextic_model_is_adapted : IsAdmissibleSystem sexticBoundary 1 := by
  refine ⟨⟨base_proof, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ base_proof :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range base_proof = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := exists_chart_generator_sextic_equation b
    obtain ⟨φ, -⟩ := exists_differential_equiv_rat hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := exists_chart_generator_sextic_equation b
    obtain ⟨φ, hφ⟩ := exists_differential_equiv_rat hs hA
    have : IsPrincipalIdealRing (joinedRays.chart2 b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin sexticBoundary.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin sexticBoundary.size) := inferInstanceAs (Unique (Fin 1))
    refine exists_adapted_of_squarefree_equation sexticBoundary (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end ArithmeticCore.PluriformRegularity.SexticExample

namespace ArithmeticCore.PluriformRegularity

theorem consequence_of_sextic_model : DenseExampleStep := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) joinedRays SexticExample.sexticBoundary 1 SexticExample.sextic_model_is_adapted
  refine ⟨RatFunc ℚ, inferInstance, ratFuncAlgebra, joinedRays, SexticExample.sexticBoundary, rfl, fun _ => rfl, SexticExample.sextic_model_is_adapted,
    fun hs => h₁.1 hs ⟨1, 2, base_proof, coeff, (h₂ _ _ _ _ 1 1 2 base_proof coeff SexticExample.sextic_model_is_adapted).2 sextic_quadratic_forms_regular⟩,
    fun G e _ hG => ?_⟩
  have h0 : restrict2 G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (is_point_of_one_parameter t)
    simpa using (aeval_one_eq_aeval_dehomogenize2 G t).symm.trans this
  exact (aeval_one_eq_aeval_dehomogenize2 G RatFunc.X).trans (by rw [h0, map_zero])

end ArithmeticCore.PluriformRegularity
