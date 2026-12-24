/- Reading edition
Clears denominators away from each irreducible polynomial to characterize regularity on
the finite chart by polynomial traces against integral elements.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Arithmetic.P.PlaneModelReductionChain
public import P.Arithmetic.F.FiniteChartIntegralCharacterization
public import P.Arithmetic.U.UniformizerDerivativeAtPolynomialPrime
public import P.Arithmetic.T.TraceCriterionAssembly
public import P.Arithmetic.U.UniformizerExistenceProof
public import P.Arithmetic.U.UniformizerDifferentialSpan
public import P.Arithmetic.R.RegularDifferentialViaUniformizer
public import P.Arithmetic.D.DifferentIdealRamificationBound
public import P.Arithmetic.L.LocalTraceDualAtPolynomialPrime

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace TraceDualCriterion

open Polynomial IntermediateField ArithmeticCore.HankelDeterminantsAndCurves

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

theorem eq_zero_of_aeval_eq_zero2 (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩

theorem aeval_injective_of_transcendental (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_aeval_eq_zero2 ht (by rw [map_sub, h, sub_self]))

theorem mem_adjoin_by_denominator_degree (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hbNeZero12 hn hq
  have hAevalNe : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (eq_zero_of_aeval_eq_zero2 ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hbNeZero12
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have hbNe : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul hbNeZero12
    have hbOneNe : b₁ ≠ 0 := right_ne_zero_of_mul hbNeZero12
    have heq : a * b' = a' * (P * b₁) := by
      apply aeval_injective_of_transcendental ht
      rw [hq, div_eq_div_iff (hAevalNe hbNeZero12) (hAevalNe hbNe)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ hbOneNe rfl ?_
    · rw [← hn, natDegree_mul hP0 hbOneNe]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (hAevalNe hP0)]

theorem mem_adjoin_of_local_denominators (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact mem_adjoin_by_denominator_degree ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq

theorem exists_polynomial_mul_isIntegral (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint

theorem valuation_aeval_eq_one_of_no_prime {O : ValuationSubring K} (hk : ContainsConstants k K O) (htMem21 : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine UniformizerDerivativeBound.valuation_eq_one_of_unit ((_root_.map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (UniformizerDerivativeBound.aeval_mem hk htMem21 p))
      (not_lt.mp (hP p hp))

theorem mem_valuation_ring_of_no_prime (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : ContainsConstants k K O)
    (htMem21 : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := exists_polynomial_mul_isIntegral hfin x
  have h1 : aeval t g * x ∈ O := (finite_chart_integral_char k K t _).mpr hint O hk htMem21
  have hSpecial := valuation_aeval_eq_one_of_no_prime hk htMem21 hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hSpecial
    exact zero_ne_one hSpecial
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hSpecial, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm

theorem exists_prime_avoiding_denominator (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ zeroLocusIntegralRing k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := exists_polynomial_mul_isIntegral hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (finite_chart_integral_char k K t _).mp fun O hk htMem21 => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (finite_chart_integral_char k K t _).mpr hint O hk htMem21
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (UniformizerDerivativeBound.aeval_mem hk htMem21 b) (hx O ⟨hk, htMem21, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (UniformizerDerivativeBound.aeval_mem hk htMem21 P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx

theorem trace_pull_out_aeval (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl

theorem trace_duality_of_local_criterion : TraceDualBoundsReduction := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine mem_adjoin_of_local_denominators ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (finite_chart_integral_char k K t f).mpr hf O hO.1 hO.2.1
  · intro hSetup O hk htMem21
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, htMem21, hlt⟩
      obtain ⟨b, hb, hint⟩ := exists_prime_avoiding_denominator hfin hP hx
      have hmem := hSetup _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have hbNeZero12 : aeval t b ≠ 0 := fun h0 => hb (eq_zero_of_aeval_eq_zero2 ht h0 ▸ dvd_zero P)
      rw [trace_pull_out_aeval] at ha
      rw [eq_div_iff hbNeZero12, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := mem_valuation_ring_of_no_prime hfin hk htMem21 (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, htMem21, rfl⟩

end TraceDualCriterion

open ArithmeticCore.HankelDeterminantsAndCurves in
theorem trace_dual_denominator_bounds : TraceDualCriterion :=
  TraceDualCriterion.trace_duality_of_local_criterion (trace_criterion_assembly uniformizer_exists d_mem_uniformizer_span regular_differential_criterion establish_uniformizer_derivative_bound
    ramification_power_not_dvd_different establish_local_trace_dual_criterion)

end ArithmeticResults.Curves2
