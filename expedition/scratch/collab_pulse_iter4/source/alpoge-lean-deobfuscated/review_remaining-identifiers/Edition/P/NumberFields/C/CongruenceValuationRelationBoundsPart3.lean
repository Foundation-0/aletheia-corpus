/- Reading edition
Shows ℓ-coprimality is preserved by powers, that differences of congruence shifts lie in a
span, and bounds valuation-weighted dimension sums by a relative index to prove a coprime
congruence bound.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

namespace CoprimeCongruenceBound

theorem ell_coprime_pow {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : IsCoprimeAt ℓ a b) (n : ℕ) :
    IsCoprimeAt ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem int_sub_mem_span_of_coprime {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem finite_bddAbove {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem lift_index_ne_top {A : LocalExpansionData} (hDegree16 : satisfiesDegreeBound A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.CoordPolynomial) (S : A.M.Sub ι) (hS : A.B.Generated S) (ℓ : Nat.Primes) : A.B.opDefect ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := finite_bddAbove fun p i => logHouse (t p i)
  exact (hDegree16 t S c ∅ hS hc hle).1 ℓ

theorem op_pow_le_tower (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.bracket2 ℓ).T.o ≤ weightedLiftSup A ℓ a Z r :=
  le_sup_right

theorem valuation_sum_le_rel (hWeightedLiftLower : WeightedLiftRelLowerBound) (hCoprimeRelSum : CoprimeRelSumBound) (hEvalLiftLe : EvalLiftLeWeightedSup) {A : LocalExpansionData} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (ℓ : Nat.Primes) (s : A.CoordPolynomial) (Q e : ℕ)
    (a : Fin k → A.CoordPolynomial) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ DividesAt ℓ (a v) (s - N v * Q))
    (hPairwise4 : Pairwise fun v w => IsCoprimeAt ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 U - FiniteRankModel.size2 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ U) (A.B.op ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e) (A.B.placeImage ℓ (C.E.sectionSubmodule e))) := by
  refine (Finset.sum_le_sum fun v _ => hWeightedLiftLower A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact hCoprimeRelSum A ℓ k (fun v => a v ^ (2 * R)) (fun v => weightedLiftSup A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => ell_coprime_pow ℓ.2 (hPairwise4 hvw) (2 * R))
    fun v => ⟨op_pow_le_tower _ _ _ _ _, hEvalLiftLe A C ℓ s (a v) Q e v (ha v).2⟩

end CoprimeCongruenceBound

open CoprimeCongruenceBound in
theorem coprime_congruence_bound : CoprimeCongruenceBound := by
  intro hWeightedLiftLower hCoprimeRelSum hEvalLiftLe hExistsCoprimeProduct hJetEstimate hCardinalityBounds A k R H N z C s Q hParameterBounds hPowNeZero hQ hAuxCondition
  obtain ⟨-, hDegree16⟩ := hParameterBounds
  set u : Fin k → A.CoordPolynomial := fun v => s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hPowNeZero v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.CoordPolynomial) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, int_sub_mem_span_of_coprime hAuxCondition _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hPrimeFamily, ha, hPairwise4, hx⟩ := hExistsCoprimeProduct A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hPrimeFamily, hx, ?_⟩
  obtain ⟨-, hint, -, hCardBound18, -⟩ := hCardinalityBounds A C s Q hPowNeZero hQ
  set y := vectorJet C s Q with hy
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.component2 v, C.range v] at this
  have hLogBound28 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, hCardBound18, -⟩ := hCardinalityBounds A C s Q hPowNeZero hQ
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.component2 v, C.range v] at this
  have hLogBound28 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.sectionSubmodule (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := lift_index_ne_top hDegree16 (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.sectionSubmodule (j + 1))
      (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := valuation_sum_le_rel hWeightedLiftLower hCoprimeRelSum hEvalLiftLe C ℓ s Q (j + 1) (a ℓ) ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hPairwise4 ℓ)
    rw [← (hCardBound18 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim2))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (hCardBound18 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (vectorJet C s Q).mean2) * (R - (z v).mean2) - norm2 (vectorJet C s Q).center2 * norm2 (z v).center2 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2 ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := hJetEstimate A (vectorJet C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (hLogBound28 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteRankModel.size2 ((vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteRankModel.size2 ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.sectionSubmodule (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (hLogBound28 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [LocalExpansionData.dim]
  ring

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
