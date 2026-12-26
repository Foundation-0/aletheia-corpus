/- Reading edition
Constructs integer coordinate polynomials by substituting power basis linear forms and
uses weighted homogeneity to bound their coefficient heights.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddingsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace IntegerCoordinatePolynomials
open AuxiliaryTheory MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le2 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem hTermNonneg3 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_sum_le2 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem hZeroTerm : house (0 : F) = 0 := by
  unfold house
  simp

theorem hBase4 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le2 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using hBase4
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le2 _ _).trans (mul_le_mul_of_nonneg_right ih (hTermNonneg3 _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem coe_eq_algebra_map (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def powerBasisLinearForm (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def coordinateWeight3 (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem linear_form_weighted_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (coordinateWeight3 ι d) (powerBasisLinearForm θ d l) (Finsupp.single l 1) := by
  unfold powerBasisLinearForm
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (coordinateWeight3 ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (coordinateWeight3 ι d) (l, a))
  simpa [coordinateWeight3] using this

theorem linear_form_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (powerBasisLinearForm θ d l) 1 := by
  unfold powerBasisLinearForm
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem house_coeff_mul_linear_form_le (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * powerBasisLinearForm θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (hTermNonneg3 _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [coe_eq_algebra_map, map_mul, map_pow, ← coe_eq_algebra_map, ← coe_eq_algebra_map]
      refine (house_mul_le2 _ _).trans (mul_le_mul ?_ (hP _) (hTermNonneg3 _) (by positivity))
      refine (house_pow_le2 _ _).trans ((pow_le_pow_left₀ (hTermNonneg3 _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, coe_eq_algebra_map, map_zero, hZeroTerm]
      positivity
  unfold powerBasisLinearForm
  rw [Finset.mul_sum, coeff_sum, coe_eq_algebra_map, map_sum]
  refine (house_sum_le2 _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def substitutedMonomial (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => powerBasisLinearForm θ d l) (monomial m 1)

theorem substituted_monomial_zero (θ : 𝓞 F) (d : ℕ) {ι : Type} : substitutedMonomial θ d (0 : ι →₀ ℕ) = 1 := by
  unfold substitutedMonomial
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem substituted_monomial_single_add (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    substitutedMonomial θ d (Finsupp.single a b + f) = powerBasisLinearForm θ d a ^ b * substitutedMonomial θ d f := by
  unfold substitutedMonomial
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def Good (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (coordinateWeight3 ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem growth_mul_linear_form_pow (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : Good θ d P v e H) (a : ι) (b : ℕ) :
    Good θ d (powerBasisLinearForm θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : powerBasisLinearForm θ d a ^ (b + 1) * P = (powerBasisLinearForm θ d a ^ b * P) * powerBasisLinearForm θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (linear_form_weighted_homogeneous θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (linear_form_homogeneous θ d a)
      convert this using 1
      omega
    · intro n
      have := house_coeff_mul_linear_form_le θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem substituted_monomial_growth (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    Good θ d (substitutedMonomial θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [substituted_monomial_zero]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using hBase4
      · rw [coe_eq_algebra_map, map_zero, hZeroTerm]
        simp
  | single_add a b f ha hb ih =>
    rw [substituted_monomial_single_add]
    have := growth_mul_linear_form_pow θ d M hM hM1 _ _ _ _ ih a b
    have hSumSingleAdd : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hSumSingleAdd]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def scaledCoordinatePolynomial (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => powerBasisLinearForm θ d l) (scaleByComplementaryDegree (Δ : 𝓞 F) k P)

theorem scale_degree_succ2 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    scaleByComplementaryDegree Δ (k + 1) P = C Δ * scaleByComplementaryDegree Δ k P := by
  unfold scaleByComplementaryDegree
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem substituted_monomial_weighted_homog (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (coordinateWeight3 ι d) (substitutedMonomial θ d m) m :=
  (substituted_monomial_growth θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem scaled_coordinate_polynomial_coeff (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (scaledCoordinatePolynomial θ d Δ k P).coeff n = P.coeff (Finsupp.weight (coordinateWeight3 ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (coordinateWeight3 ι d) n).sum fun _ t => t) *
      (substitutedMonomial θ d (Finsupp.weight (coordinateWeight3 ι d) n)).coeff n := by
  classical
  have hEvalMonomial : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => powerBasisLinearForm θ d l) (monomial m c) = C c * substitutedMonomial θ d m := by
    intro m c
    unfold substitutedMonomial
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold scaledCoordinatePolynomial scaleByComplementaryDegree
  rw [map_sum, coeff_sum]
  simp_rw [hEvalMonomial, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (coordinateWeight3 ι d) n → (substitutedMonomial θ d m).coeff n = 0 := by
    intro m hNonzero
    by_contra hc
    exact hNonzero (substituted_monomial_weighted_homog θ d m hc).symm
  by_cases h0 : Finsupp.weight (coordinateWeight3 ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (coordinateWeight3 ι d) n)]
    · intro m _ hNonzero
      rw [hz m hNonzero, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hNonzero : m ≠ Finsupp.weight (coordinateWeight3 ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hNonzero, mul_zero]

theorem coeff_coordinate_sum {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem coordinate_cost_le_bound (d k : ℕ) : k * importedPrimitiveElementConstant d + k * d + k * d * importedPrimitiveElementConstant d + importedPrimitiveElementConstant d ≤ importedCRel d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hOneLeKSq : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hDCubeLeFifth : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hDLeFifth : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hDMulCubeLeFifth : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * importedPrimitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold importedPrimitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hDCubeLeFifth)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk hDLeFifth).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hKDConstantBound : k * d * importedPrimitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold importedPrimitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hDMulCubeLeFifth)
  have hConstantBound : importedPrimitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold importedPrimitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hOneLeKSq hDCubeLeFifth))
  have E : importedCRel d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold importedCRel
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 hKDConstantBound hConstantBound
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem log_house_scaled_coeff_le (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hIndexWeightEq : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((scaledCoordinatePolynomial θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * integerLogHeight Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMDef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hDeltaHeightNonneg : 0 ≤ integerLogHeight Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (scaledCoordinatePolynomial θ d Δ k P).coeff n = 0
  · rw [hz, coe_eq_algebra_map, map_zero, hZeroTerm, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * integerLogHeight Δ := mul_nonneg (Nat.cast_nonneg _) hDeltaHeightNonneg
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hLogMNonneg))
    linarith
  set m := Finsupp.weight (coordinateWeight3 ι d) n with hm
  have hc := scaled_coordinate_polynomial_coeff θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hDegreeLeK : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hIndexWeightEq
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hCoeffHouseBound : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [coe_eq_algebra_map, map_pow, map_intCast]
    refine (house_pow_le2 _ _).trans ((pow_le_pow_left₀ (hTermNonneg3 _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((substitutedMonomial θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((substituted_monomial_growth θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hCoeffHouseBound hDegreeLeK)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hCoeffHouseLe : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (substitutedMonomial θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [coe_eq_algebra_map, map_mul, map_mul, ← coe_eq_algebra_map, ← coe_eq_algebra_map, ← coe_eq_algebra_map]
    refine (house_mul_le2 _ _).trans ?_
    refine mul_le_mul ?_ h3 (hTermNonneg3 _) (by positivity)
    refine (house_mul_le2 _ _).trans ?_
    exact mul_le_mul h1 h2 (hTermNonneg3 _) (by positivity)
  have hLogCoeffHouseLe : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (substitutedMonomial θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hCoeffHouseBound, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hCoeffHouseLe)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hLogALeB : Real.log A ≤ B := hB m
  have hLogELe : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hLogDEq : Real.log D = integerLogHeight Δ := rfl
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hLogELe hkReal
  rw [hLogDEq] at hLogCoeffHouseLe
  linarith

end Final

theorem reduction_main : RestrictScalarsHeightBound := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hIndexWeightEq hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => scaledCoordinatePolynomial θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, coeff_coordinate_sum] at hn
    have hCoeffNeZero : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := scaled_coordinate_polynomial_coeff θ d Δ k (ρ q.1) n
    change (scaledCoordinatePolynomial θ d Δ k (ρ q.1)).coeff n ≠ 0 at hCoeffNeZero
    rw [hc] at hCoeffNeZero
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hCoeffNeZero)
    have hS := right_ne_zero_of_mul hCoeffNeZero
    have hh := (substituted_monomial_growth θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (coordinateWeight3 ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hIndexWeightEq q.1)
  · intro q n
    rw [coeff_coordinate_sum]
    refine (hT.heightBound3 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := log_house_scaled_coeff_le d k θ Δ (ρ q.1) B hB0 (hIndexWeightEq q.1) (hB q.1) n
    have hX := one_le_log_discriminant_scale F
    have hc0 : (0 : ℝ) ≤ importedPrimitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.discHeight3
    have hθ := hT.hθ
    have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hDRealNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * importedPrimitiveElementConstant d + k * d + k * d * importedPrimitiveElementConstant d + importedPrimitiveElementConstant d : ℕ) : ℝ) ≤ (importedCRel d k : ℝ) := by
      exact_mod_cast coordinate_cost_le_bound d k
    push_cast at hN
    have hKDeltaHeightLe : (k : ℝ) * integerLogHeight Δ ≤ k * (importedPrimitiveElementConstant d * logDiscriminantScale F) := mul_le_mul_of_nonneg_left hΔ hkReal
    have hKDLogHouseLe : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (importedPrimitiveElementConstant d * logDiscriminantScale F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hDRealNonneg) hkReal
    have hKDLeScaled : (k : ℝ) * d ≤ k * d * logDiscriminantScale F := by nlinarith [mul_nonneg hkReal hDRealNonneg]
    have hScaledNBound := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ logDiscriminantScale F by linarith)
    change Real.log (max 1 (house (((scaledCoordinatePolynomial θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + importedPrimitiveElementConstant d * logDiscriminantScale F ≤ B + importedCRel d k * logDiscriminantScale F
    nlinarith
  · intro i
    rw [scale_degree_succ2 _ _ _ (hIndexWeightEq i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * scaledCoordinatePolynomial θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (scaledCoordinatePolynomial θ d Δ k (ρ i)).support, monomial n' (co ((scaledCoordinatePolynomial θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, coeff_coordinate_sum, eq_intCast, zsmul_eq_mul]
    ring

end IntegerCoordinatePolynomials

theorem arithmetic_reduction2 : RestrictScalarsHeightBound := IntegerCoordinatePolynomials.reduction_main

end ArithmeticCore
