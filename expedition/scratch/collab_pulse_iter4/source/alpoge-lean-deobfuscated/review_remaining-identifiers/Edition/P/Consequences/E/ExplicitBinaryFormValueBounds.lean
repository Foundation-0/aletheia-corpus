/- Reading edition
Derives explicit lower bounds for nonzero separable binary form values at coprime integer
pairs and establishes computability and monotonicity of the exponent transformation.
-/

module
public import P.Consequences.U.UniformHomogenizedRadicalEstimate
public import P.Consequences.P.PowerfulTriplesAndBinaryFormBounds

@[expose] public section

namespace ArithmeticResults

open Real Polynomial StatementData NumberField

private lemma naturalRadical_le_self4 {m : ℕ} (hm : 0 < m) : abcRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma radical_nat_abs_mul_le {b F : ℤ} (h : b * F ≠ 0) :
    (abcRadical (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : abcRadical (b * F).natAbs ≤ (b * F).natAbs := naturalRadical_le_self4 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def ExplicitBinaryFormValueBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ base25 : ℕ, 2 ≤ base25 → (∀ i, |f.coeff i| ≤ (base25 : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      homogenizedEval2 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (base25 : ℝ) ^ A n j * |(homogenizedEval2 f a b : ℝ)|

def binaryFormExponent (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem binary_form_bound_of_radical_bound {M : ℕ → ℕ → ℕ} (h : UniformBinaryFormRadicalBound M) :
    ExplicitBinaryFormValueBound (binaryFormExponent M) := by
  intro n j f hsep hdeg base25 hTwoLe30 hCoeffBound a b hab hF
  subst hdeg
  have hTwoLe15 : (2 : ℝ) ≤ base25 := by exact_mod_cast hTwoLe30
  have hOneLePow : (1 : ℝ) ≤ (base25 : ℝ) ^ binaryFormExponent M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have hOneLeAbs : 1 ≤ |(homogenizedEval2 f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |homogenizedEval2 f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have hAbsOne : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [hAbsOne, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le hOneLePow hOneLeAbs
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * homogenizedEval2 f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep base25 j hTwoLe30 hCoeffBound a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have hbLeH : |(b : ℝ)| ≤ H := le_max_right _ _
    have hHPos : 0 < H := by linarith
    have hRadBound := radical_nat_abs_mul_le hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (base25 : ℝ) ^ binaryFormExponent M f.natDegree j * |(homogenizedEval2 f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (base25 : ℝ) ^ M f.natDegree j * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ) := h1
        _ ≤ (base25 : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(homogenizedEval2 f a b : ℝ)|) := by
          gcongr
        _ ≤ (base25 : ℝ) ^ M f.natDegree j * (H * |(homogenizedEval2 f a b : ℝ)|) := by
          gcongr
        _ = (base25 : ℝ) ^ binaryFormExponent M f.natDegree j * |(homogenizedEval2 f a b : ℝ)| * H := by
          rw [binaryFormExponent]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add hHPos, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 hHPos

theorem binary_form_exponent_computable {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (binaryFormExponent M) := by
  exact hM

theorem binary_form_exponent_mono {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    binaryFormExponent M n j ≤ binaryFormExponent M' n j := by
  exact hMM' n j

theorem binary_form_bound_of_explicit {A : ℕ → ℕ → ℕ} (h : ExplicitBinaryFormValueBound A) :
    BinaryFormValueLowerBound := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep hdeg base25 hTwoLe30 hIntegral99 a b hab hF
  set N : ℕ := ⌈base25⌉₊ with hN
  have hBaseLeCeil : base25 ≤ N := Nat.le_ceil base25
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans hTwoLe30 hBaseLeCeil
    exact_mod_cast this
  have hCoeffBound2 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (hIntegral99 i) hBaseLeCeil
    exact_mod_cast this
  have h1 := h n j f hsep hdeg N hN2 hCoeffBound2 a b hab hF
  have hMaxGeOne : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have hAbsOne : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [hAbsOne]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have hExpLe : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have hNLeSq : (N : ℝ) ≤ base25 ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < base25 + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have hNPowLe : (N : ℝ) ^ A n j ≤ base25 ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNLeSq _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hMaxGeOne hExpLe
    _ ≤ (N : ℝ) ^ A n j * |(homogenizedEval2 f a b : ℝ)| := h1
    _ ≤ base25 ^ (2 * (A n j : ℝ)) * |(homogenizedEval2 f a b : ℝ)| := by
      gcongr

end ArithmeticResults
