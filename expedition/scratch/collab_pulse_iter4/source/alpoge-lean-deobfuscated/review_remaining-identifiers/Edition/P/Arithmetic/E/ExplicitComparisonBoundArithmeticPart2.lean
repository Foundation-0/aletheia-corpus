/- Reading edition
Proves explicit bounds for the error constant and tolerance, establishes monotonicity of
the natural comparison bound, and verifies computability of its diagonal specialization.
-/

import P.Arithmetic.U.UniformComparisonBoundCriteriaPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
namespace ExplicitBoundArithmetic

theorem one_le_pow_of_one_le2 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := one_le_pow_of_one_le2 a ha n
    nlinarith

theorem two_le_two_mul_self_pow (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := one_le_pow_of_one_le2 _ (by linarith) c
  nlinarith

theorem errorConstant_nonneg (b : ℕ) : 0 ≤ errorConstant b := by
  have h : 0 ≤ offsetError b (baseErrorConstant b) := by unfold offsetError growthBound5 hPairRel; positivity
  unfold errorConstant
  have := le_max_right (max (max (expandedGrowthError b (baseErrorConstant b)) (expandedOffsetError b (baseErrorConstant b))) (combinedError b (baseErrorConstant b))) (offsetError b (baseErrorConstant b))
  linarith

theorem errorConstant_le_explicit (b : ℕ) (hb : 1 ≤ b) : errorConstant b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := two_le_two_mul_self_pow b hb
  have hc0 : |baseErrorConstant b| = 65 * (b : ℝ) + 5 := by
    unfold baseErrorConstant
    rw [abs_of_nonneg (by positivity)]
    ring
  have hbLeSq : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hbLeSq (by linarith)
  have hTwoSqLe : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hTwoLe2 : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : offsetError b (baseErrorConstant b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [offsetError, growthBound5, hPairRel, hc0]; nlinarith
  have hDetBound : combinedError b (baseErrorConstant b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [combinedError, offsetError, growthError, growthBound5, growthTimesEightB, hPairRel, hc0]; nlinarith
  have hCoeffBound : expandedGrowthError b (baseErrorConstant b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [expandedGrowthError, combinedError, offsetError, growthError, weightedGrowthError, eightBTimesGrowth, growthBound5, growthTimesEightB, hPairRel, hc0]; nlinarith
  have hHeightBound2 : expandedOffsetError b (baseErrorConstant b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [expandedOffsetError, combinedError, offsetError, growthError, weightedGrowthError, eightBTimesGrowth, growthBound5, growthTimesEightB, hPairRel, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hCoeffBound hHeightBound2) hDetBound) hT
  unfold errorConstant
  nlinarith

theorem comparisonTolerance_bounds (b k : ℕ) (hk : 1 ≤ k) : 0 < comparisonTolerance b k ∧ comparisonTolerance b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * comparisonTolerance b k ≤ 1 ∧ errorConstant b * k * comparisonTolerance b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := errorConstant_nonneg b
  have hScaledNonneg : 0 ≤ errorConstant b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < errorConstant b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (errorConstant b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < comparisonTolerance b k := by unfold comparisonTolerance; exact lt_min one_pos (lt_min h1 h2)
  have e1 : comparisonTolerance b k ≤ 1 := by unfold comparisonTolerance; exact min_le_left _ _
  have e2 : comparisonTolerance b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold comparisonTolerance; exact (min_le_right _ _).trans (min_le_left _ _)
  have hRatioLe : comparisonTolerance b k ≤ (1 / (k : ℝ)) / (errorConstant b * k + 1) := by
    unfold comparisonTolerance; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left hRatioLe hScaledNonneg
    have h4 : errorConstant b * k * ((1 / (k : ℝ)) / (errorConstant b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def hCancel3 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def auxiliaryBound4 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * hCancel3 b k + 2 * b)
def quadraticExponentBound (b n k : ℕ) : ℕ := (3 ^ (25 + b) * hCancel3 b k ^ (b + 2)) ^ (8 * n ^ 2)
def radiusBound2 (b n k : ℕ) : ℕ := 7 * n * quadraticExponentBound b n k * b * hCancel3 b k ^ 3 * auxiliaryBound4 b n k ^ 2

theorem comparisonBound_eq (b n k : ℕ) :
    importedComparisonConstant b n k = 100 * b * n * hCancel3 b k ^ 3 * auxiliaryBound4 b n k * radiusBound2 b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hImageEq9 : b ≤ b') (hnn : n ≤ n') (hKLe : k ≤ k')
include hb hk in
theorem inverseToleranceBound_pos : 0 < hCancel3 b k := by
  unfold hCancel3
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hImageEq9 hKLe in
theorem inverseToleranceBound_mono : hCancel3 b k ≤ hCancel3 b' k' := by
  unfold hCancel3
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hImageEq9
  gcongr
include hb hk hImageEq9 hnn hKLe in
theorem heightThreshold_mono : auxiliaryBound4 b n k ≤ auxiliaryBound4 b' n' k' := by
  unfold auxiliaryBound4
  have := inverseToleranceBound_mono hb hImageEq9 hKLe
  gcongr
include hb hn hk in
theorem heightThreshold_pos : 0 < auxiliaryBound4 b n k := by
  unfold auxiliaryBound4
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem exponentialFactor_pos : 0 < quadraticExponentBound b n k := by
  unfold quadraticExponentBound
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (inverseToleranceBound_pos hb hk) _)) _
include hb hk hImageEq9 hnn hKLe in
theorem exponentialFactor_mono : quadraticExponentBound b n k ≤ quadraticExponentBound b' n' k' := by
  unfold quadraticExponentBound
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : hCancel3 b k ^ (b + 2) ≤ hCancel3 b' k' ^ (b' + 2) := pm (inverseToleranceBound_pos hb hk) (inverseToleranceBound_mono hb hImageEq9 hKLe) (by omega)
  have h3 : 3 ^ (25 + b) * hCancel3 b k ^ (b + 2) ≤ 3 ^ (25 + b') * hCancel3 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (inverseToleranceBound_pos hb hk) _)) h3 h4
include hb hn hk in
theorem radiusBound_pos : 0 < radiusBound2 b n k := by
  unfold radiusBound2
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (exponentialFactor_pos hb hk)) (by omega)) (pow_pos (inverseToleranceBound_pos hb hk) _)) (pow_pos (heightThreshold_pos hb hn hk) _)
include hb hn hk hImageEq9 hnn hKLe in
theorem radiusBound_mono : radiusBound2 b n k ≤ radiusBound2 b' n' k' := by
  unfold radiusBound2
  have h1 := exponentialFactor_mono (n := n) (n' := n') hb hk hImageEq9 hnn hKLe
  have h2 := inverseToleranceBound_mono hb hImageEq9 hKLe
  have h3 := heightThreshold_mono hb hk hImageEq9 hnn hKLe
  gcongr
include hb hn hk hImageEq9 hnn hKLe in
theorem comparisonBound_mono_of_pos : importedComparisonConstant b n k ≤ importedComparisonConstant b' n' k' := by
  rw [comparisonBound_eq, comparisonBound_eq]
  have h2 := inverseToleranceBound_mono hb hImageEq9 hKLe
  have h3 := heightThreshold_mono hb hk hImageEq9 hnn hKLe
  have h4 : radiusBound2 b n k ^ (2 * b) ≤ radiusBound2 b' n' k' ^ (2 * b') :=
    pm (radiusBound_pos hb hn hk) (radiusBound_mono hb hn hk hImageEq9 hnn hKLe) (by omega)
  gcongr
end mono

theorem comparisonBound_eq_of_mul_eq_zero (b n k : ℕ) (h : b * n * k = 0) : importedComparisonConstant b n k = 100 := by
  rw [comparisonBound_eq]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, hCancel3]

theorem computable_nat_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_nat_mul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_nat_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_nat_const (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end ExplicitBoundArithmetic

open ExplicitBoundArithmetic in
theorem error_constant_and_tolerance_bounds : errorConstantAndToleranceBounds :=
  ⟨fun b hb => ⟨errorConstant_nonneg b, errorConstant_le_explicit b hb⟩, fun b k hk => comparisonTolerance_bounds b k hk⟩

open ExplicitBoundArithmetic in
theorem comparisonBound_mono : comparisonBoundMonotone := by
  intro b b' n n' k k' hImageEq9 hnn hKLe
  by_cases h : b * n * k = 0
  · rw [comparisonBound_eq_of_mul_eq_zero b n k h, comparisonBound_eq]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonBound_mono_of_pos hb hn hk hImageEq9 hnn hKLe

open ExplicitBoundArithmetic in
theorem computable_of_id_and_square : diagonalComparisonBoundComputable := by
  have hIdComputable : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computable_nat_pow hIdComputable (computable_nat_const 2)
  have hE : Computable fun k : ℕ => hCancel3 (k ^ 2) k := by
    have h := computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 100) (computable_nat_add hb (computable_nat_const 1))) hIdComputable)
      (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const (10 ^ 4)) (computable_nat_pow hb (computable_nat_const 2))) (computable_nat_pow (computable_nat_mul (computable_nat_const 2) hb) hb)) hIdComputable) (computable_nat_const 1))
    exact h
  have hA : Computable fun k : ℕ => auxiliaryBound4 (k ^ 2) k k := by
    have h := computable_nat_mul (computable_nat_mul (computable_nat_const 4) hIdComputable) (computable_nat_add (computable_nat_add (computable_nat_const 5) (computable_nat_mul (computable_nat_add hb (computable_nat_const 2)) hE)) (computable_nat_mul (computable_nat_const 2) hb))
    exact h
  have hH : Computable fun k : ℕ => quadraticExponentBound (k ^ 2) k k := by
    have h := computable_nat_pow (computable_nat_mul (computable_nat_pow (computable_nat_const 3) (computable_nat_add (computable_nat_const 25) hb)) (computable_nat_pow hE (computable_nat_add hb (computable_nat_const 2))))
      (computable_nat_mul (computable_nat_const 8) (computable_nat_pow hIdComputable (computable_nat_const 2)))
    exact h
  have hY : Computable fun k : ℕ => radiusBound2 (k ^ 2) k k := by
    have h := computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 7) hIdComputable) hH) hb) (computable_nat_pow hE (computable_nat_const 3))) (computable_nat_pow hA (computable_nat_const 2))
    exact h
  have h := computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 100) hb) hIdComputable) (computable_nat_pow hE (computable_nat_const 3))) hA)
    (computable_nat_const 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * hCancel3 (k ^ 2) k ^ 3 * auxiliaryBound4 (k ^ 2) k k * radiusBound2 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 100) hb) hIdComputable) (computable_nat_pow hE (computable_nat_const 3))) hA)
      (computable_nat_pow hY (computable_nat_mul (computable_nat_const 2) hb))) (computable_nat_const 100)
    exact h2
  have heq : importedComparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * hCancel3 (k ^ 2) k ^ 3 * auxiliaryBound4 (k ^ 2) k k * radiusBound2 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonBound_eq (k ^ 2) k k
  unfold diagonalComparisonBoundComputable
  rw [heq]
  exact h'

end ArithmeticCore.E.UniformDimensionBounds
