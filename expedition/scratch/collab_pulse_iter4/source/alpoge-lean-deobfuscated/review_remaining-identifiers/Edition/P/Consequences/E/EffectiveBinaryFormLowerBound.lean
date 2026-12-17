/- Reading edition
Defines an explicit exponent bound for separable integral binary forms, derives it with
computability and monotonicity from a radical-type hypothesis, and converts the discrete
accuracy parameter into an arbitrary positive ε bound.
-/

module
public import P.Consequences.E.ExplicitBinaryFormValueBounds
public import P.Consequences.H.HomogeneousValueLowerBoundWithDegreeGap

@[expose] public section

namespace ArithmeticResults

open Real Polynomial StatementData NumberField

def EffectiveBinaryFormBound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ base25 : ℕ, 2 ≤ base25 → (∀ i, |f.coeff i| ≤ (base25 : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → homogeneousEval2 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (base25 : ℝ) ^ A n j * |((homogeneousEval2 n f a b : ℤ) : ℝ)|

def binaryFormExponent2 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  binaryFormExponent M n j + M (n - 1) j

private lemma naturalRadical_le_abs {F : ℤ} (h : F ≠ 0) : (abcRadical F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : abcRadical F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma homogeneousEval_natDegree (f : ℤ[X]) (a b : ℤ) :
    homogeneousEval2 f.natDegree f a b = homogenizedEval2 f a b := rfl

private lemma homogeneousEval_natDegree_succ (f : ℤ[X]) (a b : ℤ) :
    homogeneousEval2 (f.natDegree + 1) f a b = b * homogenizedEval2 f a b := by
  rw [homogeneousEval2, homogenizedEval2, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem effective_binary_form_bound {M : ℕ → ℕ → ℕ} (h : UniformBinaryFormRadicalBound M) :
    EffectiveBinaryFormBound (binaryFormExponent2 M) := by
  intro n j f hsep h1 h2 base25 hTwoLe30 hCoeffBound a b hab hF
  have hOneLeBase : (1 : ℝ) ≤ base25 := by exact_mod_cast (by omega : 1 ≤ base25)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [homogeneousEval_natDegree] at hF ⊢
    have hT := binary_form_bound_of_radical_bound h f.natDegree j f hsep rfl base25 hTwoLe30 hCoeffBound
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ hOneLeBase (Nat.le_add_right _ _)
  · subst hn
    rw [homogeneousEval_natDegree_succ] at hF ⊢
    have hR := h f hsep base25 j hTwoLe30 hCoeffBound a b hab hF
    have hExponentEq : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [hExponentEq] at hR
    refine hR.trans (mul_le_mul ?_ (naturalRadical_le_abs hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ hOneLeBase ?_
    simp only [binaryFormExponent2, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem computable_binaryFormExponent {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (binaryFormExponent2 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem binaryFormExponent_mono {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : binaryFormExponent2 M n j ≤ binaryFormExponent2 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem effective_binary_form_bound_eps {A : ℕ → ℕ → ℕ}
    (h : EffectiveBinaryFormBound A) : HomogeneousValueBoundWithDegreeGap := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 base25 hTwoLe30 hIntegral99 a b hab hF
  set H := ⌈base25⌉₊ with hH
  have hBaseLeCeil : base25 ≤ H := Nat.le_ceil base25
  have hTwoLeH : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have hCoeffLeH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (hIntegral99 i).trans hBaseLeCeil
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H hTwoLeH hCoeffLeH a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have hInvLeEps : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ base25 ^ (2 * (A n j : ℝ)) := by
    have hHLeSq : (H : ℝ) ≤ base25 ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ base25)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hHLeSq _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((homogeneousEval2 n f a b : ℤ) : ℝ)| := hW
    _ ≤ base25 ^ (2 * (A n j : ℝ)) * |((homogeneousEval2 n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end ArithmeticResults
