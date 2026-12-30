import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_zero : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def houseSum (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem houseSum_nonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ houseSum P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem houseSum_eq_of_subset (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : houseSum P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact house_coe_zero

private theorem house_coeff_le_houseSum (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ houseSum P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, house_coe_zero]
    exact houseSum_nonneg P

private theorem houseSum_add_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    houseSum (P + Q) ≤ houseSum P + houseSum Q := by
  classical
  rw [houseSum_eq_of_subset (P + Q) (support_add (p := P) (q := Q)),
    houseSum_eq_of_subset P Finset.subset_union_left, houseSum_eq_of_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem houseSum_sum_le {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    houseSum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, houseSum (P i) :=
  Finset.le_sum_of_subadditive houseSum (by simp [houseSum]) houseSum_add_le s P

private theorem houseSum_monomial_le (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    houseSum (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [houseSum_eq_of_subset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem houseSum_mul_le (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    houseSum (P * Q) ≤ houseSum P * houseSum Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : houseSum P * houseSum Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold houseSum
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (houseSum_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (houseSum_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (houseSum_monomial_le _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem houseSum_one_le : houseSum (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (houseSum_monomial_le 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem houseSum_pow_le (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    houseSum (P ^ n) ≤ houseSum P ^ n := by
  induction n with
  | zero => simpa using houseSum_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (houseSum_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (houseSum_nonneg P))

private theorem house_coe_intCast (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem houseSum_X_one_le : houseSum (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (houseSum_monomial_le _ 1).trans ?_
  have := house_coe_intCast (F := F) 1
  push_cast at this
  simp [this]

private theorem houseSum_linear_le (j : ℕ) :
    houseSum (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1) ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (houseSum_add_le _ _).trans ?_
  refine (add_le_add (houseSum_monomial_le _ _) (houseSum_monomial_le _ _)).trans ?_
  rw [house_coe_intCast, house_coe_intCast]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem shear_eq_sum (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    shear j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [shear, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem add_eq_of_mem_support {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem card_support_le {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_) (fun d hd e he hde => ?_)
        · have := add_eq_of_mem_support hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := add_eq_of_mem_support hG hd
          have h2 := add_eq_of_mem_support hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem house_le_exp (c : 𝓞 F) {B : ℝ} (h : lh c ≤ B) : house ((c : 𝓞 F) : F) ≤ Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (lh c) := by
    unfold lh
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (lh c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem houseSum_shear_le {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, lh (G.coeff i) ≤ B) :
    houseSum (shear (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [shear_eq_sum]
  refine (houseSum_sum_le _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hterm : ∀ d ∈ G.support, houseSum (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := add_eq_of_mem_support hG hd; omega
    calc _ ≤ houseSum (C (G.coeff d)) * houseSum ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          houseSum_mul_le _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (houseSum_nonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (houseSum_monomial_le 0 _).trans (house_le_exp _ (hc d))
          · refine (houseSum_mul_le _ _).trans (mul_le_mul ?_ ?_ (houseSum_nonneg _) (by positivity))
            · exact (houseSum_pow_le _ _).trans (pow_le_pow_left₀ (houseSum_nonneg _) (houseSum_linear_le j) _)
            · exact (houseSum_pow_le _ _).trans (pow_le_one₀ (houseSum_nonneg _) houseSum_X_one_le)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, houseSum (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum hterm
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le hG) (by positivity)

theorem shearCoeff : ShearCoeff := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hT1 : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) (one_le_pow₀ hj))
  have hhouse : house ((((shear (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (house_coeff_le_houseSum _ _).trans (houseSum_shear_le j hG hc)
  have hlog : lh ((shear (j : 𝓞 F) G).coeff i) ≤ Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold lh
    exact Real.log_le_log (by positivity) (max_le hT1 hhouse)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end AbcNumberFields.BinaryForm
