import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open MvPolynomial

theorem slow_lp_nonneg (c : ℤ) : 0 ≤ lp c := Real.log_nonneg (le_max_left _ _)

theorem slow_abs_le_exp {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q) (h : (Q : ℝ) * lp c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : lp c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (lp c)]
  have h2 : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (lp c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem slow_card {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ k)
    (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) : F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

theorem c8s : C8s := by
  intro ι _ k Q B J F x hι hQ hx hS
  obtain ⟨hdeg, hc⟩ := hS
  have hJ : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (slow_lp_nonneg _)) (hc 0)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ F.support, ∏ i, ((x i : ℝ)) ^ (d i) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h := hx i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := slow_card F hι hsum
  have hv : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, ((x i : ℝ)) ^ d i)]
          exact mul_le_mul (slow_abs_le_exp hQ (hc d)) (hmono d hd) (by positivity) (Real.exp_pos _).le
      _ = (F.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJ (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hlog : lp (eval (fun m => (x m : ℤ)) F) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold lp
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hv)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2 : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n12 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2
  have n3 : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul n12 n3, Real.log_mul n1 n2, Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have n4 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have n5 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul n4 n5]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0 (sub_nonneg.2 lc), la, lb, lc]

end AbcNumberFields.BlockC
