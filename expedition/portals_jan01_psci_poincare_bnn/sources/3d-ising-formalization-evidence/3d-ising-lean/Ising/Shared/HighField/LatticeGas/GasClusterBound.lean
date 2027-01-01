import Ising.Shared.HighField.LatticeGas.GasClusterDegree

/-!
# A uniform bound on the coefficients of lattice-gas cluster weights
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- A bond cut by `S` is determined by its end in `S`, its direction and whether that end is the
base of the bond, so at most `6 |S|` bonds of `Λ` are cut by `S`. -/
theorem cutCount_le_six_mul_card (Λ S : Finset Site) : cutCount Λ S ≤ 6 * S.card := by
  have hsub : (bonds Λ).filter (fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)) ⊆
      S ×ˢ Finset.univ ∪ (S ×ˢ Finset.univ).image fun p ↦ (p.1 - unitVec p.2, p.2) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_image]
    by_cases h : b.1 ∈ S
    · exact Or.inl ⟨h, Finset.mem_univ _⟩
    · exact Or.inr ⟨(b.1 + unitVec b.2, b.2),
        Finset.mem_product.2 ⟨by tauto, Finset.mem_univ _⟩, by simp⟩
  calc cutCount Λ S ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (S ×ˢ (Finset.univ : Finset (Fin 3))).card +
        (S ×ˢ (Finset.univ : Finset (Fin 3))).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 6 * S.card := by
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring

/-- The weight `e^{-2K |∂S|}` of `S` is at most `e^{12 |K| |S|}`. -/
theorem exp_cutCount_le (Λ S : Finset Site) (K : ℝ) :
    Real.exp (-2 * K * (cutCount Λ S : ℝ)) ≤ Real.exp (12 * |K| * S.card) := by
  rw [Real.exp_le_exp]
  have h1 : (cutCount Λ S : ℝ) ≤ 6 * S.card := by exact_mod_cast cutCount_le_six_mul_card Λ S
  have h2 : 0 ≤ |K| + K := by linarith [neg_le_abs K]
  nlinarith [mul_nonneg h2 (Nat.cast_nonneg (cutCount Λ S) : (0 : ℝ) ≤ cutCount Λ S),
    mul_nonneg (abs_nonneg K) (sub_nonneg.2 h1)]

/-- For `|T| ≤ n`, every coefficient of `subGasPoly Λ K T - 1` is at most
`2ⁿ e^{12 |K| n} + 1` in absolute value. -/
theorem abs_coeff_subGasPoly_sub_one_le (Λ : Finset Site) (K : ℝ) (T : Finset Site) (n : ℕ)
    (hT : T.card ≤ n) (j : ℕ) :
    |PowerSeries.coeff j ((subGasPoly Λ K T : ℝ⟦X⟧) - 1)| ≤
      2 ^ n * Real.exp (12 * |K| * n) + 1 := by
  have hS : ∀ S ∈ T.powerset,
      |if S.card = j then Real.exp (-2 * K * (cutCount Λ S : ℝ)) else 0| ≤
        Real.exp (12 * |K| * n) := by
    intro S hS
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      refine (exp_cutCount_le Λ S K).trans (Real.exp_le_exp.2 ?_)
      have h : (S.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans hT
      nlinarith [abs_nonneg K]
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  rw [map_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [coeff_subGasPoly]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hS)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hT) (Real.exp_pos _).le
  · rw [PowerSeries.coeff_one]
    split_ifs <;> simp

/-- If every coefficient of `f` is at most `M` in absolute value, then the coefficient of `zʲ`
in `fᵏ` is at most `((j + 1) M)ᵏ` in absolute value. -/
theorem abs_coeff_pow_le (f : ℝ⟦X⟧) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ j : ℕ, |PowerSeries.coeff j f| ≤ M) (k : ℕ) :
    ∀ j : ℕ, |PowerSeries.coeff j (f ^ k)| ≤ ((j + 1) * M) ^ k := by
  induction k with
  | zero =>
    intro j
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro j
    rw [pow_succ, PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          |PowerSeries.coeff p.1 (f ^ k) * PowerSeries.coeff p.2 f|
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, ((j + 1) * M) ^ k * M := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul]
          have hp1 : (p.1 : ℝ) ≤ j := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            exact_mod_cast (by omega : p.1 ≤ j)
          refine mul_le_mul ((ih p.1).trans (pow_le_pow_left₀ (by positivity) ?_ k)) (hf p.2)
            (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hM
      _ = ((j + 1) * M) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring

/-- A bound on the coefficients of `log (1 + f)` depending only on a bound `M` for the
coefficients of `f`. -/
theorem abs_coeff_log_subst_le (f : ℝ⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ j : ℕ, |PowerSeries.coeff j f| ≤ M) (m : ℕ) :
    |PowerSeries.coeff m ((PowerSeries.log ℝ).subst f)| ≤
      ∑ k ∈ Finset.range (m + 1),
        |PowerSeries.coeff k (PowerSeries.log ℝ)| * ((m + 1) * M) ^ k := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf0)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) fun k hk ↦ ?_]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coeff_pow_le f M hM hf k m) (abs_nonneg _)
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    rw [PowerSeries.coeff_of_lt_order (φ := f ^ k) m, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : m < k))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf0)

/-- For fixed `K` and `n`, the coefficient of `zⁿ` in the cluster weight of `T` in `Λ` is
bounded uniformly in `Λ` and `T`. -/
theorem exists_abs_coeff_gasClusterWeight_le (K : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ Λ T : Finset Site, |PowerSeries.coeff n (gasClusterWeight Λ K T)| ≤ C := by
  set M : ℝ := 2 ^ n * Real.exp (12 * |K| * n) + 1 with hM
  set D : ℝ := ∑ k ∈ Finset.range (n + 1),
    |PowerSeries.coeff k (PowerSeries.log ℝ)| * ((n + 1) * M) ^ k with hD
  have hM0 : 0 ≤ M := by positivity
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨2 ^ n * D, fun Λ T ↦ ?_⟩
  by_cases h : n < T.card
  · rw [coeff_gasClusterWeight_eq_zero_of_card Λ K T n h, abs_zero]
    positivity
  rw [not_lt] at h
  have hterm : ∀ T' ∈ T.powerset,
      |PowerSeries.coeff n ((-1 : ℚ) ^ (T \ T').card • subGasLog Λ K T')| ≤ D := by
    intro T' hT'
    have hcard : T'.card ≤ n := (Finset.card_le_card (Finset.mem_powerset.1 hT')).trans h
    have hY : PowerSeries.constantCoeff ((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_subGasPoly, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T')
          fun S _ hS ↦ by simp [Finset.card_eq_zero, hS]]
      simp [cutCount]
    rw [map_rat_smul, Rat.smul_def, abs_mul]
    push_cast
    rw [abs_neg_one_pow, one_mul, subGasLog]
    exact abs_coeff_log_subst_le _ hY M hM0
      (abs_coeff_subGasPoly_sub_one_le Λ K T' n hcard) n
  rw [gasClusterWeight, map_sum]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hD0

end Ising3D
