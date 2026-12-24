/- Reading edition
Shows tower functions dominate their argument and that, outside an exceptional set, points
have height controlled by norms of supporting places, yielding the unit equation height
bound.
-/

import P.Arithmetic.T.TowerLogBoundForGenusPolynomialsPart2
import P.Arithmetic.P.PrimitiveSumRadicalMinorsPart2
import P.Arithmetic.L.LinearFormCoefficientBoundednessPart2

noncomputable section
namespace ArithmeticCore.PointBounds2
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Vojta (Exceptional2)
open StatementData (expTower)

private theorem le_tower2 (h x : ℕ) : x ≤ expTower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem exceptional_or_sum_height_bound (E : ℕ → ℕ) (hQ : QuotientMinorHeightBound E) {g n B : ℕ} (hn : n ≤ g) (hgLe : g + 2 ≤ B)
    (hELeB : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ parameterBound4 (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * parameterBound4 (E ((g + 2) ^ 2)) F ≤ parameterBound4 B F) (x : Fin n → F) :
    Exceptional2 B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logNorm2 w) +
      finrank ℚ F * parameterBound4 B F := by
  by_cases hz : ∃ k, TowerAndLinearFormBounds.pairing_radical_bound x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, TowerAndLinearFormBounds.one_add_sum_X_ne_zero id, TowerAndLinearFormBounds.bounded_one_add_sum_X (by omega) id, ?_⟩
      simpa [TowerAndLinearFormBounds.pairing_radical_bound] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, TowerAndLinearFormBounds.bounded_X (by omega) i, by simpa [TowerAndLinearFormBounds.pairing_radical_bound] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨TowerAndLinearFormBounds.bounded_one_add_sum_X (by nlinarith) _, TowerAndLinearFormBounds.bounded_one _⟩
      | some i => exact ⟨TowerAndLinearFormBounds.bounded_X (by nlinarith) _, TowerAndLinearFormBounds.bounded_one _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (TowerAndLinearFormBounds.pairing_radical_bound x) TowerAndLinearFormBounds.sumCoordDerivative
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [TowerAndLinearFormBounds.pairing_radical_bound])
    (fun s k => by
      cases k with
      | none => simp [TowerAndLinearFormBounds.sumCoordDerivative, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [TowerAndLinearFormBounds.sumCoordDerivative, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | imported_bound_spec
  · left
    obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hE
    exact ⟨H, hHNonneg, TowerAndLinearFormBounds.bounded_mono147 hErrorBound (by omega), hHx⟩
  right
  obtain ⟨a, b, ha, hb, hSum⟩ := TowerAndLinearFormBounds.exists_minors_with_log_norm_sum_bound x hz
  have hSumEq := imported_bound_spec a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hSumEq
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logNorm2 w
  set d := finrank ℚ F
  set T₀ := parameterBound4 (E ((g + 2) ^ 2)) F
  set T := parameterBound4 B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => TowerAndLinearFormBounds.log_norm_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => TowerAndLinearFormBounds.log_height_coord_le_log_height_cons_one2 x i
  have hc := TowerAndLinearFormBounds.log_height_cons_one_le_log_height_sum_coords x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with hAlphaEq2
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have hAlphaN : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [hAlphaEq2, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hAlphaSum : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAlphaN hY)
  have hLogNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with hKEq
  have hK0 : 0 ≤ K := by positivity
  have hYSub : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have hYLe : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have hYEq : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hYEq]
    exact mul_le_mul_of_nonneg_left hYSub (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [hKEq]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem explicit_unit_equation_statement_holds : ExplicitUnitEquationStatement := by
  intro hS hSmall hF g n hn F _ _ x
  beta_reduce
  have hBound := TowerAndLinearFormBounds.four_mul_tower_genus_bound_le g
  have hgLe : g + 2 ≤ expTower 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (le_tower2 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ parameterBound4 (expTower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (expTower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact exceptional_or_sum_height_bound (fun g => expTower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (hSmall hS _ hF) hn hgLe
    (by omega) F hT₀ (TowerAndLinearFormBounds.log_add_two_bound_tower_le hS hn F) x

end ArithmeticCore.PointBounds2
