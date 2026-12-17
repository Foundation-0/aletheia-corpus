/- Reading edition
Bounds the valuation of a determinant by row bounds and by closeness to a rank-one matrix,
then proves the determinant supremum is controlled by its first level.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open scoped NNReal

namespace DeterminantBounds

variable {k : Type} [Field k]

theorem det_le_of_row_bound {q : ℕ} (β : Valuation k ℝ≥0) (B : Matrix (Fin q) (Fin q) k) (i₀ : Fin q)
    (C : ℝ≥0) (h₀ : ∀ j, β (B i₀ j) ≤ C) (h₁ : ∀ i, i ≠ i₀ → ∀ j, β (B i j) ≤ 1) :
    β B.det ≤ C := by
  rw [Matrix.det_apply']
  refine β.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  have hs : β ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  have hm : σ.symm i₀ ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hm]
  have ha : β (B (σ (σ.symm i₀)) (σ.symm i₀)) ≤ C := by
    rw [Equiv.apply_symm_apply]; exact h₀ _
  have hb : ∏ x ∈ Finset.univ.erase (σ.symm i₀), β (B (σ x) x) ≤ 1 := by
    refine Finset.prod_le_one fun x hx => h₁ _ ?_ _
    intro hx'
    apply (Finset.mem_erase.1 hx).1
    rw [← hx', Equiv.symm_apply_apply]
  calc β (B (σ (σ.symm i₀)) (σ.symm i₀)) * ∏ x ∈ Finset.univ.erase (σ.symm i₀), β (B (σ x) x)
      ≤ C * 1 := mul_le_mul' ha hb
    _ = C := mul_one C

theorem valuation_det_le_of_rank_one_approx {q : ℕ} (β : Valuation k ℝ≥0) (A : Matrix (Fin q) (Fin q) k) (c ρ : Fin q → k)
    (C : ℝ≥0) (hC : 1 ≤ C) (hE : ∀ i j, β (A i j - ρ i * c j) ≤ 1) (hA : ∀ i j, β (A i j) ≤ C) :
    β A.det ≤ C := by
  classical
  rcases isEmpty_or_nonempty (Fin q) with hq | hq
  · rw [Matrix.det_isEmpty, map_one]; exact hC
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => β (ρ i)) Finset.univ_nonempty
  set d : Fin q → k := fun i => if i = i₀ then 0 else ρ i / ρ i₀ with hd
  set B : Matrix (Fin q) (Fin q) k := Matrix.of fun i j => if i = i₀ then A i j else A i j - d i * A i₀ j
    with hB
  have hDetEq : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const d i₀ (by simp [hd]) fun i j => ?_
    by_cases hi : i = i₀
    · subst hi; simp [hB, hd]
    · simp [hB, hi]
  rw [hDetEq]
  refine det_le_of_row_bound β B i₀ C (fun j => by simpa [hB] using hA i₀ j) fun i hi j => ?_
  have hρ : ρ i = d i * ρ i₀ := by
    by_cases h0 : ρ i₀ = 0
    · have h1 : β (ρ i) ≤ 0 := by simpa [h0] using hi₀ i (Finset.mem_univ _)
      have h2 : ρ i = 0 := (Valuation.zero_iff β).1 (le_antisymm h1 (zero_le))
      simp [h0, h2]
    · simp [hd, hi, div_mul_cancel₀ _ h0]
  have hdi : β (d i) ≤ 1 := by
    simp only [hd, hi, ite_false, map_div₀]
    exact div_le_one_of_le₀ (hi₀ i (Finset.mem_univ _)) (zero_le)
  have hImageAux6 : B i j = (A i j - ρ i * c j) - d i * (A i₀ j - ρ i₀ * c j) := by
    simp only [hB, Matrix.of_apply, hi, ite_false]
    rw [hρ]; ring
  rw [hImageAux6]
  refine le_trans (Valuation.map_sub β _ _) (max_le (hE i j) ?_)
  rw [map_mul]
  calc β (d i) * β (A i₀ j - ρ i₀ * c j) ≤ 1 * 1 := mul_le_mul' hdi (hE i₀ j)
    _ = 1 := one_mul 1

end DeterminantBounds

open DeterminantBounds in
theorem determinant_level_proof : DeterminantLevelStep := by
  intro hL k _ β s r b u c ρ h n
  have hnn : ∀ a : k, 0 ≤ valuationReal β a := fun a => NNReal.coe_nonneg _
  have hv1 : valuationReal β 1 = 1 := by simp [valuationReal]
  obtain ⟨h0, hValuationSpec4⟩ := hL k (valuationReal β) s r b u 1 hnn hv1
  have h1 := (hValuationSpec4 (logSupDividedDifferenceDet (valuationReal β) b u 1)).1 le_rfl
  set C : ℝ≥0 := ⟨Real.exp (logSupDividedDifferenceDet (valuationReal β) b u 1), (Real.exp_pos _).le⟩ with hCEq
  have hC : 1 ≤ C := by
    rw [← NNReal.coe_le_coe]; exact Real.one_le_exp h0
  have hBoundC : ∀ a π, β (dividedDifference4 b (u a) π) ≤ C := by
    intro a π
    have := h1 1 le_rfl (fun _ => a) (fun _ => π)
    rw [← NNReal.coe_le_coe]
    show (β _ : ℝ) ≤ Real.exp _
    simpa [valuationReal, Matrix.det_unique] using this
  obtain ⟨-, hValuationBound2⟩ := hL k (valuationReal β) s r b u n hnn hv1
  rw [hValuationBound2]
  intro q _ σ τ
  have := valuation_det_le_of_rank_one_approx β (Matrix.of fun i j => dividedDifference4 b (u (σ i)) (τ j)) (fun j => c (τ j)) (fun i => ρ (σ i)) C hC
    (fun i j => by simpa [mul_comm] using h (σ i) (τ j)) (fun i j => by simpa using hBoundC (σ i) (τ j))
  exact (NNReal.coe_le_coe.2 this : _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
