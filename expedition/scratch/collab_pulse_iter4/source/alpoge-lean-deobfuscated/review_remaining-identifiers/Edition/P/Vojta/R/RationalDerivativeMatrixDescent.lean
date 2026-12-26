/- Reading edition
Descends row independence from a characteristic-zero field to ℚ and combines
specialization and height estimates to identify the extended derivative matrix with a
rational matrix.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open MvPolynomial NumberField Module Matrix Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

private theorem four_mul_sq_add_one_le_stage_bound (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ elimSizeBound 0 (baseBudget a β) := by
  have hLogEq : Nat.log 2 (baseBudget a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold baseBudget
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold elimSizeBound
  rw [hLogEq]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem rows_independent_of_rat_cast {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem specialized_derivative_matrix_descent : SpecializedRowsTransfer := by
  intro hreg hsum hHomExt hSignBit F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph hBound hs hγ hALBound hStageBound hc hτ hU hli f₀
  have hAux := four_mul_sq_add_one_le_stage_bound a β
  set S := elimSizeBound 0 (baseBudget a β)
  have hAEq : towerBudget a β = S ^ 4 := rfl
  set A := towerBudget a β
  have hSA : S ≤ A := by rw [hAEq]; exact Nat.le_self_pow (by norm_num) S
  have hTwoSLe : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [hAEq]; ring
  have hCardSq : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := hStageBound.1
  have hX : 2 ≤ X := hStageBound.2.2.1
  have hCardPow : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    hCardSq.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have hSSize : S ≤ size L :=
    hSA.trans (hALBound.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have hTauSize : ∀ l, Small2 X (size L) (τ l) := by
    intro l
    obtain ⟨hDeg, hnorm⟩ := hτ l
    exact ⟨hDeg.trans hSSize, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) hSSize))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have hF0Bound : ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA hALBound hX hCardPow (fun k => (hc k).1) (hTauSize l)
  have hF0BoundTwice : ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight A 1 + endpointCutWeight A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + endpointCutWeight A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (hF0Bound l)
  obtain ⟨hCols, hrows⟩ := hHomExt hreg ℚ F 𝒢 𝒢' ε A X (L + endpointCutWeight A 1) (Fin N) f₀ hStageBound hF0Bound
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (hSignBit ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have hZEval : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (hSignBit ℚ 𝒢 _ c (τ l) hmem).2.1
  have hZCast : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, hCols l, eq_ratCast]
  have hMatrixCast : 𝒢'.derivationEvalMatrix (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.derivationEvalMatrix 𝒢.D f₀).map Rat.cast := by
    have hFunEq : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [hFunEq, hrows]
    ext i l
    simp [eq_ratCast]
  have hZNeZero : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [hZCast l, h, Rat.cast_zero])
  have hNLeTwoS : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [hAEq]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) hBound hNLeTwoS hnum
  have hHeightSum : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [hZEval l]
      _ ≤ A * J := hH
  rw [hMatrixCast] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact hNLeTwoS.trans hTwoSLe, fun l => ⟨hF0BoundTwice l, hZNeZero l⟩⟩, hHeightSum⟩,
    rows_independent_of_rat_cast _ hli, hZCast, hMatrixCast⟩

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
