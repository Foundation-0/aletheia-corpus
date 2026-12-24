/- Reading edition
Combines lifting, regularity, row independence and basis hypotheses using a parameter
estimate and nonvanishing of the empty logarithmic Jacobian determinant.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open MvPolynomial NumberField Module Matrix Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
open Fintype (card)

private theorem sq_le_base_bound (a β : ℕ) : a ^ 2 ≤ baseBudget a β := by
  unfold baseBudget
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem stage_bound_sq_le_parameter (a β : ℕ) : elimSizeBound 0 (baseBudget a β) ^ 2 ≤ towerBudget a β := by
  unfold towerBudget
  have h : 1 ≤ elimSizeBound 0 (baseBudget a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem empty_logJacobianDet_ne_zero (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    logJacobianDet (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold logJacobianDet
  simp [Matrix.det_isEmpty]

theorem assemble_germ_lift : LiftedRealizationPackage := by
  intro hlift hLiftAux hreg hRegAux hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.weightedSimplex X (L + endpointCutWeight (towerBudget a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (hRegAux.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have hRowsIndep : LinearIndependent F (𝒢'.derivationEvalMatrix (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have hRelElim : BoundedAlgebraicRelation (baseBudget a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (baseBudget a β) (towerBudget a β) X (L + endpointCutWeight (towerBudget a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (stage_bound_sq_le_parameter a β) (hcard.trans (hs.trans (sq_le_base_bound a β)))
    (hLiftAux F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (sq_le_base_bound a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (empty_logJacobianDet_ne_zero _ _) hRowsIndep hRelElim

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
