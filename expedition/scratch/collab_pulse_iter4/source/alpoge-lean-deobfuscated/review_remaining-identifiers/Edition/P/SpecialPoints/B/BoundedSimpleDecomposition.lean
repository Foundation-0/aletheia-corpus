/- Reading edition
Replaces each simple factor by a bounded equivalent with the same kernel, then applies the
general decomposition lemma to prove the bounded simple decomposition statement.
-/

import P.SpecialPoints.K.KillingFormBounds
import P.SpecialPoints.S.SimpleFactorDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
open PureShimura2 PureShimura2.L Matrix AlgebraicHeight IntermediateField Module
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat isIrreducibleDatum)
variable {F G : Sc} {R n m : ℕ} {D H : Datum2}

theorem exists_bounded_factor_replacement (g : MonotoneWithAckermannLowerBound F) (li : BoundedLinearSystemSolutions F) (hSignSq : tripleNormLimit F) (sub : BoundedSubdatumBasis F) (d : isBoundedDatum D R) {ι π} (s : Top.U.Condition D.L H.L ι π) (e : realMatrix π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : Datum2) (ι' : _) (π' : _), Top.U.Condition D.L H'.L ι' π' ∧ realMatrix π' *ᵥ D.y₀ = H'.y₀ ∧ (isBoundedDatum H' (F^[6] R) ∧ ReducedFourVertexData (F^[6] R) π' ∧ ReducedFourVertexData (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := bounded_datum_iff_lattice_and_point.1 d
  obtain ⟨H', β, β', ψ, hScaledLe, hTagCap, hFirstCardLe, hConstrCostLe, hFirstSizeLe, hFirstBound, hSecondBound, hBBound, -⟩ := sub D H _ ι D.y₀ (d1.mono (self_le_ground g R))
    (growthRate (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.stack))) s.ad_intertwine ((hSignSq D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.arithmeticAction_inv_apply2]⟩))
    (d2.mono (self_le_ground g R)) (((s.splitting_map ℝ).arithmeticAction_inv_apply2 _).trans (by
      rw [mulVec_sub, show hqMem3 ℝ π *ᵥ reindexRat ι _ = _ from (s.splitting_map ℝ).stack _, show hqMem3 ℝ π *ᵥ _ = _ from e, sub_self, ad_zero, Matrix.mul_zero]))
  have t : Top.U.Condition D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, hConstrCostLe], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, hScaledLe.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      hFirstCardLe, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.consequence_of_common_and_shared, ← Matrix.mul_assoc, hTagCap.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : Condition (F (F R)) (ι * β) := hBBound ▸ hSecondBound.map (Int.castRingHom ℚ)
  have u := (bounded_datum_iff_lattice_and_point.1 hFirstBound).1
  refine ⟨H', _, _, t, by rw [ratMatrixToReal_mul, ← mulVec_mulVec, e, ← hFirstSizeLe, reindexRat, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((ratMatrixToReal_mul _ _).symm.trans
    ((congrArg realMatrix hConstrCostLe).trans realMatrix_one))).trans (one_mulVec _), ⟨bounded_datum_mono (up g R 2 6) hFirstBound, fun i j => bounded_of_injective_mulVec2 li (large_growth_iterate g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero H'.mem).isUnit)) ((killing_matrix_bounded g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := matrix_height_bound_mul g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (killing_matrix_bounded g d1)
    rw [t.ackermann_bound_add_one_le_of_lt] at this
    exact alg_bound_mono (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← hFirstCardLe, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem bounded_simple_decomposition (h : DominatesIterates F G) (li : BoundedLinearSystemSolutions F) (hSignSq : tripleNormLimit F) (sub : BoundedSubdatumBasis F) : BoundedSimpleDecomposition G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := exists_simple_decomposition _ fun _ _ _ => exists_bounded_factor_replacement h.1 li hSignSq sub d
  ⟨m, l, E, π, ι, fun j => ⟨bounded_datum_mono (h.iterate_le_dominating_scale R 6) (a j).1.1, (a j).2.1, Condition.mono (h.iterate_le_dominating_scale R 6) (a j).1.2.1, Condition.mono (h.iterate_le_dominating_scale R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra
