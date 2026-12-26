/- Reading edition
Combines a polynomial relation bound, a supplementary algebraic hypothesis, and
computability of arithmetic operations to obtain the stated uniform bound.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.H.HypersurfaceRelationsAndHeightBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HypersurfaceHeightEstimates
open MvPolynomial Set

theorem assemble_hypersurface_bound (polynomial_independence_lift_of_ratios : UniformPoints2.ComputableRelationDegreeForRatios) (irreducibleFacts : UniformPoints2.irreducibleIdealFacts) (hComputable17 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.complexLevelBoundFromModels := by
  rintro ⟨c, cc, hc⟩ exists_bounded_hypersurface_coords ⟨B, hBComp, hB⟩
  obtain ⟨R, hRComp, hR⟩ := polynomial_independence_lift_of_ratios
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((hComputable17 _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), hBComp.comp ((hComputable17 _ _).2 c1 (hRComp.comp c1)).1, ?_⟩
  rintro s K _ _ - n existsBezoutZero z D l u n0 coordForm top ⟨P, P0, Ps, isIntPolyFamily⟩ ⟨relativeMass, u0, hEq, transferHeightDom⟩ binaryEncode
  obtain ⟨χ, ir, hChiSpec, id⟩ := gen irreducibleFacts coordForm.tb.1 P0 isIntPolyFamily
  obtain ⟨b, quarterMin, reduceInteger⟩ := hc s n existsBezoutZero χ (hChiSpec.trans Ps) ir
  obtain ⟨M, choices, A, dA, scaleChain, evalCoords, φ, genericFiberComparison, hφ⟩ := exists_bounded_hypersurface_coords K n b z χ id reduceInteger
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hSMulLe : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have hBMulLe : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ existsBezoutZero) (quarterMin.trans (Nat.le_succ _)))
  have hEvalA0Ne : aeval z (A 0) ≠ 0 := fun e => (scaleChain 0).1 (div_eq_zero_iff.2 (.inl e))
  have hDegA : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (aeval_eq_zero_iff_vanishes_on_zeroSet id)
    (fun i => by
      split_ifs
      · exact (hDegA _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((hDegA _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K coordForm.fg (Fin n) _ D coordForm inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self hEvalA0Ne⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 evalCoords)))) scaleChain
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos relativeMass (Nat.succ_pos _), mul_ne_zero hEvalA0Ne (pow_ne_zero _ u0), hRelation3 hEq _ _ fun O o => denominator_mul_inv_height_pow_le o z hDegA (hDegA 0), fun j hjMem => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (transferHeightDom _ (Nat.mul_pos (Nat.succ_pos _) hjMem)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hSMulLe.trans (Nat.le_add_right _ _))
  · obtain ⟨g, hgProp, hg⟩ := binaryEncode trivial m m0
    have := hRelation3 hg (φ ^ (n + 1)) 1 (w' := fun O => UniformBounds2.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (one2 _ O) (hBMulLe.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ genericFiberComparison) (pow_ne_zero _ hgProp), this⟩
end UniformPoints2.HypersurfaceHeightEstimates
