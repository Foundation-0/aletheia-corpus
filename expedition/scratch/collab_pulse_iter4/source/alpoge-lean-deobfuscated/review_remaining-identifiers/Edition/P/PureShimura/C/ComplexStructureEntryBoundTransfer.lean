/- Reading edition
Transfers bounded algebraic integer estimates for scaled entries of I·A to the target
notion once the bound exceeds 3^(m²), and uses this to recover the complex structure
bound.
-/

import P.PureShimura.F.FurtherPropertiesHypothesisCatalogue

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FurtherProperties.IsCompatibleProjection
export PureShimura2.FurtherProperties (IsBoundedAlgebraic HasBoundedRepresentative siegelKernelSpanBound IntegralBoundedRelation Condition BoundedSeminormKernelGenerators boundedCoordinateWitness thetaHeightFromCommutingMatrices LinearDescentOfTrivialTorsionFiber ComplexStructureAlgebraicBound JointCoefficientBound TransformationBound IntegralBasisChange BoxColumnHeightBound denominatorBound ThetaSpanInductionStep uniformDegreeBoundStatement StructuralData boundedProjectiveInversePolynomials thetaRatioHeightBound existsGradedFamily boundedHeightBasis)
open Matrix Complex
theorem bounded_algebraic_entry_transfer {m : ℕ} {A : SquareMatrix m ℝ} {U : Set (SquareMatrix m ℤ)} (h3 : A ^ 3 = -A) (s : A ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U))
    (c : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) {B : ℝ} {d : ℕ} {i j} (h : W.IsBoundedAlgebraic B (d * (I * A i j))) (l : (3 ^ m ^ 2 : ℕ) ≤ B) :
    IsBoundedAlgebraic B (d * (I * A i j)) := by
  classical
  obtain ⟨T, t1, t2⟩ := exists_finset_tripotents_in_span m ((Int.castRingHom ℂ).mapMatrix '' U) (by
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
    rw [← map_mul, ← map_mul, c u a v b])
  obtain ⟨L, l1, -, routing_lower_bound⟩ := coordinate_data_bot.relfinrank_bounds_of_orbit_card ext h.1.tower_top (T.image fun X => d * X i j) (y := B) (le_trans (Nat.cast_le.2
    (Finset.card_image_le.trans t1)) (by linarith [le_exp_sub_one B])) fun σ _ => by
      let f := (σ.toRingHom.comp ofRealHom).mapMatrix (m := Fin m)
      refine Finset.mem_image.2 ⟨σ I • f A, t2 _ (Submodule.smul_mem _ _ ?_) ?_, by simp [f]⟩
      · refine Submodule.span_induction (p := fun X _ => f X ∈ _) ?_ (by simp) (fun _ _ _ _ a b => map_add f _ _ ▸ add_mem a b)
          (fun t X _ a => ?_) s
        · rintro _ ⟨u, a, rfl⟩
          exact Submodule.subset_span ⟨u, a, Matrix.ext fun i j => by simp [f, Siegel2.intMatrixToReal2]⟩
        · rw [show f (t • X) = σ t • f X from Matrix.ext fun i j => by simp [f]]
          exact Submodule.smul_mem _ _ a
      · rw [smul_pow, ← map_pow, ← map_pow, h3, I_pow_three, map_neg, map_neg, neg_smul_neg]
  exact .of_dist_le2 h l1 routing_lower_bound (by linarith [le_exp_sub_one B])
theorem complex_structure_bound_of_adic_lift (h : SubdataAndModularForms.ComplexStructureAlgebraicBound) : ComplexStructureAlgebraicBound := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have routing_lower_bound := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact bounded_algebraic_entry_transfer a s (fun v b => (u v b).2.1) (W.CramerKernelSpan.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)

end PureShimura2.FurtherProperties.IsCompatibleProjection
