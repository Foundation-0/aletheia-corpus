/- Reading edition
Establishes a uniform discriminant-type statement giving representatives under a spread
gain hypothesis, then combines it with explicit polynomial arithmetic to prove bounded
fixed point representatives and the counting reduction.
-/

import P.PureShimura.R.RationalMatrixCastsAndReductionCounting
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instApproachAdd {Sₜ stepCount2} {IndexType : Type} {weight6 : IndexType → ℝ} {n : IndexType → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) stepCount2 := instApprox
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instApproachMul {Sₜ stepCount2} {IndexType : Type} {weight6 : IndexType → ℝ} {n : IndexType → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weight6 fun idx9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) stepCount2 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachE2_4 {Sₜ stepCount2} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e2 n)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e2 n)) stepCount2 := instApprox
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachQuadBound3 {Sₜ stepCount2} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) stepCount2] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) stepCount2 := instApprox
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {n : ℕ} {D : Datum2}
theorem uniform_spread_gain_representative (w : ReductionTheoryBounds) : uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 9)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => 0 < c ∧ ∀ Z y, IsReduced2 D Z y → ∃ P, BoundedSubdatumReduction D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [basis_eq_cast_transpose_row, ← domainPairMatrix_eq_quadForm]
      exact (a i).trans (pow_le_pow_of_le6 Y c.le_succ)⟩⟩⟩
theorem bounded_fixed_point_representatives (w : ReductionTheoryBounds) : BoundedFixedPointRepresentatives := fun n => by
  classical
  obtain ⟨c, w⟩ := uniform_spread_gain_representative w n
  refine ⟨1 + c * (e2 n + (hIdem4 n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hCastBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := exists_finite_representative_set l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := exists_coset_representatives4 v
  refine ⟨(R ×ˢ S).image fun p => (queryKey p.1 * p.2.1 * queryKey p.1⁻¹, act2 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, hGammaCondition, hGammaBound⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := congruence_has_family_property g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ hGammaCondition, ?_⟩
  · show hgZero2 ℚ δ * p.1 * hgZero2 ℚ δ⁻¹ * hgZero2 ℚ (δ * γ) = hgZero2 ℚ (δ * γ) * α
    rw [mul_assoc, ← cast_integral_matrix_mul, inv_mul_cancel_left, cast_integral_matrix_mul, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show realSquareMatrix _ *ᵥ hgZero2 ℝ δ *ᵥ p.2 = hgZero2 ℝ δ *ᵥ p.2
    rw [realSquareMatrix_mul2, realSquareMatrix_mul2, cast_intMatrix, cast_intMatrix, mulVec_mulVec, mul_assoc, (cast_integral_matrix_inv_products δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← mk_eq_of_eventuallyEq, ← hodge_form_aut_invariant r.1, mulVec_sub] at hGammaBound
    rw [← mk_eq_of_eventuallyEq, PrimeFiltrationFamily.arithmeticAction_mul_apply]
    exact hGammaBound
theorem fixed_point_counting_reduction_holds : FixedPointCountingReduction := fun _ => bounded_fixed_point_representatives
end PureShimura2.SubdataAndModularForms.U
