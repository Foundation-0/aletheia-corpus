/- Reading edition
Shows cell stabilizers fix the shift with exponent three, and derives from a cell
assignment cover that small points lie near the fixed locus, yielding the locus reduction.
-/

import P.PureShimura.A.AutomorphismsFixingCellAssignments
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {T C : ℕ} {x y h : Vec2 D.n ℝ} {t : SquareMatrix D.n ℚ}
theorem cell_stabilizer_fixes_shift_holds : CellStabilizerFixesShift := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => mulVec_fix_of_cell_assignment c s a.1⟩
theorem small_point_near_fixed_locus_of_cover (u : CellAssignmentCover) : SmallPointNearFixedLocus := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, hq, hDown⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (rational_aut_has_family_property a).1
  have e := mulVec_fix_of_cell_assignment le_rfl S r ⟨q, q0, by omega, hDown⟩ m.2
  obtain ⟨P, b, ψ, -, K, hK⟩ := exists_reduction_data2 S
  refine ⟨x, ⟨K.1, ?_⟩, K.squareThickening (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := automorphism_fixes_flow_point (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [hK, eq_of_comp_equiv_symm_eq] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have hTLe : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have hYBound := (quadForm_le_scaled_of_spreadGain S k y).trans (mul_le_pow_add5 Y (mul_le_pow_add5 Y (i := 1) (by rw [pow_one]; linarith) hTLe T.cast_nonneg)
    ((hodge_self_le_dim (mem_periods_of_mem_domain m.1)).trans (natCast_le_pow2 l Y)) ((height_bound_of_offdiag m.1).nonneg8 _))
  have hBound := add_bound Y hYBound (((hodge_self_le_dim (mem_periods_of_mem_domain K.1)).trans (natCast_le_pow2 l Y)).trans (pow_le_pow_of_le6 Y (by omega)))
  rw [domainSeparation, domainPairMatrix_eq_quadForm]
  linarith [add_bound Y hBound hBound, (height_bound_of_offdiag K.1).norm_sub_le3 y x]
theorem small_point_locus_reduction_holds : SmallPointLocusReduction := fun _ u _ => small_point_near_fixed_locus_of_cover u
end PureShimura2.SubdataAndModularForms.U
