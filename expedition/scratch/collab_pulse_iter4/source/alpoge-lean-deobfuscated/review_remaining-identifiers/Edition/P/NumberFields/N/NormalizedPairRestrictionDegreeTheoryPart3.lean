/- Reading edition
Constructs an arithmetic degree theory by dividing the degree of the pair restriction by
twice the number field degree and verifies the resulting formula.
-/

import P.NumberFields.P.PairRestrictionStructuralIdentitiesPart3
import P.NumberFields.P.PairExpansionLocalDefectsPart3
import P.NumberFields.P.PairExpansionHeightAndDegreePart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorPowerLemmas

section Cut
variable {A : ArithmeticModel} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem comap_tensor_incl_right_eq_flat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (matrixTensorIdentity n (inclRight ι κ))) X = ArithmeticModel.flat (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) X) := by
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  simp only [SubmoduleModel.Sub.mem_comap2, FieldBounds2.arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_sndInclusion, MatrixAndDegreeTheory.mem_reindex]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem map_tensor_proj_left_eq_reindexed (X : A.M.Sub ((ι ⊕ κ) × n)) :
    ArithmeticModel.mapIntMatrix (matrixTensorIdentity n (projLeft ι κ)) X = ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ n) X) := by
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  dsimp only [ArithmeticModel.mapIntMatrix]
  rw [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatrixAndDegreeTheory.mem_reindex.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [FieldBounds2.arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_fstProjection]
  · rintro ⟨x, hx, rfl⟩
    rw [MatrixAndDegreeTheory.mem_reindex] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [FieldBounds2.arithmeticAction_tensor_identity, MatrixAndDegreeTheory.arithmeticAction_fstProjection]
end Cut

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem tau_pair_restriction_tensor (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau2 (matrixTensorIdentity (DoubleIntegralBasisIndex F) t) (doubledEmbed hBAdmissible2 e S) = 2 * finrank ℚ F * B.tau2 t S := by
  simp only [ArithmeticModel.tau2, ArithmeticModel.localDefect_eq_toReal, local_defect_tensor_identity, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ArithmeticModel2.tau2, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def pairRestrictionDegreeTheory (d : DegreeTheory A) (he : isHouseBoundedBasis e) : ArithmeticDegreeTheory d B where
  deg S := d.deg (doubledEmbed hBAdmissible2 e S) / (2 * finrank ℚ F)
  summable t S hS := FieldBounds2.matrix_cost_ne_top_of_generated hBAdmissible2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (doubledEmbed_generated hBAdmissible2 e hS)) (by positivity)
  blockSum S S' hS hS' := by
    rw [pair_restriction_block_sum, d.reindex _ _ (ArithmeticModel.generated_direct_sum (doubledEmbed_generated hBAdmissible2 e hS) (doubledEmbed_generated hBAdmissible2 e hS')),
      d.blockSum _ _ (doubledEmbed_generated hBAdmissible2 e hS) (doubledEmbed_generated hBAdmissible2 e hS'), add_div]
  reindex f S hS := by
    rw [doubledEmbed_map_reindex, d.reindex _ _ (doubledEmbed_generated hBAdmissible2 e hS)]
  act g := fun S hS => by
    rw [pair_restriction_equivariant, d.act _ _ (doubledEmbed_generated hBAdmissible2 e hS)]
  commutant_bound_of_pow_sub g S hS hg := by
    have hD := FieldBounds2.finrank_rat_cast_pos9 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (DoubleIntegralBasisIndex F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.commutant_bound_of_pow_sub (matrixTensorIdentity (DoubleIntegralBasisIndex F) g) (doubledEmbed hBAdmissible2 e S) (doubledEmbed_generated hBAdmissible2 e hS)
      (FieldBounds2.tensor_identity_mulVec_injective hg)
    rw [← doubledEmbed_map_intMatrix, FieldBounds2.matrixHeight_tensor_identity, FieldBounds2.logRowSupport_tensor_identity,
      tau_pair_restriction_tensor, dim_doubledEmbed, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := FieldBounds2.finrank_rat_cast_pos9 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := doubledEmbed_generated hBAdmissible2 e hS
    have h := d.cut _ (ArithmeticModel.generated_map (equivMatrix ℚ (Equiv.sumProdDistrib _ _ (DoubleIntegralBasisIndex F))) hX)
    rw [d.reindex _ _ hX, FieldBounds2.tau_projLeft_sumProdDistrib, tau_pair_restriction_tensor, ← comap_tensor_incl_right_eq_flat,
      ← map_tensor_proj_left_eq_reindexed, ← doubledEmbed_comap_intMatrix, ← doubledEmbed_map_intMatrix] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  injBound g S c hS hg hc := normalized_degree_map_lower_bound hBAdmissible2 e d he g S c hS hg hc
  deg_ext U hU := by
    rw [pair_restriction_ext_eq_stack, MatrixAndDegreeTheory.deg_stack d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := FieldBounds2.finrank_rat_cast_pos9 (𝔽 := F)
    push_cast
    field_simp
    ring

theorem pair_restriction_degree_eq (d : DegreeTheory A) (he : isHouseBoundedBasis e) (S : B.M.Sub ι) :
    (pairRestrictionDegreeTheory hBAdmissible2 e d he).deg S = d.deg (doubledEmbed hBAdmissible2 e S) / (2 * finrank ℚ F) :=
  rfl

end TensorPowerLemmas

end ArithmeticCore.NumberFields
