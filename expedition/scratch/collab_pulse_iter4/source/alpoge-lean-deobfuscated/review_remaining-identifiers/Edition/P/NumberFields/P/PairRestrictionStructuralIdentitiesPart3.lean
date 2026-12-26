/- Reading edition
Shows that restriction using a pair basis respects reindexed block sums and renaming
actions and sends scalar extensions to stacks of identical copies.
-/

import P.NumberFields.D.DoubledCoordinateEmbeddingPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorPowerLemmas

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type} [Fintype ι]
  [Fintype ι']

private theorem pair_to_split_reindex_left (f : ι → ι') (y : ι' × DoubleIntegralBasisIndex F → W) (a : ι × Fin (finrank ℚ F)) :
    act2 W (intMatrixCast ℚ (pairToSplitMatrix ω e ι')) y (Sum.inl (f a.1, a.2)) =
      act2 W (intMatrixCast ℚ (pairToSplitMatrix ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arithmeticAction_apply, intMatrixCast, Matrix.map_apply, pairToSplitMatrix, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem pair_to_split_reindex_right (f : ι → ι') (y : ι' × DoubleIntegralBasisIndex F → W) (a : ι × Fin (finrank ℚ F)) :
    act2 W (intMatrixCast ℚ (pairToSplitMatrix ω e ι')) y (Sum.inr (f a.1, a.2)) =
      act2 W (intMatrixCast ℚ (pairToSplitMatrix ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arithmeticAction_apply, intMatrixCast, Matrix.map_apply, pairToSplitMatrix, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem map_split_eq_comap_pair {M : SubmoduleModel.{0} ℚ} (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SubmoduleModel.Sub.map (intMatrixCast ℚ (splitToPairMatrix ω e ι)) Z = SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (pairToSplitMatrix ω e ι)) Z := by
  classical
  exact SubmoduleModel.Sub.map_eq_comap_of_inverse (by rw [← MatrixAndDegreeTheory.intMatrixCast_mul, splitToPair_mul_pairToSplit, MatrixAndDegreeTheory.intMatrixCast_one])
    (by rw [← MatrixAndDegreeTheory.intMatrixCast_mul, pairToSplit_mul_splitToPair, MatrixAndDegreeTheory.intMatrixCast_one]) Z

end Helpers

private theorem matrix_action_mem_of_entries_mem {M : SubmoduleModel.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit) (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) : (fun _ : Unit => act2 M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => act2 M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arithmeticAction_apply, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem pair_restriction_block_sum (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    doubledEmbed hBAdmissible2 e (S.blockSum S' : B.M.Sub (ι ⊕ κ)) =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib ι κ (DoubleIntegralBasisIndex F)).symm (ArithmeticModel.blockSum2 (doubledEmbed hBAdmissible2 e S) (doubledEmbed hBAdmissible2 e S')) := by
  unfold doubledEmbed
  rw [FieldBounds2.e_block_sum hBAdmissible2.st]
  dsimp only [ArithmeticModel.mapIntMatrix, ArithmeticModel.blockSum2]
  rw [map_split_eq_comap_pair, map_split_eq_comap_pair, map_split_eq_comap_pair]
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  rw [MatrixAndDegreeTheory.mem_reindex, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_prod2,
    SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_prod2, MatrixAndDegreeTheory.mem_reindex, MatrixAndDegreeTheory.mem_reindex, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_prod2]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    pair_to_split_reindex_left ω e (Sum.inl : ι → ι ⊕ κ), pair_to_split_reindex_left ω e (Sum.inr : κ → ι ⊕ κ),
    pair_to_split_reindex_right ω e (Sum.inl : ι → ι ⊕ κ), pair_to_split_reindex_right ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem pair_restriction_equivariant (g : finiteRenamingGroup CoordSlot) (S : B.M.Sub ι) :
    doubledEmbed hBAdmissible2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (doubledEmbed hBAdmissible2 e S) := by
  unfold doubledEmbed
  rw [hBAdmissible2.act, ← GeneratedSubmoduleCone.app_blockSum]
  exact ((A.act.hom g).mapComm _ _).symm

theorem pair_restriction_ext_eq_stack (U : A.M.Sub Unit) : doubledEmbed hBAdmissible2 e (B.ext U) = SubmoduleModel.Sub.stack fun _ : DoubleIntegralBasisIndex F => U := by
  classical
  unfold doubledEmbed
  rw [hBAdmissible2.st_ext]
  dsimp only [ArithmeticModel.mapIntMatrix, ArithmeticModel.blockSum2]
  rw [map_split_eq_comap_pair]
  refine SubmoduleModel.Sub.ext2 fun y => ?_
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_pi2, SubmoduleModel.Sub.mem_pi2]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => act2 A.M.W (intMatrixCast ℚ (pairToSplitMatrix ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : act2 A.M.W (intMatrixCast ℚ (splitToPairMatrix ω e Unit)) (act2 A.M.W (intMatrixCast ℚ (pairToSplitMatrix ω e Unit)) y) = y := by
      rw [arithmeticAction_comp_apply, ← MatrixAndDegreeTheory.intMatrixCast_mul, splitToPair_mul_pairToSplit, MatrixAndDegreeTheory.intMatrixCast_one, arithmeticAction_one_apply]
    rw [← hy]
    exact matrix_action_mem_of_entries_mem U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => matrix_action_mem_of_entries_mem U _ y hz (Sum.inl ((), q)),
      fun q => matrix_action_mem_of_entries_mem U _ y hz (Sum.inr ((), q))⟩

end TensorPowerLemmas

end ArithmeticCore.NumberFields
