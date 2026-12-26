/- Reading edition
Computes images and kernels of block sums under integer column-block matrices and combines
local defect estimates to show the adjusted degree of a graph intersection is bounded
below by summed degrees.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_fromCols_right_one : intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (intMatrixCast ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem cast_fromCols_one_zero : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem evalGraphClosure (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    mapIntMatrix (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (infKer (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) =
            Γ ⊓ S.comap2 (intMatrixCast ℚ r) ∧
      infKer (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (infKer (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) = ⊥ := by
  simp only [mapIntMatrix, infKer, blockSum2, cast_fromCols_one_zero, cast_fromCols_right_one]
  refine ⟨SubmoduleModel.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2,
      SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-act2 _ (intMatrixCast ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2,
      Submodule.mem_bot, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem map_fromCols_eq_top_of_dim
    (h : FiniteRankModel.size2 Γ + FiniteRankModel.size2 S = FiniteRankModel.size2 (Γ ⊓ S.comap2 (intMatrixCast ℚ r)) + Fintype.card κ) :
    mapIntMatrix (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := evalGraphClosure r Γ S
  have e₁ : FiniteRankModel.size2 (blockSum2 Γ S) = FiniteRankModel.size2 (mapIntMatrix (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) +
      FiniteRankModel.size2 (infKer (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) := FiniteRankModel.dim_eq_map_add_ker _ _
  have e₂ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (infKer (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S))
  rw [show SubmoduleModel.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, FiniteRankModel.dim_bot, add_zero] at e₂
  refine FiniteRankModel.eq_of_le_of_dim_le le_top ?_
  rw [FiniteRankModel.dim_top, A.mass, mul_one]
  linarith [FiniteRankModel.dim_sum Γ S]
theorem adjustedDegree_inf_comap_ge (ν : LocalPointData A) (hΓ : A.Generated Γ) (hS : A.Generated S)
    (top : mapIntMatrix (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.adjustedDegree2 ν Γ + d.adjustedDegree2 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (blockSum2 Γ S) +
        FiniteRankModel.size2 S * Real.log q - d.rationalVolume (blockSum2 Γ S) (fromCols (intMatrixCast ℚ r) (q • 1)) -
        sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ d.adjustedDegree2 ν (Γ ⊓ S.comap2 (intMatrixCast ℚ r)) := by
  have hX := generated_direct_sum hΓ hS
  have hK := generated_inf_ker (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := evalGraphClosure r Γ S
  have a := d.adjustedDegree_add_defects_le_volume ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.adjustedDegree_add_defects_le_volume ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.rationalVolume_intMatrixCast hX, cast_fromCols_right_one, top, d.adjustedDegree_top, d.adjustedDegree_blockSum ν hΓ hS] at a
  rw [← d.rationalVolume_intMatrixCast hK, cast_fromCols_one_zero, h₁, h₂, d.adjustedDegree_bot, Finset.sum_empty] at b
  have c := d.degree_scaleCols_add_eq hΓ hS (intMatrixCast ℚ r) 1 hq.ne'
  have e := d.height_fst_le (generated_inf hX (generated_comap (fromCols (intMatrixCast ℚ r) (q • 1)) generated_bot))
  rw [SubmoduleModel.Sub.map_one2, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [infKer, cast_fromCols_right_one] at a b
  linarith
end FourPointHeights
end AuxiliaryTheory
