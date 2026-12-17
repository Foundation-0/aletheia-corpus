/- Reading edition
Identifies tagged identity matrix rows with lifted basis vectors and uses renaming to show
that identity frame combinations recover the original prime power combinations.
-/

import P.NumberFields.O.OrbitFrameTransformationLawsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem tagged_identity_row_eq_lift {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    taggedWittRow ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α) = liftLevelVector (basisVector (positiveIndex σ α) : LevelVector p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold taggedWittRow liftLevelVector
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, basisVector, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem tagged_basisVector_apply_zero {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (basisVector (positiveIndex σ α) : LevelVector p m) 0 = 0 := by
  simp [positiveIndex]

private theorem tagged_basisVector_primitive {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsPrimitive2 (basisVector (positiveIndex σ α) : LevelVector p m) :=
  basis_image_of_coord_eq_one (l := positiveIndex σ α) (by simp)

private theorem smul_extended_rep_linear_combo2 {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (g : finiteRenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) (linearCombo a i) =
      S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm (Function.Embedding.refl ℕ) a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

theorem orbit_frame_base_of_renaming : OrbitFrameBaseLaw := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold orbitFrameCombination Scheme2.primePowerCombination
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun α _ => ?_
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, tagged_identity_row_eq_lift m, R.Λ.int _ _ (tagged_basisVector_apply_zero m α) (tagged_basisVector_primitive m α) hj,
    R.val _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo2 S ok _ (tagged_basisVector_primitive m α) hj, hC p m E hE α]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
