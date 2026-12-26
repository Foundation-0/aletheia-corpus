/- Reading edition
Identifies identity-matrix tagged rows with lifted basis vectors, notes they are primitive
with vanishing zeroth coordinate, and proves that the frame combination at the identity
equals the quartic vanishing form.
-/

module

public import P.Zeta.F.FrameCombinationLawStatements
public import P.CoordinateModels.N.NondegenerateDigitsAndPrimitiveVectors
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.CoordinateModels.T.TrivialPrimePowerCombination
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem embed_witt_row_one {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    embedWittRow ((1 : Matrix σ σ (WittRing2 p)) α) = liftLevelVector (basisVector (positiveIndexEmbedding σ α) : LevelVector p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold embedWittRow liftLevelVector
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, basisVector, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem embedded_basis_vector_apply_zero {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (basisVector (positiveIndexEmbedding σ α) : LevelVector p m) 0 = 0 := by
  simp [positiveIndexEmbedding]

private theorem is_primitive_embedded_basis_vector {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsPrimitive2 (basisVector (positiveIndexEmbedding σ α) : LevelVector p m) :=
  basis_image_of_coord_eq_one (l := positiveIndexEmbedding σ α) (by simp)

private theorem smul_extended_rep_linear_combo5 {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (g : finiteRenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) (linearCombo a i) =
      S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm (Function.Embedding.refl ℕ) a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

theorem realized_combination_identity : RealizedCombinationIdentity := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold realizedCombination Scheme2.primePowerCombination
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun α _ => ?_
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, embed_witt_row_one m, R.Λ.int _ _ (embedded_basis_vector_apply_zero m α) (is_primitive_embedded_basis_vector m α) hj,
    R.val _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo5 S ok _ (is_primitive_embedded_basis_vector m α) hj, hC p m E hE α]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
