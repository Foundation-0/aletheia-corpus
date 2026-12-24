/- Reading edition
Proves block-sum kernel and projection identities for submodules and uses them to
lower-bound the degree difference between nested generated submodules under an injective
entry-bounded integer matrix map.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.R.RationalVolumeComparisonEstimates
public import P.Auxiliary.I.IntegerMatrixCastsAndSubspaceDegrees
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.M.MatrixActionMembershipCalculus

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

section Elements
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem block_sum_map_from_cols_one_eq {S : A.M.Sub ι} {B : A.M.Sub κ} (G : Matrix κ ι ℚ) (hB : B ≤ S.map G) :
    (S.blockSum B).map (Matrix.fromCols G 1) = S.map G := by
  apply le_antisymm
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_prod2] at hx
    rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_fromCols, arithmeticAction_one_apply]
    refine Submodule.add_mem _ (SubmoduleModel.Sub.mem_map2.2 ⟨_, hx.1, rfl⟩) ?_
    exact (SubmoduleModel.Sub.le_iff_pointwise.1 hB) hx.2
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro a ha
    rw [SubmoduleModel.Sub.mem_comap2]
    refine SubmoduleModel.Sub.mem_map2.2 ⟨Sum.elim a 0, ?_, ?_⟩
    · rw [SubmoduleModel.Sub.mem_prod2]
      exact ⟨ha, Submodule.zero_mem _⟩
    · rw [arithmeticAction_fromCols, arithmeticAction_one_apply]
      ext k
      simp

theorem block_sum_inf_comap_from_cols_eq_bot (S : A.M.Sub ι) (B : A.M.Sub κ) (G : Matrix κ ι ℚ) :
    S.blockSum B ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols G 1) ⊥ ⊓
        SubmoduleModel.Sub.comap2 (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) ⊥ = ⊥ := by
  ext x
  simp only [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_bot2, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, Submodule.mem_bot,
    arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rw [h2, map_zero, zero_add] at h1
    funext j
    cases j with
    | inl i => exact congrFun h2 i
    | inr k => exact congrFun h1 k
  · rintro rfl
    refine ⟨⟨Submodule.zero_mem _, ?_⟩, rfl⟩
    show act2 A.M.W G 0 + 0 = 0
    simp

theorem le_map_from_cols_zero_block_sum_inf {S S' : A.M.Sub ι} (hle : S' ≤ S) (G : Matrix κ ι ℚ) :
    S' ≤ (S.blockSum (S'.map G) ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols G 1) ⊥).map
      (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro a ha
  refine SubmoduleModel.Sub.mem_map2.2 ⟨Sum.elim a (-(act2 A.M.W G a)), ?_, ?_⟩
  · simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2,
      Submodule.mem_bot, arithmeticAction_fromCols, arithmeticAction_one_apply]
    refine ⟨⟨(SubmoduleModel.Sub.le_iff_pointwise.1 hle) ha, ?_⟩, ?_⟩
    · exact Submodule.neg_mem _ (SubmoduleModel.Sub.mem_map2.2 ⟨a, ha, rfl⟩)
    · funext k
      simp
  · rw [arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply]
    simp

end Elements

theorem deg_sub_le_image_sub_of_injective {A : ArithmeticModel} (d : DegreeTheory A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {S S' : A.M.Sub ι} (hS : A.Generated S) (hS' : A.Generated S') (hle : S' ≤ S) (g : Matrix κ ι ℤ)
    (hg : Function.Injective g.mulVec) {N : ℕ} (hN : 1 ≤ N) (hEntriesBounded2 : entriesBoundedBy (intMatrixCast ℚ g) N) :
    d.deg S - d.deg S' - (FiniteRankModel.size2 S - FiniteRankModel.size2 S') * Real.log N -
        3 * sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) ≤
      d.deg (ArithmeticModel.mapIntMatrix g S) - d.deg (ArithmeticModel.mapIntMatrix g S') := by
  classical
  set G : Matrix κ ι ℚ := intMatrixCast ℚ g with hGEq2
  set B : A.M.Sub κ := ArithmeticModel.mapIntMatrix g S' with hSumEq17
  set X : A.M.Sub (ι ⊕ κ) := ArithmeticModel.blockSum2 S B with hXDef5
  have hB : A.Generated B := ArithmeticModel.generated_map _ hS'
  have hX : A.Generated X := ArithmeticModel.generated_direct_sum hS hB
  have hBLeMapS : B ≤ S.map G := SubmoduleModel.Sub.map_mono2 _ hle
  have hDimEq5 : FiniteRankModel.size2 B = FiniteRankModel.size2 S' := GeneratedSubmoduleCone.dim_commutant hg S'
  have hDimMapS : FiniteRankModel.size2 (ArithmeticModel.mapIntMatrix g S) = FiniteRankModel.size2 S := GeneratedSubmoduleCone.dim_commutant hg S
  have hNNeZeroQ : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNPosR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key := d.degree_scaleCols_add_eq hS hB G (1 : Matrix κ κ ℚ) hNNeZeroQ
  set augMat : Matrix κ (ι ⊕ κ) ℚ := Matrix.fromCols G ((N : ℚ) • (1 : Matrix κ κ ℚ)) with htReal2
  have hnorm : entriesBoundedBy augMat N := by
    intro k j
    cases j with
    | inl i => simpa [htReal2] using hEntriesBounded2 k i
    | inr k' =>
      by_cases hk : k = k'
      · subst hk; simp [htReal2]
      · simp [htReal2, Matrix.one_apply_ne hk]
  have hXMapLeSMap : X.map augMat ≤ S.map G := by
    rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [hXDef5, SubmoduleModel.Sub.mem_prod2] at hx
    rw [SubmoduleModel.Sub.mem_comap2, htReal2, arithmeticAction_fromCols, arithmeticAction_smul_apply, arithmeticAction_one_apply]
    refine Submodule.add_mem _ (SubmoduleModel.Sub.mem_map2.2 ⟨_, hx.1, rfl⟩) (Submodule.smul_mem _ _ ?_)
    exact (SubmoduleModel.Sub.le_iff_pointwise.1 hBLeMapS) hx.2
  have hDimXMapLeS : FiniteRankModel.size2 (X.map augMat) ≤ FiniteRankModel.size2 S := (FiniteRankModel.dim_mono hXMapLeSMap).trans_eq hDimMapS
  have bN := d.rationalVolume_le_of_entriesBoundedBy hX hNPosR hnorm
  have hKerProp := d.height_fst_le (X := X ⊓ SubmoduleModel.Sub.comap2 augMat ⊥)
    (ArithmeticModel.generated_inf hX (ArithmeticModel.generated_comap _ ArithmeticModel.generated_bot))
  set t1 : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g 1 with hT1Def2
  set pr : Matrix ι (ι ⊕ κ) ℤ := Matrix.fromCols 1 0 with hpr
  have hCastTOne : intMatrixCast ℚ t1 = Matrix.fromCols G 1 := by rw [hT1Def2, MatrixAndDegreeTheory.intMatrixCast_fromCols, MatrixAndDegreeTheory.intMatrixCast_one]
  have hPrCast : intMatrixCast ℚ pr = Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ) := by
    rw [hpr, MatrixAndDegreeTheory.intMatrixCast_fromCols, MatrixAndDegreeTheory.intMatrixCast_one, MatrixAndDegreeTheory.intMatrixCast_zero]
  set K : A.M.Sub (ι ⊕ κ) := X ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols G 1) ⊥ with hKEq
  have hK : A.Generated K := ArithmeticModel.generated_inf hX (ArithmeticModel.generated_comap _ ArithmeticModel.generated_bot)
  have v1 : d.rationalVolume X (Matrix.fromCols G 1) = d.volume3 X t1 := by rw [← hCastTOne, d.rationalVolume_intMatrixCast hX]
  have v2 : d.rationalVolume K (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι κ ℚ)) = d.volume3 K pr := by
    rw [← hPrCast, d.rationalVolume_intMatrixCast hK]
  have hMapT1Eq : ArithmeticModel.mapIntMatrix t1 X = ArithmeticModel.mapIntMatrix g S := by
    show X.map (intMatrixCast ℚ t1) = S.map G
    rw [hCastTOne]; exact block_sum_map_from_cols_one_eq G hBLeMapS
  have hKerT1EqK : ArithmeticModel.infKer t1 X = K := by
    show X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ t1) ⊥ = K
    rw [hCastTOne]
  have hCutBot : ArithmeticModel.infKer pr K = ⊥ := by
    show K ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ pr) ⊥ = ⊥
    rw [hPrCast]; exact block_sum_inf_comap_from_cols_eq_bot S B G
  have hDimKEq : FiniteRankModel.size2 K = FiniteRankModel.size2 S' := by
    have h1 := FiniteRankModel.dim_eq_map_add_ker (Matrix.fromCols G 1) X
    rw [block_sum_map_from_cols_one_eq G hBLeMapS] at h1
    have h2 : FiniteRankModel.size2 X = FiniteRankModel.size2 S + FiniteRankModel.size2 B := FiniteRankModel.dim_sum S B
    have h3 : FiniteRankModel.size2 (S.map G) = FiniteRankModel.size2 S := hDimMapS
    rw [hKEq]; linarith
  have hCommutant : ArithmeticModel.mapIntMatrix pr K = S' := by
    have hle' : S' ≤ ArithmeticModel.mapIntMatrix pr K := by
      show S' ≤ K.map (intMatrixCast ℚ pr)
      rw [hPrCast]; exact le_map_from_cols_zero_block_sum_inf hle G
    have hDimPrKLe : FiniteRankModel.size2 (ArithmeticModel.mapIntMatrix pr K) ≤ FiniteRankModel.size2 S' := by
      have h1 := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ pr) K
      have h2 : K ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ pr) ⊥ = ⊥ := hCutBot
      rw [h2, FiniteRankModel.dim_bot] at h1
      show FiniteRankModel.size2 (K.map (intMatrixCast ℚ pr)) ≤ FiniteRankModel.size2 S'
      linarith
    exact (FiniteRankModel.eq_of_le_of_dim_le hle' hDimPrKLe).symm
  have hDegXAdd : d.deg X = d.deg S + d.deg B := d.blockSum S B hS hB
  have hτ1 := GeneratedSubmoduleCone.tau_nonneg t1 hX
  have hτ2 := GeneratedSubmoduleCone.tau_nonneg pr hK
  have e1 : d.volume3 X t1 = d.deg S + d.deg B - d.deg K - d.deg (ArithmeticModel.mapIntMatrix g S) + A.tau2 t1 X := by
    unfold DegreeTheory.volume3; rw [hKerT1EqK, hMapT1Eq, hDegXAdd]
  have e2 : d.volume3 K pr = d.deg K - d.deg S' + A.tau2 pr K := by
    unfold DegreeTheory.volume3; rw [hCutBot, hCommutant, MatrixAndDegreeTheory.deg_bot d]; ring
  have hLogAbsN : Real.log |((N : ℚ) : ℝ)| = Real.log N := by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [SubmoduleModel.Sub.map_one2, hDimEq5, hLogAbsN, v1, v2, e1, e2] at key
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  rw [hcard] at bN
  have hSizeLogCostMono : sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) :=
    sizeLogCost_mono (by omega)
  have hSizeLogCostEq : sizeLogCost (Fintype.card ι + Fintype.card κ + Fintype.card κ) =
      sizeLogCost (Fintype.card ι + 2 * Fintype.card κ) := by congr 1; ring
  rw [hSizeLogCostEq] at bN
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hDimLogLe : FiniteRankModel.size2 (X.map augMat) * Real.log N ≤ FiniteRankModel.size2 S * Real.log N :=
    mul_le_mul_of_nonneg_right hDimXMapLeS hLogNNonneg
  nlinarith [hτ1, hτ2, bN, hKerProp, key, hSizeLogCostMono, hDimLogLe]

end ZeroEstimates
