/- Reading edition
Combines generated submodule properties, symmetric power identities and dimension
estimates to bound degree growth between consecutive levels of integral support data.
-/

module

public import P.ZeroEstimates.F.FiltrationStepTransitionMatrixAndEval
public import P.ZeroEstimates.I.InjectiveMatrixDegreeDifferenceBound
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
public import P.Auxiliary.R.RelativeSizeCalculusDimension
public import P.Auxiliary.I.IntegerMatrixInductionAndScaledInverses
public import P.Auxiliary.C.ColumnSpanDimensionTheory
public import P.Auxiliary.S.SubmodulePresentationMatrices

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.FieldEstimates2
open AuxiliaryTheory MetricCone PrimeCoordinates

variable {A : ArithmeticModel} {k : ℕ}

theorem generated_support_intersection (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.Generated (jointVertexSub E s n e) :=
  ArithmeticModel.generated_iInf fun v => ArithmeticModel.generated_map _ (ArithmeticModel.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem sym_pow_matrix_mul_inv_eq_one (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    LocalModels.symPowMatrix g e * LocalModels.symPowMatrix g⁻¹ e = 1 := by
  rw [← LocalModels.symPowMatrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), LocalModels.symPowMatrix_one]

theorem sub_pow_le_support_of_le_steps (E : ArithmeticModel.IntegralSupportData A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : SubmoduleModel.Sub.pow (Fin e) U ≤ vertexSymPowSub E v a e := by
  rw [← SubmoduleModel.Sub.map_pow_of_mul_eq_one (sym_pow_matrix_mul_inv_eq_one (E.g v) (E.det v) e) U]
  refine SubmoduleModel.Sub.map_mono2 _ ?_
  rw [← LocalModels.LinearProducts.productSub_const]
  exact LocalModels.sigmaTensor_mono hU

theorem intMatrixCast_zsmul_one {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem one_le_height_of_totalRadius_pos (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.mappedLift ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.mappedLift ⟨0, hk⟩ i j).natAbs ≤ matrixHeight (E.mappedLift ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem one_le_sum_support_weights (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : IsCommonStepApproximation E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem dim_support_block_sum_le (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : IsCommonStepApproximation E s W) (n : ℤ) :
    FiniteRankModel.size2 (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1))
        (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteRankModel.size2 (W (n - 3)) := by
  have hStepLe : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [ArithmeticModel.blockSum2, FiniteRankModel.dim_sum, LocalModels.rank_sigmaTensor]
  have h1 := dim_intersection_le_mul_dim_shift E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), FiniteRankModel.size2 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), FiniteRankModel.size2 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => FiniteRankModel.dim_mono (hStepLe p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), FiniteRankModel.size2 (W (n - 3)) = (∑ v, s v : ℕ) * FiniteRankModel.size2 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem support_degree_increment_lower_bound (d : DegreeTheory A) (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) (n : ℤ) :
    d.deg (jointVertexSub E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (jointVertexSub E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have hBound := one_le_sum_support_weights hk E hW
  have hAux := one_le_height_of_totalRadius_pos hk E
  obtain ⟨embed, hinj, hN, hSpec⟩ := exists_step_transition_matrix hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with hDataZ
  have hAllMem : ∀ p : (Σ v, Fin (s v)), A.Generated ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have hBlockSumGen : A.Generated (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z) :=
    ArithmeticModel.generated_direct_sum (generated_support_intersection E s n _) (ArithmeticModel.generated_sigma_tensor2 hAllMem)
  have hSubPowGen : A.Generated (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← LocalModels.LinearProducts.productSub_const]
    exact ArithmeticModel.generated_sigma_tensor2 fun _ => hW.word _
  have hle : SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z := by
    rw [SubmoduleModel.Sub.pow_sum_eq_block_sum]
    refine SubmoduleModel.Sub.prod_mono2 (le_iInf fun v => sub_pow_le_support_of_le_steps E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← LocalModels.LinearProducts.productSub_const]
      refine LocalModels.sigmaTensor_mono fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : entriesBoundedBy (intMatrixCast ℚ embed) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := deg_sub_le_image_sub_of_injective d hBlockSumGen hSubPowGen hle embed hinj hN1 hN'
  rw [hSpec] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hDimCommutant : FiniteRankModel.size2 (ArithmeticModel.mapIntMatrix embed (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := exists_left_inverse_mul_scalar hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine ColumnSpan.dim_map_eq_of_left_inv (s := ((q : ℚ)⁻¹) • intMatrixCast ℚ s') ?_ _
    rw [Matrix.smul_mul, ← SubmodulePresentations.castMatrix_mul, hs', intMatrixCast_zsmul_one, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have hSubPowEq : ArithmeticModel.mapIntMatrix embed (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine FiniteRankModel.eq_of_le_of_dim_le (SubmoduleModel.Sub.map_pow_le _ _) ?_
    rw [hDimCommutant, FiniteRankModel.dim_pow, FiniteRankModel.dim_pow, hcard, Fintype.card_fin]
  have hDegSubPow : d.deg (ArithmeticModel.mapIntMatrix embed (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [hSubPowEq, ← LocalModels.LinearProducts.productSub_const, ← LocalModels.LinearProducts.productSub_const,
      d.deg_sigmaTensor fun _ => hW.word _, d.deg_sigmaTensor fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have hDegBlockSum : d.deg (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (jointVertexSub E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.blockSum _ _ (generated_support_intersection E s n _) (ArithmeticModel.generated_sigma_tensor2 hAllMem), d.deg_sigmaTensor hAllMem]
  have hDimBlockSumLe : FiniteRankModel.size2 (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteRankModel.size2 (W (n - 3)) := dim_support_block_sum_le hk E hW n
  have hDimSubPow : FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteRankModel.size2 (W (n + 2)) := by
    rw [FiniteRankModel.dim_pow, hcard]
  have hLogPowEq : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast hAux); linarith)
  have hΔ : 0 ≤ FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2)) :=
    sub_nonneg.2 (FiniteRankModel.dim_mono (hW.anti (by omega)))
  have hCardTermEst : 3 * sizeLogCost (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : sizeLogCost (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ sizeLogCost (12 * ∑ v, s v) :=
      sizeLogCost_mono (by omega)
    have h2 : sizeLogCost (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold sizeLogCost
      push_cast
      ring_nf
    linarith
  have hDimDiffEst : (FiniteRankModel.size2 (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z) -
      FiniteRankModel.size2 (SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) := by
    rw [hLogPowEq, hDimSubPow]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast hBound
    have hl : FiniteRankModel.size2 (ArithmeticModel.blockSum2 (jointVertexSub E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * FiniteRankModel.size2 (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast hBound
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg hLogTwoHNonneg hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg hLogTwoHNonneg hΔ]
  rw [hDegSubPow, hDegBlockSum] at hrel
  have hP := hDimDiffEst
  have hM := hCardTermEst
  linarith

end ZeroEstimates.FieldEstimates2
