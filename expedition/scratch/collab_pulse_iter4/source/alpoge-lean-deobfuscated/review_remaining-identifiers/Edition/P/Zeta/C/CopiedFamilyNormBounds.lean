/- Reading edition
Collects square-root inequalities, card bounds for marked monodromy data, and the
stacked-norm energy approximation, then combines them to bound the norm of each copied
family member by an energy and error term.
-/

module

public import P.Zeta.C.CopiedLiftConeInput
public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.S.ShearedStackApproximation
public import P.Zeta.S.ShearApproximationStability
public import P.Zeta.S.SplitBoxIndependenceAndNormComparison
public import P.Zeta.C.CarryBitsAndShearAdditivity
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.C.ChartLiftStackAuxiliaryLemmas
public import P.Zeta.I.IndependentSumGram
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.G.GenericFiberLimitsAndJetPairings
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.CopyNormBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.WeightedStepFiberCompatibility

theorem le_sqrt_sq_self (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem le_sqrt_add_of_sq_le {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := le_sqrt_sq_self z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrt_le_add_of_le_sq_add_sq {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem norm_le_norm_add_dist2 {w : ZeroEstimates.Setup2} (x y : w.A.M.F) : norm2 x ≤ norm2 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem witt_filtered_shifted_mono_error {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R o o' : ℝ} (h : HasUniformBoundedApproximation y R o)
    (ho : o ≤ o') : HasUniformBoundedApproximation y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem stacked_norm_sq_near_energy {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {gradedData2 : σ → ℕ} [∀ α, NeZero (gradedData2 α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, CellStableFamily w sc (gradedData2 α) (p' α)}
    (hζ : ∀ α, CellApproximationBounds (ζ α)) {E : SampleDomain → ∀ α, ZMod (gradedData2 α)} (hE : Uniform2 E) :
    |norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y E) ^ 2 - ∑ α, crossEnergy sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (nondegenerate_family_iff (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ stabilizerSlice w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toStructuralData.fix _ (hDs.1 α), (ζ α).toStructuralData.mean _ (hDs.1 α)⟩
  have hZ2 : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y E) ^ 2 = ∑ α, norm2 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).norm_sq_eq_weighted_step_sum _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem scaled_modulus_le_two_mul {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.scaledModuli a q α ≤ 2 * q α := by
  unfold PairDecomposition.scaledModuli
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem two_card_planes_le_card {σ Pl Rest : Type} [Fintype σ] [Fintype Pl] (e : PairDecomposition Pl Rest σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem hundred_inv_sqrt_le_o1 {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTLarge : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hConstLeHundredPow : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) hTLarge (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  have hTPowLeO : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem varpi_le_two_sqrt_varpi {J ϖ : ℝ} (hIndexJ : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (hVarpiNonneg2 : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt hVarpiNonneg2
  have hs0 := Real.sqrt_nonneg ϖ
  have hSqrtAux2 : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrt_le_self_of_one_le2 {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem copied_family_norm_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl Rest : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε deltaR : ℝ} (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (hOneLeM2 : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : deltaR ≤ (sc.T)⁻¹)
    (s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε) (X₀ : SampleDomain → Box q) (hXZero2 : Uniform2 X₀) (vectors : Fin k → w.A.M.F)
    (hDistToScaled : ∀ v, dist (vectors v) (t • (e.transformedFamily2 (ν v) s.y).Y X₀) ≤ t * (o + 3 * deltaR) + 4) (v : Fin k) :
    norm2 (vectors v) ≤ t * (Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : PrimePowerApproximation.isAdmissible2 sc := hH.prime_power_scale_of_bounds
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTPos : (0 : ℝ) < t := by linarith
  have hOneLeSqrtCard : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hOneLeM2
  have hSqrtCardSq : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with hSqrtAux2
  have hSTwoNonneg : 0 ≤ s2 := by positivity
  have hSTwoSqEqInvT : s2 ^ 2 = sc.T⁻¹ := by
    rw [hSqrtAux2, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num [Real.rpow_neg_one]
  have hConstLeHundredPow : 100 * s2 ≤ o₁ sc := hundred_inv_sqrt_le_o1 hT
  have hOOneNonneg : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := three_hundred_mul_delta_le_o_one hT le_rfl
  have hInvSmallTLeInvT : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos4 ht
  have hTMulInv : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
  have hSqrtCardLe : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [two_card_planes_le_card e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have hEvalEq : IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f)) =
      ∑ α, crossEnergy sc.n ((scaledIndicatorWeights A f α).toBoundedStep h η) ((scaledIndicatorWeights A f α).toBoundedStep h η) := rfl
  have hStackNormLe : ∀ X : SampleDomain → Box q, Uniform2 X → norm2 ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y X) ≤
      Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (CopyNormBounds.stacked_norm_sq_near_energy s.good hX)).2
    apply CopyNormBounds.le_sqrt_add_of_sq_le (normOf_nonneg _) (by positivity)
    rw [mul_pow, hSqrtCardSq, hSTwoSqEqInvT, hEvalEq]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : Uniform2 fun o => e.shearMatrix (ν v) (X₀ o) := nondegenerate_comp_balanced (e.shear_matrix_balanced (ν v)) X₀ hXZero2
  have hNormLe : norm2 (partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have hLoc : Loc (fun o => e.shearCarryIndicator (ν v) (X₀ o)) := hXZero2.1.comp (e.shearCarryIndicator (ν v))
    have hsq := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hLoc
    have hNuNonneg : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have hNodeBound := e.entropy_carryBits_le hNuNonneg (hH.nodes v).2 hH.lowerBound7 X₀ hXZero2 hH.pairRatioLowerBound
    rw [← hH.hWidthSq] at hNodeBound
    have h0 := normOf_nonneg (partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.hVarpiNonneg, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact hNodeBound
  have hL : norm2 ((e.transformedFamily2 (ν v) s.y).Y X₀) ≤
      norm2 (s.y.Y fun o => e.shearMatrix (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change norm2 (s.y.Y (fun o => e.shearMatrix (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator (ν v) (X₀ o)) ≤ _
    refine (EventMeasure.norm_box_le_add _ _).trans ?_
    rw [normOf_smul]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := CopyNormBounds.norm_le_norm_add_dist2 (s.y.Y fun o => e.shearMatrix (ν v) (X₀ o))
    ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y fun o => e.shearMatrix (ν v) (X₀ o))
  have hSpec := s.controlled_approx_of_same_point _ hX'
  have hpi := hStackNormLe _ hX'
  have hz := CopyNormBounds.norm_le_norm_add_dist2 (vectors v) (t • (e.transformedFamily2 (ν v) s.y).Y X₀)
  rw [normOf_smul] at hz
  have hVertex := hDistToScaled v
  have hCopyNormNonneg := normOf_nonneg ((e.transformedFamily2 (ν v) s.y).Y X₀)
  have hbound : norm2 ((e.transformedFamily2 (ν v) s.y).Y X₀) ≤
      Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right hSqrtCardLe hH.hVarpiNonneg
    linarith
  have hSumLe : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * deltaR + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right hOOneNonneg hOneLeSqrtCard
    have hOLeS2 : o ≤ s2 := ho
    linarith
  have hVarpiSqrtNonneg : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.hVarpiNonneg (Real.sqrt_nonneg _)
  have hScaledBound := mul_le_mul_of_nonneg_left hbound hTPos.le
  have hScaledAux := mul_le_mul_of_nonneg_left hSumLe hTPos.le
  have hTMulNonneg : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg hTPos.le hVarpiSqrtNonneg
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, hTMulInv, mul_one]
  linarith only [hz, hVertex, hScaledBound, hScaledAux, hTMulNonneg, h4]


end ZetaTheory.WeightedStepFiberCompatibility.CopyNormBounds
