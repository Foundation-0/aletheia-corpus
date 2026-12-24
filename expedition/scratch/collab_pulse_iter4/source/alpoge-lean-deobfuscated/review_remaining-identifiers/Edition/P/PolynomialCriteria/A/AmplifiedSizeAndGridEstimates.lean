/- Reading edition
Bounds the numbers of auxiliary indices and Witt coordinates, estimates elimination and
parameter grids, and constructs an amplified size satisfying explicit growth requirements.
-/

import P.PolynomialCriteria.P.PrimeSelectionGrowthAndGapParameters
import P.Arithmetic.C.CoordinateVanishingEstimateStatements
import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.S.StageSubmoduleDefinition
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas
import P.Arithmetic.W.WittEvaluationAndCoordinateWeights
import P.Arithmetic.R.RoundedTupleAndStageProductEstimates
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.Arithmetic.C.CoordinateRuleSystemWellFormedness
import P.Arithmetic.W.WeightFiltrationProductBounds
import P.Arithmetic.T.TupleCoordinateWeightUpperBound
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.Arithmetic.W.WittCoordinateCopyAndFrobeniusWeights
import P.Arithmetic.C.CoordinateVanishingRuleConstruction
import P.AdditionalResults.T.TowerBoundAbcStatementsPart2
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.Arithmetic.G.GeometricScaleEvaluation
import P.Arithmetic.S.ScaleEvaluationCompatibilitySpec
import P.Arithmetic.I.InfiniteDepthConstraintLatticeModel
import P.Arithmetic.C.CoordinateDepthBelowGlobalBound
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.M.MonomialSupportSubmoduleMembership
import P.Arithmetic.D.DegreeDependentCoefficientScaling
import P.Arithmetic.W.WittMatrixCoordinateSubstitution
import P.Arithmetic.H.HouseEstimatesForBezoutBounds
import P.Arithmetic.H.HouseEstimatesForCoordinatePolynomials
import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.M.MonomialBoundsAndIntegralNorms
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate
import P.Arithmetic.H.HeightNormFormulaDuplicate
import P.Arithmetic.I.IdealPowerfulPartDecomposition
import P.Arithmetic.L.LogNormProductLemmasDuplicate
import P.Arithmetic.A.AuxiliaryVariableDepth
import P.Arithmetic.A.AuxiliaryTensorPowerPolynomials
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.S.SevenSlotEmbeddingControl
import P.Arithmetic.A.AuxiliaryWittPairConstruction
import P.Arithmetic.F.FourVariableWittWeightBound
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership
import P.Arithmetic.I.IteratedWeightedNullMembership
import P.Arithmetic.S.StageDimensionAndScaleBounds
import P.Arithmetic.P.PlainLimitScaleComparison
import P.Arithmetic.C.CenteredCoordinateApproximationProof
import P.Arithmetic.C.CoordinateUpdateGramEstimates
import P.Arithmetic.S.ScalePrimeLimitDataBounds
import P.Arithmetic.P.PlainLimitErrorAssembly
import P.Arithmetic.F.FiberIdentityGramEstimate
import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.P.PowerFourGrowthOffsets
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Elimination.W.WittEliminationBoundsAndStatements
import P.Arithmetic.S.StageCountingPowerBounds

namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ConstantTuple2 ConstantTuple2.CoordinateVanishing
open ConstantTuple2.LawApproximation (quartic_sum_le_two_mul_add_two_pow_four geometric_factor_le_pow stage_growth_factor_self_le_pow)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem card_field_construction_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (AuxiliaryBounds ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_witt_coord_idx_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (CoordIndex (coordinateDepth ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, coordinateDepth ι κ φ n s l ≤ n := fun l => by unfold coordinateDepth; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : CoordIndex (coordinateDepth ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (card_field_construction_le hι hκ hφ ha))
end

theorem elimination_grid_bound_le_pow {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    PolynomialElimination.gridBound d n (depthScaleCeiling k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * depthScaleCeiling k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [auxScale_eq_mul_thetaDenom k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (geometric_factor_le_pow hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * depthScaleCeiling k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem grid_bound_le_pow {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    hRename2 d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : hRename2 d n k s ≤ recursiveBound (n * a) (depthScaleCeiling k s) :=
      recursive_bound_statement_holds.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * depthScaleCeiling k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (geometric_factor_le_pow (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [auxScale_eq_mul_thetaDenom k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (recursive_bound_statement_holds.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem log_grid_bound_mul_le_pow {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((hRename2 d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := grid_bound_le_pow (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (hRename2 d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((hRename2 d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem scale_bounds_of_power_size [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (hnNonneg : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : Size2.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hWeightLe22 : gridIndexBound ι n s k ≤ PolynomialElimination.gridBound (Fintype.card ι) n (depthScaleCeiling k s)) :
        ScaleBounds3 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := quartic_sum_le_two_mul_add_two_pow_four k
  have hX := geometric_factor_le_pow (s := s) hk le_rfl
  have hg := hWeightLe22.trans (elimination_grid_bound_le_pow hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hnNonneg
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hWeightLe22
  generalize n + (4 * s + 15) * n = G at hg hw
  have hLeMul : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ Size2.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : gridIndexBound ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hConstPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (two_le_thetaDenom k s hk))
  have hFourMulLe := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, theta_pos2 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ errorThreshold2 k s / 2 := by
      rw [theta_eq_inv_nat k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hConstPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hFourMulLe
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_witt_coord_idx_le (s := s) hι hκ hφ ha hnNonneg)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (stage_growth_factor_self_le_pow hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [theta_eq_inv_nat k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hConstPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ Size2.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hFourMulLe.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hSizeAux := log_grid_bound_mul_le_pow           (n := n) hk hs hι
    have heq : hEvalAux7 k / k * (Size2.sz k : ℝ) = (Size2.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold hEvalAux7; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ Size2.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        Size2.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (gridIndexBound ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def amplificationSize2 (a s n : ℕ) : Size2 where
  sz := amplificationFactor a s n
  hundred_le_lam k := by
    have h : (2 * k + 2) ^ 8 ≤ amplificationFactor a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  exists_bounded_coeffs_det_ne_zero d n M := min (PolynomialElimination.gridBound d n M) (dimensionDepthBound d n M)
  hLe14 _ _ _ := min_le_right _ _

end ArithmeticCore.AbcCriteria
