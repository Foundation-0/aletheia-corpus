/- Reading edition
Derive bounds for linear forms, simultaneous approximation and polynomial
roots from quantitative subspace estimates. Use zero-sum estimates to treat
abc, exponential recurrences and weighted sums, tracking computability.
-/

module
public import P.Roth.L.LinearFormLowerBoundInduction
public import P.Roth.S.SimultaneousApproximationBoundAssembly
public import P.Roth.P.PolynomialApproximationBoundAssembly
public import P.Roth.E.ExplicitConstantBoundReductions
public import P.Roth.R.RadicalExponentCorollary
public import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
public import P.Roth.C.ComputabilityOfDerivedBounds
public import P.Roth.E.ExplicitKappa40Constant
public import P.Roth.E.EmbeddingNormHeightLowerBound
public import P.Roth.I.IntegerLinearCombinationHeight
public import P.Roth.L.LinearRelationHeightReduction
public import P.Roth.C.CoordinateFormReplacementBounds
public import P.Roth.B.BasicHeightLowerBounds
public import P.Roth.A.ApproximationFormProductIdentity
public import P.Roth.R.RoundedApproximationVectorSize
public import P.Roth.R.RoundedCoordinateErrorLowerBound
public import P.Roth.R.RoundedVectorIntegerRelationBound
public import P.Roth.H.HeightOfPowerVectors
public import P.Roth.P.PolynomialEvaluationAsPowerSum
public import P.Roth.E.EmbeddingNormHeightBound
public import P.Roth.H.HeightsAfterPrependingOne
public import P.Roth.Z.ZeroSumLocalFormSelection
public import P.Roth.Z.ZeroSumTailHeightComparison
public import P.Roth.C.CoordinateSumFormHeightFormula
public import P.Roth.V.VanishingPowerSumRatioHeight
public import P.Roth.N.NormalHeightFromScaledBound
public import P.Roth.M.MahlerMeasureCoefficientBounds
public import P.Roth.M.MahlerMeasureNearRootEstimate
public import P.Roth.M.MahlerMeasureRootSeparation
public import P.Roth.R.RecursiveMaximumBoundComputability
public import P.Roth.C.ComputableParameterBoundTransfer
public import P.Roth.M.MaxConstantComputability
public import P.Roth.M.MinimalVanishingSubsum
public import P.Roth.S.ScalarHeightsAndFinitePlaceSupport
public import P.Roth.E.ExplicitHeightGapForNontorsionElements
public import P.Roth.I.IntegerEvaluationHeightBound
public import P.Roth.S.SingleCoordinateHeightBound
public import P.Roth.L.LogarithmicSelfBoundInversion
public import P.Roth.A.AffineHeightCoordinateProducts
public import P.Roth.F.FourTermRadicalExponentObstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem recursive_bound_of_quantitative {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) : UniformCountingBounds (linearFormRecursiveBound A) :=
  linear_form_lower_bound_all_dims hQ exp_neg_degree_mul_height_le_norm form_height_int_linear_comb_le reduce_linear_form_of_int_relation
    coordinate_replacement_bounds height_basic_bounds

theorem exists_recursive_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) : UniformCountingBoundExistence :=
  fun n d t => ⟨_, recursive_bound_of_quantitative hQ n d t⟩

theorem computable_recursive_bound (h : IntegerSubspaceGapEffective) : ComputableUniformCountingBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, recursive_max_bound_computable A hA, recursive_bound_of_quantitative hW⟩

theorem rounding_bound_of_quantitative {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) :
    SimultaneousProductBounds (simultaneousApproximationConstant A) :=
  approximation_bound_of_rounding hQ approximation_form_product rounded_vector_size_le rounded_coordinate_error_lower_bound
    rounded_vector_relation_bound height_basic_bounds

theorem exists_rounding_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) : SimultaneousProductBoundExistence :=
  fun n d t => ⟨_, rounding_bound_of_quantitative hQ n d t⟩

theorem computable_rounding_bound (h : IntegerSubspaceGapEffective) : ComputableSimultaneousProductBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_ternary_of_quaternary A hA, rounding_bound_of_quantitative hW⟩

theorem polynomial_bound_of_quantitative {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) :
    RootApproximationBounds (rootApproximationConstant (linearFormRecursiveBound A)) :=
  polynomial_bound_of_mahler_estimates (recursive_bound_of_quantitative hQ) power_vector_height_bound aeval_eq_sum_embedded_powers
    mahler_measure_coeff_bounds norm_aeval_le_dist_mul_mahler max_one_norm_le_exp_height
    root_separation_mahler_measure height_basic_bounds

theorem exists_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) : RootApproximationBoundExistence :=
  fun k d t => ⟨_, polynomial_bound_of_quantitative hQ k d t⟩

theorem computable_polynomial_bound (h : IntegerSubspaceGapEffective) : ComputableRootApproximationBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_param_ternary_bound _ (recursive_max_bound_computable A hA), polynomial_bound_of_quantitative hW⟩

theorem explicit_constant_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) :
    UniformZeroSumRadicalBound (kappa40_2 A) :=
  uniform_zero_sum_radical_bound_of_proximity hS zero_sum_frame_proximity_bound zero_sum_tail_height_bounds sum_coordinate_forms_discriminant_identity
    list_height_and_log_bounds

theorem unit_equation_bound_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hU : UnitEquationHeightRadicalReduction) (h1 : SingleTermUnitEquationHeightBound) : UnitEquationHeightBounds (unitEquationBoundConstant (kappa40_2 A)) :=
  binary_bound_of_explicit_constant (explicit_constant_of_subspace hS) hU h1 height_basic_bounds
    list_height_and_log_bounds

theorem exists_unit_equation_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hU : UnitEquationHeightRadicalReduction) (h1 : SingleTermUnitEquationHeightBound) : UnitEquationBoundExistence :=
  fun n d => ⟨_, unit_equation_bound_of_subspace hS hU h1 n d⟩

theorem computable_unit_equation_bound (h : ComputableZeroSumProximityBound) (hU : UnitEquationHeightRadicalReduction) (h1 : SingleTermUnitEquationHeightBound) :
    ComputableUnitEquationHeightBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_binary_and_unary_bounds _ (computable_derived_ternary_bound A hA)).1, unit_equation_bound_of_subspace hW hU h1⟩

theorem abc_bound_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hDataZ : PrimitiveIntegerHeightRadicalBounds) (h2 : PrimitivePairAndDiscriminantFacts) : ZeroSumRadicalBounds (integerRadicalBoundConstant (kappa40_2 A)) :=
  unary_bound_of_explicit_constant (explicit_constant_of_subspace hS) hDataZ h2

theorem exists_abc_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hDataZ : PrimitiveIntegerHeightRadicalBounds) (h2 : PrimitivePairAndDiscriminantFacts) : ZeroSumRadicalBoundExistence :=
  fun n => ⟨_, abc_bound_of_subspace hS hDataZ h2 n⟩

theorem computable_abc_bound2 (h : ComputableZeroSumProximityBound) (hDataZ : PrimitiveIntegerHeightRadicalBounds) (h2 : PrimitivePairAndDiscriminantFacts) :
    ComputableZeroSumRadicalBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_binary_and_unary_bounds _ (computable_derived_ternary_bound A hA)).2, abc_bound_of_subspace hW hDataZ h2⟩

theorem nterm_abc_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hDataZ : PrimitiveIntegerHeightRadicalBounds) (h2 : PrimitivePairAndDiscriminantFacts) (n t : ℕ) (hn : 2 ≤ n) :
    ArithmeticResults.NTermAbcBound (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40_2 A n 1 t)) :=
  radical_estimate_of_explicit_constant (explicit_constant_of_subspace hS) hDataZ h2 n t hn

theorem four_term_exponent_lower : FourTermExponentLowerBound := four_term_bound_fails_below_three

theorem recurrence_bound_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant (kappa40_2 A) heightGapDenominator) :=
  rec_bound_of_power_sum_estimates (vanishing_power_sum_ratio_height (explicit_constant_of_subspace hS)
      exists_minimal_vanishing_subsum2 scalar_height_and_support_bounds) height_gap_of_not_root_of_unity
    polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log height_basic_bounds

theorem exists_recurrence_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) : ExponentialZeroBoundExistence :=
  fun n e d => ⟨_, recurrence_bound_of_subspace hS n e d⟩

private theorem pow_eq_nat_rec (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computable_nat_pow2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have hMulComp : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) hMulComp.to₂).of_eq fun a => (pow_eq_nat_rec (f a) (g a)).symm

theorem dimBound_computable : Computable heightGapDenominator := by
  have hPowComp : Computable fun d : ℕ => 6 ^ d := computable_nat_pow2 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hPowComp) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computable_nat_pow2 hb Primrec.succ.to_comp
  have hc : Computable powerCountThreshold :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem computable_recurrence_bound (h : ComputableZeroSumProximityBound) : ComputableExponentialZeroBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, rec_bound_computable2 _ heightGapDenominator (computable_derived_ternary_bound A hA) dimBound_computable,
    recurrence_bound_of_subspace hW⟩

theorem weighted_zero_sum_height_bound_of_subspace {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) :
    WeightedZeroSumHeightBounds (dimensionShiftedConstant (kappa40_2 A)) :=
  normal_height_bound_of_scaled_bound (explicit_constant_of_subspace hS) affine_height_coordwise_mul_bound height_basic_bounds

theorem exists_weighted_zero_sum_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) : WeightedZeroSumBoundExistence :=
  fun n d t hn => ⟨_, weighted_zero_sum_height_bound_of_subspace hS n d t hn⟩

theorem computable_weighted_zero_sum_bound (h : ComputableZeroSumProximityBound) : ComputableWeightedZeroSumBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact computable_bound_of_zero_sum_radical ⟨_, computable_derived_ternary_bound A hA, explicit_constant_of_subspace hW⟩
    affine_height_coordwise_mul_bound height_basic_bounds

end ArithmeticCore.Roth2.Subspace2
