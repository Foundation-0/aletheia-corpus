/- Reading edition
Computes the logarithmic integrals of a union of separated intervals and bounds the
squared distance between the associated scheme evaluation and combination tensor.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart3
import P.CoordinateModels.I.IntervalUnionFrameApproximation
import P.PrimeCoordinates.Z.ZilberPinkGeodesicRowInterpolation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels MetricCone PrimeCoordinates

private def ofSharedIntervalData2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {n : ℕ} {η l : ℝ}
    (T : IntervalDimensionModel D n η l) (h : PrimeCoordinates.WindowParameterBounds p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  generator_zero_level E _ := T.generator_zero_level E
  up_symmetric := T.up_symmetric
  G_le_self j hj := T.generator_mono j j le_rfl hj
  G_neg_eq j hj E hE := by simpa using T.generator_unit_invariant j hj (-1) E hE
  G_eq_of_congr j hj E E' _ _ := T.G_eq_of_congr j hj E E'
  generator_mono := T.generator_le_smul_partition
  G_norm_sq_and_gaussian_moments j hj E hE := ⟨(T.gram_partition_generator j hj E hE).2, WeightedStepFiberCompatibility.hasGaussianMoments_growth_level T (by linarith [h.hScaledBound8]) hj hE⟩
  equivariant_polar_family_of_weights j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _ hα.1] using (T.mix_rows_admissible_and_bounds j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_family_le_of_le j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _ hα.1] using (T.mix_rows_admissible_and_bounds j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  growth_geodesic_moments_and_bounds _ hj _ hα _ hE := WeightedStepFiberCompatibility.growth_geodesic_moments_and_bounds T hj h hα hE
  q_equivariant := T.q_equivariant
  q_le_integrated_column_dimension := T.q_le_integrated_column_dimension
  q_norm_le := T.q_norm_le
  prepend_digit_symmetric := T.prepend_digit_symmetric
  stage_identity := T.prepend_digit_le_partition
  f_norm_sq_eq := T.f_norm_sq_eq
  q_join_G_gaussian_moments j hj E₁ E₂ hE := (T.gaussian_moments_and_box j hj 1 le_rfl E₁ E₂ hE).2.2.2
  box_line_eq_of_sub_dvd_by_prime2 j hj _ _ _ _ hE hs := WeightedStepFiberCompatibility.PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (y := LevelFunction.mul (upperThreshold η l) (T.G j)) (T.prime_shift_invariant j hj) hE hs
  three_sample_row_interpolation _ hj _ hr _ _ hE := WeightedStepFiberCompatibility.three_sample_row_interpolation T hj hE h.hScaledBound8 hr
  scaled_q_bounds j hj ρ hρ E hE := ⟨(T.lift_projected_row_approximation j hj ρ hρ).1.outputNode E hE, (T.lift_projected_row_approximation j hj ρ hρ).2 E hE⟩
  stabilizerProj_eq_smul_f j hj ϱ hGammaLe10 E E' hE := by
    have line : PrimeCoordinates.linearCombo E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [PrimeCoordinates.linearCombo, Int.cast_natCast]
    exact line ▸ T.stabilizerProj_eq_smul_prepend_up2 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hGammaLe10) E E' hE
  row_interpolation_of_alpha_lower _ hj _ _ s _ _ _ hk hc hα hα₁ hE := WeightedStepFiberCompatibility.row_interpolation_of_alpha_lower T hj hE hk hc h hα hα₁ s
  q_row_interpolation_dist_le _ hj _ _ s _ _ hk hc hE := WeightedStepFiberCompatibility.q_row_interpolation_dist_le T hj hE hk hc s



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def intervalUnion (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, joinShiftedUnit η l

private theorem is_open_interval_union : IsOpen (intervalUnion η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem interval_union_subset_admissible_window (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) : intervalUnion η Λ ⊆ admissibleWindow p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem routing_scale_pos_of_nonempty (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero : Λ.Nonempty) : 0 < intervalFirstMomentSum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNonzero
  obtain ⟨-, hEtaPos, hEtaLt, hRoutingLower, -⟩ := h.par l hl
  have hLoPos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < upperWindow η l := by rw [lo, upperWindow]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem union_bound_of_dyadic_port_routing (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero : Λ.Nonempty) (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : withinBounds p (indicatorWeight (intervalUnion η Λ)) lam where
  pf := isWindowWeight_identityIndicator is_open_interval_union.measurableSet (interval_union_subset_admissible_window hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlMem, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlMem))
  pos := (routing_union_moments h hl).1 ▸ routing_scale_pos_of_nonempty h hNonzero

omit [NeZero p] in
private theorem interval_union_log_integrals (h : DigitCombination.SeparatedWindows p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) :
    logInner p (indicatorWeight (intervalUnion η Λ)) (indicatorWeight (intervalUnion η Λ)) = intervalFirstMomentSum η Λ ∧ logIntegral p (indicatorWeight (intervalUnion η Λ)) = intervalLengthSum η Λ :=
  ⟨(routing_union_moments h hl).1, (routing_union_moments h hl).2.1⟩

open Classical in
private theorem interval_union_scheme_dist_sq_le [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) (h : DigitCombination.SeparatedWindows p η Λ)
    (L : ∀ l : Λ, OrderedLevels D η l) (𝒥 : CombinationSystem W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight (intervalUnion η Λ)) lam) (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : Uniform2 (fun ω α => E α ω)) :
    dist (S.primePowerCombination (indicatorWeight (intervalUnion η Λ)) n E a) (GrowthScaleModels.schemeTensor 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * dyadicScale η)) := by
  obtain ⟨-, -, hLinkProp⟩ := routing_union_moments h hl
  have link : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (RowInterpolation.nondegenerate_reduce j.2 hE)).symm
  have steps : isWindowWeight p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) := isWindowWeight.sum2 fun l hl => (isWindowWeight_windowIndicator (hI l hl)).smul _
  rw [S.schemeTensor_eq_window_comb hI 𝒥 link hE a]
  exact (S.dist_sq_comb_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left hLinkProp (by positivity))

end Windows

open Classical in
theorem interval_combination_of_scheme : ReductionToCoreAuxiliaryEstimates := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := exists_dense_core (exists_ne_zero_and_ne_one p) W
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := c.W')
  obtain ⟨S⟩ := scheme_nonempty D hp
  have h : ∀ l ∈ Λ, PrimeCoordinates.WindowParameterBounds p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, OrderedLevels D η l := fun l => (exists_lp_isometry_of_opposite_pairs (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_model (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := exists_system_recovering_tower h hd T hp ⟨h0, h4⟩
  obtain ⟨hKBase, hK', e'⟩ := c.exists_pushforward_combination_family 𝒥 hK
  have hw : DigitCombination.SeparatedWindows p η Λ := ⟨h, hd⟩
  refine ⟨hKBase, ⟨hK', fun hNonzero hI lam hLam => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.size2 Unit, c.g, c.F, ofSharedIntervalData2 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.shiftIncrement (e l j E hE))⟩⟩
  have ok := union_bound_of_dyadic_port_routing hw hNonzero hI hLam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (intervalUnion η Λ) lam m is_open_interval_union (interval_union_subset_admissible_window hI) ok
  obtain ⟨hwFst, hwSnd⟩ := interval_union_log_integrals hw hLam
  have zeta := S.scheme_tensor_admissible (n := m + 1) ok.pf ok.le
  rw [hwFst, hwSnd] at zeta
  rw [hwFst] at hξ
  refine ⟨pushforwardFrame c (S.primePowerCombination (indicatorWeight (intervalUnion η Λ)) (m + 1)), ξ, frame_laws_pushforward c zeta, hξ, fun E a hE => ?_⟩
  have schemeTensor : GrowthScaleModels.schemeTensor hKBase E a = c.shiftIncrement (GrowthScaleModels.schemeTensor 𝒥 E a) := e' _ _
  rw [schemeTensor]
  exact (congrArg (· ^ 2) (c.isometry_pushforward.dist_eq _ _)).trans_le
    (interval_union_scheme_dist_sq_le S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hLam E a hE)

end ArithmeticCore.NumberFields
