/- Reading edition
Proves extremality for profiles taking geometric values, constructs extremal witnesses by
rounding, and expresses squared norms through integrals of rounding errors.
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
public import P.PrimeCoordinates.E.ExtremalPairOrderAndStarDecomposition
import P.PrimeCoordinates.F.FiltrationPairingAndLimitLaws
import P.PrimeCoordinates.B.BoundedProfileGeometricRounding
import P.PrimeCoordinates.E.EquivariantFiltrationPairCoordinates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace ProfileRealization
open EquivariantFiltrationPair FiltrationIntegration
variable [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
include hM
private theorem is_extremal_on_weight_level_subset (γ : GaloisWeightFamily) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.weightLevelSet n) : (B.weight3 (γ.on hA)).IsExtremal := by
  refine ((B.indicatorProfile A _ fun _ => rfl).smul_zpow_p hM n).congr hM
    (eqv_symm (B.realize_smul_on_interval (γ := (GaloisWeightFamily.id2 (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem isExtremal_on_levelSet_union (γ : GaloisWeightFamily) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.weightLevelSet n)) : (B.weight3 (γ.on hs)).IsExtremal := by
  induction s using Finset.induction_on with
  | empty =>
    refine (extremal_zero_smul hM (B.weight3 γ)).congr hM (eqv_symm (B.realize_smul_on_interval fun μ _ => ?_))
    simp [GaloisWeightFamily.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.measurableSet_weight_level n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.weightLevelSet n ∩ ⋃ m ∈ s, γ.weightLevelSet m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := GaloisWeightFamily.one_lt_prime_cast2 (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => IsExtremal.sum2 hM (B.realize_add_on_interval (γ := γ.on (γ.measurableSet_weight_level n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (is_extremal_on_weight_level_subset hM B γ _ subset_rfl) (ih _)
    rw [B.inner_eq_integral_mul, ← integral_zero ℝ ℝ]
    refine B.integral_congr_on_interval fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.weightLevelSet n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem tagged_matrix_limit_of_eventual_cover (γ : GaloisWeightFamily) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    HasTaggedMatrixLimit (fun n => B.weight3 (γ.on (hA n))) (B.weight3 γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.ae_mem_interval.mono fun μ hμ => ?_)
    (B.ae_mem_interval.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.dist_sq_eq_integral_shiftOverlap (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.dist_sq_eq_integral_shiftOverlap (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | homogeneousEvaluation
    · simp [GaloisWeightFamily.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (homogeneousEvaluation.mono fun n hn => by simp [GaloisWeightFamily.on, hn])
theorem is_extremal_of_geometric_values (γ : GaloisWeightFamily)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.weight3 γ).IsExtremal := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.measurableSet_weight_level n
  have hl := tagged_matrix_limit_of_eventual_cover B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact IsExtremal.of_tendsto hM (fun N => isExtremal_on_levelSet_union hM B γ _ _) hl.1 hl.2
theorem is_extremal_rounded_profile (γ : GaloisWeightFamily) : (B.weight3 γ.roundedProfile).IsExtremal :=
  is_extremal_of_geometric_values hM B γ.roundedProfile fun _ => γ.rounded_eq_zero_or_geometric
theorem star_eq_rounding_error_coordinate (γ : GaloisWeightFamily) (s) :
    (B.weight3 γ).star 1 (embed2 p s) = (B.weight3 ((γ.extendedProfile3.add γ.roundingDeficit).smul 2)).coordinateSetoid s := by
  have le : ∀ {δ δ' : GaloisWeightFamily} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.weight3 δ) (c • B.weight3 δ') := fun {δ δ' c} h =>
    (B.realize_le_of_le_on_interval (γ' := δ'.smul c) h).congr (eqv_refl _) (B.realize_smul_on_interval fun _ _ => rfl)
  rw [(B.realize_add_on_interval (γ := γ.roundingDeficit.smul 2) (γ' := γ.extendedProfile3.smul 2) (sumProfile2 := (γ.extendedProfile3.add γ.roundingDeficit).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).coordinateSetoid s]
  refine star_eq_add_of_orthogonal_certificates hM (is_extremal_rounded_profile hM B γ) (B.realize_le_of_le_on_interval fun _ => γ.le_rounded_profile)
    (le fun _ => γ.eventually_ceil_mul_lambda_le) (le fun _ => γ.twice_deficit_le_mul_rounded) (le fun μ _ => γ.twice_excess_le_mul_rounded μ)
    (B.realizations_compatible _ _) ?_ (sum_certificate_congr_eqv (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (eqv_refl _) (eqv_refl _))
    (sum_certificate_congr_eqv (B.realize_add_on_interval (γ := γ.roundedProfile.smul 2) (γ' := γ.roundingDeficit.smul 2)
      (sumProfile2 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.extendedProfile3.smul 2)) fun _ => γ.rounding_balance_identity)
      (B.smul _ _ _ fun _ => rfl) (eqv_refl _) (eqv_refl _)) s
  rw [B.inner_eq_integral_mul, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.roundingDeficit.1 μ : ℝ≥0) : ℝ) * ((2 * γ.extendedProfile3.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.rounding_deficit_mul_excess_eq_zero, mul_zero, NNReal.coe_zero]
theorem S_sq_eq_rounding_error_integral (γ : GaloisWeightFamily) : (B.weight3 γ).S ^ 2 = γ.roundingErrorIntegral B.m := by
  rw [EquivariantFiltrationPair.S, show (OnePoint.infty : OnePoint K) = embed2 p OnePoint.infty by simp [embed2],
    star_eq_rounding_error_coordinate hM B, norm_coordinate_sq_eq_half, ← pairing_self, B.inner_eq_integral_mul, GaloisWeightFamily.roundingErrorIntegral, ← integral_div]
  refine B.integral_congr_on_interval fun μ hμ => ?_
  dsimp only [GaloisWeightFamily.smul, GaloisWeightFamily.add]
  push_cast
  linear_combination 2 * γ.rounding_excess_add_deficit_sq hμ
private theorem extremal_witness_of_sq_error_eq {γ δ : GaloisWeightFamily} (hδ : (B.weight3 δ).IsExtremal) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - GaloisWeightFamily.geometricCeil p (γ.1 μ) μ) ^ 2) :
    IsExtremalWitness (B.weight3 γ) (B.weight3 δ) := by
  refine ⟨B.realizations_compatible γ δ, hδ, (sq_eq_sq₀ (normOf_nonneg _) dist_nonneg).1 ?_⟩
  have hx : γ.roundingErrorIntegral B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [GaloisWeightFamily.roundingErrorIntegral, ← integral_div]
    exact B.integral_congr_on_interval fun μ hμ => by rw [← h μ hμ]; ring
  change (B.weight3 γ).S ^ 2 = scaledInftyDist (B.weight3 γ) (B.weight3 δ) ^ 2
  rw [S_sq_eq_rounding_error_integral hM B, hx, B.integral_scaled_sub_sq_eq, scaled_coordinate_dist_sq (B.realizations_compatible γ δ), ← pairing_self, ← pairing_self]
  ring
theorem rounded_profile_extremal_witness (γ : GaloisWeightFamily) : IsExtremalWitness (B.weight3 γ) (B.weight3 γ.roundedProfile) :=
  extremal_witness_of_sq_error_eq hM B (is_extremal_rounded_profile hM B γ) fun μ hμ => by rw [γ.coe_rounded_profile hμ]
set_option linter.unusedSectionVars false in
theorem rounding_difference_norm_sq (γ : GaloisWeightFamily) (i) : norm2 (B.level2 γ.extendedProfile3 γ.roundingDeficit i) ^ 2 = γ.roundingErrorIntegral B.m / 2 := by
  rw [B.profile_difference_norm_sq_eq, GaloisWeightFamily.roundingErrorIntegral, ← integral_div]
  exact B.integral_congr_on_interval fun μ hμ => by rw [← γ.rounding_deficit_sub_excess hμ]; ring
theorem rounded_const_extremal_witness {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    IsExtremalWitness (B.weight3 (GaloisWeightFamily.const l).roundedProfile) (B.weight3 (GaloisWeightFamily.const l').roundedProfile) := by
  refine extremal_witness_of_sq_error_eq hM B (is_extremal_rounded_profile hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [GaloisWeightFamily.coe_rounded_profile _ hμ, GaloisWeightFamily.coe_rounded_profile _ hμ]
  dsimp only [GaloisWeightFamily.const]
  rw [GaloisWeightFamily.geometricCeil_idempotent hl hμ0]
  rcases GaloisWeightFamily.geometricCeil_eq_or_mul (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem star_infty_norm_sq_eq_log_integral (l : ℝ≥0) (hl : 0 < l) : norm2 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_eq_smul_star_one hM X l, ← (B.realize_const_eqv_smul l).star hM]
  change (B.weight3 (GaloisWeightFamily.const l)).S ^ 2 = _
  rw [S_sq_eq_rounding_error_integral hM B, GaloisWeightFamily.roundingErrorIntegral]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [GaloisWeightFamily.const]; rw [GaloisWeightFamily.geometricCeil, ite_eq_right (by exact_mod_cast hl.ne')])
end ProfileRealization
end AuxiliaryTheory.PrimeCoordinates
