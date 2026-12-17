/- Reading edition
Analyzes boosted path configurations built from scaled canonical tensors, proving zero
auxiliary energy, nonvanishing pairings, eventually bounded radius, and Gaussian-type
lower and upper evaluation bounds along the hyperfilter.
-/

module

public import P.Auxiliary.S.SelectionConfigurationBoundsPart2
public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
import P.Auxiliary.G.GaussianBoostedConfigEstimatesPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open BoostedLimit

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε δ : ℝ}

private theorem scaled_threshold_score_zero (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ).basisPairingEval F = 0 := by
  rw [self_value_scale_eq_mul F hF hδ, boosted_config_eq_selection_up, self_value_up_eq_add]; ring

private theorem pair_ne_zero (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (CMFieldProperties2 I j)] {u : Compatibility (CMFieldProperties2 I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (pair2 s ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) u).T ≠ 0 :=
  insertion_pair_tensor_ne_zero ((canonicalConfig I j x).scale_transfer_props (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (exists_canonical_config_T_ne_zero x) hu s

private theorem boosted_pair_le (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (CMFieldProperties2 I j)] (s a : ℝ) :
    (pair2 s ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) ((canonicalConfig I j x).scale_transfer_props a)).eval3 F ≤
      (pair2 s (Compatibility.basis2 _) ((canonicalConfig I j x).scale_transfer_props a)).eval3 F := by
  have hu : ∃ ω, ((canonicalConfig I j x).scale_transfer_props a).T ω ≠ 0 := exists_canonical_config_T_ne_zero x
  have h := pair_value_le_base_add_self F s (pair_ne_zero F I x b ε δ Ξ j hu s) hu
    (pair_ne_zero F I x b ε δ Ξ j exists_identity_tensor_ne_zero 0)
  rwa [scaled_threshold_score_zero hF hδ, add_zero] at h

theorem scaled_threshold_score_zero_of_card (hF : F.PositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ).basisPairingEval F = 0 := scaled_threshold_score_zero hF hδ Ξ j

theorem eventually_threshold_radius_le (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (boostedConfig F I x b ε Ξ j).radius2 ≤ 2 + ε := by
  filter_upwards [(tendsto_scaled_canonical_radius_zero I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := CMFieldProperties2.nonempty_of_card_le2 hI
  exact (insertion_radius_le _ _ zero_le_one hε).trans (by linarith)

private theorem threshold_pair_score_le_scaled (hF : F.PositivelyHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (CMFieldProperties2 I j)] :
    (pair2 1 (boostedConfig F I x b ε Ξ j) (Compatibility.basis2 _)).eval3 F ≤
      (pair2 1 ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) (Compatibility.basis2 _)).eval3 F := by
  have hc := pair_value_convex_in_scale F (pair_ne_zero F I x b ε δ Ξ j exists_identity_tensor_ne_zero 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := pair_scale_value_eq_mul F hF 1 hδ.1.le (boostedConfig F I x b ε Ξ j) (Compatibility.basis2 _)
  have h0 := scaled_threshold_score_zero (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [Compatibility.basisPairingEval, scale_base_eq_base, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem eventually_gaussian_lower_bound (hF : F.PositivelyHomogeneous) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - gaussianTail (quantileNorm I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      p ≤ (pair2 1 ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) (Compatibility.basis2 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (WeightedTensor.ex_nonneg _ _ _)
  have hq : 0 < 1 - gaussianTail (quantileNorm I x) b := sub_pos.2 (gaussian_tail_prob_lt_one hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - gaussianTail (quantileNorm I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, hDivLtT, hTLtUpper⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at hDivLtT
  filter_upwards [eventually_boosted_pair_value_ge hF hx.1.1 hσ hWitness hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 hTLtUpper) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ hXiPos3
  filter_upwards [hXiPos3, eventually_nonempty_balanced_words I] with j hj hNonzero
  rw [ex_eq_exp_value F (pair_ne_zero F I x b ε δ Ξ j exists_identity_tensor_ne_zero 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (threshold_pair_score_le_scaled hF hδ))

private theorem eventually_threshold_pair_score_le (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (pair2 δ ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) ((canonicalConfig I j x).scale_transfer_props y)).eval3 F ≤ m := by
  obtain ⟨C, hC⟩ := exists_boosted_scaled_value_upper_bound (b := b) hF hx hσ hWitness hε
  set η := (m - y * b) / 2 with hη
  have hEtaPos : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have hEventually := (tendsto_scaled_pair_value_gaussian (I := I) hF hx hWitness hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * quantileNorm I x ^ 2 / 2) < η by simpa using hEtaPos))
  filter_upwards [hC, hg.eventually_lt_const hEtaPos, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ hXiPos3 hXiBound hXiPos hXiNeZero2
  filter_upwards [hXiPos3, hEventually, eventually_nonempty_balanced_words I] with j hj hl hNonzero
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have hThetaLeOne : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 hXiPos)
  have hThetaNonneg : 0 ≤ θ := by positivity
  have hc := pair_value_convex_in_scale F (pair_ne_zero F I x b ε δ Ξ j (exists_canonical_config_T_ne_zero x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨hThetaNonneg, hThetaLeOne⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := pair_scale_value_eq_mul F hF 1 hδ.le (boostedConfig F I x b ε Ξ j) ((canonicalConfig I j x).scale_transfer_props (ε * Ξ))
  rw [mul_one, scale_scale] at hs
  have h0 : _ ≤ η := (boosted_pair_le hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg hThetaNonneg hEtaPos.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hThetaLeOne))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) hThetaNonneg)
    _ ≤ m := by rw [hk]; linarith

theorem eventually_threshold_pair_ex_le (hF : F.PositivelyHomogeneous) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (pair2 1 ((boostedConfig F I x b ε Ξ j).scale_transfer_props δ) (canonicalConfig I j (shift3 x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hMLtLogP⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * quantileNorm I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using hMLtLogP
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, hThetaBound, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * quantileNorm I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * quantileNorm I x ^ 2 / 2) = y ^ 2 * quantileNorm I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [eventually_threshold_pair_score_le hF hx.1.1 hσ hWitness hε hδ.1 hy0 hm1] with Ξ hXiPos3
  filter_upwards [hXiPos3, (tendsto_scaled_pair_value_gaussian hF hx.1.1 hWitness hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), eventually_nonempty_balanced_words I] with j hj hK hNonzero
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := pair_value_convex_in_scale F (pair_ne_zero F I x b ε δ Ξ j (exists_canonical_config_T_ne_zero x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have hThetaMulDiv : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination hThetaMulDiv,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (boosted_pair_le hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (WeightedTensor.Reaches.ex_le F (pair_mono (Compatibility.Reaches.refl2 _) (approx_scaled_path_eqv hx.1.1 hy0).1) one_pos).trans ?_
  rw [ex_eq_exp_value F (pair_ne_zero F I x b ε δ Ξ j (u := (canonicalConfig I j x).scale_transfer_props y) (exists_canonical_config_T_ne_zero x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans hThetaBound.le))

end AuxiliaryTheory.PlanarValuation
