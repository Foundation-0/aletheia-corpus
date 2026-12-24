/- Reading edition
Defines Gaussian exponents and discriminant counts, proves their asymptotics, and combines
stacked and paired configuration estimates into eventual upper and lower bounds along an
ultrafilter for boosted configurations.
-/

module

public import P.Auxiliary.S.SelectionConfigurationBoundsPart2
public import P.Auxiliary.C.CanonicalConfigGaussianLimitsPart3
public import P.Auxiliary.G.GaussianExponentialMaxIntegralsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

section scaledGermValuation
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : Compatibility A} (n : ℕ) {h : ℝ}

theorem stack_value_sub_log_le_selection_value (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (stackedSystem (1 + h) c n).eval3 F - (1 + h + 7 * c.radius2) * Real.log (n + 1) -
      n * (pair2 (1 + h) (Compatibility.basis2 A) c).eval3 F ≤
    (pair2 1 ((selectionConfig c n 1 h).up (-(selectionConfig c n 1 h).basisPairingEval F)) (Compatibility.basis2 A)).eval3 F := by
  have h1 := stacked_pair_le_insertion_pair F c n zero_le_one hh hc le_rfl
  have h2 := insertion_value_le F c n zero_le_one hh hc
  rw [pair_up_value_eq_add, stackedSystem]
  linarith

theorem selection_scaled_value_le_stack_bound (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (pair2 1 ((selectionConfig c n 1 h).up (-(selectionConfig c n 1 h).basisPairingEval F)) (c.scale_transfer_props (h / (1 + h)))).eval3 F ≤
      (n + h / (1 + h)) * (pair2 (1 + h) (Compatibility.basis2 A) c).eval3 F +
      (pair2 (1 + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F / (1 + h) - (stackedSystem (1 + h) c n).eval3 F +
      (1 + 7 * (1 + h / (1 + h)) * c.radius2) * Real.log (n + 1) := by
  have hp : ∃ ω, (Compatibility.basis2 A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [Compatibility.basis2] at this
      exact one_ne_zero this⟩
  have h1 := stacked_pair_le_insertion_pair F c n zero_le_one hh hc le_rfl
  have h2 := pair_value_le_base_add_self F 1 (insertion_pair_tensor_ne_zero c n (δ := 1) (h := h) hc hp 1) hp
    (insertion_pair_tensor_ne_zero c n hc hp 0)
  have h3 := insertion_scaled_pair_le F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((pair2 (1 + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F) (1 + h)
  rw [e] at h3 e2
  rw [pair_base_base_value_zero F zero_le_one] at h2
  rw [pair_up_value_eq_add, stackedSystem]
  linarith
end scaledGermValuation

def gaussianExponent (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def gaussianExpDivFloor (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (gaussianExponent σ b Ξ) / Ξ⌋₊

theorem gaussian_exponent_tendsto_atTop {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (gaussianExponent σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [gaussianExponent]; ring

theorem count_succ_div_exp_tendsto_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((gaussianExpDivFloor σ b Ξ : ℝ) + 1) / Real.exp (gaussianExponent σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (gaussianExponent σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (gaussian_exponent_tendsto_atTop hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (gaussianExponent σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (gaussianExponent σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem exponent_sub_log_le_log_count (σ b : ℝ) {Ξ : ℕ} (hXiPos3 : 0 < Ξ) :
    gaussianExponent σ b Ξ - Real.log Ξ ≤ Real.log (gaussianExpDivFloor σ b Ξ + 1) := by
  have hXiCastPos : (0 : ℝ) < Ξ := Nat.cast_pos.2 hXiPos3
  rw [← Real.log_exp (gaussianExponent σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' hXiCastPos.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) hXiCastPos) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε : ℝ}

abbrev scaledCanonicalConfig (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (ε : ℝ) (Ξ j : ℕ) : Compatibility (CMFieldProperties2 I j) :=
  (canonicalConfig I j x).scale_transfer_props ((1 + ε) * Ξ)

theorem boosted_config_eq_selection_up (Ξ j : ℕ) :
    boostedConfig F I x b ε Ξ j = (selectionConfig (scaledCanonicalConfig I x ε Ξ j) (gaussianExpDivFloor (quantileNorm I x) b Ξ) 1 ε).up
      (-(selectionConfig (scaledCanonicalConfig I x ε Ξ j) (gaussianExpDivFloor (quantileNorm I x) b Ξ) 1 ε).basisPairingEval F) := by
  rw [boostedConfig, scaledCanonicalConfig, mul_comm (1 + ε)]; rfl

theorem scaled_config_radius_tendsto_zero (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (scaledCanonicalConfig I x ε Ξ j).radius2) hyperUltrafilter (𝓝 0) :=
  (tendsto_scaled_canonical_radius_zero I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hσ : 0 < quantileNorm I x) (hWitness : GaussianMomentLimits F I x) (hε : 0 < ε)
include hF hx hσ hWitness hε

theorem eventually_stack_value_lower_bound {ϑ : ℝ} (h0 : 0 < ϑ) (hTheta13 : ϑ < 1 - gaussianTail (quantileNorm I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (1 + ε) * (Real.log (gaussianExpDivFloor (quantileNorm I x) b Ξ + 1) +
        gaussianExpDivFloor (quantileNorm I x) b Ξ * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) + Real.log ϑ) ≤
        (stackedSystem (1 + ε) (scaledCanonicalConfig I x ε Ξ j) (gaussianExpDivFloor (quantileNorm I x) b Ξ)).eval3 F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := count_succ_div_exp_tendsto_zero hσ b
  filter_upwards [((tendsto_gaussian_exp_max_sub_exp _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [gaussianExponent] at h1 h2
  set ν := gaussianExpDivFloor (quantileNorm I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * quantileNorm I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * quantileNorm I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have hExpPos := Real.exp_pos (Ξ ^ 2 * quantileNorm I x ^ 2 / 2 - Ξ * b)
  have hRatioNonneg : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * quantileNorm I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := exists_stack_limit_inequality F hyperUltrafilter (eventually_nonempty_balanced_words I) hl (scaled_config_radius_tendsto_zero hε.le Ξ)
    (tendsto_scaled_pair_ex_gaussian hF hx hWitness hl (Nat.cast_nonneg Ξ))
    (tendsto_bool_shift_ex_gaussian hF hx hWitness hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := stack_limit_lower_bound_of_ineq (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one hExpPos] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have hJPos := (mul_pos hpos h0).trans hj
  have hT : (stackedSystem (1 + ε) (scaledCanonicalConfig I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [WeightedTensor.ex, e] at hJPos
  rw [ex_eq_exp_value F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem eventually_boosted_pair_value_ge {ϑ m : ℝ} (h0 : 0 < ϑ) (hTheta13 : ϑ < 1 - gaussianTail (quantileNorm I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      m ≤ (pair2 1 (boostedConfig F I x b ε Ξ j) (Compatibility.basis2 _)).eval3 F := by
  filter_upwards [eventually_stack_value_lower_bound hF hx hσ hWitness hε h0 hTheta13] with Ξ hXiPos3
  set ν := gaussianExpDivFloor (quantileNorm I x) b Ξ
  have hr := tendsto_scaled_pair_value_gaussian hF hx hWitness (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((scaled_config_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, hXiPos3, eventually_nonempty_balanced_words I] with j h1 h2 h3
  have := stack_value_sub_log_le_selection_value F ν (c := scaledCanonicalConfig I x ε Ξ j) hε.le (exists_canonical_config_T_ne_zero x)
  rw [← boosted_config_eq_selection_up Ξ j] at this
  linarith

theorem exists_boosted_scaled_value_upper_bound : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
    (pair2 1 (boostedConfig F I x b ε Ξ j) ((canonicalConfig I j x).scale_transfer_props (ε * Ξ))).eval3 F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := gaussian_tail_prob_lt_one hσ b
  obtain ⟨ϑ, h0, hTheta13⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - gaussianTail (quantileNorm I x) b :=
    ⟨(1 - gaussianTail (quantileNorm I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [eventually_stack_value_lower_bound hF hx hσ hWitness hε h0 hTheta13, eventually_gt_atTop 0] with Ξ hXiPos3 hXiNeZero2
  have hGaussianEstimate := exponent_sub_log_le_log_count (quantileNorm I x) b hXiNeZero2
  rw [gaussianExponent] at hGaussianEstimate
  have hε' := mul_le_mul_of_nonneg_left hGaussianEstimate hε.le
  set ν := gaussianExpDivFloor (quantileNorm I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendsto_scaled_pair_value_gaussian hF hx hWitness hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendsto_scaled_pair_value_gaussian hF hx hWitness hl le_rfl).div_const (1 + ε))).add
    (((scaled_config_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), hXiPos3, eventually_nonempty_balanced_words I] with j h1 h2 h3
  have hk := selection_scaled_value_le_stack_bound F ν (c := scaledCanonicalConfig I x ε Ξ j) hε.le (exists_canonical_config_T_ne_zero x)
  have e : (scaledCanonicalConfig I x ε Ξ j).scale_transfer_props (ε / (1 + ε)) = (canonicalConfig I j x).scale_transfer_props (ε * Ξ) := by
    rw [scale_scale]; congr 1; field_simp
  rw [← boosted_config_eq_selection_up Ξ j, e, scale_scale, zero_mul] at hk
  linarith

end AuxiliaryTheory.PlanarValuation.BoostedLimit
