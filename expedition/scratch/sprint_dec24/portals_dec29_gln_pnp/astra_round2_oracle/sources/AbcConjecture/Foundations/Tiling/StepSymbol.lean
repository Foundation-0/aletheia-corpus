module

public import AbcConjecture.Foundations.Tiling.CokernelSymbol
public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
import AbcConjecture.Foundations.Tiling.StepTarget.UnitScale

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open StepTarget

variable {F : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit} {b ε δ : ℝ}

private theorem gain_zero (hF : F.Homog) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((weightedStepTarget F I x b ε Ξ j).scale δ).gain F = 0 := by
  rw [gain_scale F hF hδ, weightedStepTarget_eq, gain_up, add_neg_cancel, mul_zero]

private theorem pair_weightedStepTarget_ne_zero {Ξ j : ℕ} [Nonempty (Words I j)] {u : End (Words I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair s ((weightedStepTarget F I x b ε Ξ j).scale δ) u).T ≠ 0 := by
  have h := pair_cokernelSymbolEnd_ne (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ) (δ := 1) (h := ε) (partyEnd_ne x) hu s
  rw [weightedStepTarget_eq]
  exact h

private theorem value_le_value_pair_plain_source (hF : F.Homog) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (Words I j)] (s a : ℝ) :
    (pair s ((weightedStepTarget F I x b ε Ξ j).scale δ) ((partyEnd I j x).scale a)).rv F ≤
      (pair s (End.plain _) ((partyEnd I j x).scale a)).rv F := by
  have h := value_pair_le_plain_add_gain F s (τ := (weightedStepTarget F I x b ε Ξ j).scale δ) (u := (partyEnd I j x).scale a)
    (pair_weightedStepTarget_ne_zero (partyEnd_ne x) s) (partyEnd_ne x) (pair_weightedStepTarget_ne_zero plain_ne 0)
  rwa [gain_zero hF hδ, add_zero] at h

theorem gain_weightedStepTarget_scale (hF : F.Homog) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((weightedStepTarget F I x b ε Ξ j).scale δ).gain F = 0 := gain_zero hF hδ Ξ j

theorem eventually_rad_weightedStepTarget_le (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (weightedStepTarget F I x b ε Ξ j).rad ≤ 2 + ε := by
  filter_upwards [(tendsto_rad_ray I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := Words.nonempty h2
  have h3 := rad_cokernelSymbolEnd (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ) zero_le_one hε
  rw [weightedStepTarget_eq]
  exact h3.trans (by linarith)

private theorem value_pair_stepTarget_le_scale (hF : F.Homog) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (Words I j)] :
    (pair 1 (weightedStepTarget F I x b ε Ξ j) (End.plain _)).rv F ≤
      (pair 1 ((weightedStepTarget F I x b ε Ξ j).scale δ) (End.plain _)).rv F := by
  have conv := value_pair_jointly_convex F (pair_weightedStepTarget_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (plain_ne (A := Words I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := value_pair_scale F hF 1 hδ.1.le (weightedStepTarget F I x b ε Ξ j) (End.plain _)
  have h0 : (pair 0 ((weightedStepTarget F I x b ε Ξ j).scale δ) (End.plain _)).rv F = 0 := gain_zero hF hδ.1.le Ξ j
  simp only [plain_scale_eq, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem eventually_le_ex_pair_weightedStepTarget_plain (hF : F.Homog) (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x) (hv : RayVals F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - gaussianTail (stdDev I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hy : Filter ℕ), p ≤ (pair 1 ((weightedStepTarget F I x b ε Ξ j).scale δ) (End.plain _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (WeightedPlacedTensor.ex_nonneg F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (gaussianTail_lt_one hσ b)
  have hlog : Real.log p / (1 + ε) < Real.log (1 - gaussianTail (stdDev I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, ht1, ht2⟩ := exists_between hlog
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [unit_mass hF hx.1.1 hσ hv hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 ht2) hm] with Ξ hΞ
  filter_upwards [hΞ, eventually_nonempty I] with j h1 h2
  rw [ex_eq F (pair_weightedStepTarget_ne_zero plain_ne 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (value_pair_stepTarget_le_scale hF hδ)

private theorem kill_short (hF : F.Homog) (hx : x.Plus) (hσ : 0 < stdDev I x) (hv : RayVals F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (hy : Filter ℕ),
      (pair δ ((weightedStepTarget F I x b ε Ξ j).scale δ) ((partyEnd I j x).scale y)).rv F ≤ m := by
  obtain ⟨C, hC⟩ := unit_kill (b := b) hF hx hσ hv hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hslope := (((hlog.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have norms_le_uniformBound := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, hslope, norms_le_uniformBound, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have hθ1 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_rv_pair_partyEnd_scale hF hx hv hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have hval : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, eventually_nonempty I, hlim.eventually_lt_const (u := m) (by simpa [hval] using h2)]
    with j h5 h6 h7
  have conv := value_pair_jointly_convex F (pair_weightedStepTarget_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (partyEnd_ne (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) hθ1
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := value_pair_scale F hF 1 hδ.le (weightedStepTarget F I x b ε Ξ j) ((partyEnd I j x).scale (ε * Ξ))
  rw [mul_one, scale_scale] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (value_le_value_pair_plain_source (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 hθ1.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) hθ1.1
  linarith

theorem eventually_ex_pair_weightedStepTarget_partyEnd_le (hF : F.Homog) (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x) (hv : RayVals F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (hy : Filter ℕ),
      (pair 1 ((weightedStepTarget F I x b ε Ξ j).scale δ) (partyEnd I j (partitionRay x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hm2⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * stdDev I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hθm, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using hm2)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have hδS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le hδS
  have hfar := tendsto_rv_pair_partyEnd_scale hF hx.1.1 hv hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at hfar
  have hlt : S * ((y / S) ^ 2 * stdDev I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * stdDev I x ^ 2 / 2) = y ^ 2 * stdDev I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * stdDev I x ^ 2 / 2) (by positivity) hδ.1 hδS
    linarith
  filter_upwards [kill_short hF hx.1.1 hσ hv hε hδ.1 hy0 hm1] with Ξ hΞ
  filter_upwards [hΞ, eventually_nonempty I, hfar.eventually_lt_const hlt] with j h1 h2 h3
  have conv := value_pair_jointly_convex F (pair_weightedStepTarget_ne_zero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (partyEnd_ne (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have near := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have far := mul_le_mul_of_nonneg_left ((value_le_value_pair_plain_source (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (WeightedPlacedTensor.Img.ex_le F (pair_img (End.Img.refl _) (partyEnd_pray hx.1.1 hy0).1) one_pos).trans ?_
  rw [ex_eq F (pair_weightedStepTarget_ne_zero (by exact partyEnd_ne x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end AbcFoundations.Tiling
