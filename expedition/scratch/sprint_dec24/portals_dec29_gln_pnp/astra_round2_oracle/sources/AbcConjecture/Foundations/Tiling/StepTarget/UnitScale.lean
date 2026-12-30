module

public import AbcConjecture.Foundations.Tiling.CokernelSymbol
public import AbcConjecture.Foundations.Tiling.StepTarget.RayValues
public import AbcConjecture.Foundations.Tiling.StepTarget.ThetaLimit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.StepTarget

section stage
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : End A} (n : ℕ) {h : ℝ}

theorem stage_mass (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (colsPencil (1 + h) c n).rv F - (1 + h + 7 * c.rad) * Real.log (n + 1) -
      n * (pair (1 + h) (End.plain A) c).rv F ≤
    (pair 1 ((cokernelSymbolEnd c n 1 h).up (-(cokernelSymbolEnd c n 1 h).gain F)) (End.plain A)).rv F := by
  have h2 := gain_cokernelSymbolEnd_le F c n zero_le_one hh hc
  have h3 := le_pair_cokernelSymbolEnd F c n zero_le_one hh hc le_rfl
  rw [value_pair_up, colsPencil]
  linarith

theorem stage_kill (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (pair 1 ((cokernelSymbolEnd c n 1 h).up (-(cokernelSymbolEnd c n 1 h).gain F)) (c.scale (h / (1 + h)))).rv F ≤
      (n + h / (1 + h)) * (pair (1 + h) (End.plain A) c).rv F +
      (pair (1 + h) (End.plain A) (c.scale 0)).rv F / (1 + h) - (colsPencil (1 + h) c n).rv F +
      (1 + 7 * (1 + h / (1 + h)) * c.rad) * Real.log (n + 1) := by
  have h1 := value_pair_le_plain_add_gain F 1 (pair_cokernelSymbolEnd_ne c n hc plain_ne 1 (δ := 1) (h := h)) plain_ne
    (pair_cokernelSymbolEnd_ne c n hc plain_ne 0)
  have h3 := le_pair_cokernelSymbolEnd F c n zero_le_one hh hc le_rfl
  have h4 := pair_cokernelSymbolEnd_le F c n one_pos hh hc le_rfl
  rw [value_pair_plain_plain F zero_le_one] at h1
  rw [value_pair_up, colsPencil]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (pair (1 + h) (End.plain A) c).rv F
  set P₀ := (pair (1 + h) (End.plain A) (c.scale 0)).rv F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.rad * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.rad * ν := by
    field_simp
    ring
  linarith
end stage

def logQ (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def num (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (logQ σ b Ξ) / Ξ⌋₊

theorem tendsto_logQ_atTop {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (logQ σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [logQ]
  ring

theorem tendsto_num_div {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((num σ b Ξ : ℝ) + 1) / Real.exp (logQ σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_logQ_atTop hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (num σ b Ξ : ℝ) ≤ Real.exp (logQ σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem le_log_num (σ b : ℝ) {Ξ : ℕ} (hΞ : 0 < Ξ) : logQ σ b Ξ - Real.log Ξ ≤ Real.log (num σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (logQ σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit} {b ε : ℝ}

abbrev scaledPartyEnd (I : Finset Bit) (x : LeveledPartitionParty Bit) (ε : ℝ) (Ξ j : ℕ) : End (Words I j) :=
  (partyEnd I j x).scale ((1 + ε) * Ξ)

theorem weightedStepTarget_eq (Ξ j : ℕ) : weightedStepTarget F I x b ε Ξ j = (cokernelSymbolEnd (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ) 1 ε).up
    (-(cokernelSymbolEnd (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ) 1 ε).gain F) := by
  rw [scaledPartyEnd, mul_comm]
  rfl

theorem tendsto_rad_scaledPartyEnd (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (scaledPartyEnd I x ε Ξ j).rad) hy (𝓝 0) :=
  (tendsto_rad_ray I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.Homog) (hx : x.Plus) (hσ : 0 < stdDev I x) (hv : RayVals F I x) (hε : 0 < ε)
include hF hx hσ hv hε

theorem le_weightedValue_colsPencil {ϑ : ℝ} (h0 : 0 < ϑ) (hϑ : ϑ < 1 - gaussianTail (stdDev I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hy : Filter ℕ),
      (1 + ε) * (Real.log (num (stdDev I x) b Ξ + 1) + num (stdDev I x) b Ξ * (Ξ ^ 2 * stdDev I x ^ 2 / 2) + Real.log ϑ) ≤
        (colsPencil (1 + ε) (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ)).rv F := by
  have hl : 0 < 1 + ε := by positivity
  have hdiv := tendsto_num_div hσ b
  have hlim := (tendsto_theta (stdDev I x) b).sub hdiv
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hϑ, hdiv.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_ex_two hF hx hv hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, hexp⟩ := exists_cols F hy (eventually_nonempty I) hl (tendsto_rad_scaledPartyEnd hε.le Ξ)
    (tendsto_ex_ray hF hx hv hl Ξ.cast_nonneg) hT (num (stdDev I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * stdDev I x ^ 2 / 2) = Real.exp (logQ (stdDev I x) b Ξ) := by
    rw [← Real.exp_add, logQ, neg_add_eq_sub]
  have hlow := le_of_expansion (ge_of_tendsto' hT fun _ => WeightedPlacedTensor.ex_nonneg F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) hexp
  rw [hQ] at hlow
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hlow
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have hne : (colsPencil (1 + ε) (scaledPartyEnd I x ε Ξ j) (num (stdDev I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [WeightedPlacedTensor.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [ex_eq F hne] at hj
  have hlog := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at hlog

theorem unit_mass {ϑ m : ℝ} (h0 : 0 < ϑ) (hϑ : ϑ < 1 - gaussianTail (stdDev I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hy : Filter ℕ), m ≤ (pair 1 (weightedStepTarget F I x b ε Ξ j) (End.plain _)).rv F := by
  filter_upwards [le_weightedValue_colsPencil hF hx hσ hv hε h0 hϑ] with Ξ hΞ
  set n := num (stdDev I x) b Ξ
  have hP := tendsto_rv_pair_partyEnd_scale hF hx hv (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * stdDev I x ^ 2 / 2
  have hlim := (((((tendsto_rad_scaledPartyEnd (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [hΞ, eventually_nonempty I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := stage_mass F n hε.le (c := scaledPartyEnd I x ε Ξ j) (partyEnd_ne x)
  rw [weightedStepTarget_eq]
  linarith

theorem unit_kill : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hy : Filter ℕ),
    (pair 1 (weightedStepTarget F I x b ε Ξ j) ((partyEnd I j x).scale (ε * Ξ))).rv F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, hϑ⟩ := exists_between (sub_pos.2 (gaussianTail_lt_one hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [le_weightedValue_colsPencil hF hx hσ hv hε h0 hϑ, eventually_gt_atTop 0] with Ξ hΞ hpos
  have hν := mul_le_mul_of_nonneg_left (le_log_num (stdDev I x) b hpos) hε.le
  rw [logQ] at hν
  set n := num (stdDev I x) b Ξ
  have hP := tendsto_rv_pair_partyEnd_scale hF hx hv hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * stdDev I x ^ 2 / 2
  have hP₀ := tendsto_rv_pair_partyEnd_scale hF hx hv hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_rad_scaledPartyEnd (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [hΞ, eventually_nonempty I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := stage_kill F n hε.le (c := scaledPartyEnd I x ε Ξ j) (partyEnd_ne x)
  have hamp : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [scale_scale, scale_scale, hamp, zero_mul] at h4
  rw [mul_zero] at h3
  rw [weightedStepTarget_eq]
  linarith

end AbcFoundations.Tiling.StepTarget
