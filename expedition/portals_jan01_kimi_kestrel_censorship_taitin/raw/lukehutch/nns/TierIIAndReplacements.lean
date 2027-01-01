import NoNakedSingularities.TierIObstructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Tier II Obstructions and Physical Replacement Theorems for Singularities

Formalizes the holographic vacuum-bandwidth obstructions (Tier II), the unconditional
refutation of OpenAI Family 390's classical construction, and the conditional UV-regular
collapse classification theorem:

1. **Local Position Invariance of the proper Planck aperture (`thm:lpi_planck_aperture`)**:
   Any proper rescaling `W ≠ 1` breaks constant `η` and constant `G`; explicit countermodels
   `W_Schw = 4 / (1 + α)²` (Schwarzschild isotropic spatial conformal factor, shifting horizon
   closure to `α_* ∈ (0.69, 0.70)`) and `W = α⁻¹` (eliminating horizons) prove
   `W_Planck,prop ≡ 1`.
2. **Holographic tape contradiction (`thm:holographic_tape_and_shear`)**: Inside shrinking
   echo balls `R(n) = R₀ e^{-nL} → 0`, Bekenstein--Hawking capacity `π (R(n) / ℓ_P)² → 0`
   contradicts Paper I's growing frequency-space tape `c_S h^{-α_S} → ∞` beyond a finite echo.
3. **Irreversible shear horizon entropy (`shear_entropy_strictly_positive`)**: Proves the exact
   affine integral `∫_{-lam0}^0 (-lam) dlam = lam0² / 2` via FTC and strict positivity of
   Hawking--Hartle horizon tidal heating `δ_i S > 0` for nonzero mean-squared shear
   `σ_sq = ⟨σ_{ab} σ^{ab}⟩ > 0`.
4. **Discrete cell-relay stretched horizon (`thm:stretched_horizon`)**: Proves exact equivalence
   `𝒰(r) = 1 ↔ q_sat(r / R_s) = (ℓ_P / R_s)²`, exact existence/uniqueness/enclosure of the
   saturation root `r̄³ (r̄ - 1) = ℓ̄_P²`, exact Tolman temperature identity
   `T_Haw / √(1 - 1 / r̄_sat) = (T_P / (4 π)) r̄_sat² > T_P / (4 π)`, and certified
   minimal-kugelblitz clearance `1.253 < r̄_sat < 1.254`.
5. **Unconditional Refutation of Family 390 (`refute_f390_unconditional`)** and **Conditional
   UV-Regular Collapse Classification (`uv_regular_collapse_classification`,
   `three_regime_collapse_trichotomy`)**: Cleanly separates the non-circular refutation of
   Family 390 (zero UV-regularity postulates) from the uniform conditional classification over
   all `UVRegularCollapse P` events (zero vacuous tautologies).
-/

namespace NoNakedSingularities

open PhysConsts Real

section LocalPositionInvariance

/-- If proper Planck length scales as `ℓ_{P,prop} = ℓ_P / W` (`W > 0`), constant `η` and
constant `G` are each strictly equivalent to `W = 1`. -/
theorem lpi_planck_aperture_equiv (P : PhysConsts) {W : ℝ} (hW : 0 < W) :
    let η_eff := W ^ 2 * P.eta
    let G_eff := P.G / W ^ 2
    (η_eff = P.eta ↔ W = 1) ∧ (G_eff = P.G ↔ W = 1) := by
  intro η_eff G_eff
  have hηne : P.eta ≠ 0 := ne_of_gt P.eta_pos
  have hGne : P.G ≠ 0 := ne_of_gt P.G_pos
  have hWsq : W ^ 2 = 1 ↔ W = 1 := by
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  constructor
  · constructor
    · intro h
      have h1 : W ^ 2 = 1 := by
        have : (W ^ 2 - 1) * P.eta = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · linarith
        · exact absurd h0 hηne
      exact hWsq.mp h1
    · intro h; dsimp [η_eff]; rw [h]; ring
  · constructor
    · intro h
      have hW2pos : 0 < W ^ 2 := pow_pos hW 2
      have h1 : P.G = P.G * W ^ 2 := (div_eq_iff (ne_of_gt hW2pos)).mp h
      have h2 : W ^ 2 = 1 := by
        have : P.G * (W ^ 2 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hGne
        · linarith
      exact hWsq.mp h2
    · intro h; dsimp [G_eff]; rw [h]; norm_num

/-- Countermodel 1 (`W_Planck,prop = W_Schw = 4 / (1 + α)²`, the Schwarzschild isotropic
spatial conformal factor): at `r = R_s` (`u = 1`), `α = 0` fails horizon closure
(`f(0) = -15/16 ≠ 0`), and the unique positive fixed point lies strictly in `(0.69, 0.70)`. -/
theorem lpi_countermodel_schw :
    let f : ℝ → ℝ := fun α => α ^ 2 + (1 + α) ^ 4 / 16 - 1
    f 0 = -(15 / 16 : ℝ) ∧
    (∃ α_star ∈ Set.Ioo (69 / 100 : ℝ) (70 / 100 : ℝ), f α_star = 0) ∧
    (∀ x y, 0 ≤ x → x < y → f x < f y) := by
  intro f
  have hf0 : f 0 = -(15 / 16 : ℝ) := by dsimp [f]; norm_num
  have hmono : ∀ x y, 0 ≤ x → x < y → f x < f y := by
    intro x y hx hxy
    dsimp [f]
    have h1 : x ^ 2 < y ^ 2 := by nlinarith
    have h2 : (1 + x) ^ 4 < (1 + y) ^ 4 := by
      have hlt : 1 + x < 1 + y := by linarith
      have hpos : 0 ≤ 1 + x := by linarith
      have hsq : (1 + x) ^ 2 < (1 + y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 + x), sq_nonneg (1 + y)]
    linarith
  have hf69 : f (69 / 100) < 0 := by dsimp [f]; norm_num
  have hf70 : 0 < f (70 / 100) := by dsimp [f]; norm_num
  have hcont : ContinuousOn f (Set.Icc (69 / 100) (70 / 100)) := by
    dsimp [f]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f (69 / 100)) (f (70 / 100)) :=
    ⟨le_of_lt hf69, le_of_lt hf70⟩
  rcases intermediate_value_Icc (by norm_num : (69 / 100 : ℝ) ≤ 70 / 100) hcont hmem with
    ⟨α_star, ⟨hlo, hhi⟩, hzero⟩
  have hlo' : (69 / 100 : ℝ) < α_star := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · rw [← h] at hzero; linarith
  have hhi' : α_star < (70 / 100 : ℝ) := by
    rcases lt_or_eq_of_le hhi with h | h
    · exact h
    · rw [h] at hzero; linarith
  exact ⟨hf0, ⟨α_star, ⟨hlo', hhi'⟩, hzero⟩, hmono⟩

/-- Countermodel 2 (`W_Planck,prop = α⁻¹`): `α² = 1 - u α²` forces `α² = (1 + u)⁻¹ > 0`
for every `u > 0`, eliminating event horizons altogether. -/
theorem lpi_countermodel_inv_alpha {u α : ℝ} (hu : 0 < u) (heq : α ^ 2 = 1 - u * α ^ 2) :
    α ^ 2 = (1 + u)⁻¹ ∧ 0 < α ^ 2 := by
  have hden : 0 < 1 + u := by linarith
  have h1 : α ^ 2 * (1 + u) = 1 := by linarith
  have h2 : α ^ 2 = (1 + u)⁻¹ := eq_inv_of_mul_eq_one_left h1
  exact ⟨h2, by rw [h2]; exact inv_pos.mpr hden⟩

end LocalPositionInvariance

section HolographicTapeAndShear

/-- Holographic tape-capacity floor: storing `c_S h^{-α_S}` nats inside a sphere of radius `R`
enforces `c_S ℓ_P² / (π R²) ≤ h^{α_S}`. -/
theorem holographic_tape_floor (P : PhysConsts) {R h cS αS : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hcS : 0 < cS)
    (hholo : cS * h ^ (-αS) ≤ Real.pi * (R / P.lP) ^ 2) :
    cS * P.lP ^ 2 / (Real.pi * R ^ 2) ≤ h ^ αS := by
  have hpow : 0 < h ^ αS := Real.rpow_pos_of_pos hh αS
  have hl2 : 0 < P.lP ^ 2 := pow_pos P.lP_pos 2
  have hden : 0 < Real.pi * R ^ 2 := by positivity [Real.pi_pos, hR]
  rw [Real.rpow_neg (le_of_lt hh), div_pow] at hholo
  have h1 : cS * P.lP ^ 2 ≤ Real.pi * R ^ 2 * h ^ αS := by
    have hmul := mul_le_mul_of_nonneg_right hholo (le_of_lt (mul_pos hpow hl2))
    have hL : cS * (h ^ αS)⁻¹ * (h ^ αS * P.lP ^ 2) = cS * P.lP ^ 2 := by
      have hpne : h ^ αS ≠ 0 := ne_of_gt hpow
      field_simp [hpne]
    have hR' : Real.pi * (R ^ 2 / P.lP ^ 2) * (h ^ αS * P.lP ^ 2) =
        Real.pi * R ^ 2 * h ^ αS := by
      have hlne : P.lP ≠ 0 := ne_of_gt P.lP_pos
      field_simp [hlne]
    linarith
  rw [div_le_iff₀ hden]
  linarith

/-- Inside an exponentially shrinking DSS echo ball `R(n) = R₀ e^{-nL}`, holographic storage
`π (R(n)/ℓ_P)²` drops strictly below any positive non-decreasing tape demand `c_S h_n^{-α_S}`
(`0 < h_n ≤ h₀`) after finitely many echoes. -/
theorem shrinking_ball_tape_impossible (P : PhysConsts) {R0 L h0 cS αS : ℝ}
    (hR0 : 0 < R0) (hL : 0 < L) (hh0 : 0 < h0) (hcS : 0 < cS) (hαS : 0 < αS) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h : ℝ, 0 < h → h ≤ h0 →
      Real.pi * (R0 * Real.exp (-((n : ℝ) * L)) / P.lP) ^ 2 < cS * h ^ (-αS) := by
  let C0 : ℝ := Real.pi * (R0 / P.lP) ^ 2
  let S0 : ℝ := cS * h0 ^ (-αS)
  have hC0pos : 0 < C0 := by positivity [Real.pi_pos, hR0, P.lP_pos]
  have hS0pos : 0 < S0 := mul_pos hcS (Real.rpow_pos_of_pos hh0 (-αS))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (C0 / S0) / (2 * L))
  refine ⟨N, fun n hn h hh hle => ?_⟩
  have hS0le : S0 ≤ cS * h ^ (-αS) := by
    dsimp [S0]
    have hpow : h ^ αS ≤ h0 ^ αS := Real.rpow_le_rpow (le_of_lt hh) hle (le_of_lt hαS)
    have hinv : h0 ^ (-αS) ≤ h ^ (-αS) := by
      rw [Real.rpow_neg (le_of_lt hh0), Real.rpow_neg (le_of_lt hh)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hh αS) hpow
    exact mul_le_mul_of_nonneg_left hinv (le_of_lt hcS)
  have hn_gt : Real.log (C0 / S0) / (2 * L) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hlog_lt : Real.log (C0 / S0) < 2 * (n : ℝ) * L := by
    have := (div_lt_iff₀ (by linarith : 0 < 2 * L)).mp hn_gt
    linarith
  have hexp_lt : C0 * Real.exp (-(2 * (n : ℝ) * L)) < S0 := by
    have h1 := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (div_pos hC0pos hS0pos)] at h1
    have h2 : C0 < S0 * Real.exp (2 * (n : ℝ) * L) := by
      have := (div_lt_iff₀ hS0pos).mp h1
      linarith
    have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-(2 * (n : ℝ) * L)))
    have hcancel : S0 * Real.exp (2 * (n : ℝ) * L) * Real.exp (-(2 * (n : ℝ) * L)) = S0 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hLHS : Real.pi * (R0 * Real.exp (-((n : ℝ) * L)) / P.lP) ^ 2 =
      C0 * Real.exp (-(2 * (n : ℝ) * L)) := by
    dsimp [C0]
    rw [div_pow, mul_pow, ← Real.exp_nat_mul]
    have hlne : P.lP ≠ 0 := ne_of_gt P.lP_pos
    have hexp : (2 : ℕ) * (-((n : ℝ) * L)) = -(2 * (n : ℝ) * L) := by push_cast; ring
    rw [hexp]
    field_simp [hlne]
  linarith

/-- Irreversible shear horizon entropy (Hawking--Hartle tidal heating): proves the exact
affine integral `∫_{-lam0}^0 (-lam) dlam = lam0² / 2` via FTC and shows that nonzero
mean-squared Frobenius shear `σ_sq = ⟨σ_{ab} σ^{ab}⟩ > 0` (Paper III Eq. 1.1--1.2) yields
strictly positive irreversible internal entropy `δ_i S > 0` on any positive horizon patch,
violating lossless equilibrium (`δ_i S = 0`) at all scales. -/
theorem shear_entropy_strictly_positive (P : PhysConsts) {lam0 A_patch σ_sq : ℝ}
    (hlam : 0 < lam0) (hA : 0 < A_patch) (hσ : 0 < σ_sq) :
    (∫ lam in (-lam0)..(0 : ℝ), (-lam)) = lam0 ^ 2 / 2 ∧
    let δiS := P.kB * P.eta * (∫ lam in (-lam0)..(0 : ℝ), (-lam)) * σ_sq * A_patch
    δiS = P.kB * P.eta * (lam0 ^ 2 / 2) * σ_sq * A_patch ∧ 0 < δiS := by
  have hint : (∫ lam in (-lam0)..(0 : ℝ), (-lam)) = lam0 ^ 2 / 2 := by
    let F : ℝ → ℝ := fun x => -(x ^ 2 / 2)
    have hderiv : ∀ x ∈ Set.uIcc (-lam0) (0 : ℝ), HasDerivAt F (-x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 := (h1.div_const (2 : ℝ)).neg
      convert h2 using 1
      ring
    have hcont : ContinuousOn (fun x : ℝ => -x) (Set.uIcc (-lam0) (0 : ℝ)) :=
      continuous_neg.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    ring
  refine ⟨hint, ?_⟩
  intro δiS
  have heq : δiS = P.kB * P.eta * (lam0 ^ 2 / 2) * σ_sq * A_patch := by
    dsimp [δiS]; rw [hint]
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity [P.kB_pos, P.eta_pos, hlam, hσ, hA]

end HolographicTapeAndShear

section StretchedHorizon

/-- Discrete cell-relay saturation polynomial `q_sat(r̄) = r̄³ (r̄ - 1)`. -/
def q_sat (rbar : ℝ) : ℝ := rbar ^ 3 * (rbar - 1)

theorem q_sat_strictMonoOn : StrictMonoOn q_sat (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp [q_sat]
  have hx1 : 1 ≤ x := hx
  have h0 : 0 ≤ x - 1 := by linarith
  have h1 : x - 1 < y - 1 := by linarith
  have hx3 : 0 < x ^ 3 := by positivity
  have h3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy (by linarith) (by norm_num)
  nlinarith

/-- Exact equivalence between per-cell boundary relay saturation
`𝒰(r) = R_s ℓ_P / (r² √(1 - R_s / r)) = 1` and the saturation quartic
`q_sat(r / R_s) = (ℓ_P / R_s)²` for `r > R_s > 0`. -/
theorem cell_utilization_eq_one_iff_q_sat (P : PhysConsts) {Rs r : ℝ}
    (hRs : 0 < Rs) (hr : Rs < r) :
    Rs * P.lP / (r ^ 2 * Real.sqrt (1 - Rs / r)) = 1 ↔
      q_sat (r / Rs) = (P.lP / Rs) ^ 2 := by
  have hrpos : 0 < r := lt_trans hRs hr
  have h1m : 0 < 1 - Rs / r := by
    rw [sub_pos, div_lt_one hrpos]; exact hr
  have hsqrt_pos : 0 < Real.sqrt (1 - Rs / r) := Real.sqrt_pos.mpr h1m
  have hden_pos : 0 < r ^ 2 * Real.sqrt (1 - Rs / r) := mul_pos (pow_pos hrpos 2) hsqrt_pos
  have hnum_pos : 0 < Rs * P.lP := mul_pos hRs P.lP_pos
  have hRsne : Rs ≠ 0 := ne_of_gt hRs
  have hrne : r ≠ 0 := ne_of_gt hrpos
  rw [div_eq_one_iff_eq (ne_of_gt hden_pos)]
  have hsq_iff : Rs * P.lP = r ^ 2 * Real.sqrt (1 - Rs / r) ↔
      (Rs * P.lP) ^ 2 = (r ^ 2 * Real.sqrt (1 - Rs / r)) ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h; nlinarith
  rw [hsq_iff, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1m)]
  unfold q_sat
  constructor
  · intro h
    have hrew : (r / Rs) ^ 3 * (r / Rs - 1) = (r ^ 2) ^ 2 * (1 - Rs / r) / Rs ^ 4 := by
      field_simp [hRsne, hrne]
    rw [hrew, ← h]
    field_simp [hRsne]
  · intro h
    have hrew : (r / Rs) ^ 3 * (r / Rs - 1) = (r ^ 2) ^ 2 * (1 - Rs / r) / Rs ^ 4 := by
      field_simp [hRsne, hrne]
    rw [hrew] at h
    have hRs4 : Rs ^ 4 ≠ 0 := pow_ne_zero 4 hRsne
    have h2 : (r ^ 2) ^ 2 * (1 - Rs / r) = (P.lP / Rs) ^ 2 * Rs ^ 4 := (div_eq_iff hRs4).mp h
    rw [h2]
    field_simp [hRsne]

/-- Exact Tolman temperature identity at the stretched-horizon saturation root:
if `r̄ > 1` satisfies `q_sat(r̄) = (ℓ_P / R_s)²`, then
`T_Haw / √(1 - 1 / r̄) = (T_P / (4 π)) r̄² > T_P / (4 π)`. -/
theorem stretched_horizon_tolman_identity (P : PhysConsts) {Rs rbar : ℝ}
    (hRs : 0 < Rs) (hr1 : 1 < rbar) (hq : q_sat rbar = (P.lP / Rs) ^ 2) :
    let T_Haw := P.hbar * P.c / (4 * Real.pi * P.kB * Rs)
    T_Haw / Real.sqrt (1 - 1 / rbar) = (P.TP / (4 * Real.pi)) * rbar ^ 2 ∧
    T_Haw / Real.sqrt (1 - 1 / rbar) > P.TP / (4 * Real.pi) := by
  intro T_Haw
  have hrpos : 0 < rbar := lt_trans zero_lt_one hr1
  have hrne : rbar ≠ 0 := ne_of_gt hrpos
  have hRsne : Rs ≠ 0 := ne_of_gt hRs
  have hlne : P.lP ≠ 0 := ne_of_gt P.lP_pos
  have hcne : P.c ≠ 0 := ne_of_gt P.c_pos
  have hkBne : P.kB ≠ 0 := ne_of_gt P.kB_pos
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1m : 1 - 1 / rbar = ((P.lP / Rs) / rbar ^ 2) ^ 2 := by
    unfold q_sat at hq
    have : 1 - 1 / rbar = rbar ^ 3 * (rbar - 1) / rbar ^ 4 := by
      field_simp [hrne]
    rw [this, hq]
    field_simp [hrne, hRsne]
  have hsqrt : Real.sqrt (1 - 1 / rbar) = (P.lP / Rs) / rbar ^ 2 := by
    rw [h1m]
    exact Real.sqrt_sq (by positivity [P.lP_pos, hRs, hrpos])
  have hTP_eq : P.TP = P.hbar * P.c / (P.kB * P.lP) := by
    unfold TP EP
    have hml : P.mP * P.lP = P.hbar / P.c := P.mP_mul_lP
    have hmP_eq : P.mP = P.hbar / (P.c * P.lP) := by
      field_simp [hcne, hlne]
      have : P.mP * P.lP * P.c = P.hbar := by rw [hml]; field_simp [hcne]
      linarith
    rw [hmP_eq]
    field_simp [hcne, hlne, hkBne]
  have hid : T_Haw / Real.sqrt (1 - 1 / rbar) = (P.TP / (4 * Real.pi)) * rbar ^ 2 := by
    dsimp [T_Haw]
    rw [hsqrt, hTP_eq]
    field_simp [hRsne, hlne, hcne, hkBne, hpine, hrne]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hr2 : 1 < rbar ^ 2 := by nlinarith
  have hTp : 0 < P.TP / (4 * Real.pi) := div_pos P.TP_pos (by positivity [Real.pi_pos])
  nlinarith

/-- Exact existence, uniqueness, two-sided enclosure, and Tolman temperature identity of the
stretched-horizon saturation root `r̄³ (r̄ - 1) = (ℓ_P / R_s)²` for every `R_s > 0`. -/
theorem stretched_horizon_quartic (P : PhysConsts) {Rs : ℝ} (hRs : 0 < Rs) :
    let lbar := P.lP / Rs
    let T_Haw := P.hbar * P.c / (4 * Real.pi * P.kB * Rs)
    ∃! rbar : ℝ, 1 < rbar ∧ q_sat rbar = lbar ^ 2 ∧
      1 + lbar ^ 2 / (1 + lbar ^ 2) ^ 3 < rbar ∧
      rbar < 1 + lbar ^ 2 ∧
      T_Haw / Real.sqrt (1 - 1 / rbar) = (P.TP / (4 * Real.pi)) * rbar ^ 2 ∧
      T_Haw / Real.sqrt (1 - 1 / rbar) > P.TP / (4 * Real.pi) := by
  intro lbar T_Haw
  have hlbar : 0 < lbar := div_pos P.lP_pos hRs
  have hl2 : 0 < lbar ^ 2 := pow_pos hlbar 2
  have hhi_val : lbar ^ 2 < q_sat (1 + lbar ^ 2) := by
    dsimp [q_sat]
    have hcube : (1 : ℝ) ^ 3 < (1 + lbar ^ 2) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hcube' : 1 < (1 + lbar ^ 2) ^ 3 := by simpa using hcube
    nlinarith
  have hlo_val : q_sat 1 < lbar ^ 2 := by
    dsimp [q_sat]; linarith
  have hcont : ContinuousOn q_sat (Set.Icc 1 (1 + lbar ^ 2)) := by
    unfold q_sat; fun_prop
  have hmem : lbar ^ 2 ∈ Set.Icc (q_sat 1) (q_sat (1 + lbar ^ 2)) :=
    ⟨le_of_lt hlo_val, le_of_lt hhi_val⟩
  rcases intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + lbar ^ 2) hcont hmem with
    ⟨rbar, ⟨hr1, hrhi⟩, hq⟩
  have hr1_strict : 1 < rbar := by
    rcases lt_or_eq_of_le hr1 with h | h
    · exact h
    · rw [← h] at hq; dsimp [q_sat] at hq; linarith
  have hrhi_strict : rbar < 1 + lbar ^ 2 := by
    rcases lt_or_eq_of_le hrhi with h | h
    · exact h
    · rw [h] at hq; linarith
  have hrlo_strict : 1 + lbar ^ 2 / (1 + lbar ^ 2) ^ 3 < rbar := by
    have hcube_lt : rbar ^ 3 < (1 + lbar ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hrhi_strict (by linarith) (by norm_num)
    have hdiv : lbar ^ 2 / (1 + lbar ^ 2) ^ 3 < lbar ^ 2 / rbar ^ 3 :=
      div_lt_div_of_pos_left hl2 (by positivity) hcube_lt
    have heq : rbar - 1 = lbar ^ 2 / rbar ^ 3 := by
      dsimp [q_sat] at hq
      have hr3 : rbar ^ 3 ≠ 0 := ne_of_gt (by positivity)
      rw [eq_div_iff hr3]
      linarith
    linarith
  have hTol := stretched_horizon_tolman_identity P hRs hr1_strict hq
  refine ⟨rbar, ⟨hr1_strict, hq, hrlo_strict, hrhi_strict, hTol.1, hTol.2⟩, ?_⟩
  intro r' ⟨hr'1, hq', _, _, _, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := q_sat_strictMonoOn (le_of_lt hr'1) (le_of_lt hr1_strict) hlt
    linarith
  · have := q_sat_strictMonoOn (le_of_lt hr1_strict) (le_of_lt hr'1) hgt
    linarith

/-- Certified minimal-kugelblitz stretched-horizon clearance: at `M_min = m_P / √2`
(`ℓ̄_P² = 1/2`), the unique saturation root satisfies `1.253 < r̄_sat < 1.254` (strictly outside
the event horizon `r̄ = 1`). -/
theorem stretched_horizon_kugelblitz_root :
    ∃! rbar : ℝ, 1 < rbar ∧ q_sat rbar = 1 / 2 ∧
      (1253 / 1000 : ℝ) < rbar ∧ rbar < (1254 / 1000 : ℝ) := by
  have hlo : q_sat (1253 / 1000) < 1 / 2 := by dsimp [q_sat]; norm_num
  have hhi : (1 / 2 : ℝ) < q_sat (1254 / 1000) := by dsimp [q_sat]; norm_num
  have hcont : ContinuousOn q_sat (Set.Icc (1253 / 1000) (1254 / 1000)) := by
    unfold q_sat; fun_prop
  rcases intermediate_value_Icc (by norm_num : (1253 / 1000 : ℝ) ≤ 1254 / 1000) hcont
      ⟨le_of_lt hlo, le_of_lt hhi⟩ with ⟨rbar, ⟨h1, h2⟩, hq⟩
  have h1' : (1253 / 1000 : ℝ) < rbar := by
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · rw [← h] at hq; linarith
  have h2' : rbar < (1254 / 1000 : ℝ) := by
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · rw [h] at hq; linarith
  have hr1 : 1 < rbar := by linarith
  refine ⟨rbar, ⟨hr1, hq, h1', h2'⟩, ?_⟩
  intro r' ⟨hr'1, hq', _, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := q_sat_strictMonoOn (le_of_lt hr'1) (le_of_lt hr1) hlt
    linarith
  · have := q_sat_strictMonoOn (le_of_lt hr1) (le_of_lt hr'1) hgt
    linarith

end StretchedHorizon

section UnconditionalRefutationAndClassification

/-- **Unconditional Refutation of OpenAI Family 390** (zero UV-regularity or complete-`ℐ⁺`
assumptions): directly from finite positive `ħ, G, c, k_B, m_e` (Tiers I--II),
(i) no infinite DSS echo cascade stays above `ƛ_{C,e}` or `ℓ_P`;
(ii) for every `b_Y ≥ 100`, active-year solar wave packets (`l ≥ 1`, `κ_GW ≤ 10⁴⁰`) and
Year-2+ Hubble wave packets (`l ≥ 2`, `κ_GW ≤ 10¹⁰⁰`) collapse below one graviton per cell,
Year-3+ Hubble wavelengths become sub-Planckian (`h_l R < ℓ_P`), and Year-5+ Hubble waves
starve globally below one graviton even at the full black-hole energy ceiling (`γ`-free);
(iii) every active year `l ≥ 1` violates the Hubble-to-Planck e-fold budget (both per year
and per single plate) and exceeds the Hubble-spacetime Margolus--Levitin step budget; and
(iv) shrinking DSS balls violate holographic tape capacity beyond a finite echo index. -/
theorem refute_f390_unconditional (P : PhysConsts) :
    (∀ R0 L : ℝ, 0 < R0 → 0 < L →
      (¬ ∀ n : ℕ, P.lambda_Ce ≤ R0 * Real.exp (-((n : ℝ) * L))) ∧
      (¬ ∀ n : ℕ, P.lP ≤ R0 * Real.exp (-((n : ℝ) * L)))) ∧
    (∀ bY l : ℕ, 100 ≤ bY → 1 ≤ l → ∀ κ_GW R : ℝ,
      0 < κ_GW → κ_GW ≤ (10 : ℝ) ^ (40 : ℝ) → 0 < R → R ≤ (10 : ℝ) ^ (39 : ℝ) * P.lP →
      E_cell P κ_GW R ((2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))) 1 /
        E_one_graviton P R ((2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))) < 1) ∧
    (∀ bY l : ℕ, 100 ≤ bY → 2 ≤ l → ∀ κ_GW R : ℝ,
      0 < κ_GW → κ_GW ≤ (10 : ℝ) ^ (100 : ℝ) → 0 < R → R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP →
      E_cell P κ_GW R ((2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))) 1 /
        E_one_graviton P R ((2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))) < 1) ∧
    (∀ bY l : ℕ, 100 ≤ bY → 3 ≤ l → ∀ R : ℝ,
      0 < R → R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP →
      (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ)) * R < P.lP) ∧
    (∀ bY l : ℕ, 100 ≤ bY → 5 ≤ l → ∀ R : ℝ,
      0 < R → R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP →
      P.E_BH R / E_one_graviton P R ((2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))) < 1) ∧
    (∀ bY l P_echo : ℕ, 100 ≤ bY → 1 ≤ l → 1 ≤ P_echo → ∀ R T : ℝ,
      R ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP → 0 ≤ T → P.c * T ≤ (10 : ℝ) ^ (61 : ℝ) * P.lP →
      let h_l : ℝ := (2 : ℝ) ^ (-((bY * l : ℕ) : ℝ))
      Real.log ((10 : ℝ) ^ (61 : ℝ)) < (P_echo : ℝ) * Real.exp (h_l ^ (-(1 / 25 : ℝ))) ∧
      Real.log ((10 : ℝ) ^ (61 : ℝ)) < 6 * (P_echo : ℝ) * (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ))) ∧
      1 + R * P.c * T / (Real.pi * P.lP ^ 2) < (2 : ℝ) ^ (h_l ^ (-(1 / 10 : ℝ)))) ∧
    (∀ R0 L h0 cS αS : ℝ, 0 < R0 → 0 < L → 0 < h0 → 0 < cS → 0 < αS →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h : ℝ, 0 < h → h ≤ h0 →
        Real.pi * (R0 * Real.exp (-((n : ℝ) * L)) / P.lP) ^ 2 < cS * h ^ (-αS)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R0 L hR0 hL
    constructor
    · intro hinf
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 / L) * Real.log (R0 / P.lambda_Ce))
      have hlt := (dss_below_cutoff_iff hR0 hL P.lambda_Ce_pos).mpr hn
      linarith [hinf n]
    · intro hinf
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 / L) * Real.log (R0 / P.lP))
      have hlt := (dss_below_cutoff_iff hR0 hL P.lP_pos).mpr hn
      linarith [hinf n]
  · intro bY l hbY hl κ_GW R hκp hκl hRp hRs
    exact f390_year1_solar_sub_single_graviton P hκp hκl hRp hRs hbY hl
  · intro bY l hbY hl κ_GW R hκp hκl hRp hRh
    exact f390_year2_hubble_sub_single_graviton P hκp hκl hRp hRh hbY hl
  · intro bY l hbY hl R hRp hRh
    exact f390_year3_hubble_sub_planck_wavelength P hRp hRh hbY hl
  · intro bY l hbY hl R hRp hRh
    exact f390_year5_hubble_global_sub_single_graviton P hRp hRh hbY hl
  · intro bY l P_echo hbY hl hP R T hRh hTnn hTh
    exact ⟨f390_year1_cycles_exceed_hubble_efolds hbY hl hP,
           f390_plate_efolds_exceed_hubble hbY hl hP,
           f390_year1_plate_macros_exceed_hubble_ml P hRh hTnn hTh hbY hl⟩
  · intro R0 L h0 cS αS hR0 hL hh0 hcS hαS
    exact shrinking_ball_tape_impossible P hR0 hL hh0 hcS hαS

/-- Conditional UV-regular asymptotically flat collapse model: explicitly postulates
Planck curvature regularity (`L_curv_min ≥ ℓ_P`), completeness of `ℐ⁺` (yielding the
Penrose--Hawking ADM horizon area ceiling under Axiom A1), and the Tier-I minimal
kugelblitz Compton criterion (`u_max ≥ 1 → M_ADM ≥ m_P / √2`). Kept strictly separate from
`refute_f390_unconditional` to prevent circularity. -/
structure UVRegularCollapse (P : PhysConsts) where
  /-- Total finite ADM mass `M_ADM > 0`. -/
  M_ADM : ℝ
  /-- Peak gravitational compactness `u_max ≥ 0`. -/
  u_max : ℝ
  /-- Minimum achieved curvature length scale `L_curv_min ≥ ℓ_P` (UV-regularity postulate). -/
  L_curv_min : ℝ
  /-- Horizon area `A_hor`. -/
  A_hor : ℝ
  M_pos : 0 < M_ADM
  u_nonneg : 0 ≤ u_max
  /-- Conditional UV curvature regularity postulate. -/
  uv_planck_floor : P.lP ≤ L_curv_min
  /-- Tier I Compton-saturation kugelblitz criterion. -/
  kugelblitz_criterion : 1 ≤ u_max → P.mP / Real.sqrt 2 ≤ M_ADM
  /-- Horizon area bounds (zero if untrapped; `[8πℓ_P², 4π R_s(M_ADM)²]` if trapped with
  complete `ℐ⁺`). -/
  area_untrapped : u_max < 1 → A_hor = 0
  area_trapped : 1 ≤ u_max →
    8 * Real.pi * P.lP ^ 2 ≤ A_hor ∧ A_hor ≤ 4 * Real.pi * (P.R_s M_ADM) ^ 2

/-- Three mutually exclusive, exhaustive non-singular physical collapse regimes replacing
OpenAI Family 390 Paper VI's five singular classical regimes under UV regularity. -/
inductive CollapseRegime
  | subcriticalDispersion
  | visiblePairProductionBurst
  | regularStretchedHorizonBH
deriving DecidableEq

/-- Predicate characterizing each of the three non-singular collapse regimes. -/
def inRegime {P : PhysConsts} (C : UVRegularCollapse P) : CollapseRegime → Prop
  | .subcriticalDispersion => C.u_max < 1 ∧ P.lambda_Ce < C.L_curv_min
  | .visiblePairProductionBurst => C.u_max < 1 ∧ P.lP ≤ C.L_curv_min ∧ C.L_curv_min ≤ P.lambda_Ce
  | .regularStretchedHorizonBH => 1 ≤ C.u_max ∧ P.mP / Real.sqrt 2 ≤ C.M_ADM

/-- Conditional Classification Theorem (Three-Regime Non-Singular Collapse Trichotomy):
every `UVRegularCollapse P` lies in **exactly one** of the three non-singular regimes, with
uniform Kretschmann bound `L_curv_min⁻⁴ ≤ ℓ_P⁻⁴` and uniform ADM horizon area bound
`A_hor ≤ 4 π R_s(M_ADM)²`. -/
theorem three_regime_collapse_trichotomy (P : PhysConsts) (C : UVRegularCollapse P) :
    (∃! r : CollapseRegime, inRegime C r) ∧
    (C.L_curv_min ^ (-4 : ℤ) ≤ P.lP ^ (-4 : ℤ)) ∧
    (C.A_hor ≤ 4 * Real.pi * (P.R_s C.M_ADM) ^ 2) := by
  have hcurv : C.L_curv_min ^ (-4 : ℤ) ≤ P.lP ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    have h4 : P.lP ^ 4 ≤ C.L_curv_min ^ 4 :=
      pow_le_pow_left₀ (le_of_lt P.lP_pos) C.uv_planck_floor 4
    have h4' : P.lP ^ (4 : ℤ) ≤ C.L_curv_min ^ (4 : ℤ) := by exact_mod_cast h4
    exact inv_anti₀ (by positivity [P.lP_pos]) h4'
  have harea : C.A_hor ≤ 4 * Real.pi * (P.R_s C.M_ADM) ^ 2 := by
    by_cases hu : C.u_max < 1
    · rw [C.area_untrapped hu]
      positivity [Real.pi_pos]
    · push Not at hu
      exact (C.area_trapped hu).2
  have hex : ∃! r : CollapseRegime, inRegime C r := by
    by_cases hu : C.u_max < 1
    · by_cases hL : P.lambda_Ce < C.L_curv_min
      · refine ⟨.subcriticalDispersion, ⟨hu, hL⟩, ?_⟩
        rintro (_ | _ | _) hr
        · rfl
        · linarith [hr.2.2]
        · linarith [hr.1]
      · push Not at hL
        refine ⟨.visiblePairProductionBurst, ⟨hu, C.uv_planck_floor, hL⟩, ?_⟩
        rintro (_ | _ | _) hr
        · linarith [hr.2]
        · rfl
        · linarith [hr.1]
    · push Not at hu
      have hM : P.mP / Real.sqrt 2 ≤ C.M_ADM := C.kugelblitz_criterion hu
      refine ⟨.regularStretchedHorizonBH, ⟨hu, hM⟩, ?_⟩
      rintro (_ | _ | _) hr
      · linarith [hr.1]
      · linarith [hr.1]
      · rfl
  exact ⟨hex, hcurv, harea⟩

/-- Uniform (non-vacuous) consequences across ALL `UVRegularCollapse P` events:
(i) exact trichotomy for every collapse `C`;
(ii) uniform Kretschmann ceiling `ℓ_P⁻⁴` independent of `C`;
(iii) uniform ADM area ceiling `4 π R_s(M)²` across all `C` with `M_ADM ≤ M`; and
(iv) uniform minimal kugelblitz mass and area floor whenever a horizon forms. -/
theorem uv_regular_collapse_classification (P : PhysConsts) :
    (∀ C : UVRegularCollapse P, ∃! r : CollapseRegime, inRegime C r) ∧
    (∀ C : UVRegularCollapse P, C.L_curv_min ^ (-4 : ℤ) ≤ P.lP ^ (-4 : ℤ)) ∧
    (∀ M : ℝ, 0 < M → ∀ C : UVRegularCollapse P, C.M_ADM ≤ M →
      C.A_hor ≤ 4 * Real.pi * (P.R_s M) ^ 2) ∧
    (∀ C : UVRegularCollapse P, 1 ≤ C.u_max →
      P.mP / Real.sqrt 2 ≤ C.M_ADM ∧ 8 * Real.pi * P.lP ^ 2 ≤ C.A_hor) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C; exact (three_regime_collapse_trichotomy P C).1
  · intro C; exact (three_regime_collapse_trichotomy P C).2.1
  · intro M _ C hMle
    have h1 := (three_regime_collapse_trichotomy P C).2.2
    have hRs_le : P.R_s C.M_ADM ≤ P.R_s M := by
      unfold R_s
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMle (by positivity [P.G_pos])) (by positivity [P.c_pos])
    have hRs2 : (P.R_s C.M_ADM) ^ 2 ≤ (P.R_s M) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (P.R_s_pos C.M_pos)) hRs_le 2
    nlinarith [Real.pi_pos]
  · intro C hu
    exact ⟨C.kugelblitz_criterion hu, (C.area_trapped hu).1⟩

/-- Replacement Theorem (Finite-Depth Echo Amplification Window): salvages the physically valid
regime of classical DSS wave focusing — whenever `R₀ > ƛ_{C,e}` and `L > 0`, a finite nonzero
pure-vacuum echo window `0 ≤ n ≤ L⁻¹ ln(R₀ / ƛ_{C,e})` exists strictly before gravitational
pair-creation vacuum breakdown, followed by a strictly larger finite window up to `ℓ_P`. -/
theorem finite_echo_amplification_window (P : PhysConsts) {R0 L : ℝ}
    (hL : 0 < L) (hR0 : P.lambda_Ce < R0) (hme_lt : P.m_e < P.mP) :
    0 < (1 / L) * Real.log (R0 / P.lambda_Ce) ∧
    (1 / L) * Real.log (R0 / P.lambda_Ce) < (1 / L) * Real.log (R0 / P.lP) ∧
    (∀ n : ℕ, (n : ℝ) ≤ (1 / L) * Real.log (R0 / P.lambda_Ce) →
      P.lambda_Ce ≤ R0 * Real.exp (-((n : ℝ) * L))) := by
  have hR0pos : 0 < R0 := lt_trans P.lambda_Ce_pos hR0
  have hpos1 : 0 < (1 / L) * Real.log (R0 / P.lambda_Ce) :=
    mul_pos (one_div_pos.mpr hL) (Real.log_pos ((one_lt_div P.lambda_Ce_pos).mpr hR0))
  have hgap := pair_echo_cap_before_planck P hR0pos hL hme_lt
  have hlt : (1 / L) * Real.log (R0 / P.lambda_Ce) < (1 / L) * Real.log (R0 / P.lP) := by
    linarith [hgap.1, hgap.2]
  refine ⟨hpos1, hlt, ?_⟩
  intro n hn
  by_contra hlt'
  push Not at hlt'
  have hgt := (dss_below_cutoff_iff hR0pos hL P.lambda_Ce_pos).mp hlt'
  linarith

end UnconditionalRefutationAndClassification

end NoNakedSingularities
