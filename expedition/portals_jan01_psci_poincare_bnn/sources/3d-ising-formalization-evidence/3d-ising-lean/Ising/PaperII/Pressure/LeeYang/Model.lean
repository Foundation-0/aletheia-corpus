import Ising.PaperII.Pressure.LeeYang.Zeros

/-!
# Stage P2E: the finite-volume pressure and magnetization of the torus

Paper II, section 2 (`02-model.tex`): the strong-field bound (eq:model-strong-field), the
magnetization as the `h`-derivative of the finite-volume pressure (lines 118-124), the field
integral (lines 125-134, (eq:model-field-integral)), (eq:model-magnetization), (eq:model-mean);
section 5.3: (eq:magpos); section 6.5: the variance formula (lines 387-390); section 6.6: the
vanishing of the finite-volume magnetization at zero field by spin reversal (line 431).

All statements hold for every periodic cube of the library (`L ≥ 1`, with the convention of
`exAH_torusBonds` for `L = 1, 2`), hence for the paper's `L ≥ 3`.

* `p2E_psi_eq_log_Q`: (eq:model-pressure-Q), `ψ_V = 3K + h + V⁻¹ log Q_V(t, y)`;
* `p2E_Q_bounds`, `p2E_strong_field_bounds`, `p2E_strong_field_limit`,
  `p2E_strong_field_uniform`: (eq:model-strong-field) with the uniformity in the volume;
* `p2E_hasDerivAt_psi`, `p2E_deriv_psi`: `∂_h ψ_V = V⁻¹ ⟨Σ_i σ_i⟩`;
* `p2E_mean_minus`, `p2E_mag_eq_logDeriv`, `p2E_hasDerivAt_psi_logDeriv`: (eq:model-mean) and
  (eq:model-magnetization);
* `p2E_mag_le_one`, `p2E_neg_one_le_mag`, `p2E_magpos`: (eq:magpos);
* `p2E_continuous_mag`, `p2E_field_integral_finite`, `p2E_field_integral`: the two field
  integrals;
* `p2E_hasDerivAt_mag_variance`, `p2E_variance_nonneg`, `p2E_psi_second_deriv`,
  `p2E_mag_monotone`: the variance formula and `∂_h m ≥ 0`;
* `p2E_Z_neg`, `p2E_psi_neg`, `p2E_mag_neg`, `p2E_mag_zero_field`,
  `p2E_hasDerivAt_psi_zero_field`: spin reversal.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The weights -/

/-- The Boltzmann weight with the field term first. -/
theorem p2E_exp_eq_weight (L : ℕ) [NeZero L] (K h : ℝ) (S : Finset (InfraSite L)) :
    Real.exp (h * p2E_totalSpin L S +
      K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2)) =
      p2E_weight L K h S := by
  rw [p2E_weight, p2E_totalSpin, add_comm]

/-- The Boltzmann weight of the configuration with minus set `S` is
`e^{(3K + h) V} y^{p(S)} t^{|S|}`, `y = e^{-4K}`, `t = e^{-2h}`, `p(S) = 3|S| - e(S)`. -/
theorem p2E_weight_eq_monomial (L : ℕ) [NeZero L] (K h : ℝ) (S : Finset (InfraSite L)) :
    p2E_weight L K h S = Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
      (exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * Real.exp (-2 * h) ^ S.card) := by
  rw [p2E_weight, exAH_pt_sum_pair, exAH_pt_sum_site, exAE_y, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `Q_V(t, y) = Σ_S y^{p(S)} t^{|S|}` at a real point. -/
theorem p2E_QR_eval_eq_sum (L : ℕ) [NeZero L] (K t : ℝ) :
    (exAH_QR L K).eval t = ∑ S : Finset (InfraSite L),
      exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * t ^ S.card := by
  rw [exAH_pt_QR_eq_setPoly, anisoBS_setPoly, Finset.powerset_univ, eval_finsetSum]
  exact Finset.sum_congr rfl fun S _ ↦ eval_monomial

/-- `t ∂_t Q_V(t, y) = Σ_S |S| y^{p(S)} t^{|S|}` at a real point. -/
theorem p2E_QR_deriv_eval_eq_sum (L : ℕ) [NeZero L] (K t : ℝ) :
    t * (derivative (exAH_QR L K)).eval t = ∑ S : Finset (InfraSite L),
      (S.card : ℝ) * (exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * t ^ S.card) := by
  rw [exAH_pt_QR_eq_setPoly, anisoBS_setPoly, Finset.powerset_univ, derivative_sum,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [derivative_monomial, eval_monomial]
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- The thermal average of a nonnegative observable is nonnegative. -/
theorem p2E_gibbs_nonneg (L : ℕ) [NeZero L] (K h : ℝ) (A : Finset (InfraSite L) → ℝ)
    (hA : ∀ S, 0 ≤ A S) : 0 ≤ p2E_gibbs L K h A :=
  div_nonneg (Finset.sum_nonneg fun S _ ↦ mul_nonneg (hA S) (Real.exp_pos _).le)
    (exAH_Z_pos L K h).le

/-- The thermal average of an observable bounded by `c` is at most `c`. -/
theorem p2E_gibbs_le (L : ℕ) [NeZero L] (K h : ℝ) (A : Finset (InfraSite L) → ℝ) (c : ℝ)
    (hA : ∀ S, A S ≤ c) : p2E_gibbs L K h A ≤ c := by
  rw [p2E_gibbs, div_le_iff₀ (exAH_Z_pos L K h), p2E_Z_eq_sum_weight, Finset.mul_sum]
  exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (hA S) (Real.exp_pos _).le

/-- `⟨Σ_i σ_i⟩ = V - 2 ⟨|S|⟩`: the total spin is `V` minus twice the number of minus
spins. -/
theorem p2E_gibbs_totalSpin (L : ℕ) [NeZero L] (K h : ℝ) :
    p2E_gibbs L K h (p2E_totalSpin L) =
      (L : ℝ) ^ 3 - 2 * p2E_gibbs L K h fun S ↦ (S.card : ℝ) := by
  have hZ := (exAH_Z_pos L K h).ne'
  have h1 : ∑ S : Finset (InfraSite L), p2E_totalSpin L S * p2E_weight L K h S =
      (L : ℝ) ^ 3 * exAH_Z L K h -
        2 * ∑ S : Finset (InfraSite L), (S.card : ℝ) * p2E_weight L K h S := by
    rw [p2E_Z_eq_sum_weight, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [p2E_totalSpin, exAH_pt_sum_site]
    ring
  rw [p2E_gibbs, p2E_gibbs, h1]
  field_simp

/-! ### The pressure through `Q_V` and the strong-field bound -/

/-- **(eq:model-pressure-Q).** `ψ_V(y, h) = 3K + h + V⁻¹ log Q_V(t, y)`, `t = e^{-2h}`,
`y = e^{-4K}`, for all real `K`, `h`. -/
theorem p2E_psi_eq_log_Q (L : ℕ) [NeZero L] (K h : ℝ) :
    p2E_psi L K h =
      3 * K + h + Real.log ((exAH_QR L K).eval (Real.exp (-2 * h))) / (L : ℝ) ^ 3 := by
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hQ := p2E_QR_eval_pos L K (Real.exp (-2 * h)) (Real.exp_pos _)
  rw [p2E_psi, exAH_field_partition, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp,
    add_div, mul_div_cancel_right₀ _ hL0]

/-- For `K ≥ 0` (`0 < y ≤ 1`) and `t ≥ 0`: `1 ≤ Q_V(t, y) ≤ (1 + t)^V`. The lower bound keeps
only the all-plus configuration; the upper bound is the binomial estimate (`02`, lines
103-109). -/
theorem p2E_Q_bounds (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ (exAH_QR L K).eval t ∧ (exAH_QR L K).eval t ≤ (1 + t) ^ (L ^ 3) := by
  have hy0 : 0 ≤ exAE_y K := (Real.exp_pos _).le
  have hy1 : exAE_y K ≤ 1 := by
    rw [exAE_y]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [p2E_QR_eval_eq_sum]
  constructor
  · have h := Finset.single_le_sum (f := fun S : Finset (InfraSite L) ↦
      exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * t ^ S.card)
      (fun S _ ↦ mul_nonneg (pow_nonneg hy0 _) (pow_nonneg ht _)) (Finset.mem_univ ∅)
    simpa using h
  · have h := Finset.sum_pow_mul_eq_add_pow t 1 (Finset.univ : Finset (InfraSite L))
    rw [Finset.card_univ, exAH_pt_card_site, Finset.powerset_univ] at h
    rw [add_comm, ← h]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [one_pow, mul_one]
    exact mul_le_of_le_one_left (pow_nonneg ht _) (pow_le_one₀ hy0 hy1)

/-- **(eq:model-strong-field), first line.** For `K ≥ 0` and every real `h`,
`0 ≤ ψ_V(y, h) - h - 3K ≤ log(1 + e^{-2h})`. -/
theorem p2E_strong_field_bounds (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    0 ≤ p2E_psi L K h - h - 3 * K ∧
      p2E_psi L K h - h - 3 * K ≤ Real.log (1 + Real.exp (-2 * h)) := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3
  obtain ⟨hQ1, hQ2⟩ := p2E_Q_bounds L K hK (Real.exp (-2 * h)) (Real.exp_pos _).le
  have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
  have h1 : p2E_psi L K h - h - 3 * K =
      Real.log ((exAH_QR L K).eval (Real.exp (-2 * h))) / (L : ℝ) ^ 3 := by
    rw [p2E_psi_eq_log_Q]
    ring
  rw [h1]
  constructor
  · exact div_nonneg (Real.log_nonneg hQ1) hL0.le
  · rw [div_le_iff₀ hL0]
    have h2 := Real.log_le_log (by linarith) hQ2
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith

/-- **(eq:model-strong-field), second line.** For `K ≥ 0`,
`lim_{h → +∞} (ψ_V(y, h) - h) = 3K`. -/
theorem p2E_strong_field_limit (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun h : ℝ ↦ p2E_psi L K h - h) atTop (𝓝 (3 * K)) := by
  have h1 : Tendsto (fun h : ℝ ↦ Real.exp (-2 * h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h3 : Tendsto (fun h : ℝ ↦ Real.log (1 + Real.exp (-2 * h))) atTop
      (𝓝 (Real.log (1 + 0))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add h1)
  have h2 : Tendsto (fun h : ℝ ↦ 3 * K + Real.log (1 + Real.exp (-2 * h))) atTop
      (𝓝 (3 * K)) := by
    simpa using tendsto_const_nhds.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun h ↦ ?_)
    (fun h ↦ ?_)
  · have := (p2E_strong_field_bounds L K hK h).1
    dsimp only
    linarith
  · have := (p2E_strong_field_bounds L K hK h).2
    dsimp only
    linarith

/-- **The strong-field limit is uniform in the volume** (`02`, line 116): for `K ≥ 0` and
`ε > 0` there is `h₀` such that `|ψ_V(y, h) - h - 3K| ≤ ε` for all `h ≥ h₀` and all periodic
cubes. -/
theorem p2E_strong_field_uniform (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h → ∀ (L : ℕ) [NeZero L], |p2E_psi L K h - h - 3 * K| ≤ ε := by
  refine ⟨-(Real.log ε) / 2, fun h hh L _ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := p2E_strong_field_bounds L K hK h
  have h3 : Real.log (1 + Real.exp (-2 * h)) ≤ Real.exp (-2 * h) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp (-2 * h) by positivity)
    linarith
  have h4 : Real.exp (-2 * h) ≤ ε := by
    calc Real.exp (-2 * h) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
      _ = ε := Real.exp_log hε
  rw [abs_of_nonneg h1]
  linarith

/-! ### The magnetization -/

/-- **The magnetization per spin** (`02`, lines 118-124):
`∂ψ_V(y, h)/∂h = V⁻¹ ⟨Σ_{i ∈ Λ_L} σ_i⟩_{K,h}`, for all real `K`, `h`. -/
theorem p2E_hasDerivAt_psi (L : ℕ) [NeZero L] (K h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h')
      (p2E_gibbs L K h (p2E_totalSpin L) / (L : ℝ) ^ 3) h := by
  have h1 := (magMF_hasDerivAt_log_sum (Finset.univ : Finset (Finset (InfraSite L)))
    ⟨∅, Finset.mem_univ _⟩ (p2E_totalSpin L)
    (fun S ↦ K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2))
    h).div_const ((L : ℝ) ^ 3)
  simp only [p2E_exp_eq_weight] at h1
  exact h1

/-- `∂_h ψ_V = m_V`, in the form of a `deriv`. -/
theorem p2E_deriv_psi (L : ℕ) [NeZero L] (K h : ℝ) :
    deriv (fun h' : ℝ ↦ p2E_psi L K h') h = p2E_mag L K h := by
  exact (p2E_hasDerivAt_psi L K h).deriv

/-- **(eq:model-mean).** `t ∂_t Q_V(t, y)/Q_V(t, y) = Σ_S |S| t^{|S|} y^{p(S)}/Σ_S t^{|S|}
y^{p(S)}` is the mean number of minus spins, `⟨|S|⟩_{K,h}`, at `t = e^{-2h}`. -/
theorem p2E_mean_minus (L : ℕ) [NeZero L] (K h : ℝ) :
    Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
        (exAH_QR L K).eval (Real.exp (-2 * h)) =
      p2E_gibbs L K h fun S ↦ (S.card : ℝ) := by
  have hE : Real.exp ((3 * K + h) * (L : ℝ) ^ 3) ≠ 0 := (Real.exp_pos _).ne'
  rw [p2E_gibbs, p2E_Z_eq_sum_weight, p2E_QR_deriv_eval_eq_sum, p2E_QR_eval_eq_sum]
  simp only [p2E_weight_eq_monomial]
  have h1 : ∑ S : Finset (InfraSite L), (S.card : ℝ) *
      (Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
        (exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * Real.exp (-2 * h) ^ S.card)) =
      Real.exp ((3 * K + h) * (L : ℝ) ^ 3) * ∑ S : Finset (InfraSite L), (S.card : ℝ) *
        (exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) * Real.exp (-2 * h) ^ S.card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [h1, ← Finset.mul_sum, mul_div_mul_left _ _ hE]

/-- **(eq:model-magnetization)**, as an identity for the magnetization per spin:
`V⁻¹ ⟨Σ_i σ_i⟩ = 1 - (2/V) t ∂_t Q_V(t, y)/Q_V(t, y)`, `t = e^{-2h}`. -/
theorem p2E_mag_eq_logDeriv (L : ℕ) [NeZero L] (K h : ℝ) :
    p2E_mag L K h = 1 - 2 / (L : ℝ) ^ 3 *
      (Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
        (exAH_QR L K).eval (Real.exp (-2 * h))) := by
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [p2E_mag, p2E_gibbs_totalSpin, p2E_mean_minus, sub_div, div_self hL0]
  ring

/-- **(eq:model-magnetization).** `∂ψ_V(y, h)/∂h = 1 - (2/V) t ∂_t Q_V(t, y)/Q_V(t, y)` at
`t = e^{-2h}`, for all real `K`, `h`. -/
theorem p2E_hasDerivAt_psi_logDeriv (L : ℕ) [NeZero L] (K h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h')
      (1 - 2 / (L : ℝ) ^ 3 *
        (Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
          (exAH_QR L K).eval (Real.exp (-2 * h)))) h := by
  rw [← p2E_mag_eq_logDeriv]
  exact p2E_hasDerivAt_psi L K h

/-- The magnetization per spin is at most one. -/
theorem p2E_mag_le_one (L : ℕ) [NeZero L] (K h : ℝ) : p2E_mag L K h ≤ 1 := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3
  have h1 := p2E_gibbs_nonneg L K h (fun S ↦ (S.card : ℝ)) fun S ↦ Nat.cast_nonneg _
  rw [p2E_mag, p2E_gibbs_totalSpin, div_le_one hL0]
  linarith

/-- The magnetization per spin is at least minus one. -/
theorem p2E_neg_one_le_mag (L : ℕ) [NeZero L] (K h : ℝ) : -1 ≤ p2E_mag L K h := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3
  have h1 := p2E_gibbs_le L K h (fun S ↦ (S.card : ℝ)) ((L : ℝ) ^ 3) fun S ↦ by
    have h2 := Finset.card_le_univ S
    rw [exAH_pt_card_site] at h2
    exact_mod_cast h2
  rw [p2E_mag, p2E_gibbs_totalSpin, le_div_iff₀ hL0]
  linarith

/-- **(eq:magpos).** `∂_h ψ_V(y, h) = 1 - 2 t Q_V'(t, y)/(V Q_V(t, y)) ≤ 1`: the mean number
of minus spins is nonnegative. For all real `K`, `h`. -/
theorem p2E_magpos (L : ℕ) [NeZero L] (K h : ℝ) :
    deriv (fun h' : ℝ ↦ p2E_psi L K h') h =
        1 - 2 * Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
          ((L : ℝ) ^ 3 * (exAH_QR L K).eval (Real.exp (-2 * h))) ∧
      1 - 2 * Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
          ((L : ℝ) ^ 3 * (exAH_QR L K).eval (Real.exp (-2 * h))) ≤ 1 := by
  have hQ := (p2E_QR_eval_pos L K (Real.exp (-2 * h)) (Real.exp_pos _)).ne'
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h1 : deriv (fun h' : ℝ ↦ p2E_psi L K h') h =
      1 - 2 * Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
        ((L : ℝ) ^ 3 * (exAH_QR L K).eval (Real.exp (-2 * h))) := by
    rw [p2E_deriv_psi, p2E_mag_eq_logDeriv]
    field_simp
  refine ⟨h1, ?_⟩
  rw [← h1, p2E_deriv_psi]
  exact p2E_mag_le_one L K h

/-! ### The field integrals -/

/-- The magnetization per spin is a continuous function of the field. -/
theorem p2E_continuous_mag (L : ℕ) [NeZero L] (K : ℝ) :
    Continuous fun h : ℝ ↦ p2E_mag L K h := by
  have h1 : (fun h : ℝ ↦ p2E_mag L K h) = fun h ↦ 1 - 2 / (L : ℝ) ^ 3 *
      (Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
        (exAH_QR L K).eval (Real.exp (-2 * h))) := funext fun h ↦ p2E_mag_eq_logDeriv L K h
  rw [h1]
  have he : Continuous fun h : ℝ ↦ Real.exp (-2 * h) := by fun_prop
  exact continuous_const.sub (continuous_const.mul
    ((he.mul ((derivative (exAH_QR L K)).continuous.comp he)).div
      ((exAH_QR L K).continuous.comp he)
      fun h ↦ (p2E_QR_eval_pos L K _ (Real.exp_pos _)).ne'))

/-- **The finite field integral** (`02`, lines 125-129):
`∫_0^a (1 - ∂ψ_V/∂h) dh = a - ψ_V(y, a) + ψ_V(y, 0)` (the paper takes `a > 0`; the identity
holds for every real `a`). -/
theorem p2E_field_integral_finite (L : ℕ) [NeZero L] (K a : ℝ) :
    ∫ h in (0 : ℝ)..a, (1 - deriv (fun h' : ℝ ↦ p2E_psi L K h') h) =
      a - p2E_psi L K a + p2E_psi L K 0 := by
  have hfun : (fun h : ℝ ↦ 1 - deriv (fun h' : ℝ ↦ p2E_psi L K h') h) =
      fun h ↦ 1 - p2E_mag L K h := funext fun h ↦ by rw [p2E_deriv_psi]
  rw [hfun]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun h : ℝ ↦ h - p2E_psi L K h) (1 - p2E_mag L K x) x :=
    fun x _ ↦ (hasDerivAt_id' x).fun_sub (p2E_hasDerivAt_psi L K x)
  have hint : IntervalIntegrable (fun h : ℝ ↦ 1 - p2E_mag L K h) volume 0 a :=
    (continuous_const.sub (p2E_continuous_mag L K)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- **(eq:model-field-integral).** For `K ≥ 0` the function `1 - ∂ψ_V/∂h` is integrable on
`(0, ∞)` and `ψ_V(y, 0) = 3K + ∫_0^∞ (1 - ∂ψ_V(y, h)/∂h) dh`. -/
theorem p2E_field_integral (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun h : ℝ ↦ 1 - deriv (fun h' : ℝ ↦ p2E_psi L K h') h) (Set.Ioi 0) ∧
      p2E_psi L K 0 =
        3 * K + ∫ h in Set.Ioi (0 : ℝ), (1 - deriv (fun h' : ℝ ↦ p2E_psi L K h') h) := by
  have hfun : (fun h : ℝ ↦ 1 - deriv (fun h' : ℝ ↦ p2E_psi L K h') h) =
      fun h ↦ 1 - p2E_mag L K h := funext fun h ↦ by rw [p2E_deriv_psi]
  rw [hfun]
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun h : ℝ ↦ h - p2E_psi L K h) (1 - p2E_mag L K x) x :=
    fun x _ ↦ (hasDerivAt_id' x).fun_sub (p2E_hasDerivAt_psi L K x)
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 - p2E_mag L K x :=
    fun x _ ↦ sub_nonneg.2 (p2E_mag_le_one L K x)
  have hlim : Tendsto (fun h : ℝ ↦ h - p2E_psi L K h) atTop (𝓝 (-(3 * K))) := by
    have h1 := (p2E_strong_field_limit L K hK).neg
    refine h1.congr fun h ↦ ?_
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  ring

/-! ### The variance formula -/

/-- **The variance formula** (`06`, lines 387-389), first form: the `h`-derivative of the
magnetization per spin is `V⁻¹ (⟨M²⟩ - ⟨M⟩²)`, `M = Σ_i σ_i`. -/
theorem p2E_hasDerivAt_mag_variance (L : ℕ) [NeZero L] (K h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_mag L K h')
      ((p2E_gibbs L K h (fun S ↦ p2E_totalSpin L S ^ 2) -
        p2E_gibbs L K h (p2E_totalSpin L) ^ 2) / (L : ℝ) ^ 3) h := by
  have h1 := (magMF_hasDerivAt_ratio (Finset.univ : Finset (Finset (InfraSite L)))
    ⟨∅, Finset.mem_univ _⟩ (p2E_totalSpin L) (p2E_totalSpin L)
    (fun S ↦ K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2))
    h).div_const ((L : ℝ) ^ 3)
  simp only [p2E_exp_eq_weight] at h1
  refine HasDerivAt.congr_deriv (f := fun h' : ℝ ↦ p2E_mag L K h') h1 ?_
  simp only [p2E_gibbs, p2E_Z_eq_sum_weight, sq]

/-- The variance `⟨M²⟩ - ⟨M⟩² = ⟨(M - ⟨M⟩)²⟩` of the total spin is nonnegative. -/
theorem p2E_variance_nonneg (L : ℕ) [NeZero L] (K h : ℝ) :
    0 ≤ p2E_gibbs L K h (fun S ↦ p2E_totalSpin L S ^ 2) -
      p2E_gibbs L K h (p2E_totalSpin L) ^ 2 := by
  set m := p2E_gibbs L K h (p2E_totalSpin L) with hm
  have hZ := exAH_Z_pos L K h
  have h1 : 0 ≤ ∑ S : Finset (InfraSite L), (p2E_totalSpin L S - m) ^ 2 * p2E_weight L K h S :=
    Finset.sum_nonneg fun S _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have h2 : ∑ S : Finset (InfraSite L), (p2E_totalSpin L S - m) ^ 2 * p2E_weight L K h S =
      (∑ S : Finset (InfraSite L), p2E_totalSpin L S ^ 2 * p2E_weight L K h S) -
        2 * m * (∑ S : Finset (InfraSite L), p2E_totalSpin L S * p2E_weight L K h S) +
        m ^ 2 * exAH_Z L K h := by
    rw [p2E_Z_eq_sum_weight, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have h3 : ∑ S : Finset (InfraSite L), p2E_totalSpin L S * p2E_weight L K h S =
      m * exAH_Z L K h := by
    rw [hm, p2E_gibbs, div_mul_cancel₀ _ hZ.ne']
  have h4 : p2E_gibbs L K h (fun S ↦ p2E_totalSpin L S ^ 2) =
      (∑ S : Finset (InfraSite L), p2E_totalSpin L S ^ 2 * p2E_weight L K h S) /
        exAH_Z L K h := rfl
  rw [h4, sub_nonneg, le_div_iff₀ hZ]
  rw [h2, h3] at h1
  nlinarith [h1]

/-- **`∂_h² ψ_V = V⁻¹ Var(Σ_i σ_i)`** (`06`, lines 387-389), for all real `K`, `h`. -/
theorem p2E_psi_second_deriv (L : ℕ) [NeZero L] (K h : ℝ) :
    deriv (deriv fun h' : ℝ ↦ p2E_psi L K h') h =
      (p2E_gibbs L K h (fun S ↦ p2E_totalSpin L S ^ 2) -
        p2E_gibbs L K h (p2E_totalSpin L) ^ 2) / (L : ℝ) ^ 3 := by
  have hfun : (deriv fun h' : ℝ ↦ p2E_psi L K h') = fun h' ↦ p2E_mag L K h' :=
    funext fun h' ↦ p2E_deriv_psi L K h'
  rw [hfun]
  exact (p2E_hasDerivAt_mag_variance L K h).deriv

/-- **Hence `∂_h m ≥ 0`** (`06`, line 390): the finite-volume magnetization per spin is
nondecreasing in the field, and its derivative is nonnegative. -/
theorem p2E_mag_monotone (L : ℕ) [NeZero L] (K : ℝ) :
    Monotone (fun h : ℝ ↦ p2E_mag L K h) ∧
      ∀ h : ℝ, 0 ≤ deriv (fun h' : ℝ ↦ p2E_mag L K h') h := by
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  have hd : ∀ h : ℝ, 0 ≤ deriv (fun h' : ℝ ↦ p2E_mag L K h') h := fun h ↦ by
    rw [(p2E_hasDerivAt_mag_variance L K h).deriv]
    exact div_nonneg (p2E_variance_nonneg L K h) hL0
  exact ⟨monotone_of_deriv_nonneg
    (fun h ↦ (p2E_hasDerivAt_mag_variance L K h).differentiableAt) hd, hd⟩

/-! ### Spin reversal -/

/-- Spin reversal: `Z_V(K, -h) = Z_V(K, h)`. -/
theorem p2E_Z_neg (L : ℕ) [NeZero L] (K h : ℝ) : exAH_Z L K (-h) = exAH_Z L K h := by
  have hrec := p2E_QF_reciprocity L (exAE_y K) (Real.exp (-2 * -h)) (Real.exp_pos _).ne'
  rw [p2E_QF_real] at hrec
  have hinv : (Real.exp (-2 * -h))⁻¹ = Real.exp (-2 * h) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hinv] at hrec
  rw [exAH_field_partition, exAH_field_partition, hrec, ← mul_assoc, ← Real.exp_natCast_mul,
    ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- The finite-volume pressure is even in the field. -/
theorem p2E_psi_neg (L : ℕ) [NeZero L] (K h : ℝ) : p2E_psi L K (-h) = p2E_psi L K h := by
  rw [p2E_psi, p2E_psi, p2E_Z_neg]

/-- The finite-volume magnetization is odd in the field. -/
theorem p2E_mag_neg (L : ℕ) [NeZero L] (K h : ℝ) : p2E_mag L K (-h) = -p2E_mag L K h := by
  have h1 := (p2E_hasDerivAt_psi L K (-h)).comp h (hasDerivAt_neg h)
  have h3 : ((fun h' : ℝ ↦ p2E_psi L K h') ∘ Neg.neg) = fun h' ↦ p2E_psi L K h' :=
    funext fun h' ↦ p2E_psi_neg L K h'
  rw [h3] at h1
  have h4 := h1.unique (p2E_hasDerivAt_psi L K h)
  rw [p2E_mag, p2E_mag]
  linarith

/-- The finite-volume magnetization vanishes at zero field. -/
theorem p2E_mag_zero_field (L : ℕ) [NeZero L] (K : ℝ) : p2E_mag L K 0 = 0 := by
  have h := p2E_mag_neg L K 0
  rw [neg_zero] at h
  linarith

/-- **At each finite volume `∂_h ψ_V(y, 0) = 0` by spin reversal** (`06`, line 431). -/
theorem p2E_hasDerivAt_psi_zero_field (L : ℕ) [NeZero L] (K : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h') 0 0 := by
  have h := p2E_hasDerivAt_psi L K 0
  have h0 : p2E_gibbs L K 0 (p2E_totalSpin L) / (L : ℝ) ^ 3 = 0 := p2E_mag_zero_field L K
  rwa [h0] at h

end

end Ising3D
