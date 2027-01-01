import Ising.PaperII.Planar.Onsager.Definitions
import Ising.PaperII.Arithmetic.SpinReversal.Onsager

set_option autoImplicit false

/-!
# Onsager's formula: the analytic part (stage P2U)

* `p2U_x_pos`, `p2U_x_limit`: the `2 × 2` amplitude grows like the `m`-th power of the largest
  eigenvalue, for every momentum in the open interval `(0, π)`;
* `p2U_riemann`: the sum over the momenta is a midpoint Riemann sum;
* `p2U_angular`: the remaining integral is Onsager's double integral.

Notation in the comments: `p = cosh 2K₁ - sinh 2K₁ cos θ`, `r = cosh 2K₁ + sinh 2K₁ cos θ`,
`s = sinh 2K₁ sin θ` are the entries of `d`, with `p r - s² = 1`; `t = tanh K₂`.
-/

open Finset Matrix Filter Topology MeasureTheory

namespace Ising3D

/-! ### The entries of `d` and the largest eigenvalue -/

/-- `|sinh 2K₁ cos θ| < cosh 2K₁`, so the diagonal entries of `d` are positive, and `det d = 1`. -/
theorem p2U_entries (K₁ θ : ℝ) :
    0 < Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ ∧
      0 < Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ ∧
      (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ) *
        (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ) =
          1 + (Real.sinh (2 * K₁) * Real.sin θ) ^ 2 := by
  have hc := Real.cosh_pos (2 * K₁)
  have e1 := Real.cosh_sq (2 * K₁)
  have e2 := Real.sin_sq_add_cos_sq θ
  have h : (Real.sinh (2 * K₁) * Real.cos θ) ^ 2 < Real.cosh (2 * K₁) ^ 2 := by
    rw [e1, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (Real.sinh (2 * K₁))) (sq_nonneg (Real.sin θ))]
  have h2 := abs_lt_of_sq_lt_sq' h hc.le
  refine ⟨by linarith [h2.2], by linarith [h2.1], ?_⟩
  linear_combination e1 - Real.sinh (2 * K₁) ^ 2 * e2

/-- The discriminant `tr² - 4t²` of the characteristic polynomial of `τ d` is at least
`(p - t² r)²`. -/
theorem p2U_disc (K₁ K₂ θ : ℝ) :
    ((Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ) -
        Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)) ^ 2 ≤
      p2U_tr K₁ K₂ θ ^ 2 - 4 * Real.tanh K₂ ^ 2 := by
  have h := (p2U_entries K₁ θ).2.2
  have h1 : 0 ≤ Real.tanh K₂ ^ 2 * (Real.sinh (2 * K₁) * Real.sin θ) ^ 2 := by positivity
  rw [p2U_tr]
  linear_combination 4 * h1 - 4 * Real.tanh K₂ ^ 2 * h

/-- `λ² = tr · λ - t²`. -/
theorem p2U_lam_root (K₁ K₂ θ : ℝ) :
    p2U_lam K₁ K₂ θ ^ 2 = p2U_tr K₁ K₂ θ * p2U_lam K₁ K₂ θ - Real.tanh K₂ ^ 2 := by
  have h := Real.sq_sqrt ((sq_nonneg _).trans (p2U_disc K₁ K₂ θ))
  rw [p2U_lam]
  linear_combination h / 4

/-- The largest eigenvalue is at least the `(0, 0)` entry `p` of `τ d`. -/
theorem p2U_lam_ge (K₁ K₂ θ : ℝ) :
    Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ ≤ p2U_lam K₁ K₂ θ := by
  have h := (le_abs_self _).trans (Real.abs_le_sqrt (p2U_disc K₁ K₂ θ))
  rw [p2U_lam]
  have h2 : p2U_tr K₁ K₂ θ = (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ) +
    Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ) := rfl
  linarith

/-- The largest eigenvalue is positive, for all couplings and all `θ`. -/
theorem p2U_lam_pos (K₁ K₂ θ : ℝ) : 0 < p2U_lam K₁ K₂ θ :=
  (p2U_entries K₁ θ).1.trans_le (p2U_lam_ge K₁ K₂ θ)

/-- `θ ↦ log λ(θ)` is continuous on the whole line, also at criticality. -/
theorem p2U_log_lam_continuous (K₁ K₂ : ℝ) :
    Continuous fun θ : ℝ ↦ Real.log (p2U_lam K₁ K₂ θ) := by
  refine Continuous.log ?_ fun θ ↦ (p2U_lam_pos K₁ K₂ θ).ne'
  unfold p2U_lam p2U_tr
  fun_prop

/-! ### The amplitude of one pair of momenta -/

/-- The recursion for the first row `(x_m, y_m)` of `d (τ d)^m`. -/
theorem p2U_step (K₁ K₂ θ : ℝ) (m : ℕ) :
    (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ (m + 1)) 0 0 =
        (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 *
            (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ) +
          (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 *
            (Real.tanh K₂ ^ 2 * (Real.sinh (2 * K₁) * Real.sin θ)) ∧
      (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ (m + 1)) 0 1 =
        (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 * (Real.sinh (2 * K₁) * Real.sin θ) +
          (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 *
            (Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)) := by
  rw [pow_succ, ← Matrix.mul_assoc]
  generalize p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m = P
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, p2U_tau, p2U_d]

/-- `s = sinh 2K₁ sin θ ≥ 0`. -/
theorem p2U_s_nonneg (K₁ θ : ℝ) (h₁ : 0 ≤ K₁) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 ≤ Real.sinh (2 * K₁) * Real.sin θ :=
  mul_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.sin_pos_of_mem_Ioo hθ).le

/-- The first row of `d (τ d)^m`: the `(0, 0)` entry is positive, the `(0, 1)` entry is
nonnegative. -/
theorem p2U_row_pos (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (hθ : θ ∈ Set.Ioo 0 Real.pi) (m : ℕ) :
    0 < (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 ∧
      0 ≤ (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 := by
  obtain ⟨hp, hr, -⟩ := p2U_entries K₁ θ
  have hs := p2U_s_nonneg K₁ θ h₁ hθ
  induction m with
  | zero => simpa [p2U_d] using ⟨sub_pos.1 hp, hs⟩
  | succ m ih =>
    obtain ⟨hx, hy⟩ := ih
    obtain ⟨e1, e2⟩ := p2U_step K₁ K₂ θ m
    rw [e1, e2]
    exact ⟨by positivity, by positivity⟩

/-- The eigenvector identity `s x_m + (λ - p) y_m = s λ^{m+1}`. -/
theorem p2U_eigen (K₁ K₂ θ : ℝ) (m : ℕ) :
    (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 * (Real.sinh (2 * K₁) * Real.sin θ) +
        (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 *
          (p2U_lam K₁ K₂ θ - (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ)) =
      Real.sinh (2 * K₁) * Real.sin θ * p2U_lam K₁ K₂ θ ^ (m + 1) := by
  induction m with
  | zero =>
    simp [p2U_d]
    ring
  | succ m ih =>
    obtain ⟨e1, e2⟩ := p2U_step K₁ K₂ θ m
    have h := p2U_lam_root K₁ K₂ θ
    have h2 := (p2U_entries K₁ θ).2.2
    rw [p2U_tr] at h
    rw [e1, e2, pow_succ _ (m + 1)]
    generalize (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 = x at *
    generalize (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 = y at *
    linear_combination p2U_lam K₁ K₂ θ * ih - y * h - y * Real.tanh K₂ ^ 2 * h2

/-- The ratio bound `s y_m ≤ r x_m`. -/
theorem p2U_ratio (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (hθ : θ ∈ Set.Ioo 0 Real.pi) (m : ℕ) :
    Real.sinh (2 * K₁) * Real.sin θ * (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 ≤
      (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ) *
        (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 := by
  have h := (p2U_entries K₁ θ).2.2
  cases m with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, p2U_d, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  | succ m =>
    obtain ⟨hx, -⟩ := p2U_row_pos K₁ K₂ θ h₁ hθ m
    obtain ⟨e1, e2⟩ := p2U_step K₁ K₂ θ m
    rw [e1, e2]
    linear_combination hx - (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 * h

/-- **Two-sided bound** `c λ^{m+1} ≤ x_m ≤ λ^{m+1}` with `c > 0` independent of `m`. -/
theorem p2U_x_bounds (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c * p2U_lam K₁ K₂ θ ^ (m + 1) ≤ p2U_x K₁ K₂ θ m ∧
      p2U_x K₁ K₂ θ m ≤ p2U_lam K₁ K₂ θ ^ (m + 1) := by
  have hge := p2U_lam_ge K₁ K₂ θ
  obtain ⟨hp, hr, -⟩ := p2U_entries K₁ θ
  rcases (p2U_s_nonneg K₁ θ h₁ hθ).eq_or_lt with hs | hs
  · -- `K₁ = 0`: the matrix is diagonal and `λ = 1`
    have hK : K₁ = 0 := by
      rcases mul_eq_zero.1 hs.symm with h | h
      · linarith [Real.sinh_eq_zero.1 h]
      · exact absurd h (Real.sin_pos_of_mem_Ioo hθ).ne'
    subst hK
    have ht : Real.tanh K₂ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (Real.abs_tanh_lt_one K₂).le
    have hl : p2U_lam 0 K₂ θ = 1 := by
      have h1 : p2U_tr 0 K₂ θ ^ 2 - 4 * Real.tanh K₂ ^ 2 = (1 - Real.tanh K₂ ^ 2) ^ 2 := by
        simp [p2U_tr]
        ring
      rw [p2U_lam, h1, Real.sqrt_sq (by linarith)]
      simp [p2U_tr]
    have hx : ∀ m, p2U_x 0 K₂ θ m = 1 := by
      intro m
      induction m with
      | zero => simp [p2U_x, p2U_d]
      | succ m ih =>
        have e := (p2U_step 0 K₂ θ m).1
        rw [p2U_x] at ih
        rw [p2U_x, e, ih]
        simp
    exact ⟨1, one_pos, fun m ↦ by rw [hl, hx]; simp⟩
  · set s := Real.sinh (2 * K₁) * Real.sin θ with hsdef
    set p := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ with hpdef
    set r := Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ with hrdef
    have hlp : 0 ≤ p2U_lam K₁ K₂ θ - p := sub_nonneg.2 hge
    have hden : 0 < s ^ 2 + r * (p2U_lam K₁ K₂ θ - p) := by positivity
    refine ⟨s ^ 2 / (s ^ 2 + r * (p2U_lam K₁ K₂ θ - p)), by positivity, fun m ↦ ?_⟩
    have e := p2U_eigen K₁ K₂ θ m
    have hr2 := p2U_ratio K₁ K₂ θ h₁ hθ m
    obtain ⟨hx, hy⟩ := p2U_row_pos K₁ K₂ θ h₁ hθ m
    rw [← hsdef, ← hpdef] at e
    rw [← hsdef, ← hrdef] at hr2
    rw [p2U_x]
    generalize (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0 = x at *
    generalize (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 1 = y at *
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have h3 := mul_le_mul_of_nonneg_right hr2 hlp
      linear_combination h3 - s * e
    · refine le_of_mul_le_mul_left ?_ hs
      rw [← e]
      have h3 := mul_nonneg hy hlp
      linarith

/-- The `2 × 2` amplitude is positive. -/
theorem p2U_x_pos (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (hθ : θ ∈ Set.Ioo 0 Real.pi) (m : ℕ) :
    0 < p2U_x K₁ K₂ θ m := by
  have _ := h₂
  exact (p2U_row_pos K₁ K₂ θ h₁ hθ m).1

/-- `(1/m) log [d (τ d)^m]_{00} → log λ(θ)` as `m → ∞`. -/
theorem p2U_x_limit (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun m : ℕ ↦ Real.log (p2U_x K₁ K₂ θ m) / m) atTop
      (𝓝 (Real.log (p2U_lam K₁ K₂ θ))) := by
  obtain ⟨c, hc, hb⟩ := p2U_x_bounds K₁ K₂ θ h₁ hθ
  have hl := p2U_lam_pos K₁ K₂ θ
  set L := Real.log (p2U_lam K₁ K₂ θ) with hL
  have hlim : ∀ a : ℝ, Tendsto (fun m : ℕ ↦ L + a / (m : ℝ)) atTop (𝓝 L) := fun a ↦ by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (L + Real.log c)) (hlim L) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h := Real.log_le_log (by positivity) (hb m).1
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, ← hL] at h
    push_cast at h
    rw [le_div_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h := Real.log_le_log (p2U_x_pos K₁ K₂ θ h₁ h₂ hθ m) (hb m).2
    rw [Real.log_pow, ← hL] at h
    push_cast at h
    rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']
    linarith

/-! ### The midpoint Riemann sum -/

/-- Midpoint Riemann sums of a continuous function on `[0, π]`, mesh `π/q`. -/
theorem p2U_midpoint (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun q : ℕ ↦ Real.pi / (q : ℝ) * ∑ p : Fin q, f (p2U_mode q p)) atTop
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi, f θ)) := by
  have hpi := Real.pi_pos
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.continuousOn (s := Set.Icc 0 Real.pi))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.1 huc (ε / (2 * Real.pi)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨N + 1, fun q hq ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hNq : (N : ℝ) ≤ q := Nat.cast_le.2 (by omega)
  have hmesh : Real.pi / q ≤ δ := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  -- the nodes `kπ/q`
  set a : ℕ → ℝ := fun k ↦ k * (Real.pi / q) with ha
  have hstep : ∀ k, a (k + 1) - a k = Real.pi / q := fun k ↦ by
    simp only [ha]
    push_cast
    ring
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, f θ = ∑ k ∈ range q, ∫ θ in a k..a (k + 1), f θ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hf.intervalIntegrable _ _]
    congr 1
    · simp [ha]
    · simp only [ha]
      field_simp
  have hsum : Real.pi / (q : ℝ) * ∑ p : Fin q, f (p2U_mode q p) =
      ∑ k ∈ range q, ∫ _ in a k..a (k + 1), f ((2 * (k : ℝ) + 1) * Real.pi / (2 * q)) := by
    simp only [p2U_mode, intervalIntegral.integral_const, hstep, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f ((2 * (k : ℝ) + 1) * Real.pi / (2 * q))) q, mul_sum]
  have hbound : ∀ k ∈ range q,
      |(∫ _ in a k..a (k + 1), f ((2 * (k : ℝ) + 1) * Real.pi / (2 * q))) -
        ∫ θ in a k..a (k + 1), f θ| ≤ ε / (2 * Real.pi) * (Real.pi / q) := by
    intro k hk
    have hkq : (k : ℝ) + 1 ≤ q := by exact_mod_cast Finset.mem_range.1 hk
    have hm : 0 < Real.pi / q := by positivity
    have hle : a k ≤ a (k + 1) := by linarith [hstep k]
    have ha0 : 0 ≤ a k := by positivity
    have ha1 : a (k + 1) ≤ Real.pi := by
      have h1 := mul_le_mul_of_nonneg_right hkq hm.le
      rw [mul_div_cancel₀ _ hq0.ne'] at h1
      simpa [ha] using h1
    have hmid : (2 * (k : ℝ) + 1) * Real.pi / (2 * q) = a k + Real.pi / q / 2 := by
      simp only [ha]
      field_simp
    rw [← intervalIntegral.integral_sub (by simp) (hf.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * Real.pi)) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [← dist_eq_norm]
      have hs := hstep k
      refine hd _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ ?_
      · rw [hmid]; linarith
      · rw [hmid]; linarith
      · linarith [hx.1]
      · linarith [hx.2]
      · rw [hmid, Real.dist_eq, abs_le]
        constructor <;> linarith [hx.1, hx.2]
    · rw [hstep, abs_of_pos hm]
  rw [Real.dist_eq, hsum, hsplit, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum hbound).trans_lt ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have : (q : ℝ) * (ε / (2 * Real.pi) * (Real.pi / q)) = ε / 2 := by field_simp
  rw [this]
  linarith

/-- `(1/2q) Σ_{p<q} log λ(θ_p) → (1/2π) ∫_0^π log λ(θ) dθ` as `q → ∞`. -/
theorem p2U_riemann (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    Tendsto (fun q : ℕ ↦ 1 / (2 * (q : ℝ)) *
        ∑ p : Fin q, Real.log (p2U_lam K₁ K₂ (p2U_mode q p))) atTop
      (𝓝 (1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.log (p2U_lam K₁ K₂ θ))) := by
  have _ := h₁
  have _ := h₂
  refine ((p2U_midpoint _ (p2U_log_lam_continuous K₁ K₂)).const_mul (1 / (2 * Real.pi))).congr ?_
  intro q
  have hpi := Real.pi_ne_zero
  rw [← mul_assoc]
  congr 1
  field_simp

/-! ### The angular integral -/

/-- The elementary integral `∫_0^{2π} log(a - b cos φ) dφ = 2π log((a + √(a² - b²))/2)` for
`0 ≤ b ≤ a`, `a > 0`; the case `a = b` is included. -/
theorem p2U_log_integral (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : 0 < a) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (a - b * Real.cos φ) =
      2 * Real.pi * Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2) := by
  have hpi := Real.pi_pos
  set ρ : ℝ := (a + Real.sqrt (a ^ 2 - b ^ 2)) / 2 with hρ
  have hsq := Real.sq_sqrt (show 0 ≤ a ^ 2 - b ^ 2 by nlinarith)
  have hs0 := Real.sqrt_nonneg (a ^ 2 - b ^ 2)
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : 4 * ρ ^ 2 - 4 * a * ρ + b ^ 2 = 0 := by rw [hρ]; linear_combination hsq
  set r : ℝ := b / (2 * ρ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity), hρ]
    linarith
  have hrb : 2 * ρ * r = b := by rw [hr]; field_simp
  have hra : ρ * (1 + r ^ 2) = a := by
    rw [hr]
    field_simp
    linear_combination hρ1
  -- `a - b cos φ = ρ |e^{iφ} - r|²`
  have hnorm : ∀ φ : ℝ, a - b * Real.cos φ = ρ * ‖circleMap 0 1 φ - (r : ℂ)‖ ^ 2 := by
    intro φ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have e1 : (circleMap 0 1 φ - (r : ℂ)).re = Real.cos φ - r := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]
    have e2 : (circleMap 0 1 φ - (r : ℂ)).im = Real.sin φ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]
    rw [e1, e2]
    linear_combination (-1 : ℝ) * hra + Real.cos φ * hrb - ρ * Real.sin_sq_add_cos_sq φ
  have hae : ∀ᵐ φ : ℝ, Real.log (a - b * Real.cos φ) =
      Real.log ρ + 2 * Real.log ‖circleMap 0 1 φ - (r : ℂ)‖ := by
    refine p2N_sin_half_ae.mono fun φ hφ ↦ ?_
    have hcos : 0 < 1 - Real.cos φ := by rw [p2N_one_sub_cos]; positivity
    have hpos : 0 < a - b * Real.cos φ := by
      rcases hb.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [mul_pos h0 hcos]
    have hne : ‖circleMap 0 1 φ - (r : ℂ)‖ ^ 2 ≠ 0 := by
      intro h
      rw [hnorm, h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    rw [hnorm, Real.log_mul hρ0.ne' hne, Real.log_pow]
    push_cast
    rfl
  have hcirc : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 φ - (r : ℂ)‖ = 0 := by
    have h := circleAverage_log_norm_sub_const_eq_posLog (a := (r : ℂ))
    rw [Real.circleAverage_def, (Real.posLog_eq_zero_iff _).2
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_of_nonneg hr0]; exact hr1),
      smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  have hint : CircleIntegrable (fun z ↦ Real.log ‖z - (r : ℂ)‖) 0 1 := by fun_prop
  have hint2 : IntervalIntegrable (fun φ ↦ Real.log ‖circleMap 0 1 φ - (r : ℂ)‖) volume 0
      (2 * Real.pi) := hint
  rw [intervalIntegral.integral_congr_ae (hae.mono fun φ h _ ↦ h),
    intervalIntegral.integral_add (by simp) (hint2.const_mul 2), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hcirc]
  simp

/-- `cosh² K₂ · λ(θ) = (a + √(a² - b²))/2` with `a = cosh 2K₁ cosh 2K₂ - sinh 2K₁ cos θ` and
`b = sinh 2K₂`. -/
theorem p2U_symbol (K₁ K₂ θ : ℝ) :
    Real.cosh K₂ ^ 2 * p2U_lam K₁ K₂ θ =
      ((Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ) +
        Real.sqrt ((Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ) ^ 2 -
          Real.sinh (2 * K₂) ^ 2)) / 2 := by
  have hc := Real.cosh_pos K₂
  have e0 := Real.cosh_sq K₂
  have e1 : Real.cosh K₂ ^ 2 * p2U_tr K₁ K₂ θ =
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ := by
    rw [p2U_tr, Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul K₂]
    field_simp
    linear_combination (-(Real.sinh (2 * K₁) * Real.cos θ)) * e0
  have e2 : Real.sinh (2 * K₂) = 2 * Real.cosh K₂ ^ 2 * Real.tanh K₂ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    field_simp
  rw [← e1, e2, p2U_lam]
  have e3 : (Real.cosh K₂ ^ 2 * p2U_tr K₁ K₂ θ) ^ 2 - (2 * Real.cosh K₂ ^ 2 * Real.tanh K₂) ^ 2 =
      (Real.cosh K₂ ^ 2) ^ 2 * (p2U_tr K₁ K₂ θ ^ 2 - 4 * Real.tanh K₂ ^ 2) := by ring
  rw [e3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The inner integral of `log A` over the second angle is `2π log(cosh² K₂ · λ(θ))`. -/
theorem p2U_inner (K₁ K₂ θ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (p2N_A K₁ K₂ θ φ) =
      2 * Real.pi * (2 * Real.log (Real.cosh K₂) + Real.log (p2U_lam K₁ K₂ θ)) := by
  have hs2 : 0 ≤ Real.sinh (2 * K₂) := Real.sinh_nonneg_iff.2 (by linarith)
  have hA := (p2N_A_lower K₁ K₂ h₁ h₂ θ 0).2.2
  rw [p2N_A, Real.cos_zero, mul_one] at hA
  have hpos : 0 < Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) * Real.cos θ := by
    have h := (p2U_entries K₁ θ).1
    nlinarith [Real.one_le_cosh (2 * K₂), Real.cosh_pos (2 * K₁)]
  have hc := Real.cosh_pos K₂
  simp only [p2N_A]
  rw [p2U_log_integral _ _ hs2 (by linarith) hpos, ← p2U_symbol,
    Real.log_mul (by positivity) (p2U_lam_pos K₁ K₂ θ).ne', Real.log_pow]
  push_cast
  rfl

/-- `∫_0^{2π} log λ = 2 ∫_0^π log λ`, by the symmetry `θ ↦ 2π - θ`. -/
theorem p2U_double (K₁ K₂ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (p2U_lam K₁ K₂ θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.log (p2U_lam K₁ K₂ θ) := by
  have hc := p2U_log_lam_continuous K₁ K₂
  have hsym : ∀ θ, p2U_lam K₁ K₂ (2 * Real.pi - θ) = p2U_lam K₁ K₂ θ := fun θ ↦ by
    simp only [p2U_lam, p2U_tr, Real.cos_two_pi_sub]
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.log (p2U_lam K₁ K₂ θ)) (a := 0) (b := Real.pi) (2 * Real.pi)
  simp only [hsym, sub_zero] at h
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
    (hc.intervalIntegrable Real.pi (2 * Real.pi)), ← h]
  ring

/-- The single integral over the momentum is Onsager's double integral. -/
theorem p2U_angular (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    Real.log (2 * Real.cosh K₂) +
        1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.log (p2U_lam K₁ K₂ θ) =
      Real.log 2 + 1 / (8 * Real.pi ^ 2) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.log (p2N_A K₁ K₂ θ₁ θ₂) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hF := (p2N_log_A_integrable K₁ K₂ h₁ h₂).2.2
  have hF' := hF.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have e1 := p2N_iterated (fun θ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2)) hF
  dsimp only at e1
  have e2 : ∫ θ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
      Real.log (p2N_A K₁ K₂ θ.1 θ.2) =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        Real.log (p2N_A K₁ K₂ θ₁ θ₂) := by
    rw [intervalIntegral.integral_of_le hpi]
    simp only [intervalIntegral.integral_of_le hpi]
    rw [Measure.volume_eq_prod] at hF' ⊢
    exact setIntegral_prod _ hF'
  have hc := p2U_log_lam_continuous K₁ K₂
  rw [e1, e2]
  simp only [p2U_inner K₁ K₂ _ h₁ h₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const, p2U_double, smul_eq_mul,
    Real.log_mul two_ne_zero (Real.cosh_pos K₂).ne']
  have h := Real.pi_ne_zero
  field_simp
  ring

end Ising3D
