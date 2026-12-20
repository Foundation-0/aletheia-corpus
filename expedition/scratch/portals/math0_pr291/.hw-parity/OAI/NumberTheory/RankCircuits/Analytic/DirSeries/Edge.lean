module

public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries

/-! Nonvanishing on the line of absolute convergence via the 3+4+1 inequality. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.RankCircuits.DirSeries

open Complex Filter
open scoped Topology

variable (c : PP → ℝ) (nn : ∀ q, 0 ≤ c q)
    (ha : ∀ {σ : ℝ}, 1 < σ → Abs (fun q ↦ (c q : ℂ)) σ)

private def raw (s : ℂ) := exp (total (fun q ↦ (c q : ℂ)) s)

include ha in
private lemma log_sum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun q ↦ c q * Real.exp (-s.re * q.y) * Real.cos (s.im * q.y))
      (total (fun q ↦ (c q : ℂ)) s).re :=
  (Complex.hasSum_re (ha hs).hasSum).congr_fun (fun q ↦ by
    simp [term, Complex.exp_re, mul_assoc])

include nn ha in
private lemma three (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z.re = 1) :
    1 ≤ ‖raw c (1+x)‖ ^ 3 * ‖raw c (z+x)‖ ^ 4 * ‖raw c (2*z-1+x)‖ := by
  have hp : 1 < 1 + x := by cash
  have hz' : (2*z-1).re = 1 := by norm_num [hz]
  have h := (((log_sum c ha (1+x) (by simpa)).mul_left 3).add
    ((log_sum c ha (z+x) (by simpa [hz])).mul_left 4)).add
    (log_sum c ha (2*z-1+x) (by rwa [add_re, hz', ofReal_re]))
  simp only [raw, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.one_le_exp_iff, Nat.cast_ofNat]
  refine hasSum_le ?_ hasSum_zero h
  intro q
  simp only [add_re, hz', hz, one_re, ofReal_re]
  simp
  rw [mul_assoc (2 : ℝ), Real.cos_two_mul]
  cash only [Real.exp_pos ((-x + -1) * q.y), nn q, (1 + Real.cos (z.im*q.y))^2]

include nn ha in
/-- For nonnegative logarithmic coefficients, a single pole at one
rules out zeros everywhere else on the same vertical line. -/
theorem edge {f : ℂ → ℂ}
    (d : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ f s)
    (nz : f 1 ≠ 0)
    (hvf : ∀ {s : ℂ}, 1 < s.re → f s = (s - 1) * exp (total (fun q ↦ (c q : ℂ)) s))
    {z : ℂ} (hz : z.re = 1) : f z ≠ 0 := by
  intro hz0
  let w := 2*z-1
  have hw : w.re = 1 := by norm_num [w,hz]
  have hn : z-1 ≠ 0 := sub_ne_zero.mpr (fun e => nz (e ▸ hz0))
  have hn' : w-1 ≠ 0 := by
    rw [show w-1 = 2*(z-1) by unfold w; ring]
    exact mul_ne_zero (by norm_num) hn
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by simpa using ht.ofReal
  have ht'' : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ofReal_ne_zero.mpr hx.ne'
  have shift (u : ℂ) : Tendsto (fun x : ℝ ↦ u+x) (𝓝[>] 0) (𝓝 u) :=
    by simpa using ht'.const_add u
  have slope := hasDerivAt_iff_tendsto_slope_zero.mp
    (d (s := z) (by cash)).hasDerivAt
  simp only [hz0, sub_zero, smul_eq_mul] at slope
  have left := (((shift z).sub_const 1).norm.pow 4).mul ((shift w).sub_const 1).norm
  have hb (u : ℂ) (hu : 0 < u.re) :=
    ((d hu).continuousAt.tendsto.comp (shift u)).norm
  have right := ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
    (hb w (by cash)))
  rw [zero_mul] at right
  have hp : 0 < ‖z-1‖ ^ 4 * ‖w-1‖ := by positivity
  refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  have hv (u : ℂ) (hu : u.re = 1) :=
    hvf (s := u+x) (by simpa [hu])
  rw [hv z hz, hv w hw, hv 1 one_re, add_sub_cancel_left]
  simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  exact (le_mul_of_one_le_right (by positivity) (three c nn ha x hx z hz)).trans
    (le_of_eq (by unfold w raw; field_simp))

end OAI.NumberTheory.RankCircuits.DirSeries
