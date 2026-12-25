import Conjectures.KoiranRealTau.Analysis
import Conjectures.KoiranRealTau.Exponents
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Finite difference quotients of `g` converge to its derivatives
-/

namespace KoiranRealTau

open Complex Filter Topology Finset fwdDiff

noncomputable section

lemma cw_pow_sum {n m : ℕ} (hm : m ≤ n) :
    ∑ i ∈ range (n + 1), (cw n i : ℝ) * (i : ℝ) ^ m = if m = n then (n.factorial : ℝ) else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) (fun r : ℝ => r ^ m) n 0
  have e : ∑ i ∈ range (n + 1), (cw n i : ℝ) * (i : ℝ) ^ m =
      Δ_[(1 : ℝ)]^[n] (fun r : ℝ => r ^ m) 0 := by
    rw [h]
    refine sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, cw, nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  split_ifs with hmn
  · subst hmn
    rw [fwdDiff_iter_eq_factorial]; simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hm hmn)]; simp

lemma D_real (s : ℝ) : D (s : ℂ) = ((1 + Real.exp (Real.exp s) : ℝ) : ℂ) := by
  rw [D]; push_cast
  rw [← ofReal_exp, ← ofReal_exp]

lemma D_ne_zero_real (s : ℝ) : D (s : ℂ) ≠ 0 := by
  rw [D_real]; exact ofReal_ne_zero.2 (by positivity)

lemma g_analyticAt {z : ℂ} (hz : D z ≠ 0) : AnalyticAt ℂ g z :=
  (D_differentiable.analyticAt z).inv hz

lemma iteratedDeriv_real (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => g (x : ℂ)) = fun s : ℝ => iteratedDeriv n g (s : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hd : DifferentiableAt ℂ (iteratedDeriv n g) (s : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((g_analyticAt (D_ne_zero_real s)).iterated_deriv n).differentiableAt
    rw [iteratedDeriv_succ]
    exact hd.hasDerivAt.comp_ofReal.deriv

lemma contDiff_gReal (n : ℕ) : ContDiff ℝ n (fun x : ℝ => g (x : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℂ n g (x : ℂ) := (g_analyticAt (D_ne_zero_real x)).contDiffAt
  exact (h1.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt

/-- The weighted combination of values. -/
def Sg (n : ℕ) (t h : ℝ) : ℂ :=
  ∑ i ∈ range (n + 1), (cw n i : ℂ) * g ((t + i * h : ℝ) : ℂ)

lemma Sg_taylor (n : ℕ) (t h : ℝ) :
    Sg n t h = ∑ i ∈ range (n + 1), (cw n i : ℂ) *
        ((fun x : ℝ => g (x : ℂ)) (t + i * h) -
         taylorWithinEval (fun x : ℝ => g (x : ℂ)) n Set.univ t (t + i * h))
      + (h ^ n : ℝ) * iteratedDeriv n g (t : ℂ) := by
  have e1 : ∑ i ∈ range (n + 1), (cw n i : ℂ) * taylorWithinEval (fun x : ℝ => g (x : ℂ)) n Set.univ t (t + i * h) =
      (h ^ n : ℝ) * iteratedDeriv n g (t : ℂ) := by
    simp_rw [taylor_within_apply, iteratedDerivWithin_univ, iteratedDeriv_real]
    have : ∀ i : ℕ, (cw n i : ℂ) * ∑ k ∈ range (n + 1),
        (((k.factorial : ℝ)⁻¹ * (t + i * h - t) ^ k) • iteratedDeriv k g (t : ℂ)) =
        ∑ k ∈ range (n + 1), ((cw n i : ℂ) * (i : ℂ) ^ k) *
          (((k.factorial : ℂ)⁻¹ * (h : ℂ) ^ k) * iteratedDeriv k g (t : ℂ)) := by
      intro i
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.real_smul]
      push_cast
      ring
    simp_rw [this]
    rw [sum_comm]
    have h2 : ∀ k ∈ range (n + 1), ∑ i ∈ range (n + 1), ((cw n i : ℂ) * (i : ℂ) ^ k) *
          (((k.factorial : ℂ)⁻¹ * (h : ℂ) ^ k) * iteratedDeriv k g (t : ℂ)) =
        (if k = n then (n.factorial : ℂ) else 0) *
          (((k.factorial : ℂ)⁻¹ * (h : ℂ) ^ k) * iteratedDeriv k g (t : ℂ)) := by
      intro k hk
      rw [← sum_mul]
      congr 1
      have := cw_pow_sum (Nat.lt_succ_iff.1 (mem_range.1 hk))
      have := congrArg (fun x : ℝ => (x : ℂ)) this
      simp only [ofReal_sum, ofReal_mul, ofReal_intCast, ofReal_natCast, ofReal_pow] at this
      rw [this]
      split_ifs <;> simp
    rw [sum_congr rfl h2, sum_eq_single n]
    · have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      simp only [ite_true]
      push_cast
      field_simp
    · intro k _ hk; simp [hk]
    · intro hn; exact absurd (mem_range.2 (Nat.lt_succ_self n)) hn
  have : Sg n t h = ∑ i ∈ range (n + 1), (cw n i : ℂ) * (fun x : ℝ => g (x : ℂ)) (t + i * h) := rfl
  rw [this, ← e1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma tendsto_of_isLittleO {F : ℝ → ℂ} (n : ℕ)
    (hF : F =o[𝓝[>] 0] fun h : ℝ => h ^ n) :
    Tendsto (fun h : ℝ => ((h ^ n : ℝ) : ℂ)⁻¹ * F h) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 := hF.norm_norm.tendsto_div_nhds_zero
  refine h1.congr' ?_
  filter_upwards with h
  rw [norm_mul, norm_inv, norm_real, div_eq_inv_mul, Real.norm_eq_abs]

lemma Sg_tendsto (n : ℕ) (t : ℝ) :
    Tendsto (fun h : ℝ => ((h ^ n : ℝ) : ℂ)⁻¹ * Sg n t h) (𝓝[>] 0)
      (𝓝 (iteratedDeriv n g (t : ℂ))) := by
  set f : ℝ → ℂ := fun x => g (x : ℂ) with hf
  have hlo := taylor_isLittleO_univ (contDiff_gReal n) (x₀ := t)
  rw [← hf] at hlo
  have hr : ∀ i ∈ range (n + 1), Tendsto
      (fun h : ℝ => ((h ^ n : ℝ) : ℂ)⁻¹ * ((cw n i : ℂ) *
        (f (t + i * h) - taylorWithinEval f n Set.univ t (t + i * h)))) (𝓝[>] 0) (𝓝 0) := by
    intro i _
    have hlit : (fun h : ℝ => f (t + i * h) - taylorWithinEval f n Set.univ t (t + i * h))
        =o[𝓝[>] 0] fun h : ℝ => h ^ n := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [taylorWithinEval_self]
      have hmap : Tendsto (fun h : ℝ => t + i * h) (𝓝[>] 0) (𝓝 t) := by
        have : Tendsto (fun h : ℝ => t + i * h) (𝓝 0) (𝓝 (t + i * 0)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have h1 := hlo.comp_tendsto hmap
      have h2 : (fun h : ℝ => (t + i * h - t) ^ n) =O[𝓝[>] 0] fun h : ℝ => h ^ n := by
        refine Asymptotics.IsBigO.of_bound ((i : ℝ) ^ n) ?_
        refine Filter.Eventually.of_forall fun h => ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show t + i * h - t = i * h by ring, mul_pow,
          abs_mul, abs_pow, Nat.abs_cast, abs_pow]
      exact h1.trans_isBigO h2
    have := tendsto_of_isLittleO n (hlit.const_mul_left (cw n i : ℂ)) 
    simpa [mul_left_comm] using this
  have hsum := tendsto_finsetSum (range (n + 1)) hr
  rw [sum_const_zero] at hsum
  have := hsum.add_const (iteratedDeriv n g (t : ℂ))
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : ((h ^ n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pow_ne_zero _ (ne_of_gt hh))
  rw [Sg_taylor, mul_add, ← mul_sum, inv_mul_cancel_left₀ hh']

end

end KoiranRealTau
