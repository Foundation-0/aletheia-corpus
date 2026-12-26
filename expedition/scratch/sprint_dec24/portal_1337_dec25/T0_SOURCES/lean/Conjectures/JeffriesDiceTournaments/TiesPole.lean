import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Jeffries dice ties: pole part of the kernel in the coordinate

`exists_divisor`, `pole_part` (`K(s v) s'(v) = 2/v + Γ(v)` with `Γ` analytic when
`K = 2/u + k`), the kernel `Kc u = (e^u+1)/(e^u-1) = coth(u/2)` and `Kc_pole`
(`Kc u = 2/u + k u`, `k` analytic).
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- Divide an analytic function vanishing at `0` by `v`. -/
theorem exists_divisor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 = deriv f 0 ∧ ∀ v, f v = v * q v := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨dslope f 0, hp.has_fpower_series_dslope_fslope.analyticAt, ?_, fun v => ?_⟩
  · rw [dslope_same]
  · have a := sub_smul_dslope f 0 v
    simp only [sub_zero, smul_eq_mul, h0] at a
    linear_combination -a

/-- Pole part of `K(s v) s'(v)`: if `K = 2/u + k` with `k` analytic and `s` is an analytic
change of variable with `s 0 = 0`, `s'(0) ≠ 0`, then `K(s v) s'(v) = 2/v + Γ(v)` with `Γ` analytic. -/
theorem pole_part {s k : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hs1 : deriv s 0 ≠ 0)
    (hk : AnalyticAt ℂ k 0) :
    ∃ Γ : ℂ → ℂ, AnalyticAt ℂ Γ 0 ∧ ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 →
      (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v := by
  obtain ⟨q, hq, hq0, hsq⟩ := exists_divisor hs hs0
  have hq0' : q 0 ≠ 0 := by rw [hq0]; exact hs1
  have hqne : ∀ᶠ v in 𝓝 (0:ℂ), q v ≠ 0 := hq.continuousAt.eventually_ne hq0'
  have hderiv : ∀ᶠ v in 𝓝 (0:ℂ), deriv s v = q v + v * deriv q v := by
    have : ∀ᶠ v in 𝓝 (0:ℂ), s =ᶠ[𝓝 v] fun x => x * q x := by
      exact Eventually.of_forall (fun v => Eventually.of_forall (fun x => hsq x))
    filter_upwards [hq.eventually_analyticAt] with v hv
    have h1 : HasDerivAt (fun x => x * q x) (1 * q v + v * deriv q v) v :=
      (hasDerivAt_id v).mul hv.differentiableAt.hasDerivAt
    have : s = fun x => x * q x := funext hsq
    rw [this, h1.deriv]; ring
  refine ⟨fun v => 2 * deriv q v / q v + k (s v) * deriv s v, ?_, ?_⟩
  · have hdq : AnalyticAt ℂ (deriv q) 0 := hq.deriv
    have hds : AnalyticAt ℂ (deriv s) 0 := hs.deriv
    exact ((analyticAt_const.mul hdq).div hq hq0').add ((hk.comp_of_eq hs hs0).mul hds)
  · filter_upwards [hqne, hderiv] with v hv hd hv0
    rw [hd, hsq v]
    have : (v * q v) ≠ 0 := mul_ne_zero hv0 hv
    field_simp
    ring

/-- The kernel `coth (u/2) = (e^u + 1)/(e^u - 1)`. -/
noncomputable def Kc (u : ℂ) : ℂ := (Complex.exp u + 1) / (Complex.exp u - 1)

/-- `Kc u = 2/u + k u` with `k` analytic at `0`. -/
theorem Kc_pole : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
    Kc u = 2 / u + k u := by
  have hexp : AnalyticAt ℂ (fun u : ℂ => Complex.exp u - 1) 0 :=
    (analyticAt_cexp).sub analyticAt_const
  obtain ⟨E, hE, hE0, hEu⟩ := exists_divisor hexp (by simp)
  have hE0' : E 0 = 1 := by
    rw [hE0]
    have : deriv (fun u : ℂ => Complex.exp u - 1) 0 = 1 := by
      have := ((Complex.hasDerivAt_exp 0).sub_const 1).deriv
      simp
    exact this
  have hN : AnalyticAt ℂ (fun u : ℂ => Complex.exp u + 1 - 2 * E u) 0 :=
    ((analyticAt_cexp).add analyticAt_const).sub (analyticAt_const.mul hE)
  obtain ⟨M, hM, -, hMu⟩ := exists_divisor hN (by simp [hE0']; norm_num)
  have hEne : E 0 ≠ 0 := by rw [hE0']; norm_num
  refine ⟨fun u => M u / E u, hM.div hE hEne, fun u hu hu1 => ?_⟩
  have h1 : Complex.exp u - 1 = u * E u := hEu u
  have h2 : Complex.exp u + 1 - 2 * E u = u * M u := hMu u
  have hne : Complex.exp u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hEu0 : E u ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hne h1
  unfold Kc
  rw [h1]
  have : Complex.exp u + 1 = 2 * E u + u * M u := by linear_combination h2
  rw [this]
  field_simp

end JeffriesDiceTournaments.Ties
