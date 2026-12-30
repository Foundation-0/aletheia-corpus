import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

open Complex Metric Polynomial

theorem expTwoPiI_add₅ (u v : ℂ) : ZilberPinkModularCurves.ee (u + v) = ZilberPinkModularCurves.ee u * ZilberPinkModularCurves.ee v := by
  unfold ZilberPinkModularCurves.ee
  rw [mul_add, Complex.exp_add]

theorem qParamOne_nat_mul_eq_pow (k : ℕ) (v : ℂ) : ZilberPinkModularCurves.ee ((k : ℂ) * v) = ZilberPinkModularCurves.ee v ^ k := by
  unfold ZilberPinkModularCurves.ee
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem qParamOne_add_nat (u : ℂ) (m : ℕ) : ZilberPinkModularCurves.ee (u + m) = ZilberPinkModularCurves.ee u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, ZilberPinkModularCurves.qParamOne_add_one, ih]

theorem expTwoPiI_mem_ball {u : ℂ} (hu : u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) : ZilberPinkModularCurves.ee u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, ZilberPinkModularCurves.norm_expTwoPiI₄]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem differentiable_qParamOne : Differentiable ℂ ZilberPinkModularCurves.ee := by
  unfold ZilberPinkModularCurves.ee
  fun_prop

theorem infinite_range_qParamOne_I_mul : (Set.range (fun m : ℕ => ZilberPinkModularCurves.ee (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [ZilberPinkModularCurves.norm_expTwoPiI₄] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem coeffs_zero_of_infinite {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have hev : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, hev]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

namespace ZilberPinkModularCurves.A

open ZilberPinkModularCurves.A.PeriodicPolynomialIndependence

theorem periodicCoefficientsVanish_holds : ZilberPinkModularCurves.A.PeriodicCoefficientsVanish := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine coeffs_zero_of_infinite (fun i => φ i (ZilberPinkModularCurves.ee u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [qParamOne_add_nat] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end ZilberPinkModularCurves.A
