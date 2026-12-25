import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Conjectures.JeffriesDiceTournaments.Ties

/-!
# Jeffries dice ties: exact real-variable formula for the imbalance

Namespace `JeffriesDiceTournaments.Ties`. `Tt m θ` is the trigonometric polynomial equal to
`sin (m θ) cot (θ/2)` for `sin (θ/2) ≠ 0` (`Tt_eq`); `∫_0^π Tt m = π` for `m ≥ 1`
(`integral_Tt`). `imbalance_eq_integral` gives `imbalance S p n = (1/π) ∫_0^π E[Z(S_n,θ)] dθ`, and
`E_Z_eq` rewrites the integrand as `cot (θ/2) · 𝔼 sin (S_n θ)`. This is the first step of the
principal-value formula of `ties.md` (no folding is needed, since `S_n` is integer valued).
The asymptotic analysis is in the later `Ties*.lean` modules; `HardStep` is `hardStep` in `TiesHardStep.lean`.
-/

namespace JeffriesDiceTournaments.Ties

/-- Trigonometric polynomial equal to `sin (m θ) * cot (θ / 2)` for `θ ∈ (0, 2π)`. -/
noncomputable def Tt : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, θ => Tt m θ + Real.cos (m * θ) + Real.cos ((m + 1) * θ)

theorem Tt_eq (m : ℕ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Real.sin (m * θ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) = Tt m θ := by
  induction m with
  | zero => simp [Tt]
  | succ m ih =>
    rw [Tt, ← ih]
    have e1 : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
    have e2 : θ = 2 * (θ / 2) := by ring
    set x := θ / 2 with hx
    have hθ : θ = 2 * x := e2
    rw [e1, Real.sin_add]
    have e3 : ((m : ℝ) + 1) * θ = m * θ + θ := by ring
    rw [e3, Real.cos_add]
    have s2 : Real.sin θ = 2 * Real.sin x * Real.cos x := by rw [hθ, Real.sin_two_mul]
    have c2 : Real.cos θ = 2 * Real.cos x ^ 2 - 1 := by rw [hθ, Real.cos_two_mul]
    rw [s2, c2]
    field_simp
    have := Real.sin_sq_add_cos_sq x
    linear_combination (2 * Real.sin (m * θ) * Real.cos x) * this

theorem integral_cos_nat (j : ℕ) (hj : 1 ≤ j) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos (j * θ) = 0 := by
  have hj' : (j : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj']
  simp [integral_cos, Real.sin_nat_mul_pi]

theorem integral_Tt (m : ℕ) (hm : 1 ≤ m) : ∫ θ in (0:ℝ)..Real.pi, Tt m θ = Real.pi := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : (fun θ : ℝ => Tt 1 θ) = fun θ => 1 + Real.cos θ := by
      funext θ; simp [Tt]
    simp only [h]
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp
  | succ m hm ih =>
    have h : (fun θ : ℝ => Tt (m+1) θ) =
        fun θ => Tt m θ + Real.cos (m * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
      funext θ; simp [Tt]
    have hc : ∀ j : ℕ, Continuous (fun θ : ℝ => Real.cos (j * θ)) := fun j => by fun_prop
    have ht : ∀ k : ℕ, Continuous (fun θ : ℝ => Tt k θ) := by
      intro k; induction k with
      | zero => simp [Tt]; fun_prop
      | succ k ih => simp only [Tt]; have := hc k; have := hc (k+1); fun_prop
    rw [h, intervalIntegral.integral_add, intervalIntegral.integral_add, ih,
      integral_cos_nat m hm, integral_cos_nat (m+1) (by omega)]
    · simp
    all_goals first
      | exact (ht _).intervalIntegrable _ _
      | exact (hc _).intervalIntegrable _ _
      | exact ((ht _).add (hc _)).intervalIntegrable _ _


/-- `Z z θ = sin (z θ) cot (θ / 2)` as a trigonometric polynomial, for every integer `z`. -/
noncomputable def Z (z : ℤ) (θ : ℝ) : ℝ := if 0 ≤ z then Tt z.toNat θ else - Tt (-z).toNat θ

theorem continuous_Tt (k : ℕ) : Continuous (fun θ : ℝ => Tt k θ) := by
  induction k with
  | zero => simp [Tt]; fun_prop
  | succ k ih =>
    simp only [Tt]
    have h1 : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
    have h2 : Continuous (fun θ : ℝ => Real.cos (((k:ℝ) + 1) * θ)) := by fun_prop
    fun_prop

theorem continuous_Z (z : ℤ) : Continuous (Z z) := by
  unfold Z; split_ifs
  · exact continuous_Tt _
  · exact (continuous_Tt _).neg

theorem integral_Z (z : ℤ) : ∫ θ in (0:ℝ)..Real.pi, Z z θ = Real.pi * sgnZ z := by
  unfold Z sgnZ
  rcases lt_trichotomy z 0 with h | h | h
  · have h1 : ¬ (0 ≤ z) := not_le.mpr h
    have h2 : (1:ℕ) ≤ (-z).toNat := by omega
    simp only [h1, ite_false, intervalIntegral.integral_neg, integral_Tt _ h2]
    simp [h, not_lt.mpr h.le]
  · subst h; simp [Tt]
  · have h2 : (1:ℕ) ≤ z.toNat := by omega
    simp [h, h.le, integral_Tt _ h2]

theorem Z_eq (z : ℤ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Z z θ = Real.sin (z * θ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
  unfold Z
  split_ifs with hz
  · rw [← Tt_eq _ _ h]
    have : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [this]
  · rw [← Tt_eq _ _ h]
    have : (((-z).toNat : ℕ) : ℝ) = -z := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -z)
    rw [this]
    have : Real.sin (-(z:ℝ) * θ) = - Real.sin (z * θ) := by rw [← Real.sin_neg]; ring_nf
    rw [this]; ring

/-- Exact real-variable formula for the imbalance (step (b) of the plan):
`imbalance = (1/π) ∫_0^π E[Z(S_n, θ)] dθ`. -/
theorem imbalance_eq_integral (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    imbalance S p n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, E S p n (fun m => Z m θ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ∀ m : ℤ, sgnZ m = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, Z m θ := by
    intro m; rw [integral_Z]; field_simp
  rw [imbalance_eq_E]
  unfold E
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  · intro f _
    exact ((continuous_const.mul (continuous_Z _))).intervalIntegrable _ _

/-- The form with the cotangent kernel, valid for `θ` with `sin (θ/2) ≠ 0`. -/
theorem E_Z_eq (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    E S p n (fun m => Z m θ) =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) * E S p n (fun m => Real.sin (m * θ)) := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  beta_reduce
  rw [Z_eq _ _ h]; ring

end JeffriesDiceTournaments.Ties
