import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Count
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Pigeonhole
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.StripPhragmenLindelof
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.DiscInterpolation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

open IsogenyEstimate.TranscendenceArgument

theorem n1_le_exp_rho (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.rho ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.rho ℓ) (by unfold A.rho; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.rho] at h
  have h17 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h17 h23
    nlinarith
  unfold A.rho
  linarith

theorem final_num (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.rho ℓ * VanishingOrderParameter ℓ / A.StripHeight ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.rho ℓ * VanishingOrderParameter ℓ / A.StripHeight ℓ) :
    5 * ((2 * VanishingOrderParameter ℓ : ℕ) : ℝ) * (24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ *
      Real.exp (Real.pi * n1 * A.StripHeight ℓ)) / Real.sinh (Real.pi * n1 * A.StripHeight ℓ)) +
      4 * A.M1 ℓ * A.rr ℓ ^ (2 * VanishingOrderParameter ℓ) ≤ Real.exp (-(14 / 10 * A.rho ℓ * VanishingOrderParameter ℓ)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [three_mul_rho_mul_vanishingOrder_div_variableL ℓ hℓ1] at hhi
  have hY : 0 < A.StripHeight ℓ := by unfold A.StripHeight; positivity
  set q := A.rho ℓ * VanishingOrderParameter ℓ with hq
  have hqe : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := rho_mul_vanishingOrderParameter_eq ℓ
  have hq0 : 0 ≤ q := by rw [hqe]; positivity
  have hn1Y : 2 * q ≤ n1 * A.StripHeight ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.StripHeight ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have hq1 : 1 ≤ q := by
    rw [hqe]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have hn0 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.eps ℓ = Real.exp (-(3 * q)) := by rw [A.eps, hq]; ring_nf
  have hMe : A.M1 ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.M1, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have hE1 : 24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) := by
      have : 0 < A.M1 ℓ := Real.exp_pos _
      have : 0 < A.eps ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.M1 ℓ * Real.exp (-x)) + 48 * n1 * A.eps ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.M1 ℓ * A.rr ℓ ^ (2 * VanishingOrderParameter ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.M1, A.rr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.rho ℓ * VanishingOrderParameter ℓ)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have e3 : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have e15 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((VanishingOrderParameter ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [VanishingOrderParameter, DegreeParameter]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [hqe] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have hq2 := Real.quadratic_le_exp_of_nonneg hq0
    have hq16 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hpoly : 10 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, hqe]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h9 : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have h28 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have h51 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) h51
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 h51) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have hTn : ((2 * VanishingOrderParameter ℓ : ℕ) : ℝ) = 2 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hTn, mul_assoc 4, hMr, e15]
  have hParameterPos : 0 ≤ ((VanishingOrderParameter ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((VanishingOrderParameter ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((VanishingOrderParameter ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((VanishingOrderParameter ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = X * (10 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [e3]; ring
  have : X * (10 * ((VanishingOrderParameter ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 hX0.le
    have b := mul_le_mul_of_nonneg_left s1 hX0.le
    linarith
  linarith

theorem extrapolation_of_strip_disc_bounds (h1s : A.A1strip) (h1d : A.A1disc) (h3f : A.A3f) : A.AuxiliaryFunctionSmallOnDisc := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F hdeg hcoef hg t s ht hs
  have hℓ := H.h46
  have hℓ1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, hbd⟩ := h3f l Λ ℓ K1 ι l1 r H F hdeg hcoef
  have hY1 : 1 ≤ A.StripHeight ℓ := by
    unfold A.StripHeight
    exact one_le_pow₀ (by linarith)
  have hlo' := hlo
  rw [two_mul_rho_mul_vanishingOrder_div_variableL ℓ hℓ1] at hlo'
  have hhi' := hhi
  rw [three_mul_rho_mul_vanishingOrder_div_variableL ℓ hℓ1] at hhi'
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have h1Y : 1 / (n1 : ℝ) ≤ A.StripHeight ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have hrr0 : 0 < A.rr ℓ := Real.exp_pos _
  have hrr : A.rr ℓ ≤ 1 / (n1 : ℝ) := by
    have h := n1_le_exp_rho ℓ hℓ n1 hhi'
    rw [A.rr, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.rr ℓ ≤ 1 / 2 := by
    rw [A.rr]
    have hr1 : 1 ≤ A.rho ℓ := by
      unfold A.rho
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.rho ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.eps ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.StripHeight ℓ := by
    have := Real.pi_pos
    positivity
  have hE1 : 0 ≤ 24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ *
      Real.exp (Real.pi * n1 * A.StripHeight ℓ)) / Real.sinh (Real.pi * n1 * A.StripHeight ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.M1 ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have step1 : ∀ k : ℕ, k < 2 * VanishingOrderParameter ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.auxiliaryFunction₂ Λ ℓ F t' ((A.rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.eps ℓ + 12 * (A.M1 ℓ + n1 * A.eps ℓ * Real.exp (Real.pi * n1 * A.StripHeight ℓ)) /
        Real.sinh (Real.pi * n1 * A.StripHeight ℓ) := by
    intro k hk t' ht'
    have hsk := norm_grid_s ℓ (2 * VanishingOrderParameter ℓ) k
    exact h1s (fun t => A.auxiliaryFunction₂ Λ ℓ F t ((A.rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ)))) (A.StripHeight ℓ) (A.M1 ℓ) (A.eps ℓ) n1 hodd h1Y hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => hbd t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have htim : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans hrr)
  have htY : |t.im| ≤ A.StripHeight ℓ := htim.trans h1Y
  have hT0 : 0 < 2 * VanishingOrderParameter ℓ := by unfold VanishingOrderParameter DegreeParameter; positivity
  have step2 := h1d (fun s => A.auxiliaryFunction₂ Λ ℓ F t s) (A.M1 ℓ) _ (A.rr ℓ) (2 * VanishingOrderParameter ℓ) hT0 hrr0 hrr1 hE1
    (hds t htY) (fun s hs => hbd t s htY hs) (fun j hj => step1 j hj t htim) s hs
  exact step2.trans (final_num ℓ n1 hℓ hlo hhi)

theorem extrapolation_of_auxiliaryFunction_bound (h3f : A.A3f) : A.AuxiliaryFunctionSmallOnDisc :=
  extrapolation_of_strip_disc_bounds IsogenyEstimate.TranscendenceArgument.A1strip_holds IsogenyEstimate.TranscendenceArgument.A1disc_holds h3f

end IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole
