import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements
import ZilberPink.ModularCurves.Analysis.TaylorEstimates
import ZilberPink.ModularCurves.Analysis.DominantTerm
import ZilberPink.ModularCurves.Analysis.ZeroCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace ZilberPinkModularCurves.A.MinimumModulus

theorem sig_mul (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end ZilberPinkModularCurves.A.MinimumModulus

namespace ZilberPinkModularCurves.A

open ZilberPinkModularCurves.A.MinimumModulus

theorem minimumModulus_of_commonDominantScale (h0c : A0c) (h2b : CommonDominantScale) : A4 := by
  intro μ κ ρ f t s hρ hTD hs hsθ hnz z hz
  have hTD' := hTD
  obtain ⟨hκ, hdiff, l0, hl0, hal0, -⟩ := hTD'
  set θ := theta μ κ with hθdef
  have hθ : 0 < θ := theta_pos μ κ hκ
  have hθ16 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := theta_mul μ κ hκ
  have hX16 := sixteen_le μ κ hκ
  have hθle : θ ≤ 1 / 16 := by nlinarith
  have h8 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have hκθ : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have hL4 : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have hL1 : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, hgood⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖aC (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) hL1 (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have hexp : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := hgood ()
  have hpowx : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, hexp]
  have hLi : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ hL1.le
  have hs'pos : 0 < s' := by positivity
  have hs'lo : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have hs'hi : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ hL1.le (by omega)
    have h2 := sig_mul μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [hpowx] at hk
  set X := ‖aC (k : ℕ) f t‖ * s' ^ (k : ℕ) with hXdef
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖aC (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have hall : ∀ l : Fin (μ + 1), ‖aC (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖aC (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have hXpos : 0 < X := by
    have h := hall ⟨l0, by omega⟩
    have : 0 < ‖aC l0 f t‖ * s' ^ l0 := mul_pos (norm_pos_iff.mpr hal0) (pow_pos hs'pos _)
    simp only at h
    linarith
  have hclose : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - aC (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have hyρ : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := h0c μ κ ρ f t hρ hTD y hyρ
    have hsplit : f y - aC (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), aC j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, aC (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => aC j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, aC (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.univ.erase k, ‖aC (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have hyj : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖aC (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖aC (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left hyj (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have htail' : 2 * κ * (‖y - t‖ / ρ) * (‖aC l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖aC l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := hall ⟨l, by omega⟩
        simp only at h
        have : ‖aC l f t‖ * ‖y - t‖ ^ l ≤ ‖aC l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : aC 0 f t = f t := by simp [aC]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
  ·
    have hX : X = ‖f t‖ := by rw [hXdef, hk0, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := hclose z hzt
    rw [hk0, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have hft0 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have hk0' : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at hk0
      simp at hk0
    have hsmall := hlt ⟨0, by omega⟩ hk0'
    simp only [pow_zero, mul_one, hft] at hsmall
    have hsmall' : ‖f t‖ ≤ X / 4 := by
      refine hsmall.trans ?_
      exact div_le_div_of_nonneg_left hXpos.le (by norm_num) hL4
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have hdinv : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (hdinv.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ hs'pos.ne']; exact mem_closedBall_self hs'pos.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr hft0) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ hs'pos.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := hclose y hy.le
      have hak : ‖aC (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (aC (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem minimumModulus_holds : A4 := minimumModulus_of_commonDominantScale A0c_holds commonDominantScale_holds

end ZilberPinkModularCurves.A
