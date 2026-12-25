import Conjectures.KoiranRealTau.Points
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The main term dominates the error for large `n`
-/

namespace KoiranRealTau

open Real Finset

noncomputable section

lemma rho_div_R_le {j : ℕ} {t η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) :
    ρ j t / R j ≤ Real.exp (-(η * δ j ^ 2) / (8 * R j ^ 2)) := by
  have hR := R_pos j
  have hρ := ρ_pos j t
  have h1 := ρ_sq_le hη hη2 ht
  set a := η * δ j ^ 2 / (4 * R j ^ 2) with ha
  have ha0 : 0 ≤ a := by have := δ_pos j; positivity
  have h2 : (ρ j t / R j) ^ 2 ≤ Real.exp (-a) := by
    have : (ρ j t / R j) ^ 2 ≤ 1 - a := by
      rw [div_pow, div_le_iff₀ (by positivity), ha]
      have : (1 - η * δ j ^ 2 / (4 * R j ^ 2)) * R j ^ 2 = R j ^ 2 - η * δ j ^ 2 / 4 := by
        field_simp
      rw [this]; exact h1
    exact this.trans (by linarith [Real.add_one_le_exp (-a)])
  have h3 : Real.exp (-a) = Real.exp (-a / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3] at h2
  have h4 : ρ j t / R j ≤ Real.exp (-a / 2) :=
    (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le two_ne_zero).1 h2
  refine h4.trans (le_of_eq ?_)
  congr 1
  rw [ha]; field_simp; ring

lemma hB_of {j n : ℕ} {t η : ℝ} (hj : 1 ≤ j) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2)
    (hsmall : 24 * r j * (17 / 10) * Real.exp (-(n * (η * δ j ^ 2)) / 24) < η * δ j ^ 2) :
    48 / (η * δ j ^ 2) / R j ^ n < 2 / (r j * ρ j t ^ (n + 1)) := by
  have hR := R_pos j
  have hρ := ρ_pos j t
  have hδ := δ_pos j
  have hr := r_pos j
  have hR17 := R_le hj
  have hρR : ρ j t ≤ R j := by
    have := ρ_sq_le hη hη2 ht
    have h2 : ρ j t ^ 2 ≤ R j ^ 2 := by nlinarith [sq_nonneg (δ j), mul_pos hη (pow_pos hδ 2)]
    exact (pow_le_pow_iff_left₀ hρ.le hR.le two_ne_zero).1 h2
  have hpow : (ρ j t / R j) ^ n ≤ Real.exp (-(n * (η * δ j ^ 2)) / 24) := by
    have h1 := rho_div_R_le hη hη2 ht
    have h2 : Real.exp (-(η * δ j ^ 2) / (8 * R j ^ 2)) ≤ Real.exp (-(η * δ j ^ 2) / 24) := by
      apply Real.exp_le_exp.2
      have hpos : 0 < η * δ j ^ 2 := mul_pos hη (pow_pos hδ 2)
      have : 8 * R j ^ 2 ≤ 24 := by nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hpos.le (by positivity) this
    calc (ρ j t / R j) ^ n ≤ Real.exp (-(η * δ j ^ 2) / (8 * R j ^ 2)) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ ≤ Real.exp (-(η * δ j ^ 2) / 24) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h2 n
      _ = Real.exp (-(n * (η * δ j ^ 2)) / 24) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : ρ j t ^ (n + 1) = ρ j t * (ρ j t / R j) ^ n * R j ^ n := by
    rw [div_pow, pow_succ]; field_simp
  rw [e]
  have h5 : ρ j t * (ρ j t / R j) ^ n ≤ (17 / 10) * Real.exp (-(n * (η * δ j ^ 2)) / 24) :=
    mul_le_mul (hρR.trans hR17) hpow (by positivity) (by norm_num)
  have h6 : 48 * (r j * (ρ j t * (ρ j t / R j) ^ n * R j ^ n)) =
      (48 * r j * (ρ j t * (ρ j t / R j) ^ n)) * R j ^ n := by ring
  rw [h6]
  have h7 : 48 * r j * (ρ j t * (ρ j t / R j) ^ n) <
      2 * (η * δ j ^ 2) := by
    calc 48 * r j * (ρ j t * (ρ j t / R j) ^ n)
        ≤ 48 * r j * ((17 / 10) * Real.exp (-(n * (η * δ j ^ 2)) / 24)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 * (24 * r j * (17 / 10) * Real.exp (-(n * (η * δ j ^ 2)) / 24)) := by ring
      _ < 2 * (η * δ j ^ 2) := by linarith
  have := mul_lt_mul_of_pos_right h7 (pow_pos hR n)
  linarith


/-- The number of intervals. -/
def Jn (n : ℕ) : ℕ := ⌊Real.sqrt n / (Real.log n) ^ 2⌋₊

lemma log_ge {n : ℕ} (hn : Real.exp 200 ≤ n) : 200 ≤ Real.log n := by
  have : Real.log (Real.exp 200) ≤ Real.log n := Real.log_le_log (Real.exp_pos _) hn
  rwa [Real.log_exp] at this

lemma Jn_le {n : ℕ} (hn : Real.exp 200 ≤ n) : (Jn n : ℝ) ≤ Real.sqrt n / (Real.log n) ^ 2 :=
  Nat.floor_le (by have := log_ge hn; positivity)

lemma smallness {n : ℕ} (hn : Real.exp 200 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ Jn n) :
    24 * r j * (17 / 10) * Real.exp (-(n * ((1 / Real.log n) * δ j ^ 2)) / 24) <
      (1 / Real.log n) * δ j ^ 2 := by
  have hL := log_ge hn
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hJ1 : (1 : ℝ) ≤ Jn n := by exact_mod_cast hj1.trans hjJ
  have hjJ' : (j : ℝ) ≤ Jn n := by exact_mod_cast hjJ
  have hJle := Jn_le hn
  set J : ℝ := (Jn n : ℝ) with hJdef
  have hδ := δ_lower j
  have hδ0 := δ_pos j
  -- bounds on r and δ
  have hr : r j ≤ 10 * J := by
    unfold r
    have := Real.pi_lt_d2
    have hj' : (j : ℝ) ≥ 0 := by positivity
    nlinarith
  have hδJ : 2 / (5 * J) ≤ δ j := by
    refine le_trans ?_ hδ
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hδ2 : 4 / (25 * J ^ 2) ≤ δ j ^ 2 := by
    have : (2 / (5 * J)) ^ 2 ≤ δ j ^ 2 := pow_le_pow_left₀ (by positivity) hδJ 2
    calc 4 / (25 * J ^ 2) = (2 / (5 * J)) ^ 2 := by field_simp; norm_num
      _ ≤ _ := this
  -- J ^ 2 ≤ n / L ^ 4
  have hJ2 : J ^ 2 * L ^ 4 ≤ n := by
    have h1 : J * L ^ 2 ≤ Real.sqrt n := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)).1 hJle
      linarith
    have h2 : (J * L ^ 2) ^ 2 ≤ (Real.sqrt n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hn0.le] at h2
    nlinarith
  -- the exponent
  have hX : L ^ 3 / 150 ≤ n * (1 / L) * (4 / (25 * J ^ 2)) / 24 := by
    have h1 : (L ^ 4 : ℝ) ≤ n / J ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : n * (1 / L) * (4 / (25 * J ^ 2)) / 24 = (n / J ^ 2) * (1 / L) / 150 := by
      field_simp; ring
    rw [this]
    have : L ^ 4 * (1 / L) = L ^ 3 := by field_simp
    calc L ^ 3 / 150 = (L ^ 4 * (1 / L)) / 150 := by rw [this]
      _ ≤ _ := by gcongr
  have hexp : Real.exp (-(n * ((1 / L) * δ j ^ 2)) / 24) ≤ Real.exp (-(L ^ 3 / 150)) := by
    apply Real.exp_le_exp.2
    have : n * (1 / L) * (4 / (25 * J ^ 2)) ≤ n * ((1 / L) * δ j ^ 2) := by
      have : (1 / L) * (4 / (25 * J ^ 2)) ≤ (1 / L) * δ j ^ 2 := by gcongr
      nlinarith
    have h24 : L ^ 3 / 150 ≤ n * ((1 / L) * δ j ^ 2) / 24 := by
      calc L ^ 3 / 150 ≤ n * (1 / L) * (4 / (25 * J ^ 2)) / 24 := hX
        _ ≤ _ := by gcongr
    rw [neg_div, neg_le_neg_iff]
    exact h24
  -- J ^ 3 * L ≤ n ^ 4
  have hn1 : (1 : ℝ) ≤ n := by have := Real.add_one_le_exp (200 : ℝ); linarith
  have hJn : J ≤ n := by
    have h1 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_iff]; exact ⟨hn0.le, by nlinarith⟩
    have h2 : J ≤ Real.sqrt n := by
      refine hJle.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg n]
    linarith
  have hLn : L ≤ n := by
    have := Real.log_le_sub_one_of_pos hn0
    linarith
  have hJ3 : J ^ 3 * L ≤ (n : ℝ) ^ 4 := by
    have : J ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hJn 3
    calc J ^ 3 * L ≤ (n : ℝ) ^ 3 * n := mul_le_mul this hLn hL0.le (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  have hn4 : (n : ℝ) ^ 4 = Real.exp (4 * L) := by
    rw [hLdef, show (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hn0]
  have he8 : (2550 : ℝ) < Real.exp 8 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h2 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have : (2.7 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1.le 8
    refine lt_of_lt_of_le ?_ this
    norm_num
  have hbig : 2550 * (J ^ 3 * L) < Real.exp (L ^ 3 / 150) := by
    calc 2550 * (J ^ 3 * L) ≤ 2550 * Real.exp (4 * L) := by
          rw [← hn4]; gcongr
      _ < Real.exp 8 * Real.exp (4 * L) := by
          have := Real.exp_pos (4 * L); nlinarith
      _ = Real.exp (8 + 4 * L) := by rw [Real.exp_add]
      _ ≤ Real.exp (L ^ 3 / 150) := by
          apply Real.exp_le_exp.2
          nlinarith [sq_nonneg L]
  -- conclude
  have hlhs : 24 * r j * (17 / 10) * Real.exp (-(n * ((1 / L) * δ j ^ 2)) / 24) ≤
      24 * (10 * J) * (17 / 10) * Real.exp (-(L ^ 3 / 150)) := by
    have := Real.exp_pos (-(L ^ 3 / 150))
    have h1 : 24 * r j * (17 / 10) ≤ 24 * (10 * J) * (17 / 10) := by nlinarith
    exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
  have hrhs : (1 / L) * (4 / (25 * J ^ 2)) ≤ (1 / L) * δ j ^ 2 := by gcongr
  have hfin : 24 * (10 * J) * (17 / 10) * Real.exp (-(L ^ 3 / 150)) <
      (1 / L) * (4 / (25 * J ^ 2)) := by
    have hpos : 0 < Real.exp (L ^ 3 / 150) := Real.exp_pos _
    rw [Real.exp_neg]
    have hJ0 : 0 < J := by linarith
    rw [show (24 : ℝ) * (10 * J) * (17 / 10) * (Real.exp (L ^ 3 / 150))⁻¹ =
      408 * J / Real.exp (L ^ 3 / 150) by field_simp; ring]
    rw [div_lt_iff₀ hpos]
    have : (1 / L) * (4 / (25 * J ^ 2)) * Real.exp (L ^ 3 / 150) =
        4 * Real.exp (L ^ 3 / 150) / (25 * L * J ^ 2) := by field_simp
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith [hbig]
  linarith

end

end KoiranRealTau
