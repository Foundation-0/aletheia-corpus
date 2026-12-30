module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Statements

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Metric

private lemma exists_pos_mul_sum_sq_le {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Fin g → ℝ, l * ∑ j, x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hne : (sphere (0 : Fin g → ℝ) 1).Nonempty := ⟨fun _ => 1, by simp⟩
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hne hcont.continuousOn
  have hx₀0 : x₀ ≠ 0 := fun h => by simp [h] at hx₀
  have hm : 0 < x₀ ⬝ᵥ Y *ᵥ x₀ := by simpa using hY.dotProduct_mulVec_pos hx₀0
  set m := x₀ ⬝ᵥ Y *ᵥ x₀
  refine ⟨m / g, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hy : r⁻¹ • x ∈ sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, r, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) := hmin hy
  have h2 : (r⁻¹ • x) ⬝ᵥ Y *ᵥ (r⁻¹ • x) = r⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h3 : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := Finset.sum_le_sum fun j _ => by
          have := norm_le_pi_norm x j
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (x j), sq_abs (x j)]
      _ = g * r ^ 2 := by simp
  have hQ : m * r ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (sq_nonneg r)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul, mul_comm] at this
  calc m / g * ∑ j, x j ^ 2 ≤ m / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = m * r ^ 2 := by field_simp
    _ ≤ _ := hQ

private lemma neg_mul_sq_add_mul_abs_le {a B α n x : ℝ} (ha : 0 < a) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hx : x = n + α) :
    -a * x ^ 2 + B * |x| ≤ a / 2 + B ^ 2 / a - a / 4 * n ^ 2 := by
  have hx2 : n ^ 2 / 2 - 1 ≤ x ^ 2 := by
    subst hx
    nlinarith [sq_nonneg (n + 2 * α)]
  have key : a * (-a * x ^ 2 + B * |x|) ≤ a * (a / 2 + B ^ 2 / a - a / 4 * n ^ 2) := by
    have e : a * (a / 2 + B ^ 2 / a - a / 4 * n ^ 2) = a ^ 2 / 2 + B ^ 2 - a ^ 2 * n ^ 2 / 4 := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg a), sq_nonneg (a * |x| - B), sq_abs x]
  exact le_of_mul_le_mul_left key ha

private lemma summable_exp_sub_mul_sq {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Summable fun n : ℤ => Real.exp (A - c * (n : ℝ) ^ 2) := by
  have hs := ((summable_jacobiTheta₂_term_iff 0 (I * ((c / Real.pi : ℝ) : ℂ))).mpr
    (by simp; positivity)).norm
  refine (hs.mul_left (Real.exp A)).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp
  field_simp
  ring

private lemma summable_prod_coord {h : ℤ → ℝ} (hs : Summable h) (h0 : ∀ n, 0 ≤ h n) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ j, h (n j)
  | 0 => Summable.of_finite
  | g + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (summable_prod_coord hs h0 g) (fun n => h0 n)
      fun n => Finset.prod_nonneg fun j _ => h0 (n j)).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma re_thetaExponent {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (v : Fin g → ℂ) :
    (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
        2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ v)).re =
      -Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * Real.pi * ∑ j, u j * (v j).im := by
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

theorem thetaLineDifferentiable_holds : ThetaLineDifferentiable := by
  intro g M τ hτ c z w
  obtain ⟨l, hl, hY⟩ := exists_pos_mul_sum_sq_le (τ.map Complex.im) hτ.2
  set u : (Fin g → ℤ) → Fin g → ℝ := fun n j => n j + ((c.1 j : ℕ) : ℝ) / M
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    cexp (Real.pi * I * ((fun j => (u n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u n j : ℂ)) +
      2 * Real.pi * I * ((fun j => (u n j : ℂ)) ⬝ᵥ fun j => (z + t • w) j + ((c.2 j : ℕ) : ℂ) / M))
    with hF
  have hθ : (fun t => thetaFunction M τ (z + t • w) c) = fun t => ∑' n, F n t := by
    funext t
    unfold thetaFunction
    congr 1
    funext n
    simp only [F, u]
    push_cast
    rfl
  have hdiff : ∀ n, Differentiable ℂ (F n) := fun n => by
    simp only [F, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  rw [hθ]
  intro t₀
  set K : ℝ := ∑ j, (‖z j‖ + (‖t₀‖ + 1) * ‖w j‖)
  set a : ℝ := Real.pi * l with ha
  set B : ℝ := 2 * Real.pi * K with hB
  have ha0 : 0 < a := by positivity
  have hbound : ∀ n, ∀ t ∈ ball t₀ 1,
      ‖F n t‖ ≤ ∏ j, Real.exp (a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2) := by
    intro n t ht
    have ht' : ‖t‖ ≤ ‖t₀‖ + 1 := by
      have := norm_sub_norm_le t t₀
      rw [mem_ball, dist_eq_norm] at ht
      linarith
    have him : ∀ j, |((z + t • w) j + ((c.2 j : ℕ) : ℂ) / M).im| ≤ K := by
      intro j
      have e : ((z + t • w) j + ((c.2 j : ℕ) : ℂ) / M).im = (z j).im + (t * w j).im := by
        simp [div_eq_mul_inv]
      rw [e]
      calc |(z j).im + (t * w j).im| ≤ ‖z j‖ + ‖t‖ * ‖w j‖ := by
            refine (abs_add_le _ _).trans (add_le_add (abs_im_le_norm _) ?_)
            exact (abs_im_le_norm _).trans (norm_mul _ _).le
        _ ≤ ‖z j‖ + (‖t₀‖ + 1) * ‖w j‖ := by gcongr
        _ ≤ K := Finset.single_le_sum (f := fun j => ‖z j‖ + (‖t₀‖ + 1) * ‖w j‖)
            (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hF, norm_exp, re_thetaExponent, ← Real.exp_sum, Real.exp_le_exp]
    set v : Fin g → ℂ := fun j => (z + t • w) j + ((c.2 j : ℕ) : ℂ) / M
    have hlin : ∀ j, -(u n j * (v j).im) ≤ K * |u n j| := fun j => by
      calc -(u n j * (v j).im) ≤ |u n j * (v j).im| := neg_le_abs _
        _ = |u n j| * |(v j).im| := abs_mul _ _
        _ ≤ |u n j| * K := mul_le_mul_of_nonneg_left (him j) (abs_nonneg _)
        _ = K * |u n j| := mul_comm _ _
    have hcoord : ∀ j, -a * u n j ^ 2 + B * |u n j| ≤
        a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2 := fun j =>
      neg_mul_sq_add_mul_abs_le ha0 (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast (c.1 j).isLt.le) (Nat.cast_nonneg _)) rfl
    have h1 := mul_le_mul_of_nonneg_left (hY (u n)) Real.pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlin j)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    calc -Real.pi * (u n ⬝ᵥ τ.map Complex.im *ᵥ u n) - 2 * Real.pi * ∑ j, u n j * (v j).im
        ≤ ∑ j, (-a * u n j ^ 2 + B * |u n j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
          simp only [ha, hB]
          nlinarith
      _ ≤ _ := Finset.sum_le_sum fun j _ => hcoord j
  have hsum : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (a / 2 + B ^ 2 / a - a / 4 * ((n j : ℤ) : ℝ) ^ 2) :=
    summable_prod_coord (summable_exp_sub_mul_sq (by positivity) _)
      (fun _ => (Real.exp_pos _).le) g
  have hon := differentiableOn_tsum_of_summable_norm hsum (fun n => (hdiff n).differentiableOn)
    isOpen_ball hbound
  exact hon.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

end AbcNumberFields.ThetaHeights
