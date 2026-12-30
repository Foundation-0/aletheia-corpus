module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FrameJacobianReduced

open Matrix Complex

def sqSum {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem sqSum_nonneg {g : ℕ} (n : Fin g → ℤ) : 0 ≤ sqSum n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem summable_gauss_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem summable_prod_pi (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := summable_prod_pi φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_pow_gauss {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => sqSum n ^ p * Real.exp (-(a * sqSum n)) := by
  have hs := (summable_prod_pi _ (fun _ => (Real.exp_pos _).le)
    (summable_gauss_int (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (sqSum_nonneg n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := sqSum_nonneg n
  have hprod : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * sqSum n)) := by
    rw [← Real.exp_sum, sqSum, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hprod]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * sqSum n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have ha2 : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * sqSum n)) * Real.exp (a / 2 * sqSum n) =
      Real.exp (-(a / 2 * sqSum n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
  calc sqSum n ^ p * Real.exp (-(a * sqSum n)) * (a / 2) ^ p
      = ((a / 2) ^ p * sqSum n ^ p) * Real.exp (-(a * sqSum n)) := by ring
    _ ≤ (Real.exp (a / 2 * sqSum n) * p.factorial) * Real.exp (-(a * sqSum n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * sqSum n)) := by rw [← e1]; ring

variable {g : ℕ}

def intVecToComplex (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def intVecToReal (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def gaussTerm (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (intVecToComplex n ⬝ᵥ τ *ᵥ intVecToComplex n))

def charPhase (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def zeroChar {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem sq_le_sqSum (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ sqSum n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem abs_mul_le_sqSum (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ sqSum n := by
  have h1 := sq_le_sqSum n i
  have h2 := sq_le_sqSum n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem im_quad (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (intVecToComplex n ⬝ᵥ τ *ᵥ intVecToComplex n).im = intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n := by
  simp [intVecToComplex, intVecToReal, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem norm_gaussTerm (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖gaussTerm τ n‖ = Real.exp (-(Real.pi * (intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n))) := by
  rw [gaussTerm, Complex.norm_exp, ← im_quad]
  congr 1
  simp [Complex.mul_re]

theorem norm_charPhase (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖charPhase M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [charPhase, this, Complex.norm_exp_ofReal_mul_I]

theorem reduced_lower {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) (n : Fin g → ℤ) :
    c ^ 2 * sqSum n ≤ intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n := by
  have h3 := h.2.2.1 (intVecToReal n)
  refine le_trans ?_ h3
  rw [sqSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [intVecToReal]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem thetaConstant_zeroChar {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    thetaConstant M τ (zeroChar hM, b) = ∑' n, gaussTerm τ n * charPhase M b n := by
  unfold thetaConstant thetaFunction
  congr 1
  funext n
  rw [gaussTerm, charPhase, ← Complex.exp_add]
  simp [zeroChar, intVecToComplex, dotProduct]
  rfl

theorem dot_single_mulVec (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem quad_direction (τ : Matrix (Fin g) (Fin g) ℂ) (p : SiegelIndex g) (t : ℂ)
    (n : Fin g → ℤ) :
    intVecToComplex n ⬝ᵥ (τ + t • siegelDirection p) *ᵥ intVecToComplex n =
      intVecToComplex n ⬝ᵥ τ *ᵥ intVecToComplex n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    siegelDirection, Matrix.add_mulVec, dotProduct_add, dot_single_mulVec, dot_single_mulVec]
  simp only [intVecToComplex]
  push_cast
  ring

theorem norm_term_le {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖gaussTerm τ n * charPhase M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * sqSum n)) := by
  rw [norm_mul, norm_charPhase, mul_one, norm_gaussTerm, Real.exp_le_exp]
  have := reduced_lower hc h n
  nlinarith [Real.pi_pos]

theorem thetaConstantDeriv_zeroChar {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : SiegelIndex g) :
    thetaConstantDeriv M τ (zeroChar hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (gaussTerm τ n * charPhase M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (intVecToComplex n ⬝ᵥ τ *ᵥ intVecToComplex n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * charPhase M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * charPhase M b n
    with hF'
  have hfun : (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) (zeroChar hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [thetaConstant_zeroChar]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, gaussTerm, quad_direction]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (charPhase M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (sqSum n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * sqSum n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have hNle : |N n| ≤ sqSum n := abs_mul_le_sqSum n _ _
    have hlow := reduced_lower hc h n
    have hyim : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have hre : (A n + B n * y).re = -(Real.pi * (intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n)) -
        2 * Real.pi * N n * y.im := by
      rw [← im_quad]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, norm_charPhase, mul_one, Complex.norm_exp, hre, hnB]
    have hexp : Real.exp (-(Real.pi * (intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * sqSum n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ sqSum n * r := mul_le_mul_of_nonneg_right hNle hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (intVecToReal n ⬝ᵥ τ.map Complex.im *ᵥ intVecToReal n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * sqSum n)) * (2 * Real.pi * sqSum n) :=
          mul_le_mul hexp (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (sqSum n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * sqSum n))) :=
    (summable_pow_gauss 1 (by positivity)).mul_left _
  have hzero : ∀ n, F n 0 = gaussTerm τ n * charPhase M b n := by
    intro n; simp [hF, hA, gaussTerm]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (summable_pow_gauss 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [hzero, pow_zero, one_mul]
    exact norm_term_le hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [thetaConstantDeriv, hfun, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, gaussTerm, mul_zero, add_zero]
  ring

theorem sum_char_fin {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have hpow : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem sum_char {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        charPhase M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * charPhase M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [charPhase, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [sum_char_fin hM]
  rw [Finset.prod_ite_zero]
  simp

def polyFactor (t : Option (SiegelIndex g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def thetaRow {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (SiegelIndex g)) : ℂ :=
  t.elim (thetaConstant M τ (zeroChar hM, b)) fun p => thetaConstantDeriv M τ (zeroChar hM, b) p

def fourierWeight (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (intVecToComplex k ⬝ᵥ τ *ᵥ intVecToComplex k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def shiftedRow (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (SiegelIndex g)) : ℂ :=
  ∑' m : Fin g → ℤ, polyFactor t (k + (M : ℤ) • m) *
    (gaussTerm τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (intVecToComplex k ⬝ᵥ τ *ᵥ intVecToComplex k))))

theorem norm_polyFactor_le (t : Option (SiegelIndex g)) (n : Fin g → ℤ) :
    ‖polyFactor t n‖ ≤ 1 + sqSum n := by
  cases t with
  | none => simp [polyFactor, sqSum_nonneg]
  | some p =>
    simp only [polyFactor, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_mul_le_sqSum n p.1.1 p.1.2]

theorem summable_row {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (SiegelIndex g)) :
    Summable fun n => polyFactor t n * (gaussTerm τ n * charPhase M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((summable_pow_gauss 0 ha).add (summable_pow_gauss 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖polyFactor t n‖ * ‖gaussTerm τ n * charPhase M b n‖
      ≤ (1 + sqSum n) * Real.exp (-(Real.pi * c ^ 2 * sqSum n)) :=
        mul_le_mul (norm_polyFactor_le t n) (norm_term_le hc h b n) (norm_nonneg _)
          (by linarith [sqSum_nonneg n])
    _ = _ := by ring

theorem thetaRow_eq {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (SiegelIndex g)) :
    thetaRow hM τ b t = ∑' n, polyFactor t n * (gaussTerm τ n * charPhase M b n) := by
  cases t with
  | none => simp [thetaRow, polyFactor, thetaConstant_zeroChar]
  | some p => exact thetaConstantDeriv_zeroChar hc h hM b p

theorem sum_fourierWeight_mul {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsReducedPoint c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (SiegelIndex g)) :
    ∑ b, fourierWeight M τ k b * thetaRow hM τ b t = shiftedRow M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (intVecToComplex k ⬝ᵥ τ *ᵥ intVecToComplex k))) with hC
  simp only [thetaRow_eq hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (summable_row hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, fourierWeight M τ k b * (polyFactor t n * (gaussTerm τ n * charPhase M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then polyFactor t n * (gaussTerm τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, fourierWeight M τ k b * (polyFactor t n * (gaussTerm τ n * charPhase M b n)) =
        polyFactor t n * gaussTerm τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            charPhase M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [fourierWeight, hC]
      ring
    rw [h2, sum_char hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [shiftedRow, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end AbcNumberFields.ThetaHeights.FrameJacobianReduced
