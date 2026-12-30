module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.TorusJacobians.OperatorSeries

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.ZJacobianOperator

open Matrix Complex

variable {g : ℕ}

def decayConstant (g : ℕ) : ℝ :=
  ∑' m : Fin g → ℤ, ∏ j, Real.exp (-|(m j : ℝ)|)

def levelBound (g : ℕ) (c : ℝ) : ℕ :=
  ⌈(6 * g + 4) / c ^ 2 + (6 * decayConstant g + 1) / c ^ 4⌉₊ + 1

private lemma norm_seriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖seriesTerm τ u z‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) -
      2 * Real.pi * (u ⬝ᵥ fun j => (z j).im)) := by
  rw [seriesTerm, Complex.norm_exp]
  congr 1
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

private lemma quadratic_add {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Yᵀ = Y) (u w : Fin g → ℝ) :
    (u + w) ⬝ᵥ Y *ᵥ (u + w) = u ⬝ᵥ Y *ᵥ u + 2 * (w ⬝ᵥ Y *ᵥ u) + w ⬝ᵥ Y *ᵥ w := by
  have h : u ⬝ᵥ Y *ᵥ w = w ⬝ᵥ Y *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hY, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [h]
  ring

private lemma abs_le_sq_of_int (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  nlinarith [sq_abs (m : ℝ)]

private lemma quadratic_lower {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hred : IsReducedPoint c τ) {M : ℝ} (hM : 0 < M) (hcM : 3 * g ≤ c ^ 2 * M ^ 2)
    (m : Fin g → ℤ) (ρ : Fin g → ℝ) (hρ : ∀ j, |ρ j| ≤ 3 / (2 * M)) :
    (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| ≤
      M ^ 2 * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (m j : ℝ)) +
        2 * M * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
  set mr : Fin g → ℝ := fun j => (m j : ℝ) with hmr
  have h1 := hred.2.2.1 mr
  have hYij : ∀ i j, |(τ i j).im| ≤ (τ i i).im / c := fun i j => by
    rw [le_div_iff₀ hc, mul_comm]
    exact (hred.2.1 i j).trans (min_le_left _ _)
  have hrow : ∀ i, |∑ j, (τ i j).im * ρ j| ≤ g * ((τ i i).im / c) * (3 / (2 * M)) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |(τ i j).im * ρ j| ≤ ∑ _j : Fin g, (τ i i).im / c * (3 / (2 * M)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hYij i j) (hρ j) (abs_nonneg _)
            (div_nonneg ((hc.le.trans (hred.1 i))) hc.le)
      _ = g * ((τ i i).im / c) * (3 / (2 * M)) := by simp [mul_assoc]
  have h2 : -(∑ i, |mr i| * (3 * g * (τ i i).im / c)) ≤ 2 * M * (mr ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
    have he : mr ⬝ᵥ τ.map Complex.im *ᵥ ρ = ∑ i, mr i * ∑ j, (τ i j).im * ρ j := by
      simp [dotProduct, mulVec]
    have hb : |mr ⬝ᵥ τ.map Complex.im *ᵥ ρ| ≤
        ∑ i, |mr i| * (g * ((τ i i).im / c) * (3 / (2 * M))) := by
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    have hb2 : 2 * M * (∑ i, |mr i| * (g * ((τ i i).im / c) * (3 / (2 * M)))) =
        ∑ i, |mr i| * (3 * g * (τ i i).im / c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have := neg_abs_le (mr ⬝ᵥ τ.map Complex.im *ᵥ ρ)
    nlinarith
  have h3 : ∀ i, (c ^ 2 * M ^ 2 - 3 * g) * |mr i| ≤
      M ^ 2 * (c * ((τ i i).im * mr i ^ 2)) - |mr i| * (3 * g * (τ i i).im / c) := by
    intro i
    have ha := abs_le_sq_of_int (m i)
    have hy : c ≤ (τ i i).im := hred.1 i
    have hy0 : 0 < (τ i i).im := hc.trans_le hy
    set a := |mr i|
    set y := (τ i i).im
    have hsq : mr i ^ 2 = a ^ 2 := (sq_abs _).symm
    rw [hsq]
    have ha0 : 0 ≤ a := abs_nonneg _
    have ha2 : a ≤ a ^ 2 := by rw [← hsq]; exact ha
    have key : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤
        c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) := by
      have e : c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) =
          M ^ 2 * c ^ 2 * y * a ^ 2 - 3 * g * y * a := by
        field_simp
      rw [e]
      have t1 : M ^ 2 * c ^ 2 * y * a ≤ M ^ 2 * c ^ 2 * y * a ^ 2 :=
        mul_le_mul_of_nonneg_left ha2 (by positivity)
      have t2 : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤ y * ((c ^ 2 * M ^ 2 - 3 * g) * a) :=
        mul_le_mul_of_nonneg_right hy (mul_nonneg (by linarith) ha0)
      nlinarith
    exact le_of_mul_le_mul_left key hc
  calc (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| = ∑ i, (c ^ 2 * M ^ 2 - 3 * g) * |mr i| := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i, (M ^ 2 * (c * ((τ i i).im * mr i ^ 2)) - |mr i| * (3 * g * (τ i i).im / c)) :=
        Finset.sum_le_sum fun i _ => h3 i
    _ = M ^ 2 * (c * ∑ i, (τ i i).im * mr i ^ 2) - ∑ i, |mr i| * (3 * g * (τ i i).im / c) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg M)]


private lemma summable_decay : ∀ g : ℕ,
    Summable fun m : Fin g → ℤ => ∏ j, Real.exp (-|(m j : ℝ)|)
  | 0 => Summable.of_finite
  | g + 1 => by
    have hs : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · simpa using Real.summable_exp_neg_nat
      · simpa using Real.summable_exp_neg_nat
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (summable_decay g) (fun n => (Real.exp_pos _).le)
      fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma decayConstant_nonneg (g : ℕ) : 0 ≤ decayConstant g :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

private lemma levelBound_spec {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : levelBound g c ≤ M) :
    1 ≤ (M : ℝ) ∧ 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2 ∧
      6 * decayConstant g + 1 ≤ c ^ 4 * (M : ℝ) ^ 2 := by
  set X := (6 * (g : ℝ) + 4) / c ^ 2 + (6 * decayConstant g + 1) / c ^ 4
  have h1 : (0 : ℝ) ≤ (6 * g + 4) / c ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ (6 * decayConstant g + 1) / c ^ 4 :=
    div_nonneg (by linarith [decayConstant_nonneg g]) (by positivity)
  have hX : X + 1 ≤ (M : ℝ) := by
    have := Nat.le_ceil X
    have hM' : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at hM'
    linarith
  have hM1 : 1 ≤ (M : ℝ) := by linarith
  have hMM : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  refine ⟨hM1, ?_, ?_⟩
  · have : (6 * g + 4) / c ^ 2 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have : (6 * decayConstant g + 1) / c ^ 4 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith

private lemma smallness {c M C : ℝ} (hM : 1 ≤ M) (h1 : 6 * g + 4 ≤ c ^ 2 * M ^ 2)
    (h2 : 6 * C + 1 ≤ c ^ 4 * M ^ 2) :
    (1 + 2 * M ^ 2) * Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) * C < 1 := by
  set t := Real.pi * (c ^ 2 * M ^ 2 - 3 * g) - 2 with ht
  have hpi := Real.pi_gt_three
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : 0 ≤ c ^ 2 * M ^ 2 - 3 * g := by linarith
  have hmul : 3 * (c ^ 2 * M ^ 2 - 3 * g) ≤ Real.pi * (c ^ 2 * M ^ 2 - 3 * g) :=
    mul_le_mul_of_nonneg_right hpi.le hpos
  have htc : c ^ 2 * M ^ 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) htc
  have hexp := Real.quadratic_le_exp_of_nonneg ht0
  have hsq : (c ^ 2 * M ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) htc 2
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hkey : (1 + 2 * M ^ 2) * C < Real.exp t := by
    have e1 : (c ^ 2 * M ^ 2) ^ 2 = M ^ 2 * (c ^ 4 * M ^ 2) := by ring
    have e2 : M ^ 2 * (6 * C + 1) ≤ M ^ 2 * (c ^ 4 * M ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have he : Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    rw [ht]
    ring
  rw [he, mul_right_comm, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
  exact hkey


private lemma levelPoint_class {M : ℕ} (hM : 0 < M) (r m : Fin g → ℤ) :
    levelPoint M (r + ((M : ℤ) ^ 2) • m) = levelPoint M r + fun j => (M : ℝ) * (m j : ℝ) := by
  funext j
  have : (M : ℝ) ≠ 0 := by positivity
  simp only [levelPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private lemma operatorCoeff_add (l : Option (Fin g) → ℂ) (u w : Fin g → ℝ) :
    operatorCoeff l (u + w) =
      operatorCoeff l u + 2 * Real.pi * I * ∑ j, l (some j) * (w j : ℂ) := by
  simp only [operatorCoeff, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma norm_seriesTerm_add {τ : Matrix (Fin g) (Fin g) ℂ}
    (hY : (τ.map Complex.im)ᵀ = τ.map Complex.im) (u w : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖seriesTerm τ (u + w) z‖ = ‖seriesTerm τ u z‖ * Real.exp (-Real.pi *
      (w ⬝ᵥ τ.map Complex.im *ᵥ w + 2 * (w ⬝ᵥ (τ.map Complex.im *ᵥ u + fun j => (z j).im)))) := by
  rw [norm_seriesTerm, norm_seriesTerm, ← Real.exp_add, quadratic_add hY]
  congr 1
  simp only [add_dotProduct, dotProduct_add]
  ring

private lemma weight_le {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 0 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp t := by
    have := Real.add_one_le_exp t
    nlinarith
  have h2 : Real.exp (-(D * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ ((1 + 2 * B) * Real.exp t) * Real.exp (-(2 * t)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + 2 * B) * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

private lemma weight_le_of_one_le {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 1 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1)
    nlinarith
  have h2 : t - 1 + -(D * t) ≤ 2 - D + -t := by nlinarith
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤
        ((1 + 2 * B) * Real.exp (t - 1)) * Real.exp (-(D * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 2 * B) * Real.exp (t - 1 + -(D * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (1 + 2 * B) * Real.exp (2 - D + -t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
    _ = (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by rw [Real.exp_add, mul_assoc]

private lemma prod_exp_neg_abs (m : Fin g → ℤ) :
    ∏ j, Real.exp (-|(m j : ℝ)|) = Real.exp (-∑ j, |(m j : ℝ)|) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

private lemma class_bound {c : ℝ} (hc : 0 < c) {M : ℕ} (hM0 : 0 < M)
    (hcM : 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (hred : IsReducedPoint c τ) (z : Fin g → ℂ) (l : Option (Fin g) → ℂ) {x : Fin g → ℝ}
    (hx : τ.map Complex.im *ᵥ x = fun j => (z j).im) (r : Fin g → ℤ)
    (hr : ∀ j, |levelPoint M r j + x j| ≤ 3 / (2 * M)) {A : ℝ}
    (hA : ‖operatorCoeff l (levelPoint M r)‖ ≤ A) (hl : ∀ j, ‖l (some j)‖ ≤ M * A / Real.pi)
    (h : ∑' m, operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) :
    ‖operatorCoeff l (levelPoint M r)‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * decayConstant g * A := by
  have hYs : (τ.map Complex.im)ᵀ = τ.map Complex.im := by
    rw [← Matrix.transpose_map, hτ.1.eq]
  set u := levelPoint M r with hu
  set E := seriesTerm τ u z with hE
  set D := Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g) with hDdef
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : 2 ≤ D := by
    have h4 : (4 : ℝ) ≤ c ^ 2 * (M : ℝ) ^ 2 - 3 * g := by linarith
    nlinarith [Real.pi_gt_three]
  have hbound : ∀ m : Fin g → ℤ, ‖operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • m)‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * ∑ j, |(m j : ℝ)|) *
        Real.exp (-(D * ∑ j, |(m j : ℝ)|))) := by
    intro m
    set t := ∑ j, |(m j : ℝ)| with htdef
    rw [operatorTerm, levelPoint_class hM0, norm_mul]
    have hc1 : ‖operatorCoeff l (u + fun j => (M : ℝ) * m j)‖ ≤ A * (1 + 2 * M ^ 2 * t) := by
      rw [operatorCoeff_add]
      refine (norm_add_le _ _).trans ?_
      have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have hs : ‖∑ j, l (some j) * (((M : ℝ) * m j : ℝ) : ℂ)‖ ≤
          ∑ j, (M * A / Real.pi * M) * |(m j : ℝ)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hMr, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl j) hMr.le)
          (abs_nonneg _)
      rw [← Finset.mul_sum] at hs
      rw [norm_mul, h2pi]
      have e : 2 * Real.pi * (M * A / Real.pi * M * t) = A * (2 * M ^ 2 * t) := by
        field_simp
      nlinarith [Real.pi_pos]
    have hE' : ‖seriesTerm τ (u + fun j => (M : ℝ) * m j) z‖ ≤ ‖E‖ * Real.exp (-(D * t)) := by
      rw [norm_seriesTerm_add hYs]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hw : (fun j => (M : ℝ) * (m j : ℝ)) = (M : ℝ) • fun j => (m j : ℝ) := by
        funext j
        simp
      have hρ : τ.map Complex.im *ᵥ u + (fun j => (z j).im) = τ.map Complex.im *ᵥ (u + x) := by
        rw [mulVec_add, hx]
      rw [hρ, hw]
      have hq := quadratic_lower hc hred hMr (by linarith) m (u + x) fun j => hr j
      have hq' := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
      simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
      rw [hDdef]
      nlinarith
    calc ‖operatorCoeff l (u + fun j => (M : ℝ) * m j)‖ *
          ‖seriesTerm τ (u + fun j => (M : ℝ) * m j) z‖ ≤
          (A * (1 + 2 * M ^ 2 * t)) * (‖E‖ * Real.exp (-(D * t))) :=
          mul_le_mul hc1 hE' (norm_nonneg _) (by positivity)
      _ = A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * t) * Real.exp (-(D * t))) := by ring
  have hK : 0 ≤ A * ‖E‖ := mul_nonneg hA0 (norm_nonneg _)
  have hsum : Summable fun m : Fin g → ℤ => operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • m) := by
    refine Summable.of_norm_bounded ((summable_decay g).mul_left (A * ‖E‖ * (1 + 2 * M ^ 2)))
      fun m => (hbound m).trans ?_
    rw [prod_exp_neg_abs, mul_assoc (A * ‖E‖)]
    exact mul_le_mul_of_nonneg_left
      (weight_le (B := (M : ℝ) ^ 2) (by positivity) hD
        (Finset.sum_nonneg fun j _ => abs_nonneg _)) hK
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  rw [h] at hsplit
  have h0 : operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • 0) = operatorCoeff l u * E := by
    simp [operatorTerm, hu, hE]
  rw [h0] at hsplit
  have hlead : ‖operatorCoeff l u * E‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * decayConstant g := by
    have heq : operatorCoeff l u * E = -∑' m, if m = 0 then 0 else
        operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • m) := by
      linear_combination -hsplit
    rw [heq, norm_neg]
    refine tsum_of_norm_bounded ((summable_decay g).hasSum.mul_left
      (A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)))) fun m => ?_
    split_ifs with hm
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hK (by positivity))
        (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
    · refine (hbound m).trans ?_
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
      have hk1 : (1 : ℝ) ≤ |(m k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      have ht1 : 1 ≤ ∑ j, |(m j : ℝ)| :=
        hk1.trans (Finset.single_le_sum (fun j _ => abs_nonneg ((m j : ℝ))) (Finset.mem_univ k))
      rw [prod_exp_neg_abs, mul_assoc (A * ‖E‖)]
      exact mul_le_mul_of_nonneg_left
        (weight_le_of_one_le (B := (M : ℝ) ^ 2) (by positivity) hD ht1) hK
  have hEpos : 0 < ‖E‖ := by
    rw [hE, norm_seriesTerm]
    exact Real.exp_pos _
  rw [norm_mul] at hlead
  have hfin : ‖operatorCoeff l u‖ * ‖E‖ ≤
      ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D) * decayConstant g * A) * ‖E‖ := by
    calc ‖operatorCoeff l u‖ * ‖E‖ ≤
        A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * decayConstant g := hlead
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hEpos

theorem operator_eq_zero_of_classes {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : levelBound g c ≤ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hred : IsReducedPoint c τ) (z : Fin g → ℂ)
    (l : Option (Fin g) → ℂ)
    (h : ∀ r : Fin g → ℤ, ∑' m, operatorTerm M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) : l = 0 := by
  obtain ⟨hM1, hcM, hcM'⟩ := levelBound_spec hc hM
  have hMr : (0 : ℝ) < M := by linarith
  have hM0 : 0 < M := by exact_mod_cast hMr
  have hdet : IsUnit (τ.map Complex.im).det := (hτ.2.det_pos).ne'.isUnit
  set x : Fin g → ℝ := (τ.map Complex.im)⁻¹ *ᵥ fun j => (z j).im with hxdef
  have hx : τ.map Complex.im *ᵥ x = fun j => (z j).im := by
    rw [hxdef, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set r0 : Fin g → ℤ := fun j => round (-((M : ℝ) * x j)) with hr0
  have hr0b : ∀ j, |levelPoint M r0 j + x j| ≤ 1 / (2 * M) := by
    intro j
    have hround := abs_sub_round (-((M : ℝ) * x j))
    have e : levelPoint M r0 j + x j =
        -((-((M : ℝ) * x j)) - round (-((M : ℝ) * x j))) / M := by
      simp only [levelPoint, hr0]
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hMr, div_le_div_iff₀ hMr (by positivity)]
    nlinarith
  have hrb : ∀ o : Option (Fin g), ∀ j,
      |levelPoint M (o.elim r0 fun k => r0 + Pi.single k 1) j + x j| ≤ 3 / (2 * M) := by
    intro o j
    have e2 : 3 / (2 * (M : ℝ)) = 1 / (2 * M) + 1 / M := by
      field_simp
      ring
    cases o with
    | none =>
      refine (hr0b j).trans ?_
      rw [e2]
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith
    | some k =>
      change |levelPoint M (r0 + Pi.single k 1) j + x j| ≤ _
      have e : levelPoint M (r0 + Pi.single k 1) j + x j =
          (levelPoint M r0 j + x j) + ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
        simp only [levelPoint, Pi.add_apply, Int.cast_add]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M| ≤ 1 / M := by
        rw [abs_div, abs_of_pos hMr]
        gcongr
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
      have := hr0b j
      rw [e2]
      linarith
  set α : Option (Fin g) → ℂ :=
    fun o => operatorCoeff l (levelPoint M (o.elim r0 fun k => r0 + Pi.single k 1)) with hαdef
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hαs : ∀ k, α (some k) = α none + 2 * Real.pi * I * l (some k) / M := by
    intro k
    have e : levelPoint M (r0 + Pi.single k 1) =
        levelPoint M r0 + fun j => ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
      funext j
      simp only [levelPoint, Pi.add_apply, Int.cast_add]
      ring
    change operatorCoeff l (levelPoint M (r0 + Pi.single k 1)) =
      operatorCoeff l (levelPoint M r0) + _
    rw [e, operatorCoeff_add, Finset.sum_eq_single k]
    · simp
      ring
    · intro j _ hj
      simp [hj]
    · simp
  set A := Finset.univ.sup' Finset.univ_nonempty fun o => ‖α o‖ with hAdef
  have hαA : ∀ o, ‖α o‖ ≤ A := fun o => Finset.le_sup' (fun o => ‖α o‖) (Finset.mem_univ o)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hαA none)
  have hlA : ∀ k, ‖l (some k)‖ ≤ M * A / Real.pi := by
    intro k
    have e : l (some k) = (α (some k) - α none) * M / (2 * Real.pi * I) := by
      rw [hαs k]
      field_simp
      ring
    have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [e, norm_div, norm_mul, Complex.norm_natCast, h2pi]
    have hs : ‖α (some k) - α none‖ ≤ A + A :=
      (norm_sub_le _ _).trans (add_le_add (hαA _) (hαA _))
    calc ‖α (some k) - α none‖ * M / (2 * Real.pi) ≤ (A + A) * M / (2 * Real.pi) := by
          gcongr
      _ = M * A / Real.pi := by
          field_simp
          ring
  have hε := smallness hM1 hcM hcM'
  have hα_le : ∀ o, ‖α o‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * decayConstant g * A :=
    fun o => class_bound hc hM0 hcM hτ hred z l hx _ (hrb o) (hαA o) hlA (h _)
  have hAz : A = 0 := by
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun o => ‖α o‖
    have h1 := hα_le o
    rw [← ho] at h1
    nlinarith
  have hα0 : ∀ o, α o = 0 := fun o => norm_le_zero_iff.mp (hAz ▸ hαA o)
  have hl0 : ∀ k, l (some k) = 0 := by
    intro k
    have := hαs k
    rw [hα0, hα0, zero_add, eq_comm] at this
    simpa [Real.pi_ne_zero, I_ne_zero, hM0.ne'] using this
  funext o
  cases o with
  | none =>
    have := hα0 none
    simpa [hαdef, operatorCoeff, hl0] using this
  | some k => simpa using hl0 k

end AbcNumberFields.ThetaHeights.ZJacobianOperator
