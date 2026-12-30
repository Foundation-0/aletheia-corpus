module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter

variable {g : ℕ}

private lemma exists_mul_sq_sum_abs_le {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hzero : ∀ x : Fin g → ℝ, ∑ i, |x i| = 0 → x = 0 := fun x hx => funext fun i =>
    abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hx i
      (Finset.mem_univ i))
  have hmem : ∀ x : Fin g → ℝ, ∑ i, |x i| ≠ 0 → ∑ i, |((∑ i, |x i|)⁻¹ • x) i| = 1 := by
    intro x hx
    have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg h0, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hx
  have exists_pow_mul_mem₂ : ∀ (x : Fin g → ℝ) (s : ℝ),
      (s • x) ⬝ᵥ Y *ᵥ (s • x) = s ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
    intro x s
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hSc : IsCompact {x : Fin g → ℝ | ∑ i, |x i| = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← show ∑ i, |x i| = 1 from hx]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rcases Set.eq_empty_or_nonempty {x : Fin g → ℝ | ∑ i, |x i| = 1} with hE | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : ∑ i, |x i| = 0
    · simp [hzero x hx]
    · have h := hmem x hx
      have : (∑ i, |x i|)⁻¹ • x ∈ {x : Fin g → ℝ | ∑ i, |x i| = 1} := h
      rw [hE] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨x₀, hx₀, hmin⟩ := hSc.exists_isMinOn hne hcont.continuousOn
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl
      simp at hx₀
    have hc : 0 < x₀ ⬝ᵥ Y *ᵥ x₀ := by simpa using hY.dotProduct_mulVec_pos hx₀0
    refine ⟨_, hc, fun x => ?_⟩
    by_cases hx : ∑ i, |x i| = 0
    · simp [hzero x hx]
    · have h1 : x₀ ⬝ᵥ Y *ᵥ x₀ ≤ (∑ i, |x i|)⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
        rw [← exists_pow_mul_mem₂]
        exact isMinOn_iff.1 hmin _ (hmem x hx)
      have h2 : 0 < (∑ i, |x i|) ^ 2 :=
        pow_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hx)) 2
      calc x₀ ⬝ᵥ Y *ᵥ x₀ * (∑ i, |x i|) ^ 2
          ≤ (∑ i, |x i|)⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * (∑ i, |x i|) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 h2.le
        _ = x ⬝ᵥ Y *ᵥ x := by field_simp

private lemma im_dotProduct_mulVec_ofReal (X : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ X *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ X.map im *ᵥ x := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma norm_dotProduct_mulVec_ofReal_le {X : Matrix (Fin g) (Fin g) ℂ} {K : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ K) (x : Fin g → ℝ) :
    ‖(fun j => (x j : ℂ)) ⬝ᵥ X *ᵥ fun j => (x j : ℂ)‖ ≤ K * (∑ i, |x i|) ^ 2 := by
  show ‖∑ i, (x i : ℂ) * ∑ j, X i j * (x j : ℂ)‖ ≤ _
  calc _ ≤ ∑ i, |x i| * ∑ j, K * |x j| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hX i j) (abs_nonneg _)
    _ = K * (∑ i, |x i|) ^ 2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma norm_siegelDirection_apply_le (p : SiegelIndex g) (i j : Fin g) :
    ‖siegelDirection p i j‖ ≤ 2 := by
  have h : ∀ a b : Fin g, ‖(Matrix.single a b (1 : ℂ)) i j‖ ≤ 1 := by
    intro a b
    rw [Matrix.single_apply]
    split_ifs <;> simp
  calc ‖siegelDirection p i j‖
      ≤ ‖(Matrix.single p.1.1 p.1.2 (1 : ℂ)) i j‖ + ‖(Matrix.single p.1.2 p.1.1 (1 : ℂ)) i j‖ := by
        rw [siegelDirection, Matrix.add_apply]
        exact norm_add_le _ _
    _ ≤ 2 := by linarith [h p.1.1 p.1.2, h p.1.2 p.1.1]

private lemma dotProduct_sum_smul_mulVec {ι : Type*} (s : Finset ι) (t : ι → ℂ)
    (E : ι → Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (∑ p ∈ s, t p • E p) *ᵥ u = ∑ p ∈ s, t p * (u ⬝ᵥ E p *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih,
      smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma dotProduct_siegelChart_mulVec (τ : Matrix (Fin g) (Fin g) ℂ)
    (t : SiegelIndex g → ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ siegelChart τ t *ᵥ u = u ⬝ᵥ τ *ᵥ u + ∑ p, t p * (u ⬝ᵥ siegelDirection p *ᵥ u) := by
  rw [siegelChart, add_mulVec, dotProduct_add, dotProduct_sum_smul_mulVec]

private lemma half_mul_sq_le_im_siegelChart {τ : Matrix (Fin g) (Fin g) ℂ} {c : ℝ}
    (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {t : SiegelIndex g → ℂ}
    (ht : 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) * ‖t‖ ≤ c) (x : Fin g → ℝ) :
    c / 2 * (∑ i, |x i|) ^ 2 ≤
      ((fun j => (x j : ℂ)) ⬝ᵥ siegelChart τ t *ᵥ fun j => (x j : ℂ)).im := by
  have hsum : ‖∑ p, t p * ((fun j => (x j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ fun j => (x j : ℂ))‖ ≤
      (Fintype.card (SiegelIndex g) : ℝ) * ‖t‖ * (2 * (∑ i, |x i|) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p, ‖t p * ((fun j => (x j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ fun j => (x j : ℂ))‖
        ≤ ∑ _p : SiegelIndex g, ‖t‖ * (2 * (∑ i, |x i|) ^ 2) :=
          Finset.sum_le_sum fun p _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm t p)
              (norm_dotProduct_mulVec_ofReal_le (norm_siegelDirection_apply_le p) x)
              (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have him := abs_le.1 ((abs_im_le_norm _).trans hsum)
  rw [dotProduct_siegelChart_mulVec, add_im, im_dotProduct_mulVec_ofReal]
  have hs2 : 0 ≤ (∑ i, |x i|) ^ 2 := sq_nonneg _
  have h1 := mul_nonneg (sub_nonneg.2 ht) hs2
  have h2 := mul_nonneg (norm_nonneg t) hs2
  nlinarith [hc x, him.1]

private lemma siegel_siegelChart {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x)
    {t : SiegelIndex g → ℂ} (ht : 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) * ‖t‖ ≤ c) :
    Siegel (siegelChart τ t) := by
  have hE : ∀ p : SiegelIndex g, (siegelDirection p)ᵀ = siegelDirection p := fun p => by
    simp [siegelDirection, transpose_add, add_comm]
  have hsymm : (siegelChart τ t).IsSymm := by
    simp only [Matrix.IsSymm, siegelChart, transpose_add, transpose_sum, transpose_smul, hE,
      hτ.eq]
  refine ⟨hsymm, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [hsymm.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hs : 0 < ∑ i, |x i| :=
      Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.2 hi⟩
    have h := half_mul_sq_le_im_siegelChart hc ht x
    rw [im_dotProduct_mulVec_ofReal] at h
    simp only [star_trivial]
    nlinarith [pow_pos hs 2]

private lemma summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-(a * |(k : ℝ)|)) := by
  have hg : Summable fun n : ℕ => Real.exp (-a) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  refine Summable.of_nat_of_neg (hg.congr fun n => ?_) (hg.congr fun n => ?_)
  · rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_natCast, Nat.abs_cast]
    ring
  · rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    ring

private lemma summable_exp_neg_mul_sum_abs {a : ℝ} (ha : 0 < a) (v : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-(a * ∑ j, |(n j : ℝ) + v j|)) := by
  classical
  let f : Fin g → ℤ → ℝ := fun j k => Real.exp (a * |v j|) * Real.exp (-(a * |(k : ℝ)|))
  have hf : ∀ j, Summable (f j) := fun j => (summable_exp_neg_mul_abs_int ha).mul_left _
  have hf0 : ∀ j k, 0 ≤ f j k := fun j k => by positivity
  have hprod : Summable fun n : Fin g → ℤ => ∏ j, f j (n j) := by
    refine summable_of_sum_le (c := ∏ j, ∑' k, f j k)
      (fun n => Finset.prod_nonneg fun j _ => hf0 j _) fun s => ?_
    let U : Finset ℤ := s.biUnion fun n => Finset.univ.image n
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => U := fun n hn =>
      Fintype.mem_piFinset.2 fun j =>
        Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
    calc ∑ n ∈ s, ∏ j, f j (n j) ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => U, ∏ j, f j (n j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun n _ _ =>
            Finset.prod_nonneg fun j _ => hf0 j _
      _ = ∏ j, ∑ k ∈ U, f j k := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ j, ∑' k, f j k := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun k _ => hf0 j k)
          fun j _ => (hf j).sum_le_tsum U fun k _ => hf0 j k
  refine hprod.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  have hexp : ∏ j, f j (n j) = Real.exp (∑ j, (a * |v j| + -(a * |(n j : ℝ)|))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => (Real.exp_add _ _).symm
  rw [hexp, Real.exp_le_exp, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := abs_add_le ((n j : ℝ) + v j) (-(v j))
  simp only [add_neg_cancel_right, abs_neg] at h
  nlinarith

private lemma exp_neg_mul_sq_le {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    Real.exp (-(k * s ^ 2)) ≤ Real.exp k * Real.exp (-(k * s)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hk (sq_nonneg (s - 1 / 2))]

private def characteristicShift (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => n j + ((a j : ℕ) : ℝ) / M

private def thetaExponent (M : ℕ) (c : Characteristic g M) (X : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) : ℂ :=
  Real.pi * I * ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
      fun j => (characteristicShift M c.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ))

private lemma thetaConstant_eq_tsum (M : ℕ) (X : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) :
    thetaConstant M X c = ∑' n, cexp (thetaExponent M c X n) := by
  refine tsum_congr fun n => ?_
  simp only [thetaExponent, characteristicShift, Pi.zero_apply, zero_add]
  push_cast
  rfl

private lemma norm_exp_thetaExponent (M : ℕ) (c : Characteristic g M)
    (X : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖cexp (thetaExponent M c X n)‖ = Real.exp (-(Real.pi *
      ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ X *ᵥ
        fun j => (characteristicShift M c.1 n j : ℂ)).im)) := by
  have hB : ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)) =
      ((characteristicShift M c.1 n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [Complex.norm_exp, thetaExponent, hB]
  congr 1
  simp [Complex.mul_re]

private def chartDerivative (x : Fin g → ℝ) : (SiegelIndex g → ℂ) →L[ℂ] ℂ :=
  ∑ p, (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ fun j => (x j : ℂ))) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SiegelIndex g => ℂ) p

private lemma thetaExponent_siegelChart (M : ℕ) (c : Characteristic g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : SiegelIndex g → ℂ) (n : Fin g → ℤ) :
    thetaExponent M c (siegelChart τ t) n =
      thetaExponent M c τ n + chartDerivative (characteristicShift M c.1 n) t := by
  have hL : chartDerivative (characteristicShift M c.1 n) t = ∑ p, t p * (Real.pi * I *
      ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ
        fun j => (characteristicShift M c.1 n j : ℂ))) := by
    simp only [chartDerivative, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hL, thetaExponent, thetaExponent, dotProduct_siegelChart_mulVec, mul_add, Finset.mul_sum]
  have : ∀ p, (Real.pi : ℂ) * I * (t p * ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ
      siegelDirection p *ᵥ fun j => (characteristicShift M c.1 n j : ℂ))) =
      t p * (Real.pi * I * ((fun j => (characteristicShift M c.1 n j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ
        fun j => (characteristicShift M c.1 n j : ℂ))) := fun p => by ring
  simp only [this]
  ring

private lemma norm_chartDerivative_le (x : Fin g → ℝ) :
    ‖chartDerivative x‖ ≤
      (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi * (∑ j, |x j|) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  simp only [chartDerivative, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p, ‖(Real.pi : ℂ) * I * ((fun j => (x j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ
          fun j => (x j : ℂ)) * t p‖
      ≤ ∑ _p : SiegelIndex g, 2 * Real.pi * (∑ j, |x j|) ^ 2 * ‖t‖ :=
        Finset.sum_le_sum fun p _ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, mul_one]
          have h1 := norm_dotProduct_mulVec_ofReal_le (norm_siegelDirection_apply_le p) x
          have h2 := norm_le_pi_norm t p
          have h3 : 0 ≤ ‖t p‖ := norm_nonneg _
          have h4 := Real.pi_pos
          calc Real.pi * ‖(fun j => (x j : ℂ)) ⬝ᵥ siegelDirection p *ᵥ fun j => (x j : ℂ)‖ *
                ‖t p‖ ≤ Real.pi * (2 * (∑ j, |x j|) ^ 2) * ‖t‖ := by gcongr
            _ = _ := by ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring


private lemma one_add_pow_three_le {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    (1 + y) ^ 3 ≤ 27 / r ^ 3 * Real.exp r * Real.exp (r * y) := by
  have h1 : r * (1 + y) / 3 ≤ Real.exp (r * (1 + y) / 3) := by
    linarith [Real.add_one_le_exp (r * (1 + y) / 3)]
  have h2 : (r * (1 + y) / 3) ^ 3 ≤ Real.exp r * Real.exp (r * y) := by
    calc (r * (1 + y) / 3) ^ 3 ≤ Real.exp (r * (1 + y) / 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp r * Real.exp (r * y) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
  calc (1 + y) ^ 3 = 27 / r ^ 3 * (r * (1 + y) / 3) ^ 3 := by
        field_simp
        ring
    _ ≤ 27 / r ^ 3 * (Real.exp r * Real.exp (r * y)) := by gcongr
    _ = _ := by ring

private lemma hasFDerivAt_tsum_smul {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {s : Set E} (hs : IsOpen s)
    (hs' : IsPreconnected s) {φ : ι → E → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {b : ι → ℝ}
    (hφ : ∀ n t, HasFDerivAt (φ n) (φ n t • ℓ n) t) (hb : ∀ n, ∀ t ∈ s, ‖φ n t‖ ≤ b n)
    (hb0 : ∀ n, 0 ≤ b n) {v : ι → V} (hv : Summable fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖)
    {t : E} (ht : t ∈ s) :
    HasFDerivAt (fun t => ∑' n, φ n t • v n) (∑' n, φ n t • (ℓ n).smulRight (v n)) t := by
  have hd : ∀ n t, HasFDerivAt (fun t => φ n t • v n) (φ n t • (ℓ n).smulRight (v n)) t := by
    intro n t
    convert (hφ n t).smul_const (v n) using 1
    ext h
    simp [smul_smul]
  refine hasFDerivAt_tsum_of_isPreconnected (u := fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖) hv hs hs'
    (fun n t _ => hd n t) (fun n t ht => ?_) ht ?_ ht
  · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
    exact mul_le_mul (hb n t ht)
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (ℓ n)]) (norm_nonneg _))
      (by positivity) (hb0 n)
  · refine hv.of_norm_bounded fun n => ?_
    rw [norm_smul]
    have h1 : b n ≤ b n * (1 + ‖ℓ n‖) :=
      le_mul_of_one_le_right (hb0 n) (by linarith [norm_nonneg (ℓ n)])
    exact mul_le_mul_of_nonneg_right ((hb n t ht).trans h1) (norm_nonneg _)

private lemma contDiffOn_tsum_smul {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} (hs : IsOpen s) (hs' : IsPreconnected s) {φ : ι → E → ℂ}
    {ℓ : ι → E →L[ℂ] ℂ} {b : ι → ℝ} (hφ : ∀ n t, HasFDerivAt (φ n) (φ n t • ℓ n) t)
    (hb : ∀ n, ∀ t ∈ s, ‖φ n t‖ ≤ b n) (hb0 : ∀ n, 0 ≤ b n) (k : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (v : ι → V),
      Summable (fun n => b n * (1 + ‖ℓ n‖) ^ (k + 1) * ‖v n‖) →
      ContDiffOn ℂ k (fun t => ∑' n, φ n t • v n) s := by
  induction k with
  | zero =>
    intro V _ _ _ v hv
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hasFDerivAt_tsum_smul hs hs' hφ hb hb0 (by simpa using hv)
      ht).continuousAt.continuousWithinAt
  | succ k ih =>
    intro V _ _ _ v hv
    have hv1 : Summable fun n => b n * (1 + ‖ℓ n‖) * ‖v n‖ := by
      refine hv.of_nonneg_of_le
        (fun n => mul_nonneg (mul_nonneg (hb0 n) (by positivity)) (norm_nonneg _)) fun n => ?_
      have h : 1 + ‖ℓ n‖ ≤ (1 + ‖ℓ n‖) ^ (k + 1 + 1) :=
        le_self_pow₀ (by linarith [norm_nonneg (ℓ n)]) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hb0 n)) (norm_nonneg _)
    have hD := fun t (ht : t ∈ s) => hasFDerivAt_tsum_smul hs hs' hφ hb hb0 hv1 ht
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih (fun n => (ℓ n).smulRight (v n)) ?_).congr fun t ht => (hD t ht).fderiv
    refine hv.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (hb0 n) (by positivity)) (norm_nonneg _)) fun n => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc b n * (1 + ‖ℓ n‖) ^ (k + 1) * (‖ℓ n‖ * ‖v n‖)
        ≤ b n * (1 + ‖ℓ n‖) ^ (k + 1) * ((1 + ‖ℓ n‖) * ‖v n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (ℓ n)]) (norm_nonneg _))
            (mul_nonneg (hb0 n) (by positivity))
      _ = _ := by ring

private lemma siegelChart_add_smul (τ : Matrix (Fin g) (Fin g) ℂ) (t : SiegelIndex g → ℂ)
    (p : SiegelIndex g) (r : ℂ) :
    siegelChart τ t + r • siegelDirection p = siegelChart τ (t + r • Pi.single p 1) := by
  classical
  simp only [siegelChart, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
    add_assoc]
  congr 2
  simp [Pi.single_apply, ite_smul]

theorem frameJacobianSmooth_holds : FrameJacobianSmooth := by
  intro g M τ hτ
  obtain ⟨c, hc0, hc⟩ := exists_mul_sq_sum_abs_le hτ.2
  have hN : (0 : ℝ) < 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) := by positivity
  have hsmall : ∀ t : SiegelIndex g → ℂ,
      t ∈ Metric.ball (0 : SiegelIndex g → ℂ) (c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1))) →
      4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) * ‖t‖ ≤ c := fun t ht => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hN] at ht
    linarith
  have hε : 0 < c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1)) := div_pos hc0 hN
  refine ⟨_, hε, fun t ht => siegel_siegelChart hτ.1 hc0 hc (hsmall t (mem_ball_zero_iff.2 ht)),
    fun f => ?_⟩
  set s := Metric.ball (0 : SiegelIndex g → ℂ) (c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1)))
    with hs
  have hr : 0 < Real.pi * c / 4 := by positivity
  have hderiv : ∀ (ch : Characteristic g M) n t,
      HasFDerivAt (fun t => cexp (thetaExponent M ch (siegelChart τ t) n))
        (cexp (thetaExponent M ch (siegelChart τ t) n) •
          chartDerivative (characteristicShift M ch.1 n))
        t := by
    intro ch n t
    simp only [thetaExponent_siegelChart]
    exact ((chartDerivative _).hasFDerivAt.const_add _).cexp
  have hnorm : ∀ (ch : Characteristic g M) n, ∀ t ∈ s,
      ‖cexp (thetaExponent M ch (siegelChart τ t) n)‖ ≤
        Real.exp (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) := by
    intro ch n t ht
    rw [norm_exp_thetaExponent, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (half_mul_sq_le_im_siegelChart hc (hsmall t ht) (characteristicShift M ch.1 n)) Real.pi_pos.le
    linarith
  have hsum : ∀ ch : Characteristic g M, Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) *
        (1 + ‖chartDerivative (characteristicShift M ch.1 n)‖) ^ (2 + 1) * ‖(1 : ℂ)‖ := by
    intro ch
    have hA0 : (0 : ℝ) ≤ (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi) := by positivity
    have hK : (0 : ℝ) ≤ (1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) ^ 3 *
        (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) := by positivity
    have hU : Summable fun n : Fin g → ℤ =>
        Real.exp (-(Real.pi * c / 4 * ∑ j, |characteristicShift M ch.1 n j|)) :=
      summable_exp_neg_mul_sum_abs hr _
    refine (hU.mul_left ((1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) ^ 3 *
      (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
        Real.exp (Real.pi * c / 4))).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hS : 0 ≤ ∑ j, |characteristicShift M ch.1 n j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hL := norm_chartDerivative_le (characteristicShift M ch.1 n)
    have hA : 1 + ‖chartDerivative (characteristicShift M ch.1 n)‖ ≤
        (1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) *
          (1 + (∑ j, |characteristicShift M ch.1 n j|) ^ 2) := by
      nlinarith [sq_nonneg (∑ j, |characteristicShift M ch.1 n j|)]
    have hP := one_add_pow_three_le hr (sq_nonneg (∑ j, |characteristicShift M ch.1 n j|))
    have hE := exp_neg_mul_sq_le hr.le (∑ j, |characteristicShift M ch.1 n j|)
    have hb : Real.exp (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) *
        Real.exp (Real.pi * c / 4 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2) =
        Real.exp (-(Real.pi * c / 4 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos := Real.exp_pos (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2))
    rw [norm_one, mul_one, show (2 : ℕ) + 1 = 3 from rfl]
    calc Real.exp (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) *
          (1 + ‖chartDerivative (characteristicShift M ch.1 n)‖) ^ 3
        ≤ Real.exp (-(Real.pi * c / 2 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) *
          ((1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4) *
              Real.exp (Real.pi * c / 4 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos.le
          refine (pow_le_pow_left₀ (by positivity) hA 3).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
            Real.exp (-(Real.pi * c / 4 * (∑ j, |characteristicShift M ch.1 n j|) ^ 2)) := by
          rw [← hb]
          ring
      _ ≤ (1 + (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi)) ^ 3 *
            (27 / (Real.pi * c / 4) ^ 3 * Real.exp (Real.pi * c / 4)) *
            (Real.exp (Real.pi * c / 4) *
              Real.exp (-(Real.pi * c / 4 * ∑ j, |characteristicShift M ch.1 n j|))) :=
          mul_le_mul_of_nonneg_left hE hK
      _ = _ := by ring
  have hC2 : ∀ ch : Characteristic g M,
      ContDiffOn ℂ 2 (fun t => thetaConstant M (siegelChart τ t) ch) s := by
    intro ch
    have h := contDiffOn_tsum_smul Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (hderiv ch) (hnorm ch) (fun n => (Real.exp_pos _).le) 2 (fun _ => (1 : ℂ)) (hsum ch)
    rw [Nat.cast_ofNat] at h
    refine h.congr fun t _ => ?_
    simp only [smul_eq_mul, mul_one]
    exact thetaConstant_eq_tsum M _ ch
  have hdiff : ∀ (ch : Characteristic g M), ∀ t ∈ s,
      DifferentiableAt ℂ (fun t => thetaConstant M (siegelChart τ t) ch) t := fun ch t ht =>
    ((hC2 ch).differentiableOn (by norm_num) t ht).differentiableAt
      (Metric.isOpen_ball.mem_nhds ht)
  have hD : ∀ (ch : Characteristic g M) (p : SiegelIndex g), ∀ t ∈ s,
      thetaConstantDeriv M (siegelChart τ t) ch p =
        fderiv ℂ (fun t => thetaConstant M (siegelChart τ t) ch) t (Pi.single p 1) /
          (2 * Real.pi * I) := by
    intro ch p t ht
    unfold thetaConstantDeriv
    congr 1
    have hγ : HasDerivAt (fun r : ℂ => t + r • (Pi.single p 1 : SiegelIndex g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
        (Pi.single p 1 : SiegelIndex g → ℂ)).const_add t
    have h := (hdiff ch t ht).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hγ (by simp)
    simp only [Function.comp_def, ← siegelChart_add_smul] at h
    exact h.deriv
  have hentry : ∀ (ch : Characteristic g M) (p : SiegelIndex g),
      ContDiffOn ℂ 1 (fun t => thetaConstantDeriv M (siegelChart τ t) ch p) s := by
    intro ch p
    have h := (((hC2 ch).fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).clm_apply
      (contDiffOn_const (c := (Pi.single p 1 : SiegelIndex g → ℂ)))).div_const
        (2 * (Real.pi : ℂ) * I)
    exact h.congr fun t ht => hD ch p t ht
  have hθ : ∀ ch : Characteristic g M,
      ContDiffOn ℂ 1 (fun t => thetaConstant M (siegelChart τ t) ch) s :=
    fun ch => (hC2 ch).of_le (by norm_num)
  unfold frameJacobian
  simp only [Matrix.det_apply, Units.smul_def]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ (contDiffOn_prod fun i _ => ?_)
  rcases i with _ | p
  · simpa using hθ (f (σ none))
  · simpa using hentry (f (σ (some p))) p

end AbcNumberFields.ThetaHeights
