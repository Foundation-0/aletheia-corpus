module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ThetaStatements

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.ArchSqNormAnalytic

open AbcNumberFields.ThetaHeights MeasureTheory MvPolynomial

variable {g M : ℕ}

section Analytic

section ThetaSeries

open Complex Matrix Real

private lemma summable_pi_prod_of_nonneg :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hrest := summable_pi_prod_of_nonneg g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hrest (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_exp_shifted_gaussian {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos hlam pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg hlam.le (sq_nonneg a)]

private lemma exists_pos_mul_sum_sq_le (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, hmin⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := hmin hxS
  have exists_pow_mul_mem₂ : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := exists_pow_mul_mem₂.symm

private def pairingForm (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma pairingForm_apply (u v : Fin g → ℂ) : pairingForm u v = u ⬝ᵥ v := by
  simp [pairingForm, dotProduct]

private lemma norm_pairingForm_le (u : Fin g → ℂ) : ‖pairingForm u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [pairingForm_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def thetaSeriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma re_exponent (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_thetaSeriesTerm_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (hRC : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaSeriesTerm τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [thetaSeriesTerm, Complex.norm_exp, re_exponent, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hterm : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right hRC (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]

private lemma hasFDerivAt_thetaSeriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (thetaSeriesTerm τ u b)
      (thetaSeriesTerm τ u b z • ((2 * π * I) • pairingForm fun j => (u j : ℂ))) z := by
  have he : thetaSeriesTerm τ u b = fun x => cexp ((π * I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ))) +
      ((2 * π * I) • pairingForm fun j => (u j : ℂ)) x) := by
    funext x
    simp only [thetaSeriesTerm, _root_.smul_apply, pairingForm_apply, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * I) • pairingForm fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma norm_deriv_thetaSeriesTerm_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaSeriesTerm τ u b z • ((2 * π * I) • pairingForm fun j => (u j : ℂ))‖ ≤
      2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
  have hT := norm_thetaSeriesTerm_le τ hq le_rfl u b z hz
  have hL : ‖pairingForm fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (norm_pairingForm_le _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖thetaSeriesTerm τ u b z‖ * (2 * π * ‖pairingForm fun j => (u j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * lam) * u j ^ 2 + 2 * π * R * |u j|)) *
          (2 * π * ∏ j, Real.exp |u j|) := by
        gcongr
    _ = 2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf

theorem differentiable_thetaFunction {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (c : Characteristic g M) :
    Differentiable ℂ fun z => thetaFunction M τ z c := by
  obtain ⟨lam, hlam, hq⟩ := exists_pos_mul_sum_sq_le _ hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun z => thetaFunction M τ z c) =
      fun z => ∑' n, thetaSeriesTerm τ (idx n) shift z := by
    funext z
    simp only [thetaFunction, thetaSeriesTerm, idx, shift]
    push_cast
    rfl
  rw [hθ]
  intro z₀
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  have hprod : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * lam) * idx n j ^ 2 + (2 * π * R + 1) * |idx n j|) :=
    summable_pi_prod_of_nonneg g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        (2 * π * R + 1) * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => summable_exp_shifted_gaussian (mul_pos pi_pos hlam) (by positivity) _
  have hball : ∀ x ∈ Metric.ball z₀ 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ R := by rw [hRdef]; linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have hf0 : Summable fun n => thetaSeriesTerm τ (idx n) shift z₀ := by
    have hC : 2 * π * R ≤ 2 * π * R + 1 := by linarith
    have hnorm : Summable fun n => ‖thetaSeriesTerm τ (idx n) shift z₀‖ :=
      hprod.of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => norm_thetaSeriesTerm_le τ hq hC (idx n) shift z₀ (hball z₀ hz₀)
    exact hnorm.of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected (hprod.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z₀ 1).isPreconnected
    (fun n x _ => hasFDerivAt_thetaSeriesTerm τ (idx n) shift x)
    (fun n x hx => norm_deriv_thetaSeriesTerm_le τ hq _ _ x (hball x hx)) hz₀ hf0
    hz₀).differentiableAt

end ThetaSeries

section NullZeroSet

open Filter Topology

private lemma cons_piFinSuccAbove_zero_eq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma differentiable_cons_right {n : ℕ} (t : ℂ) :
    Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simpa using differentiable_apply k

private lemma differentiable_cons_left {n : ℕ} (w : Fin n → ℂ) :
    Differentiable ℂ fun t : ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

private lemma volume_zeroSet_of_differentiable_one {h : ℂ → ℂ} (hh : Differentiable ℂ h) {x : ℂ}
    (hx : h x ≠ 0) : volume {t | h t = 0} = 0 := by
  have hcod : h ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hh.analyticAt z) hx
  have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ hcod
  rw [Measure.restrict_univ, mem_ae_iff] at hae
  have hset : (h ⁻¹' {0}ᶜ)ᶜ = {t | h t = 0} := by
    ext t
    simp
  rwa [hset] at hae

private lemma volume_zeroSet_of_differentiable (n : ℕ) : ∀ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f → ∀ a, f a ≠ 0 → volume {z | f z = 0} = 0 := by
  induction n with
  | zero =>
    intro f _ a ha
    have hempty : {z : Fin 0 → ℂ | f z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim z a]
    rw [hempty, measure_empty]
  | succ n ih =>
    intro f hf a ha
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with he_def
    have he : MeasurePreserving e volume
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    set S : Set (ℂ × (Fin n → ℂ)) := {p | f (Fin.cons p.1 p.2) = 0} with hS_def
    have hpre : {z : Fin (n + 1) → ℂ | f z = 0} = e ⁻¹' S := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e, cons_piFinSuccAbove_zero_eq]
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp
        (hpre ▸ (isClosed_eq hf.continuous continuous_const).measurableSet)
    rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hnull := ih (fun w => f (Fin.cons (a 0) w)) (hf.comp (differentiable_cons_right (a 0)))
      (Fin.tail a) (by simpa only [Fin.cons_self_tail] using ha)
    have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), f (Fin.cons (a 0) s) ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hnull
    filter_upwards [hae] with s hs
    exact volume_zeroSet_of_differentiable_one (hf.comp (differentiable_cons_left s)) hs

end NullZeroSet

theorem ae_ne_zero_of_differentiable {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h : ∃ z, f z ≠ 0) : ∀ᵐ z, f z ≠ 0 := by
  obtain ⟨a, ha⟩ := h
  rw [ae_iff]
  simpa only [ne_eq, not_not] using volume_zeroSet_of_differentiable g f hf a ha

open Matrix in
private theorem mulVec_ofReal_eq (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g → ℝ) (j : Fin g) :
    (τ *ᵥ fun k => (q k : ℂ)) j =
      ((τ.map Complex.re *ᵥ q) j : ℂ) + ((τ.map Complex.im *ᵥ q) j : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

open Matrix in
private theorem mem_periodDomain_iff {τ : Matrix (Fin g) (Fin g) ℂ}
    (hB : IsUnit (τ.map Complex.im).det) (r : ℝ) (z : Fin g → ℂ) :
    z ∈ periodDomain τ r ↔
      (∀ j, ((τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im) j ∈ Set.Ico 0 r) ∧
      ∀ j, ((fun k => (z k).re) - τ.map Complex.re *ᵥ
        ((τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im)) j ∈ Set.Ico 0 r := by
  constructor
  · rintro ⟨p, q, hpq, rfl⟩
    have hre : (fun k => (((fun j => (p j : ℂ)) + τ *ᵥ fun j => (q j : ℂ)) k).re) =
        p + τ.map Complex.re *ᵥ q := by
      funext k
      simp [mulVec_ofReal_eq]
    have him : (fun k => (((fun j => (p j : ℂ)) + τ *ᵥ fun j => (q j : ℂ)) k).im) =
        τ.map Complex.im *ᵥ q := by
      funext k
      simp [mulVec_ofReal_eq]
    have hq : (τ.map Complex.im)⁻¹ *ᵥ (τ.map Complex.im *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
    rw [hre, him, hq]
    exact ⟨fun j => (hpq j).2, fun j => by simpa using (hpq j).1⟩
  · rintro ⟨hq, hp⟩
    refine ⟨_, _, fun j => ⟨hp j, hq j⟩, ?_⟩
    funext k
    apply Complex.ext
    · simp [mulVec_ofReal_eq]
    · simp [mulVec_ofReal_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB]

open Matrix in
theorem measurableSet_periodDomain {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (r : ℝ) : MeasurableSet (periodDomain τ r) := by
  have hB : IsUnit (τ.map Complex.im).det := hτ.2.det_pos.ne'.isUnit
  have him : Continuous fun z : Fin g → ℂ => (τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im :=
    continuous_const.matrix_mulVec
      (continuous_pi fun k => Complex.continuous_im.comp (continuous_apply k))
  have hre : Continuous fun z : Fin g → ℂ => (fun k => (z k).re) - τ.map Complex.re *ᵥ
      ((τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im) :=
    (continuous_pi fun k => Complex.continuous_re.comp (continuous_apply k)).sub
      (continuous_const.matrix_mulVec him)
  have hD : periodDomain τ r =
      (fun z : Fin g → ℂ => (τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im) ⁻¹'
          Set.pi Set.univ (fun _ => Set.Ico 0 r) ∩
        (fun z : Fin g → ℂ => (fun k => (z k).re) - τ.map Complex.re *ᵥ
          ((τ.map Complex.im)⁻¹ *ᵥ fun k => (z k).im)) ⁻¹'
          Set.pi Set.univ (fun _ => Set.Ico 0 r) := by
    ext z
    rw [mem_periodDomain_iff hB]
    simp
  rw [hD]
  exact ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage him.measurable).inter
    ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage hre.measurable)

open Matrix in
theorem volume_periodDomain_one {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    volume (periodDomain τ 1) = ENNReal.ofReal (τ.map Complex.im).det := by
  set A := τ.map Complex.re
  set B := τ.map Complex.im
  have hpos : 0 < B.det := hτ.2.det_pos
  have hB : IsUnit B.det := hpos.ne'.isUnit
  let Φ : (Fin g → ℂ) → (Fin g → ℝ) × (Fin g → ℝ) := fun z => (fun k => (z k).re, fun k => (z k).im)
  have hΦ : MeasurePreserving Φ :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin g)).comp
      (volume_preserving_pi fun _ : Fin g => Complex.volume_preserving_equiv_real_prod)
  let S : Set ((Fin g → ℝ) × (Fin g → ℝ)) := {u | (∀ j, (B⁻¹ *ᵥ u.2) j ∈ Set.Ico 0 1) ∧
    ∀ j, (u.1 - A *ᵥ (B⁻¹ *ᵥ u.2)) j ∈ Set.Ico 0 1}
  have hD : periodDomain τ 1 = Φ ⁻¹' S := Set.ext (mem_periodDomain_iff hB 1)
  have h2 : Continuous fun u : (Fin g → ℝ) × (Fin g → ℝ) => B⁻¹ *ᵥ u.2 :=
    continuous_const.matrix_mulVec continuous_snd
  have h1 : Continuous fun u : (Fin g → ℝ) × (Fin g → ℝ) => u.1 - A *ᵥ (B⁻¹ *ᵥ u.2) :=
    continuous_fst.sub (continuous_const.matrix_mulVec h2)
  have hS : MeasurableSet S := by
    have : S = (fun u : (Fin g → ℝ) × (Fin g → ℝ) => B⁻¹ *ᵥ u.2) ⁻¹'
          Set.pi Set.univ (fun _ => Set.Ico 0 1) ∩
        (fun u : (Fin g → ℝ) × (Fin g → ℝ) => u.1 - A *ᵥ (B⁻¹ *ᵥ u.2)) ⁻¹'
          Set.pi Set.univ (fun _ => Set.Ico 0 1) := by
      ext u
      simp [S]
    rw [this]
    exact ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage h2.measurable).inter
      ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage h1.measurable)
  have hcube : volume (Set.pi Set.univ fun _ : Fin g => Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_pi_Ico]
    simp
  have slice : ∀ y : Fin g → ℝ, volume ((fun x => (x, y)) ⁻¹' S) =
      Set.indicator ((Matrix.toLin' B⁻¹) ⁻¹' Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1) 1 y := by
    intro y
    by_cases hy : ∀ j, (B⁻¹ *ᵥ y) j ∈ Set.Ico 0 1
    · have hs : (fun x => (x, y)) ⁻¹' S =
          (fun x => x + -(A *ᵥ (B⁻¹ *ᵥ y))) ⁻¹' Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1 := by
        ext x
        simp [S, sub_eq_add_neg]
        exact fun _ j => hy j
      rw [hs, measure_preimage_add_right, hcube, Set.indicator_of_mem (by simpa using hy)]
      rfl
    · have hs : (fun x => (x, y)) ⁻¹' S = ∅ := by
        ext x
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hy h.1
      rw [hs, measure_empty, Set.indicator_of_notMem (by simpa using hy)]
  rw [hD, hΦ.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hS]
  simp_rw [slice]
  have hdet : LinearMap.det (Matrix.toLin' B⁻¹) = (B.det)⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [lintegral_indicator_one ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (Matrix.toLin' B⁻¹).continuous_of_finiteDimensional.measurable),
    MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdet]; exact inv_ne_zero hpos.ne'),
    hcube, hdet, inv_inv, abs_of_pos hpos, mul_one]

theorem det_restrictScalars_eq_normSq (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) :
    (D.restrictScalars ℝ).det =
      Complex.normSq (Matrix.of fun j k : Fin g => D (Pi.single k 1) j).det := by
  have h1 : (D.restrictScalars ℝ).det =
      LinearMap.det ((D : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)).restrictScalars ℝ) := rfl
  rw [h1, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, ← LinearMap.det_toMatrix']
  congr 2

private theorem tsum_lintegral_le_lintegral_tsum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (G : ℕ → α → ENNReal) :
    ∑' n, ∫⁻ x, G n x ∂μ ≤ ∫⁻ x, ∑' n, G n x ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  calc ∑ n ∈ S, ∫⁻ x, G n x ∂μ ≤ ∫⁻ x, ∑ n ∈ S, G n x ∂μ := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          refine (add_le_add le_rfl ih).trans ((le_lintegral_add _ _).trans (le_of_eq ?_))
          congr 1
          funext x
          rw [Finset.sum_insert ha]
    _ ≤ ∫⁻ x, ∑' n, G n x ∂μ := lintegral_mono fun x => ENNReal.sum_le_tsum S

theorem lintegral_abs_det_le_lintegral_tsum_fiber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hdet : ∀ x ∈ s, (f' x).det ≠ 0) (h : E → ENNReal) :
    ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ ≤
      ∫⁻ y, ∑' x : {x // x ∈ s ∧ f x = y}, h x ∂μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨t, A, htd, htm, hst, hA, hAf⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf'
      (fun B => (‖B.inverse‖₊ + 1)⁻¹) (fun B => inv_ne_zero (by positivity))
  let P : ℕ → Set E := fun n => s ∩ t n
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hs.inter (htm n)
  have hPd : Pairwise fun m n => Disjoint (P m) (P n) := fun m n hmn =>
    (htd hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hPu : (⋃ n, P n) = s := by
    ext x
    simp only [P, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨n, hx, _⟩ => hx, fun hx => (Set.mem_iUnion.1 (hst hx)).imp fun n hn => ⟨hx, hn⟩⟩
  have hinj : ∀ n, Set.InjOn f (P n) := by
    intro n
    obtain ⟨y, hy, hAy⟩ := hAf hne n
    have hdy : LinearMap.det ((A n : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
      rw [hAy]
      exact hdet y hy
    let e : E ≃L[ℝ] E := (LinearMap.equivOfDetNeZero _ hdy).toContinuousLinearEquiv
    have he : (e : E →L[ℝ] E) = A n := by
      ext x
      rfl
    have happ := hA n
    rw [← he, ContinuousLinearMap.inverse_equiv] at happ
    refine happ.injOn ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      have hpos : 0 < ‖(e.symm : E →L[ℝ] E)‖₊ := by
        rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
        intro h0
        obtain ⟨x, hx⟩ := exists_ne (0 : E)
        apply hx
        have := congrArg (fun B : E →L[ℝ] E => B (e x)) h0
        simpa using this
      exact (inv_lt_inv₀ (by positivity) hpos).2 (lt_add_one _)
  have exists_opens_agree_mem : ∀ n, ∫⁻ x in P n, ENNReal.ofReal |(f' x).det| * h x ∂μ =
      ∫⁻ y, (f '' P n).indicator (fun y => h (Function.invFunOn f (P n) y)) y ∂μ := by
    intro n
    have hfn : ∀ x ∈ P n, HasFDerivWithinAt f (f' x) (P n) x :=
      fun x hx => (hf' x hx.1).mono Set.inter_subset_left
    rw [lintegral_indicator (measurable_image_of_fderivWithin (hPm n) hfn (hinj n)),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hPm n) hfn (hinj n)]
    refine setLIntegral_congr_fun (hPm n) fun x hx => ?_
    simp only [(hinj n).leftInvOn_invFunOn hx]
  have key : ∀ y, ∑' n, (f '' P n).indicator (fun y => h (Function.invFunOn f (P n) y)) y ≤
      ∑' x : {x // x ∈ s ∧ f x = y}, h x := by
    intro y
    let N : Set ℕ := {n | y ∈ f '' P n}
    have hmem : ∀ n ∈ N,
        Function.invFunOn f (P n) y ∈ P n ∧ f (Function.invFunOn f (P n) y) = y :=
      fun n hn => Function.invFunOn_pos (by obtain ⟨x, hx, hxy⟩ := hn; exact ⟨x, hx, hxy⟩)
    let φ : N → {x // x ∈ s ∧ f x = y} := fun n =>
      ⟨Function.invFunOn f (P n) y, (hmem n n.2).1.1, (hmem n n.2).2⟩
    have hφ : Function.Injective φ := by
      intro a b hab
      by_contra hab'
      have h1 := (hmem a a.2).1
      have h2 := (hmem b b.2).1
      have heq : Function.invFunOn f (P a) y = Function.invFunOn f (P b) y :=
        congrArg Subtype.val hab
      rw [heq] at h1
      exact Set.disjoint_left.1 (hPd fun hc => hab' (Subtype.ext hc)) h1 h2
    calc ∑' n, (f '' P n).indicator (fun y => h (Function.invFunOn f (P n) y)) y
        = ∑' n : N, h (Function.invFunOn f (P n) y) := by
          rw [tsum_subtype N (fun n => h (Function.invFunOn f (P n) y))]
          congr 1
      _ = ∑' n : N, h (φ n) := rfl
      _ ≤ ∑' x : {x // x ∈ s ∧ f x = y}, h x :=
          ENNReal.tsum_comp_le_tsum_of_injective hφ fun x => h x
  calc ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ
      = ∑' n, ∫⁻ x in P n, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
        conv_lhs => rw [← hPu]
        exact lintegral_iUnion hPm hPd _
    _ = ∑' n, ∫⁻ y, (f '' P n).indicator (fun y => h (Function.invFunOn f (P n) y)) y ∂μ := by
        congr 1
        funext n
        exact exists_opens_agree_mem n
    _ ≤ ∫⁻ y, ∑' n, (f '' P n).indicator (fun y => h (Function.invFunOn f (P n) y)) y ∂μ :=
        tsum_lintegral_le_lintegral_tsum μ _
    _ ≤ ∫⁻ y, ∑' x : {x // x ∈ s ∧ f x = y}, h x ∂μ := lintegral_mono key

end Analytic

end AbcNumberFields.ThetaHeights.ArchSqNormAnalytic
