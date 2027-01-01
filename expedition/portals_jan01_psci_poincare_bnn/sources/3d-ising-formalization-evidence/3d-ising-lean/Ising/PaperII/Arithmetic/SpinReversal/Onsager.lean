import Ising.PaperII.Arithmetic.SpinReversal.Reduce

set_option autoImplicit false

/-!
# Paper II, stage P2N: comparison with Onsager's zero-field free energy

Source: Appendix G of the paper, subsection "Comparison with Onsager's zero-field free energy",
l.283-337 (`appendices/G-dimensional-reduction.tex`).

Onsager's formula for the square lattice is cited by the paper. It is the proposition
`p2N_OnsagerAt K₁ K₂` (`p2N_OnsagerFormula` for all couplings), and in this file it is an explicit
hypothesis wherever it is used. The stage P2U proves it (`p2U_onsager`); the same statements without
the hypothesis are `p2U_onsager_comparison` and `p2U_boxed_identity`.

* Without Onsager's formula: the zero-field series of the square lattice
  (`p2N_zero_field_series`, first equality of G.37), the identities between the two
  normalizations (`p2N_cosh_sinh`, `p2N_A_eq`, `p2N_integral_split`, G.38), the minimum of `A`
  (`p2N_A_min`, G.41), its zeros and the critical curve (`p2N_A_zero`, `p2N_critical_curve`, G.42),
  the expansion at criticality and the integrability of `log A` (`p2N_A_expansion`,
  `p2N_log_A_integrable`, G.43).
* Conditional on Onsager's formula: both equalities of G.37 (`p2N_onsager_comparison`) and the boxed
  identity (`p2N_boxed_identity`, G.39). `p2N_boxed_iff` shows that at each pair of couplings the
  boxed identity is equivalent to Onsager's formula.
-/

open MeasureTheory Filter Topology Asymptotics

namespace Ising3D

/-! ### The series side (first equality of G.37) -/

/-- The value of `C_n^{(3)}` at `(y_1, y_2, 1)` is that of `C_n^{(2)}` at `(y_1, y_2)`. -/
theorem p2N_ev_three {A : Type*} [CommRing A] (y₁ y₂ : A) (n : ℕ) :
    p2N_ev ![y₁, y₂, 1] (p2N_C 3 n) = p2N_ev ![y₁, y₂] (p2N_C 2 n) := by
  rw [← p2N_snoc_two, p2N_ev_snoc]

/-- The couplings `(K_1, K_2)` give `(e^{-4K_1}, e^{-4K_2})`. -/
theorem p2N_y_two (K₁ K₂ : ℝ) :
    p2N_y ![K₁, K₂] = ![Real.exp (-4 * K₁), Real.exp (-4 * K₂)] := by
  funext i
  fin_cases i <;> rfl

/-- (Appendix G l.288-293), first equality, not using Onsager's formula: for `K_1, K_2 ≥ 0`,
`ψ_{2D}(K_1, K_2, 0) = log 2 + K_1 + K_2 - Σ_{n ≥ 1} C_n^{(3)}(y_1, y_2, 1)/(n 4^n)`, "the series
for decoupled layers", absolutely convergent; the same number is `ψ_{3D}(K_1, K_2, 0, 0)`. -/
theorem p2N_zero_field_series (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    (Summable fun n : ℕ ↦
      |p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) / (n * 4 ^ n)|) ∧
    p2N_psi ![K₁, K₂] 0 = Real.log 2 + K₁ + K₂ -
      ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) / (n * 4 ^ n) ∧
    pressure ![K₁, K₂, 0] 0 = p2N_psi ![K₁, K₂] 0 := by
  have hK : ∀ i, 0 ≤ ![K₁, K₂] i := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  obtain ⟨h1, h2, -⟩ := p2N_directional_pressure ![K₁, K₂] hK 0
  have hη : p2N_eta 0 = 1 / 4 := by rw [p2N_eta, Real.cosh_zero]; norm_num
  have ht : ∀ n : ℕ, p2N_ev (p2N_y ![K₁, K₂]) (p2N_C 2 n) / n * p2N_eta 0 ^ n =
      p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) / (n * 4 ^ n) := by
    intro n
    rw [p2N_ev_three, p2N_y_two, hη, one_div, inv_pow, ← div_eq_mul_inv, div_div]
  have hs : -(1 / 4) * Real.log (∏ i, p2N_y ![K₁, K₂] i) = K₁ + K₂ := by
    rw [(p2N_log_terms ![K₁, K₂] 0).1, Fin.sum_univ_two]
    rfl
  simp only [ht] at h1 h2
  refine ⟨h1, ?_, (p2N_pressure_three K₁ K₂ 0 0 h₁ h₂ le_rfl).1⟩
  rw [h2, Real.cosh_zero, mul_one]
  linarith

/-! ### The two normalizations (G.38) -/

/-- (Appendix G l.297-300) `c = cosh 2K = (1 + y)/(2√y)` and `s = sinh 2K = (1 - y)/(2√y)` for
`y = e^{-4K}`. -/
theorem p2N_cosh_sinh (K : ℝ) :
    Real.cosh (2 * K) = (1 + Real.exp (-4 * K)) / (2 * Real.sqrt (Real.exp (-4 * K))) ∧
      Real.sinh (2 * K) = (1 - Real.exp (-4 * K)) / (2 * Real.sqrt (Real.exp (-4 * K))) := by
  have h1 : Real.exp (-4 * K) = Real.exp (-(2 * K)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.sqrt (Real.exp (-4 * K)) = Real.exp (-(2 * K)) := by
    rw [h1, Real.sqrt_sq (Real.exp_pos _).le]
  have h3 : Real.exp (2 * K) * Real.exp (-(2 * K)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-(2 * K))
  rw [h2, h1, Real.cosh_eq, Real.sinh_eq]
  constructor
  · field_simp
    linear_combination h3
  · field_simp
    linear_combination h3

/-- (Appendix G l.301-307) `A = P_2/(4 √(y_1 y_2))`. -/
theorem p2N_A_eq (K₁ K₂ θ₁ θ₂ : ℝ) :
    p2N_A K₁ K₂ θ₁ θ₂ = p2N_P2 (Real.exp (-4 * K₁)) (Real.exp (-4 * K₂)) θ₁ θ₂ /
      (4 * Real.sqrt (Real.exp (-4 * K₁) * Real.exp (-4 * K₂))) := by
  have hy1 := Real.exp_pos (-4 * K₁)
  have hy2 := Real.exp_pos (-4 * K₂)
  have hs1 := Real.sqrt_pos.2 hy1
  have hs2 := Real.sqrt_pos.2 hy2
  rw [p2N_A, p2N_P2, (p2N_cosh_sinh K₁).1, (p2N_cosh_sinh K₁).2, (p2N_cosh_sinh K₂).1,
    (p2N_cosh_sinh K₂).2, Real.sqrt_mul hy1.le]
  field_simp
  ring

/-- `A ≥ δ ≥ 0`, and `A ≥ s_1 (1 - cos θ_1)` for `K_1, K_2 ≥ 0`. -/
theorem p2N_A_lower (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (θ₁ θ₂ : ℝ) :
    Real.sinh (2 * K₁) * (1 - Real.cos θ₁) ≤ p2N_A K₁ K₂ θ₁ θ₂ ∧
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) - Real.sinh (2 * K₂) ≤
        p2N_A K₁ K₂ θ₁ θ₂ ∧ 0 ≤ p2N_A K₁ K₂ θ₁ θ₂ := by
  have hs1 : 0 ≤ Real.sinh (2 * K₁) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs2 : 0 ≤ Real.sinh (2 * K₂) := Real.sinh_nonneg_iff.2 (by linarith)
  have hc1 := Real.cosh_pos (2 * K₁)
  have hc2 := Real.cosh_pos (2 * K₂)
  have e1 := Real.cosh_sq (2 * K₁)
  have e2 := Real.cosh_sq (2 * K₂)
  have hδ : Real.sinh (2 * K₁) + Real.sinh (2 * K₂) ≤
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (1 - Real.sinh (2 * K₁) * Real.sinh (2 * K₂))]
  have h1 := mul_nonneg hs1 (sub_nonneg.2 (Real.cos_le_one θ₁))
  have h2 := mul_nonneg hs2 (sub_nonneg.2 (Real.cos_le_one θ₂))
  rw [p2N_A]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `A` is bounded: `A ≤ M` with `M = c_1 c_2 + s_1 + s_2 ≥ 1`. -/
theorem p2N_A_upper (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (θ₁ θ₂ : ℝ) :
    p2N_A K₁ K₂ θ₁ θ₂ ≤
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) + Real.sinh (2 * K₁) + Real.sinh (2 * K₂) := by
  have hs1 : 0 ≤ Real.sinh (2 * K₁) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs2 : 0 ≤ Real.sinh (2 * K₂) := Real.sinh_nonneg_iff.2 (by linarith)
  have h1 := mul_nonneg hs1 (by linarith [Real.neg_one_le_cos θ₁] : 0 ≤ 1 + Real.cos θ₁)
  have h2 := mul_nonneg hs2 (by linarith [Real.neg_one_le_cos θ₂] : 0 ≤ 1 + Real.cos θ₂)
  rw [p2N_A]
  linarith

/-- `sin(θ/2) ≠ 0` for almost every `θ`. -/
theorem p2N_sin_half_ae : ∀ᵐ x : ℝ, Real.sin (1 / 2 * x) ≠ 0 := by
  have h : Set.Countable {x : ℝ | Real.sin (1 / 2 * x) = 0} := by
    refine (Set.countable_range fun n : ℤ ↦ 2 * ((n : ℝ) * Real.pi)).mono ?_
    intro x hx
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hx
    exact ⟨n, by change 2 * ((n : ℝ) * Real.pi) = x; rw [hn]; ring⟩
  exact (h.ae_notMem volume).mono fun x hx h1 ↦ hx h1

/-- `1 - cos θ = 2 sin²(θ/2)`. -/
theorem p2N_one_sub_cos (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (1 / 2 * x) ^ 2 := by
  have h := Real.cos_two_mul (1 / 2 * x)
  rw [show 2 * (1 / 2 * x) = x by ring] at h
  have h2 := Real.sin_sq_add_cos_sq (1 / 2 * x)
  linarith

/-- For `K_1 > 0`, `A > 0` unless `θ_1 = 0` modulo `2π`; for `K_1 = 0`, `A ≥ e^{-2K_2} > 0`. Hence
`A > 0` almost everywhere. -/
theorem p2N_A_pos_ae (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∀ᵐ θ : ℝ × ℝ, 0 < p2N_A K₁ K₂ θ.1 θ.2 := by
  rcases h₁.eq_or_lt with h0 | h0
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    refine lt_of_lt_of_le ?_ (p2N_A_lower K₁ K₂ h₁ h₂ θ.1 θ.2).2.1
    rw [← h0, mul_zero, Real.cosh_zero, Real.sinh_zero, one_mul, sub_zero, Real.cosh_sub_sinh]
    exact Real.exp_pos _
  · have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae p2N_sin_half_ae
    refine h.mono fun θ hθ ↦ ?_
    refine lt_of_lt_of_le ?_ (p2N_A_lower K₁ K₂ h₁ h₂ θ.1 θ.2).1
    rw [p2N_one_sub_cos]
    have : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.2 (by linarith)
    positivity

/-- `A` is continuous. -/
theorem p2N_A_continuous (K₁ K₂ : ℝ) : Continuous fun θ : ℝ × ℝ ↦ p2N_A K₁ K₂ θ.1 θ.2 := by
  unfold p2N_A
  fun_prop

/-- `log |sin(θ/2)|` is integrable on bounded intervals. -/
theorem p2N_log_sin_half (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.log (Real.sin (1 / 2 * x))) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have h := (intervalIntegrable_log_sin (a := 1 / 2 * a) (b := 1 / 2 * b)).comp_mul_left
      (c := 1 / 2)
    rw [mul_div_cancel_left₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
    exact h
  · rw [Set.Icc_eq_empty (not_le.2 hab)]
    exact integrableOn_empty

/-- **`log A` is integrable on every bounded rectangle**, for all `K_1, K_2 ≥ 0`: for `K_1 > 0` it
is bounded by a constant plus `2 |log |sin(θ_1/2)||`, since `A ≥ s_1 (1 - cos θ_1)`. -/
theorem p2N_log_A_integrableOn (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (a b a' b' : ℝ) :
    IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2))
      (Set.Icc a b ×ˢ Set.Icc a' b') := by
  set M : ℝ := Real.cosh (2 * K₁) * Real.cosh (2 * K₂) + Real.sinh (2 * K₁) +
    Real.sinh (2 * K₂) with hM
  have hmeas : AEStronglyMeasurable (fun θ : ℝ × ℝ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a' b')) :=
    (Real.measurable_log.comp (p2N_A_continuous K₁ K₂).measurable).aestronglyMeasurable
  have hup : ∀ θ : ℝ × ℝ, 0 < p2N_A K₁ K₂ θ.1 θ.2 →
      Real.log (p2N_A K₁ K₂ θ.1 θ.2) ≤ |Real.log M| := fun θ hθ ↦
    (Real.log_le_log hθ (p2N_A_upper K₁ K₂ h₁ h₂ θ.1 θ.2)).trans (le_abs_self _)
  rcases h₁.eq_or_lt with h0 | h0
  · have hfin : volume (Set.Icc a b ×ˢ Set.Icc a' b' : Set (ℝ × ℝ)) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ |Real.log M| + 2 * K₂)
        (Set.Icc a b ×ˢ Set.Icc a' b') := integrableOn_const hfin.ne
    refine Integrable.mono' hconst hmeas (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hlow : Real.exp (-(2 * K₂)) ≤ p2N_A K₁ K₂ θ.1 θ.2 := by
      refine le_trans (le_of_eq ?_) (p2N_A_lower K₁ K₂ h₁ h₂ θ.1 θ.2).2.1
      rw [← h0, mul_zero, Real.cosh_zero, Real.sinh_zero, one_mul, sub_zero, Real.cosh_sub_sinh]
    have hpos := (Real.exp_pos _).trans_le hlow
    have h3 := Real.log_le_log (Real.exp_pos _) hlow
    rw [Real.log_exp] at h3
    have h4 := hup θ hpos
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg (Real.log M)]
  · have hs1 : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.2 (by linarith)
    have hdom : IntegrableOn (fun θ : ℝ × ℝ ↦ (|Real.log M| + |Real.log (2 * Real.sinh (2 * K₁))|) +
        2 * |Real.log (Real.sin (1 / 2 * θ.1))|) (Set.Icc a b ×ˢ Set.Icc a' b') := by
      have h1 : IntegrableOn (fun x : ℝ ↦ (|Real.log M| + |Real.log (2 * Real.sinh (2 * K₁))|) +
          2 * |Real.log (Real.sin (1 / 2 * x))|) (Set.Icc a b) :=
        (integrableOn_const measure_Icc_lt_top.ne).add ((p2N_log_sin_half a b).abs.const_mul 2)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Integrable.comp_fst h1 _
    refine Integrable.mono' hdom hmeas ?_
    have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae p2N_sin_half_ae
    refine (ae_restrict_of_ae h).mono fun θ hθ ↦ ?_
    have hlow := (p2N_A_lower K₁ K₂ h₁ h₂ θ.1 θ.2).1
    rw [p2N_one_sub_cos] at hlow
    have hp : 0 < Real.sinh (2 * K₁) * (2 * Real.sin (1 / 2 * θ.1) ^ 2) := by positivity
    have h3 := Real.log_le_log hp hlow
    have h5 : Real.log (Real.sinh (2 * K₁) * (2 * Real.sin (1 / 2 * θ.1) ^ 2)) =
        Real.log (2 * Real.sinh (2 * K₁)) + 2 * Real.log (Real.sin (1 / 2 * θ.1)) := by
      rw [show Real.sinh (2 * K₁) * (2 * Real.sin (1 / 2 * θ.1) ^ 2) =
        (2 * Real.sinh (2 * K₁)) * Real.sin (1 / 2 * θ.1) ^ 2 by ring,
        Real.log_mul (by positivity) (pow_ne_zero 2 hθ), Real.log_pow]
      push_cast
      rfl
    rw [h5] at h3
    have h4 := hup θ (hp.trans_le hlow)
    have h6 := neg_abs_le (Real.log (2 * Real.sinh (2 * K₁)))
    have h7 := neg_abs_le (Real.log (Real.sin (1 / 2 * θ.1)))
    have h8 := abs_nonneg (Real.log (2 * Real.sinh (2 * K₁)))
    have h9 := abs_nonneg (Real.log (Real.sin (1 / 2 * θ.1)))
    have h10 := abs_nonneg (Real.log M)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- An iterated integral over `[0, 2π]²` as an integral over the square, the inner variable being
the first one. -/
theorem p2N_iterated (f : ℝ × ℝ → ℝ)
    (hf : IntegrableOn f (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi))) :
    ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), f (θ₁, θ₂) =
      ∫ θ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi), f θ := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hf' : IntegrableOn f (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) :=
    hf.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hpi]
  simp only [intervalIntegral.integral_of_le hpi]
  rw [Measure.volume_eq_prod] at hf' ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hf'
  rw [← Measure.prod_restrict]
  exact (integral_prod_symm f hf').symm

/-- (Appendix G l.308-310) "In the angular integral the constant `-½ log(y_1 y_2)` contributes
`-¼ log(y_1 y_2) = K_1 + K_2`": `(1/8π²) ∬ log A = K_1 + K_2 + (1/8π²) ∬ log(P_2/4)` for
`K_1, K_2 ≥ 0`, the critical couplings included. -/
theorem p2N_integral_split (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    -(1 / 4) * Real.log (Real.exp (-4 * K₁) * Real.exp (-4 * K₂)) = K₁ + K₂ ∧
    1 / (8 * Real.pi ^ 2) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.log (p2N_A K₁ K₂ θ₁ θ₂) =
      K₁ + K₂ + 1 / (8 * Real.pi ^ 2) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.log (p2N_P2 (Real.exp (-4 * K₁)) (Real.exp (-4 * K₂)) θ₁ θ₂ / 4) := by
  set y₁ := Real.exp (-4 * K₁) with hy1
  set y₂ := Real.exp (-4 * K₂) with hy2
  have hy1p : 0 < y₁ := Real.exp_pos _
  have hy2p : 0 < y₂ := Real.exp_pos _
  have hlog : Real.log (y₁ * y₂) = -4 * (K₁ + K₂) := by
    rw [Real.log_mul hy1p.ne' hy2p.ne', hy1, hy2, Real.log_exp, Real.log_exp]
    ring
  refine ⟨by rw [hlog]; ring, ?_⟩
  have hF := p2N_log_A_integrableOn K₁ K₂ h₁ h₂ 0 (2 * Real.pi) 0 (2 * Real.pi)
  -- `log A = log(P_2/4) + 2 (K_1 + K_2)` almost everywhere
  have hae : ∀ᵐ θ : ℝ × ℝ, Real.log (p2N_P2 y₁ y₂ θ.1 θ.2 / 4) =
      Real.log (p2N_A K₁ K₂ θ.1 θ.2) - 2 * (K₁ + K₂) := by
    refine (p2N_A_pos_ae K₁ K₂ h₁ h₂).mono fun θ hθ ↦ ?_
    have hs : 0 < Real.sqrt (y₁ * y₂) := Real.sqrt_pos.2 (mul_pos hy1p hy2p)
    have h1 : p2N_P2 y₁ y₂ θ.1 θ.2 / 4 = p2N_A K₁ K₂ θ.1 θ.2 * Real.sqrt (y₁ * y₂) := by
      rw [p2N_A_eq, ← hy1, ← hy2]
      field_simp
    rw [h1, Real.log_mul hθ.ne' hs.ne', Real.log_sqrt (mul_pos hy1p hy2p).le, hlog]
    ring
  have hfin : volume (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) : Set (ℝ × ℝ)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hG : IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log (p2N_P2 y₁ y₂ θ.1 θ.2 / 4))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    refine (hF.sub (integrableOn_const (C := 2 * (K₁ + K₂)) hfin.ne)).congr ?_
    exact (ae_restrict_of_ae hae).mono fun θ hθ ↦ hθ.symm
  have hF' := hF.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hfin' : volume (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ)) < ⊤ :=
    (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).trans_lt hfin
  have e1 := p2N_iterated (fun θ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2)) hF
  have e2 := p2N_iterated (fun θ ↦ Real.log (p2N_P2 y₁ y₂ θ.1 θ.2 / 4)) hG
  dsimp only at e1 e2
  have hvol : (volume : Measure (ℝ × ℝ)).real
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) = (2 * Real.pi) ^ 2 := by
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi, sq]
  have e3 : ∫ θ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
      Real.log (p2N_P2 y₁ y₂ θ.1 θ.2 / 4) =
      (∫ θ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
        Real.log (p2N_A K₁ K₂ θ.1 θ.2)) - (2 * Real.pi) ^ 2 * (2 * (K₁ + K₂)) := by
    rw [integral_congr_ae (ae_restrict_of_ae hae), integral_sub hF'
      (integrableOn_const hfin'.ne), setIntegral_const, hvol, smul_eq_mul]
  rw [e1, e2, e3]
  have hpi := Real.pi_pos
  field_simp
  ring

/-! ### Statements conditional on Onsager's formula (G.37, G.39) -/

/-- **The boxed identity is equivalent to Onsager's formula** (Appendix G l.308-316): at couplings
`K_1, K_2 ≥ 0`, Onsager's formula holds if and only if
`Σ_{n ≥ 1} C_n^{(3)}(y_1, y_2, 1)/(n 4^n) = -(1/8π²) ∬ log(P_2/4) dθ_1 dθ_2`. This equivalence does
not use Onsager's formula. -/
theorem p2N_boxed_iff (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    p2N_OnsagerAt K₁ K₂ ↔
      ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) / (n * 4 ^ n) =
        -(1 / (8 * Real.pi ^ 2)) *
          ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Real.log (p2N_P2 (Real.exp (-4 * K₁)) (Real.exp (-4 * K₂)) θ₁ θ₂ / 4) := by
  obtain ⟨-, h1, -⟩ := p2N_zero_field_series K₁ K₂ h₁ h₂
  have h2 := (p2N_integral_split K₁ K₂ h₁ h₂).2
  rw [p2N_OnsagerAt, h1, h2]
  constructor <;> intro h <;> linarith

/-- (Appendix G l.288-296), **conditional on Onsager's formula** (hypothesis `hO`, the theorem cited
by the paper): "the series for decoupled layers and Onsager's solution give the same pressure",
`ψ_{2D}(K_1, K_2, 0) = log 2 + K_1 + K_2 - Σ C_n^{(3)}(y_1, y_2, 1)/(n 4^n)
= log 2 + (1/8π²) ∬ log A dθ_1 dθ_2`. -/
theorem p2N_onsager_comparison (hO : p2N_OnsagerFormula) (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁)
    (h₂ : 0 ≤ K₂) :
    p2N_psi ![K₁, K₂] 0 = Real.log 2 + K₁ + K₂ -
        ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) /
          (n * 4 ^ n) ∧
      Real.log 2 + K₁ + K₂ -
          ∑' n : ℕ, p2N_ev ![Real.exp (-4 * K₁), Real.exp (-4 * K₂), 1] (p2N_C 3 n) /
            (n * 4 ^ n) =
        Real.log 2 + 1 / (8 * Real.pi ^ 2) *
          ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Real.log (p2N_A K₁ K₂ θ₁ θ₂) := by
  have h1 := (p2N_zero_field_series K₁ K₂ h₁ h₂).2.1
  have h2 : p2N_psi ![K₁, K₂] 0 = _ := hO K₁ K₂ h₁ h₂
  exact ⟨h1, h1.symm.trans h2⟩

/-- (Appendix G l.310-316), the boxed identity, **conditional on Onsager's formula** (hypothesis
`hO`): for `0 < y_1, y_2 ≤ 1`,
`Σ_{n ≥ 1} C_n^{(3)}(y_1, y_2, 1)/(n 4^n) = -(1/8π²) ∬ log(P_2/4) dθ_1 dθ_2`. -/
theorem p2N_boxed_identity (hO : p2N_OnsagerFormula) (y₁ y₂ : ℝ) (h₁ : y₁ ∈ Set.Ioc (0 : ℝ) 1)
    (h₂ : y₂ ∈ Set.Ioc (0 : ℝ) 1) :
    ∑' n : ℕ, p2N_ev ![y₁, y₂, 1] (p2N_C 3 n) / (n * 4 ^ n) =
      -(1 / (8 * Real.pi ^ 2)) *
        ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          Real.log (p2N_P2 y₁ y₂ θ₁ θ₂ / 4) := by
  have key : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧ Real.exp (-4 * K) = y := fun y hy ↦ by
    refine ⟨-Real.log y / 4, ?_, ?_⟩
    · have := Real.log_nonpos hy.1.le hy.2
      linarith
    · rw [show -4 * (-Real.log y / 4) = Real.log y by ring, Real.exp_log hy.1]
  obtain ⟨K₁, hK₁, rfl⟩ := key y₁ h₁
  obtain ⟨K₂, hK₂, rfl⟩ := key y₂ h₂
  exact (p2N_boxed_iff K₁ K₂ hK₁ hK₂).1 (hO K₁ K₂ hK₁ hK₂)

/-! ### The trigonometric polynomial `A` (G.41, G.42, G.43) -/

/-- (Appendix G l.321-325) "For finite positive couplings the trigonometric polynomial `A` has
minimum `δ = c_1 c_2 - s_1 - s_2 = (1 - s_1 s_2)²/(c_1 c_2 + s_1 + s_2)`"; stated for
`K_1, K_2 ≥ 0`. -/
theorem p2N_A_min (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    IsLeast (Set.range fun θ : ℝ × ℝ ↦ p2N_A K₁ K₂ θ.1 θ.2)
        (Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) - Real.sinh (2 * K₂)) ∧
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) - Real.sinh (2 * K₂) =
        (1 - Real.sinh (2 * K₁) * Real.sinh (2 * K₂)) ^ 2 /
          (Real.cosh (2 * K₁) * Real.cosh (2 * K₂) + Real.sinh (2 * K₁) +
            Real.sinh (2 * K₂)) := by
  have hs1 : 0 ≤ Real.sinh (2 * K₁) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs2 : 0 ≤ Real.sinh (2 * K₂) := Real.sinh_nonneg_iff.2 (by linarith)
  have hc1 := Real.cosh_pos (2 * K₁)
  have hc2 := Real.cosh_pos (2 * K₂)
  refine ⟨⟨⟨(0, 0), ?_⟩, ?_⟩, ?_⟩
  · simp [p2N_A]
  · rintro _ ⟨θ, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ.1) hs1
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ.2) hs2
    simp only [p2N_A]
    linarith
  · rw [eq_div_iff (by positivity)]
    have e1 := Real.cosh_sq (2 * K₁)
    have e2 := Real.cosh_sq (2 * K₂)
    linear_combination Real.cosh (2 * K₂) ^ 2 * e1 + (Real.sinh (2 * K₁) ^ 2 + 1) * e2

/-- (Appendix G l.326-333) `A = δ + s_1 (1 - cos θ_1) + s_2 (1 - cos θ_2)`, and for `K_1, K_2 > 0`
it "can vanish only at `θ_1 = θ_2 = 0` modulo `2π`, on the critical curve
`sinh(2K_1) sinh(2K_2) = 1`"; there it does vanish. -/
theorem p2N_A_zero (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (h₂ : 0 < K₂) (θ₁ θ₂ : ℝ) :
    p2N_A K₁ K₂ θ₁ θ₂ =
        (Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) - Real.sinh (2 * K₂)) +
          Real.sinh (2 * K₁) * (1 - Real.cos θ₁) + Real.sinh (2 * K₂) * (1 - Real.cos θ₂) ∧
      (p2N_A K₁ K₂ θ₁ θ₂ = 0 ↔ Real.sinh (2 * K₁) * Real.sinh (2 * K₂) = 1 ∧
        (∃ k : ℤ, θ₁ = k * (2 * Real.pi)) ∧ ∃ k : ℤ, θ₂ = k * (2 * Real.pi)) := by
  have hs1 : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.2 (by linarith)
  have hs2 : 0 < Real.sinh (2 * K₂) := Real.sinh_pos_iff.2 (by linarith)
  have hc1 := Real.cosh_pos (2 * K₁)
  have hc2 := Real.cosh_pos (2 * K₂)
  obtain ⟨-, hδ⟩ := p2N_A_min K₁ K₂ h₁.le h₂.le
  have hA : p2N_A K₁ K₂ θ₁ θ₂ =
      (Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) - Real.sinh (2 * K₂)) +
        Real.sinh (2 * K₁) * (1 - Real.cos θ₁) + Real.sinh (2 * K₂) * (1 - Real.cos θ₂) := by
    rw [p2N_A]
    ring
  refine ⟨hA, ?_⟩
  have hδ0 : 0 ≤ Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) -
      Real.sinh (2 * K₂) := by
    rw [hδ]
    positivity
  have h1 : 0 ≤ Real.sinh (2 * K₁) * (1 - Real.cos θ₁) :=
    mul_nonneg hs1.le (by linarith [Real.cos_le_one θ₁])
  have h2 : 0 ≤ Real.sinh (2 * K₂) * (1 - Real.cos θ₂) :=
    mul_nonneg hs2.le (by linarith [Real.cos_le_one θ₂])
  have hcos : ∀ θ : ℝ, Real.cos θ = 1 ↔ ∃ k : ℤ, θ = k * (2 * Real.pi) := fun θ ↦ by
    rw [Real.cos_eq_one_iff]
    exact exists_congr fun k ↦ eq_comm
  rw [hA, ← hcos, ← hcos]
  constructor
  · intro h
    have e0 : Real.cosh (2 * K₁) * Real.cosh (2 * K₂) - Real.sinh (2 * K₁) -
        Real.sinh (2 * K₂) = 0 := by linarith
    have e1 : Real.sinh (2 * K₁) * (1 - Real.cos θ₁) = 0 := by linarith
    have e2 : Real.sinh (2 * K₂) * (1 - Real.cos θ₂) = 0 := by linarith
    rw [hδ, div_eq_zero_iff] at e0
    refine ⟨?_, ?_, ?_⟩
    · rcases e0 with e0 | e0
      · have := pow_eq_zero_iff two_ne_zero |>.1 e0
        linarith
      · exact absurd e0 (by positivity)
    · have := (mul_eq_zero.1 e1).resolve_left hs1.ne'
      linarith
    · have := (mul_eq_zero.1 e2).resolve_left hs2.ne'
      linarith
  · rintro ⟨e0, e1, e2⟩
    rw [hδ, e0, e1, e2]
    simp

/-- (Appendix G l.330-333) The critical curve: `sinh(2K_1) sinh(2K_2) = 1` if and only if
`(1 - y_1)(1 - y_2) = 4 √(y_1 y_2)`. -/
theorem p2N_critical_curve (K₁ K₂ : ℝ) :
    Real.sinh (2 * K₁) * Real.sinh (2 * K₂) = 1 ↔
      (1 - Real.exp (-4 * K₁)) * (1 - Real.exp (-4 * K₂)) =
        4 * Real.sqrt (Real.exp (-4 * K₁) * Real.exp (-4 * K₂)) := by
  have hy1 := Real.exp_pos (-4 * K₁)
  have hy2 := Real.exp_pos (-4 * K₂)
  have hs1 := Real.sqrt_pos.2 hy1
  have hs2 := Real.sqrt_pos.2 hy2
  rw [(p2N_cosh_sinh K₁).2, (p2N_cosh_sinh K₂).2, Real.sqrt_mul hy1.le, div_mul_div_comm,
    div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h <;> linarith

/-- (Appendix G l.334-335) "At criticality `A = ½ s_1 θ_1² + ½ s_2 θ_2² + O(‖θ‖⁴)` near the origin."
-/
theorem p2N_A_expansion (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (hc : Real.sinh (2 * K₁) * Real.sinh (2 * K₂) = 1) :
    (fun θ : ℝ × ℝ ↦ p2N_A K₁ K₂ θ.1 θ.2 - (1 / 2 * Real.sinh (2 * K₁) * θ.1 ^ 2 +
      1 / 2 * Real.sinh (2 * K₂) * θ.2 ^ 2)) =O[𝓝 0] fun θ ↦ ‖θ‖ ^ 4 := by
  have hs1 : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.2 (by linarith)
  have hs2 : 0 < Real.sinh (2 * K₂) := Real.sinh_pos_iff.2 (by linarith)
  have hδ := (p2N_A_min K₁ K₂ h₁.le h₂.le).2
  rw [hc, sub_self, zero_pow two_ne_zero, zero_div] at hδ
  refine IsBigO.of_bound ((Real.sinh (2 * K₁) + Real.sinh (2 * K₂)) * (5 / 96)) ?_
  have hball : ∀ᶠ θ : ℝ × ℝ in 𝓝 0, ‖θ‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with θ hθ
    rw [mem_ball_zero_iff] at hθ
    exact hθ.le
  filter_upwards [hball] with θ hθ
  have e1 : |θ.1| ≤ ‖θ‖ := by
    have := norm_fst_le θ
    rwa [Real.norm_eq_abs] at this
  have e2 : |θ.2| ≤ ‖θ‖ := by
    have := norm_snd_le θ
    rwa [Real.norm_eq_abs] at this
  have b1 := (Real.cos_bound (e1.trans hθ)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) e1 4) (by norm_num : (0 : ℝ) ≤ 5 / 96))
  have b2 := (Real.cos_bound (e2.trans hθ)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) e2 4) (by norm_num : (0 : ℝ) ≤ 5 / 96))
  have h : p2N_A K₁ K₂ θ.1 θ.2 - (1 / 2 * Real.sinh (2 * K₁) * θ.1 ^ 2 +
      1 / 2 * Real.sinh (2 * K₂) * θ.2 ^ 2) =
      -(Real.sinh (2 * K₁) * (Real.cos θ.1 - (1 - θ.1 ^ 2 / 2))) -
        Real.sinh (2 * K₂) * (Real.cos θ.2 - (1 - θ.2 ^ 2 / 2)) := by
    rw [p2N_A]
    linear_combination hδ
  rw [h, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos hs1, abs_of_pos hs2]
  have c1 := mul_le_mul_of_nonneg_left b1 hs1.le
  have c2 := mul_le_mul_of_nonneg_left b2 hs2.le
  linarith

/-- (Appendix G l.335-337) "Since `∫₀^ε r |log r| dr < ∞`, the logarithm remains integrable there":
`log A` is integrable over a full period in both angles for all `K_1, K_2 ≥ 0`, in particular on
the critical curve; over `[-π, π]²` (where the zero of `A` is an interior point) and over
`[0, 2π]²`, the domain of the integrals above. -/
theorem p2N_log_A_integrable (K₁ K₂ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    (∀ ε : ℝ, IntervalIntegrable (fun r ↦ r * |Real.log r|) volume 0 ε) ∧
      IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2))
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log (p2N_A K₁ K₂ θ.1 θ.2))
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  exact ⟨fun ε ↦ intervalIntegral.intervalIntegrable_log'.abs.continuousOn_mul
    continuous_id.continuousOn, p2N_log_A_integrableOn K₁ K₂ h₁ h₂ _ _ _ _,
    p2N_log_A_integrableOn K₁ K₂ h₁ h₂ _ _ _ _⟩

end Ising3D
